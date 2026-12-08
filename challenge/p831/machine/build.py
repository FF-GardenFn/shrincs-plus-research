"""Overlay the checked-in RV64IM word lists. Python 3, no toolchain or network required."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import struct

HERE = Path(__file__).resolve().parent
SUB = HERE.parents[1] / "leader-2832/submission/ShrincsGolfCandidate"
OLD = SUB / "M167_2832/Machine"
MODULE = SUB / "M167_2831/Machine/PilotImages.lean"
LAYOUT = MODULE.with_name("PilotLayout.lean")
BASE = 0x1000
PINS = {
    "keygenCode": (429, "b1a0210afba69473deda3e6a9623b92908fd2bb71c2214e475b52054a6f9e579"),
    "signCode": (2350, "1dd75d0b1c9a0f0dadbfc914a1f1b7a246a9bcfaeb953e7e8a28580bfaa8fda8"),
    "verifyCode": (1580, "49d495fcf5eedcd17d3540b69ff962d2b06e833962c755eb92eec982dfc7bc52"),
    "rodataBytes": (1040, "492b7c08b8b516cd24e97e55ace66d5fc440e0797bece0badc06db4a9cbc792a"),
}
PREFIX = {"keygen": "KG", "sign": "SG", "verify": "VF"}
EXTRA = {"keygen": {"after_build": 0x1008, "kg_halt": 0x1024},
         "sign": {"after_build": 0x1008, "sg_ok": 0x12cc},
         "verify": {"vf_bgs_call": 0x10d0}}
# Only these accepted whole-routine word lists change.
ROUTINES = {"keygen": {"kg_start": (0x1000, 0x1028)}, "sign": {"sg_start": (0x1000, 0x12d8)},
            "verify": {"vf_start": (0x1000, 0x1170), "ht_verify": (0x2474, 0x28b0)}}
REG = {r: i for i, r in enumerate(
    "zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 "
    "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split())}


def accepted(name):
    bits = 8 if name == "rodataBytes" else 32
    path = OLD / ("ImagesSign.lean" if name == "signCode" else "ImagesData.lean")
    chunks = re.findall(r"^private def " + name + r"_\d+ [^=]*:= (.*?)\n\n",
                        path.read_text(), re.M | re.S)
    words = [int(x, 16) for chunk in chunks
             for x in re.findall(r"0x([0-9a-f]+)#" + str(bits), chunk)]
    raw = b"".join(x.to_bytes(bits // 8, "little") for x in words)
    if (len(words), sha256(raw).hexdigest()) != PINS[name]:
        raise ValueError(f"unexpected accepted image: {name}")
    return words


def lines(path):
    for line in path.read_text().splitlines():
        if m := re.fullmatch(r'#include "(\w+\.S)"', line):
            yield from lines(HERE / m[1])
        elif s := line.split("#")[0].strip():
            yield s


def signed(n, bits):
    if not -(1 << (bits - 1)) <= n < 1 << (bits - 1):
        raise ValueError(f"{n} does not fit simm{bits}")
    return n & ((1 << bits) - 1)


def encode(pc, ins, symbols):
    op, *a = re.split(r"[\s,()]+", ins.rstrip(")"))
    r = lambda i: REG[a[i]]
    num = lambda i: int(a[i], 0)
    if op == "lui":
        u = num(1)
        if not 0 <= u < 1 << 20:
            raise ValueError(ins)
        return u << 12 | r(0) << 7 | 0x37
    if op in ("addi", "andi", "slli", "srli"):
        n = num(2)
        if op in ("slli", "srli") and not 0 <= n < 64:
            raise ValueError(ins)
        f = {"addi": 0, "andi": 7, "slli": 1, "srli": 5}[op]
        return signed(n, 12) << 20 | r(1) << 15 | f << 12 | r(0) << 7 | 0x13
    if op in ("or", "xor", "add", "sub", "mul", "sltu"):
        f, g = {"or": (6, 0), "xor": (4, 0), "add": (0, 0), "sub": (0, 32),
                "mul": (0, 1), "sltu": (3, 0)}[op]
        return g << 25 | r(2) << 20 | r(1) << 15 | f << 12 | r(0) << 7 | 0x33
    if op in ("ld", "lbu", "sd", "sb"):
        u = signed(num(1), 12)
        if op in ("ld", "lbu"):
            return u << 20 | r(2) << 15 | (3 if op == "ld" else 4) << 12 | r(0) << 7 | 3
        return (u >> 5 << 25 | r(0) << 20 | r(2) << 15 | (3 if op == "sd" else 0) << 12 |
                (u & 31) << 7 | 0x23)
    off = symbols[a[-1]] - pc
    if off % 4:
        raise ValueError(ins)
    if op == "jal":
        u = signed(off, 21)
        return ((u >> 20) << 31 | ((u >> 1) & 1023) << 21 | ((u >> 11) & 1) << 20 |
                ((u >> 12) & 255) << 12 | r(0) << 7 | 0x6f)
    if op in ("beq", "bne", "bltu"):
        u = signed(off, 13)
        return ((u >> 12) << 31 | ((u >> 5) & 63) << 25 | r(1) << 20 | r(0) << 15 |
                {"beq": 0, "bne": 1, "bltu": 6}[op] << 12 |
                ((u >> 1) & 15) << 8 | ((u >> 11) & 1) << 7 | 0x63)
    raise ValueError(ins)


@dataclass
class Overlay:
    name: str
    old: list[int]
    words: list[int]
    asm: dict[int, str]
    labels: dict[str, int]
    symbols: dict[str, int]

    @property
    def end(self):
        return BASE + 4 * len(self.old)

    def at(self, pc):
        return self.words[(pc - BASE) // 4]


def assemble(name):
    old = accepted(name + "Code")
    ls = (OLD / ("Layout" + name.title() + ".lean")).read_text()
    symbols = {k: int(v, 16) for k, v in re.findall(
        r"^abbrev " + PREFIX[name] + r"_PC_(\w+) : BitVec 64 := 0x([0-9a-f]+)#64", ls, re.M)}
    symbols.update(EXTRA[name], image_end=BASE + 4 * len(old))
    labels, asm = {}, {}
    pc = BASE
    for line in lines(HERE / (name + ".S")):
        if line.startswith(".org "):
            s = line.split()[1]
            pc = symbols[s] if s in symbols else int(s, 0)
        elif line.endswith(":"):
            s = line[:-1]
            if s in symbols:
                raise ValueError(f"duplicate label {s}")
            symbols[s] = labels[s] = pc
        else:
            if pc < BASE or pc % 4 or pc in asm:
                raise ValueError(f"bad placement at {pc:x}")
            asm[pc] = line
            pc += 4
    words = old.copy()
    for pc, s in sorted(asm.items()):
        i = (pc - BASE) // 4
        w = encode(pc, s, symbols)
        if i == len(words):
            words.append(w)
        elif i < len(old):
            if words[i] == w:
                raise ValueError(f"redundant overlay at {pc:x}")
            words[i] = w
        else:
            raise ValueError(f"hole at {pc:x}")
    return Overlay(name, old, words, asm, labels, symbols)


def lean(images):
    out = ["""import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-! Generated by work/machine/build.py from the pinned accepted words and the .S overlays.
    Data and code only. The accepted submission remains separately importable. -/
namespace ShrincsGolfCandidate.M167_2831.Machine.PilotImages
open ShrincsGolf ShrincsGolf.Riscv
"""]
    old = "ShrincsGolfCandidate.M167_2832.Machine.Images."
    for im in images:
        pre = PREFIX[im.name]
        for k, pc in im.labels.items():
            out.append(f"abbrev {pre}_PC_{k} : BitVec 64 := 0x{pc:x}#64")
        out.extend(["", f"def {im.name}Tail : List (BitVec 32) := ["])
        tail = im.words[len(im.old):]
        for i in range(0, len(tail), 6):
            out.append("  " + ", ".join(f"0x{w:08x}#32" for w in tail[i:i+6]) +
                       ("," if i + 6 < len(tail) else ""))
        out.extend(["]", "", f"def {im.name}Code : List (BitVec 32) := Id.run do",
                    f"  let code := {old}{im.name}Code"])
        for pc in im.asm:
            if pc < im.end:
                out.append(f"  let code := code.set {(pc-BASE)//4} 0x{im.at(pc):08x}#32  -- PC 0x{pc:x}")
        out.extend([f"  return code ++ {im.name}Tail", ""])
    out.append(f"""def keygenImage : Image := ⟨keygenCode, []⟩
def signImage : Image := ⟨signCode, {old}rodataBytes⟩
def verifyImage : Image := ⟨verifyCode, {old}rodataBytes⟩

def images : Program → Image
  | .keygen => keygenImage
  | .sign => signImage
  | .verify => verifyImage

def layout : Layout := {{ secretKey := 0, publicKey := 32, message := 48, signature := 80 }}
def submission : Submission := ⟨⟨2831⟩, layout, images⟩

end ShrincsGolfCandidate.M167_2831.Machine.PilotImages
""")
    return "\n".join(out)


def layout(images):
    out = ["""import ShrincsGolfCandidate.M167_2831.Machine.PilotImages

/-! Concrete replacement CodeAt operands and slices for new basic blocks. No proof imports. -/
namespace ShrincsGolfCandidate.M167_2831.Machine.PilotLayout
open ShrincsGolfCandidate.M167_2831.Machine.PilotImages
"""]
    for im in images:
        for name, (lo, hi) in ROUTINES[im.name].items():
            out.append(f"def CODE_{name} : List (BitVec 32) := [")
            for pc in range(lo, hi, 32):
                group = ", ".join(f"0x{im.at(p):08x}#32" for p in range(pc,min(pc+32,hi),4))
                out.append("  " + group + ("," if pc+32 < hi else ""))
            out.extend(["]", ""])
        tail_labels = [(k, v) for k, v in im.labels.items() if v >= im.end]
        for j, (k, pc) in enumerate(tail_labels):
            end = tail_labels[j+1][1] if j+1 < len(tail_labels) else BASE+4*len(im.words)
            out.append(f"def CODE_{PREFIX[im.name]}_{k} : List (BitVec 32) := "
                       f"({im.name}Tail.drop {(pc-im.end)//4}).take {(end-pc)//4}")
        out.append("")
    out.append("""def CODE_VF_restore_product : List (BitVec 32) := (CODE_vf_start.drop 31).take 21

end ShrincsGolfCandidate.M167_2831.Machine.PilotLayout
""")
    return "\n".join(out)


def decode(pc, w):
    """Canonical non-pseudo assembly for the accepted subset; display branch targets as PCs."""
    names = list(REG)
    op, rd, f, rs1, rs2, g = w & 127, names[w >> 7 & 31], w >> 12 & 7, names[w >> 15 & 31], names[w >> 20 & 31], w >> 25
    def ext(n, width):
        return n - ((n >> (width - 1)) << width)
    imm = ext(w >> 20, 12)
    if op == 0x37:
        return f"lui {rd}, 0x{w>>12:x}"
    if op == 0x6f:
        n = (w>>31)<<20 | (w&0xff000) | (w>>20&1)<<11 | (w>>21&1023)<<1
        return f"jal {rd}, 0x{pc+ext(n,21):04x}"
    if op == 0x67:
        return f"jalr {rd}, {imm}({rs1})"
    if op == 0x63:
        n = (w>>31)<<12 | (w>>7&1)<<11 | (w>>25&63)<<5 | (w>>8&15)<<1
        mn = {0:"beq", 1:"bne", 4:"blt", 5:"bge", 6:"bltu", 7:"bgeu"}[f]
        return f"{mn} {rs1}, {rs2}, 0x{pc+ext(n,13):04x}"
    if op == 0x03:
        return f"{ {3:'ld',4:'lbu'}[f]} {rd}, {imm}({rs1})"
    if op == 0x23:
        return f"{ {0:'sb',3:'sd'}[f]} {rs2}, {ext(g<<5 | (w>>7&31),12)}({rs1})"
    if op == 0x13:
        mn = {0:"addi", 1:"slli", 4:"xori", 5:"srli", 6:"ori", 7:"andi"}[f]
        return f"{mn} {rd}, {rs1}, {imm}"
    if op == 0x33:
        mn = {(0,0):"add",(0,1):"sll",(0,3):"sltu",(0,4):"xor",(0,5):"srl",
              (0,6):"or",(0,7):"and",(32,0):"sub",(1,0):"mul",(1,3):"mulhu",
              (1,5):"divu",(1,7):"remu"}[g,f]
        return f"{mn} {rd}, {rs1}, {rs2}"
    if w == 0x73:
        return "ecall"
    raise ValueError(hex(w))


def full_listing(images):
    out = ["# All changed routines in full. PC, hex word, assembly (jumps print target PCs).",
           "# Asterisk = replaced word of an accepted routine; all tail words are new."]
    for im in images:
        for name, (lo, hi) in [*ROUTINES[im.name].items(), ("tail",(im.end,BASE+len(im.words)*4))]:
            out += ["", f"{im.name}.{name}:"]
            for pc in range(lo,hi,4):
                for lab,addr in im.labels.items():
                    if addr == pc:
                        out.append(lab+":")
                flag = "*" if pc < im.end and pc in im.asm else " "
                out.append(f"{pc:04x} {flag} {im.at(pc):08x}  {decode(pc,im.at(pc))}")
    return "\n".join(out)+"\n"


def listing(images):
    out = ["# PC    RV word   RV64IM instruction (absolute labels; one instruction per line)"]
    for im in images:
        out.extend(["", f"{im.name}:  # {len(im.words)} words; old end 0x{im.end:x}"])
        last = 0
        for pc, ins in im.asm.items():
            if pc != last + 4:
                out.append("")
            out.extend(k + ":" for k, v in im.labels.items() if v == pc)
            out.append(f"{pc:04x}  {im.at(pc):08x}  {ins}" +
                       (f"  # was {im.old[(pc-BASE)//4]:08x}" if pc < im.end else ""))
            last = pc
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="compare generated files without writing")
    ap.add_argument("--bin-dir", type=Path, help="also export little-endian code and data for a runner")
    args = ap.parse_args()
    ims = [assemble(k) for k in PREFIX]
    data = bytes(accepted("rodataBytes"))
    for path, value in [(MODULE, lean(ims)), (LAYOUT, layout(ims)), (HERE / "pilot.lst", listing(ims)),
                        (HERE / "routines.lst", full_listing(ims))]:
        if args.check:
            if not path.is_file() or path.read_text() != value:
                raise SystemExit(f"regenerate {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(value)
    if args.bin_dir:
        args.bin_dir.mkdir(parents=True, exist_ok=True)
        for im in ims:
            (args.bin_dir / (im.name + ".bin")).write_bytes(struct.pack(f"<{len(im.words)}I", *im.words))
        (args.bin_dir / "rodata.bin").write_bytes(data)
    total = 0
    for im in ims:
        size = 4 * len(im.words) + (0 if im.name == "keygen" else len(data))
        print(f"{im.name}: {len(im.words)} words (+{len(im.words)-len(im.old)}), {size} bytes including data")
        total += size
    print(f"A = {total}")


if __name__ == "__main__":
    main()
