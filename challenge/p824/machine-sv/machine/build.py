"""Overlay the checked-in RV64IM word lists. Python 3, no toolchain or network required."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import struct
from functools import lru_cache
from row import Row

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[1] / "leader-2825/submission/ShrincsGolfCandidate/M167_2832/Machine"
BASE = 0x1000
PINS = {
    "signCode": (2350, "3af53404d089e67d1ad08e28bb37f66775d36ac2d73b7508da4162724aa91ac9"),
    "verifyCode": (1580, "a924ecef33a9b3b45cb28b00c7d5d5da6ba0e3baa12078299a50de1d58623346"),
    "rodataBytes": (1040, "917f92790f35864e2561d3e291ee5be73e8dfe018501fdbe839b37f7f59f7dc0"),
}
PREFIX = {"sign": "SG", "verify": "VF"}
EXTRA = {"sign": {"after_build": 0x1008, "sg_ok": 0x12cc, "subtree_ep": 0x2b5c, "right_hi": 0x2f54},
         "verify": {"vf_bgs_call": 0x10d0, "travel_hi": 0x281c}}
ROUTINES = {"sign": {"sg_start": (0x1000, 0x12d8), "build_cum_a": (0x1df0, 0x1ea8),
                     "unrank_wots_mitm": (0x1ea8, 0x2270), "ht_subtree": (0x2a10, 0x2b70),
                     "ht_sign": (0x2d04, 0x3104)},
            "verify": {"vf_start": (0x1000, 0x1170), "build_cum_a": (0x1734, 0x17ec),
                       "unrank_wots_mitm": (0x17ec, 0x1bb4), "ht_verify": (0x2474, 0x28b0)}}
REG = {r: i for i, r in enumerate(
    "zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 "
    "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split())}


@lru_cache(None)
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


def lines(path, row):
    enabled = True
    cbase = 0xfffbf0 - 13424
    names = {"NSEARCH": len(row.searched), "NHOLES": len(row.holes),
             "TABLE_HI": (cbase + 2048) >> 12, "TABLE_LO": cbase - (((cbase+2048)>>12)<<12)}
    for line in path.read_text().splitlines():
        if line.startswith(".if "):
            enabled = {"mixed": row.mixed, "full": not row.mixed}[line.split()[1]]
            continue
        if line == ".else":
            enabled = not enabled
            continue
        if line == ".endif":
            enabled = True
            continue
        if not enabled:
            continue
        if m := re.fullmatch(r'#include "(\w+\.S)"', line):
            yield from lines(HERE / m[1], row)
        elif s := line.split("#")[0].strip():
            yield re.sub(r"\b[A-Z_]+\b", lambda m: str(names[m[0]]), s)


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
    if op in ("addi", "andi", "ori", "slli", "srli"):
        n = num(2)
        if op in ("slli", "srli") and not 0 <= n < 64:
            raise ValueError(ins)
        f = {"addi": 0, "andi": 7, "ori": 6, "slli": 1, "srli": 5}[op]
        return signed(n, 12) << 20 | r(1) << 15 | f << 12 | r(0) << 7 | 0x13
    if op in ("or", "xor", "add", "sub", "mul", "sltu", "remu", "mulhu", "srl"):
        f, g = {"or": (6, 0), "xor": (4, 0), "add": (0, 0), "sub": (0, 32),
                "mul": (0, 1), "sltu": (3, 0), "remu": (7, 1), "mulhu": (3, 1), "srl": (5, 0)}[op]
        return g << 25 | r(2) << 20 | r(1) << 15 | f << 12 | r(0) << 7 | 0x33
    if op in ("ld", "lbu", "sd", "sb"):
        u = signed(num(1), 12)
        if op in ("ld", "lbu"):
            return u << 20 | r(2) << 15 | (3 if op == "ld" else 4) << 12 | r(0) << 7 | 3
        return (u >> 5 << 25 | r(0) << 20 | r(2) << 15 | (3 if op == "sd" else 0) << 12 |
                (u & 31) << 7 | 0x23)
    if op == "jalr":
        return signed(num(1), 12) << 20 | r(2) << 15 | r(0) << 7 | 0x67
    off = symbols[a[-1]] - pc
    if off % 4:
        raise ValueError(ins)
    if op == "jal":
        u = signed(off, 21)
        return ((u >> 20) << 31 | ((u >> 1) & 1023) << 21 | ((u >> 11) & 1) << 20 |
                ((u >> 12) & 255) << 12 | r(0) << 7 | 0x6f)
    if op in ("beq", "bne", "bltu", "bgeu"):
        u = signed(off, 13)
        return ((u >> 12) << 31 | ((u >> 5) & 63) << 25 | r(1) << 20 | r(0) << 15 |
                {"beq": 0, "bne": 1, "bltu": 6, "bgeu": 7}[op] << 12 |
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


def assemble(name, row=Row()):
    old = accepted(name + "Code")
    ls = (OLD / ("Layout" + name.title() + ".lean")).read_text()
    symbols = {k: int(v, 16) for k, v in re.findall(
        r"^abbrev " + PREFIX[name] + r"_PC_(\w+) : BitVec 64 := 0x([0-9a-f]+)#64", ls, re.M)}
    symbols.update(EXTRA[name], image_end=BASE + 4 * len(old))
    labels, asm = {}, {}
    pc = BASE
    for line in lines(HERE / (name + ".S"), row):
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


def cum418():
    """Optional 2,823 image: the 839 prefix sums of the ordered (s,c) buckets."""
    @lru_cache(None)
    def ways(k, s, c):
        if s < 0 or s > 42*k or c < 0 or c > k:
            return 0
        return (int(s == c == 0) if not k else
                sum(ways(k-1, s-d, c-int(d==41)) for d in range(43)))
    sums = [0]
    for s in range(419):
        for c in (0, 1):
            n = ways(11,s,c) * sum(ways(11,418-s,j) for j in range(2-c))
            sums.append(sums[-1]+n)
    assert sums[-1] == 4235435847296044771504420980982282
    return b''.join(x.to_bytes(16,"little") for x in sums)


@lru_cache(None)
def rodata(row):
    meta = list(struct.unpack("<130Q", bytes(accepted("rodataBytes"))))
    for ly in range(4):
        if row.cut(ly):
            n, t = 4235435847296044771504420980982282, 42681
            cap = 2721772 if ly == 3 else 680443
            meta[16*ly+5:16*ly+12] = [418, t, cap, 123361*t, n%(1<<64), n>>64, (1<<175)//n]
            meta[120+ly], meta[125+ly] = cap, 209
    meta[124] = 111
    return (cum418() if row.mixed else b"") + struct.pack("<130Q", *meta)


def lean(ims, data, row):
    ns = f"ShrincsGolfCandidate.M167_{row.size}.Machine.SVImages"
    old = "ShrincsGolfCandidate.M167_2832.Machine.Images."
    out = ["import ShrincsGolfCandidate.M167_2832.Machine.ImagesData",
           "import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign", "",
           "-- Generated by work/machine/build.py; data/CodeAt operands only.",
           "namespace " + ns, "open ShrincsGolf ShrincsGolf.Riscv", ""]
    def literal(name, typ, values, bits, width):
        def emit(decl, vs):
            out.append(f"{decl} : List {typ} := [")
            for j in range(0,len(vs),width):
                out.append("  " + ", ".join(f"0x{v:0{bits//4}x}#{bits}" for v in vs[j:j+width]) +
                           ("," if j+width < len(vs) else "]"))
        if len(values) <= 256:
            emit("def "+name,values)
        else:
            # Same maximum literal depth as the accepted Images{Sign,Data}.lean.
            chunks=[]
            for j in range(0,len(values),256):
                chunks.append(f"{name}_{j//256}")
                emit("private def "+chunks[-1],values[j:j+256])
            out.append(f"def {name} : List {typ} := "+" ++ ".join(chunks))
    literal("svRodata", "Byte", data, 8, 16)
    for im in ims:
        pre = PREFIX[im.name]
        for name, pc in im.labels.items():
            out.append(f"abbrev {pre}_PC_{name} : BitVec 64 := 0x{pc:x}#64")
        tail = im.name+"Tail"
        literal(tail, "(BitVec 32)", im.words[len(im.old):], 32, 6)
        out += [f"def {im.name}Code : List (BitVec 32) := Id.run do", f"  let code := {old}{im.name}Code"]
        for pc in sorted(im.asm):
            if pc < im.end:
                out.append(f"  let code := code.set {(pc-BASE)//4} 0x{im.at(pc):08x}#32  -- 0x{pc:x}")
        out += ["  return code ++ "+tail,
                f"def {im.name}Image : Image := ⟨{im.name}Code, svRodata⟩"]
        for name,(a,b) in ROUTINES[im.name].items():
            if any(a<=pc<b for pc in im.asm):
                literal(f"CODE_{pre}_{name}", "(BitVec 32)", im.words[(a-BASE)//4:(b-BASE)//4], 32, 6)
        if im.name == "verify":
            for label in ("restore_add", "vf_store_top"):
                at = im.labels[label]
                out.append(f"def CODE_VF_{label} : List (BitVec 32) := "
                           f"(CODE_VF_vf_start.drop {(at-BASE)//4}).take {(0x10d0-at)//4}")
        labels = [(n,p) for n,p in im.labels.items() if p >= im.end]
        for (n,p), end in zip(labels,[v for _,v in labels[1:]]+[BASE+len(im.words)*4]):
            out.append(f"def CODE_{pre}_{n} : List (BitVec 32) := ({tail}.drop {(p-im.end)//4}).take {(end-p)//4}")
    return "\n".join(out+["", "end "+ns, ""])


def live_listing(ims):
    out = ["# Pinned live words (pre-patch), routine and interior labels. Half-open ends at next routine."]
    for im in ims:
        syms = {pc: n for n, pc in im.symbols.items() if n not in im.labels and n not in EXTRA[im.name]}
        out += ["", im.name+":"]
        for i,w in enumerate(im.old):
            pc = BASE+4*i
            if pc in syms:
                out.append(syms[pc]+":")
            out.append(f"{pc:04x}  {w:08x}  {decode(pc,w)}")
    return "\n".join(out)+"\n"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--row", type=int, choices=(2822,2823), default=2822)
    ap.add_argument("--bin-dir", type=Path)
    args=ap.parse_args()
    row=Row(args.row)
    ims=[assemble(p,row) for p in PREFIX]
    data=rodata(row)
    files={HERE/f"row{row.size}.lst":listing(ims),
           HERE.parent/f"lean/ShrincsGolfCandidate/M167_{row.size}/Machine/SVImages.lean":lean(ims,data,row)}
    if not row.mixed:
        files.update({HERE/"routines.lst":full_listing(ims), HERE/"live.lst":live_listing(ims)})
    for p,contents in files.items():
        if args.check:
            if not p.exists() or p.read_text()!=contents:
                raise SystemExit(f"regenerate {p}")
        else:
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_text(contents)
    blobs={"rodata":data, **{im.name:struct.pack(f"<{len(im.words)}I",*im.words) for im in ims}}
    shipped=HERE/"images"/str(row.size)
    for k,v in blobs.items():
        p=shipped/(k+".bin")
        if args.check:
            if not p.exists() or p.read_bytes()!=v:
                raise SystemExit(f"regenerate {p}")
        else:
            shipped.mkdir(parents=True,exist_ok=True)
            p.write_bytes(v)
    if args.bin_dir:
        args.bin_dir.mkdir(parents=True,exist_ok=True)
        for k,v in blobs.items():
            (args.bin_dir/(k+".bin")).write_bytes(v)
    for im in ims:
        print(im.name, len(im.words), "words;", len(im.words)*4+len(data), "bytes;",
              sum(p<im.end for p in im.asm), "replaced;", len(im.words)-len(im.old), "appended")
    print("RODATA", len(data), sha256(data).hexdigest())


if __name__ == "__main__":
    main()
