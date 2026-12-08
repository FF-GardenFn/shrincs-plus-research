"""Read literal word lists (`def NAME : List (BitVec 32) := [ 0x...#32, ... ]`) from a Lean file,
and disassemble words with the LLVM RISC-V disassembler that ships with the local Rust toolchain."""
from pathlib import Path
import ctypes as C
import re, subprocess, sys

CH = Path(__file__).resolve().parents[2]
PARENT = CH / ".cache/master403/tree"          # new parent: master 8de4a048 (#403), S = 2887
PARENT375 = CH / ".cache/parent375/shrincs.golf-c0bf98a5f72fe9f610186173735abe8e8094f608"  # the first parent (reference only)
PARENT_IMAGES = PARENT / "submission/ShrincsGolfCandidate/Bgs4/Machine/Images.lean"


def word_lists(path):
    text = Path(path).read_text()
    out = {}
    for m in re.finditer(r"def (\w+) : List \(BitVec 32\) := \[(.*?)\]", text, re.S):
        out[m.group(1)] = [int(w, 16) for w in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(2))]
    return out


def parent_lists():
    return word_lists(PARENT_IMAGES)


_ctx = None


def _llvm():
    global _ctx
    if _ctx is None:
        sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
        dll = C.CDLL(str(sysroot / "lib/libLLVM.dylib"))
        for comp in ("TargetInfo", "Target", "TargetMC", "AsmPrinter", "Disassembler"):
            getattr(dll, "LLVMInitializeRISCV" + comp)()
        mk = dll.LLVMCreateDisasmCPUFeatures
        mk.restype = C.c_void_p
        mk.argtypes = [C.c_char_p, C.c_char_p, C.c_char_p, C.c_void_p, C.c_int, C.c_void_p, C.c_void_p]
        ctx = mk(b"riscv64-unknown-elf", b"generic-rv64", b"+m,-c", None, 0, None, None)
        if not ctx:
            raise RuntimeError("no RISC-V disassembler")
        ins = dll.LLVMDisasmInstruction
        ins.restype = C.c_size_t
        ins.argtypes = [C.c_void_p, C.c_char_p, C.c_uint64, C.c_uint64, C.c_char_p, C.c_size_t]
        _ctx = (ctx, ins)
    return _ctx


def llvm_text(word, pc):
    ctx, ins = _llvm()
    buf = C.create_string_buffer(180)
    b = word.to_bytes(4, "little")
    if ins(ctx, b, 4, pc, buf, len(buf)) != 4:
        return None
    return " ".join(buf.value.decode().split())


def listing(words, base=0x1000, start=0, end=None, labels=None):
    labels = labels or {}
    end = len(words) if end is None else end
    lines = []
    for i in range(start, end):
        pc = base + 4 * i
        if pc in labels:
            lines.append(f"{labels[pc]}:")
        t = llvm_text(words[i], pc)
        lines.append(f"{i:5d} {pc:06x} {words[i]:08x}  {t if t is not None else '??'}")
    return "\n".join(lines)


def parent_labels(prefix):
    text = PARENT_IMAGES.read_text()
    out = {}
    for m in re.finditer(r"def %s_PC_(\w+) : BitVec 64 := 0x([0-9a-f]+)#64" % prefix, text):
        out[int(m.group(2), 16)] = m.group(1)
    return out



def gamma_len():
    """Length of the parent's `d180GammaData` (2208 on #403: 2195 bytes padded to 16-byte alignment)."""
    text = (PARENT / "submission/ShrincsGolfCandidate/Bgs4/D180GammaData.lean").read_text()
    return int(re.search(r"def d180GammaData : List Byte := \(List.range (\d+)\)", text).group(1))


def gamma_data():
    """The parent's `d180GammaData` (2208 bytes on #403): byte i of `d180GammaPacked`."""
    text = (PARENT / "submission/ShrincsGolfCandidate/Bgs4/D180GammaData.lean").read_text()
    n = int(re.search(r"def d180GammaPacked : Nat := 0x([0-9a-f]+)", text).group(1), 16)
    return bytes((n >> (8 * i)) & 0xFF for i in range(gamma_len()))


def write_image(words, data, stem):
    Path(str(stem) + ".code").write_bytes(b"".join(w.to_bytes(4, "little") for w in words))
    Path(str(stem) + ".data").write_bytes(data)


if __name__ == "__main__":
    name = sys.argv[1]
    lists = parent_lists()
    prefix = {"signCode": "SG", "verifyCode": "VR", "keygenCode": "KG"}.get(name, "XX")
    print(listing(lists[name], labels=parent_labels(prefix)))
