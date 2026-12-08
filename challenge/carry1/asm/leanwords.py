"""Read literal word lists (`def NAME : List (BitVec 32) := [ 0x...#32, ... ]`) and data from a tree's
`Bgs4/Machine/Images.lean`, and disassemble words with the LLVM RISC-V disassembler of the local Rust toolchain.

Carry1 port (2026-12-05) of `../../tail8/asm/leanwords.py`: the base is the accepted 2,881-byte leader (organizer
master `9c3a123c`, #418, unpacked under `../../.cache/master881/tree`); the donor of the routine group is the
earlier accepted family (#403, `../../.cache/master403/tree`). Both trees are read only. The data of the leader's
sign and verify images is `d180SelData` (4,600 bytes, `Bgs4/D180Sel.lean`), not #403's `d180GammaData`.
"""
from pathlib import Path
import ctypes as C
import hashlib, re, subprocess, sys

CH = Path(__file__).resolve().parents[2]
PARENT = CH / ".cache/master881/tree"          # the base: the 2,881-byte leader (#418)
DONOR = CH / ".cache/master403/tree"           # the earlier accepted family (#403): routine group donor
PARENT_BGS4 = PARENT / "submission/ShrincsGolfCandidate/Bgs4"
DONOR_BGS4 = DONOR / "submission/ShrincsGolfCandidate/Bgs4"
PARENT_IMAGES = PARENT_BGS4 / "Machine/Images.lean"
DONOR_IMAGES = DONOR_BGS4 / "Machine/Images.lean"
SEL_SHA256 = "e47c21fd95a9ea2414bd53d1f9c458c52b6acb34b80b85a76d01ab45047c406c"   # Images.lean header


def word_lists(path):
    text = Path(path).read_text()
    out = {}
    for m in re.finditer(r"def (\w+) : List \(BitVec 32\) := \[(.*?)\]", text, re.S):
        out[m.group(1)] = [int(w, 16) for w in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(2))]
    return out


def parent_lists():
    return word_lists(PARENT_IMAGES)


def donor_lists():
    return word_lists(DONOR_IMAGES)


def sel_data():
    """The leader's `d180SelData` (`d180SelData0 ++ d180SelData1 ++ d180SelData2 ++ d180SelData3`, 4,600 bytes)."""
    text = (PARENT_BGS4 / "D180Sel.lean").read_text()
    parts = {}
    for m in re.finditer(r"def (d180SelData\d) : List Byte := \[(.*?)\]", text, re.S):
        parts[m.group(1)] = bytes(int(b, 16) for b in re.findall(r"0x([0-9a-fA-F]+)#8", m.group(2)))
    cat = re.search(r"def d180SelData : List Byte :=\s*(.*?)\n\n", text, re.S).group(1)
    names = re.findall(r"d180SelData\d", cat)
    assert names == ["d180SelData0", "d180SelData1", "d180SelData2", "d180SelData3"], names
    data = b"".join(parts[n] for n in names)
    assert len(data) == 4600 and hashlib.sha256(data).hexdigest() == SEL_SHA256, (len(data), hashlib.sha256(data).hexdigest())
    return data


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


def label_map(prefix, images=PARENT_IMAGES):
    """name -> address of a tree's `{prefix}_PC_name` labels (Images.lean)."""
    text = Path(images).read_text()
    return {m.group(1): int(m.group(2), 16)
            for m in re.finditer(r"def %s_PC_(\w+) : (?:BitVec 64|Word) := 0x([0-9a-f]+)#64" % prefix, text)}


def routine_ranges(prefix, bgs4=PARENT_BGS4):
    """name -> (first word index, length) of a tree's routines (`{prefix}_IDX_name`, `{prefix}_LEN_name`, AutoLayout)."""
    text = (Path(bgs4) / "Machine/AutoLayout.lean").read_text()
    idx = {m.group(1): int(m.group(2)) for m in re.finditer(r"def %s_IDX_(\w+) : Nat := (\d+)" % prefix, text)}
    ln = {m.group(1): int(m.group(2)) for m in re.finditer(r"def %s_LEN_(\w+) : Nat := (\d+)" % prefix, text)}
    return {k: (idx[k], ln[k]) for k in idx if k in ln}


def parent_labels(prefix):
    return {v: k for k, v in label_map(prefix, PARENT_IMAGES).items()}


def donor_labels(prefix):
    return {v: k for k, v in label_map(prefix, DONOR_IMAGES).items()}


def write_image(words, data, stem):
    Path(str(stem) + ".code").write_bytes(b"".join(w.to_bytes(4, "little") for w in words))
    Path(str(stem) + ".data").write_bytes(data)


if __name__ == "__main__":
    name = sys.argv[1]
    donor = len(sys.argv) > 2 and sys.argv[2] == "--donor"
    lists = donor_lists() if donor else parent_lists()
    prefix = {"signCode": "SG", "verifyCode": "VR", "keygenCode": "KG"}.get(name, "XX")
    print(listing(lists[name], labels=(donor_labels if donor else parent_labels)(prefix)))
