"""Read the accepted leader's (F5_2871, S = 2,871) literal word lists, data bytes and labels out of its Lean files,
and disassemble words with the LLVM RISC-V disassembler of the local Rust toolchain.

F5 port (2026-12-05) of `../../carry1/asm/leanwords.py`. The leader is the organizer's master at commit
895cd3c650af (the 2,854 leader N; p852 port), unpacked under `../../.cache/master854/tree` (read only).
Its images are `F5_2871/Machine/Images.lean` (`keygenCode`, `signCode`, `verifyCode`, `rodataBytes`); its labels
are the abbrevs of `F5_2871/Machine/AutoLayout.lean` (`ADDR_*`, `DATA_BASE`, `KG_PC_*`, `SG_PC_*`, `VF_PC_*`) and
the routine slices are its `codeAt_<P>_<name>` theorems (`(image.code.drop N).take L`).
"""
from pathlib import Path
import ctypes as C
import re, subprocess

CH = Path(__file__).resolve().parents[2]
LEADER = CH / ".cache/master852/tree"   # organizer master 76f70a6ac409 (PR 483 merged, 2,852 B)
F5 = LEADER / "submission/ShrincsGolfCandidate/F5_2871"
IMAGES = F5 / "Machine/Images.lean"
AUTOLAYOUT = F5 / "Machine/AutoLayout.lean"
CLAIM = LEADER / "submission/claim.json"

PREFIX = {"keygen": "KG", "sign": "SG", "verify": "VF"}
CODE_LIST = {"keygen": "keygenCode", "sign": "signCode", "verify": "verifyCode"}
IMAGE_NAME = {"keygen": "keygenImage", "sign": "signImage", "verify": "verifyImage"}


def word_lists(path=IMAGES):
    text = Path(path).read_text()
    out = {}
    for m in re.finditer(r"def (\w+) : List \(BitVec 32\) := \[(.*?)\]", text, re.S):
        out[m.group(1)] = [int(w, 16) for w in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(2))]
    return out


def byte_list(name, path=IMAGES):
    text = Path(path).read_text()
    m = re.search(r"def %s : List Byte := \[(.*?)\]" % name, text, re.S)
    return bytes(int(b, 16) for b in re.findall(r"0x([0-9a-fA-F]+)#8", m.group(1)))


def image_data_names(path=IMAGES):
    """program -> name of its data list (or None for `[]`), from `def <x>Image : Image := <code, data>`."""
    text = Path(path).read_text()
    out = {}
    for prog, img in IMAGE_NAME.items():
        m = re.search(r"def %s : Image := ⟨(\w+), (\[\]|\w+)⟩" % img, text)
        assert m and m.group(1) == CODE_LIST[prog], (prog, m and m.group(0))
        out[prog] = None if m.group(2) == "[]" else m.group(2)
    return out


def lean_facts(path=IMAGES):
    """The lengths and data bases the tree proves (`*_length`, `dataBase_*` theorems)."""
    text = Path(path).read_text()
    lens = {m.group(1): int(m.group(2)) for m in re.finditer(r"theorem (\w+)_length : \w+\.length = (\d+)", text)}
    bases = {m.group(1): int(m.group(2), 16) for m in
             re.finditer(r"theorem dataBase_(\w+) : Riscv\.dataBase \w+ = 0x([0-9a-f]+)", text)}
    return lens, bases


def autolayout_abbrevs(path=AUTOLAYOUT):
    """name -> int of every `abbrev NAME : BitVec 64 := 0x...#64` (ADDR_*, DATA_BASE, *_PC_*)."""
    text = Path(path).read_text()
    return {m.group(1): int(m.group(2), 16)
            for m in re.finditer(r"^abbrev (\w+) : BitVec 64 := 0x([0-9a-fA-F]+)#64", text, re.M)}


def autolayout_slices(path=AUTOLAYOUT):
    """[(prefix, name, image, address, first word, length, list name)] of every `codeAt_<P>_<name>` theorem."""
    text = Path(path).read_text()
    out = []
    pat = (r"theorem codeAt_(KG|SG|VF)_(\w+) : CodeAt (\w+) 0x([0-9a-f]+)#64 (\w+) := by\s*\n"
           r"\s*refine .*?\n\s*have h : \(\3\.code\.drop (\d+)\)\.take (\d+) = \5")
    for m in re.finditer(pat, text):
        out.append((m.group(1), m.group(2), m.group(3), int(m.group(4), 16), int(m.group(6)), int(m.group(7)),
                    m.group(5)))
    return out


def labels_by_prefix(abbrevs=None):
    """prefix -> {address: name} for the code labels (`KG_PC_name` -> name)."""
    abbrevs = autolayout_abbrevs() if abbrevs is None else abbrevs
    out = {p: {} for p in PREFIX.values()}
    for k, v in abbrevs.items():
        m = re.match(r"(KG|SG|VF)_PC_(\w+)$", k)
        if m:
            assert v not in out[m.group(1)], ("two labels at one address", k)
            out[m.group(1)][v] = m.group(2)
    return out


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
    if ins(ctx, word.to_bytes(4, "little"), 4, pc, buf, len(buf)) != 4:
        return None
    return " ".join(buf.value.decode().split())


def write_image(words, data, stem):
    Path(str(stem) + ".code").write_bytes(b"".join(w.to_bytes(4, "little") for w in words))
    Path(str(stem) + ".data").write_bytes(data)
