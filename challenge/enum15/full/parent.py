"""Extract exact public #338 RV images from the pinned Lean definitions, including the gamma tail."""
import hashlib
import json
import re
import struct
import tarfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
REV="658f5ff29e11b5927e7de1d1346c38026dbace98"
PIN="3bfa5219125a4291ea30df51c4083db8de7964ffe892573442b85eab84c62f97"
def sha(b):return hashlib.sha256(b).hexdigest()
def load():
    pin=json.loads((ROOT/"sources/PROMOTION-2892-338.json").read_text())
    archive=ROOT/"sources"/pin["archive"]
    assert pin["promoted"]==REV and sha(archive.read_bytes())==pin["archive_sha256"]==PIN
    pre=f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/"
    with tarfile.open(archive) as t:
        def source(path):return t.extractfile(pre+path).read().decode()
        images,sel,kg,layout=map(source,("Bgs4/Machine/Images.lean","Bgs4/D180GammaData.lean",
                                         "CompactKeygenBgs4/Compact.lean","Bgs4/Machine/AutoLayout.lean"))
    def words(s,label):
        m=re.search(r"def "+label+r" : List \(BitVec 32\) := \[(.*?)\n\]",s,re.S)
        assert m
        return [int(w,16) for w in re.findall(r"0x([0-9a-fA-F]+)#32",m[1])]
    assert images.count("] ++ gammaSelectCode.drop 2")==2
    gamma=words(images,"gammaSelectCode")[2:]
    data=int(re.search(r"def d180GammaPacked : Nat := 0x([0-9a-fA-F]+)",sel)[1],16).to_bytes(1744,"little")
    ims={}
    for role,k in [("keygen","KG"),("sign","SG"),("verify","VR")]:
        if role=="keygen":w,d=words(kg,"keygenCode"),b""
        else:w,d=words(images,role+"Code")+gamma,data
        c=struct.pack("<%dI"%len(w),*w)
        labels={tag:int(pc,16) for tag,pc in re.findall(r"def "+k+r"_PC_(\w+) : BitVec 64 := 0x([0-9a-fA-F]+)#64",layout)}
        ims[role]=(c,d,labels)
    assert sum(len(c)+len(d) for c,d,_ in ims.values())==pin["claim"]["A"]
    return ims

def listing(code):
    import ctypes as C,subprocess
    dll=C.CDLL(str(Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())/"lib/libLLVM.dylib"))
    for k in ("TargetInfo","Target","TargetMC","AsmPrinter","Disassembler"):getattr(dll,"LLVMInitializeRISCV"+k)()
    mk=dll.LLVMCreateDisasmCPUFeatures;mk.restype=C.c_void_p
    mk.argtypes=[C.c_char_p,C.c_char_p,C.c_char_p,C.c_void_p,C.c_int,C.c_void_p,C.c_void_p]
    ctx=mk(b"riscv64-unknown-elf",b"generic-rv64",b"+m,-c",None,0,None,None)
    f=dll.LLVMDisasmInstruction;f.restype=C.c_size_t
    f.argtypes=[C.c_void_p,C.c_char_p,C.c_uint64,C.c_uint64,C.c_char_p,C.c_size_t]
    for i in range(0,len(code),4):
        pc=4096+i;b=code[i:i+4];s=C.create_string_buffer(140)
        assert f(ctx,b,4,pc,s,len(s))==4
        yield pc,int.from_bytes(b,"little"),s.value.decode().strip()
if __name__=="__main__":
    import sys
    images=load()
    if len(sys.argv)==1:print({k:(len(c),len(d)) for k,(c,d,_) in images.items()})
    else:
        c,_,_=images[sys.argv[1]]
        for p,w,m in listing(c):
            if int(sys.argv[2],16)<=p<int(sys.argv[3],16):print(f"{p:04x} {w:08x} {m}")
