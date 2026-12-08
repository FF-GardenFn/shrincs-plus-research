"""Disassemble exact text words via local LLVM. ELF symbols label the development listing only."""
from pathlib import Path
import ctypes as C
import struct, subprocess, sys
ROOT=Path(__file__).resolve().parents[1]

def symbols(raw):
    off=struct.unpack_from("<Q",raw,40)[0];sz,num,_=struct.unpack_from("<HHH",raw,58)
    hs=[struct.unpack_from("<IIQQQQIIQQ",raw,off+i*sz) for i in range(num)]
    ans={}
    for h in hs:
        if h[1]!=2:continue
        st=hs[h[6]];names=raw[st[4]:st[4]+st[5]]
        for o in range(h[4],h[4]+h[5],h[9]):
            name,info,_,_,addr,span=struct.unpack_from("<IBBHQQ",raw,o)
            if info&15==2 and span:
                ans[addr]=names[name:].split(b"\0",1)[0].decode()
    return ans

def listing(name):
    sysroot=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
    dll=C.CDLL(str(sysroot/"lib/libLLVM.dylib"))
    for component in ("TargetInfo","Target","TargetMC","AsmPrinter","Disassembler"):
        getattr(dll,"LLVMInitializeRISCV"+component)()
    mk=dll.LLVMCreateDisasmCPUFeatures;mk.restype=C.c_void_p
    mk.argtypes=[C.c_char_p,C.c_char_p,C.c_char_p,C.c_void_p,C.c_int,C.c_void_p,C.c_void_p]
    context=mk(b"riscv64-unknown-elf",b"generic-rv64",b"+m,-c",None,0,None,None)
    if not context:raise RuntimeError("no RISC-V disassembler")
    ins=dll.LLVMDisasmInstruction;ins.restype=C.c_size_t
    ins.argtypes=[C.c_void_p,C.c_char_p,C.c_uint64,C.c_uint64,C.c_char_p,C.c_size_t]
    code=(ROOT/"rv/images"/(name+".code")).read_bytes()
    syms=symbols((ROOT/".cache/build"/(name+".elf")).read_bytes()); out=[]
    for i in range(0,len(code),4):
        pc=4096+i
        if pc in syms:out.append(f"\n{syms[pc]}:")
        buf=C.create_string_buffer(180);b=code[i:i+4]
        if ins(context,b,4,pc,buf,len(buf))!=4: raise ValueError(f"undecoded word at {pc}")
        out.append(f"{pc:06x} {int.from_bytes(b,'little'):08x}  {buf.value.decode().strip()}")
    return "\n".join(out)+"\n"

if __name__=="__main__":
    print(listing(sys.argv[1]),end="")
