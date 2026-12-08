"""Optional build adapter for macOS: lower Clang RV64 IR with Rust's installed LLVM C API."""
import ctypes as c
import subprocess
from pathlib import Path


def emit(ir, dest, libpath=None):
    if not libpath:
        root=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
        libpath=root/"lib/libLLVM.dylib"
    lib=c.CDLL(str(libpath))
    P, Str, I = c.c_void_p, c.c_char_p, c.c_int
    def fn(name, result, *args):
        f=getattr(lib,name);f.restype=result;f.argtypes=list(args);return f
    for name in ("TargetInfo","Target","TargetMC","AsmPrinter","AsmParser"):
        fn("LLVMInitializeRISCV"+name,None)()
    ctx=fn("LLVMContextCreate",P)()
    buf, mod, target, err = P(),P(),P(),Str()
    def checked(status):
        if status:
            raise RuntimeError((err.value or b"LLVM failed").decode(errors="replace"))
    checked(fn("LLVMCreateMemoryBufferWithContentsOfFile",I,Str,c.POINTER(P),c.POINTER(Str))(
        str(ir).encode(),c.byref(buf),c.byref(err)))
    checked(fn("LLVMParseIRInContext",I,P,P,c.POINTER(P),c.POINTER(Str))(
        ctx,buf,c.byref(mod),c.byref(err)))
    triple=b"riscv64-unknown-elf"
    checked(fn("LLVMGetTargetFromTriple",I,Str,c.POINTER(P),c.POINTER(Str))(
        triple,c.byref(target),c.byref(err)))
    machine=fn("LLVMCreateTargetMachine",P,P,Str,Str,Str,I,I,I)(
        target,triple,b"generic-rv64",b"+m,-c,-relax",2,1,0)
    if not machine: raise RuntimeError("RISC-V target unavailable")
    checked(fn("LLVMTargetMachineEmitToFile",I,P,P,Str,I,c.POINTER(Str))(
        machine,mod,str(dest).encode(),1,c.byref(err)))
    fn("LLVMDisposeTargetMachine",None,P)(machine)
    fn("LLVMDisposeModule",None,P)(mod)
    fn("LLVMContextDispose",None,P)(ctx)
