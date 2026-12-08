"""Pilot execution driver; exact RV costs. Portable host SHA, optional scripted oracle."""
import ctypes as C
from pathlib import Path
import subprocess
import sys
import build

U,B=C.c_uint64,C.c_ubyte
CB=C.CFUNCTYPE(None,C.c_void_p,C.c_uint,C.c_void_p)
MASK=2**64-1
class State(C.Structure):
    _fields_=[("x",U*32)]+[(k,U) for k in "pc steps cycles blocks calls".split()]


def library(tmp):
    if sys.byteorder!="little": raise RuntimeError("little-endian host required")
    lib=Path(tmp)/"wordrunner.so"
    extra=[] if sys.platform=="darwin" else ["-lcrypto"]
    subprocess.run(["cc","-std=c11","-O2","-Wall","-Wextra","-Werror","-shared","-fPIC",
                    str(build.HERE/"run_words.c"),str(build.HERE/"test_sha.c"),"-o",str(lib),*extra],check=True)
    so=C.CDLL(str(lib))
    so.run_words.argtypes=[C.POINTER(C.c_uint32),C.c_uint,C.POINTER(B),C.POINTER(State),U,U,CB]
    so.first_draw.argtypes=[C.c_char_p,C.c_char_p,U,U,C.POINTER(C.c_uint),C.POINTER(C.c_uint)]
    return so


class VM:
    def __init__(self,so,im,data):
        self.im,self.so=im,so
        self.words=(C.c_uint32*len(im.words))(*im.words)
        self.mem=(B*(1<<24))()
        self.s=State()
        self.s.pc=0x1000
        self.s.x[2]=((1<<24)-len(data))&~15
        self.put(self.s.x[2],data)

    def put(self,addr,data):
        self.mem[addr:addr+len(data)]=data

    def get(self,addr,n):
        return bytes(self.mem[addr:addr+n])

    def run(self,stop=MASK,h="sha",expect=2):
        errors=[]
        def cb(src,n,dst):
            try:
                a=h(C.string_at(src,n))
                assert len(a)==32
                C.memmove(dst,a,32)
            except Exception as e:
                if not errors: errors.append(e)
        backend=(h if isinstance(h,CB) else C.cast(self.so.sha_answer,CB) if h=="sha" else
                 CB(cb) if h else CB())
        code=self.so.run_words(self.words,len(self.words),self.mem,C.byref(self.s),stop,2**36,backend)
        if errors: raise errors[0]
        assert code==expect,(self.im.name,hex(self.s.pc),code,expect)
        return self
