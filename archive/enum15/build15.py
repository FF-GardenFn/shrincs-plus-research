"""Build the public RV64IM arithmetic component; data is a reproducible 16-byte prefix-count array."""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from codec import K, NUM, data_bytes

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT/"rv"))
from emit import emit
spec = importlib.util.spec_from_file_location("enum15_elf",ROOT/"rv/build.py")
elfmod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(elfmod)
sys.path.pop(0)

def sha(x):
    return hashlib.sha256(x).hexdigest()

def build(out):
    cc=os.getenv("CC","clang")
    lld=os.getenv("LLD") or shutil.which("ld.lld")
    if not lld:
        rust=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
        lld=str(next((rust/"lib/rustlib").glob("*/bin/rust-lld")))
    table=data_bytes()
    assert len(table)==619712
    addr=2**24-len(table)
    header=""
    for l,n in zip((0,2),NUM):
        x=K*n
        header+=f"#define LIMIT{l} (((Wide){x>>64}ULL<<64)|{x%(1<<64)}ULL)\n"
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        d=Path(tmp)
        (d/"constants.h").write_text(header)
        args=[cc,"--target=riscv64-unknown-elf","-march=rv64im","-mabi=lp64","-mcmodel=medany",
              "-msmall-data-limit=0","-mno-relax","-Os","-ffreestanding","-fno-builtin","-fno-strict-aliasing",
              "-fno-vectorize","-fno-slp-vectorize","-fno-jump-tables","-fno-stack-protector",
              "-I",str(d),str(HERE/"unrank.c")]
        obj=d/"u.o"
        if "riscv64" not in subprocess.check_output([cc,"--print-targets"],text=True):
            ir=d/"u.ll"
            subprocess.run(args+["-S","-emit-llvm","-o",ir],check=True,timeout=25)
            ir.write_text(re.sub(r'"target-features"="[^"]*"','"target-features"="+m,-c,-relax"',ir.read_text()))
            emit(ir,obj,os.getenv("SHRINCS_LLVM"))
        else:
            subprocess.run(args+["-c","-o",obj],check=True,timeout=25)
        def link(base):
            script,exe=d/"u.lds",d/"u.elf"
            script.write_text("ENTRY(entry)\nSECTIONS { .text 4096 : { KEEP(*(.start)) *(.text*) } "+
                f".data {base} : {{ *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) }} counts = {addr}; "+
                "/DISCARD/ : { *(.eh_frame*) *(.comment*) } }\n")
            flags=["-flavor","gnu"] if "rust-lld" in Path(lld).name else []
            subprocess.run([lld,*flags,"-m","elf64lriscv","--no-relax","--gc-sections","-T",script,obj,"-o",exe],check=True,timeout=25)
            return elfmod.sections(exe)
        _,sec=link(0xe00000)
        pad=(len(sec.get(".data",(0,b""))[1])+15)//16*16
        ep,sec=link(addr-pad)
        at,code=sec[".text"]
        da,pre=sec.get(".data",(addr-pad,b""))
        assert at==ep==4096 and len(code)%4==0 and da==addr-pad and len(pre)<=pad
        data=pre+b"\x00"*(pad-len(pre))+table
        assert da==((2**24-len(data))&~15) and len(data)+len(code)<2**20
        assert sum(code[i:i+4]==b"\x73\0\0\0" for i in range(0,len(code),4))==1
        out.mkdir(parents=True,exist_ok=True)
        (out/"unrank.code").write_bytes(code)
        (out/"unrank.data").write_bytes(data)
        manifest=dict(scope="Arithmetic component only; there is no sign/verify image or challenge score for Enum15.",
                      isa="RV64IM",parent_revision="658f5ff29e11b5927e7de1d1346c38026dbace98",
                      code_bytes=len(code),data_bytes=len(data),table_bytes=len(table),
                      code_sha256=sha(code),data_sha256=sha(data),table_sha256=sha(table),
                      source_sha256={k:sha((HERE/k).read_bytes()) for k in ("codec.py","unrank.c","build15.py")},
                      data_base=da,table_base=addr,table_order="profile, remaining length, special allowance, suffix sum; UInt128 LE")
        (out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
        return manifest

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--out",type=Path,default=ROOT/".cache/enum15-image")
    print(json.dumps(build(p.parse_args().out),indent=2))
