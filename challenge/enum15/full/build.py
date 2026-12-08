"""Link complete Enum15 images; retain the public forest, WOTS chain and tree routines of #338."""
import argparse
import importlib.util
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from parent import HERE,ROOT,REV,PIN,sha,load

sys.path.insert(0,str(HERE.parent))
from codec import data_bytes,NUM,K
sys.path.insert(0,str(ROOT/"rv"))
from emit import emit
spec=importlib.util.spec_from_file_location("full_elf",ROOT/"rv/build.py")
elfmod=importlib.util.module_from_spec(spec);spec.loader.exec_module(elfmod)
from listing import symbols
sys.path.pop(0)

def jump(at,target):
    off=target-at
    assert not off%4 and -(1<<20)<=off<1<<20
    return ((off>>20&1)<<31)|((off>>1&1023)<<21)|((off>>11&1)<<20)|((off>>12&255)<<12)|0x6f

def shift(rd,r,n,right=False):
    return (n<<20)|(r<<15)|((5 if right else 1)<<12)|(rd<<7)|0x13
def ore(rd,a,b):
    return b<<20|a<<15|6<<12|rd<<7|0x33

def build(out):
    ims=load()
    table=data_bytes()
    assert len(table)==619712
    header="".join(f"#define LIMIT{i} (((Wide){K*n>>64}ULL<<64)|{(K*n)%2**64}ULL)\n" for i,n in zip([0,2],NUM))
    cc=os.environ.get("CC","clang")
    lld=os.environ.get("LLD") or shutil.which("ld.lld")
    if not lld:
        rust=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
        lld=str(next((rust/"lib/rustlib").glob("*/bin/rust-lld")))
    bridge="riscv64" not in subprocess.check_output([cc,"--print-targets"],text=True)
    out.mkdir(exist_ok=True,parents=True)
    result={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        d=Path(temp);(d/"constants.h").write_text(header)
        for role,(parent,old,labels) in ims.items():
            edits={}
            data=old
            if role=="keygen":
                code=parent
            else:
                sg=role=="sign"
                hdr=4096+len(parent)
                source=d/(role+".c")
                stub=("addi sp,sp,-16\\nsd ra,8(sp)\\n"+("mv a1,s6" if sg else "lui a1,8")+"\\ncall full_decode\\n"
                      "srli a2,a0,6\\nsrli a1,a0,1\\nandi a1,a1,31\\nandi a0,a0,1\\nld ra,8(sp)\\naddi sp,sp,16\\nret")
                source.write_text('#include "adapter.c"\n__attribute__((naked,used,section(".enum_stub"))) void decode_stub(void){'+
                                  '__asm__ volatile("'+stub+'");}\n')
                args=[cc,"--target=riscv64-unknown-elf","-march=rv64im","-mabi=lp64","-mcmodel=medany",
                      "-msmall-data-limit=0","-mno-relax","-O2","-ffreestanding","-fno-builtin","-fno-strict-aliasing",
                      "-fno-vectorize","-fno-slp-vectorize","-fno-jump-tables","-fno-stack-protector","-fno-unwind-tables",
                      "-fno-asynchronous-unwind-tables","-ffunction-sections","-fdata-sections",
                      f"-DPACK={int(sg)}","-I",d,"-I",HERE,source]
                obj=d/(role+".o")
                if bridge:
                    ir=d/(role+".ll");subprocess.run([*args,"-S","-emit-llvm","-o",ir],check=True,timeout=25)
                    ir.write_text(re.sub(r'"target-features"="[^"]*"','"target-features"="+m,-c,-relax"',ir.read_text()))
                    emit(ir,obj,os.getenv("SHRINCS_LLVM"))
                else:subprocess.run([*args,"-c","-o",obj],check=True,timeout=25)
                def link(da):
                    script,elf=d/"link.lds",d/(role+".elf")
                    script.write_text(f"ENTRY(decode_stub)\nSECTIONS {{ .text {hdr} : {{ KEEP(*(.enum_stub)) KEEP(*(.text.full_wire)) *(.text*) }} "+
                         f".data {da} : {{ *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) }} counts = {da-len(table)}; "+
                         "/DISCARD/ : { *(.start) *(.eh_frame*) *(.comment*) } }\n")
                    flags=["-flavor","gnu"] if "rust-lld" in Path(lld).name else []
                    subprocess.run([lld,*flags,"-m","elf64lriscv","--no-relax","--gc-sections","-T",script,obj,"-o",elf],
                                   check=True,timeout=25)
                    return elfmod.sections(elf),symbols(elf.read_bytes())
                (_,secs),_=link(0xf00000)
                pad=(len(secs.get(".data",(0,b""))[1])+15)&~15
                da=2**24-pad
                (ep,secs),sym=link(da)
                entry,extra=secs[".text"];dp,ro=secs.get(".data",(da,b""))
                assert ep==entry==hdr and dp==da and len(ro)<=pad
                names={n:a for a,n in sym.items()}
                assert names["decode_stub"]==hdr
                # The parent gamma selector addresses the table through entry SP. It stays at official dataBase.
                data=old+table+ro+bytes(pad-len(ro))
                assert not len(old)%16 and not len(data)%16 and 2**24-len(data)+len(old)==da-len(table)
                w=list(struct.unpack("<%dI"%(len(parent)//4),parent))
                def patch(pc,expect,new):
                    idx=(pc-4096)//4
                    assert w[idx]==expect,(role,hex(pc),hex(w[idx]),hex(expect))
                    w[idx]=new
                    edits[f"0x{pc:04x}"]=[f"{expect:08x}",f"{new:08x}"]
                target=labels["decode_wots"]
                patch(target,0x00751293,jump(target,ep))
                wp=labels["pack_sig" if sg else "unpack_sig"]
                patch(wp,0xff010113,jump(wp,names["full_wire"]))
                if sg:
                    # a5 is bits 64..127 of the normalized sibling. Its carry is bits 42..56 of this limb.
                    patch(0x13a0,0x00719293,shift(22,15,7))
                    patch(0x13a4,0x00003337,shift(22,22,49,True))
                    patch(0x13a8,0xc0030313,jump(0x13a8,0x13c0))
                    patch(0x14bc,0x00000513,0x00000013)  # propagate the packer's return code
                else:
                    # a4/a5 hold the 106 low bits; a6 is the base-67 high digit, t5 the digest carry.
                    patch(0x14d8,0x070d3e03,shift(28,16,57))
                    patch(0x14dc,0x030e0e33,shift(29,30,42))
                    patch(0x14e0,0x01ee0e33,ore(15,15,28))
                    patch(0x14e4,0x078d3e83,ore(15,15,29))
                    patch(0x14e8,0x04300393,0x00000813)
                    patch(0x14ec,0x03900293,jump(0x14ec,0x1508))
                code=struct.pack("<%dI"%len(w),*w)+extra
            assert len(code)%4==0 and len(code)+len(data)<1<<20
            (out/(role+".code")).write_bytes(code);(out/(role+".data")).write_bytes(data)
            result[role]=dict(code_bytes=len(code),data_bytes=len(data),code_sha256=sha(code),data_sha256=sha(data),
                              parent_code_sha256=sha(parent),parent_data_sha256=sha(old),changed_parent_words=edits)
    m=dict(signature_bytes=2891,images=result,
           algorithm_bytes=sum(r["code_bytes"]+r["data_bytes"] for r in result.values()),
           parent_revision=REV,parent_archive_sha256=PIN,table_sha256=sha(table),
           source_sha256={p.name:sha(p.read_bytes()) for p in (HERE/"build.py",HERE/"parent.py",HERE/"adapter.c",HERE.parent/"unrank.c",HERE.parent/"codec.py")},
           official_checker=False,official_score=None)
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path,default=ROOT/".cache/enum15-full")
    m=build(p.parse_args().out);print("RV64IM full images:",{k:(x["code_bytes"],x["data_bytes"]) for k,x in m["images"].items()})
