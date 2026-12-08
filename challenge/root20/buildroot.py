"""Build Root20 against pinned #356 images; every changed parent word has a checked old value."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from model import HERE,ROOT,C,R,NUM,PROFILES,SLOTS,hr,size,table_bytes
sys.path.insert(0,str(ROOT/"enum15/gate16"))
from gateparent import PIN,REV,sha,load
from gatebuild import jump,elfmod,symbols,emit

def jal(at,to):return jump(at,to)|(1<<7)
def bne0(reg,at,to):
    d=to-at
    assert not d%2 and -4096<=d<4096
    return (d>>12&1)<<31|(d>>5&63)<<25|reg<<15|1<<12|(d>>1&15)<<8|(d>>11&1)<<7|0x63
def wide(v):return f"(((Wide){v>>64}ULL<<64)|{v%2**64}ULL)"
def header():
    sets=[("U","carries",C),("U","radctr",R),("unsigned","sums",[p[2] for p in PROFILES]),("unsigned","sib",SLOTS),("unsigned short","radhi",[hr(i) for i in range(181)]),
          ("Wide","limit",[wide(489*v) for v in NUM]),("Wide","qsize",[wide(size(i)) for i in (*SLOTS,180)])]
    return "".join("static const "+t+" "+name+"[]={"+",".join(map(str,vs))+"};\n" for t,name,vs in sets)

def build(out):
    images=load();table=table_bytes();out.mkdir(parents=True,exist_ok=True)
    cc=os.environ.get("CC","clang");lld=os.environ.get("LLD") or shutil.which("ld.lld")
    if not lld:
        sdk=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
        lld=str(next((sdk/"lib/rustlib").glob("*/bin/rust-lld")))
    bridge="riscv64" not in subprocess.check_output([cc,"--print-targets"],text=True)
    result={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        d=Path(temp);(d/"parameters.h").write_text(header())
        for role,(parent,old,labels) in images.items():
            code,data=parent,old;edits={};public={}
            if role!="keygen":
                sg=role=="sign";hdr=4096+len(parent)
                stub="addi sp,sp,-16; sd ra,8(sp); "+("mv a1,s6" if sg else "lui a1,16")+"; call full_decode; srli a2,a0,6; srli a1,a0,1; andi a1,a1,31; andi a0,a0,1; ld ra,8(sp); addi sp,sp,16; ret"
                entry='__attribute__((naked,used,section(".entry"))) void decode_stub(void){__asm__ volatile("'+stub+'");}\n'
                if sg:entry+='__attribute__((naked,used)) void target_stub(void){__asm__ volatile("mv a0,gp; mv a1,a4; mv a2,a5; tail target_carry");}\n'
                src=d/(role+".c");src.write_text('#include "root.c"\n'+entry)
                args=[cc,"--target=riscv64-unknown-elf","-march=rv64im","-mabi=lp64","-mcmodel=medany","-msmall-data-limit=0","-mno-relax","-O2","-ffreestanding","-fno-builtin","-fno-strict-aliasing","-fno-vectorize","-fno-slp-vectorize","-fno-jump-tables","-fno-stack-protector","-fno-unwind-tables","-fno-asynchronous-unwind-tables","-ffunction-sections","-fdata-sections",f"-DPACK={int(sg)}","-I",d,"-I",HERE,src]
                o=d/(role+".o")
                if bridge:
                    ir=d/(role+".ll");subprocess.run([*args,"-S","-emit-llvm","-o",ir],check=True,timeout=25)
                    ir.write_text(re.sub(r'"target-features"="[^"]*"','"target-features"="+m,-c,-relax"',ir.read_text()))
                    emit(ir,o,os.getenv("SHRINCS_LLVM"))
                else:subprocess.run([*args,"-c","-o",o],check=True,timeout=25)
                def link(da):
                    ld,elf=d/"link.lds",d/(role+".elf")
                    entries=["full_wire"]+(["target_stub"] if sg else ["splice_carry","full_root"])
                    keep=" ".join("KEEP(*(.text."+k+"))" for k in entries)
                    ld.write_text(f"ENTRY(decode_stub)\nSECTIONS {{ .text {hdr} : {{ KEEP(*(.entry)) {keep} *(.text*) }} .data {da} : {{ *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) }} counts = {da-len(table)}; /DISCARD/ : {{ *(.eh_frame*) *(.comment*) }} }}")
                    flags=["-flavor","gnu"] if "rust-lld" in Path(lld).name else []
                    subprocess.run([lld,*flags,"-m","elf64lriscv","--no-relax","--gc-sections","-T",ld,o,"-o",elf],check=True,timeout=25)
                    return elfmod.sections(elf),symbols(elf.read_bytes())
                (_,secs),_=link(0xf00000);pad=(len(secs[".data"][1])+15)&~15;da=2**24-len(old)-pad
                (ep,secs),sym=link(da);entry,extra=secs[".text"];dp,ro=secs[".data"];public={n:a for a,n in sym.items()}
                assert ep==entry==hdr and da==dp and len(ro)<=pad and len(old)==10704
                data=table+ro+bytes(pad-len(ro))+old
                words=list(struct.unpack(f"<{len(parent)//4}I",parent))
                def patch(pc,expect,new):
                    i=(pc-4096)//4
                    assert words[i]==expect,(role,hex(pc),hex(words[i]),hex(expect))
                    edits[hex(pc)]=[f"{expect:08x}",f"{new:08x}"];words[i]=new
                wp=labels["pack_sig" if sg else "unpack_sig"];de=labels["decode_wots"]
                patch(wp,0xff010113,jump(wp,public["full_wire"]));patch(de,0x00751293,jump(de,ep))
                # Parent parameter block: same leaf chains and tree, new per-layer digit sums and counter caps.
                for j,(va,cp) in enumerate(zip((0x1524,0x1608,0x16ec,0x17d0),(0x1564,0x1648,0x1724,0x1808))):
                    off=0 if sg else 0xa4;pc=cp+off;oldval=(524,524,402,402)[j];v=PROFILES[j][2]
                    patch(va+off,(oldval<<20)|0x313,(v<<20)|0x313)
                    oldr=(1114882,1114882,1101883,1101883)[j];nr=R[j]
                    patch(pc,((oldr+2048)&~4095)|0x337,((nr+2048)&~4095)|0x337)
                    patch(pc+4,((oldr&4095)<<20)|0x30313,((nr&4095)<<20)|0x30313)
                if sg:
                    patch(0x13a0,0x00719293,jal(0x13a0,public["target_stub"]))
                    patch(0x13a4,0x00003337,0x00050b13);patch(0x13a8,0xc0030313,jump(0x13a8,0x13c0))
                    patch(0x14bc,0x00000513,0x00000013)
                else:
                    patch(0x14cc,0x00060f13,0x00060593);patch(0x14d0,0x00040513,0x00018513)
                    patch(0x14d4,0x189000ef,jal(0x14d4,public["splice_carry"]))
                    patch(0x14d8,0x070d3e03,bne0(10,0x14d8,0x155c));patch(0x14dc,0x030e0e33,jump(0x14dc,0x1510))
                    patch(0x1534,0x00001337,jal(0x1534,public["full_root"]))
                    patch(0x1538,0x20033283,bne0(10,0x1538,0x155c));patch(0x153c,0x02003383,jump(0x153c,0x1550))
                code=struct.pack(f"<{len(words)}I",*words)+extra
            assert len(code)+len(data)<1<<20 and not len(code)%4
            (out/(role+".code")).write_bytes(code);(out/(role+".data")).write_bytes(data)
            result[role]=dict(code_bytes=len(code),data_bytes=len(data),code_sha256=sha(code),data_sha256=sha(data),parent_code_sha256=sha(parent),parent_data_sha256=sha(old),changed_words=edits,symbols=public)
    m=dict(signature_bytes=2888,algorithm_bytes=sum(v["code_bytes"]+v["data_bytes"] for v in result.values()),parent_revision=REV,parent_archive_sha256=PIN,images=result,table_sha256=sha(table),parameters_header_sha256=sha(header().encode()),source_sha256={f:sha((HERE/f).read_bytes()) for f in ("root.c","buildroot.py","model.py")},official_score=None)
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n");return m
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path,default=ROOT/".cache/root20-images")
    m=build(p.parse_args().out);print("Root20 RV64IM",m["algorithm_bytes"],"program bytes")
