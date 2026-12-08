"""Rebuild the isolated RV64IM four-layer WOTS recovery component (not a complete verifier)."""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from codec import RANGES, COUNTER_STATES, BUDGET, capacity
from screen import LAYERS, HIT

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"rv"))
from emit import emit
spec=importlib.util.spec_from_file_location("shared50_elf",ROOT/"rv/build.py")
elfmod=importlib.util.module_from_spec(spec);spec.loader.exec_module(elfmod)
sys.path.pop(0)

def sha(b):return hashlib.sha256(b).hexdigest()

def header():
    def arr(n,a):
        return "static const U "+n+"[]={"+",".join(str(x)+"ULL" for x in a)+"};"
    vals=[w**(L//2) for L,w,_ in LAYERS]
    tabs=[]
    for l in range(3):
        rs=RANGES[l+1:]
        tabs.append([capacity(rs,b) if len(rs)<=b<=BUDGET-1-l else 0 for b in range(51)])
    assert all(0<=x<2**64 for tab in tabs for x in tab)
    return ("#define START "+str(COUNTER_STATES)+"ULL\n"+
        "static const U tail[3][51]={"+",".join("{"+",".join(str(x)+"ULL" for x in tab)+"}" for tab in tabs)+"};\n"+
        "\n".join([arr("limits",RANGES),arr("rad",[w for _,w,_ in LAYERS]),
        arr("half",[L//2 for L,_,_ in LAYERS]),arr("targetSum",[v for _,_,v in LAYERS]),arr("boxes",vals),
        arr("pow64mod",[2**64%x for x in vals]),arr("limlo",[HIT*x%2**64 for x in vals]),
        arr("limhi",[HIT*x//2**64 for x in vals])])+"\n")

def build(out):
    cc=os.getenv("CC","clang")
    lld=os.getenv("LLD") or shutil.which("ld.lld")
    if not lld:
        rd=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
        lld=str(next((rd/"lib/rustlib").glob("*/bin/rust-lld")))
    bridge="riscv64" not in subprocess.check_output([cc,"--print-targets"],text=True)
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as wd:
        wd=Path(wd);inc=header();(wd/"caps.h").write_text(inc)
        args=[cc,"--target=riscv64-unknown-elf","-march=rv64im","-mabi=lp64","-mcmodel=medany",
              "-msmall-data-limit=0","-mno-relax","-Os","-ffreestanding","-fno-builtin","-fno-strict-aliasing",
              "-fno-vectorize","-fno-slp-vectorize","-fno-jump-tables","-fno-stack-protector","-I",str(wd),str(HERE/"search.c")]
        obj=wd/"rv.o"
        if bridge:
            ir=wd/"rv.ll";subprocess.run(args+["-S","-emit-llvm","-o",ir],check=True,timeout=25)
            ir.write_text(re.sub(r'"target-features"="[^"]*"', '"target-features"="+m,-c,-relax"',ir.read_text()))
            emit(ir,obj,os.getenv("SHRINCS_LLVM"))
        else:
            subprocess.run(args+["-c","-o",obj],check=True,timeout=25)
        def link(base):
            script=wd/"link.lds";elf=wd/"rv.elf"
            script.write_text("ENTRY(entry)\nSECTIONS { .text 4096 : { KEEP(*(.start)) *(.text*) } "+
                f".data {base} : {{ *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) }} "+
                "/DISCARD/ : { *(.eh_frame*) *(.comment*) } }\n")
            flags=["-flavor","gnu"] if "rust-lld" in Path(lld).name else []
            subprocess.run([lld,*flags,"-m","elf64lriscv","--no-relax","--gc-sections","-T",script,obj,"-o",elf],check=True,timeout=25)
            return elfmod.sections(elf)
        _,sec=link(0xe00000); base=(2**24-len(sec[".data"][1]))&~15
        ep,sec=link(base);at,code=sec[".text"];da,data=sec[".data"]
        assert ep==at==4096 and da==base and not len(code)%4 and base==(2**24-len(data))&~15
        (out/"recovery.code").write_bytes(code);(out/"recovery.data").write_bytes(data)
        manifest=dict(scope="Isolated WOTS counter recovery with four synthetic public child-root pairs; no complete signature verifier.",isa="RV64IM",
            table_sha256=sha(inc.encode()),source_sha256=sha((HERE/"search.c").read_bytes()),
            code_bytes=len(code),data_bytes=len(data),code_sha256=sha(code),data_sha256=sha(data))
        (out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
        return manifest

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--out",type=Path,default=ROOT/".cache/shared50-image")
    print(json.dumps(build(p.parse_args().out),indent=2))
