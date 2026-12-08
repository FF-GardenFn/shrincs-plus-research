"""Build Match15 from the verified compact #370 words, with every edit preconditioned."""
import argparse,json,os,re,shutil,struct,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"upperpad"))
from parent import sh,parent
sys.path.insert(0,str(ROOT/"enum15/gate16"))
from gatebuild import jump,elfmod,symbols,emit
def stub(name,asm):
    return '__attribute__((used,naked)) void '+name+'(void){__asm__ volatile("'+asm+'");}\n'
def build(out):
    ims,pin=parent();out.mkdir(parents=True,exist_ok=True)
    cc=os.environ.get("CC","clang");lld=os.environ.get("LLD") or shutil.which("ld.lld")
    if not lld:
        rust=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
        lld=str(next((rust/"lib/rustlib").glob("*/bin/rust-lld")))
    bridge="riscv64" not in subprocess.check_output([cc,"--print-targets"],text=True)
    res={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        d=Path(temp)
        ctl=json.loads((ROOT/"upperpad/images/manifest.json").read_bytes())
        helpers=(ROOT/"upperpad/pad.c").read_bytes()
        assert sh(helpers)==ctl["source_sha256"]["pad.c"]
        mark=b"static U grind(unsigned side){"
        assert helpers.count(mark)==1
        (d/"compact-helpers.h").write_bytes(helpers.split(mark)[0]+b"#endif\n")
        for role,(code,data,labs) in ims.items():
            kg=role=="keygen";sg=role=="sign";old=code
            if kg:code=b""
            pc0=4096+len(code);src=d/(role+".c");o=d/(role+".o");script=d/"link.lds";elf=d/(role+".elf")
            text='#include "match.c"\n'
            if kg:entry="make_cache";fns=[entry]
            elif sg:
                entry="make_cache";fns=[entry,"finish15","phys_sib","auth_start"]
                text+=stub("phys_sib","sltiu t0,s4,224; xori t0,t0,1; slli t0,t0,5; add t0,t0,s4; xori t0,t0,1; ret")
                text+=stub("auth_start","sltiu s6,s4,224; xori s6,s6,1; slli s6,s6,5; add s6,s6,s4; li s8,0; ret")
            else:
                entry="unpack15";fns=[entry,"phys_verify","restore_match"]
                assert labs["unpack_sig"]==0x2650
                text+=stub("unpack15","addi sp,sp,-16; sd ra,8(sp); call expand15; ld ra,8(sp); addi sp,sp,16; li t0,0x2650; jr t0")
                text+=stub("phys_verify","mv s7,s4; li t0,3; bne s1,t0,1f; sltiu t0,s4,224; xori t0,t0,1; slli t0,t0,5; add s7,s4,t0; 1: ret")
                text+=stub("restore_match","li t0,3; bne s1,t0,1f; li t0,8; bne s6,t0,1f; lui t0,0x7fff0; and t0,t3,t0; or a4,a4,t0; 1: addi t0,s3,-1; ret")
            src.write_text(text)
            args=[cc,"--target=riscv64-unknown-elf","-march=rv64im","-mabi=lp64","-mcmodel=medany","-msmall-data-limit=0","-mno-relax","-O2","-ffreestanding","-fno-builtin","-fno-strict-aliasing","-fno-vectorize","-fno-slp-vectorize","-fno-jump-tables","-fno-stack-protector","-fno-unwind-tables","-fno-asynchronous-unwind-tables","-ffunction-sections","-fdata-sections",f"-DKG={int(kg)}",f"-DSG={int(sg)}","-I",d,"-I",HERE,src]
            if bridge:
                ir=d/(role+".ll");subprocess.run([*args,"-S","-emit-llvm","-o",ir],check=True,timeout=25)
                ir.write_text(re.sub(r'"target-features"="[^"]*"','"target-features"="+m,-c,-relax"',ir.read_text()))
                emit(ir,o,os.getenv("SHRINCS_LLVM"))
            else:subprocess.run([*args,"-c","-o",o],check=True,timeout=25)
            keep=" ".join("KEEP(*(.text."+f+"))" for f in fns)
            # No compiler-generated data is needed. Parent data keeps the same address and sp.
            script.write_text(f"ENTRY({entry})\nSECTIONS {{ .text {pc0} : {{ {keep} *(.text*) }} .data 0xe00000 : {{ *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) *(.bss*) }} /DISCARD/ : {{ *(.eh_frame*) *(.comment*) }} }}")
            flags=["-flavor","gnu"] if "rust-lld" in Path(lld).name else []
            subprocess.run([lld,*flags,"-m","elf64lriscv","--no-relax","--gc-sections","-T",script,o,"-o",elf],check=True,timeout=25)
            ep,sc=elfmod.sections(elf);sym={n:i for i,n in symbols(elf.read_bytes()).items()}
            st,extra=sc[".text"];assert ep==sym[entry] and st==pc0 and (not kg or ep==st) and not sc.get(".data",(0,b""))[1],(role,ep,st,pc0,{k:(v[0],len(v[1]),v[1][:32].hex()) for k,v in sc.items() if k!=".text"})
            words=list(struct.unpack(f"<{len(code)//4}I",code));edits={}
            def patch(at,expected,w):
                i=(at-4096)//4;assert words[i]==expected,(role,hex(at),hex(words[i]),hex(expected))
                words[i]=w;edits[hex(at)]=[f"{expected:08x}",f"{w:08x}"]
            def call(at,expected,name,link=True):
                patch(at,expected,jump(at,sym[name])|(128 if link else 0))
            if sg:
                call(0x10b0,0x63c010ef,"make_cache");call(0x1430,0x001a4293,"phys_sib")
                patch(0x2da0,0x10000313,0x0e000313) # choose the *physical* opposite half
                call(0x31ec,0x00000c13,"auth_start")
                patch(0x3204,0x018a53b3,(0x018a53b3&~(31<<15))|(22<<15))
                call(0x1580,0x00100293,"finish15",False)
            elif not kg:
                call(0x1008,0x648010ef,"unpack15")
                call(0x2420,0x000a0b93,"phys_verify");call(0x2438,0xfff98293,"restore_match")
            result=struct.pack(f"<{len(words)}I",*words)+extra
            assert len(result)%4==0 and len(result)+len(data)<1<<20
            (out/(role+".code")).write_bytes(result);(out/(role+".data")).write_bytes(data)
            res[role]=dict(code_bytes=len(result),data_bytes=len(data),code_sha256=sh(result),data_sha256=sh(data),parent_code_sha256=sh(old),changed_words=edits,symbols={f:sym[f] for f in fns})
    m=dict(signature_bytes=2886,algorithm_bytes=sum(x["code_bytes"]+x["data_bytes"] for x in res.values()),parent_revision=pin["promoted"],parent_archive_sha256=pin["archive_sha256"],images=res,source_sha256={f:sh((HERE/f).read_bytes()) for f in ("match.c","buildmatch.py")},base_helpers_sha256=sh(helpers),parent_extractor_sha256=sh((ROOT/"upperpad/parent.py").read_bytes()),official_score=None)
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n");return m
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("out",type=Path);print(build(a.parse_args().out)["algorithm_bytes"])
