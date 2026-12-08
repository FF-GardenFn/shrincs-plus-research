"""Build the three challenge images. A layout check is part of extraction; no host code is scored."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, struct, subprocess, sys
from emit import emit

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"ref"))
from params import COUNTS, L, S, T
MODES=("keygen","sign","verify")
CACHE=ROOT/".cache/build"
IMAGES=ROOT/"rv/images"


def sections(elf):
    raw=elf.read_bytes()
    assert raw[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<H",raw,18)[0]==243
    entry,=struct.unpack_from("<Q",raw,24)
    start,=struct.unpack_from("<Q",raw,40)
    size,num,strings=struct.unpack_from("<HHH",raw,58)
    heads=[struct.unpack_from("<IIQQQQIIQQ",raw,start+i*size) for i in range(num)]
    st=heads[strings]; names=raw[st[4]:st[4]+st[5]]
    result={}
    for h in heads:
        name=names[h[0]:].split(b"\0",1)[0].decode()
        if h[2]&2 and h[5]:
            if name not in (".text",".data") or h[1]!=1:
                raise ValueError(f"unexpected allocated section {name}")
            result[name]=(h[3],raw[h[4]:h[4]+h[5]])
    return entry,result


def table_header():
    def fmt(i):
        assert 0 <= i < 1<<128
        return "{%dULL,%dULL}"%(i%2**64,i>>64)
    body=",\n".join("{"+",".join(map(fmt,row))+"}" for row in COUNTS[:L])
    (CACHE/"counts.h").write_text("static const Node counts[L][T+1]={\n"+body+"\n};\n")


def compile_image(mode, clang, link, bridge):
    n=MODES.index(mode)
    stem=CACHE/mode
    args=[clang,"--target=riscv64-unknown-elf","-march=rv64im","-mabi=lp64","-mcmodel=medany",
          "-msmall-data-limit=0","-mno-relax","-O2","-ffreestanding","-fno-builtin","-fno-strict-aliasing",
          "-fno-stack-protector","-fno-unwind-tables","-fno-asynchronous-unwind-tables",
          "-ffunction-sections","-fdata-sections","-I",str(CACHE),f"-DMODE={n}",str(ROOT/"rv/candidate.c")]
    if bridge:
        subprocess.run(args+["-S","-emit-llvm","-o",str(stem.with_suffix(".ll"))],check=True)
        emit(stem.with_suffix(".ll"),stem.with_suffix(".o"),os.getenv("SHRINCS_LLVM"))
    else:
        subprocess.run(args+["-c","-o",str(stem.with_suffix(".o"))],check=True)
    def link_at(base):
        script = ("ENTRY(entry)\nSECTIONS { .text 0x1000 : { KEEP(*(.start)) *(.text*) } "
                  f".data {base} : {{ *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) }} "
                  "/DISCARD/ : { *(.eh_frame*) *(.comment*) } }")
        lds=stem.with_suffix(".lds");lds.write_text(script)
        flags=["-flavor","gnu"] if "rust-lld" in Path(link).name else []
        subprocess.run([link,*flags,"-m","elf64lriscv","--no-relax","--gc-sections","-T",str(lds),
                        str(stem.with_suffix(".o")),"-o",str(stem.with_suffix(".elf"))],check=True)
        return sections(stem.with_suffix(".elf"))
    _,initial=link_at(0xe00000)
    base=((1<<24)-len(initial.get(".data",(0,b""))[1]))&~15
    entry,sec=link_at(base)
    start,code=sec[".text"];addr,data=sec.get(".data",(base,b""))
    assert start==entry==4096 and addr==base and len(code)%4==0
    assert base==((1<<24)-len(data))&~15 and len(code)+len(data)<1<<20
    assert 0x110000 < base-65536
    for ext,bs in (("code",code),("data",data)):
        (IMAGES/(mode+"."+ext)).write_bytes(bs)
    return dict(instructions=len(code)//4, data_bytes=len(data),data_base=base,
                image_bytes=len(code)+len(data), code_sha256=hashlib.sha256(code).hexdigest(),
                data_sha256=hashlib.sha256(data).hexdigest())


def main():
    global IMAGES
    ap=argparse.ArgumentParser(); ap.add_argument("--clang",default=os.getenv("CC","clang"))
    ap.add_argument("--out",type=Path,default=ROOT/".cache/rebuilt-images",help="output directory; committed images are not overwritten by default")
    ap.add_argument("--lld");ap.add_argument("--rust-llvm",action="store_true")
    a=ap.parse_args(); IMAGES=a.out.resolve()
    CACHE.mkdir(parents=True,exist_ok=True);IMAGES.mkdir(exist_ok=True)
    link=a.lld or shutil.which("ld.lld")
    if not link:
        root=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip())
        link=str(next((root/"lib/rustlib").glob("*/bin/rust-lld")))
    targets=subprocess.check_output([a.clang,"--print-targets"],text=True)
    bridge=a.rust_llvm or "riscv64" not in targets
    table_header()
    result={m:compile_image(m,a.clang,link,bridge) for m in MODES}
    manifest={"signature_bytes":S,"images":result,"algorithm_bytes":sum(c["image_bytes"] for c in result.values()),
              "layout":{"message":512,"secret_key":544,"public_key":576,"signature":640}}
    (IMAGES/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps(manifest,indent=2))

if __name__=="__main__": main()
