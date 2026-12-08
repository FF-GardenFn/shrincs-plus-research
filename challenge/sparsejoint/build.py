"""Join each freestanding wire adapter to the byte-identical #270 cryptographic core."""
import argparse, hashlib, json, os, shutil, struct, subprocess, sys
from pathlib import Path
from parent import HERE,ROOT,REV,get_images,save
def imm(rd,rs,v):
    assert -2048<=v<2048
    return ((v&4095)<<20)|(rs<<15)|(rd<<7)|19
sys.path.insert(0,str(ROOT/'rv'))
from emit import emit
# Import the pinned ELF reader under its own name; this script is also named build.py.
import importlib.util, re
_spec=importlib.util.spec_from_file_location('sparsejoint_elf',ROOT/'rv/build.py')
_elf=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(_elf)
sys.path.pop(0)
def sha(b):return hashlib.sha256(b).hexdigest()
def jump(rd,idx,target):
    off=(target-idx)*4
    assert -(1<<20)<=off<1<<20
    return ((off>>20&1)<<31)|((off>>1&1023)<<21)|((off>>11&1)<<20)|((off>>12&255)<<12)|(rd<<7)|111
def wrapper(role,count,db,first):
    w=[0x00050463,0x73] if role=='sign' else []  # retain any failed parent exit
    call=count+len(w)+2
    w.extend([(256<<12)|(2<<7)|55,imm(10,0,80),jump(1,call,first)])
    if role=='sign':
        w.extend([imm(5,0,1),0x73])
    else:
        w.extend([0x00050663,imm(5,0,1),0x73])  # beq a0,zero,+12; otherwise HALT(a0)
        w.extend(imm(i,0,0) for i in range(1,32) if i!=2)
        hi=(db+2048)>>12;w.extend([(hi<<12)|(2<<7)|55,imm(2,2,db-(hi<<12))])
        w.append(imm(10,0,48))  # replay original verifier word 0
        w.append(jump(0,count+len(w),1))
    while (count+len(w))%4:w.append(imm(0,0,0))
    return w
def build(out):
    d=ROOT/'.cache/sparsejoint-build';d.mkdir(parents=True,exist_ok=True);out.mkdir(parents=True,exist_ok=True)
    im=save(d/'parent',get_images())
    cc=os.environ.get('CC','clang');link=os.environ.get('LLD') or shutil.which('ld.lld')
    if not link:
        r=Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())
        link=str(next((r/'lib/rustlib').glob('*/bin/rust-lld')))
    bridge='riscv64' not in subprocess.check_output([cc,'--print-targets'],text=True)
    manifest={'parent_revision':REV,'signature_bytes':2927,'official_score':None,'images':{}}
    for role in ('keygen','sign','verify'):
        raw=(im/(role+'.code')).read_bytes();dat=(im/(role+'.data')).read_bytes()
        ws=list(struct.unpack('<%dI'%(len(raw)//4),raw));n=len(ws)
        if role!='keygen':
            site=7 if role=='sign' else 0
            assert ws[site]==(0x73 if role=='sign' else imm(10,0,48))
            ws[site]=jump(0,site,n)
            first=n+len(wrapper(role,n,1<<24,n))
            stem=d/role
            args=[cc,'--target=riscv64-unknown-elf','-march=rv64im','-mabi=lp64','-mcmodel=medany',
                  '-msmall-data-limit=0','-mno-relax','-Os','-ffreestanding','-fno-builtin','-fno-strict-aliasing',
                  '-fno-vectorize','-fno-slp-vectorize','-fno-jump-tables','-fno-stack-protector','-fno-unwind-tables',
                  '-fno-asynchronous-unwind-tables','-ffunction-sections','-fdata-sections',f'-DENCODE={int(role=="sign")}',str(HERE/'adapter.c')]
            obj=stem.with_suffix('.o')
            if bridge:
                ir=stem.with_suffix('.ll');subprocess.run(args+['-S','-emit-llvm','-o',ir],check=True)
                # Keep the requested ISA; Apple Clang prints newer disabled extensions Rust LLVM does not know.
                ir.write_text(re.sub(r'"target-features"="[^"]*"', '"target-features"="+m,-c,-relax"',ir.read_text()))
                emit(ir,obj,os.getenv('SHRINCS_LLVM'))
            else:subprocess.run(args+['-c','-o',obj],check=True)
            def link_at(db):
                script=stem.with_suffix('.lds');elf=stem.with_suffix('.elf')
                script.write_text(f'ENTRY(entry)\nSECTIONS {{ .text {4096+4*first} : {{ KEEP(*(.start)) *(.text*) }} .data {db} : {{ *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) }} /DISCARD/ : {{ *(.eh_frame*) *(.comment*) }} }}\n')
                flags=['-flavor','gnu'] if 'rust-lld' in Path(link).name else []
                subprocess.run([link,*flags,'-m','elf64lriscv','--no-relax','--gc-sections','-T',script,obj,'-o',elf],check=True)
                return _elf.sections(elf)
            db=((1<<24)-len(dat))&~15
            ep,sec=link_at(db);at,sb=sec['.text']
            # Parent data and SP must retain their exact addresses. The adapter has no data section.
            assert '.data' not in sec and at==ep==4096+4*first and not len(sb)%4
            ws+=wrapper(role,n,db,first);assert len(ws)==first
            raw=struct.pack('<%dI'%len(ws),*ws)+sb
        (out/(role+'.code')).write_bytes(raw);(out/(role+'.data')).write_bytes(dat)
        manifest['images'][role]={'code_bytes':len(raw),'data_bytes':len(dat),'code_sha256':sha(raw),'data_sha256':sha(dat)}
    manifest['algorithm_bytes']=sum(r['code_bytes']+r['data_bytes'] for r in manifest['images'].values())
    (out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    return manifest
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=ROOT/'.cache/sparsejoint-build/images')
    print(json.dumps(build(p.parse_args().out),indent=2))
