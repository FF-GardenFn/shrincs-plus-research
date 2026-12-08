"""Assemble the sparse 4,226-byte W2A RISC-V variant and the pinned 4,228-byte comparator."""
from pathlib import Path
import argparse,hashlib,json,struct,sys
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'packed'))
import base_images
# Avoid importing this module twice under the common name "images".
import importlib.util
spec=importlib.util.spec_from_file_location('packed_asm',ROOT/'packed/images.py');pa=importlib.util.module_from_spec(spec);spec.loader.exec_module(pa)
Asm=pa.Asm;J=base_images.J
ARCH=ROOT/'sources/golf-42da92d.tar.gz';PIN='382e6d9047fdd607c3c1beb8e3b19605150f28d1c2491384c0d65be185394e3b'
HIS=(1911,2378,2845,3312,3779)
def src_addr(offset):
    addr=128+offset
    if addr<2048:return 'zero',addr
    assert -2048<=addr-4096<2048
    return 't6',addr-4096
def load(a,reg,off):base,n=src_addr(off);a.i('lbu',reg,base,n)
def store(a,reg,off):base,n=src_addr(off);a.st('sb',reg,base,n)
def join(a,reg,work,shift):
    a.i('slli',work,work,shift);a.r('or',reg,reg,work)
def sign(a):
    a.li('t6',4096)
    load(a,'s3',17)
    for i in (1,2,3):load(a,'t1',17+i);join(a,'s3','t1',8*i)
    a.i('srli','t1','s3',5);store(a,'t1',17);a.i('srli','t1','s3',13);store(a,'t1',18)
    for j,off in enumerate(HIS):
        load(a,'t1',off);a.i('andi','t1','t1',127)
        a.i('srli','t0','s3',21+j);a.i('andi','t0','t0',1);a.i('slli','t0','t0',7)
        a.r('or','t1','t1','t0');store(a,'t1',off)
    for j in (0,1):load(a,'t1',4226+j);store(a,'t1',19+j)
    a.halt(0)
def verify(a):
    a.li('t6',4096);a.li('s9',8192);a.addr('s10','s9',64)
    load(a,'s3',17);load(a,'t1',18);join(a,'s3','t1',8);a.i('slli','s3','s3',5)
    for j,off in enumerate(HIS):
        load(a,'t1',off);a.i('srli','t0','t1',7);join(a,'s3','t0',21+j)
        a.i('andi','t1','t1',127);store(a,'t1',off)
    for j in (0,1):load(a,'t1',19+j);store(a,'t1',4226+j)
    a.li('t0',2);a.st('sd','t0','s9',0)
    for j in range(0,32,8):
        a.i('ld','t0','zero',j);a.st('sd','t0','s9',j+8)
    for j in (0,8):
        a.i('ld','t0','zero',128+j);a.st('sd','t0','s9',40+j)
    load(a,'t0',16);a.st('sb','t0','s9',56)
    # s3 is the aligned block base; use an independent 0..31 loop index.
    a.li('s4',0);a.label('scan')
    a.r('or','t1','s3','s4');a.st('sw','t1','s9',4);a.hash(64)
    a.i('lwu','t0','s10',0);a.i('slli','t0','t0',40);a.i('srli','t0','t0',40)
    a.i('sltiu','t0','t0',150);a.b('bne','t0','zero','found')
    a.i('addi','s4','s4',1);a.li('t1',32);a.b('bltu','s4','t1','scan',(32,'increment s4 to 32'));a.halt(1)
    a.label('found');a.r('or','s3','s3','s4')
    for j in range(4):
        if j:a.i('srli','s3','s3',8)
        store(a,'s3',17+j)
    # The exact fresh W2A main-entry state, with the expanded signature in place.
    for j in range(0,96,8):a.st('sd','zero','s9',j)
    for reg in ('t0','t1','t6','s3','s4','s9','s10','a0','a1','a2'):a.li(reg,0)
    a.j(197)
def make(out,baseout):
    ws=base_images.image_words(ARCH,PIN,(168,627,406));out.mkdir(parents=True,exist_ok=True);baseout.mkdir(parents=True,exist_ok=True)
    im={}
    for m,w in ws.items():
        def wordbytes(v):return struct.pack('<%dI'%len(v),*v)
        old=wordbytes(w);(baseout/(m+'.code')).write_bytes(old);(baseout/(m+'.data')).write_bytes(b'')
        a=Asm(len(w));v=list(w)
        if m=='sign':
            assert w[191:197]==[0x100293,0x513,0x73,0x100293,0x100513,0x73]
            v[191]=J(0,(len(w)-191)*4);sign(a)
        if m=='verify':
            assert w[0]==J(0,197*4);v[0]=J(0,len(w)*4);verify(a)
        v+=a.resolve();code=wordbytes(v);(out/(m+'.code')).write_bytes(code);(out/(m+'.data')).write_bytes(b'')
        if a.rows:(out/(m+'.asm')).write_text('\n'.join(f'{i+len(w):4} {word:08x}  {txt}' for i,(word,txt) in enumerate(a.rows))+'\n')
        im[m]={'base_words':len(w),'base_sha256':hashlib.sha256(old).hexdigest(),'image_bytes':len(code),'sha256':hashlib.sha256(code).hexdigest(),'adapter':a.stat()}
    ret={'base_commit':'42da92d6184cd277bb7800518eb042e8e748e4b5','s':4226,'algorithm_bytes':sum(m['image_bytes'] for m in im.values()),'images':im,'official_checker':False}
    (out/'manifest.json').write_text(json.dumps(ret,indent=2)+'\n');return ret
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=ROOT/'.cache/sparse-images');a=ap.parse_args()
    print(json.dumps(make(a.out,ROOT/'.cache/w2a-base'),indent=2))
