"""Assemble both public counter adapters; original images are literal words from the promotion."""
import argparse,hashlib,json,math,re,struct,sys,tarfile
from pathlib import Path
from wire import AT,RADICES,CAP,SIZE
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent;AR=ROOT/'sources/golf-407df77.tar.gz'
PIN='f89a4638dea34fe98d882b16610952a5fa1901c4b3c81c15c7d19e83e019fdfa'
sys.path.insert(0,str(ROOT/'packed'));from base_images import I,R,S,B,J
sys.path.pop(0)
def sha(x):return hashlib.sha256(x).hexdigest()
def originals():
    assert sha(AR.read_bytes())==PIN
    with tarfile.open(AR) as t:
        s=next(t.extractfile(m).read().decode() for m in t if m.name.endswith('/Wct5/Machine/Images.lean'))
    result={}
    for n,m in zip(('keygen','sign','verify'),(291,614,502),strict=True):
        part=s.split('def '+n+'Code : List (BitVec 32) := [',1)[1].split(']',1)[0]
        assert re.fullmatch(r'(?:\s*0x[0-9a-fA-F]{8}#32\s*,?)+\s*',part)
        ws=[int(x,16) for x in re.findall(r'0x([a-fA-F0-9]{8})#32',part)];assert len(ws)==m;result[n]=ws
    return result
class A:
    def __init__(self,start):self.start=start;self.w=[];self.names=[];self.labels={};self.fix=[]
    def emit(self,v,s):self.w.append(v);self.names.append(s)
    def label(self,n):assert n not in self.labels;self.labels[n]=len(self.w)
    def br(self,f,a,b,lab):self.fix.append((len(self.w),f,a,b,lab));self.emit(0,f'b{f}u x{a}, x{b}, {lab}')
    def end(self):
        for i,f,a,b,n in self.fix:
            off=4*(self.labels[n]-i);assert 0<off<4096;self.w[i]=B(f,a,b,off)
        return self.w
    def ri(self,f,d,a,n):
        assert -2048<=n<2048
        self.emit(I(19,f,d,a,n),f'{ {0:"addi",1:"slli",5:"srli",7:"andi"}[f]} x{d}, x{a}, {n}')
    def rr(self,f,d,a,b,ft=0):
        self.emit(R(ft,f,d,a,b),f'{ {(0,0):"add",(32,0):"sub",(1,0):"mul",(1,5):"divu",(1,7):"remu",(0,6):"or"}[ft,f]} x{d}, x{a}, x{b}')
    def li(self,d,v):
        assert 0<=v<1<<31
        if v<2048:self.ri(0,d,0,v);return
        hi=(v+2048)>>12;self.emit((hi<<12)|(d<<7)|0x37,f'lui x{d}, {hi}')
        if v!=(hi<<12):self.ri(0,d,d,v-(hi<<12))
    def mem(self,load,d,i):
        off=80+AT+i-4096;assert -2048<=off<2048 and 0<=i<19
        self.emit(I(3,4,d,31,off) if load else S(0,31,d,off),f'{"lbu" if load else "sb"} x{d}, sig[{AT+i}]')
    def get(self,d,start,width):
        i=start//8;off=start%8;n=(off+width+7)//8
        self.mem(True,d,i)
        for j in range(1,n):self.mem(True,6,i+j);self.ri(1,6,6,8*j);self.rr(6,d,d,6)
        if off:self.ri(5,d,d,off)
        if (8*n-off)>width:
            if width<=10:self.ri(7,d,d,2**width-1)
            else:self.ri(1,d,d,64-width);self.ri(5,d,d,64-width)
    def put(self,fields):
        assert sum(n for _,n in fields)%8==0
        for i in range(sum(n for _,n in fields)//8):
            pos=0;ready=False
            for r,width in fields:
                lo=max(pos,8*i);hi=min(pos+width,8*i+8)
                if lo<hi:
                    d=7 if ready else 6;shift=lo-pos
                    self.ri(5,d,r,shift) if shift else self.ri(0,d,r,0)
                    if hi-lo<8:self.ri(7,d,d,(1<<(hi-lo))-1)
                    if lo!=8*i:self.ri(1,d,d,lo-8*i)
                    if ready:self.rr(6,6,6,7)
                    ready=True
                pos+=width
            assert ready;self.mem(False,6,i)
def tail(mode,old):
    regs=list(range(13,19));a=A(len(old));a.li(31,4096);a.get(20,0,4)
    if mode=='sign':
        a.li(19,0);pos=4
        for r,width,rad in zip(regs,[28]+[24]*5,RADICES,strict=True):
            a.get(r,pos,width);pos+=width;a.ri(5,7,r,20);a.li(29,rad);a.br(7,7,29,'fail')
            if r!=13:a.rr(0,19,19,29,1)
            a.rr(0,19,19,7);a.ri(1,r,r,44);a.ri(5,r,r,44)
        a.put([(20,4),(19,20)]+[(r,20) for r in regs])
        a.emit(0x73,'HALT success')
    else:
        a.get(19,4,20);a.li(29,CAP);a.br(7,19,29,'fail')
        for j,r in enumerate(regs):a.get(r,24+20*j,20)
        # Consume least significant mixed-radix digits first. Operands are
        # unsigned, divisors 7 or 8; the last quotient is the FTS high field.
        for j in range(5,-1,-1):
            r=regs[j]
            if j==0:a.ri(1,7,19,20)
            elif RADICES[j]==8:
                a.ri(7,7,19,7);a.ri(5,19,19,3);a.ri(1,7,7,20)
            else:
                a.li(29,RADICES[j]);a.rr(7,7,19,29,1);a.rr(5,19,19,29,1);a.ri(1,7,7,20)
            a.rr(6,r,r,7)
        a.put([(20,4),(13,28)]+[(r,24) for r in regs[1:]])
        for r in sorted(set(regs+[6,7,19,20,29,31])):a.li(r,0)
        a.emit(old[0],'replay original word 0');at=len(old)+len(a.w);a.emit(J(0,4*(1-at)),'j original word 1')
    a.label('fail');a.li(5,1);a.li(10,1);a.emit(0x73,'HALT reject')
    a.end();return a
def generate(out,base):
    orig=originals();new={n:v.copy() for n,v in orig.items()};tails={}
    for n,hole in [('sign',208),('verify',0)]:
        old=orig[n];assert old[hole]==(0x73 if n=='sign' else 0x12b7)
        if n=='sign':assert old[206:208]==[0x100293,0x513]
        a=tail(n,old);new[n][hole]=J(0,4*(len(old)-hole));new[n]+=a.w;tails[n]=a
    meta={'source':'407df772d59e7586c6afce77e397b6d68ee1a542','archive_sha256':PIN,'signature_bytes':SIZE,'images':{}}
    for dest,ims in ((base,orig),(out,new)):
        dest.mkdir(exist_ok=True,parents=True)
        for n,ws in ims.items():
            b=struct.pack('<%dI'%len(ws),*ws);(dest/(n+'.code')).write_bytes(b);(dest/(n+'.data')).write_bytes(b'')
            if dest==out:
                meta['images'][n]={'words':len(ws),'bytes':len(b),'sha256':sha(b)}
                if n in tails:
                    a=tails[n];lines=[f'{i+a.start:4} {v:08x}  {s}' for i,(v,s) in enumerate(zip(a.w,a.names,strict=True))]
                    (dest/(n+'.asm')).write_text('\n'.join(lines)+'\n')
    meta['algorithm_bytes']=sum(x['bytes'] for x in meta['images'].values());(out/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n');return meta
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=ROOT/'.cache/rank42-rebuild');p.add_argument('--base',type=Path,default=ROOT/'.cache/wct42-base');a=p.parse_args();print(json.dumps(generate(a.out,a.base)))
