"""Assemble RV64IM adapters for the 30-byte trailer and five public bounded searches."""
import argparse, json, math, re, struct, sys
from pathlib import Path
from codec import *
from screen import HERE,ROOT,REV,PIN,W,L,SUM,sha,sources
sys.path.insert(0,str(ROOT/"wct42"))
from images import A,I,S as Store,B,J
sys.path.pop(0)

class Code(A):
    def __init__(self,start):
        super().__init__(start); self.jumps=[]
    def big(self,d,v):
        if 0<=v<1<<30: self.li(d,v);return
        assert 0<=v<1<<64
        bits=[]
        while v:bits.append(v%1024);v//=1024
        self.li(d,bits.pop())
        for b in reversed(bits):
            self.ri(1,d,d,10)
            if b:self.ri(0,d,d,b)
    def mem(self,load,d,i):
        assert 0<=i<32
        off=128+PREFIX-4096+i
        self.emit(I(3,4,d,31,off) if load else Store(0,31,d,off),f'{"lbu" if load else "sb"} x{d}, sig[{PREFIX+i}]')
    def ld(self,d,base,off):self.emit(I(3,3,d,base,off),f'ld x{d}, {off}(x{base})')
    def sd(self,d,base,off):self.emit(Store(3,base,d,off),f'sd x{d}, {off}(x{base})')
    def jump(self,label):self.jumps.append((len(self.w),label));self.emit(0,'j '+label)
    def jump_old(self,index):self.emit(J(0,4*(index-self.start-len(self.w))),f'j original {index}')
    def end(self):
        for i,f,a,b,n in self.fix:
            off=4*(self.labels[n]-i);assert -(1<<12)<=off<(1<<12);self.w[i]=B(f,a,b,off)
        for i,n in self.jumps:self.w[i]=J(0,4*(self.labels[n]-i))
        return self.w
    def low(self,d,x,bits):
        self.ri(1,d,x,64-bits);self.ri(5,d,d,64-bits)
    def choose(self,k):
        # x26 is n >= k-1. x29 receives n choose k, x30 is scratch; n <= 18.
        self.li(29,1)
        for j in range(k):
            self.ri(0,30,26,-j);self.rr(0,29,29,30,1)
        if k>1:self.li(30,math.factorial(k));self.rr(5,29,29,30,1)
    def fields(self,regs,widths):
        pos=0
        for r,w in zip(regs,widths,strict=True):self.get(r,pos,w);pos+=w
    def halt(self,rc):self.li(5,1);self.li(10,rc);self.emit(0x73,'HALT '+str(rc))

def orig():
    s=sources()['Images'];out={}
    for mode in ['keygen','sign','verify']:
        seq=s.split('def '+mode+'Code : List (BitVec 32) := [',1)[1].split(']',1)[0]
        assert re.fullmatch(r'(?:\s*0x[0-9a-f]{8}#32\s*,?)+\s*',seq)
        out[mode]=[int(x,16) for x in re.findall(r'0x([0-9a-f]{8})#32',seq)]
    assert sum(map(len,out.values()))*4==9496
    return out

def tail(mode,old):
    a=Code(len(old));a.li(31,4096)
    longregs=(8,13,9,14,15,16,11,12,17)
    shortregs=(8,9,12,11,13,14,15,16,17)
    if mode=='sign':
        a.fields(longregs,LONG_WIDTH)
        a.ri(1,17,17,16);a.rr(6,11,11,17);a.ri(5,11,11,3)
        a.li(27,0)
        for i,z in enumerate(RAD):
            r=13+i;a.ri(5,6,r,13);a.li(7,z)
            a.rr(5,18+i,6,7,1);a.rr(7,22+i,6,7,1)
            a.rr(0,27,27,18+i)
            a.low(r,r,13);a.ri(5,r,r,3 if i==0 else 2)
        a.li(26,15);a.br(6,26,27,'fail')
        a.li(27,0);a.li(17,0)
        for i in reversed(range(4)):
            a.rr(0,27,27,18+i);a.ri(0,26,27,3-i)
            a.choose(4-i);a.rr(0,17,17,29)
        for i in reversed(range(4)):
            a.li(30,RAD[i]);a.rr(0,17,17,30,1);a.rr(0,17,17,22+i)
        a.put(list(zip(shortregs,SHORT_WIDTH,strict=True)));a.halt(0)
    else:
        a.fields(shortregs,SHORT_WIDTH)
        a.big(28,MIX_LIMIT);a.br(7,17,28,'fail')
        for i,z in enumerate(RAD):
            a.li(30,z);a.rr(7,22+i,17,30,1);a.rr(5,17,17,30,1)
        a.li(26,18)
        for i,k in enumerate((4,3,2,1)):
            a.label('bar'+str(k));a.choose(k)
            a.br(7,17,29,'got'+str(k));a.ri(0,26,26,-1);a.jump('bar'+str(k))
            a.label('got'+str(k));a.ri(0,18+i,26,0);a.rr(0,17,17,29,32);a.ri(0,26,26,-1)
        for i,z in enumerate(RAD):
            if i<3:a.rr(0,18+i,18+i,19+i,32);a.ri(0,18+i,18+i,-1)
            a.li(29,z);a.rr(0,18+i,18+i,29,1);a.rr(0,18+i,18+i,22+i)
            a.ri(1,18+i,18+i,13);a.ri(1,13+i,13+i,3 if i==0 else 2)
            a.rr(6,13+i,13+i,18+i);a.li(29,1<<BITS[i+1]);a.br(7,13+i,29,'fail')
        a.ri(1,11,11,3);a.ri(5,17,11,16);a.low(11,11,16)
        a.put(list(zip(longregs,LONG_WIDTH,strict=True)))
        for r in range(6,32):a.li(r,0)
        a.emit(old[0],'replay original word 0');a.jump_old(1)
    a.label('fail');a.halt(1);a.end();return a

def probe(start,site,old_call):
    a=Code(start);save=(6,7,8,9,13,14,15,16,17,18,19,20)
    # x10,x12 are the parent's query and response pointers. x11=64 at both one-block calls.
    a.li(11,0x100000)
    for i,r in enumerate(save):a.sd(r,11,8*i)
    if site=='fts':
        a.li(13,8);a.li(14,256)
        a.li(16,152000);a.li(17,384);a.big(18,7640**4);a.big(19,7640**3*3150)
    else:
        a.li(14,1<<24);a.ld(15,10,0);a.ri(5,15,15,8);a.ri(7,15,15,15)
        for l in range(3):a.li(6,l);a.br(0,15,6,'config'+str(l))
        for l in (3,0,1,2):
            a.label('config'+str(l));a.li(13,WINDOW[l+1]);a.li(16,W[l]);a.li(17,SUM[l])
            a.big(18,W[l]**(L[l]//2));a.big(19,W[l]**(L[l]-L[l]//2));a.jump('ready')
        a.label('ready')
    a.li(11,64);a.label('try');a.emit(0x73,'HASH one block, retain answer')
    a.ld(6,12,0)
    if site=='fts':
        a.low(7,6,32);a.br(7,7,16,'miss')
        a.ri(5,7,6,32);a.ri(7,7,7,511);a.br(7,7,17,'miss')
        a.ld(7,12,16);a.low(7,7,52);a.br(7,7,18,'miss')
        a.ld(7,12,24);a.low(7,7,51);a.br(7,7,19,'miss')
    else:
        a.ld(7,12,8);a.br(7,6,18,'miss');a.br(7,7,19,'miss');a.li(8,0)
        a.label('digits');a.rr(7,9,6,16,1);a.rr(0,8,8,9);a.rr(5,6,6,16,1)
        a.rr(7,9,7,16,1);a.rr(0,8,8,9);a.rr(5,7,7,16,1)
        a.rr(6,9,6,7);a.br(1,9,0,'digits')
        a.br(1,8,17,'miss')
    a.jump('done');a.label('miss');a.ri(0,13,13,-1);a.br(0,13,0,'done')
    a.ld(6,10,0);a.rr(0,6,6,14);a.sd(6,10,0);a.jump('try')
    a.label('done');a.li(11,0x100000)
    for i,r in enumerate(save):a.ld(r,11,8*i)
    a.li(11,64);a.jump_old(old_call+1);a.end();return a

def build(out,core=None):
    original=orig();ims={m:w.copy() for m,w in original.items()}
    for m,pos in [('sign',805),('verify',704)]:
        assert ims[m][pos]==0x2ea00c93
        ims[m][pos]=I(19,0,25,0,762)
    def write(d,ws):
        d.mkdir(parents=True,exist_ok=True)
        for m,v in ws.items():
            (d/(m+'.code')).write_bytes(struct.pack('<%dI'%len(v),*v));(d/(m+'.data')).write_bytes(b'')
    if core:write(core,ims)
    regions={}
    for m,pos in [('sign',1215),('verify',0)]:
        old=ims[m];assert (m=='sign' and old[pos-2:pos+1]==[0x00100293,0x513,0x73]) or (m=='verify' and old[0]==0x00002fb7)
        a=tail(m,old);old[pos]=J(0,4*(len(old)-pos));old.extend(a.w);regions[m+'_tail']=[a.start,len(a.w)]
        if m=='verify':
            for site,pos in [('fts',76),('wots',773)]:
                assert old[pos]==0x73
                a=probe(len(old),site,pos);old[pos]=J(0,4*(len(old)-pos));old.extend(a.w);regions[site+'_probe']=[a.start,len(a.w)]
    write(out,ims)
    meta=dict(parent=REV,source_sha256=PIN,signature_bytes=2942,regions=regions,
        images={m:dict(words=len(v),sha256=sha((out/(m+'.code')).read_bytes())) for m,v in ims.items()},
        algorithm_bytes=sum(len(v)*4 for v in ims.values()),official_checker=False)
    (out/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n');return meta

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('--core',type=Path)
    a=p.parse_args();print(json.dumps(build(a.out,a.core)))
