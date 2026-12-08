"""Public SHA-256 verifier for the 2,934-byte candidate. No signer, RV image, or expanded wire."""
import argparse
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import struct

M64=(1<<64)-1; M127=(1<<127)-1; M128=(1<<128)-1
C6=(4,5,5,6,7,7,11); C5=(5,6,7,8,10,13)
def book(c,a,b):
    def part(c,n):
        return [ds for ds in product(*(range(k+1) for k in c)) if sum(ds)==n]
    return [x+y for x in part(c[:3],a) for y in part(c[3:],b)]
BOOK6=book(C6,5,14);BOOK5=book(C5,8,16)
def fields(sig):
    if len(sig)!=2934:return None
    prefix=sig[:2912]
    nodes=[int.from_bytes(prefix[i:i+16],'little') for i in range(0,2912,16)]
    slots=(*range(5,81),*range(90,112),*range(122,142),*range(151,173))
    tail=int.from_bytes(sig[2912:],'little')
    z=(tail%2**82)<<140 | sum((nodes[i]>>127)<<j for j,i in enumerate(slots))
    if z>=3**140:return None
    for i in slots:
        z,t=divmod(z,3)
        nodes[i]=(nodes[i]&M127)|(t<<127)
    value=tail>>82
    rad=(9229,11628,11942,8001);ms=[]
    for r in rad:value,m=divmod(value,r);ms.append(m)
    for s in range(61):
        cap=min(2**22,30377*(148-s)); width=comb(s+3,3)*cap
        if value<width:break
        value-=width
    else:return None
    ordinal,f=divmod(value,cap)
    # Within a fixed sum use the three trailing partial sums as combinadic bars.
    hs=[];remaining=s
    for j in (3,2,1):
        v=next(x for x in range(remaining,-1,-1) if comb(x+j-1,j)<=ordinal)
        ordinal-=comb(v+j-1,j);hs.append(remaining-v);remaining=v
    hs.append(remaining)
    gs=[f]+[h*r+m for h,r,m in zip(hs,rad,ms,strict=True)]
    if any(g>=1<<b for g,b in zip(gs,(22,19,20,20,19),strict=True)):return None
    return nodes,[8*g for g in gs]

def verify(pk,msg,sig,trace=None,answer=None):
    if len(pk)!=16 or len(msg)!=32:return False
    parsed=fields(sig)
    if parsed is None:return False
    nodes,cs=parsed
    def query(ws):
        raw=struct.pack('<'+'Q'*len(ws),*ws)
        if trace is not None:trace.append(raw)
        return int.from_bytes(sha256(raw).digest() if answer is None else answer(raw),'little')
    def halves(v):return v&M64,(v>>64)&M64
    def trit(v):return (((v>>128)&M64)+(v>>192))%3
    def block(h,ta,x,y=0):return query((h,ta,*halves(x),*halves(y),0,0))
    def wide(h,ta,x,y=0):
        v=query((h,ta,*halves(x&M127),*halves(y&M127),x>>127,y>>127))
        return (v&M127)|(trit(v)<<127)
    def pair(i,x,y):return (y,x) if i&1 else (x,y)
    def chain(x,ta,base,shift,start,stop):
        for j in range(start,stop):x=wide(base|(j<<shift),ta,x)
        return x
    for f in range(cs[0],cs[0]+8):
        dg=query((3|(f<<8),0,*halves(nodes[0]),*struct.unpack('<4Q',msg)))
        a=(dg>>128)%2**52;b=(dg>>192)%2**51
        if dg%2**32<103840 and ((dg>>32)&511)<384 and a<7640**4 and b<7640**3*3150:break
    else:return False
    w0,w1=halves(dg)
    tree=(w1&511)|(((w0>>50)&1023)<<9)|(((w0>>41)&511)<<19)|(((w0>>32)&511)<<28)
    u=w0>>60; leaves=[(w1>>(9+6*i))&63 for i in range(7)]+[(w1>>51)&31]
    codes=[a//7640**i%7640 for i in range(4)]+[b//7640**i%7640 for i in range(3)]+[b//7640**3]
    cur=0
    for ri in reversed(range(8)):
        ow=leaves[ri-1] if ri else u; lf=leaves[ri]; cap=C5 if ri==7 else C6
        e=(BOOK5 if ri==7 else BOOK6)[codes[ri]]; dep=len(cap)-1
        start=54 if ri==7 else 5+7*ri; head=(ri<<8)|(ow<<12)
        gl=chain(nodes[start],tree,4|head|(lf<<18),24,cap[-1]-e[-1],cap[-1])
        cur=wide(8|head|(lf<<18),tree,gl,cur)
        for k in range(dep):
            d=dep-1-k; idx=lf>>k
            end=chain(cur,tree,12|head|(d<<18)|(idx<<21),28,0,cap[d])
            sib=chain(nodes[start+k+1],tree,12|head|(d<<18)|((idx^1)<<21),28,cap[d]-e[d],cap[d])
            cur=wide(16|head|(d<<18)|((idx//2)<<21),tree,*pair(idx,end,sib))
    cur&=M128
    for k in range(4):
        idx=u>>k;cur=block(20|((3-k)<<8)|((idx//2)<<12),tree,*pair(idx,cur,nodes[1+k]))&M128
    params=((55,21,670,9,512,60),(44,22,534,10,1024,90),(67,20,784,9,512,122),(46,22,587,9,384,151))
    for l,(w,n,t,h,leaf_count,start) in enumerate(params):
        lf=tree%2**h;tree>>=h;head=(l<<8)|(lf<<12)
        nl=n//2;nh=n-nl
        for c in range(cs[l+1],cs[l+1]+8):
            dg=block(36|head|(c<<24),tree,cur);lo,hi=halves(dg)
            if lo>=4*w**nl or hi>=w**nh or trit(dg)!=1:continue
            ds=[lo//w**j%w for j in range(nl)]+[hi//w**j%w for j in range(nh)]
            if sum(ds)==t:break
        else:return False
        ends=[chain(nodes[start+j],tree,24|head|(j<<24),32,d,w-1) for j,d in enumerate(ds)]
        frame=[28|head,tree]+[v for x in ends for v in halves(x&M127)]+[0]*(46-2*n)
        frame[46]=sum((x>>127)<<(2*j) for j,x in enumerate(ends))
        cur=query(frame)&M128
        for k in range(h):
            i=lf>>k;sib=nodes[start+n+k]
            if (i^1)>=(leaf_count+2**k-1)//2**k:
                if sib:return False
                continue
            cur=block(32|(l<<8)|((k+1)<<12)|((i//2)<<16),tree,*pair(i,cur,sib))&M128
    return cur.to_bytes(16,'little')==pk

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('public_key');p.add_argument('message');p.add_argument('signature',type=Path)
    a=p.parse_args();ok=verify(bytes.fromhex(a.public_key),bytes.fromhex(a.message),a.signature.read_bytes())
    print('accept' if ok else 'reject');raise SystemExit(not ok)
