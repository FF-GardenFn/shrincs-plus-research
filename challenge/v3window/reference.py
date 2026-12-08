"""Independent functional V3 verifier. Takes only the public key, message, and 2,942-byte wire."""
import argparse, hashlib, struct
from itertools import product
from pathlib import Path
from codec import bases,WINDOW
MASK64=(1<<64)-1;MASK128=(1<<128)-1;MASK129=(1<<129)-1
C6=(4,5,5,6,7,7,11);C5=(5,6,7,8,10,13)
W=(54,44,66,46);L=(21,22,20,22);SUM=(639,534,762,580);HEIGHT=(9,10,9,9);LEAVES=(512,1024,512,384)
def words(xs):return struct.pack('<'+'Q'*len(xs),*xs)
def codebook(c,a,b):
    parts=lambda cs,s:[x for x in product(*(range(v+1) for v in cs)) if sum(x)==s]
    left=parts(c[:3],a);right=parts(c[3:],b)
    return tuple(x+y for x in left for y in right)
BOOK6=codebook(C6,5,14);BOOK5=codebook(C5,8,16)
assert (len(BOOK6),len(BOOK5))==(7640,3150)
def oracle(q):return hashlib.sha256(q).digest()
def verify(pk,msg,short,answer=oracle,trace=None):
    if len(pk)!=16 or len(msg)!=32:return False
    data=bases(short)
    if data is None:return False
    prefix,(w02,w13,fts),cs=data
    def query(xs):
        raw=words(xs)
        if trace is not None:trace.append(raw)
        digest=answer(raw)
        if len(digest)!=32:raise ValueError('oracle must return 256 bits')
        return int.from_bytes(digest,'little')
    def at(off):return int.from_bytes(prefix[off:off+16],'little')
    def halves(x):return (x&MASK64,(x>>64)&MASK64)
    def block(h,ta,x,y=0):
        return query((h,ta,*halves(x),*halves(y),x>>128,y>>128))
    def pair(i,x,y):return (y,x) if i&1 else (x,y)
    def chain(x,ta,base,shift,start,stop):
        for t in range(start,stop):x=block(base|(t<<shift),ta,x)&MASK129
        return x
    for f in range(cs[0],cs[0]+WINDOW[0]):
        dg=query((3|(f<<8),0,*halves(at(0)),*struct.unpack('<4Q',msg)))
        a=(dg>>128)&((1<<52)-1);b=(dg>>192)&((1<<51)-1)
        if (dg&0xffffffff)<152000 and ((dg>>32)&511)<384 and a<7640**4 and b<7640**3*3150:break
    else:return False
    w0=dg&MASK64;w1=(dg>>64)&MASK64
    tree=(w1&511)|(((w0>>50)&1023)<<9)|(((w0>>41)&511)<<19)|(((w0>>32)&511)<<28)
    u=w0>>60;leaves=[(w1>>(9+6*i))&63 for i in range(7)]+[(w1>>51)&31]
    codes=[(a//7640**i)%7640 for i in range(4)]+[(b//7640**i)%7640 for i in range(3)]+[b//7640**3]
    cur=0
    for ri in reversed(range(8)):
        ow=leaves[ri-1] if ri else u;lf=leaves[ri];cap=C5 if ri==7 else C6
        e=(BOOK5 if ri==7 else BOOK6)[codes[ri]];dep=len(cap)-1
        highpos=49 if ri==7 else ri*7
        off=864 if ri==7 else 80+112*ri
        def bnode(j):return at(off+16*j)|(((fts>>(highpos+j))&1)<<128)
        head=(ri<<8)|(ow<<12);gl=chain(bnode(0),tree,4|head|(lf<<18),24,cap[-1]-e[-1],cap[-1])
        cur=block(8|head|(lf<<18),tree,gl,cur)&MASK129
        for k in range(dep):
            d=dep-1-k;idx=lf>>k
            end=chain(cur,tree,12|head|(d<<18)|(idx<<21),28,0,cap[d])
            sib=chain(bnode(k+1),tree,12|head|(d<<18)|((idx^1)<<21),28,cap[d]-e[d],cap[d])
            cur=block(16|head|(d<<18)|((idx//2)<<21),tree,*pair(idx,end,sib))&MASK129
    cur&=MASK128
    for k in range(4):
        idx=u>>k
        cur=block(20|((3-k)<<8)|((idx//2)<<12),tree,*pair(idx,cur,at(16+16*k)))&MASK128
    masks=(w02&((1<<21)-1),w13&((1<<22)-1),w02>>21,w13>>22)
    for l,(w,n,target,h,off) in enumerate(zip(W,L,SUM,HEIGHT,(960,1440,1952,2416),strict=True)):
        lf=tree%2**h;tree >>=h;head=(l<<8)|(lf<<12)
        for c in range(cs[l+1],cs[l+1]+WINDOW[l+1]):
            dg=block(36|head|(c<<24),tree,cur)
            lo,hi=halves(dg);nlo=n//2;nhi=n-nlo
            if lo>=w**nlo or hi>=w**nhi:continue
            ds=[lo//w**j%w for j in range(nlo)]+[hi//w**j%w for j in range(nhi)]
            if sum(ds)==target:break
        else:return False
        ends=[]
        for j,d in enumerate(ds):
            x=at(off+16*j)|(((masks[l]>>j)&1)<<128)
            ends.append(chain(x,tree,24|head|(j<<24),32,d,w-1))
        frame=[28|head,tree]+[y for x in ends for y in halves(x)]+[0]*(48-2-2*n)
        frame[46]=sum((x>>128)<<j for j,x in enumerate(ends));cur=query(frame)&MASK128
        for k in range(h):
            i=lf>>k;sib=at(off+16*(n+k))
            if (i^1) >= (LEAVES[l]+2**k-1)//2**k:
                if sib:return False
                continue
            cur=block(32|(l<<8)|((k+1)<<12)|((i//2)<<16),tree,*pair(i,cur,sib))&MASK128
    return cur.to_bytes(16,'little')==pk

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--public-key',required=True);p.add_argument('--message',required=True);p.add_argument('signature',type=Path)
    args=p.parse_args();ok=verify(bytes.fromhex(args.public_key),bytes.fromhex(args.message),args.signature.read_bytes())
    print('accept' if ok else 'reject');raise SystemExit(not ok)
