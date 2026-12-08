"""Independent public verifier: build every BGS and WOTS hash frame from the mathematical scheme."""
import argparse, hashlib, itertools, struct
from functools import lru_cache
from pathlib import Path
from design import expand, fields

CAP=(2,3,4,4,5,4,5)
HEIGHT=(10,10,9,8);L=(22,22,20,20);W=(44,44,66,68);V=(444,444,588,577)
M128=(1<<128)-1; M129=(1<<129)-1
def le(x,n):return x.to_bytes(n,"little")
def nat(b):return int.from_bytes(b,"little")
def digits(x,b,n):return [(x//b**i)%b for i in range(n)]
@lru_cache(maxsize=1)
def codebook():
    # Independent lexicographic enumeration, not the RISC-V dynamic program.
    rows=[t for t in itertools.product(*(range(c+1) for c in CAP)) if sum(t)==11]
    assert len(rows)==4604
    return rows
def sha_oracle(q):return hashlib.sha256(q).digest()
def frame(kind,layer,word1,idx,sub,step,nodes,blocks=1):
    hi=sum((v>>128)<<i for i,v in enumerate(nodes))
    header=kind<<8|layer<<12|idx<<16|sub<<28|step<<33|hi<<40
    b=struct.pack("<QQ",header,word1)+b"".join(le(v&M128,16) for v in nodes)
    assert len(b)<=64*blocks
    return b.ljust(64*blocks,b"\0")
def verify(pk,msg,sig,oracle=sha_oracle,transcript=None):
    if len(pk)!=16 or len(msg)!=32:return False
    full=expand(sig)
    if full is None:return False
    ctr,*ct=fields(full);nonce=full[:16];hi=nat(full[2944:2967])
    nodes=[nat(full[16+i*16:32+i*16])|((hi>>i)&1)<<128 for i in range(183)]
    def ask(q):
        assert len(q)>0 and len(q)%64==0
        if transcript is not None:transcript.append(q)
        ans=oracle(q);assert len(ans)==32
        return nat(ans)
    def node(*args):return ask(frame(*args))&M129
    a=ask(le(3|(ctr<<32),8)+nonce+msg+bytes(8))
    gate,pos=a%2**27,(a>>27)%2**37
    ranks=[(a>>i)%2**64 for i in (128,192)]
    if gate>=2254 or max(ranks)>=41056*4604**4:return False
    u=(a>>112)%64;ls=digits((a>>64)%2**48,64,8)
    ranks=sum((digits(r,4604,4) for r in ranks),[])
    def sides(idx,x,y):return [y,x] if idx&1 else [x,y]
    root=None
    for s in reversed(range(8)):
        own=ls[s-1] if s else u
        addr=pos|(own<<48);idx=ls[s];cw=codebook()[ranks[s]]
        start=(7-s)*7;ns=nodes[start:start+7]
        def guard(depth,idx,k,e,x):
            for j in range(k,k+e):x=node(3,s,addr,idx,depth,j,[x])
            return x
        end=guard(6,idx,CAP[6]-cw[6],cw[6],ns[6])
        cur=node(4,s,addr,idx,0,0,[end] if root is None else [end,root])
        for j in reversed(range(6)):
            cur=guard(j,idx,0,CAP[j],cur)
            other=guard(j,idx^1,CAP[j]-cw[j],cw[j],ns[j])
            cur=node(5,s,addr,idx>>1,j,0,sides(idx,cur,other));idx>>=1
        root=cur
    idx=u
    for h,sib in enumerate(nodes[56:62]):
        root=node(6,0,pos,idx>>1,h,0,sides(idx,root,sib));idx>>=1
    at=62;rem=pos
    for l,(h,n,w,v,c) in enumerate(zip(HEIGHT,L,W,V,ct,strict=True)):
        tree,leaf=divmod(rem,2**h);rem=tree
        header=4|(l<<8)|(leaf<<12)|(c<<24)|((root>>128)<<48)
        ans=ask(le(header,8)+le(tree,8)+le(root&M128,16)+bytes(32))
        halves=[ans%2**64,(ans>>64)%2**64]
        if any(i>=w**(n//2) for i in halves):return False
        ds=digits(halves[0],w,n//2)+digits(halves[1],w,n//2)
        if sum(ds)!=v:return False
        ends=[]
        for ci,d in enumerate(ds):
            x=nodes[at];at+=1
            for step in range(w-1-d,w-1):x=node(0,l,tree,leaf,ci,step,[x])
            ends.append(x)
        root=node(1,l,tree,leaf,0,0,ends,6);idx=leaf
        for k in range(h):
            root=node(2,l,tree,idx>>1,k,0,sides(idx,root,nodes[at]));at+=1;idx>>=1
    assert at==183 and rem==0
    return root&M128==nat(pk)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("public_key",help="16 public bytes, hex")
    p.add_argument("message",help="32 message bytes, hex");p.add_argument("signature",type=Path);a=p.parse_args()
    ok=verify(bytes.fromhex(a.public_key),bytes.fromhex(a.message),a.signature.read_bytes())
    print("verified" if ok else "rejected");raise SystemExit(0 if ok else 1)
