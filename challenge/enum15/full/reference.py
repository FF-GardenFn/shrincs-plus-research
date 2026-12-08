"""Standalone reference verifier for Enum15. Inputs are a public key, message and 2,891-byte signature.

No compiled RISC-V image, signer, suffix-count table or network dependency. D180's public selector is
the upstream uncompressed array; the RISC-V images independently decode the parent's gamma stream.
"""
import argparse
import hashlib
import struct
from functools import lru_cache
from pathlib import Path

CAP=(3,4,5,6,7,7,8)
RAD=(557441,557441,1101883,1101883)
NUM=(3322680921384263066808867597085975,3361878186677697584292042842708536)
PROFILE=((20,65,524,9),(20,65,524,9),(22,43,402,10),(22,43,402,9))
CARRY_SLOTS=(144,153,162,172)
M64=2**64-1;M128=2**128-1
LE=lambda n,b:n.to_bytes(b,"little")

def raw_width(i):
    if i==12:return 94
    if 12<i<141:return 122
    return 106 if i in CARRY_SLOTS else 121

def fields(sig):
    if len(sig)!=2891:return None
    wire=int.from_bytes(sig,"little")
    low=wire%2**1184
    ctr=[]
    for j,r in enumerate(RAD):
        low,k=divmod(low,r)
        ctr.append(k*2+((wire>>(23126+j))&1) if j<2 else k)
    nodes=[];pos=1184
    for i in range(181):
        w=raw_width(i);x=wire>>pos&((1<<w)-1);pos+=w
        if i!=12:
            low,h=divmod(low,141 if i<12 else 67)
            x+=h<<(122 if 12<i<141 else 121)
        nodes.append(x)
    assert pos==23126
    return None if low else (tuple(ctr),nodes)

def pack(ctr,nodes):
    if len(ctr)!=4 or len(nodes)!=181:raise ValueError("wire field lengths")
    mixed=0;raw=0;bits=0
    for i in reversed(range(181)):
        x=nodes[i];w=raw_width(i)
        if x<0:raise ValueError("negative node")
        if i==12:
            if x>=1<<94:raise ValueError("salt")
        else:
            r=141 if i<12 else 67
            h=x>>(122 if 12<i<141 else 121)
            if h>=r:raise ValueError("node outside canonical range")
            mixed=mixed*r+h
        raw=(raw<<w)|(x%2**w);bits+=w
    parity=0
    for j in reversed(range(4)):
        v=ctr[j]
        if not 0<=v<RAD[j]*(2 if j<2 else 1):raise ValueError("counter")
        if j<2:parity|=(v&1)<<j;v>>=1
        mixed=mixed*RAD[j]+v
    assert mixed<2**1184 and bits==21942
    return LE(mixed+(raw<<1184)+(parity<<23126),2891)

@lru_cache(None)
def selector():
    data=Path(__file__).with_name("d180-select.bin").read_bytes()
    assert len(data)==10704 and hashlib.sha256(data).hexdigest()==SELECT_SHA256
    return struct.unpack("<5352H",data)

@lru_cache(None)
def tally(caps,remaining,special=-1,room=0):
    if remaining<0 or remaining>sum(caps):return 0
    if not caps:return int(remaining==0)
    cap=caps[0];suffix=caps[1:]
    return sum(tally(suffix,remaining-d,special,room-(d==special))
               for d in range(min(remaining,cap)+1) if d!=special or room)

def word(caps,total,r,special=-1,room=0):
    """Lexicographic unranking by separate, direct counting; no prefix-sum or binary-search code."""
    acc=[]
    if not 0<=r<tally(caps,total,special,room):raise ValueError("rank")
    for i,m in enumerate(caps):
        for d in range(min(m,total)+1):
            b=room-(d==special)
            if b<0:continue
            ways=tally(caps[i+1:],total-d,special,b)
            if r<ways:
                acc.append(d);room=b;total-=d;break
            r-=ways
        else:raise ValueError("empty bucket")
    assert r==total==0
    return acc

def decode_wots(l,digest):
    u,c=divmod(digest%2**136,32768);n=NUM[l//2]
    if not 1<=u<=489*n:return None
    L,w,s,_=PROFILE[l]
    return word((w-1,)*L,s,(u-1)//489,w-2,1),c

def reduced(a,bits,rad):
    return (a%2**bits) + (((a>>128)&M64)%rad)*2**bits
def merkle(a):return reduced(a,120,134)
def chain(a):return reduced(a,121,134)
def step1(a):return reduced(a,121,141)
def sides(i,x,sib):return (sib,x) if i&1 else (x,sib)

def verify(pk,msg,sig,trace=None,stages=None):
    if len(pk)!=16 or len(msg)!=32:return False
    parsed=fields(sig)
    if parsed is None:return False
    counters,nodes=parsed
    def ask(b):
        if trace is not None:trace.extend(struct.pack("<I",len(b))+b)
        return int.from_bytes(hashlib.sha256(b).digest(),"little")
    def circuit(kind,l,w1,idx,sub,step,nds,blocks=1):
        hi=sum((v>>128)<<j for j,v in enumerate(nds))
        head=(kind<<8)|(l<<12)|(idx<<16)|(sub<<28)|(step<<33)|(hi<<40)
        b=struct.pack("<QQ",head,w1)+b"".join(LE(x&M128,16) for x in nds)
        assert len(b)<=blocks*64
        return ask(b.ljust(blocks*64,b"\x00"))
    a=ask(LE(3,8)+LE(nodes[12],16)+msg+bytes(8))
    w0,w1,w2,w3=((a>>(64*i))&M64 for i in range(4))
    pos=w0>>27; gate=(w0%(1<<27))|((w1>>51)<<27)
    if gate>=15441834 or max(w2,w3)>=22483*5352**4 or pos>=416*(1<<28):return False
    leaves=[w1>>(6*i)&63 for i in range(8)];owner0=(w1>>48)&7
    ranks=[(v//5352**i)%5352 for v in (w2,w3) for i in range(4)]
    root=None
    for l in range(7,-1,-1):
        owner=leaves[l-1] if l else owner0
        addr=pos|(owner<<48);idx=leaves[l];ds=word(CAP,16,selector()[ranks[l]])
        def guard(v,j,ix,start):
            for st in range(start,CAP[j]):
                a=circuit(3,l,addr,ix,j,st,[v])
                v=step1(a) if j==6 and st==0 else chain(a)
            return v
        x=guard(nodes[l],6,idx,8-ds[6])
        if root is not None:x=chain(circuit(4,l,addr,idx,0,0,[x,merkle(root)]))
        for j in range(5,-1,-1):
            left=guard(x,j,idx,0)
            right=guard(nodes[13+6*l+j],j,idx^1,CAP[j]-ds[j])
            root=circuit(5,l,addr,idx//2,j,0,sides(idx,left,right))
            x=chain(root);idx//=2
    idx=owner0
    for j in range(2):
        root=circuit(6,0,pos,idx//2,j,0,sides(idx,merkle(root),nodes[141+j]));idx//=2
    children=sides(idx,merkle(root),nodes[143])
    for l,(n,w,_,h) in enumerate(PROFILE):
        tree,lf=divmod(pos,2**h);pos=tree
        x,y=children
        head=4|(l<<8)|(lf<<12)|(counters[l]<<24)|((x>>128)<<48)|((y>>128)<<49)
        ans=ask(struct.pack("<QQ",head,tree)+LE(x&M128,16)+LE(y&M128,16)+bytes(16))
        val=decode_wots(l,ans)
        if val is None:return False
        ds,c=val
        if stages is not None:stages.append(dict(layer=l,counter=counters[l],carry=c,digits=ds))
        st=(48,67,86,107)[l]+13
        ws=nodes[st:st+n-1]
        sp=ds.index(w-2) if w-2 in ds else 0
        ws.insert(sp,nodes[8+l])
        ends=[]
        for j,(d,z) in enumerate(zip(ds,ws,strict=True)):
            for k in range(w-1-d,w-1):
                ans=circuit(0,l,tree,lf,j,k,[z])
                z=step1(ans) if k==0 else chain(ans)
            ends.append(z)
        root=circuit(1,l,tree,lf,0,0,ends,6)
        st=CARRY_SLOTS[l];auth=nodes[st:st+h];auth[0]|=c<<106
        idx=lf
        for j in range(h-int(l<3)):
            root=circuit(2,l,tree,idx//2,j,0,sides(idx,merkle(root),auth[j]));idx//=2
        if l<3:children=sides(idx,merkle(root),auth[-1])
    return (root&M128)==int.from_bytes(pk,"little")

SELECT_SHA256="0524c4f80144ef5ceb4f8f60ba4194699ed1abfe70a00261157fea4aac7790a4"
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("public_key");p.add_argument("message");p.add_argument("signature",type=Path);a=p.parse_args()
    ok=verify(bytes.fromhex(a.public_key),bytes.fromhex(a.message),a.signature.read_bytes())
    print("accepted" if ok else "rejected");raise SystemExit(0 if ok else 1)
