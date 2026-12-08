"""Independent public verifier for Gate16 + Enum15; no machine images or signer are required."""
import argparse
import hashlib
import struct
import sys
from pathlib import Path

FULL=Path(__file__).resolve().parents[1]/"full"
sys.path.insert(0,str(FULL))
from reference import (CAP, RAD, PROFILE, CARRY_SLOTS, M64, M128, LE, word, selector, merkle,
                       chain, step1, sides, decode_wots, fields as original_fields, pack as original_pack)

OFFSET=23005
PREFIX=(1<<OFFSET)-1

def expand(sig,c):
    if len(sig)!=2889 or not 0<=c<65536:raise ValueError("signature length or gate fragment")
    w=int.from_bytes(sig,"little")
    return LE(((w>>OFFSET)<<(OFFSET+16))+(c<<OFFSET)+(w&PREFIX),2891)

def project(sig):
    if len(sig)!=2891:raise ValueError("full wire length")
    w=int.from_bytes(sig,"little")
    return LE(((w>>(OFFSET+16))<<OFFSET)+(w&PREFIX),2889),(w>>OFFSET)%65536

def fields(sig):
    return original_fields(expand(sig,0)) if len(sig)==2889 else None

def pack(ctr,nodes):
    return project(original_pack(ctr,nodes))[0]

def verify(pk,msg,sig,trace=None,stages=None,gate_info=None):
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
    # The trial's high sixteen gate bits supply the missing low bits of its top sibling.
    if gate_info is not None:gate_info.update(position=pos,fragment=gate>>24,low24=gate%2**24)
    if gate%2**24>=15441834 or max(w2,w3)>=22483*5352**4 or pos>=416*(1<<28):return False
    nodes[180]|=gate>>24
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

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("public_key");p.add_argument("message");p.add_argument("signature",type=Path);a=p.parse_args()
    ok=verify(bytes.fromhex(a.public_key),bytes.fromhex(a.message),a.signature.read_bytes())
    print("accepted" if ok else "rejected");raise SystemExit(0 if ok else 1)
