"""Pure Python Root20 public verification. Domain-separated SHA-256 is the vector oracle."""
import hashlib
import struct
from model import PROFILES,K,SLOTS,M,fields,decode_wots
from reference import CAP,M64,M128,LE,word,selector,merkle,chain,step1,sides

def verify(pk,msg,sig,trace=None,stages=None,gate_info=None,root_info=None,complete_top_node=None):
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
    for l,(n,w,_,h) in enumerate(PROFILES):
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
        st=SLOTS[l];auth=nodes[st:st+h];auth[0]+=c
        if auth[0]>=M:return False
        idx=lf
        for j in range(h-int(l<3)):
            if l==3 and j==h-1:
                v=auth[j];other=merkle(root)
                if complete_top_node is not None:
                    x=complete_top_node
                    if not (v<=x<M and (x-v)%65536==0 and (x-v)//65536<K):return False
                    result=circuit(2,l,tree,idx//2,j,0,sides(idx,other,x))
                    return (result&M128)==int.from_bytes(pk,"little")
                for trial in range(K):
                    if v>=M:break
                    result=circuit(2,l,tree,idx//2,j,0,sides(idx,other,v))
                    if root_info is not None:root_info.update(trials=trial+1,side=1-(idx&1),candidate=v)
                    if (result&M128)==int.from_bytes(pk,"little"):return True
                    v+=65536
                return False
            root=circuit(2,l,tree,idx//2,j,0,sides(idx,merkle(root),auth[j]));idx//=2
        if l<3:children=sides(idx,merkle(root),auth[-1])
    raise AssertionError("missing terminal frame")

if __name__=="__main__":
    import argparse
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument("pk");p.add_argument("msg");p.add_argument("sig",type=Path);a=p.parse_args()
    ok=verify(bytes.fromhex(a.pk),bytes.fromhex(a.msg),a.sig.read_bytes())
    print("accepted" if ok else "rejected");raise SystemExit(0 if ok else 1)
