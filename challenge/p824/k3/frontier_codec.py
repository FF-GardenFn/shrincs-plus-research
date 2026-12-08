"""Reference forest verifier for the proposed row (run the module for a consistency check).
The 64-byte ideal call returns a 256-bit word. SHA is used only as a deterministic test oracle.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from frontier_geometry import digest

HEIGHT,CAP,OWNERS=10,3,16
M128,M129=(1<<128)-1,(1<<129)-1

def phys(dense):
    ans=0
    for n,b in zip((992,992,512,416),(0,10,20,29)):
        dense,lf=divmod(dense,n);ans+=lf<<b
    assert dense==0
    return ans

def addr(H,tag,pos,owner,node,step,*labels):
    # Little endian; frame lengths and arity are fixed by the tag.
    def le(x,b):return x.to_bytes(b,'little')
    head=bytes([tag])+le(pos,8)+le(owner,2)+le(node,4)+le(step,2)
    data=head+b''.join(le(x,17) for x in labels)
    return H(data.ljust(64,b'\0')) & (M128 if tag==0xA5 else M129)

def unpack(blob):
    if len(blob)!=790:return None
    x=int.from_bytes(blob,'little')
    if x>>6317:return None
    a=[]
    for w in [129]*45+[128]*4:
        a.append(x% (1<<w));x>>=w
    return a

def pair(H,decoded,blob):
    """None for a malformed forest or a gate reject; otherwise pass pair to HT layer 0."""
    a=unpack(blob)
    if a is None or decoded is None:return None
    dense,o,front,_=decoded;pos=phys(dense)
    stops={u:(d,y) for (u,d),y in zip(front,a)}
    def digest_at(tag,u,j,*x):return addr(H,tag,pos,o,u,j,*x)
    def chain(u,y,k):
        for j in range(k+1,CAP+1):y=digest_at(0xA4,u,j,y)
        return y
    def seed_tree(u,S):
        if u>=1<<HEIGHT:y=digest_at(0xA2,u,0,S)
        else:
            ch=[seed_tree(v,digest_at(0xA1,v,0,S)) for v in (2*u,2*u+1)]
            y=digest_at(0xA3,u,0,*ch)
        return chain(u,y,0)
    def endpoint(u):
        if u in stops:
            d,y=stops[u];return seed_tree(u,y) if d is None else chain(u,y,CAP-d)
        return chain(u,digest_at(0xA3,u,0,endpoint(2*u),endpoint(2*u+1)),0)
    x=endpoint(1)&M128;v=OWNERS+o
    for sibling in a[45:]:
        children=(sibling,x) if v%2 else (x,sibling)
        v//=2
        if v==1:return children
        x=addr(H,0xA5,pos,0,v,0,*children)

def wrapper_radices():
    from math import prod
    from docs.row import MAIN,M,TMSG
    cd=lambda x:(M+x-1)//x
    r=(1<<96,*MAIN.caps,cd(161*TMSG),*(cd(t) for t in MAIN.carry),
       *([146<<121]*4),*([136<<121]*83),
       *(cd(256) if j in (8,17) else M for j in range(33)))
    return r,((prod(r)-1).bit_length()+7)//8

def verify(Hbytes,pk,msg,blob):
    """Canonical reference wrapper. Hbytes takes a frame and returns 32 bytes."""
    from docs import reference as ref, row
    if len(pk)!=16 or len(msg)!=32:return False
    rad,size=wrapper_radices()
    if len(blob)!=790+size:return False
    x=int.from_bytes(blob[790:],'little');values=[]
    for b in rad:x,d=divmod(x,b);values.append(d)
    if x:return False
    salt=values[0];ct=values[1:5];qp=values[5];ar=values[6:10]
    wide=values[10:14];mids=iter(values[14:97]);mer=iter(v*256 if j in (8,17) else v for j,v in enumerate(values[97:]))
    decoded=digest(ref.msgq(Hbytes,3,salt.to_bytes(12,'little'),msg))
    pair0=pair(lambda a:int.from_bytes(Hbytes(a),'little'),decoded,blob[:790])
    if pair0 is None:return False
    dense,_,_,carry=decoded;position=phys(dense)
    for i,(hh,n,off) in enumerate(zip(row.H,row.L,row.OFF)):
        lf=(position>>off)% (1<<hh);tr=position>>(off+hh)
        rank,c=ref.carry(row.MAIN,i,ref.wotsq(Hbytes,i,tr,lf,ct[i],pair0))
        if c is None or (a0:=ar[i]*row.MAIN.carry[i]+c)>=row.M:return False
        ds=ref.digits(row.MAIN,i,rank)
        ix=ds.index(row.W[i]-2) if row.W[i]-2 in ds else 0
        ms=[next(mids) for _ in range(n-1)];ms.insert(ix,wide[i])
        ends=[ref.chain(Hbytes,i,tr,lf,k,y,row.W[i]-1-d,row.W[i]-1) for k,(y,d) in enumerate(zip(ms,ds))]
        x=ref.red(ref.circuit(Hbytes,1,i,tr,lf,0,0,ends),120)
        for k,y in enumerate([a0]+[next(mer) for _ in range(hh-2)]):
            x=ref.join(Hbytes,i,tr,k,lf>>(k+1),*ref.order(lf>>k,x,y))
        if i==3:
            y=ref.restore_top(qp,x,carry)
            return y is not None and ref.le(ref.circuit(Hbytes,2,3,0,0,8,0,ref.order(lf>>8,x,y))&M128,16)==pk
        y=next(mer)
        if i in row.MAIN.searched:y=ref.restore_lower(y,x)
        pair0=ref.order(lf>>(hh-1),x,y)

if __name__=='__main__':
    from hashlib import sha256
    def H(frame):return int.from_bytes(sha256(frame).digest(),'little')
    decoded=digest(0);dense,o,front,_=decoded;pos=phys(dense)
    exports={};auth=[];leaves=[]
    for owner in range(OWNERS):
        def node(u,S):
            if u>=1<<HEIGHT:y=addr(H,0xA2,pos,owner,u,0,S)
            else:
                ch=[node(v,addr(H,0xA1,pos,owner,v,0,S)) for v in (2*u,2*u+1)]
                y=addr(H,0xA3,pos,owner,u,0,*ch)
            ys=[y]
            for j in range(1,CAP+1):ys.append(addr(H,0xA4,pos,owner,u,j,ys[-1]))
            if owner==o:exports[u]=(S,ys)
            return ys[-1]
        leaves.append(node(1,addr(H,0xA0,pos,owner,1,0,0))&M128)
    idx=o
    while len(leaves)>1:
        auth.append(leaves[idx^1]);idx//=2
        if len(leaves)==2:break
        leaves=[addr(H,0xA5,pos,0,(len(leaves)+i)//2,0,leaves[i],leaves[i+1]) for i in range(0,len(leaves),2)]
    vals=[exports[u][0] if d is None else exports[u][1][CAP-d] for u,d in front]
    x=sum(v<<(129*i) for i,v in enumerate(vals))+sum(v<<(129*45+128*i) for i,v in enumerate(auth))
    blob=x.to_bytes(790,'little')
    assert pair(H,decoded,blob)==tuple(leaves)
    assert pair(H,decoded,(x|(1<<6317)).to_bytes(790,'little')) is None
    from math import prod
    rad,size=wrapper_radices();zero=lambda _:bytes(32)
    assert verify(zero,bytes(16),bytes(32),bytes(790+size))
    assert not verify(zero,bytes(16),bytes(32),bytes(790)+prod(rad).to_bytes(size,'little'))
    assert not verify(zero,b'x'*16,bytes(32),bytes(790+size))
    print('decoded forest agrees with full bank; noncanonical padding rejected')
