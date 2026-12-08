"""Independent SHA-256 instantiation of WCT5-H42 and the counter-rank candidate.
Integers encode little-endian nodes. Accepts an arbitrary deterministic digest oracle.
"""
import hashlib,struct
from functools import lru_cache
from wire import expand,pack,base_fields,base_wire,SIZE,BASE
LO=(1<<128)-1;NODE=(1<<129)-1
def le(v,k):return v.to_bytes(k,'little')
def num(b):return int.from_bytes(b,'little')
class Oracle:
    def __init__(self,digest=None):
        self.fn=digest or (lambda q:hashlib.sha256(q).digest());self.calls=self.blocks=0;self.trace=hashlib.sha256()
    def __call__(self,q):
        assert len(q)%64==0 and len(q)>0
        self.calls+=1;self.blocks+=len(q)//64;self.trace.update(le(len(q),4));self.trace.update(q)
        d=self.fn(q);assert len(d)==32
        return num(d)
def hdr(tag,k,l,i,j,s,hi):return tag|(k<<8)|(l<<12)|(i<<16)|(j<<28)|(s<<35)|(hi<<42)
def circuit(H,k,l,tr,i,j,step,nodes,blocks):
    hi=sum((n>>128)<<ix for ix,n in enumerate(nodes))
    q=struct.pack('<QQ',hdr(0,k,l,i,j,step,hi),tr)+b''.join(le(n&LO,16) for n in nodes)
    return H(q.ljust(blocks*64,b'\0'))&NODE
def chain(H,wct,l,tr,lf,ci,n,start,stop,save=None):
    base=hdr(0,3 if wct else 0,l,lf,ci,0,0);tree=le(tr,8);mid=None
    for s in range(start,stop):
        if s==save:mid=n
        n=H(le(base|(s<<35)|((n>>128)<<42),8)+tree+le(n&LO,16)+bytes(32))&NODE
    return n,n if stop==save else mid
def msg_hash(H,r,m,ctr):return H(struct.pack('<II',3,ctr)+le(r,16)+m+bytes(8))
def wots_hash(H,l,tr,lf,ctr,root):
    return H(struct.pack('<QQ',4|(l<<8)|(lf<<12)|(ctr<<24)|((root>>128)<<48),tr)+le(root&LO,16)+bytes(32))
def wots(d):
    words=(d&((1<<64)-1),(d>>64)&((1<<64)-1))
    if any(w>=72**10 for w in words):return None
    ds=[]
    for w in words:
        for _ in range(10):
            w,digit=divmod(w,72);ds.append(digit)
    return ds if sum(ds)==504 else None
@lru_cache(None)
def count(n,s):
    if s<0:return 0
    if not n:return int(s==0)
    return sum(count(n-1,s-d) for d in range(32))
def unrank(r):
    assert 0<=r<82076
    s=35;ds=[]
    for m in (4,3,2,1,0):
        for d in range(32):
            size=count(m,s-d)
            if r<size:ds.append(d);s-=d;break
            r-=size
        else:raise ValueError('rank')
    assert s==r==0
    return ds
def coordinates(v):
    if v&16383:return None
    cs=[]
    for j in range(5):
        raw=v>>(64+32*j);rank=(raw>>9)&131071
        if rank>=82076:return None
        cs.append((raw&511,rank))
    return (v>>14)&((1<<42)-1),cs
def leafhash(H,w,l,tr,lf,ends):return circuit(H,4 if w else 1,l,tr,lf,0,0,ends,2 if w else 6)
def parent(H,w,l,tr,idx,height,a,b):return circuit(H,5 if w else 2,l,tr,idx,height,0,[a,b],1)
def verify_tree(H,w,l,tr,lf,ds,chains,auth):
    top=31 if w else 71
    ends=[chain(H,w,l,tr,lf,j,n,top-v,top)[0] for j,(v,n) in enumerate(zip(ds,chains,strict=True))]
    n=leafhash(H,w,l,tr,lf,ends);idx=lf
    for h,other in enumerate(auth,1):
        left,right=(other,n) if idx%2 else (n,other);idx//=2;n=parent(H,w,l,tr,idx,h,left,right)
    return n
def base_verify(H,pk,m,y):
    if len(pk)!=16 or len(m)!=32 or len(y)!=BASE:return False
    nodes=[num(y[16+16*i:32+16*i])|(((y[3408+i//8]>>(i%8))&1)<<128) for i in range(212)]
    g=coordinates(msg_hash(H,num(y[:16]),m,base_fields(y)[0]))
    if g is None:return False
    pos,cs=g;roots=[]
    for j,(idx,r) in enumerate(cs):
        a=14*j;roots.append(verify_tree(H,True,j,pos,idx,unrank(r),nodes[a:a+5],nodes[a+5:a+14]))
    root=circuit(H,6,0,pos,0,0,0,roots,2);a=70
    for l,h in enumerate([9,9,8,8,8]):
        lf=pos%2**h;tr=pos>>h
        ds=wots(wots_hash(H,l,tr,lf,base_fields(y)[l+1],root))
        if ds is None:return False
        root=verify_tree(H,False,l,tr,lf,ds,nodes[a:a+20],nodes[a+20:a+20+h]);a+=20+h;pos=tr
    assert a==212 and pos==0
    return le(root&LO,16)==pk
def verify(H,pk,m,x):
    y=expand(x);return y is not None and base_verify(H,pk,m,y)
def leaf(H,w,seed,l,tr,lf,save):
    length,top=(5,31) if w else (20,71);ends=[];saved=[]
    for pair in range((length+1)//2):
        q=struct.pack('<QQ',hdr(1,int(w),l,lf,pair,0,0),tr)+seed+bytes(32);d=H(q)
        for half in range(2):
            ci=2*pair+half
            if ci>=length:break
            n=(d>>(128*half))&LO
            end,mid=chain(H,w,l,tr,lf,ci,n,0,top,None if save is None else top-save[ci])
            ends.append(end)
            if save is not None:saved.append(mid)
    return leafhash(H,w,l,tr,lf,ends),saved
def tree(H,w,seed,l,tr,h,target=None,ds=None):
    def subtree(level,base):
        if not level:
            nd,sv=leaf(H,w,seed,l,tr,base,ds if target==base else None)
            return nd,[],sv
        a,ap,av=subtree(level-1,2*base);b,bp,bv=subtree(level-1,2*base+1)
        root=parent(H,w,l,tr,base,level,a,b)
        if target is not None and target>>(level-1)==2*base:return root,ap+[b],av
        if target is not None and target>>(level-1)==2*base+1:return root,bp+[a],bv
        return root,[],[]
    return subtree(h,0)
def keygen(H,sk):
    if len(sk)!=32:raise ValueError('secret length')
    root,_,_=tree(H,False,sk[16:],4,0,8);return le(root&LO,16)
def base_sign(H,sk,m):
    if len(sk)!=32 or len(m)!=32:raise ValueError('fixed sizes')
    seed=sk[16:];r=H(le(2,8)+sk[:16]+m+bytes(8))&LO
    for fts in range(55000000):
        g=coordinates(msg_hash(H,r,m,fts))
        if g is not None:break
    else:return None
    pos,cs=g;roots=[];nodes=[];ctrs=[]
    for j,(idx,rank) in enumerate(cs):
        root,auth,chains=tree(H,True,seed,j,pos,9,idx,unrank(rank));roots.append(root);nodes+=chains+auth
    root=circuit(H,6,0,pos,0,0,0,roots,2)
    for l,h in enumerate([9,9,8,8,8]):
        lf=pos%2**h;tr=pos>>h
        for c in range(10000000):
            ds=wots(wots_hash(H,l,tr,lf,c,root))
            if ds is not None:break
        else:return None
        root,auth,chains=tree(H,False,seed,l,tr,h,lf,ds);nodes+=chains+auth;ctrs.append(c);pos=tr
    assert len(nodes)==212 and len(ctrs)==5 and pos==0
    hi=sum((n>>128)<<i for i,n in enumerate(nodes))
    prefix=le(r,16)+b''.join(le(n&LO,16) for n in nodes)+le(hi,27)
    y=base_wire(prefix,[fts]+ctrs)
    return y
def sign(H,sk,m):
    y=base_sign(H,sk,m)
    return pack(y) if y is not None else None
