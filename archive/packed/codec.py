"""Public W2 signatures with a canonical, 33-byte counter header. SHA256 is a test oracle."""
import hashlib, struct
HEIGHTS=(9,9,9,8,8)
OFF=(1940,2407,2874,3341,3792)
WIDTH=(134,21,17,23,23,23,23)
S=4241
TPOW,TWOTS=41026688,7000000
def le(n,k):return n.to_bytes(k,'little')
def num(b):return int.from_bytes(b,'little')
def mask(k):return (1<<k)-1
def parts(sig):
    if len(sig)!=4243:raise ValueError('W2 signature length')
    rc=num(sig[:20])
    ctr=[num(sig[i:i+3]) for i in OFF]
    nodes=sig[20:1940]+b''.join(sig[i+3:i+3+(20+h)*16] for i,h in zip(OFF,HEIGHTS))
    return rc>>26,rc&mask(26),ctr,nodes
def assemble(r,p,ws,ns):
    if len(ns)!=4208:raise ValueError('node stream length')
    old=bytearray(le(r<<26|p,20)+ns[:1920]);cur=1920
    for w,h in zip(ws,HEIGHTS,strict=True):
        sz=(20+h)*16;old.extend(le(w,3)+ns[cur:cur+sz]);cur+=sz
    assert len(old)==4243 and cur==4208
    return bytes(old)
def encode(sig):
    r,p,ws,nodes=parts(sig)
    if max(ws)>=1<<23:raise ValueError('not in encoder domain')
    fields=(r,p>>5,ws[0]>>6,*ws[1:])
    n,at=0,0
    for v,k in zip(fields,WIDTH):
        assert 0<=v<1<<k
        n|=v<<at;at+=k
    assert at==264
    return le(n,33)+nodes
def header(z):
    if len(z)!=S:raise ValueError('compact signature length')
    n=num(z[:33]);fs=[]
    for k in WIDTH:fs.append(n&mask(k));n>>=k
    assert not n
    return fs
class Oracle:
    def __init__(self,fn=None):
        self.fn=fn or (lambda q:hashlib.sha256(q).digest());self.calls=self.blocks=0;self.trace=hashlib.sha256()
    def __call__(self,q):
        assert len(q)>0 and len(q)%64==0
        self.calls+=1;self.blocks+=len(q)//64;self.trace.update(le(len(q),4));self.trace.update(q)
        ans=self.fn(q);assert len(ans)==32
        return ans
def addr(tag,layer,tree,a=0,b=0,c=0,d=0):
    return bytes([tag,layer])+le(tree,6)+struct.pack('<4H',a,b,c,d)
def query(H,hd,payload):
    x=hd+payload;return H(x+bytes(-len(x)%64))
def msg_digest(H,m,r,p):return H(bytes([2])+bytes(7)+le(r<<26|p,20)+bytes(4)+m)
def pow_good(d):return num(d[:3])<110
def digits(d):
    a,b=struct.unpack('<2Q',d[:16])
    if a>>60 or b>>60:return None
    ds=[(x>>(6*i))&63 for x in (a,b) for i in range(10)]
    return ds if sum(ds)==660 else None
def d_w(H,l,tree,leaf,root,c):return query(H,addr(7,l,tree,leaf),root+le(c,3))
def position(d):return num(d[8:16])&mask(43)
def fors(H,d,ns):
    pos=position(d);words=struct.unpack('<2Q',d[16:]);roots=[]
    for t in range(8):
        i=(words[t//4]>>(14*(t%4)))&16383;ptr=t*240
        root=query(H,addr(9,0,pos,t,i),ns[ptr:ptr+16])[:16]
        for height in range(1,15):
            sib=ns[ptr+16*height:ptr+16*(height+1)]
            root=query(H,addr(10,0,pos,t,height,i//2),(sib+root if i%2 else root+sib))[:16];i//=2
        roots.append(root)
    return query(H,addr(11,0,pos),b''.join(roots))[:16]
def first(lo,n,ask,good):
    for c in range(lo,lo+n):
        d=ask(c)
        if good(d):return c,d
    return None
def expand(H,m,z):
    if len(m)!=32 or len(z)!=S:return None
    r,ph,wh,*tail=header(z);nodes=z[33:]
    p=first(ph<<5,32,lambda c:msg_digest(H,m,r,c),pow_good)
    if p is None:return None
    c,d=p;pos=position(d);root=fors(H,d,nodes)
    w=first(wh<<6,64,lambda v:d_w(H,0,pos>>9,pos&511,root,v),lambda d:digits(d) is not None)
    if w is None:return None
    return assemble(r,c,[w[0],*tail],nodes)
def base_verify(H,pk,m,sig):
    if len(pk)!=16 or len(m)!=32 or len(sig)!=4243:return False
    r,p,ws,ns=parts(sig);d=msg_digest(H,m,r,p)
    if not pow_good(d):return False
    pos=position(d);root=fors(H,d,ns);cur=1920
    for l,(w,h) in enumerate(zip(ws,HEIGHTS)):
        leaf=pos&mask(h);tree=pos>>h
        ds=digits(d_w(H,l,tree,leaf,root,w))
        if ds is None:return False
        tips=[]
        for j,v in enumerate(ds):
            node=ns[cur:cur+16];cur+=16
            for step in range(v,63):node=query(H,addr(4,l,tree,leaf,j,step),node)[:16]
            tips.append(node)
        root=query(H,addr(5,l,tree,leaf),b''.join(tips))[:16]
        i=leaf
        for height in range(1,h+1):
            sib=ns[cur:cur+16];cur+=16
            root=query(H,addr(6,l,tree,height,i//2),(sib+root if i%2 else root+sib))[:16];i//=2
        pos=tree
    assert cur==len(ns)
    return root==pk
def verify(H,pk,m,z):
    if len(pk)!=16:return False
    old=expand(H,m,z)
    return old is not None and base_verify(H,pk,m,old)
