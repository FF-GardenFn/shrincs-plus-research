"""Sparse W2A: executable Python keygen, sign, public encode/decode and full verify.

Shares the domain framing and WOTS leaf code with the previous public experiment. The
W2A PoW, FORS lengths, hypertree heights, signature representation and adapter are new.
"""
from pathlib import Path
import sys,struct
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'packed'))
from codec import Oracle,addr,query,le,num,mask,first,digits,d_w
from sign_reference import Tree,wots_leaf
FORS=(14,14,14,14,14,14,13,13);HT=(9,9,9,9,8)
OFF=(1909,2376,2843,3310,3777);HIGH=tuple(o+2 for o in OFF)
BASE=4228;SIZE=4226;POW_LIMIT=40400000;WOTS_LIMIT=7000000
def hmsg(H,m,r,p):return H(b'\x02'+bytes(3)+le(p,4)+m+r+bytes(7))
def acceptable(d):return num(d[:3])<150
def positions(d):
    # W2A takes the HIGH 13 bits of the 14-bit index for the two short trees (division by 2).
    w=struct.unpack('<4Q',d)
    return w[1]&mask(44),[((w[2+t//4]>>(14*(t%4)))&mask(14))>>(14-h) for t,h in enumerate(FORS)]
def encode(y):
    if len(y)!=BASE:raise ValueError('W2A signature length')
    p=num(y[17:21])
    if p>=1<<26 or any(y[o]&128 for o in HIGH):raise ValueError('outside honest encoding domain')
    x=bytearray(y[:SIZE]);x[17:19]=le((p>>5)&65535,2);x[19:21]=y[SIZE:]
    for j,o in enumerate(HIGH):x[o]=(x[o]&127)|(((p>>(21+j))&1)<<7)
    return bytes(x)
def fill(x,low):
    if len(x)!=SIZE or not 0<=low<32:raise ValueError('packed length or low bits')
    y=bytearray(x+x[19:21]);p=(num(x[17:19])<<5)|low
    for j,o in enumerate(HIGH):p|=(x[o]>>7)<<(21+j);y[o]&=127
    y[17:21]=le(p,4);return bytes(y)
def expand(H,m,x):
    if len(m)!=32 or len(x)!=SIZE:return None
    y=fill(x,0);b=num(y[17:21]);ok=first(b,32,lambda i:hmsg(H,m,x[:17],i),acceptable)
    return None if ok is None else fill(x,ok[0]-b)
def xmss(H,sk,l,tree,leaf,ds):
    h=HT[l];t=Tree(leaf,h,lambda h,i,a,b:query(H,addr(6,l,tree,h,i),a+b)[:16]);picked=None
    for j in range(1<<h):
        root,nodes=wots_leaf(H,sk,l,tree,j,ds if j==leaf else None)
        if j==leaf:picked=nodes
        t.insert(j,root)
    root,path=t.result();return root,picked+path
def keygen(H,sk):
    if len(sk)!=32:raise ValueError('seed length')
    return xmss(H,sk,4,0,0,None)[0]
def base_sign(H,sk,m):
    if len(sk)!=32 or len(m)!=32:raise ValueError('key/message length')
    r=H(b'\x01'+bytes(7)+sk+m+bytes(56))[:17]
    pw=first(0,POW_LIMIT,lambda i:hmsg(H,m,r,i),acceptable)
    if pw is None:return None
    p,d=pw;pos,idx=positions(d);out=bytearray(r+le(p,4));roots=[]
    for t,(i,h) in enumerate(zip(idx,FORS)):
        merkle=Tree(i,h,lambda hh,j,a,b:query(H,addr(10,0,pos,t,hh,j),a+b)[:16]);opening=None
        for pair in range(1<<(h-1)):
            secrets=query(H,addr(8,0,pos,t,pair),sk)
            for side in (0,1):
                j=2*pair+side;v=secrets[16*side:16*(1+side)]
                if i==j:opening=v
                merkle.insert(j,query(H,addr(9,0,pos,t,j),v)[:16])
        rt,path=merkle.result();roots.append(rt);out.extend(opening+path)
    root=query(H,addr(11,0,pos),b''.join(roots))[:16]
    for l,h in enumerate(HT):
        leaf=pos&mask(h);tree=pos>>h
        ok=first(0,WOTS_LIMIT,lambda c:d_w(H,l,tree,leaf,root,c),lambda d:digits(d) is not None)
        if ok is None:return None
        c,d=ok;root,span=xmss(H,sk,l,tree,leaf,digits(d));out.extend(le(c,3)+span);pos=tree
    assert len(out)==BASE;return bytes(out)
def sign(H,sk,m):
    y=base_sign(H,sk,m);return None if y is None else encode(y)
def base_verify(H,pk,m,y):
    if len(pk)!=16 or len(m)!=32 or len(y)!=BASE:return False
    d=hmsg(H,m,y[:17],num(y[17:21]))
    if not acceptable(d):return False
    pos,idx=positions(d);ptr=21;roots=[]
    for t,(i,h) in enumerate(zip(idx,FORS)):
        root=query(H,addr(9,0,pos,t,i),y[ptr:ptr+16])[:16];ptr+=16
        for height in range(1,h+1):
            sib=y[ptr:ptr+16];ptr+=16
            root=query(H,addr(10,0,pos,t,height,i//2),sib+root if i&1 else root+sib)[:16];i//=2
        roots.append(root)
    root=query(H,addr(11,0,pos),b''.join(roots))[:16]
    for l,h in enumerate(HT):
        assert ptr==OFF[l];ctr=num(y[ptr:ptr+3]);ptr+=3;leaf=pos&mask(h);tree=pos>>h
        ds=digits(d_w(H,l,tree,leaf,root,ctr))
        if ds is None:return False
        tips=[]
        for j,v in enumerate(ds):
            node=y[ptr:ptr+16];ptr+=16
            for step in range(v,63):node=query(H,addr(4,l,tree,leaf,j,step),node)[:16]
            tips.append(node)
        root=query(H,addr(5,l,tree,leaf),b''.join(tips))[:16]
        for height in range(1,h+1):
            sib=y[ptr:ptr+16];ptr+=16
            root=query(H,addr(6,l,tree,height,leaf//2),sib+root if leaf&1 else root+sib)[:16];leaf//=2
        pos=tree
    assert ptr==BASE;return root==pk
def verify(H,pk,m,x):
    if len(pk)!=16:return False
    y=expand(H,m,x)
    return y is not None and base_verify(H,pk,m,y)
