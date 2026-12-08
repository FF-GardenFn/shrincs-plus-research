"""Upper-pad experiment: the real compact-parent top WOTS and Merkle frames.
Only deterministic synthetic test seeds are used. The two mutable paths are cached.
"""
from dataclasses import dataclass
from hashlib import sha256
import struct

MASK64=(1<<64)-1
MASK128=(1<<128)-1
CAP=16384  # per half: public fixed cap; exhausting it fails keygen/sign
def physical(i):
    if not 0<=i<416:raise ValueError("logical leaf out of range")
    return i+(32 if i>=224 else 0)
def carry370(x):return (x>>106)%82014
def padOK(x,g):return (x>>16)%2**g==0
def node(a,bits,radix):
    return a%2**bits+(((a>>128)&MASK64)%radix<<bits)
def parent_frame(kind,idx,sub,step,x,blocks=1):
    hi=sum((v>>128)<<j for j,v in enumerate(x))
    header=(kind<<8)|(3<<12)|(idx<<16)|(sub<<28)|(step<<33)|(hi<<40)
    b=struct.pack("<QQ",header,0)+b"".join((v&MASK128).to_bytes(16,"little") for v in x)
    assert len(b)<=64*blocks
    return b.ljust(64*blocks,b"\0")
def prf_frame(seed,idx,j):
    return struct.pack("<QQ",1|(3<<12)|(idx<<16)|(j<<28),0)+seed+bytes(32)
def pad_frame(seed,side,counter):
    # An explicit new 64-byte domain; no parent tag 0..4 starts with 5.
    return struct.pack("<QQQ",5,side,counter)+seed+bytes(24)
class Meter:
    def __init__(self):self.blocks=0;self.calls=0;self.log=sha256();self.last=None
    def __call__(self,b):
        assert len(b)>0 and len(b)%64==0
        self.blocks+=len(b)//64;self.calls+=1
        self.log.update(struct.pack("<I",len(b)));self.log.update(b);self.last=b
        return int.from_bytes(sha256(b).digest(),"little")
def leaf(H,seed,logical,cr=132,sr=137,pad=False):
    ends=[]
    for pair in range(1 if pad else 11):
        a=H(prf_frame(seed,logical,pair))
        for j,v in enumerate([a&MASK128,a>>128]):
            if not pad:
                for st in range(42):
                    y=H(parent_frame(0,logical,2*pair+j,st,[v]))
                    v=node(y,121,sr if st==0 else cr)
            ends.append(v)
    return H(parent_frame(1,logical,0,0,ends,6))
def merge(H,cr,h,i,a,b):
    return H(parent_frame(2,i,h,0,[node(a,120,cr),node(b,120,cr)]))
def original(H,seed,cr=132,sr=137):
    def rec(h,i):
        if not h:return leaf(H,seed,i,cr,sr,pad=i>=416)
        return merge(H,cr,h-1,i,rec(h-1,2*i),rec(h-1,2*i+1))
    return rec(9,0)
@dataclass
class Key:
    root:int
    children:tuple
    raw:dict
    trials:tuple
    charges:tuple
def search(H,seed,raw,side,g,cap,cr):
    height,idx=(5,7) if side==0 else (6,7)
    path=[]
    for h in range(height,8):
        path.append((h,idx,raw[h,idx^1]));idx//=2
    assert idx==side
    for j in range(cap):
        a=H(pad_frame(seed,side,j));nodes=[a]
        for h,idx,b in path:
            a=merge(H,cr,h,idx//2,b,a) if idx&1 else merge(H,cr,h,idx//2,a,b)
            nodes.append(a)
        if padOK(node(a,120,cr),g):
            idx=7
            for h,v in enumerate(nodes,height):raw[h,idx]=v;idx//=2
            return j+1
    return None
def keygen(H,seed,g=7,cap=CAP,cr=132,sr=137):
    if len(seed)!=16 or not 0<=g<=16 or cap<1:raise ValueError("parameters")
    raw={(0,physical(i)):leaf(H,seed,i,cr,sr) for i in range(416)}
    for h in range(8):
        for i in range(1<<(8-h)):
            if (h,2*i) in raw and (h,2*i+1) in raw:
                raw[h+1,i]=merge(H,cr,h,i,raw[h,2*i],raw[h,2*i+1])
    pre=H.blocks;tr=[];cost=[]
    for side in (0,1):
        start=H.blocks;n=search(H,seed,raw,side,g,cap,cr)
        if n is None:return None
        tr.append(n);cost.append(H.blocks-start)
    a,b=raw[8,0],raw[8,1];root=merge(H,cr,8,0,a,b)
    return Key(root,(node(a,120,cr),node(b,120,cr)),raw,tuple(tr),(pre,*cost,1))
def path(key,i,cr=132):
    j=physical(i);auth=[]
    for h in range(9):
        auth.append(node(key.raw[h,j^1],120,cr));j//=2
    return auth
def climb(H,leafraw,i,auth,cr=132,logical_address_control=False):
    j=i if logical_address_control else physical(i);a=leafraw
    for h,x in enumerate(auth):
        a=node(a,120,cr);nds=(x,a) if j&1 else (a,x)
        a=H(parent_frame(2,j//2,h,0,nds));j//=2
    return a
