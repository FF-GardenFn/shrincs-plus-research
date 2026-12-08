"""Root20 public format, layer digit sets and exact capacity (no solver or search service)."""
import sys
from pathlib import Path
from math import prod
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"enum15"));sys.path.insert(0,str(ROOT/"enum15/full"))
from reference import word
from codec import tables
S=2888
MB=1216
M=67<<121
K=20
PROFILES=((20,65,521,9),(20,65,521,9),(22,43,400,10),(22,43,399,9))
NUM=(3163201056764455851279095795159280,3163201056764455851279095795159280,3248604555607524564820468934921955,3191963106253740345227956446333142)
C=tuple((1<<136)//(489*n) for n in NUM)
R=(1171091,1171091,1140304,1160539)
SLOTS=(144,153,162,172)
def up(a,b):return -(-a//b)
def width(i):return 121 if i<12 else 94 if i==12 else 122 if i<141 else 99 if i in SLOTS else 95 if i==180 else 121
def cap(i):return 141<<121 if i<12 else 1<<94 if i==12 else 67<<122 if i<141 else M
def divisor(i):return C[SLOTS.index(i)] if i in SLOTS else K*65536 if i==180 else 1
def size(i):return up(cap(i),divisor(i))
def hr(i):return up(size(i),1<<width(i))
HI=tuple(i for i in range(181) if i!=12)
assert C==(56317,56317,54837,55810) and all(c*(489*n+1)<=1<<136 for c,n in zip(C,NUM))
assert MB+sum(width(i) for i in range(181))==8*S
MIX=prod(R)*prod(hr(i) for i in HI)
assert (MIX-1).bit_length()==MB and all(prod(hr(i) for i in HI[j:j+4])<1<<32 for j in range(0,180,4))

def pack(counters,full):
    if len(full)!=181 or len(counters)!=4:raise ValueError("arity")
    if any(not 0<=x<cap(i) for i,x in enumerate(full)):raise ValueError("node domain")
    vs=[x//divisor(i) for i,x in enumerate(full)]
    top=0
    for i in reversed(HI):top=top*hr(i)+(vs[i]>>width(i))
    for r,x in reversed(tuple(zip(R,counters,strict=True))):
        if not 0<=x<r:raise ValueError("counter")
        top=top*r+x
    bits=MB
    for i,x in enumerate(vs):
        top|=(x%2**width(i))<<bits;bits+=width(i)
    return top.to_bytes(S,"little")

def fields(sig):
    if len(sig)!=S:return None
    w=int.from_bytes(sig,"little");mix=w%(1<<MB)
    ctr=[];hi=[0]*181
    for r in R:mix,x=divmod(mix,r);ctr.append(x)
    for i in HI:mix,hi[i]=divmod(mix,hr(i))
    if mix:return None
    bits=MB;nodes=[]
    for i in range(181):
        n=width(i);q=(hi[i]<<n)|((w>>bits)%2**n);bits+=n
        if q>=size(i):return None
        nodes.append(q*divisor(i))
    return tuple(ctr),nodes

def decode_wots(l,a):
    u,c=divmod(a%(1<<136),C[l])
    if not 1<=u<=489*NUM[l]:return None
    n,w,s,_=PROFILES[l]
    return word((w-1,)*n,s,(u-1)//489,w-2,1),c

def table_bytes():
    data=bytearray()
    for (n,w,s,_) in (PROFILES[0],PROFILES[2]):
        rows,num=tables(n,w,s);assert num==NUM[0 if n==20 else 2]
        for row in rows:
            for line in row:
                for x in line:data.extend(x.to_bytes(16,"little"))
    assert tables(*PROFILES[3][:3])[1]==NUM[3]
    return bytes(data)
