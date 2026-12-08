"""Lossless ternary and joint-counter packing for the candidate. No secret state is used."""
from math import comb,prod
from bisect import bisect_right
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'seedstream'))
from seedwire import rank,unrank
sys.path.pop(0)

SIZE=2934
PREFIX=2912
FULL=2935
W=(55,44,67,46);L=(21,22,20,22);TARGET=(670,534,784,587)
RAW_BITS=(25,22,23,23,22)
R=(9229,11628,11942,8001);FR=30377;K=148
CARRIERS=tuple(16*(j+(5 if j<76 else 14 if j<98 else 24 if j<118 else 33))+15 for j in range(140))
FCAP=tuple(min(1<<22,FR*(K-s)) for s in range(61))
BEFORE=[0]
for s,cap in enumerate(FCAP):BEFORE.append(BEFORE[-1]+comb(s+3,3)*cap)
LIMIT=BEFORE[-1]*prod(R)
TRIT=3**140
def digits(n,widths):
    out=[]
    for w in widths:out.append(n%(1<<w));n>>=w
    if n:raise ValueError('wide')
    return out
def concat(ds,ws):
    v=0
    for x,w in reversed(list(zip(ds,ws,strict=True))):
        if not 0<=x<1<<w:raise ValueError('field')
        v=(v<<w)|x
    return v
def scatter(prefix,carrier):
    p=bytearray(prefix)
    for j,i in enumerate(CARRIERS):p[i]=(p[i]&127)|(((carrier>>j)&1)<<7)
    return bytes(p)
def gather(prefix):return sum((prefix[i]>>7)<<j for j,i in enumerate(CARRIERS))
def code(gs):
    if len(gs)!=5 or any(not 0<=g<(1<<(b-3)) for g,b in zip(gs,RAW_BITS,strict=True)):return None
    f,*ws=gs;h,ms=zip(*(divmod(g,r) for g,r in zip(ws,R,strict=True)))
    s=sum(h)
    if s>60 or f>=FCAP[s]:return None
    u=BEFORE[s]+(rank(h)-comb(s+3,4))*FCAP[s]+f
    for r,z in reversed(list(zip(R,ms,strict=True))):u=u*r+z
    return u
def decode_code(v):
    if not 0<=v<LIMIT:return None
    ms=[]
    for r in R:v,z=divmod(v,r);ms.append(z)
    s=bisect_right(BEFORE,v)-1
    inner,f=divmod(v-BEFORE[s],FCAP[s]);hs=unrank(comb(s+3,4)+inner)
    gs=(f,*(h*r+z for h,r,z in zip(hs,R,ms,strict=True)))
    if any(g>=1<<(b-3) for g,b in zip(gs,RAW_BITS,strict=True)):return None
    return gs
def unpack_parent(sig):
    if len(sig)!=FULL:return None
    p=sig[:PREFIX];carrier=gather(p)
    d=digits(int.from_bytes(sig[PREFIX:],'little'),(32,22,19,20,20,19,52))
    tw=[carrier%(1<<64),(carrier>>64)%(1<<64),((carrier>>128)|(d[6]<<12)),d[0]]
    if any(x>=3**n for x,n in zip(tw,(40,40,40,20),strict=True)):return None
    trit=sum(x*3**(40*i) for i,x in enumerate(tw))
    return p,trit,tuple(d[1:6])
def parent(p,z,gs):
    if len(p)!=PREFIX or not 0<=z<TRIT:raise ValueError('prefix/trits')
    ts=[]
    for n in (40,40,40,20):z,t=divmod(z,3**n);ts.append(t)
    carrier=ts[0]|(ts[1]<<64)|((ts[2]%4096)<<128)
    tail=concat((ts[3],*gs,ts[2]>>12),(32,22,19,20,20,19,52))
    return scatter(p,carrier)+tail.to_bytes(23,'little')
def pack(sig):
    x=unpack_parent(sig)
    if x is None:return None
    p,z,gs=x;v=code(gs)
    if v is None:return None
    return scatter(p,z)+((z>>140)|(v<<82)).to_bytes(22,'little')
def expand(short):
    if len(short)!=SIZE:return None
    p=short[:PREFIX];v=int.from_bytes(short[PREFIX:],'little')
    z=gather(p)|((v%(1<<82))<<140);gs=decode_code(v>>82)
    return None if z>=TRIT or gs is None else parent(p,z,gs)
