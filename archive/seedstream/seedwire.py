"""SeedStream: canonical 29-byte trailer on the full-counter V3 prefix."""
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'v3window'))
from codec import PREFIX, LONG_WIDTH, full, full_parts, join, split
sys.path.pop(0)

S=2941
WINDOW=(13,)*5
BITS=(25,23,23,23,22)
RAD=(7264,7961,9254,6723)
FG=1651597
COUNT=comb(64,4)
A_LIMIT=FG*RAD[0]*RAD[2]
B_LIMIT=RAD[1]*RAD[3]*COUNT
SHORT_WIDTH=(41,44,55,47,45)
W=(56,45,68,46)
L=(21,22,20,22)
SUM=(698,562,809,588)
HEIGHT=(9,10,9,9)
LEAVES=(512,1024,512,384)
PROB=(12526,22022,20095,17286,23796)

def rank(h):
    if len(h)!=4 or min(h)<0 or sum(h)>60: raise ValueError("high sum")
    return sum(comb(sum(h[i:])+3-i,4-i) for i in range(4))

def unrank(v):
    if not 0<=v<COUNT: raise ValueError("rank")
    bars=[]; upper=64
    for k in (4,3,2,1):
        lo=k-1; hi=upper
        while lo+1<hi:
            m=(lo+hi)//2
            if comb(m,k)<=v: lo=m
            else: hi=m
        bars.append(lo); v-=comb(lo,k); upper=lo
    assert v==0
    return tuple(x-y-1 for x,y in zip(bars,bars[1:]+[-1],strict=True))

def groups_ok(gs):
    return gs[0]<FG and all(13*(n+1)<=1<<k for n,k in zip(gs,BITS,strict=True))

def pack(long):
    prefix,flags,cs=full_parts(long)
    gs=tuple(c//13 for c in cs)
    if not groups_ok(gs): return None
    h,m=zip(*(divmod(g,r) for g,r in zip(gs[1:],RAD,strict=True)))
    if sum(h)>60:return None
    a=gs[0]+FG*(m[0]+RAD[0]*m[2])
    b=m[1]+RAD[1]*(m[3]+RAD[3]*rank(h))
    return prefix+join((*flags,a,b),SHORT_WIDTH).to_bytes(29,'little')

def bases(short):
    if len(short)!=S:return None
    f0,f1,f2,a,b=split(int.from_bytes(short[PREFIX:],'little'),SHORT_WIDTH)
    if a>=A_LIMIT or b>=B_LIMIT:return None
    aq,g=divmod(a,FG);m2,m0=divmod(aq,RAD[0])
    bq,m1=divmod(b,RAD[1]);idx,m3=divmod(bq,RAD[3])
    hs=unrank(idx)
    gs=(g,*(h*r+m for h,r,m in zip(hs,RAD,(m0,m1,m2,m3),strict=True)))
    if not groups_ok(gs):return None
    return short[:PREFIX],(f0,f1,f2),tuple(13*x for x in gs)

def recover(short, accepts):
    parts=bases(short)
    if parts is None:return None
    p,flags,gs=parts; cs=[]
    for site,g in enumerate(gs):
        for c in range(g,g+13):
            if accepts(site,tuple(cs),c):
                cs.append(c);break
        else:return None
    return full(p,flags,cs)
