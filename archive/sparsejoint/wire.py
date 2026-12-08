"""Exact 2,927-byte sparse-forest codec. The authentication prefix is opaque, unchanged."""
from bisect import bisect_right
from itertools import accumulate
from math import prod
WIDTH=(25,23,23,23,22)
RAD=(94753,94753,112646,87945);RF=258605
H=(61,57,52,47);K=137;PAY=23306
def prefix(a):return (0,*accumulate(a))
def fcap(s):return min(1<<25,RF*(K-s))
U=prefix(min(u+1,H[3]) for u in range(H[2]))
T=prefix(U[min(t+1,H[2])] for t in range(H[1]))
S=prefix(T[min(s+1,H[1])]*fcap(s) for s in range(H[0]))
LIMIT=S[-1]*prod(RAD)
assert LIMIT==1257765363967199054041152215430150 < 1<<110

def rank(gs):
    if len(gs)!=5 or any(not 0<=x<1<<b for x,b in zip(gs,WIDTH,strict=True)):return None
    f,*x=gs
    hi,mi=zip(*(divmod(g,r) for g,r in zip(x,RAD,strict=True)))
    s,t,u,v=(sum(hi[i:]) for i in range(4))
    if any(n>=b for n,b in zip((s,t,u,v),H,strict=True)) or f>=fcap(s):return None
    n=S[s]+(T[t]+U[u]+v)*fcap(s)+f
    for r,m in reversed(list(zip(RAD,mi,strict=True))):n=n*r+m
    return n
def unrank(n):
    if not 0<=n<LIMIT:return None
    mi=[]
    for r in RAD:n,m=divmod(n,r);mi.append(m)
    s=bisect_right(S,n)-1
    o,f=divmod(n-S[s],fcap(s))
    t=bisect_right(T,o)-1;o-=T[t]
    u=bisect_right(U,o)-1;v=o-U[u]
    assert 0<=v<=u<=t<=s
    return (f,*(h*r+m for h,r,m in zip((s-t,t-u,u-v,v),RAD,mi,strict=True)))
def parts(w):
    if len(w)!=2928:return None
    x=int.from_bytes(w,'little');p=x%2**PAY;x>>=PAY;gs=[]
    for width in WIDTH:gs.append(x%2**width);x>>=width
    return None if x else (p,tuple(gs))
def parent(p,gs):
    x=0
    for g,w in reversed(list(zip(gs,WIDTH,strict=True))):
        assert 0<=g<1<<w;x=x*2**w+g
    assert 0<=p<2**PAY
    return (p+(x<<PAY)).to_bytes(2928,'little')
def pack(w):
    v=parts(w)
    if v is None:return None
    p,gs=v;n=rank(gs)
    return None if n is None else (p+(n<<PAY)).to_bytes(2927,'little')
def expand(w):
    if len(w)!=2927:return None
    x=int.from_bytes(w,'little');gs=unrank(x>>PAY)
    return None if gs is None else parent(x%2**PAY,gs)
