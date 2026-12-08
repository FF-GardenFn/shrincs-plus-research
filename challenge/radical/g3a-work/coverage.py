"""Recompute the local hit/miss inclusion-exclusion and sparse owner DP.
All probability arithmetic is integer, directed upwards, at the entry's precision.
Row words encode remaining steps: prior >= target gives a direct opening.
"""
from functools import lru_cache
from math import comb, prod
from collections import Counter
from fractions import Fraction as F

cache = lru_cache(None)
U = 1 << 224
T = 1 << 37
LIFE = (1 << 40) + (1 << 31) + (1 << 20)
RATE = F((1 << 129) - 64 * (((1 << 128)//35)+1) - 4, 1 << 256)
ALLOW = RATE * F(1 << 50, (1 << 50)+1)
GATE = F(1209*(1<<37)*(1<<64)*(61777*375*240**5)*(8950*240**4*1218*510),1<<256)
S0, SO, SG, SL = ((6,9,10,9),12), ((7,8,8,4),11), ((5,6,7,6,7),12), ((5,7,11,14),17)
QMAX=67

def ceil(n,d): return -(-n//d)
def rnd(n): return (n+U-1)>>224
def rnd2(n): return (n+U*U-1)>>448

@cache
def binrow(d,n): return tuple(ceil(U*comb(n,k)*(d-1)**(n-k),d**n) for k in range(n+1))

def masses(L,up=True,n=68):
    rd=ceil if up else lambda a,b:a//b
    b=rd(U*(T-1),T); p=U; e=L
    while e:
        if e & 1: p=rd(p*b,U)
        b=rd(b*b,U); e>>=1
    a=[p]
    for k in range(n): a.append(rd(a[-1]*(L-k),(k+1)*(T-1)))
    return a

@cache
def surj(k,n):
    return sum((-1)**j*comb(k,j)*(k-j)**n for j in range(k+1))
@cache
def bu(q,locations):
    if q<16:return 0
    return min(U,locations*ceil(U*sum(comb(q,k)*240**(q-k)*surj(16,k) for k in range(16,q+1)),256**q))

@cache
def cross(mask,n):
    sizes=(8,4,2,1)
    def rec(i,r):
        if i==4:return int(r==0)
        k=sizes[i]
        return sum(comb(r,a)*(k**a - (surj(k,a) if mask>>i&1 else 0))*rec_cached(i+1,r-a) for a in range(r+1))
    rec_cached=cache(rec)
    return rec_cached(0,n)

@cache
def words(caps,s):
    if not caps: return ((),) if s==0 else ()
    return tuple((x,)+w for x in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1) for w in words(caps[1:],s-x))

@cache
def box(limits,s):
    if min(limits,default=1)<=0:return 0
    # coefficient with lengths (not inclusive caps). Make carries impossible.
    bits=prod(limits).bit_length(); mask=(1<<bits)-1
    return (prod(((1<<(k*bits))-1)//mask for k in limits)>>(bits*s)) & mask

@cache
def wbox(lengths,s):
    if isinstance(s,int):return box(lengths,s)
    return sum(n*box(lengths,i) for i,n in enumerate(s) if n)

def misscounts(caps,s,mask,dep,w):
    n=len(caps)
    def cnt(cut):
        if (mask >> cut)&1:return 0
        return wbox(tuple(w[i] if i<cut and mask>>i&1 else c+1 for i,c in enumerate(caps)),s)
    return cnt(n),sum((1 << (dep-1-j))*cnt(j) for j in range(dep))

@cache
def local(shape,guard,cutm=None,cutu=18,target=None,down=False):
    caps,s=shape; dep=len(caps)-int(guard); d=1<<dep
    ws=[(w,1) for w in words(caps,s)] if isinstance(s,int) else [
        (w,n) for i,n in enumerate(s) if n for w in words(caps,i)]
    N=sum(h for w,h in ws); J=1<<len(caps)
    if cutm is None:cutm=8 if guard else 6
    # Store the moments of the numbers of exact-edge and other-edge ways
    # to miss every coordinate in each mask. Average target words equally.
    targetws=ws if target is None else [(w,1) for w in words(caps,target)]
    Nt=sum(h for w,h in targetws)
    moments={}
    for mask in range(J):
        hist=Counter()
        for w,h in targetws:hist[misscounts(caps,s,mask,dep,w)]+=h
        p=[0]*((cutm+1)*(cutm+1))
        for (a,b),h in hist.items():
            ap=h
            for v in range(cutm+1):
                plus=ap; ix=v*(cutm+1)
                for o in range(cutm-v+1):
                    p[ix+o]+=plus; plus*=b
                ap*=a
        moments[mask]=p
    ans={}
    for v in range(cutm+1):
        for o in range(cutm-v+1):
            p=[(-1 if mask.bit_count()%2 else 1)*moments[mask][v*(cutm+1)+o] for mask in range(J)]
            for u in ([0] if guard else range(cutu+1)):
                num=sum(p) if guard else sum(a*cross(mask,u) for mask,a in enumerate(p))
                den=Nt*N**(v+o)*(d-1)**(o+u)
                assert 0<=num<=den
                ans[v,o,u]=((num*U//den) if down else ceil(num*U,den)) if den else (0 if down else U)
    return ans

@cache
def locfun(shape,guard):
    a=local(shape,guard)
    if guard:
        return lambda v,o,u: (0 if not v else a.get((v,o,0),U))
    return lambda v,o,u:a.get((v,o,u),U)

def term(fun,dep,Q):
    return [rnd(sum(b*fun(v,m-v,0) for v,b in enumerate(binrow(1<<dep,m)))) for m in range(Q+1)]

def cols(fun,z):
    # Column j of K[z,m,j], packed across m with a carry-free 512-bit stride.
    cols=[0]*(z+1)
    for m in range(z+1):
        mm=z-m; a=binrow(16,mm); k=[0]*(z+1)
        for v,b in enumerate(binrow(16,m)):
            for h,b2 in enumerate(a):
                k[v+h]+=b*b2*fun(v,m-v,mm-h)
        for j,x in enumerate(k): cols[j] |= rnd2(x) << (512*m)
    return cols

@cache
def getcols(fun,z): return cols(fun,z)

def step(q,fun,old):
    out=[]
    for z in range(q+1):
        col=getcols(fun,z)
        b=binrow(16,q-z)
        k=sum(col[j]*rnd(sum(w*old[h+j][j] for h,w in enumerate(b))) for j in range(z+1))
        line=[]
        for _ in range(z+1):
            line.append(rnd(k & ((1<<512)-1))); k>>=512
        out.append(line)
    return out

def init(q,a):
    return rnd2(sum(w*sum(y*x for y,x in zip(binrow(2,z),a[z])) for z,w in enumerate(binrow(16,q))))

def score(upper,lower,Q=QMAX,compare=None,loc_upper=None,loc_lower=None,diag_assert=True):
    """Order: both halves start at their first GL and end at their guard.
    loc_* count (pair positions x 16 suffixes) for each rare BU union.
    Lower suffix bound reads its maximum over incoming m for each z.
    """
    k1=len(upper)-2; k2=len(lower)-1 # r0 is an extra GL in upper
    if loc_upper is None:loc_upper=16*k1
    if loc_lower is None:loc_lower=16*(k2-1)
    rows=[]
    for q in range(Q+1):
        def half(fs):
            t=term(fs[-1][0],fs[-1][1],q); a=[t[:z+1] for z in range(q+1)]
            for f,_ in reversed(fs[:-1]): a=step(q,f,a)
            return a
        bot=half(lower)
        if diag_assert: assert all(row[-1]==max(row) for row in bot)
        lo=rnd(sum(w*max(row) for w,row in zip(binrow(16,q),bot)))
        up=init(q,half(upper)); a=bot
        for f,_ in reversed(upper): a=step(q,f,a)
        main=init(q,a)
        rows.append((main,lo,up,bu(q,loc_upper),bu(q,loc_lower)))
        if compare is not None:assert rows[-1]==compare[q], (q,rows[-1],compare[q])
    return rows

def price(rows,L=LIFE):
    qmax=len(rows)-1; p=masses(L,n=qmax+1)
    a=sum(rnd(p[q]*v[0]) for q,v in enumerate(rows))+2*p[-1]
    assert L-qmax < (qmax+2)*(T-1)//2
    b=sum(rnd2(p[q]*x[1]*x[3]) for q,x in enumerate(rows))
    c=sum(rnd2(p[q]*x[2]*x[4]) for q,x in enumerate(rows))
    d=sum(rnd2(p[q]*x[3]*x[4]) for q,x in enumerate(rows))
    return a,b,c,d

def rf(shape,guard=False):return locfun(shape,guard),len(shape[0])-int(guard)

def rootrows():return [rf(S0)]+[rf(SO)]*4+[rf(SG,True)],[rf(SO)]*5+[rf(SL,True)]

if __name__=='__main__':
    raise SystemExit('Use calibrate.py')
