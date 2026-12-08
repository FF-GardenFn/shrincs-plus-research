"""Local counting kernels for the short-forest upper certificate; see MOMENTS-2.md.

Regular rows keep the full word (F, M) or the rank quotient (Q).  A quotient
has four possible words: use donor coordinate maxima and target minima.  A
sole exact donor with no cross help must still have the very same quotient.
Sums over a mask use inclusion-exclusion BEFORE any division/rounding.
"""
from collections import Counter
from fractions import Fraction as Rat
from functools import lru_cache as cache0
from itertools import product
from math import comb, prod, isqrt
from kill_test import FIRST, MID, LAST, words

cache = cache0(None)
UNIT = 1 << 256
MCAP = 7

def ceildiv(a, b):
    return -(-a // b)

def grid(p):
    return ceildiv(p.numerator * UNIT, p.denominator)

def ceilsqrt(a):
    return isqrt(a-1)+1 if a else 0

def tabshape(caps):
    dims = tuple(x+1 for x in caps)
    strides = tuple(prod(dims[i+1:]) for i in range(len(dims)))
    return dims, strides

def transform(a, dims, strides, inverse=False):
    # Four successive prefix sums (or their finite differences).
    for size, stride in zip(dims,strides):
        block = size*stride
        for k in range(0,len(a),block):
            inds = (range(k+block-1,k+stride-1,-1) if inverse else range(k+stride,k+block))
            for j in inds:
                if inverse: a[j] -= a[j-stride]
                else: a[j] += a[j-stride]
    return a

def prefix(caps, ws):
    dims, strides = tabshape(caps)
    a = [0] * prod(dims)
    for w in ws: a[sum(x*s for x,s in zip(w,strides))] += 1
    return transform(a,dims,strides)

def thresholds(ws, two):
    if not two: return Counter(ws)
    # Two independent targets at the same leaf: each required threshold is
    # the larger of the two. P(max <= x) is exactly P(word <= x)^2.
    caps = tuple(map(max,zip(*ws)))
    dims,strides = tabshape(caps)
    mass = transform([x*x for x in prefix(caps,ws)],dims,strides,True)
    assert min(mass)>=0 and sum(mass)==len(ws)**2
    return {w:f for w,f in zip(product(*(range(d) for d in dims)),mass) if f}

@cache
def foreign(mask):
    # Count assignments of u foreign nonmatching labels with NO marked
    # sibling block fully occupied. Inclusion-exclusion over filled blocks;
    # covering k required distinct labels among the 15 scrambled labels.
    sizes = [8>>d for d in range(4) if mask>>d&1]
    terms = Counter()
    for b in range(1<<len(sizes)):
        k=sum(x for j,x in enumerate(sizes) if b>>j&1)
        for j in range(k+1): terms[15-j]+=(-1)**(b.bit_count()+j)*comb(k,j)
    return [sum(c*x**u for x,c in terms.items()) for u in range(65)]

@cache
def regular(kind,two):
    caps,total,_ = FIRST if kind=='F' else MID
    full=words(caps,total)
    if kind=='Q':
        chunks=[full[j:j+4] for j in range(0,len(full),4)]
        donors=[tuple(map(max,zip(*w))) for w in chunks]
        targets=[tuple(map(min,zip(*w))) for w in chunks]
    else: targets=donors=full
    n=len(targets)
    tt=thresholds(targets,two)
    dims,st=tabshape(caps); cdf=prefix(caps,donors)
    cells = [(v,o) for v in range(MCAP) for o in range(MCAP-v)]
    out={(v,o):[0]*65 for v,o in cells}
    for mask in range(16):
        hist=Counter()
        for w,f in tt.items():
            idx=len(cdf)-1; b=0
            for i in range(4):
                a=cdf[idx] if idx>=0 else 0
                if mask>>i&1:
                    idx=idx-(caps[i]+1-w[i])*st[i] if w[i] and idx>=0 else -1
                else: b += (8>>i)*a
            hist[(cdf[idx] if idx>=0 else 0,b)]+=f
        cross=foreign(mask); sign=(-1)**mask.bit_count()
        for v,o in cells:
            s=sign*sum(f*a**v*b**o for (a,b),f in hist.items())
            arr=out[v,o]
            for u,t in enumerate(cross): arr[u]+=s*t
    tab={}
    for (v,o),arr in out.items():
        for u,x in enumerate(arr):
            den=n**(v+o+1+two)*15**(o+u)
            assert 0<=x<=den
            tab[v,o,u]=ceildiv(UNIT*x,den)
    # No off-path nonmatches: one donor supplies all same-leaf digits.
    # For Q this is a separate necessary test, stronger than min/max.
    eq=ceildiv(UNIT,n**(1+two))
    assert eq<=tab[1,0,0] and (kind=='Q' or eq==tab[1,0,0])
    tab[1,0,0]=eq
    return tab

@cache
def terminal(shape=LAST, limit=MCAP):
    """Exact one- and two-target terminal counts for all m<7; same history.

    Condition on the four named leaf occupancies. A target needs an own
    visitor. Its two guard thresholds are maxima at that leaf. The inner
    path digit is free if the sibling is visited; otherwise it uses its own
    maximum. The outer path digit is free if the other half is visited;
    otherwise it uses the maximum of the whole occupied half.
    """
    caps,total,_=shape; ws=words(caps,total); n=len(ws); top=caps[0]
    dims,st=tabshape(caps); cdf=prefix(caps,ws); size=len(cdf)
    assert total>caps[0]+caps[1] and (shape!=LAST or n==5279)
    # H(m,h,k,free1,power) = sum over m ordered own words with max[0]<=k
    # of (# admissible targets allowing outer digit <=h)^power, no division.
    # Only (h,k)=(h,h),(h,h-1) are needed. For m>0 the histogram of maxima
    # in the last three coordinates, restricted to first digit <=k, has CDF
    # CDF(k,x1,x2,x3)^m. Differences compute it in one sweep.
    H={}; outer=[cdf[(h+1)*st[0]-1] for h in range(dims[0])]
    for m in range(1,limit):
        for k in range(dims[0]):
            start=k*st[0]; a=[z**m for z in cdf[start:start+st[0]]]
            mass=transform(a,dims[1:],st[1:],True)
            assert min(mass)>=0 and sum(mass)==outer[k]**m
            for h in range(k,min(k+2,dims[0])):
                ix=h*st[0]; a0=b0=a1=b1=0
                for i,f in enumerate(mass):
                    if f:
                        x=cdf[ix+i]; y=cdf[ix+caps[1]*st[1]+i%st[1]]
                        a0+=f*x; b0+=f*x*x; a1+=f*y; b1+=f*y*y
                H[m,h,k,False,1]=a0; H[m,h,k,False,2]=b0
                H[m,h,k,True,1]=a1; H[m,h,k,True,2]=b1
    def hs(m,h,k,s,p): return 0 if k<0 else H[m,h,k,s,p]
    def only(a,b,c,p):  # own, sibling, opposite half; expectation (word density)^p
        if not a: return Rat(0)
        if c:
            return Rat(hs(a,top,top,b>0,p),n**(a+p))
        num=sum(hs(a,h,h,b>0,p)*outer[h]**b -
                hs(a,h,h-1,b>0,p)*(outer[h-1] if h else 0)**b for h in range(top+1))
        return Rat(num,n**(a+b+p))
    def both(k,i,j):
        a,b=k[i],k[j]
        if not a or not b: return Rat(0)
        s,t=k[i^1],k[j^1]; c=sum(k)-a-s; d=sum(k)-b-t
        if i==j: return only(a,s,c,2)
        if c and d: return only(a,s,c,1)*only(b,t,d,1)
        # Two distinct occupied leaves and an empty opposite half: siblings.
        assert j==i^1 and not c and not d
        num=sum(hs(a,h,h,True,1)*hs(b,h,h,True,1)-
                hs(a,h,h-1,True,1)*hs(b,h,h-1,True,1) for h in range(top+1))
        return Rat(num,n**(a+b+2))
    one=[0]; twin=[0]
    for m in range(1,limit):
        p1=p2=Rat(0)
        for a in range(m+1):
            for b in range(m-a+1):
                for c in range(m-a-b+1):
                    k=(a,b,c,m-a-b-c); mult=comb(m,a)*comb(m-a,b)*comb(m-a-b,c)
                    # Fix first target leaf to zero by XOR symmetry.
                    p1+=mult*only(a,b,m-a-b,1)
                    p2+=mult*sum(both(k,0,j) for j in range(4))/4
        p1/=4**m; p2/=4**m
        assert p1*p1<=p2<=p1<=1
        if m==1: assert p1==Rat(1,4*n) and p2==p1*p1
        one.append(grid(p1)); twin.append(grid(p2))
    return one+[UNIT],twin+[UNIT]
