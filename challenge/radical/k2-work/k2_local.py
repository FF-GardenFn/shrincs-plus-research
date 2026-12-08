"""Local integer inclusion-exclusion for the physical row or one of its ablations.
Output probabilities are bracketed in units 2^-224. No simulation."""
from collections import Counter
from functools import lru_cache as memo
from math import comb, prod
from occupancy import U, count, surj, ceil

@memo(None)
def words(caps,s):
    if s<0 or s>sum(caps): return ()
    if not caps: return ((),)
    return tuple((i,)+w for i in range(max(0,s-sum(caps[1:])),min(caps[0],s)+1)
                 for w in words(caps[1:],s-i))

@memo(None)
def eqmiss(caps,s,masked):
    # Avoid each specified digit by inclusion/exclusion on its equality.
    if not masked: return count(tuple(c+1 for c in caps),s) if s>=0 else 0
    i,t=masked[-1]
    return (eqmiss(caps,s,masked[:-1])-
            eqmiss(caps[:i]+caps[i+1:],s-t,masked[:-1]))

@memo(None)
def histograms(shape,mode):
    caps,s,g=shape; d=len(caps)-g; D=1<<d
    W=words(caps,s); N=len(W); out=[]
    for mask in range(1<<len(caps)):
        hist=Counter()
        for t in W:
            lens=[c+1 for c in caps]; b=0
            if mode=='eq':
                a=eqmiss(caps,s,tuple((j,t[j]) for j in range(len(caps)) if mask>>j&1))
            else:
                for j in range(len(caps)):
                    if j<d:
                        k=1<<(d-j-1)
                        if mode=='div' and not g and k==1: b+=N # partner gives no help at all
                        elif not mask>>j&1: b+=k*count(tuple(lens),s)
                    if mask>>j&1: lens[j]=t[j]
                a=count(tuple(lens),s)
            if mode in ('eq','dom'): b=(D-1)*N  # only exact-edge donors can help
            hist[a,b]+=1
        out.append(hist)
    return out

@memo(None)
def crosscounts(d,mask,n):
    # Number of sequences of h nonmatching foreign labels that do NOT fill
    # ANY marked sibling block, for h=0..n (disjoint blocks partition D-1).
    acc=[1]+[0]*n
    for i in range(d):
        k=1<<(d-1-i)
        w=[k**h-(surj(h,k) if mask>>i&1 else 0) for h in range(n+1)]
        acc=[sum(comb(h,l)*acc[h-l]*w[l] for l in range(h+1)) for h in range(n+1)]
    return acc

@memo(None)
def loc(shape,mode='phys',K=7,H=18):
    caps,s,g=shape; d=len(caps)-g; D=1<<d; N=count(tuple(x+1 for x in caps),s)
    H=H if not g and mode in ('phys','foreign1') else 0
    cells=[(v,o) for o in range(K+1) for v in range(K+1-o)]
    if mode=='row':
        return {(v,o,0):(U*(N**v-(N-1)**v)//N**v,ceil(U*(N**v-(N-1)**v),N**v)) for v,o in cells}
    acc={c:[0]*(H+1) for c in cells}
    hs=histograms(shape,mode if mode in ('eq','dom','div') else 'direct')
    for mask,hist in enumerate(hs):
        sign=(-1)**mask.bit_count()
        h=crosscounts(d,mask if mode=='phys' else mask & (1<<(d-1)),H)
        for v,o in cells:
            a=sign*sum(n*x**v*y**o for (x,y),n in hist.items())
            for j in range(H+1):acc[v,o][j]+=a*h[j]
    out={}
    for (v,o),vals in acc.items():
        base=N**(1+v+o)*(D-1)**o
        for j,num in enumerate(vals):
            den=base*(D-1)**j
            assert 0<=num<=den
            out[v,o,j]=U*num//den,ceil(U*num,den)
    return out
