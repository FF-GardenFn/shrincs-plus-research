"""Independent exhaustive check of the antichain and joint closure on small trees."""
from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from frontier_geometry import frontier,digits,level,words
from frontier_coverage import histogram,probability

@lru_cache(None)
def literal(h,u):
    a=[((u,None),),((u,0),)] # None is a seed; 0 marks a closed node before decorating
    if h:a += [l+r for l in literal(h-1,2*u) for r in literal(h-1,2*u+1)]
    return a

def openings(h,n,s,L,w,v):
    g=level(h,1,n-1,s,L-s)
    gs=[x for x in literal(h,1) if len(x)==n and sum(a is None for _,a in x)==s and
        sum(1<<(h+1-u.bit_length()) for u,a in x if a is None)==L]
    named={tuple((u,None if seed else 0) for u,seed in frontier(h,n,s,L-s,i)) for i in range(g)}
    assert named==set(gs) and len(gs)==g
    ws={ds for ds in product(range(w+1),repeat=n-s) if sum(ds)==v}
    assert ws=={digits(n-s,w,v,i) for i in range(words(n-s,w,v))}
    out=[]
    for t in gs:
        for ds in ws:
            it=iter(ds);out.append(frozenset((u,-1 if a is None else w-next(it)) for u,a in t))
    return out

def saturate(h,w,items):
    # S=-1, base=0, final=w. Repeat strictly forward operations to a fixed point.
    z=set(items)
    while True:
        old=len(z)
        for u,s in list(z):
            if s==-1:
                if u>=1<<h:z.add((u,0))
                else:z.update(((2*u,-1),(2*u+1,-1)))
            elif s<w:z.add((u,s+1))
            if u>1 and (u,w) in z and (u^1,w) in z:z.add((u//2,0))
        if old==len(z):return frozenset(z)

def case(h,n,s,L,w,v):
    o=openings(h,n,s,L,w,v);z=[saturate(h,w,x) for x in o]
    assert all(sum(y<=zz for y in o)==1 for zz in z)
    count=0
    for i,a in enumerate(o):
        for j,b in enumerate(o):
            U=saturate(h,w,a|b)
            assert U==z[i]|z[j]
            count+=sum(y<=U for y in o)
    g=level(h,1,n-1,s,L-s)
    certificate=probability(histogram(h,n,s,L-s,1000),g,n-s,w,v)
    exact=F(count,len(o)**3)
    assert certificate<=exact
    print('toy',h,n,s,L,w,v,'openings',len(o),'full coverage',exact,'assigned-side lower',certificate)

if __name__=='__main__':
    case(2,3,1,1,2,2)
    case(3,5,2,3,1,1)
