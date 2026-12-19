"""Partial counts by the set of matching labels in each history."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod

from contraction import geometry, grid_weights
from curves import capacity_count
from octopus import accepted, mass, product, sizes
from selection import local_terms


@lru_cache(None)
def distinct(p):
    """Return (joint, capacity) masses at each positive active count up to K."""
    poly = sizes(p.t,p.k)[p.k]
    cap = p.budget
    k = p.K
    powers = [(1,)]
    for i in range(k):
        powers.append(product(powers[-1],poly,cap))
    A = accepted(p)
    assert sum(powers[-1]) == A
    chunks = [()]
    for i in range(1,k+1):
        chunks.append(tuple(v*sum(powers[k-i][:cap+1-j]) for j,v in enumerate(powers[i])))
        assert sum(chunks[i]) == A
    @lru_cache(None)
    def assignments(n,r):
        if r == 0:
            return (1,) if n == 0 else ()
        row = [0]*(cap+1)
        for d in range(1,n-r+2):
            other = assignments(n-d,r-1)
            if other:
                mult = comb(n,d)
                for i,v in enumerate(product(chunks[d],other,cap)):
                    row[i] += mult*v
        return tuple(row)
    @lru_cache(None)
    def onto(n,r):
        if r == 0:
            return int(n == 0)
        return sum(comb(n,i)*onto(n-i,r-1) for i in range(1,n-r+2))
    results = {}
    for r in range(1,k+1):
        common = F((p.D-1)**((r-1)*k), p.D**(r*k)*p.n**k)
        c = common*F(sum(assignments(k,r)), A**r)
        h = common*onto(k,r)
        assert 0 < c <= h
        results[r] = (c,h)
    return results


@lru_cache(None)
def singletons(p, maximum):
    """Every active history hits a single bucket. Sum over their destinations."""
    P = sizes(p.t,p.k)[p.k]
    rest = (1,)
    for _ in range(p.K-1):
        rest = product(rest,P,p.budget)
    weights = [sum(rest[:max(0,p.budget-i+1)]) for i in range(len(P))]
    choices = [[0]*len(P) for _ in range(maximum+1)]
    # D=1 leaves only the matching bucket in the avoidance polynomial.
    for mult, target, avoid in local_terms(p.t,p.k,1):
        a = sum(x*w for x,w in zip(avoid,weights))
        weight = mult
        for row in choices:
            for i,x in enumerate(target):
                if x:
                    row[i] += weight*x
            weight *= a
    assert not any(choices[0]) and all(min(row)>=0 for row in choices)
    assert choices[1]==[x*w for x,w in zip(P,weights)]
    out = {}
    for counts in combinations_with_replacement(range(1,maximum-p.K+2),p.K):
        j = sum(counts)
        if j > maximum:
            continue
        mult = factorial(p.K)//prod(factorial(u) for u in Counter(counts).values())
        mult *= factorial(j)//prod(factorial(u) for u in counts)
        label = F((p.D-1)**(j*(p.K-1)), p.D**(p.K*j))
        v = [choices[m] for m in counts]
        den = p.n**p.K*accepted(p)**j
        c = F(mass(v,p.budget),den)
        h = F(prod(map(sum,v)),den)
        u = F(prod(capacity_count(p.t,p.k,m) for m in counts),p.n**p.K)
        assert 0 <= c <= h <= u
        out[j] = tuple(x+mult*label*y for x,y in zip(out.get(j,(0,0,0)),(c,h,u)))
    return out


def multinomial(items):
    return factorial(len(items))//prod(factorial(v) for v in Counter(items).values())


@lru_cache(None)
def stars(p,maximum):
    low,n,cap = geometry(p)
    poly = sizes(p.t,p.k)[p.k]
    rest=(1,)
    for _ in range(p.K-1):
        rest=product(rest,poly,p.budget)
    weights=[sum(rest[:max(0,p.budget-i+1)]) for i in range(len(poly))]
    leaf=[[0]*n for _ in range(maximum)]
    both=[[[0]*n for _ in range(n)] for _ in range(maximum)]
    for mult,target,avoid in local_terms(p.t,p.k,1):
        a=sum(x*w for x,w in zip(avoid,weights))
        f=[(i,x) for i,x in enumerate(target[low:]) if x]
        v=[(i,x) for i,x in enumerate(avoid[low:]) if x]
        w=mult
        for one,two in zip(leaf,both):
            for i,x in f:
                scale=w*x
                one[i]+=scale
                row=two[i]
                for j,y in v:
                    row[j]+=scale*y
            w*=a
    assert min(x for z in both for row in z for x in row)>=0
    degree=p.K*(n-1)
    grid=grid_weights(degree,cap)
    def horner(row,x):
        v=0
        for a in reversed(row):
            v=v*x+a
        return v
    evaluated=[([tuple(horner(row,x) for row in matrix) for matrix in both],
                horner(poly[low:],x), w) for x,w in grid]
    answer={}
    for q in range(2,p.K+1):
        for outside in combinations_with_replacement(range(1,maximum),p.K-q):
            spare=maximum-1-sum(outside)
            if spare<0:
                continue
            plain=[leaf[m] for m in outside]
            base=(1,)
            for row in plain:
                base=product(base,row,cap)
            plain_total=prod(map(sum,plain))
            for inside in combinations_with_replacement(range(spare+1),q):
                j=1+sum(outside)+sum(inside)
                if j>maximum:
                    continue
                joint=dropped=0
                for vectors,value,w in evaluated:
                    rows=[vectors[i] for i in inside]
                    weight=w*value**len(outside)
                    joint+=weight*mass([base]+rows,cap)
                    dropped+=weight*plain_total*prod(map(sum,rows))
                div=factorial(degree)
                assert joint%div==dropped%div==0
                label=F((p.D-1)**((j-1)*(p.K-1)+p.K-q),p.D**(p.K*j))
                ways=j*comb(p.K,q)*multinomial(inside)*multinomial(outside)
                ways*=factorial(j-1)//prod(factorial(i) for i in inside+outside)
                den=div*p.n**p.K*accepted(p)**j
                c,h=F(joint,den),F(dropped,den)
                upper=F(prod(capacity_count(p.t,p.k,i) for i in
                             outside+tuple(x+1 for x in inside)),p.n**p.K)
                assert 0<=c<=h<=upper
                answer[j]=tuple(a+ways*label*b for a,b in
                                zip(answer.get(j,(0,0,0)),(c,h,upper)))
    return answer
