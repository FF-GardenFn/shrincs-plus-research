"""Active label patterns with at most one cycle per component after summing leaves."""
import sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
from math import factorial, prod

from contraction import geometry, sumprod
from curves import capacity_count
from contraction import grid_weights
from octopus import sizes, product, accepted
from selection import local_terms
from parameters import PUBLISHED


def pattern(k, masks):
    """Remove singleton histories. The others are vertices, a two-hit column an edge."""
    multi = [u for u in masks if u & (u-1)]
    unary = [[] for _ in multi]
    adjacency = [[] for _ in multi]
    scalars = []
    for i in range(k):
        s = masks.count(1<<i)
        ends = [j for j,u in enumerate(multi) if u>>i & 1]
        if len(ends)>2 or (not ends and not s):
            return None
        if not ends:
            scalars.append(s)
        elif len(ends)==1:
            unary[ends[0]].append(s)
        else:
            a,b=ends
            adjacency[a].append((b,s,i))
            adjacency[b].append((a,s,i))
    # Peel degree-zero and degree-one vertices. Bind each hanging tree to
    # its parent by recording the singleton count on the intervening edge.
    branches=[[] for _ in multi]
    trees,cycles=[],[]
    def node(v):
        return tuple(sorted(unary[v])),tuple(sorted(branches[v]))
    remaining=set(range(len(multi)))
    while True:
        v=next((v for v in sorted(remaining) if len(adjacency[v])<=1),None)
        if v is None:
            break
        remaining.remove(v)
        if adjacency[v]:
            u,s,i=adjacency[v][0]
            branches[u].append((s,node(v)))
            adjacency[u].remove((v,s,i))
        else:
            trees.append(node(v))
    if any(len(adjacency[v])!=2 for v in remaining):
        return None
    while remaining:
        v=min(remaining)
        seq=[]
        previous=-1
        while v in remaining:
            remaining.remove(v)
            u,s,i=next(item for item in adjacency[v] if item[2]!=previous)
            seq.append((node(v),s))
            v,previous=u,i
        assert len(seq)>=2
        cycles.append(min(tuple(seq[i:]+seq[:i]) for i in range(len(seq))))
    return tuple(sorted(scalars)),tuple(sorted(trees)),tuple(sorted(cycles))


def classes(p,j):
    groups=Counter()
    capacity=F(0)
    for masks in combinations_with_replacement(range(1,2**p.K),j):
        multi = sum(bool(u & (u-1)) for u in masks)
        if multi<2 or multi>p.K:
            continue
        once = twice = 0
        forbidden = False
        for u in masks:
            if u & (u-1):
                if twice & u:
                    forbidden = True
                    break
                twice |= once & u
                once |= u
        if forbidden:
            continue
        key=pattern(p.K,masks)
        if key is None:
            continue
        hits=[sum(u>>i & 1 for u in masks) for i in range(p.K)]
        count=factorial(j)//prod(factorial(x) for x in Counter(masks).values())
        count*=(p.D-1)**(p.K*j-sum(hits))
        groups[key]+=count
        capacity+=count*prod(capacity_count(p.t,p.k,m) for m in hits)
    return groups,F(capacity,p.D**(p.K*j)*p.n**p.K)


def kernels(p, maximum):
    """For s singleton histories and d=0,1,2 other matching histories."""
    low,n,cap=geometry(p)
    P=sizes(p.t,p.k)[p.k]
    rest=(1,)
    for _ in range(p.K-1):
        rest=product(rest,P,p.budget)
    weights=[sum(rest[:max(0,p.budget-j+1)]) for j in range(len(P))]
    data=[[[0]*(1+n+n*n) for _ in range(n)] for _ in range(maximum+1)]
    for w,target,avoid in local_terms(p.t,p.k,1):
        val=sum(a*b for a,b in zip(avoid,weights))
        vec=avoid[low:]+(0,)*(len(P)-len(avoid))
        assert len(vec)==n
        entries=[(i,x) for i,x in enumerate(target[low:]) if x]
        pairs = [(0, 1)] + [(1+j, x) for j, x in enumerate(vec) if x]
        pairs.extend((1+n+i*n+j, a*b) for i, a in enumerate(vec) if a
                     for j, b in enumerate(vec[:i+1]) if b)
        for mat in data:
            for i,x in entries:
                dest=mat[i]
                scale=w*x
                for j,y in pairs:
                    dest[j]+=scale*y
            w*=val
    for array in data:
        for row in array:
            for i in range(n):
                for j in range(i):
                    row[1+n+j*n+i] = row[1+n+i*n+j]
    assert all(x>=0 for m in data for row in m for x in row)
    return data


def evaluate(data, p, x):
    low,n,cap=geometry(p)
    P=sizes(p.t,p.k)[p.k][low:]
    flat=[]
    for m in data:
        v=m[-1].copy()
        for row in m[-2::-1]:
            v=[a*x+b for a,b in zip(v,row)]
        flat.append(v)
    cells=[v[0] for v in flat]
    vectors=[v[1:1+n] for v in flat]
    matrices=[[v[i:i+n] for i in range(n+1,len(v),n)] for v in flat]

    dot = sumprod
    @lru_cache(None)
    def prefix(key, hooks):
        unary, branches=key
        missed=p.K-len(unary)-len(branches)-hooks
        assert missed>=0
        factors=[P]*missed+[vectors[s] for s in unary]
        factors.extend(edge(s,child) for s,child in branches)
        v=(1,)
        for f in factors:
            v=product(v,f,cap)
        u=list(accumulate(v))
        u.extend([u[-1]]*(cap+1-len(u)))
        return u[::-1]+[0]*(2*n)
    @lru_cache(None)
    def edge(s,child):
        v=prefix(child,1)[:n]
        return [dot(row,v) for row in matrices[s]]
    @lru_cache(None)
    def step(key,s):
        u=prefix(key,2)
        return [[dot(u[i:i+n],v) for v in matrices[s]] for i in range(n)]
    @lru_cache(None)
    def cycle(seq):
        ans=step(*seq[0])
        for z in seq[1:-1]:
            transposed=list(zip(*step(*z)))
            ans=[[dot(row,col) for col in transposed] for row in ans]
        return sum(dot(row,col) for row,col in zip(ans,zip(*step(*seq[-1]))))
    def solve(key):
        scalars,trees,cycles=key
        return (prod(cells[s] for s in scalars)*prod(prefix(t,0)[0] for t in trees)
                *prod(cycle(s) for s in cycles))
    return solve


def network(p, counts):
    low,n,cap=geometry(p)
    degree=p.K*(n-1)
    groups={j:classes(p,j) for j in counts}
    data=kernels(p,max(counts)-2)
    result={j:[0,0] for j in counts}
    grid=dict(grid_weights(degree,cap))
    grid.setdefault(1,0)
    for x,w in grid.items():
        f=evaluate(data,p,x)
        for j,(cases,u) in groups.items():
            total=sum(v*f(key) for key,v in cases.items())
            result[j][0]+=w*total
            if x==1:
                result[j][1]=total
    rows={}
    for j,(a,b) in result.items():
        cases,u=groups[j]
        den=p.n**p.K * (accepted(p)*p.D**p.K)**j
        assert a%factorial(degree)==0
        c,h=F(a//factorial(degree),den),F(b,den)
        assert 0<=c<=h<=u
        rows[j]=c,h,u
    return rows


if __name__=="__main__":
    for i,values in network(PUBLISHED["intro"][0],(5,6)).items():
        print(i,*values)


def exhaustive():
    from itertools import product as tuples
    from enumerate_small import candidates
    from parameters import TOY, Params
    for p,counts in ((TOY,(2,3)),(Params(3,1,3,1,7),(2,3))):
        rows=list(candidates(p))
        def label_bits(h):
            return sum(1<<i for i in range(p.K) if h>> (i*p.D*p.t) & (2**p.t-1))
        targets=[(h,ok) for h,ok in rows if label_bits(h)==2**p.K-1]
        histories=[(h,label_bits(h)) for h,ok in rows if ok]
        for j,(c,h,u) in network(p,counts).items():
            joint=dropped=bound=0
            for row in tuples(histories,repeat=j):
                masks=[m for _,m in row]
                if 0 in masks or sum(bool(m&(m-1)) for m in masks)<2:
                    continue
                # Here there are at most three coordinates. Exclude any
                # triple incidence and the only possible two-cycle component.
                both=[x for x in masks if x&(x-1)]
                if any(sum((x>>i)&1 for x in both)>2 for i in range(p.K)):
                    continue
                if both.count(7)>=2:
                    continue
                union=0
                for v,m in row:
                    union |= v
                for v,ok in targets:
                    if union&v==v:
                        dropped+=1
                        joint+=ok
                bound+=prod(capacity_count(p.t,p.k,sum(x>>i&1 for x in masks)) for i in range(p.K))
            den=len(histories)**j*len(targets)
            assert (c,h,u)==(F(joint,den),F(dropped,den),F(bound,den))
