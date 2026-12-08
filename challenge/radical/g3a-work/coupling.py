"""Exact transport on sorted sums; exchangeability lifts it to ordered rows.
A mass p of real quartets suffices to supply independent surrogate sums.
Sort both quadruples. Supplies = products of real row counts times the number
of distinct permutations; demands use the independent surrogate probabilities.
Send flow only between types that dominate coordinate by coordinate. Apply a
common uniform permutation to a transported pair; this restores the correct
ordered laws. Conditional on their sums, use independent coordinatewise
couplings of uniform bounded words within each row (the log-concave quantile
construction in pooled.py). The smaller histories now have independent rows.
This proof uses full flow, not an assumption about the marginal probabilities.
"""
from coverage import *
from itertools import combinations_with_replacement
from math import factorial
from collections import deque
def multiset(a):return factorial(len(a))//prod(factorial(x) for x in Counter(a).values())

def types(weights,goal=None):
    return [(a,multiset(a)*prod(weights[i] for i in a)) for a in combinations_with_replacement(weights,4)
             if goal is None or sum(a)==goal]

def feasible(actual,sur,p=F(1)):
    A=sum(x for a,x in actual); B=sum(y for b,y in sur)
    # capacities: actual n/A, demands p*m/B; common unit A*B*den(p).
    n=len(actual); m=len(sur); start=n+m; end=start+1
    adj=[[] for _ in range(end+1)]
    def edge(i,j,c):
        a=[j,c,None];b=[i,0,a];a[2]=b;adj[i].append(a);adj[j].append(b)
    total=A*B*p.numerator
    for i,(a,x) in enumerate(actual):edge(start,i,x*B*p.denominator)
    for j,(b,y) in enumerate(sur):edge(n+j,end,y*A*p.numerator)
    for i,(a,x) in enumerate(actual):
        for j,(b,y) in enumerate(sur):
            if all(k>=h for k,h in zip(a,b)):edge(i,n+j,total)
    flow=0
    while flow<total:
        dist=[-1]*len(adj);dist[start]=0;queue=deque([start])
        while queue:
            i=queue.popleft()
            for j,c,_ in adj[i]:
                if c and dist[j]<0:dist[j]=dist[i]+1;queue.append(j)
        if dist[end]<0:break
        offset=[0]*len(adj)
        def push(i,f):
            if i==end:return f
            while offset[i]<len(adj[i]):
                e=adj[i][offset[i]];j,c,b=e
                if c and dist[i]+1==dist[j]:
                    v=push(j,min(c,f))
                    if v:e[1]-=v;b[1]+=v;return v
                offset[i]+=1
            return 0
        while (v:=push(start,total-flow)):flow+=v
    return flow==total

def mix(caps,k,S,a,b,prob,p=F(1)):
    assert k==4
    actual=types({i:len(words(caps,i)) for i in range(a,b+1)},S)
    sur=types(prob)
    assert feasible(actual,sur,p),(S,prob,p)
    d=__import__('math').lcm(*(len(words(caps,i)) for i in prob))
    return tuple(prob.get(i,0)*d//len(words(caps,i)) for i in range(sum(caps)+1))

if __name__=='__main__':
    for S,a,b,ps in [(44,9,13,[{9:4,10:3,11:3},{9:3,10:4,11:3},{9:4,10:4,11:2}]),
        (39,0,27,[{0:1,3:4,5:10,7:25,8:30,9:30},{0:1,3:8,5:17,7:24,8:25,9:25},
                    {0:1,3:8,5:17,7:24,9:50},{0:1,3:8,5:15,7:26,9:50}])]:
        A=types({i:len(words(SO[0],i)) for i in range(a,b+1)},S)
        for pr in ps:
            print(S,pr,[(p,feasible(A,types(pr),p)) for p in [F(1),F(95,100),F(9,10)]],flush=True)
