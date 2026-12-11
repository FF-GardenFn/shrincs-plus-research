"""Optimistic edge test only: could a wider checksum beat the small-budget minimum?

No extension is used in the primary grid. For this exclusion ignore counter
work and counter *bytes*, permit unattainable top suffix savings, ignore
bottom placement, and permit different checksum widths throughout the key.
"""
from functools import lru_cache
from itertools import accumulate
from math import inf
import layers as L
import model as M
import solver as E


def edge_bound(wire,exp):
    q=20; mc=8*E.D['mean']; qc=8*E.D['p99']; kg=8*E.D['kg']
    # format: chain elements, complete leaf plus one join, largest possible
    # saved top suffix, has width outside the published grid
    kinds=[(k.n,k.unit,k.upper,False) for k in L.alphabet(q,'mixed')]
    for b in range(9,int(mc).bit_length()):
        w=1<<b; count=M.up(128,b)
        n=count+M.up((count*(w-1)).bit_length(),b)
        unit=n*w+M.tip(n)+1
        if unit-1<=mc: kinds.append((n,unit,n*(w-1),True))
    # One sibling subtree alone costs at least n*w >= 2^b. Larger omitted
    # widths already exceed the entire mean budget, whatever the top saves.
    hmax=64+E.HMAX
    nmax=(wire-17)//16
    # At exact height and element count, cheapest total cost for all lower
    # layers, distinguished only by whether at least one hypothetical wide
    # checksum was used. Every layer consumes positive height.
    dp=[[[inf]*(nmax+1) for any_wide in (0,1)] for h in range(hmax+1)]
    dp[0][0][0]=0
    steps=[(h,n,(u<<h)-1,wide) for n,u,_,wide in kinds for h in range(1,E.HMAX+1)
           if (u<<h)-1<=mc]
    for H in range(1,hmax+1):
        target0,target1=dp[H]
        for h,n,cost,wide in steps:
            if h>H: continue
            for j,old in enumerate(dp[H-h]):
                dest=target1 if wide or j else target0
                for i,x in enumerate(old[:nmax+1-n]):
                    if cost+x<dest[i+n]: dest[i+n]=cost+x
    for a in dp:
        for j,lst in enumerate(a): a[j]=list(accumulate(lst,min))

    @lru_cache(None)
    def tree_lb(H,budget):
        best=inf
        for n,u,save,wide in kinds:
            if n>budget: continue
            for h in range(1,min(E.HMAX,H)+1):
                full=(u<<h)-1
                if full>kg: break
                lower=dp[H-h][1][budget-n]
                if wide: lower=min(lower,dp[H-h][0][budget-n])
                best=min(best,full-M.tip(n)-h-save+lower)
        return best
    grid=E.forest_grid(q,True,exp,mc,qc,wire,min(k[0] for k in kinds))
    survivors=0
    for f,_ in grid:
        lb=tree_lb(f.H,(wire-f.wire)//16)
        if lb+f.lowmean<=mc and lb+f.lowtail<=qc: survivors+=1
    return survivors
