"""Upper bound: replace a pooled word by independent rows of the same marginals
using negative association between disjoint rows (see report). All numeric
operations after the comparison use the original physical DP, including both
exceptional bottom-up terms and the tail.

Why the decoupling is one-sided: independent integer variables with positive
log-concave interval masses admit a coordinatewise increasing coupling of
their laws conditional on total s, s+1. For two variables, the ratio of the
conditional first-coordinate masses at s+1 vs s increases in that coordinate
(by log-concavity of the second); symmetry gives the same for the second.
The quantile coupling therefore moves the first by 0 or 1, and its complement
by 1 or 0. Induct by splitting off one variable (convolution preserves log-
concavity). Apply first inside rows, then to row totals. A window truncation
preserves log-concavity, as does the central row weighting in pair.py.

For increasing tests of two disjoint row sets, condition on the sum in the
first set: its conditional mean increases, the other set's conditional mean
decreases (put the unused rows with the second set). The conditional laws of
the two parts are independent, so covariance is <=0. This also holds for two
decreasing tests. Conditional on routes, each round coverage test increases
in every prior row and decreases in the target row; iteration signature by
signature bounds their product by the product-law value. Recursive Known
depends only on routes. Single-row digit correlations are never dropped.
"""
from occupancy import *
@cache
def marginal(n,ss,lo,hi,central=1):
    lens=tuple(x+1 for x in GL[0])
    w=[count(lens,i)*(central if i==11 else 1) if lo<=i<=hi else 0 for i in range(ss+1)]
    a=[1]+[0]*ss
    for _ in range(n-1):a=[sum(w[j]*a[i-j] for j in range(i+1)) for i in range(ss+1)]
    wt=[a[ss-i]*(central if i==11 else 1) if lo<=i<=hi else 0 for i in range(ss+1)]
    @cache
    def below(l):
        return sum(x*count(l,i) for i,x in enumerate(wt) if x)
    N=below(lens)
    cells=[(v,o) for v in range(7) for o in range(7-v)]
    vals={c:[0]*19 for c in cells}
    words=[(e,wt[sum(e)]) for e in product(*(range(c) for c in lens)) if lo<=sum(e)<=min(hi,ss) and wt[sum(e)]]
    for mask in range(16):
        h=Counter()
        for t,num in words:
            l=list(lens);d=0
            for i in range(4):
                if not mask>>i&1:d+=(8>>i)*below(tuple(l))
                else:l[i]=t[i]
            h[below(tuple(l)),d]+=num
        sign=(-1)**mask.bit_count()
        for v,o in cells:
            x=sign*sum(num*a**v*d**o for (a,d),num in h.items())
            for u,w in enumerate(cross(mask)):vals[v,o][u]+=x*w
    tb={}
    for (v,o),ar in vals.items():
        for u,x in enumerate(ar):
            d=N**(1+v+o)*15**(u+o);assert 0<=x<=d
            tb[v,o,u]=ceil(U*x,d)
    return Row(lambda v,o,u:tb.get((v,o,u),U)),N
def grouped(groups):
    r=[];n=1
    for k,s,lo,hi in groups:
        krow,K=marginal(k,s,lo,hi);r.extend([krow]*k); n*=K
    return r,n
def evaluation(groups,sample=False):
    (u,nu),(l,nl)=map(grouped,groups)
    u=[row(R0)]+u+[row(G)];l=l+[row(F)]
    # Missing ordinary round 10 shortens the lower half by one; only
    # three pairs of consecutive guardless edge labels can seed a cascade.
    if sample:return bits(Fraction(halves(15,u,l)[0],U))
    p=[halves(q,u,l) for q in range(C+1)]
    parts=sums(p,sites=(64,48));cond=Fraction(sum(parts),U)
    g,k=propose_gate(32*16**10*8*375*1218*510*nu*nl)
    print(groups,'parts',parts,'copies',k,'gate',float(g),'cond',bits(cond),'raw',bits(g*cond),'margin',bits(ALLOW/(g*cond)),flush=True)
if __name__=='__main__':
    for groups in [([(4,44,9,13)],[(4,44,9,13)]), ([(4,39,0,27)],[(4,40,0,27)]),
                   ([(2,22,10,12)]*2,[(2,22,10,12)]*2),
                   ([(3,33,10,12),(1,11,11,11)],[(3,33,10,12),(1,11,11,11)])]:
        evaluation(groups)
