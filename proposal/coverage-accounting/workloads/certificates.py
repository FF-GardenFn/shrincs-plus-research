"""Whole-support sign bound, direct whole-prefix sum, and small disclosure tests."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, prod

from visits import S
if not __debug__:
    raise RuntimeError('Run without -O')


@lru_cache(None)
def excess(N,h,b,c,degree):
    """[z^j] (G_g(1+z)-G_i(1+z)). Keep integer counts scaled by 2^(hj)."""
    def group(v):
        return [1]+[comb(v,j) << (b*(j-1)) for j in range(1,min(v,degree)+1)]
    def times(a,t):
        z=[0]*min(degree+1,len(a)+len(t)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(t[:len(z)-i]):
                z[i+j] += u*v
        return z
    n,rem=divmod(N,c)
    ans=group(rem)
    power=group(c)
    while n:
        if n&1:
            ans=times(ans,power)
        n>>=1
        if n:
            power=times(power,power)
    return tuple(F(x-comb(N,j),1<<(h*j)) for j,x in enumerate(ans))


def price(j,u,v,loss):
    """Integrated lower price of one unit of supplier mass. See DETAILS §3."""
    linear=u-(j+1)*loss*v
    if linear>=0 or loss>=1 or not u:
        return linear,False
    ell=1-loss
    factor=u-2*loss*v/ell
    if factor<=0:
        return linear,False
    return factor*ell**(-(-(j-1)*v//u)),True


def certificate(law,data):
    _,_,masses,_,(A,T,rate)=data
    degree=masses[-1][0]+1
    assert degree<=law.Q
    moments=excess(law.Q,law.h,law.b,law.c,degree)
    fallback=False
    bound=-moments[2]/(A*T)
    for j,a,_,_ in masses:
        low,second=price(j,moments[j],moments[j+1],min(1,j*rate+F(1,A)))
        assert low>=0, (law.Q,law.h,law.b,law.c,j)
        fallback |= second
        if j==2:
            bound+=low*F(a,S)
    assert bound>0
    return bound,fallback


def whole_prefix(N,h,c,a,k):
    """Two finite binomial sums using a common integer denominator."""
    assert h>0 and N>=c>0
    d=(1<<h)-1
    t=1<<a
    n,m=divmod(N,c)
    def covered(r):
        return (t**r-(t-1)**r)**k << (a*k*(N-r))
    i=sum(comb(N,r)*d**(N-r)*covered(r) for r in range(N+1))
    g=sum(comb(n,j)*d**(n-j)*(d*covered(c*j)+covered(c*j+m)) for j in range(n+1))
    # If m=0 the auxiliary Bernoulli trial has no effect.
    den=1<<((h+a*k)*N)
    return F(i,den),F(g,1<<(h*(n+1)+a*k*N))


def sibling_control():
    """Enumerate passing words, then price the no-match event by group."""
    passed=[frozenset(w) for w in combinations(range(4),2) if w[0]//2==w[1]//2]
    for r in range(13):
        successes=sum(sum(t<=set().union(*word) for t in passed)
                      for word in product(passed,repeat=r))
        assert F(successes,6*2**r)==(1-F(1,2)**r)/3
    from visits import power
    N,h,b,c=1<<24,21,9,20
    n,m=divmod(N,c)
    p=F(1,2<<(h-b))
    def group(v):
        return 1-(1-(1-p)**v)/(1<<b)
    g=group(c)
    l,u=power(g.numerator,g.denominator,n,S)
    tail=group(m)
    x,y=power((2<<h)-1,2<<h,N,S)
    return (F(x-u*tail,3*S),F(y-l*tail,3*S))


def masks(accepted,T,end):
    """Integrate the priority gaps and compare with all ordered unions."""
    A=len(accepted)
    k=len(accepted[0])
    good=(1<<k)-1
    patterns=Counter()
    for target in accepted:
        counts=Counter(sum(1<<i for i,(lab,d) in enumerate(target)
                           if any(a==lab and z>=d for a,z in h)) for h in accepted)
        assert counts[good]==1
        patterns[tuple(sorted(counts.items()))]+=1
    lam=max(sum(m for h,m in p if (h>>i)&1) for p in patterns for i in range(k))
    hist=[0]*(end+1)
    mixed=[A*(A**r-(A-1)**r) for r in range(end+1)]
    mass=Counter()
    for p,z in patterns.items():
        counts=dict(p)
        tally=Counter({0:1})
        for r in range(end+1):
            hist[r]+=z*tally[good]
            new=Counter()
            for a,m in tally.items():
                for b,n in p:
                    new[a|b]+=m*n
            tally=new
        # A duplicate mask cannot be selected twice.
        for j in range(2,k+1):
            for arr in permutations([mask for mask in counts if 0<mask<good],j):
                needed=good
                owners={}
                while needed:
                    mark=needed & -needed
                    owner=next((i for i,v in enumerate(arr) if v & mark),None)
                    if owner is None:
                        break
                    owners[owner]=mark
                    needed &= ~arr[owner]
                if len(owners)!=j or needed:
                    continue
                ways=z*prod(counts[a] for a in arr)
                mass[j]+=ways
                pol=[ways]+[0]*(end-j)
                for gap in range(j+1):
                    forbidden=sum(v for i,v in owners.items() if i>=gap)
                    ok=sum(n for a,n in p if a!=good and (a & forbidden)==0)
                    assert ok>=A-j*lam-1
                    for r in range(1,len(pol)):
                        pol[r]+=ok*pol[r-1]
                for r,n in enumerate(pol,j):
                    mixed[r]+=n
    assert mixed==hist
    C=[F(n,T*A**r) for r,n in enumerate(hist)]
    assert F(mass[2],T*A**2)==C[2]-F(2*A-1,T*A)
    certified=[]
    for r in range(end-1):
        act=C[r+2]-2*C[r+1]+C[r]
        low=(1-3*r*F(k*lam+1,A))*F(mass[2],T*A**2)-F(1,T*A)
        if low>0:
            assert act>=low
            certified.append(act)
    return C,certified


def tests():
    def word(xs):
        return tuple((i,0) for i in xs)
    trials=[]
    families=0
    for t,k in [(4,2),(5,3)]:
        allwords=[word(a) for a in combinations(range(t),k)]
        for v in range(1,1<<len(allwords)):
            ac=[a for j,a in enumerate(allwords) if v&(1<<j)]
            trials.extend(masks(ac,len(allwords),8)[1])
            families+=1
    p=[word(w) for w in combinations(range(8),3) if len({i//2 for i in w})==2]
    pairs=list(combinations(range(4),2))
    bp=[word([(j,b[j],v) for j,a in enumerate((x,y)) for v in a])
        for x,y in product(pairs,repeat=2) for b in product(range(2),repeat=2)
        if any(a//2==z//2 for a,z in (x,y))]
    ch=[tuple(((b,i),int(i==mark)) for i in x)
        for x in combinations(range(8),3) if len({i//2 for i in x})==2
        for mark in x for b in range(2)]
    sample=[]
    for a,T,end in [(p,56,10),(bp,144,9),(ch,336,9)]:
        C,test=masks(a,T,end)
        assert test and C[-1]-2*C[-2]+C[-3]<0
        sample.append(C[2])
    two=[word(((0,i),(1,j))) for i,j in product(range(8),repeat=2)]
    assert len(masks(two,64,12)[1])==2
    return families,len(trials),min(trials),sample


def route_test(N,h,b,c,delta,prob):
    if N<2:
        return
    m=excess(N,h,b,c,N)
    for j in range(2,N+1):
        assert m[j]==sum(comb(r,j)*x for r,x in enumerate(delta))
        for x in (F(0),F(1,3),F(4,5),F(1)):
            actual=sum(delta[r]*comb(r,j)*x**(r-j) for r in range(j,N+1))
            u,v=m[j],m[j+1] if j<N else F(0)
            assert actual>=price(j,u,v,1-x)[0]
            if x and u and x*u>2*(1-x)*v:
                assert actual>=(u-2*(1-x)*v/x)*x**(-(-(j-1)*v//u))
    if b==h and b>0 and 1<=c<=N:
        for a,k in ((1,2),(2,3)):
            assert whole_prefix(N,h,c,a,k)==tuple(
                sum(w*(1-(1-F(1,1<<a))**r)**k for r,w in enumerate(law)) for law in prob)
