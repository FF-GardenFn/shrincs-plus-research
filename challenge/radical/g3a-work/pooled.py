"""Physical upper bound using negative association of the pooled row totals.
For a fixed quartet drawing, each row word of weight i has [x^(S-i)]P^(k-1)
completions. Use this multiplicity for every target and historical row word.
Fix all paths. For each historical quartet, larger digits help every row;
negate the target order. Densities on sums of disjoint bounded coordinates are
log-concave. If a first part has weights a and the rest b, its law at total T
is proportional to a[x] b[T-x]; log-concavity gives X_T <=st X_(T+1)
<=st X_T+1 (likelihood ratios). Quantile coupling and induction lift this to
coordinatewise growth of the whole word or list of row sums. This also works
with row-sum intervals since truncation preserves log-concavity.
Conditional on one row's sums, its mean coverage increases with the oriented
sums, and the mean product for any other rows decreases: their remaining totals
move the opposite way. The current sums are independent across signatures.
The product-measure covariance inequality, iterated over the rows, upper-bounds
joint coverage by the product of its row marginals. No analogous independence
is assumed of the paths. Guard/firewall terms depend on separate edge ranges.
"""
from coverage import *
from math import log2
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent

def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

@cache
def law(caps,k,S,lo,hi):
    P=[len(words(caps,i)) if lo<=i<=hi else 0 for i in range(1+sum(caps))]
    def lc(z):return all(y*y>=x*w for x,y,w in zip(z,z[1:],z[2:]))
    assert lc(P)
    A=[1]
    for _ in range(k-1):
        A=conv(A,P)
        assert lc(A)
    w=tuple(A[S-i] if 0<=S-i<len(A) and lo<=i<=hi else 0 for i in range(len(P)))
    N=sum(x*y for x,y in zip(P,w))
    return (caps,w),N

def gatesize(code,target=GATE):
    # one prescribed 16-bit label; separate 37-bit position; complete local fibers only.
    copies=target*(1<<219)/code
    K=ceil(copies.numerator,copies.denominator)
    assert 0<K*code<=1<<203
    return K,F(K*code,1<<219)
def nominal(upper,lower):
    groups=upper+lower
    n=sum(g[0] for g in groups)
    code=32*16**(2+n)*8*375*1218*510
    for k,s,a,b in groups:code*=law(SO[0],k,s,a,b)[1]
    return code

def run(upper,lower,name):
    def R(groups):
        return [row for k,s,a,b in groups for row in [rf(law(SO[0],k,s,a,b)[0])]*k]
    u=[rf(S0)]+R(upper)+[rf(SG,True)]
    l=R(lower)+[rf(SL,True)]
    a=score(u,l,diag_assert=False); pieces=price(a)
    K,g=gatesize(nominal(upper,lower))
    Uc=F(sum(pieces),U); P=g*Uc
    result=dict(name=name, code=nominal(upper,lower), K=K, gate=float(g),
                terms=pieces,conditional_log2=log2(Uc),raw_log2=log2(P),margin=log2(ALLOW/P))
    print(json.dumps(result),flush=True)
    return result

if __name__=='__main__':
    data=[run([(4,44,9,13)],[(4,44,9,13)],'g1'),
          run([(4,39,0,27)],[(4,40,0,27)],'g2')]
    (HERE/'pooled.json').write_text(json.dumps(data,indent=2)+'\n')
