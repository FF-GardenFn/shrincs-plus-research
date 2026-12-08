"""Physical coverage for the affine-line forest. Exact bounds; logs for display only.

Run python3 work/line_model.py. Lower: first contacts of a marked Poisson
process. Upper: a direct-child envelope plus a union bound for deep closure.
The target route can be fixed arbitrarily throughout both proofs.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from occupancy import (ALLOW, C, F, G, GATE, GL, L, R0, T, U, binrow, bits,
                       cache, ceil, count, local_table, mass, propose_gate, rnd)
from neighbours import cost

CAND = (G,) + (GL,)*4 + (G,) + (GL,)*4 + (F,)
OLD = (R0,) + (GL,)*4 + (G,) + (GL,)*5 + (F,)
INIT = tuple(range(32))     # high nibble slope 0 or 1, low nibble intercept

def mul(a,b):
    z=0
    while b:
        if b&1: z ^= a
        b >>= 1
        a=(a<<1) ^ (0x13 if a&8 else 0)   # x^4+x+1
    return z

def line(p,e):
    return 16*e+(mul(p>>4,e) ^ (p&15))

def gate(shapes):
    # Low 37 bits: position. Next 16: compare to independent top sibling.
    # In 203 high bits accept k whole copies; take quotient/remainders of
    # the residue in the order u, chronological edges, chronological ranks.
    space=32
    for c,s,g in shapes:
        space *= (1<<(len(c)-g))*count(tuple(x+1 for x in c),s)
    rate,k=propose_gate(space)
    return space,k,rate

def wire(nc,nm=41):
    box=35**(nc+nm) << (123*nc+122*nm+112)
    return ceil((box-1).bit_length(),8)

def ledger(shapes):
    counts=[cost(x) for x in shapes]
    chain=1+sum(len(c) for c,s,g in shapes)
    size=wire(86+chain)
    ver=5+sum(c[0] for c in counts)
    build=31+32*counts[0][1]+256*sum(c[1] for c in counts[1:])
    return chain+4,size,ver,1804+ver,4121*size//5024,build,3387238+build-637183

def pow_up(f,n):
    b=ceil(f.numerator*U,f.denominator); a=U
    while n:
        if n&1: a=rnd(a*b)
        b=rnd(b*b); n//=2
    return Q(a,U)

def moment(fixed,rate):
    # Certified one-step rational upper from Budgets.lean:218. Increasing
    # z and decreasing p increase the geometric generating function.
    z=Q(100000296145,10**11)
    ps=[rate]+[Q(a,10**9) for a in (18996,20424,18956,23135)]
    assert all((1-p)*z<1 for p in ps)
    return pow_up(z,fixed)*prod(p*z/(1-(1-p)*z) for p in ps)

@cache
def kernel_max(route,n):
    # Max entry of each power of the owner transition, EXACT for all starts;
    # histogram-code representatives are not assumed equivalent.
    adj=[tuple(route(p,e) for e in range(16)) for p in range(256)]
    assert all(len(set(a))==16 for a in adj)
    assert set(Counter(y for a in adj for y in a).values())=={16}
    assert Counter(y for p in INIT for y in adj[p])==Counter({p:2 for p in range(256)})
    M=[0]*(n+1)
    for p in range(256):
        v=[0]*256; v[p]=1
        for k in range(1,n+1):
            w=[0]*256
            for amt,a in zip(v,adj):
                if amt:
                    for y in a:w[y]+=amt
            M[k]=max(M[k],max(w)); v=w
    return tuple(Q(a,16**k) for k,a in enumerate(M))

def arrivals(shapes,M,one_exception=True):
    n=len(shapes); p=[Q(1,32)]+[Q(1,256)]*(n-1)
    # First contact at i. Subtract overlaps with ALL earlier contacts.
    # First arrivals at j cannot include the mass p[j-1]/16 that was at
    # the target one step earlier and followed its edge.
    top=[p[0]]+[p[j]-p[j-1]/16 for j in range(1,n)]
    h=[max(0,p[i]-sum(top[j]*M[i-j] for j in range(i))) for i in range(n)]
    # Conditional on the target's two-step path, K^2 is 1/256 unless
    # its second edge is the single exceptional label (chance 1/16 at
    # every fresh draw). These exception flags are independent across i.
    mix=[]
    for i in range(n):
        if one_exception and i>=2:
            good=p[i]-sum(top[j]*(Q(1,256) if j==i-2 else M[i-j]) for j in range(i))
            mix.append(((Q(1,16),8*h[i]),(Q(15,16),8*max(0,good))))
        else: mix.append(((Q(1),8*h[i]),))
    help_mu=[]
    for r,s in enumerate(shapes):
        if s[2]:
            help_mu.append(0); continue
        k=r+1
        # At EACH row all no-target histories can help. The 15 distinct
        # cells at that row have independent Poisson counts. Across rows
        # the counts need not be independent: conditional on primaries
        # and digits, the row successes increase in independent Poisson
        # counts of full no-target routes, so Harris gives >= the product.
        p_no=max(0,h[k]-p[k]*sum(M[j-k] for j in range(k+1,n)))
        D=1<<(len(s[0])-s[2])
        help_mu.append(8*(D-1)*p_no)
    return tuple(mix), tuple(help_mu)

@cache
def pois_floor(mu,k):
    # Odd Taylor polynomial below exp(-mu); all means here < 1.
    assert 0<=mu<1
    t=sum((-mu)**i/Q(factorial(i)) for i in range(10))
    p=t*mu**k/factorial(k)
    return p.numerator*U//p.denominator

def lower(shapes,M,one_exception=True):
    """Pr[physical coverage]; round every nonnegative operation down."""
    hs,helpers=arrivals(shapes,M,one_exception)
    nxt=[U]*10
    for shape,mix,aux in reversed(list(zip(shapes,hs,helpers))):
        caps,s,g=shape; D=1<<(len(caps)-g); law=local_table(shape)
        # Drop unavailable cells, paths above cap, and extra helper counts.
        cap=8 if g else 6
        local=[]
        for m in range(cap+1):
            a=0
            for v in range(m+1):
                o=m-v
                # ceil(U*x)-1 <= U*x; guarded rows get no child credit.
                l=sum(pois_floor(aux,u)*max(0,law.get((v,o,u),0)-1)
                      for u in range(1 if g else 9))//U
                a+=comb(m,v)*(D-1)**o*l*nxt[v]
            local.append(a//(D**m*U))
        weights=[sum(w*pois_floor(mu,k) for w,mu in mix).__floor__() for k in range(cap+1)]
        nxt=[sum(weights[k]*local[v+k] for k in range(cap-v+1))//U
             for v in range(10)]
    # Poisson(2^40) draws from the same IID tape; couple by list inclusion.
    assert (L-2**40)**2 > 2*L*1000   # exp(-1000) < 2^-1000
    return max(Q(0),Q(nxt[0],U)-Q(1,2**1000))

@cache
def prefix_laws(shape,limit=8):
    """Integer IE on distinct physical coordinates, with per-digit suppliers.
    For a mask: a is # exact-edge words missing all marked digits; b counts
    (nonexact edge,word) pairs missing them. Direct sibling is automatic at
    first divergence, equal prefixes use target digit <= history digit.
    """
    caps,s,g=shape; n=len(caps); d=n-g; D=1<<d
    words=[w for w in product(*(range(c+1) for c in caps)) if sum(w)==s]
    N=len(words)
    out={(m,v,k):0 for m in range(limit+1) for v in range(m+1)
         for k in ([n] if g else range(n+1))}
    for mask in range(1<<n):
        hist=Counter()
        for w in words:
            ls=[c+1 for c in caps]; b=0
            for i in range(n):
                if i<d and not mask>>i&1: b+=(1<<(d-1-i))*count(tuple(ls),s)
                if mask>>i&1: ls[i]=w[i]
            hist[count(tuple(ls),s),b]+=1
        for m in range(limit+1):
            for v in range(m+1):
                h=(-1)**mask.bit_count()*sum(t*a**v*b**(m-v) for (a,b),t in hist.items())
                for k in ([n] if g else range(mask.bit_length(),n+1)):
                    out[m,v,k]+=h
    for (m,v,k),x in out.items():
        den=N**(m+1)*(D-1)**(m-v)
        assert 0<=x<=den
        out[m,v,k]=ceil(U*x,den)
    return out

def direct_upper(q,shapes):
    # Uniform over fresh edges, even conditional on whole past and ALL
    # target edges. Nonmatching lines meet the target line in <=1 point.
    old=[U]*(q+1)
    for shape in reversed(shapes):
        caps,s,g=shape; d=len(caps)-g; D=1<<d; law=prefix_laws(shape)
        new=[]
        for m in range(q+1):
            s1=0; b=binrow(16,q-m)
            for v,p in enumerate(binrow(D,m)):
                if g:
                    l=0 if v==0 else law.get((m,v,d+1),U)
                    val=sum(bh*old[v+h] for h,bh in enumerate(b))*l
                else:
                    # A missing block of size >h cannot be filled from h
                    # foreign child visits. Any owner-matched hit in that
                    # block already supplies the coordinate directly.
                    val=sum(bh*old[v+h]*law.get((m,v,max(0,d-h.bit_length())),U)
                            for h,bh in enumerate(b))
                s1+=p*val
            new.append(min(U,rnd(s1,3)))
        # Future bound for any actual next-owner count <= v+h.
        old=[]; mx=0
        for x in new:
            mx=max(mx,x);old.append(mx)
    return min(U,rnd(sum(x*y for x,y in zip(binrow(32,q),old))))

def run():
    fields=ledger(CAND);space,k,g=gate(CAND)
    assert fields==(51,2796,475,2279,2293,586047,3336102)
    print('ledger',fields,'local space',space,'copies',k,'gate',g,'conditional allowance',bits(ALLOW/g))
    print('sign moment upper',float(moment(fields[-1],g)),'keygen',355071)
    M=kernel_max(line,10)
    lo=lower(CAND,M)
    assert lo*g>ALLOW and moment(fields[-1],g)<65536
    print('first-hit means',[[float(mu) for w,mu in mix] for mix in arrivals(CAND,M)[0]])
    print('lower','conditional',bits(lo),'raw',bits(lo*g),'margin',bits(ALLOW/(lo*g)))
    return lo,g

if __name__=='__main__': run()
