"""Independent counts, two tails, and exclusions outside the enumerated grid."""
from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache
from math import ceil, comb, exp, expm1, fsum, inf, log1p, log2, log
from model import chain, digits, spec_layers
from search import alphabet, up, D, ROOT


def inc(n,w,s):
    if s<0 or s>n*(w-1):return 0
    return sum((-1)**j*comb(n,j)*comb(s-j*w+n-1,n-1) for j in range(min(n,s//w)+1))

@lru_cache(None)
def coeff(b,s):
    n,r=divmod(128,b); w=1<<b
    return sum(inc(n,w,s-last) for last in (range(0,w,1<<(b-r)) if r else (0,)))

def inclusion_bits(H,a,k,g):
    # Expand the k-th power and use the exact binomial generating function.
    with localcontext() as ctx:
        ctx.prec=125
        z=Decimal(2); u=1-z**-a
        tot=sum((-1)**j*comb(k,j)*(1-z**-H*(1-u**j))**(1<<40) for j in range(k+1))
        return -log2(float(tot))+g

def bounded_tails(g,ps,law,fixed,q):
    # Convolve unit-step geometric masses directly. For Z above CUT the
    # probability is bounded by an exponential moment. Below CUT sum the
    # EXACT four-compression filter survival conditional on Z.
    cut=65536 if ps else 0
    prev=[1.]+[0.]*cut; beta=.0012
    if ps:
        assert all(1-p<exp(-beta) for p in ps)
        rest=exp(-beta*cut+sum(log(p*exp(beta)/(1-(1-p)*exp(beta))) for p in ps))
    else:rest=0.
    for p in ps:
        nxt=[0.]*(cut+1); old=0.
        for i in range(1,cut+1):
            old=(1-p)*old+p*prev[i-1]
            nxt[i]=old
        prev=nxt
    lf=log1p(-2.**-g) if g else None
    def surv(t):
        def conditional(z,s):
            trials=(t-fixed+s-z)//4
            if trials<=0:return 1.
            return exp(trials*lf) if g else 0.
        return fsum(pr*fsum(x*conditional(i,s) for i,x in enumerate(prev))
                    for s,pr in law.items())
    before,at=surv(q-1),surv(q)
    assert before-3e-12>.01>at+rest+3e-12, (before,at,rest)
    return before,at,rest

def audit(r):
    a,k,g=r['a'],r['k'],r['g'];wire=17+16*k*(a+1)
    blocks=lambda n:(22+16*n+9+63)//64
    v=vm=4+k*(a+1)+blocks(k)
    base=3+k*((2<<a)+(1<<a)-1)+blocks(k)
    ps=[];margins=[];toplaw={}
    for i,(h,m,b,s) in enumerate(r['layers']):
        w=1<<b; n=(128+b-1)//b
        if m=='C':
            last=w-(1<<(n*b-128))
            center=((n-1)*(w-1)+last+1)//2
            cnt=coeff(b,center+s)
            p=cnt/(1<<128)
            assert cnt==digits(b)[center+s]
            ps.append(p)
            law={n*(w-1)-center-s:1.}
            margins.append(-65536*log1p(-p)/log(2))
        else:
            nc=ceil((n*(w-1)).bit_length()/b)
            law=Counter()
            for y in range(n*(w-1)+1):
                ct=coeff(b,y)
                complement=n*(w-1)-y
                steps=sum((complement>>(j*b))%(1<<b) for j in range(nc))
                if ct:law[(n+nc)*(w-1)-y-steps]+=ct/(1<<128)
            n+=nc
        assert abs(sum(law.values())-1)<2e-15
        wire+=16*(n+h)+2*(m=='C')
        v+=h+(m=='C')+blocks(n)+sum(i*x for i,x in law.items())
        vm+=h+(m=='C')+blocks(n)+max(law)
        leaf=(n*w)+blocks(n)
        # One complete sibling subtree of each height on the path.
        base+=sum((1<<i)*leaf+((1<<i)-1) for i in range(h))
        if i+1<len(r['layers']):base+=leaf+h
        else:
            base+=n*w
            kg=(1<<h)*leaf+(1<<h)-1
            toplaw=law
    mean=base+4*2**g+sum(1/p for p in ps)-sum(s*p for s,p in toplaw.items())
    H=sum(h for h,*_ in r['layers'])
    ib=inclusion_bits(H,a,k,g)
    before,at,rest=bounded_tails(g,ps,toplaw,base,r['p99'])
    assert (wire,vm,kg)==(r['bytes'],r['max'],r['kg'])
    assert abs(mean-r['mean'])<1e-7 and abs(v-r['avg'])<1e-10
    assert abs(ib-r['reuse'])<1e-10
    assert abs(before-r['tail_before'])<3e-12 and abs(at-r['tail_at'])<3e-12
    if g:margins.append(-(1<<32)*log1p(-2.**-g)/log(2))
    if margins:
        low=min(margins)
        ab=low-log2(sum(2.**(low-x) for x in margins))-40
        assert abs(ab-r['abort'])<1e-10
    return ib,before,at,rest

def outside():
    # All requested cells retain a signing cap <= D.p99. Deterministic
    # work is a lower bound on either statistic. All retain one verifier cap.
    K=alphabet(0)
    for b in range(1,9):
        d=digits(b); mid=len(d)//2
        assert d==d[::-1] and all(d[i]<=d[i+1] for i in range(mid))
    assert min(k.n for k in K)==18 and 17+16*18*18>5131
    assert min(k.unit-1 for k in K)*((1<<13)-1)>D['p99']
    assert 3*(1<<21)-1>D['p99'] and 17+16*(160*2)>5131
    assert 4*2**19>D['p99']
    # An unchanged index fits a UInt16. Above b=8 the TW message chains
    # alone breach the average cap, or at digit zero the maximum cap.
    assert all((128//b)*((1<<b)-1)/2>D['avg'] and
               (128//b)*((1<<b)-1)>D['max'] for b in range(9,17))
    # For b=9 convolving three uniform digits has peak 3/(4w) for even w.
    # For b>=10 even one full uniform digit suffices. Further convolution
    # does not increase the peak. None can satisfy the counter screen.
    assert max(3/(4*512),1/1024)<-expm1(-168*log(2)/65536)
    # Low H: the variance bound gives Pr(R >= 3*lambda/4) >= 1-16/lambda.
    # This UPPER bound on the bits grants every other part the best case.
    survivors=0
    for H in range(1,32):
        lam=2**(40-H)
        for a in range(1,21):
            for k in range(1,min(159,256//a)+1):
                optimistic=-log2(1-16/lam)-k*log2(-expm1(.75*lam*log1p(-2.**-a)))
                g=max(0,ceil(128-optimistic))
                if (g<=18 and 3*k*(2**a)-k<=D['p99'] and a*k+H+g<=256
                    and 17+16*(k*(a+1)+H+18*up(H,13))<=5131):
                    survivors+=1
    assert not survivors
    return survivors
