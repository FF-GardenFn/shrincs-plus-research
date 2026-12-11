"""Independent counts, two tails, and exclusions outside the enumerated grid."""
from collections import Counter
from functools import lru_cache
from math import ceil, comb, exp, expm1, fsum, inf, log1p, log2, log
from model import digits
from checks import closed


def inc(n,w,s):
    if s<0 or s>n*(w-1):return 0
    return sum((-1)**j*comb(n,j)*comb(s-j*w+n-1,n-1) for j in range(min(n,s//w)+1))

@lru_cache(None)
def coeff(b,s):
    n,r=divmod(128,b); w=1<<b
    return sum(inc(n,w,s-last) for last in (range(0,w,1<<(b-r)) if r else (0,)))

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

def audit(r,logq):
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
    ib=closed(logq,H,a,k,g)
    before,at,rest=bounded_tails(g,ps,toplaw,base,r['p99'])
    assert (wire,vm,kg)==(r['bytes'],r['max'],r['kg'])
    assert abs(mean-r['mean'])<1e-7 and abs(v-r['avg'])<1e-10
    assert abs(ib-r['reuse'])<1e-10
    assert abs(before-r['tail_before'])<3e-12 and abs(at-r['tail_at'])<3e-12
    if g:margins.append(-(1<<32)*log1p(-2.**-g)/log(2))
    if margins:
        low=min(margins)
        ab=low-log2(sum(2.**(low-x) for x in margins))-logq
        assert abs(ab-r['abort'])<1e-10
    return ib,before,at,rest

