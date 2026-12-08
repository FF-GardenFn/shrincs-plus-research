"""A disjoint-event lower bound for BOTH pooled codebooks (no empirical probabilities).

Types: a primary history's usable rows are exactly one interval, finishing
at an exact edge (e) or partner (p). A helper has NO usable rows and
one automatic divergence event. Independent Poisson streams, target fixed.
"""
from occupancy import *
from collections import defaultdict
I=tuple(range(10))+(11,)
DEP=[4]*10+[3]
GU=[i in (5,11) for i in I]
ROUTE=32*16**10*8
R=len(I)
SCALE=1<<24
def categories():
    def run(request):
        # request(i, usable flag [0/exact/partner], automatic coordinate or -1)
        a={(x,y):(1 if y else 15) for x in (0,1) for y in (0,1)}
        for i,d in enumerate(DEP):
            b=defaultdict(int)
            for (x,y),n in a.items():
                if request(i,1 if x and y else 0,-1):
                    b[y,1]+=n
                for j in range(d):
                    partner=not GU[i] and j==d-1
                    usable=2 if x and y and partner else 0
                    div=j if (x and y or (y and partner)) else -1
                    if request(i,usable,div): b[y,0]+=n<<(d-1-j)
            a=b
        return Fraction(8*sum(a.values()),ROUTE)
    primary={}
    for a in range(R):
        for b in range(a,R):
            for end in ([1] if GU[b] else [1,2]):
                k=run(lambda i,f,j: f==(end if i==b else 1 if a<=i<b else 0))
                if k: primary[a,b,end]=k
    p=[]
    for a,d in enumerate(DEP):
        row=[]
        for c in range(d):
            k=run(lambda i,f,j: not f and j==(c if i==a else -1))
            if not GU[a] and c==d-1:
                # With no usable row, a partner helper is necessarily cross-owner.
                assert c==3
            row.append(k)
        p.append(tuple(row))
    return primary,p
def ways(caps,lo,hi,n,ss):
    w=[count(tuple(c+1 for c in caps),i) if lo<=i<=hi else 0 for i in range(ss+1)]
    a=[1]+[0]*ss
    for _ in range(n): a=poly(a,w,ss)
    return a
def poly(a,b,ss): return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(ss+1)]
@cache
def range_poly(lens):
    # base=2^32 is larger than the entire row box
    return prod(((1<<(32*k))-1)//((1<<32)-1) for k in lens)
@cache
def helper_mats(caps,lo,hi,ss,n,mus,g):
    k=len(caps);d=k-int(g);lens=tuple(c+1 for c in caps)
    tail=ways(caps,lo,hi,n-1,ss);weights=[tail[ss-v] if lo<=v<=hi else 0 for v in range(ss+1)]
    N=ways(caps,lo,hi,n,ss)[ss]
    # For a post-run donor, independent surplus row stochastically
    # below its true row, even conditional on all its primary digits.
    Npost=count(lens,lo)
    @cache
    def miss(l):
        v=range_poly(l); mask=(1<<32)-1
        return sum(((v>>(32*i))&mask)*w for i,w in enumerate(weights) if w), (v>>(32*lo))&mask
    occ=[]
    for mu in mus:
        v=1+mu+mu**2/2+mu**3/6
        occ.append(int((1-1/v)*SCALE))
    hm=1<<k; srcden=(N*SCALE)**d
    plusden=Npost*((1<<d)-(1 if g else 2))
    result=[[defaultdict(int),defaultdict(int)] for _ in range(2)]
    for t in product(*(range(c) for c in lens)):
        ts=sum(t)
        if not lo<=ts<=min(hi,ss):continue
        h0=[];h1=[]
        for S in range(hm):
            l=list(lens); both=1;pk=0
            for j in range(d):
                if (S>>j)&1: missed,mp=0,0
                else:missed,mp=miss(tuple(l))
                if not g and j==d-1:
                    # No usable row => this partner helper is cross-owner.
                    missed=0 if S>>j&1 else N
                else:pk+=(1<<(d-1-j))*mp # Post donor: uniform nonusable edge.
                both*=SCALE*N-occ[j]*(N-missed)
                if S>>j&1:l[j]=t[j]
            sg=(-1)**S.bit_count()
            h0.append(sg*both);h1.append(sg*both*pk)
        # subset zeta transform: successes on all primary deficits.
        for j in range(k):
            for S in range(hm):
                if S>>j&1:
                    h0[S]+=h0[S^(1<<j)];h1[S]+=h1[S^(1<<j)]
        # Each scaled probability is a conservative dyadic lower bound.
        h0=[v*SCALE//srcden for v in h0]
        h1=[v*SCALE//(srcden*plusden) for v in h1]
        assert min(h0+h1)>=0 and max(h0+h1)<=SCALE
        for S in range(hm):
            small=tuple(t[j] if S>>j&1 else lens[j]-t[j] for j in range(k))
            off=sum(x for j,x in enumerate(t) if not S>>j&1)
            v=range_poly(small)
            if not v:continue
            ne=S&~(1<<(d-1))
            ht=(h0[S],h1[S],h0[ne],h1[ne])
            for hs in range(max(lo,off),min(hi,ss)+1):
                num=v>>(32*(hs-off))&((1<<32)-1)
                if num:
                    xy=(ts,hs);result[0][0][xy]+=num*ht[0];result[1][0][xy]+=num*ht[1]
                    result[0][1][xy]+=num*ht[2];result[1][1][xy]+=num*ht[3]
    return result
def model(caps,ss,lo,hi,helpers,guard):
    n=len(helpers); N=ways(caps,lo,hi,n,ss)[ss]; k=len(caps)
    # Carry-free bivariate convolution. Row/column exponents beyond ss
    # are cropped after every product, before they can alias.
    stride=2*ss+1; width=n*(2*prod(c+1 for c in caps).bit_length()+k*24)+2
    mask=(1<<width)-1; band=(1<<(width*(ss+1)))-1
    shift=width*stride
    def crop(p): return sum(((p>>(shift*t)) & band) <<(shift*t) for t in range(ss+1))
    def pack(a): return sum(v<<(shift*t+width*h) for (t,h),v in a.items())
    @cache
    def mat(i,part,pre):
        return pack(helper_mats(caps,lo,hi,ss,n,helpers[i],guard)[int(pre)][int(part)])
    @cache
    def seg(a,b,end,pre):
        p=1
        for i in range(a,b+1): p=crop(p*mat(i,i==b and end==2,pre and i==a))
        free=ways(caps,lo,hi,n-(b-a+1),ss)
        return tuple(sum((p>>(shift*t+width*h)&mask)*free[ss-h] for h in range(ss+1)) for t in range(ss+1))
    @cache
    def score(status,prior):
        # status is 0 if primary continues, 1 or 2 at end. A primary from outside
        # the group is indistinguishable from a new one (codewords independent by group).
        a=0; P=[1]+[0]*ss; nseg=0
        for i,e in enumerate(status):
            if e or i==n-1:
                P=poly(P,seg(a,i,e or 1,prior if a==0 else status[a-1]==1),ss); a=i+1;nseg+=1
        return Fraction(P[ss],N**(nseg+1)*SCALE**n)
    return score,N
def evaluate():
    # Poisson(2^40) total histories, mean 8 at a fixed target position.
    # Couple with the first L draws of the same IID tape. Chernoff gives
    # Pr[N>L] <= exp(-(L-2^40)^2/(2L)) < 2^-1000.
    assert (L-(1<<40))**2 > 2*L*1000
    pr,he=categories()
    # Lower bound exp(-total primary intensity) >= 1-total (Poisson thinning).
    none=1-sum(pr.values()); assert none>0
    print('primary empty lower',float(none),flush=True)
    for name,ss,lo,hi in [('g1',(44,44),9,13),('g2',(39,40),0,27)]:
        sc=[];size=ROUTE;groups=[(0,1),(1,5),(5,6),(6,10),(10,11)]
        for a,b in groups:
            if b-a==1:
                caps,w,g={0:R0,5:G,10:F}[a]
                fun,N=model(caps,w,w,w,[he[a]],g)
            else:
                fun,N=model(GL[0],ss[int(a>1)],lo,hi,he[a:b],False)
            sc.append(fun);size*=N
        gate,k=propose_gate(size)
        tot=0; by=defaultdict(int)
        def dfs(a,p,status,nseg):
            nonlocal tot
            if a==R:
                x=p
                for (l,h),f in zip(groups,sc): x*=f(tuple(status[l:h]),l>0 and status[l-1]==1)
                x=int(x*(1<<250)); tot+=x;by[nseg]+=x
            for b in range(a,R):
                for e in (1,2):
                    m=pr.get((a,b,e))
                    if m:
                        status[b]=e
                        dfs(b+1,p*m,status,nseg+1)
                        status[b]=0
        dfs(0,none,[0]*R,0)
        prob=Fraction(tot,1<<250)-Fraction(1,1<<1000)
        assert prob*gate>ALLOW
        print(name,k,'lower conditional',bits(prob),'lower raw',bits(gate*prob),'margin ceiling',bits(ALLOW/(gate*prob)), 'by segments',[(n,round(bits(Fraction(z,1<<250)),2)) for n,z in sorted(by.items()) if z],flush=True)
if __name__=='__main__': evaluate()
