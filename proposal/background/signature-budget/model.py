"""Cost model adapted from proposal/mixed-layers/model.py. logq is log2(signatures per key)."""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import ceil, exp, expm1, fsum, inf, log, log1p, log2


U = 1 << 128
DRAFT_LOGQ = 40  # reference suite only; never a live search parameter
LN2 = log(2)
def up(x, y): return (x+y-1)//y
def tip(n): return up(22+16*n+9, 64)
def tree(n,w,h): return ((n*w+tip(n)+1)<<h)-1

@lru_cache(None)
def digits(b):
    """Counts for the sum of 128 uniform bits, most-significant digit first."""
    n, r = divmod(128,b)
    w, row = 1<<b, [1]
    for _ in range(n):
        new, window = [], 0
        for i in range(len(row)+w-1):
            if i<len(row): window += row[i]
            if i>=w: window -= row[i-w]
            new.append(window)
        row=new
    if r:
        stride=1<<(b-r)
        new=[0]*(len(row)+w-stride)
        for d in range(0,w,stride):
            for i,x in enumerate(row): new[i+d]+=x
        row=new
    assert sum(row)==U
    return row

@dataclass(frozen=True)
class Chain:
    mode: str
    b: int
    offset: int
    n: int
    v: float
    vmax: int
    vmin: int
    law: tuple             # top suffix: (remaining steps, probability)
    p: float               # 0 for no counter
    miss: float            # -log2 Pr[exhaust this counter once]
    @property
    def w(self): return 1<<self.b
    @property
    def unit(self): return self.n*self.w+tip(self.n)+1
    @property
    def name(self): return self.mode+str(self.b)+(f'{self.offset:+d}' if self.offset else '')

@lru_cache(None)
def chain(mode,b,offset=0):
    n,w=up(128,b),1<<b
    dist=digits(b)
    if mode=='C':
        target=len(dist)//2+offset  # ceil(actual maximum padded sum / 2)
        assert 0<=target<len(dist) and dist[target]
        v=n*(w-1)-target
        p=dist[target]/U
        return Chain(mode,b,offset,n,v,v,v,((v,1.),),p,-65536*log1p(-p)/LN2)
    assert mode=='T' and offset==0
    bound=n*(w-1)
    nc=n+up(bound.bit_length(),b)
    out=Counter()
    for s,x in enumerate(dist):
        c,used=bound-s,s
        while c:
            c,d=divmod(c,w)
            used+=d
        out[nc*(w-1)-used]+=x
    law=tuple((i,x/U) for i,x in sorted(out.items()) if x)
    return Chain(mode,b,0,nc,sum(i*x for i,x in out.items())/U,
                 law[-1][0],law[0][0],law,0.,inf)

@lru_cache(None)
def visits(logq,H):
    """(first r, binomial PMF) with negligible tails, also for dense occupancy."""
    q=1<<logq
    den=(1<<H)-1
    lam=2.**(logq-H)
    if lam<=512:
        m=exp(q*log1p(-2.**-H))
        pm=[m]
        for r in range(1,q+1):
            m*=(q-r+1)/(r*den)
            pm.append(m)
            if r>2*lam and m<2.**-341: break
        return 0,tuple(pm)
    # At high occupancy Pr(R=0) can underflow. Use mode-relative weights.
    # In each direction the next/current ratio decreases. Bound the
    # remaining mass geometrically, in units of the (at most unit) mode mass.
    mode=(q+1)>>H
    left=[]; right=[]; m=1.; r=mode
    while r:
        ratio=r*den/(q-r+1)
        if ratio<1 and m*ratio < (1-ratio)*2.**-344: break
        m*=ratio; left.append(m); r-=1
    m=1.; r=mode
    while r<q:
        ratio=(q-r)/((r+1)*den)
        if ratio<1 and m*ratio < (1-ratio)*2.**-344: break
        m*=ratio; right.append(m); r+=1
    pm=left[::-1]+[1.]+right
    z=fsum(pm)
    return mode-len(left),tuple(x/z for x in pm)

@lru_cache(None)
def itsr(logq,H,a,k):
    # Positive binomial sum, with the source study's conservative tail.
    # If all selectors are covered except with negligible probability,
    # zero raw bits is a conservative lower bound (and rounds identically).
    if (1<<logq)*log1p(-2.**(-a-H))+log(k)<-345*LN2: return 0.
    first,pm=visits(logq,H)
    u=log1p(-2.**-a)
    return -log2(fsum(x*(-expm1(r*u))**k for r,x in enumerate(pm,first))+2.**-340)

@lru_cache(None)
def occmoment(logq,H,a,k):
    """Lane B's looser E[R^k] upper bound, for comparison only."""
    row=[1]
    for i in range(k):
        row=[0]+[row[j-1]+(j*row[j] if j<len(row) else 0) for j in range(1,i+2)]
    return a*k-log2(sum(x*2.**((logq-H)*j) for j,x in enumerate(row)))

def bits_union(exponents):
    if not exponents: return inf
    m=min(exponents)
    if m==inf: return inf
    return m-log2(fsum(2.**(m-x) for x in exponents))

def filter_miss(g):
    return -(1<<32)*log1p(-2.**-g)/LN2 if g else inf

def security(layers,a,k,g,logq):
    H=sum(h for h,c in layers)
    reuse=itsr(logq,H,a,k)+g
    failures=[c.miss for h,c in layers if c.p]+([filter_miss(g)] if g else [])
    lifetime=bits_union(failures)-logq
    return reuse,lifetime,min(reuse,lifetime,128)-128

def trmul(A,B):
    # Transient upper triangular matrices. All arithmetic is nonnegative.
    n=len(A)
    out=[[0.]*n for _ in A]
    for i,R in enumerate(A):
        dst=out[i]
        for j in range(i,n):
            a=R[j]
            if a:
                for k in range(j,n): dst[k]+=a*B[j][k]
    return out

class Tail:
    """Survival of 4*G(filter)+sum G(counter); G includes the successful draw."""
    def __init__(self,g,ps):
        self.g,self.ps=g,ps
        n=len(ps)+1
        T=[[0.]*n for _ in range(n)]
        T[0][0]=1.
        for i,p in enumerate(ps,1):
            T[i][i]=1.-p
            if i+1<n: T[i][i+1]=p
        T2=trmul(T,T); T4=trmul(T2,T2)
        f=2.**-g
        T4[0][0]=1.-f
        if n>1: T4[0][1]=f
        # At a four-compression boundary the filter has had one trial.
        self.pow=[T4]
        self.rem=[[sum(row) for row in mat] for mat in
                  ([[int(j==i) for i in range(n)] for j in range(n)],T,T2,trmul(T2,T))]
    def survival(self,t):
        if t<4: return 1.
        q,r=divmod(t,4)
        n=len(self.ps)+1
        v=[1.]+[0.]*(n-1)
        while len(self.pow)<q.bit_length():
            self.pow.append(trmul(self.pow[-1],self.pow[-1]))
        i=0
        while q:
            if q&1:
                A=self.pow[i]; nxt=[0.]*n
                for j,x in enumerate(v):
                    if x:
                        for k in range(j,n): nxt[k]+=x*A[j][k]
                v=nxt
            q>>=1; i+=1
        return sum(x*y for x,y in zip(v,self.rem[r]))
    def quantile(self,law):
        # Random part minus the top suffix. Include its discrete top TW law.
        if len(law)==1:
            s=law[0][0]
            def surv(n): return self.survival(n+s)
        else:
            def surv(n): return fsum(p*self.survival(n+s) for s,p in law)
        lo=3-max(s for s,p in law)
        hi=max(lo+1,ceil(5*(4*(1<<self.g)+sum(1/p for p in self.ps))))
        while surv(hi)>.01: hi=hi*2+1
        while hi-lo>1:
            m=(lo+hi)//2
            if surv(m)>.01: lo=m
            else: hi=m
        above,below=surv(hi-1),surv(hi)
        assert above>.01>=below
        return hi,above,below

@lru_cache(2048)
def tail(g,ps,law): return Tail(g,ps).quantile(law)

def basecost(layers,a,k):
    H=sum(h for h,c in layers)
    ht,top=layers[-1]
    size=17+16*(H+sum(c.n for h,c in layers)+k*(a+1))+2*sum(bool(c.p) for h,c in layers)
    stem=4+k*(a+1)+tip(k)+H+sum(tip(c.n)+bool(c.p) for h,c in layers)
    va=stem+sum(c.v for h,c in layers)
    vm=stem+sum(c.vmax for h,c in layers)
    kg=(top.unit<<ht)-1
    fixed=3+k*(3*(1<<a)-1)+tip(k)+sum((c.unit<<h)-1 for h,c in layers)-ht-tip(top.n)
    return size,va,vm,kg,fixed

def score(layers,a,k,g,logq):
    size,va,vm,kg,fixed=basecost(layers,a,k)
    top=layers[-1][1]
    ps=tuple(sorted(c.p for h,c in layers if c.p))
    mean=fixed+4*(1<<g)+fsum(1/p for p in ps)-top.v
    q,l,r=tail(g,ps,top.law)
    reuse,abort,margin=security(layers,a,k,g,logq)
    return dict(bytes=size,avg=va,max=vm,mean=mean,p99=fixed+q,kg=kg,
                reuse=reuse,abort=abort,margin=margin,tunable_margin=min(reuse,abort)-128,
                tail_before=l,tail_at=r)

def spec_layers(desc):
    return [(h,chain(m,b,s)) for h,m,b,s in desc]

DRAFT=([(9,chain('T',4))]*5,13,10,0)
REVIEW=(spec_layers([(8,'C',5,81)]*3+[(9,'C',4,53)]*2),14,9,9)
LANEB=([(8,chain('C',5))]*5,13,10,15)

def calibration(logq):
    for name,args in [('draft',DRAFT),('review',REVIEW),('lane B',LANEB)]:
        layers,a,k,g=args
        print(name,score(*args,logq))
        H=sum(h for h,c in layers)
        print('conservative reuse bits',occmoment(logq,H,a,k)+g,'filter abort bits per lifetime',filter_miss(g)-logq)
        for c in dict.fromkeys(c for h,c in layers):
            mult=sum(o==c for h,o in layers)
            print(c.name,'suffix',c.v,'p',c.p,'trials',1/c.p if c.p else 0,
                  'per-counter miss bits',c.miss,'lifetime/class',c.miss-logq-log2(mult))
    d,r,b=(score(*args,logq) for args in (DRAFT,REVIEW,LANEB))
    assert (d['bytes'],d['max'],round(d['mean']),d['kg'])==(5777,2792,1707229,292351)
    assert (r['bytes'],r['avg'],r['max'],r['kg'])==(5131,1571,1571,267263)
    assert r['p99']<=1651448 and b['p99']>=1924137

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(); parser.add_argument('logq',type=int)
    calibration(parser.parse_args().logq)
