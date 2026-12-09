"""Minimize the waived cost among the shortest wires. A DP bounds signing tails
at the two binding endpoints. Acceptance always uses the discrete tail model."""
from math import ceil, exp, expm1, fsum, inf, log, log1p, prod
from search import KEYS, D, Search, chain, score, tip


def logmg(lam,p):
    # E exp(lam*Geom(p)) = exp(lam)/(1-(1/p-1)*expm1(lam)).
    return lam-log1p(-(1/p-1)*expm1(lam))

def endpoint(name,wire,seed,record,capvalue=None):
    best=[seed]
    engine=Search(name)
    if capvalue is not None: engine.caps[name]=capvalue
    engine.best={'bytes':wire+1}     # inclusive tie search, after size optimum known
    templates=[]
    def collect(row,f,fixed):
        assert f.wire+sum(k.wire for h,k in row)==wire
        templates.append((row,f,fixed))
        return False
    engine.offsets=collect
    engine.run()
    bounds=[]
    for row,f,fixed in templates:
        ks=[k for h,k in row]
        assert all(k.m=='C' for k in ks) and f.g>=10
        lam=-log1p(-2.**-f.g)/4
        top=ks[-1]; modes=[k.cen.p for k in ks]
        need=ceil(max(f.v+sum(k.basic+k.cen.v for k in ks)-engine.caps['avg'],
                      f.v+sum(k.basic+k.cen.vmax for k in ks)-engine.caps['max']))
        # Only geometric counters in these surviving templates. If Z=sum of
        # their draws, extend q^floor((t-Z)/4) to Z>t; truncate it back to 1
        # for the actual survival. Bound its excess using an exponential moment at beta>lam.
        # Under exponential tilting a geometric is still geometric, with success
        # <= its ordinary p. Nontrivial Fourier coefficients mod 4 have modulus
        # <= p. Thus residue expectation differs from the uniform K by <=
        # 3 prod(p_i) (exp(3*lam)-1). All feasible t near the .99 crossing
        # exceed raw-2 since every counter requires at least one compression.
        raw=log(100)/lam
        beta=.0012
        u=[chain(k.m,k.b,k.hi).p for k in ks]
        assert lam<beta<min(-log1p(-p) for p in u)
        K=fsum(exp(i*lam) for i in range(4))/4
        moderr=3*prod(modes)*expm1(3*lam)
        excess=exp(3*lam-beta*(raw-2)+sum(logmg(beta,p) for p in u))
        # At the proposed crossing +/- 2, the unperturbed tail >= .009.
        err= -log1p(-(moderr/K+excess/.009+1e-15))/lam
        assert err<.0001
        intercept=fixed-top.cen.v+raw+log(K)/lam
        choices=[]
        for j,k in enumerate(ks):
            opts=[]
            for s in range(k.lo if j==len(ks)-1 else 0,k.hi+1):
                c=chain(k.m,k.b,s)
                opts.append((s,logmg(lam,c.p)/lam+(s if j==len(ks)-1 else 0),2.**(168-c.miss)))
            choices.append(opts)
        dp=[None]*len(ks)+[{0:0.}]
        for j in reversed(range(len(ks))):
            nxt=dp[j+1]; cur={}
            for s,w,_ in choices[j]:
                for need2,v in nxt.items():
                    z=s+need2; x=w+v
                    if x<cur.get(z,inf): cur[z]=x
            dp[j]=cur
        modecost=f.v+sum(k.basic+k.cen.v for k in ks)
        peak=best[0]['p99']
        def visit(j,target,cost,spent,offs):
            nonlocal peak
            # Conservative lower bound on the integer percentile for *every*
            # completion. 0.001 covers the per-template analytic/numeric error.
            limit=D['p99'] if name=='avg' else peak-1
            if ceil(intercept+cost+dp[j].get(target,1e20)-.001)>limit: return False
            if j==len(ks):
                layers=[(h,chain(k.m,k.b,s)) for (h,k),s in zip(row,offs)]
                result=record((layers,f.a,f.k,f.g))
                if min(result['reuse'],result['abort'])<128 or any(
                    result[x]>engine.caps[x] for x in KEYS):return False
                if result[name]<best[0][name]:
                    best[0]=result
                    peak=result['p99']
                return True
            order=sorted((w+dp[j+1][target-s],s,w,u) for s,w,u in choices[j] if target-s in dp[j+1])
            ok=False
            for lb,s,w,u in order:
                if ceil(intercept+cost+lb-.001)>(D['p99'] if name=='avg' else peak-1):break
                if spent+u>1+1e-12:continue
                if visit(j+1,target-s,cost+w,spent+u,offs+[s]):
                    ok=True
                    if name=='avg':break
            return ok
        if name=='avg':
            for S in sorted(dp[0],reverse=True):
                if S<need or modecost-S>=best[0]['avg']:break
                if visit(0,S,0.,0.,[]):break
        else:
            # Need a positive shift. Any excess can be removed from a positive
            # counter, improving both signing costs and the exhaustion bound.
            assert need>0
            visit(0,need,0.,0.,[])
        bounds.append((f.g,top.b,err))
    return best[0],bounds

if __name__=='__main__':
    from search import winner
    for n in ('avg','p99'):
        e=Search(n); seed=e.run()
        out,bounds=endpoint(n,seed['bytes'],seed,winner)
        print(n,out,bounds)
