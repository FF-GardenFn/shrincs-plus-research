"""Finite byte-feasibility search, adapted from signing-frontier/solve.py.
Public entry points: configure(logq,family), find(...), shortest(...).
Only one active configuration at a time; all dependent caches reset together.
"""
from functools import lru_cache
from itertools import accumulate
from math import ceil, expm1, floor, fsum, inf, isfinite, log, log1p, log2
import layers as S
import model as M

D=M.score(*M.DRAFT,M.DRAFT_LOGQ)
DRAFT_EXP=D['reuse']
REC=(M.spec_layers([(8,'C',5,81)]*3+[(9,'C',4,53),(8,'C',4,53)]),14,9,13)
REVIEW11=(*M.REVIEW[:3],11)
KEYS=('avg','max','mean','p99','kg')
GIVE=1e-7
# Include height 16 for the doubled-signing diagnostic. Height 16 is already
# too expensive at 8x; 17 exceeds 16x (see grid.coverage).
HMAX=16
STOCK_BLOCK_SEED=([(9,M.chain('T',3))]*5,13,10,0)
MAXWIRE=max(D['bytes'],M.score(*STOCK_BLOCK_SEED,M.DRAFT_LOGQ)['bytes'])
MIN_ELEMENT=15  # conservative lower bound on chain values per implemented layer
DMAX=(MAXWIRE-17)//(16*(MIN_ELEMENT+1))
ORDER=tuple(dict.fromkeys((5,4,3,2,6,1,*range(7,DMAX+1))))
LOGQ=FAMILY=None
RELAX_ABORT=False

def winner(args,logq):
    layers,a,k,g=args
    return dict(layers=[[h,c.mode,c.b,c.offset] for h,c in layers],
                a=a,k=k,g=g,**M.score(*args,logq))

def caps(mult,omit=()):
    return tuple(inf if name in omit else D[name]*(mult if name in ('mean','p99','kg') else 1)
                 for name in KEYS)

def vmax_at(rule,size):
    if rule=='V0': return D['max']
    if rule=='V1': return (4_000_000//616)*197//(4_000_000//(size+550+90))
    if rule=='V2': return 127*(50+90+size)//50
    if rule=='VU': return inf
    raise ValueError(rule)

def limits(rule,mult,size):
    return (D['avg'] if rule=='V0' else inf,vmax_at(rule,size),
            D['mean']*mult,D['p99']*mult,D['kg']*mult)

def configure(logq,family,relax_abort=False):
    global LOGQ,FAMILY,RELAX_ABORT,K,N,IDS,LOG,MAXSAVED,SLOPES,minwire,LOGMIN,AVMIN,MXMIN
    if (LOGQ,FAMILY,RELAX_ABORT)==(logq,family,relax_abort): return
    assert family in ('mixed','stock','literal','all-T','no-pad','source-TW')
    LOGQ,FAMILY,RELAX_ABORT=logq,family,relax_abort
    K=S.alphabet(logq,family,relax_abort,8*D["mean"])
    N=len(K); IDS=tuple(range(N))
    LOG=[log2(k.unit) for k in K]
    MAXSAVED=max(k.upper+M.tip(k.n)+HMAX for k in K)
    SLOPES=tuple((a,b,c,tuple(min(K[i].wire+a*LOG[i]+b*K[i].av+c*K[i].mx
                                  for i in range(j,N)) for j in IDS)) for a,b,c in NORMALS)
    minwire=min(k.wire for k in K)
    LOGMIN=[min(LOG[j:]) for j in IDS]
    AVMIN=[min(k.av for k in K[j:]) for j in IDS]
    MXMIN=[min(k.mx for k in K[j:]) for j in IDS]
    for fn in (layout,offset_cost,allocation): fn.cache_clear()

@lru_cache(12)
def forest_grid(logq,gate,exp_floor,mc,qc,wire_limit,min_element=MIN_ELEMENT):
    fs=[]
    assert min(mc,qc)<inf
    maxg=0
    if gate:
        while (4*(1<<(maxg+1))<=mc and S.filterq(maxg+1)<=qc
               and M.filter_miss(maxg+1)-logq>=128): maxg+=1
    for H in range(1,64+HMAX+1):
        # No old lower H cutoff. For dense occupancy, Chebyshev gives
        # P(R >= 3 lambda/4) >= 1-16/lambda. This is a rejection bound ONLY.
        lam=2.**(logq-H)
        for a in range(1,257-H):
            build=3*(1<<a)-1
            if build>min(mc,qc): break
            if lam>=32:
                rate=-log2(-expm1(.75*lam*log1p(-2.**-a)))
                discount=-log2(1-16/lam)
            for k in range(1,(256-H)//a+1):
                wire=17+16*(H+k*(a+1))
                if wire+16*min_element*M.up(H,HMAX)>wire_limit: break
                fixed=3+k*build+M.tip(k)
                if fixed+4>min(mc,qc): break
                if lam>=32 and rate*k+discount+maxg+GIVE<exp_floor: continue
                exp=M.itsr(logq,H,a,k)
                g=max(0,ceil(exp_floor-exp))
                while g and exp+g-1>=exp_floor: g-=1
                while exp+g<exp_floor: g+=1
                if g>maxg or M.filter_miss(g)-logq<128: continue
                lowmean=fixed+4*(1<<g); lowtail=fixed+S.filterq(g)
                if lowmean>mc or lowtail>qc: continue
                mask=tuple(i for i in range(1,min(H,HMAX)+1) if S.fields(H,i,a,k,g))
                if mask:
                    v=4+H+k*(a+1)+M.tip(k)
                    fs.append((S.Forest(H,a,k,g,wire,v,fixed,lowmean,lowtail,exp+g-128),mask))
    return sorted(fs,key=lambda z:(z[0].wire,z[0].lowtail,z[0].H,z[0].a,z[0].k))
@lru_cache(65536)
def layout(ids,H,kg,allowed):
    if len(ids)==1:
        return ((H,ids[0]),) if H in allowed and (K[ids[0]].unit<<H)-1<=kg else None
    if FAMILY in ("literal","source-TW"):
        d=len(ids); h=H//d
        if H%d or h not in allowed or (K[ids[-1]].unit<<h)-1>kg: return None
        return tuple((h,i) for i in ids)
    # All cheaper heights contribute the same verifier counts. With a fixed
    # top format minimize sum(2^h * unit) - h_top, both for mean and P99.
    kinds=[K[i] for i in ids]
    def arrange(bottom=None):
        row=S.arrange(kinds,H,kg,HMAX,bottom)
        if row is None: return None
        for j,(h,k) in enumerate(row[:-1]):
            if h in allowed:
                r=tuple((z[0],i) for z,i in zip(row,ids))
                return (r[j],)+r[:j]+r[j+1:]
    row=arrange()
    if row: return row
    best=None
    for j,i in enumerate(ids[:-1]):
        if i in ids[:j]: continue
        for h in allowed:
            r=arrange((j,h))
            if r:
                key=(sum(K[i].unit<<x for x,i in r)-r[-1][0],r)
                if best is None or key<best: best=key
    return best[1] if best else None


@lru_cache(None)
def offset_cost(i,s):
    c=M.chain(K[i].m,K[i].b,s)
    return (1/c.p if c.p else 0., 0. if RELAX_ABORT else 2.**(128+LOGQ-c.miss), c)


@lru_cache(2048)
def allocation(ids,component):
    # For a fixed total additional shift, convex sequences are minimized by
    # taking the cheapest available next increment. Retain the chosen indices.
    # Nonconvex (or numerically noisy) sequences get an exact ordinary DP.
    curves=[[offset_cost(i,s)[component] for s in range(K[i].hi+1)] for i in ids]
    costs=[fsum(r[0] for r in curves)]
    incs=[[(y-x,j) for x,y in zip(r,r[1:])] for j,r in enumerate(curves)]
    if all(all(y>=x for x,y in zip(r,r[1:])) for r in incs):
        inc=sorted(x for r in incs for x in r)
        costs=list(accumulate((x[0] for x in inc),initial=costs[0]))
        return costs,tuple(x[1] for x in inc)
    dp=[0.]
    for r in curves:
        new=[inf]*(len(dp)+len(r)-1)
        for j,x in enumerate(r):
            for k,y in enumerate(dp):
                if x+y<new[j+k]: new[j+k]=x+y
        dp=new
    return dp,None


def offsets(row,f,va,vm,mc,qc,fixed,objective=False):
    ids=tuple(i for h,i in row); ti=ids[-1]; t=K[ti]
    stem=f.v+sum(K[i].basic for i in ids)
    need=ceil(max(t.lo,stem+sum(K[i].cen.v for i in ids)-va,
                  stem+sum(K[i].cen.vmax for i in ids)-vm))
    idx=tuple(sorted((j for j,i in enumerate(ids[:-1]) if K[i].m=='C'), key=ids.__getitem__))
    low=tuple(ids[j] for j in idx)
    ub=sum(K[i].hi for i in low)
    if need>ub+t.hi: return None
    ma,ordr=allocation(low,0); fa,_=allocation(low,1)
    mf=fixed+4*(1<<f.g); ff=2.**(128+LOGQ-M.filter_miss(f.g))
    ts=range(max(t.lo,need-ub),t.hi+1)
    def lower(s):
        d,w,c=offset_cost(ti,s)
        return mf-c.v+d+ma[max(0,need-s)]
    ts=sorted(ts,key=lambda s:(lower(s),abs(s),s))
    best=None
    for s in ts:
        n=max(0,need-s)
        d,ex,c=offset_cost(ti,s)
        lb=lower(s)
        if lb>mc+GIVE or (best and lb>best['mean']+GIVE): break
        if fa[n]+ff+ex>1+1e-10: continue
        if fixed-c.vmax+S.filterq(f.g)+len(low)+int(bool(c.p))>qc: continue
        # All lower counters at their modes: stochastic lower bound for
        # the random part under any allocation (exact top distribution).
        if isfinite(qc) and fixed+S.filterq(f.g)-c.vmax+8000>qc:
            ps=tuple(sorted([K[i].cen.p for i in low]+([c.p] if c.p else [])))
            if fixed+M.tail(f.g,ps,c.law)[0]>qc: continue
        def trial(sh):
            nonlocal best,mc
            off=[0]*len(ids); off[-1]=s
            for j,v in zip(idx,sh): off[j]=v
            layers=[(h,offset_cost(i,x)[2]) for (h,i),x in zip(row,off)]
            ps=tuple(sorted(c.p for _,c in layers if c.p))
            mean=mf+fsum(1/p for p in ps)-layers[-1][1].v
            if mean>mc or (best and mean>=best['mean']): return False
            if not RELAX_ABORT and M.security(layers,f.a,f.k,f.g,LOGQ)[1]<128: return False
            if isfinite(qc) and fixed+M.tail(f.g,ps,layers[-1][1].law)[0]>qc: return False
            r=winner((layers,f.a,f.k,f.g),LOGQ)
            assert r['avg']<=va and r['max']<=vm and r['mean']<=mc and r['p99']<=qc
            best=r
            return True
        # With this top offset the greedy allocation minimizes the mean.
        if ordr is not None:
            sh=[0]*len(low)
            for j in ordr[:n]: sh[j]+=1
            if trial(sh):
                if not objective: return best
                continue
        def dfs(j,left,work,fail,path):
            if fail>1+1e-10: return False
            tailids=low[j:]
            m,_=allocation(tailids,0); e,_=allocation(tailids,1)
            if left>=len(m) or fail+e[left]>1+1e-10: return False
            lim=best['mean'] if best else mc
            if mf-c.v+d+work+m[left]>lim+GIVE: return False
            if not tailids: return trial(path)
            i=low[j]
            st=max(0,left-sum(K[z].hi for z in tailids[1:]))
            if j and i==low[j-1]: st=max(st,path[-1])
            end=min(left,K[i].hi)
            if j+1<len(low) and i==low[j+1]: end=min(end,left//2)
            ok=False
            for v in range(st,end+1):
                w,fc,_=offset_cost(i,v)
                if dfs(j+1,left-v,work+w,fail+fc,path+[v]):
                    if not objective: return True
                    ok=True
            return ok
        if dfs(0,n,0.,ff+ex,[]) and not objective: return best
    return best


NORMALS=tuple([(z,0,0) for z in (0,25,50,75,100,150,240,400)]+
              [(0,z,0) for z in (.15,.4,.8,1.5,3.)]+
              [(0,0,z) for z in (.12,.35,.7,1.5,3.)])

def find(mult,exp_floor,target,omit=(),exact=False,sign_boost=1,verify_boost=1,*,rule='V0',wire_limit=None):
    """Feasible at <= target (on exact wire minimize mean if exact=True)."""
    assert LOGQ is not None and target<=MAXWIRE
    va,vm,mc,qc,kg=(inf if name in omit else x for name,x in zip(KEYS,limits(rule,mult,target)))
    mc*=sign_boost; qc*=sign_boost
    va*=verify_boost; vm*=verify_boost
    best=None
    # Same forest list used at all target probes. Upper size is a priced bound.
    fs=forest_grid(LOGQ,FAMILY=='mixed',exp_floor,mc,qc,
                   wire_limit if wire_limit is not None else REVIEW_WIRE if FAMILY=='mixed' else MAXWIRE)
    for d in ORDER:
        for f,mask in fs:
            wb=target-f.wire
            if wb<d*minwire: break
            if not d<=f.H<=HMAX*d or (FAMILY in ('literal','source-TW') and f.H%d): continue
            work=min(mc-f.lowmean,qc-f.lowtail)+d+MAXSAVED
            if work<=0: continue
            lg=d*log2(work/d)-f.H+GIVE
            ab=va-f.v; xb=vm-f.v
            if any(wb+(a*lg if a else 0)+(b*ab if b else 0)+(c*xb if c else 0)+GIVE<d*lb[0]
                   for a,b,c,lb in SLOPES if (not b or isfinite(va)) and (not c or isfinite(vm))):
                continue
            def visit(j,ids,n,w,l,av,mx):
                nonlocal best
                if n:
                    if w+n*minwire>wb or l+n*LOGMIN[j]>lg or av+n*AVMIN[j]>ab+GIVE or mx+n*MXMIN[j]>xb+GIVE:
                        return
                    for i in range(j,N):
                        k=K[i]
                        if w+k.wire+(n-1)*minwire>wb: continue
                        if visit(i,ids+(i,),n-1,w+k.wire,l+LOG[i],av+k.av,mx+k.mx):
                            return True
                    return
                if w>wb or (exact and w!=wb) or l>lg or av>ab+GIVE or mx>xb+GIVE: return
                size=w+f.wire
                # A target gives a safe upper bound for pruning. Both Bitcoin
                # caps can tighten at the candidate's actual, shorter wire.
                actual_vm=inf if 'max' in omit else vmax_at(rule,size)*verify_boost
                if f.v+mx>actual_vm+GIVE: return
                for t in dict.fromkeys(ids):
                    rest=list(ids); rest.remove(t)
                    row=layout(tuple(rest)+(t,),f.H,kg,mask)
                    if not row: continue
                    treebase=sum((K[i].unit<<h)-1 for h,i in row)-M.tip(K[t].n)-row[-1][0]
                    if treebase-K[t].upper+f.lowmean>mc+GIVE or treebase-K[t].upper+f.lowtail>qc: continue
                    r=offsets(row,f,va,actual_vm,min(mc,best['mean']) if best else mc,qc,
                              treebase+f.fixed,objective=exact)
                    if not r: continue
                    assert r['bytes']==size and r['kg']<=kg and r['reuse']>=exp_floor
                    if best is None or (r['mean'],r['kg'],r['max'],r['layers'])<(
                            best['mean'],best['kg'],best['max'],best['layers']): best=r
                    if not exact: return True
            if FAMILY in ('stock','literal','no-pad','source-TW'):
                for i in IDS:
                    k=K[i]
                    if visit(i,(i,)*d,0,d*k.wire,d*LOG[i],d*k.av,d*k.mx) and not exact: return best
            elif visit(0,(),d,0,0.,0.,0) and not exact: return best
    return best

REVIEW_WIRE=winner(REVIEW11,M.DRAFT_LOGQ)['bytes']

def shortest(mult,exp_floor,seed,*,rule='V0'):
    assert seed['reuse']>=exp_floor and seed['abort']>=128
    assert all(seed[k]<=c for k,c in zip(KEYS,limits(rule,mult,seed['bytes'])))
    kw=dict(rule=rule,wire_limit=seed['bytes'])
    best=seed; lo=0
    while lo<best['bytes']-1:
        target=(lo+best['bytes'])//2
        r=find(mult,exp_floor,target,**kw)
        if r: best=r
        else: lo=target
    assert find(mult,exp_floor,best['bytes']-1,**kw) is None
    r=find(mult,exp_floor,best['bytes'],exact=True,**kw)
    assert r and r['bytes']==best['bytes']
    return r
