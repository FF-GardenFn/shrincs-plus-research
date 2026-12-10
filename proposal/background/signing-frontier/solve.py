"""Size feasibility in the mixed-layers grid; no changes to the input models."""
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
from math import ceil, floor, fsum, inf, isfinite, log2
from check import D, FLOORS, KG, M, MEAN, MULTS, P99, REC, REVIEW11, S, regression

WIRE_LIMIT = 5131  # feasible controls are checked in every primary cell
RATE_BLOCK = 6493 * 197
K = S.alphabet(0)  # offset ranges use the lifetime failure floor, not the reuse floor
N = len(K)
IDS = tuple(range(N))
ORDER = (5,4,6,3,*range(7,18))
LOG = [log2(k.unit) for k in K]
MAXSAVED = max(k.upper+M.tip(k.n)+13 for k in K)
BIG = 10**12   # exceeds the largest verifier count in this finite grid
GIVE = 1e-7    # optimistic guards in pruning only; exact caps at admission


def weight(size):
    return 550 + 90 + size


def count(size):
    return 4_000_000 // weight(size)


def vmax(reg,size,omit=()):
    if 'verify' in omit or 'maximum' in omit:
        return BIG
    if reg=='V0': return D['max']
    if reg=='V1': return RATE_BLOCK // count(size)
    if reg=='V2': return (size+140)*127//50
    raise ValueError(reg)


def caps(reg,m,omit):
    return ((D['avg'] if reg=='V0' and 'verify' not in omit and 'average' not in omit else BIG),
            inf if 'mean' in omit else MEAN*m,
            inf if 'p99' in omit else floor(P99*m),
            inf if 'kg' in omit else floor(KG*m))


@lru_cache(None)
def forest_grid(reserve):
    fs=[]
    for H in range(32,78):
        for a in range(1,21):
            for k in range(1,min(159,(256-H)//a)+1):
                wire=17+16*(H+k*(a+1))
                if wire+16*18*M.up(H,13)>WIRE_LIMIT: break
                exp=M.itsr(H,a,k)
                g=max(0,ceil((128+reserve)-exp))
                # Resolve a floating point subtraction at an exact boundary
                # with the same comparison as final admission.
                while g and exp+g-1>=128+reserve: g-=1
                while exp+g<128+reserve: g+=1
                if g>18: continue
                mask=tuple(i for i in range(1,14) if S.fields(H,i,a,k,g))
                if not mask: continue
                fixed=3+k*(3*(1<<a)-1)+M.tip(k)
                v=4+H+k*(a+1)+M.tip(k)
                fs.append((S.Forest(H,a,k,g,wire,v,fixed,fixed+4*(1<<g),
                                    fixed+S.filterq(g),exp+g-128),mask))
    return sorted(fs,key=lambda z:(z[0].wire,z[0].lowtail,z[0].H,z[0].a,z[0].k))


@lru_cache(65536)
def layout(ids,H,kg,allowed):
    # All cheaper heights contribute the same verifier counts. With a fixed
    # top format minimize sum(2^h * unit) - h_top, both for mean and P99.
    kinds=[K[i] for i in ids]
    def arrange(bottom=None):
        row=S.arrange(kinds,H,kg,None,bottom)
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
    return (1/c.p if c.p else 0., 2.**(168-c.miss), c)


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
    need=ceil(max(f.v+sum(K[i].basic+K[i].cen.v for i in ids)-va,
                  f.v+sum(K[i].basic+K[i].cen.vmax for i in ids)-vm))
    idx=tuple(sorted((j for j,i in enumerate(ids[:-1]) if K[i].m=='C'), key=ids.__getitem__))
    low=tuple(ids[j] for j in idx)
    ub=sum(K[i].hi for i in low)
    if need>ub+t.hi: return None
    ma,ordr=allocation(low,0); fa,_=allocation(low,1)
    mf=fixed+4*(1<<f.g); ff=2.**(168-M.filter_miss(f.g))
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
            if M.security(layers,f.a,f.k,f.g)[1]<128: return False
            if isfinite(qc) and fixed+M.tail(f.g,ps,layers[-1][1].law)[0]>qc: return False
            r=S.winner((layers,f.a,f.k,f.g))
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


# Supporting inequalities: all multipliers are nonnegative. Each projects
# the remaining wire, log(tree unit), average and maximum onto one axis.
NORMALS=tuple([(z,0,0) for z in (0,25,50,75,100,150,240,400)]+
              [(0,z,0) for z in (.15,.4,.8,1.5,3.)]+
              [(0,0,z) for z in (.12,.35,.7,1.5,3.)])
SLOPES=tuple((a,b,c,tuple(min(K[i].wire+a*LOG[i]+b*K[i].av+c*K[i].mx
                                for i in range(j,N)) for j in IDS)) for a,b,c in NORMALS)


def find(reg,m,reserve,target,omit=(),exact=False):
    """Witness up to target bytes; exact=True minimizes mean on that exact wire."""
    va,mc,qc,kg=caps(reg,m,omit)
    vm=vmax(reg,target,omit)
    best=None
    if target<0: return None
    fs=forest_grid(reserve)
    for d in ORDER:
        for f,mask in fs:
            wb=target-f.wire
            if wb<d*minwire: break
            if not d<=f.H<=13*d: continue
            work=min(mc-f.lowmean,qc-f.lowtail)+d+MAXSAVED
            if work<=0: continue
            lg=d*log2(work/d)-f.H+GIVE
            ab=va-f.v; xb=vm-f.v
            if any(wb+(a*lg if a else 0)+b*ab+c*xb+GIVE<d*lb[0] for a,b,c,lb in SLOPES
                   if (a==0 or isfinite(lg)) and (not b or va!=BIG) and (not c or vm!=BIG)):
                continue
            def visit(j,ids,n,w,l,av,mx):
                nonlocal best
                if n:
                    if w+n*minwire>wb or l+n*LOGMIN[j]>lg or av+n*AVMIN[j]>ab or mx+n*MXMIN[j]>xb:
                        return
                    for i in range(j,N):
                        k=K[i]
                        if w+k.wire+(n-1)*minwire>wb: continue
                        if visit(i,ids+(i,),n-1,w+k.wire,l+LOG[i],av+k.av,mx+k.mx):
                            return True
                    return
                if w>wb or (exact and w!=wb) or l>lg or av>ab or mx>xb: return
                size=w+f.wire; vcap=vmax(reg,size,omit)
                if mx+f.v>vcap: return
                for t in dict.fromkeys(ids):
                    rest=list(ids); rest.remove(t)
                    row=layout(tuple(rest)+(t,),f.H,kg,mask)
                    if not row: continue
                    treebase=sum((K[i].unit<<h)-1 for h,i in row)-M.tip(K[t].n)-row[-1][0]
                    if treebase-K[t].upper+f.lowmean>mc or treebase-K[t].upper+f.lowtail>qc: continue
                    r=offsets(row,f,va,vcap,min(mc,best['mean']) if best else mc,qc,
                              treebase+f.fixed,objective=exact)
                    if not r: continue
                    assert r['bytes']==size and r['kg']<=kg and r['reuse']>=128+reserve
                    if best is None or (r['mean'],r['kg'],r['max'],r['layers'])<(
                            best['mean'],best['kg'],best['max'],best['layers']): best=r
                    if not exact: return True
            if visit(0,(),d,0,0.,0.,0) and not exact: return best
    return best


minwire=min(k.wire for k in K)
LOGMIN=[min(LOG[j:]) for j in IDS]
AVMIN=[min(k.av for k in K[j:]) for j in IDS]
MXMIN=[min(k.mx for k in K[j:]) for j in IDS]


def shortest(reg,m,reserve,seed):
    best=seed
    lo=0
    while lo<best['bytes']-1:
        tg=(lo+best['bytes'])//2
        r=find(reg,m,reserve,tg)
        if r: best=r
        else: lo=tg
    return best


def primary():
    published=regression()
    for reserve,r in zip(FLOORS,published):
        assert not find('V0',1,reserve,r['bytes']-1)
        assert find('V0',1,reserve,r['bytes'])['bytes']==r['bytes']
    rows={}
    for reg in ('V0','V1','V2'):
        for reserve,control in zip(FLOORS,published):
            best=control
            for m in MULTS:
                assert best['max']<=vmax(reg,best['bytes'])
                b=shortest(reg,m,reserve,best)
                if reg=='V0' and m==1:
                    assert b['bytes']==control['bytes']
                    best=control
                else:
                    best=find(reg,m,reserve,b['bytes'],exact=True)
                rows[reg,m,reserve]=best
                print(f"{reg:2s} {m:4g} {reserve:.6f} {best['bytes']} B, "
                      f"mean {best['mean']:.1f}, P99 {best['p99']}, Vmax {best['max']}",flush=True)
    return rows


if __name__=='__main__':
    primary()
