"""Probability certificates. Lower counts shallow physical supplies. Upper
partitions by the deepest unvisited reconstructed owner in each guard segment.
All witness/mass products are rational; k2_run.padded encloses the positive DP."""
from k2_opt import *
from k2_local import loc
from itertools import combinations
from math import comb
from occupancy import surj
def columns(c):
    d,m,ks,ss,ins=c;k=abs(ks)
    # Column IDs are independent target/donor fields, conditioned on q visits.
    banks=list(range(-m,0));width={b:1<<max(0,min(d,k-(j if ks>0 else m-1-j)*d)) for j,b in enumerate(banks)}
    scopes=[]; children=[]; sizes=[]
    for r,sh in enumerate(ss):
        width[r]=1<<(len(sh[0])-sh[2]);scopes.append(frozenset(banks+[r]))
        sizes.append(prod(width[b] for b in banks))
        if r==len(ss)-1:break
        banks.pop();banks.insert(m-1-(ins or (m-1,)*(len(ss)-1))[r],r)
        children.append(frozenset(banks))
    return scopes,children,sizes,width
@memo(None)
def maxhits(sh,j):
    return Q(loc(sh,'dom',j,0)[j,0,0][0],U)
def shadow(c,js=3):
    # Exactly j same-position, same-ROUTE donors. Their complete words may
    # differ; sum disjoint events. 1-(L-j)/den bounds their binomial residual.
    R=(1<<abs(c.k))*prod(1<<(len(s[0])-s[2]) for s in c.shapes);den=T*R
    return sum(Q(comb(L,j)*(den-L+j),den**(j+1))*prod(maxhits(s,j) for s in c.shapes) for j in range(1,js+1))
@memo(None)
def guardtail(sh):
    caps,s,g=sh
    lens=tuple(c+1 for c in caps[:-1])
    a=[count(lens,s-j) if j<=s else 0 for j in range(caps[-1]+1)]
    return Q(sum(v*sum(a[i:]) for i,v in enumerate(a)),sum(a)**2)
@memo(None)
def moment_q(k):
    a=[1]+[0]*k
    for i in range(k):a=[0]+[a[j-1]+j*a[j] for j in range(1,k+1)]
    return sum(Q(v*prod(range(L-j+1,L+1)),T**j) for j,v in enumerate(a))
def guard_upper(c):
    # Select guarded rows using disjoint sets of primitive columns. Given q
    # each requires a donor at exact owner/leaf dominating its guard digit.
    scopes,_,w,_=columns(c)
    rows=sorted((guardtail(s)/(w[r]*(1<<(len(s[0])-1))),r) for r,s in enumerate(c.shapes) if s[2])
    used=set();p=Q(1);ans=Q(1);k=0
    for f,r in rows:
        if used&scopes[r]:continue
        used.update(scopes[r]);p*=f;k+=1;ans=min(ans,p*moment_q(k))
    return ans
@memo(None)
def bu_prob(q,D,G):
    # Some fiber (one of G retained-bank tuples) saw ALL D child roots.
    if q<D:return Q(0)
    a=D*G
    return min(1,Q(G*sum((-1)**i*comb(D,i)*(a-i)**q for i in range(D+1)),a**q))
def deep_choices(c):
    ss=c.shapes;n=len(ss);seg=[];a=0
    for b,s in enumerate(ss):
        if s[2]:
            # j can only be needed by a guardless parent and is itself guardless.
            seg.append((a,b,[None,*range(a+1,b)]));a=b+1
    assert a==n
    for picked in product(*(x[2] for x in seg)):
        bad=tuple(j for j in picked if j is not None)
        needed=set(range(n))
        for (a,b,_),j in zip(seg,picked):
            if j is not None:needed.difference_update(range(a,j))
        yield bad,needed
def full(c,cut=67,deep=True,cap=9):
    nf,v,b,size,g,_,_=costs(c);ss=c.shapes;n=len(ss)
    K=tuple(max(cap,18 if w<=4 else 12 if w<=16 else cap) for w in columns(c)[2])
    H=28
    vals=evaluate([(c,'phys',K,H,0,0,cut)])
    lo=max(integral(vals[0],0),shadow(c))
    if not deep:return lo,guard_upper(c)
    scopes,subs,sizes,width=columns(c)
    # A valid simplification if the number of deepest-event terms is large:
    # waive every guardless row followed by a guardless row instead.
    guaranteed={r for r,s in enumerate(ss) if s[2] or ss[r+1][2]}
    allrows=frozenset(range(n))
    modes=lambda rows:tuple('phys' if r in rows else 'free' for r in range(n))
    terms=[];masks={allrows,frozenset(guaranteed)}
    sizeprod=prod(len(z) for z in _segments(c))
    if sizeprod<=100:
        for bad,needed in deep_choices(c):
            if not bad:continue
            options=[]
            for mask in range(1<<len(bad)):
                group=[j for i,j in enumerate(bad) if mask>>i&1];cols=set()
                if any((bool(cols&subs[j]) or cols.update(subs[j])) for j in group):continue
                keep=frozenset(r for r in needed if not (scopes[r]&cols))
                options.append((tuple(group),keep));masks.add(keep)
            terms.append(options)
    masks=sorted(masks,key=lambda a:tuple(sorted(a)))
    preds=evaluate([(c,modes(mask),K,H,1,0,cut) for mask in masks])
    vals=dict(zip(masks,preds));massv=masses(True,L,cut)
    total=Q(2*massv[cut+1],U)
    for q in range(cut+1):
        pb={j:bu_prob(q,width[j],sizes[j+1]//width[j]) for j in range(n-1)}
        top=padded(vals[frozenset(guaranteed)][q],1)
        if sizeprod<=100:
            add=padded(vals[allrows][q],1)
            for opts in terms:
                add+=min(prod(pb[j] for j in grp)*padded(vals[ms][q],1) for grp,ms in opts)
            top=min(top,add)
        total+=Q(massv[q],U)*top
    hi=min(total,guard_upper(c))
    assert 0<lo<=hi<=1
    return lo,hi
def _segments(c):
    a=0
    for b,s in enumerate(c.shapes):
        if s[2]:
            yield range(1+max(0,b-a-1));a=b+1
def extras():
    for d,m in product((4,5),(2,3)):
        for k,n in product([1,3,5],range(2,14)):
            for gl in LIB[d][0]+[((1,)*d,1,False)]:
                for f in (TERM[1],TERM[2],F,((0,0),0,True)):
                    ss=(gl,)*(n-1)+(f,)
                    for ins in [(),(m-2,)*(n-1),tuple((m-1 if i%3==2 else m-2) for i in range(n-1))]:
                        c=Case(d,m,k,ss,ins)
                        if valid(c):yield c
