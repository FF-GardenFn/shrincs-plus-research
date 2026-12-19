"""Reprice all published settings and certify the displayed enclosures."""
import sys
if not __debug__:
    raise RuntimeError("Run without -O")
sys.dont_write_bytecode = True

from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import re

import catalogue as cat
import certificates, exact_inputs
from catalogue import FORS, PORS, BP, CH, GS, KINDS, COMMON
from visits import S, BITS, up, laws, adaptive, pair_mass
from witness import (box, dot, mul, differences, change, make_data, optimize, fractional,
                     pors_counts, assignment_floor, assignment_caps, bp_counts, pair_certificate)

HERE = Path(__file__).resolve().parent
SWEEP = tuple(product((1,5,9),(2,20,200)))
MAIN = (9,20)
DRAFT = (40,45)
TAIL = 125
UNIT = 10**92


def log_series(a,b):
    """ln(a/b) in units of 1/UNIT for 1 <= a/b <= 2."""
    assert b <= a <= 2*b
    x = (a-b)*UNIT//(a+b)
    y = up((a-b)*UNIT,a+b)
    xx, yy = x*x//UNIT, up(y*y,UNIT)
    low = high = 0
    for j in range(1,205,2):
        low += x//j
        high += up(y,j)
        x,y = x*xx//UNIT, up(y*yy,UNIT)
        if y <= 1:
            break
    return 2*low, 2*high+3*y


LN2 = log_series(2,1)


def bits(x,high):
    """Bound log2(1+x). No floating point operations."""
    a,b = x.numerator+x.denominator,x.denominator
    assert a>0
    e = a.bit_length()-b.bit_length()
    if e>=0:
        b <<= e
    else:
        a <<= -e
    if a < b:
        a *= 2
        e -= 1
    lo,hi = log_series(a,b)
    return e+(F(hi,LN2[0]) if high else F(lo,LN2[1]))


def number(x,n=12,side=0):
    """Scientific notation, nearest or directed (-1 down, +1 up)."""
    if x == 0:
        return '0'
    if x < 0:
        return '-'+number(-x,n,-side)
    a,b = x.numerator,x.denominator
    e = ((a.bit_length()-b.bit_length())*30103)//100000
    if e>=0:
        b *= 10**e
    else:
        a *= 10**(-e)
    while a<b:
        a *= 10
        e -= 1
    while a>=10*b:
        b *= 10
        e += 1
    q,r = divmod(a*10**(n-1),b)
    q += int(r>0 if side>0 else side==0 and 2*r>=b)
    if q >= 10**n:
        q //= 10
        e += 1
    z = str(q)
    return z[0]+'.'+z[1:]+'e'+format(e,'+d')


def span(pair,n=12,unit=S):
    a,b = pair
    assert a<=b
    return [number(F(a,unit),n,-1), number(F(b,unit),n,1)]


def display(pair,n=12,unit=S):
    a,b = pair
    assert a <= b
    if a==b or (b-a)*10**(n+1) <= abs(a):
        x,y = (number(F(v,unit),n) for v in pair)
        if x==y:
            return x
    return span(pair,n,unit)


@lru_cache(None)
def route(e,h,b,c):
    law = adaptive(1<<e,h,b,c,TAIL)
    assert law.scale==S
    left,right = 7,len(law.i)
    while left < right:
        mid = (left+right)//2
        if law.take(mid).tail*10**TAIL <= S:
            right = mid
        else:
            left = mid+1
    law = law.take(left)
    assert law.tail*10**TAIL<=S
    return law


def known_tail(s,prefix,upper):
    """Condition on a history touching at least one requested bucket."""
    B,K = s.obj.child.B,s.obj.K
    q = F(B-1,B)**K
    known = cat.bucket.partial.active(prefix,q)
    cap = cat.bucket.partial.active(upper[:len(known)],q)
    assert all(x <= y for x,y in zip(known,cap))
    out = list(map(box,prefix))
    terms = [(v,w-v) for v,w in zip(known,cap)]
    for r in range(len(known),len(upper)):
        # The known positive components and the known deficits from the ceiling.
        fixed = missing = 0
        for j,(x,y) in enumerate(terms):
            z = comb(r,j)*q**(r-j)
            fixed += z*x
            missing += z*y
        out.append((max(out[-1][0],box(fixed)[0]),box(upper[r]-missing)[1]))
        assert out[-1][0] <= out[-1][1]
    return out


def curves(s,n):
    if s.scheme==GS:
        return cat.guard_curves(s,n),None,None,None
    if s.scheme==FORS:
        # Use exact fractions on short series and enclosed powers on long ones.
        end = n if n<=100 or 'a' not in s.parameters else 60
        out = list(map(box,cat.straightforward(s,end)[0]))
        if n>end:
            a,k=s.parameters['a'],s.parameters['k']
            assert 'a_last' not in s.parameters
            # Round the miss probability before raising the hit probability.
            den=1<<a
            left=right=S
            for r in range(n):
                if r>=end:
                    out.append(((S-right)**k >> (BITS*(k-1)),up((S-left)**k,S**(k-1))))
                left,right=left-up(left,den),right-right//den
            a0,z0=out[end]
            assert a0 <= S*cat.forest.curve.coverage(1<<a,k,end) <= z0
        return [out]*3,None,None,None
    if s.scheme==PORS and n>110:
        t,k = s.parameters['t'],s.parameters['k']
        total = comb(t,k)
        lo,hi=[0]*n,[0]*n
        for v,w in cat.pors.trees.raw_terms(t,k).items():
            l=u=S
            for i in range(n):
                lo[i] += w*(l if w>0 else u)
                hi[i] += w*(u if w>0 else l)
                l,u=l*v//total,up(u*v,total)
        raw=[(max(0,a),min(S,z)) for a,z in zip(lo,hi)]
        assert all(a<=v*S<=z for (a,z),v in zip(raw,cat.pors.trees.raw(t,k,7)))
        prefix,ceiling = cat.prefix(s),cat.pors.trees.bound(t,k,n)
    else:
        prefix,raw,ceiling = cat.straightforward(s,n)
        raw = list(map(box,raw))
    upper = list(map(box,ceiling))
    earlier = cat.earlier_prefix(s,prefix)
    control = make_data(s,earlier,upper)[0] if earlier != prefix else None
    if s.scheme==CH and s.e==64 and s.name!='GS-comp':
        exact = known_tail(s,prefix,ceiling)
        data = None
        count = len(prefix)-1
    else:
        data = make_data(s,prefix,upper)
        exact,count = data[0],data[3]
        if s.table:
            A,T,_ = data[4]
            n,rise=cat.TIMING[s.name]
            increase=F(T,A)+s.parameters['k']-1
            assert abs(100*increase/(n-increase)-rise)<F(1,20)
    assert all(0<=a<=z and a<=v for (a,z),(_,v) in zip(raw,upper))
    return [exact,raw,upper],data,count,control


def curvature(curve,data):
    raw = differences(curve)
    if not data:
        return raw
    _,singles,masses,_,_ = data
    # Pascal's identity gives the signed coefficients of each path.
    improved = []
    for r,(l,u) in enumerate(differences(singles)):
        l *= S*S
        u *= S*S
        for j,a,z,powers in masses:
            if j>r+2:
                break
            loss = S-powers[1]
            x = comb(r,j-2)*powers[r+2-j]-2*comb(r,j-1)*loss
            y = comb(r,j-2)*S+up(comb(r,j)*loss**2,S)
            l += S*x*(a if x>=0 else z)
            u += S*y*z
        v,w = raw[r]
        improved.append((max(v,l//(S*S)), min(w,up(u,S*S))))
    assert all(l<=u for l,u in improved)
    return improved


def window(cost,limit):
    """Find a shortest interval with excluded absolute cost at most limit."""
    assert limit >= 0
    need = sum(cost)-limit
    assert need>0
    best = (len(cost),0,len(cost)-1)
    i = v = 0
    for j,z in enumerate(cost):
        v += z
        while i<=j and v-cost[i]>=need:
            v -= cost[i]
            i += 1
        if v>=need:
            best = min(best,(j-i+1,i,j))
    return list(best[1:])


def local_caps(law,data,dl,prices):
    """Upper bound each absolute contribution as a fraction of the change."""
    # Units for all relative shares are 10^-32. The numerator bounds include
    # a full-match term. Charge all components with nonpositive lower prices separately.
    rate=10**32
    _,_,masses,_,(A,T,_) = data
    base,coeff=prices
    debt=max(0,-base)*S+sum(-v*mass[2] for v,mass in zip(coeff,masses) if v<0)
    factor=up((dl*S+debt)*rate,dl*S)
    out=[]
    for r,(_,w) in enumerate(law.w):
        if w==0:
            out.append(0)
            continue
        # Positive-price part has a weighted-average upper bound.
        worst=exception=0
        for v,(j,l,u,powers) in zip(coeff,masses):
            if j>r+2:
                break
            t=S-powers[1]
            cap=max(S*comb(r,j-2)+up(t*t*comb(r,j),S),2*t*comb(r,j-1))
            if v>0:
                if w*cap*factor>worst*v*S:
                    worst=up(w*cap*factor,v*S)
            else:
                exception+=cap*u
        out.append(worst+up(w*rate*exception,dl*S*S)+up(w*rate,T*A*dl))
    return out,rate


def measures(law,curve,second,data=None):
    d = change(law)
    il,iu = dot(law.i,curve)
    iu += law.itail
    gl,gu = dot(law.g,curve)
    gu += law.gtail
    a,b = dot(d,curve)
    # Intersect the direct paired difference with the curvature calculation.
    contrib = [mul(x,y,l,u) for (l,u),(x,y) in zip(law.w,second)]
    wl = sum(x for x,y in contrib)//S-law.wtail
    wu = up(sum(y for x,y in contrib),S)+law.wtail
    dl,du = max(a-law.itail,wl,gl-iu),min(b+law.gtail,wu,gu-il)
    assert 0 < il <= iu and dl<=du
    if data:
        (il,iu),(dl,du),rel,prices = optimize(law,data,((il,iu),(dl,du)))
    else:
        rel = F(dl,iu),F(du,il)
    assert 0 < dl <= du and 0<rel[0]<=rel[1], (law.h,law.b,law.c,dl,du,rel)
    logs = bits(rel[0],False),bits(rel[1],True)
    assert 0<logs[0]<=logs[1]
    costs = [max(abs(l),abs(u)) for l,u in contrib]
    # The direct absolute bound and the relative bound hold simultaneously.
    cap_scale = 10**32
    limits = [up(v*cap_scale,dl*S) for v in costs]
    if data:
        local,unit = local_caps(law,data,dl,prices)
        assert unit==cap_scale
        limits = list(map(min,limits,local))
    rest = up(law.wtail*cap_scale,dl)
    band = window(limits,cap_scale//10-rest)
    assert 10*(sum(limits[:band[0]])+sum(limits[band[1]+1:])+rest)<=cap_scale
    peak = max(range(len(costs)),key=costs.__getitem__)
    if contrib[peak][0] <= max([law.wtail*S]+[x for i,x in enumerate(costs) if i!=peak]):
        peak = None
    def share(i,j):
        a = sum(x for x,y in contrib[i:j])
        b = sum(y for x,y in contrib[i:j])
        inside=F(sum(limits[i:j]),cap_scale)
        other=F(sum(limits[:i])+sum(limits[j:])+rest,cap_scale)
        lo = max(F(a,S*(du if a>=0 else dl)),-inside,1-other)
        hi = min(F(b,S*(dl if b>=0 else du)),inside,1+other)
        outside = contrib[:i]+contrib[j:]
        bad = F(sum(max(0,-x) for x,y in outside)+law.wtail*S,dl*S)
        return lo,min(hi,1+bad)
    shares = [share(i,i+1) for i in range(4)]
    head = share(0,4)
    return dict(sigma_i=(il,iu),sigma_g=(max(gl,il+dl),min(gu,iu+du)),
                change=(dl,du),log2_ratio=logs,band=band,peak=peak,shares=shares,head=head)


def check_source(s,kind,curve,stats):
    record = cat.reference_record(s,kind)
    if record is None:
        return display(stats['log2_ratio'],10,1),'calculated here'
    if 'baseline' in record:
        compare_reference(s,kind,curve,stats,record['baseline'])
    compare_reference(s,kind,curve,stats,record)
    return cat.original(s,kind),'scheme folder'


def compare_reference(s,kind,curve,stats,record):
    src = cat.reference_ratio(record)
    if isinstance(src,str):
        a = F(src)
        l,u = stats['log2_ratio']
        assert l <= a+abs(a)/10**13 and u>=a-abs(a)/10**13, (s.key,kind,l,u,a)
    else:
        l,u = stats['log2_ratio']
        assert l <= F(src[1]) and u>=F(src[0]), (s.key,kind,l,u,src)
    last = record.get('exact_through',4 if record.get('partial') else 6)
    for v,(x,y) in zip(record.get('C',[])[:last+1],curve):
        if not isinstance(v,(int,str)):
            continue
        z = F(v)*S
        assert x<=z+abs(z)/10**13 and y>=z-abs(z)/10**13,(s.key,kind,v)


def make_record(s,kind,curve,second,count,reference,law,m):
    r = dict(scheme=s.scheme,name=s.name,parameters=s.parameters,source=s.source,
             curve=kind,routing='fixed groups',Q=s.Q,h=s.h,mean_visits=str(F(s.Q,1<<s.h)),
             b=law.b,c=law.c,last_group=s.Q%law.c or law.c,status='CHECKED',
             C=[display(x) for x in curve[:7]],second=[display(x) for x in second[:5]],
             reference_log2_ratio=reference[0],reference_source=reference[1],
             sign='positive',visit_window_90=m['band'],peak_index=m['peak'],
             shares=[display(x,8,1) for x in m['shares']],first_four=display(m['head'],8,1),
             remainder_bound=number(F(law.tail,S),5,1),terms=len(law.i))
    if reference[1]=='scheme folder':
        source = cat.reference_record(s,kind)
        r['reference_source_status']=source.get('status','see source')
    else:
        r['reference_source_status']='CHECKED'
    if count is not None:
        r.update(partial=True,exact_through=count)
    if s.alias:
        r['alias']=s.alias
    if s.table:
        r['appendix_table']=s.table
    first = next((i for i,(x,y) in enumerate(second) if x<=0),len(second))
    r['positive_second_through']=first-1
    for key in ('sigma_i','sigma_g','change','log2_ratio'):
        unit = 1 if key=='log2_ratio' else S
        interval = span(m[key],14,unit)
        v=display(m[key],10,unit)
        r[key]=v if isinstance(v,str) else None
        r[key+'_interval']=interval
    return r


def add_certificate(s,entry,law,second,data):
    if entry['curve']=='exact' and s.scheme==CH and s.e==24:
        A,T,rate=data[4]
        stop=pair_certificate(A,T,rate,s.obj.K*s.obj.child.k,cat.prefix(s)[2])
        assert stop>=len(law.w)-1 and law.w[0][0]*second[0][0]>S*law.wtail
        entry['positive_second_through']=max(stop,entry['positive_second_through'])
        entry['pair_certificate']=stop


def compute(progress=None):
    result = []
    ref = route(*DRAFT,*MAIN)
    pairs = cat.pair_totals()
    matched = set()
    for s in cat.settings():
        if progress:
            progress(s)
        runs = [route(s.e,s.h,*pair) for pair in SWEEP]
        n = max(len(law.i) for law in runs+[ref])
        rows,data,count,control = curves(s,n)
        if s.scheme == PORS:
            key = tuple(s.parameters[k] for k in ('t','k','m_max'))
            if key in pairs:
                A,T,_ = data[4]
                pair = F(pairs[key],T*A*A)
                assert count >= 2 and cat.prefix(s)[2] == pair and rows[0][2] == box(pair), s.key
                matched.add(key)
        for i,kind in enumerate(KINDS):
            cur = rows[i]
            info = data if i==0 else None
            known = count if i==0 else None
            second = curvature(cur,info)
            rt = measures(ref,cur,second,info)
            link = check_source(s,kind,cur,rt)
            ref_interval=span(rt['log2_ratio'],14,1)
            if i==0 or s.scheme!=FORS:
                values = [measures(law,cur,second,info) for law in runs]
            for law,m in zip(runs,values):
                entry=make_record(s,kind,cur,second,known,link,law,m)
                entry['reference_recomputed_interval']=ref_interval
                if not i and (law.b,law.c)==MAIN:
                    if s.e==64:
                        assert m['log2_ratio'][1]<rt['log2_ratio'][0]
                    if s.name.endswith('-24'):
                        assert m['log2_ratio'][0]>rt['log2_ratio'][1]
                add_certificate(s,entry,law,second,info)
                if info:
                    bound,alt=certificates.certificate(law,info)
                    entry['moment_lower']=number(bound,14,-1)
                    entry['moment_tilt']=alt
                    l,_=dot(change(law),cur)
                    entry['pointwise_lower']=number(F(l-law.itail,S),14,-1)
                    if control is not None:
                        prior,_=dot(change(law),control)
                        entry['earlier_pointwise_lower']=number(F(prior-law.itail,S),14,-1)
                elif not i:
                    # No other event row needs the mixture to settle the sign.
                    assert dot(change(law),cur)[0] > law.itail, (s.key,law.b,law.c)
                result.append(entry)
    assert matched == set(pairs)
    return result


def routing_checks():
    n = 0
    assert cat.reference.DEG==60
    assert [v[2]-2*v[1]+v[0] for v in ((0,F(1,4),1),(0,F(3,4),1))]==[F(1,2),F(-1,2)]
    for Q in range(6):
        for h in range(3):
            words = list(product(range(1<<h), repeat=Q))
            for b in range(h+1):
                for c in range(1,Q+2):
                    blocks = [u for u in words if all(
                        u[j]>>(h-b)==u[j-j%c]>>(h-b) for j in range(Q))]
                    exact = [[F(sum(u.count(0)==r for u in sample),len(sample)) for r in range(Q+1)]
                             for sample in (words,blocks)]
                    delta = [z-x for x,z in zip(*exact)]
                    w = [sum((k-r-1)*v for k,v in enumerate(delta) if k>=r+2)
                         for r in range(Q-1)]
                    certificates.route_test(Q,h,b,c,delta,exact)
                    assert sum(w)==pair_mass(Q,h,b,c)
                    assert all(x>=0 for x in w)
                    for C in product((0,1),repeat=Q+1):
                        assert sum(x*y for x,y in zip(C,delta))==sum(
                            x*(C[r]+C[r+2]-2*C[r+1]) for r,x in enumerate(w))
                    for length in range(2,Q+4):
                        trial = laws(Q,h,b,c,length)
                        for v,z,hint in zip(exact+[w],(trial.i,trial.g,trial.w),
                                             (trial.itail,trial.gtail,trial.wtail)):
                            assert all(a<=x*S<=u for (a,u),x in zip(z,v+[F(0)]*3))
                            assert sum(v[len(z):])*S<=hint
                    n += 1
    orig = cat.reference
    args = 1<<40,45,9,20
    trial = laws(*args,orig.DEG)
    for expected, got in zip(orig.laws(*args),(trial.i,trial.g,trial.w)):
        assert len(expected)==len(got)
        for x,(a,b) in zip(expected,got):
            assert max(abs(F(x)-F(v,S)) for v in (a,b)) < F(1,10**170)
    assert F(orig.pair_mass(*args))==pair_mass(*args)
    coarse = adaptive(12,3,3,5,210)
    assert coarse.scale>S and coarse.tail*10**210<=coarse.scale
    return n


def direct(targets,history,r):
    return F(sum(t <= frozenset().union(*w) for w in product(history,repeat=r) for t in targets),
             len(history)**r)


def selected(t,old):
    if t in old:
        return None
    need = t
    path=[]
    while need:
        pivot = min(need)
        i = next((i for i,h in enumerate(old) if pivot in h),None)
        if i is None:
            return None
        path.append((pivot,i))
        need = need-old[i]
    return path


def tiny_mixture(targets,accepted,total,end,rate,caps):
    """Sum over all ordered selected histories and all outsider gaps."""
    A=len(accepted)
    ans=[F(A,total)*(1-F(A-1,A)**r) for r in range(end+1)]
    for j in range(2,min(end,len(caps)-1)+1):
        count=0
        for t in targets:
            for w in product(accepted,repeat=j):
                path=selected(t,w)
                if not path or len(path)!=j:
                    continue
                count+=1
                allowed = [sum(h!=t and all(u not in h for u,i in path if i>=gap)
                               for h in accepted) for gap in range(j+1)]
                assert min(allowed)>=A*(1-j*rate)-1
                for r in range(j,end+1):
                    for inside in combinations(range(r),j):
                        ways=1
                        for k in range(r):
                            if k not in inside:
                                ways*=allowed[sum(i<k for i in inside)]
                        ans[r]+=F(ways,total*A**r)
        assert F(count,total*A**j)<=caps[j]
    assert ans==[direct(targets,accepted,r)/total for r in range(end+1)]
    return ans


def cost(t,I):
    if not I or t==1:
        return 0
    a,b=cat.pors.trees.split(t)
    x=[i for i in I if i<a]
    y=[i-a for i in I if i>=a]
    return int(not x or not y)+cost(a,x)+cost(b,y)


def scheme_checks():
    for t,k,m in [(4,2,1),(5,3,2),(6,2,3),(7,2,3)]:
        raw = [frozenset(v) for v in combinations(range(t),k)]
        acc = [v for v in raw if cost(t,v)<=m]
        A,rate,swap = pors_counts(t,k,m)
        assert A==len(acc)
        assert max(sum(j in x for x in acc) for j in range(t)) <= A*rate
        caps = assignment_caps(1,1,k,t)
        vals = tiny_mixture(acc,acc,len(raw),3,rate,caps)
        assert vals[2]*len(raw)>=2-F(1,A)+swap
        stop=pair_certificate(A,len(raw),rate,k,vals[2])
        assert all(vals[i+2]-2*vals[i+1]+vals[i]>0 for i in range(min(stop+1,2)))
        lower = assignment_floor(t,k,F(A,len(raw)),rate,4)
        assert all(y<=x*S for x,y in zip(vals,lower))
        assert cat.pors.trees.raw(t,k,4)==[direct(raw,raw,r)/len(raw) for r in range(4)]
        assert cat.pors.trees.bound(t,k,4)==[F(len(list(combinations(range(min(k*r,t)),k))),len(raw)) for r in range(4)]
        if t==4:
            assert [vals[2]-2*vals[1],vals[3]-2*vals[2]+vals[1]]==[F(-1,12),F(-1,24)]
    # Unequal final tree and identical tree special case.
    for sizes in ((2,2),(2,3)):
        f = [frozenset(enumerate(v)) for v in product(*(range(t) for t in sizes))]
        for r in range(4):
            from math import prod
            assert direct(f,f,r)/len(f)==prod(cat.forest.curve.coverage(t,1,r) for t in sizes)
    # Two bucket coordinates, unequal child depths and correlated pruning.
    p=cat.bucket.parameters.Params(2,1,3,1,5)
    words=list(product(range(p.D),range(p.t)))
    raw=[frozenset(enumerate(u)) for u in product(words,repeat=p.K)]
    acc=[v for v in raw if sum(cost(p.t,[i]) for _,(_,i) in v)<=p.budget]
    A,rate,swap=bp_counts(p)
    assert A==len(acc)
    caps=assignment_caps(p.K,p.D,p.k,p.t)
    vals=tiny_mixture(acc,acc,p.omega,3,rate,caps)
    assert vals[2]*p.omega>=2-F(1,A)+swap
    # For k=1 one-coordinate success on j hits has capacity min(j,t).
    test,bound=cat.bucket.curves.independent_curves(*p[:4],4)
    low=assignment_floor(p.t,p.k,F(A,p.omega),rate,4,p.K,p.D)
    for r in range(4):
        assert direct(raw,raw,r)/p.omega==test[r]
        assert low[r]<=S*vals[r]<=S*bound[r]
        cap=sum(min(w.count(0),p.t) for w in product(range(p.D),repeat=r))
        assert bound[r]==F(cap,p.t*p.D**r)**p.K
    # Validate activity inversion against individual bucket labels.
    q=F(p.D-1,p.D)**p.K
    active=cat.bucket.partial.active(vals,q)
    for r in range(3):
        n=sum(t<=frozenset().union(*w) and all(any(x[1][0]==y[1][0] and x[0]==y[0]
              for x in h for y in t) for h in w) for t in acc for w in product(acc,repeat=r))
        assert F(n,p.omega*A**r)==active[r]
    # Five-coordinate pair product, with genuinely varying costs.
    short=cat.chains.parameters.Child(0,3,1,0,0)
    totals=cat.chains.pairs.coordinate_pairs(short)
    passing=[v for v in product(range(3),repeat=5) if v.count(2)>=3]
    hits=sum(all(z==x or z==y for x,y,z in zip(a,b,t))
             for a,b,t in product(passing,repeat=3))
    exact=F(hits,3**5*len(passing)**2)
    assert cat.five_coordinates(short,7,totals)==exact
    assert cat.chains.pairs.pair_block(short,5,7,totals)==exact
    chain_test()
    guard_test()



def chain_test():
    # Tight and unrestricted two-opening block. A requirement at depth one
    # includes the corresponding depth-zero capability.
    child=cat.chains.parameters.Child(0,4,2,1,1)
    raw = [frozenset(((a,0),(b,0),(b,1))) for a,b in product(range(4),repeat=2) if a!=b]
    acc = [v for v in raw if len({a//2 for a,j in v})==1]
    caps=assignment_caps(1,1,2,4,child)
    bound=cat.chains.comparisons.bound_curve(child,3)
    for r in range(4):
        a = direct(acc,acc,r)/len(raw)
        u = direct(raw,raw,r)/len(raw)
        assert a==cat.chains.exact.block_curve(child,1,1,3)[r]
        assert u==cat.chains.comparisons.raw_curve(child,3)[r]
        # Use labelled copies and count all fixed-sum target depth choices.
        copies=list(range(2*r))
        virtual=sum(1 for x,y in product(copies,repeat=2) if x!=y and x%2)
        assert sum(comb(r,j)*x for j,x in enumerate(caps))==F(virtual,12)
        assert max(a,u)<=bound[r]==min(1,F(virtual,12))


def guard_test():
    from types import SimpleNamespace
    mod=cat.guards
    mod.exhaustive.check_local()
    mod.exhaustive.check_grant()
    for g in (mod.parameters.PLAIN,mod.parameters.Setting('bucket',1,2,1,2,(1,1),1)):
        values=mod.exhaustive.enumerate_graph(g,3)
        rows=cat.guard_curves(SimpleNamespace(obj=g),7)
        for label,row in zip(KINDS,rows):
            for v,(l,u) in zip(values[label],row):
                assert l<=S*v<=u


def arithmetic_checks():
    # Each ratio is piecewise linear-fractional. Include all edge intersections
    # with the denominator constraint as well as the box corners.
    for signs in product((-1,1),repeat=3):
        parts=[(sign*(j+1),4-j,2) for j,sign in enumerate(signs)]
        for m in (0,8,13,20):
            points=[]
            for fixed in product((0,2),repeat=3):
                d=20+sum(x*v for x,(v,u,c) in zip(fixed,parts))
                i=4+sum(x*u for x,(v,u,c) in zip(fixed,parts))
                points.append((d,i))
                for x,(v,u,c) in zip(fixed,parts):
                    step=F(m-i,u)
                    if 0<=step+x<=c:
                        points.append((d+step*v,m))
            low=min(F(y,x) for y,x in points if x>=m)
            high=max(F(y,max(x,m)) for y,x in points)
            assert fractional((20,4),parts,False,m)[0]==low
            assert fractional((20,4),parts,True,m)[0]==high
    for a,b in product(range(1,8),repeat=2):
        x=F(a,b)-1
        l,u=bits(x,False),bits(x,True)
        assert u-l<F(1,10**85)
        # Independently bracket multiples of the log on a binary grid.
        q=(l*1024)//1
        y=F(a,b)**1024
        assert F(2)**q<=y<=F(2)**(q+2)
        assert F(number(l,5,-1))<=l<=u<=F(number(u,5,1))
    for v in product(range(1,4),repeat=4):
        for budget in range(sum(v)):
            i,j=window(v,budget)
            assert (j-i,i,j)==min((b-a,a,b) for a in range(4) for b in range(a,4)
                                  if sum(v[:a])+sum(v[b+1:])<=budget)


def mixed_checks():
    """Propagate an incomplete curve and compare every share to actual weighted counts."""
    for t,k,m in ((8,2,4),(8,3,4)):
        obj=cat.Setting(PORS,'tiny',3,3,dict(t=t,k=k,m_max=m),'')
        raw=list(combinations(range(t),k))
        acc=[sum(1<<j for j in I) for I in raw if cost(t,I)<=m]
        unions={0:1}
        true=[]
        for r in range(8):
            n=sum(v*sum(h & x==h for h in acc) for x,v in unions.items())
            true.append(F(n,len(raw)*len(acc)**r))
            nxt=Counter()
            for x,v in unions.items():
                for h in acc:
                    nxt[x|h]+=v
            unions=nxt
        for known in ([],true[:3]):
            data=make_data(obj,known,list(map(box,cat.pors.trees.bound(t,k,8))))
            cur=data[0]
            second=curvature(cur,data)
            actual=[a-2*z+y for a,z,y in zip(true,true[1:],true[2:])]
            for values,enclosure in ((true,cur),(actual,second)):
                assert all(l<=S*v<=u for v,(l,u) in zip(values,enclosure))
            law=laws(5,3,1,2,8)
            stats=measures(law,cur,second,data)
            # Address masses by exhaustive routing, independent of visits.py.
            words=list(product(range(8),repeat=5))
            shared=[w for w in words if w[0]//4==w[1]//4 and w[2]//4==w[3]//4]
            counts=[Counter(w.count(0) for w in sample) for sample in (words,shared)]
            pi,pg=[[F(z[r],sum(z.values())) for r in range(6)] for z in counts]
            sigma=sum(x*y for x,y in zip(pi,true))
            grouped=sum(x*y for x,y in zip(pg,true))
            delta=grouped-sigma
            assert delta>0
            for key,value in (('sigma_i',sigma),('sigma_g',grouped),('change',delta)):
                a,z=stats[key]
                assert a<=S*value<=z
            a,z=stats['log2_ratio']
            assert a<=bits(delta/sigma,True) and bits(delta/sigma,False)<=z
            w=[sum((r+1-i)*(pg[i]-pi[i]) for i in range(r+1)) for r in range(4)]
            sh=[x*y/delta for x,y in zip(w,actual)]
            assert sum(sh)==1 and all(a<=v<=z for v,(a,z) in zip(sh,stats['shares']))
            assert stats['head'][0]<=1<=stats['head'][1]
            l,u=stats['band']
            assert sum(map(abs,sh[:l]+sh[u+1:]))<=F(1,10)


def run():
    import report
    exact_inputs.tests()
    n=routing_checks()
    scheme_checks()
    arithmetic_checks()
    mixed_checks()
    data=compute()
    blocks,record=report.claims(data,n,certificates.tests(),sys.modules[__name__])
    return record,data,blocks


def main():
    import report
    args=sys.argv[1:]
    if args not in ([],['--json'],['--verify']):
        raise SystemExit('Use no option, --json, or --verify.')
    record,summary,blocks=run()
    if args!=['--verify']:
        if args:
            print('[')
            for j,item in enumerate(summary):
                print('  '+json.dumps(item,ensure_ascii=False)+(',' if j+1<len(summary) else ''))
            print(']')
        else:
            sys.stdout.buffer.write(record.encode('utf8'))
        return 0
    errors=[]
    for label,text in [('selfcheck.out',record)]:
        path=HERE/label
        if not path.is_file():
            errors.append(label+' missing')
            continue
        saved=path.read_bytes()
        target=text.encode('utf8')
        if saved!=target:
            pos=next((i for i,(a,b) in enumerate(zip(saved,target)) if a!=b),min(len(saved),len(target)))
            start=max(0,pos-24)
            errors.append(f"{label} differs at byte {pos}, saved {saved[start:pos+52]!r}, run {target[start:pos+52]!r}")
    try:
        errors.extend(report.page_errors(HERE,blocks))
    except (OSError,UnicodeError) as exc:
        errors.append(str(exc))
    if errors:
        print('\n'.join(errors))
        return 1
    print('OK. The record and the page match the run.')
    return 0


if __name__=='__main__':
    sys.exit(main())
