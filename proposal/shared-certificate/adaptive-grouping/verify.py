"""CHECKED: exact reduced games and deterministic regeneration. See RUNS.md."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod
from time import perf_counter
import hashlib
import G


def encl(x, v):
    assert F(x.l) <= v <= F(x.u), (x.l,v,x.u)


def frac_iv(v):
    return G.I(v.numerator)/v.denominator


def hist_policy(q,p,s,c,rule,m=1,target=0):
    """Enumerate uniform prefix and individual suffix outcomes, no PGF formulas."""
    @lru_cache(None)
    def go(left):
        if not left:
            return (F(1),)
        pm = [F(0)]*(left+1)
        for prefix in range(p):
            j = min(left,c if rule=='fair' or prefix<m else 1)
            rest = go(left-j)
            for suffixes in product(range(s),repeat=j):
                r = sum(prefix==target and suf==0 for suf in suffixes)
                for i,w in enumerate(rest):
                    pm[i+r] += w/(p*s**j)
        assert sum(pm)==1
        return tuple(pm)
    return go(q)


def fixed_checks():
    q,p,s,c,m = 5,3,2,3,2
    fair = hist_policy(q,p,s,c,'fair')
    high = hist_policy(q,p,s,c,'hot',m,0)
    low = hist_policy(q,p,s,c,'hot',m,m)
    single = hist_policy(q,p,s,c,'hot',1,0)
    free = [F(0)]*(q+1)
    for seq in product(range(s),repeat=q):
        free[seq.count(0)] += F(1,s**q)
    for j in range(q+1):  # q+1 distinct nodes determine the entire PGF
        z = F(j,8)
        x = frac_iv(z)
        def ev(hist):
            return sum(v*z**r for r,v in enumerate(hist))
        encl(G.fair_G(x,q,p,s,c),ev(fair))
        for hot,mp,pm in [(True,m,high),(False,m,low),(True,1,single)]:
            encl(G.renewal_G(x,q,p,s,c,mp,hot),ev(pm))
            assert G.renewal_direct(z,q,p,s,c,mp,hot) == ev(pm)
        t = G.target_factor(x,s)
        encl(t**q,ev(free))
        encl(G.ONE-(G.ONE-t**q)/p,(p-1+ev(free))/p)
    # Reference the large-q evaluator against the *finite* rational recurrence.
    for hot in (False,True):
        q,p,c,s,m = 4096,4,2,3,1
        z = F(3,8)
        direct = G.renewal_direct(z,q,p,s,c,m,hot)
        encl(G.renewal_G(frac_iv(z),q,p,s,c,m,hot),direct)
    print('CHECKED fair, fixed hot/cold, known, free and conditional-free PGFs; finite renewal vs tilted evaluator')


def source_check(rows):
    src = G.ROOT.parent
    count = 0
    for line in (src/'REPORT.md').read_text(encoding='utf-8').splitlines():
        col = line.strip('|').split(' | ')
        if len(col)!=7 or '–' not in col[-1] or not col[0].strip().replace(',','').isdigit():
            continue
        c = int(col[0].strip().replace(',',''))
        if c not in G.OLD:
            continue
        for b,gold in zip((9,18,27),col[1:4]):
            v = G.fair_bits(G.Q,1<<b,1<<(45-b),c,13,10)
            assert f'{v.l:.8f}'==gold.strip()==f'{v.u:.8f}'
        for model,cell in zip(('prefix','full','known'),col[4:]):
            l,u = map(G.D,cell.strip().split('–'))
            lo,hi,_ = rows['draft',model,c]
            assert l<lo.l and hi.u<u
        count += 1
    assert count==5
    for line in (src/'security.log').read_text(encoding='utf-8').splitlines():
        if line.startswith('CHECKED fair g='):
            cs,items = line.split(': ')
            c = int(cs.split('=')[1])
            for b,txt in zip((9,18,27),items.split(' / ')):
                v = G.fair_bits(G.Q,1<<b,1<<(45-b),c,13,10)
                assert f'{v.l:.11f}'==txt==f'{v.u:.11f}'
    print('CHECKED supplied table directly: all printed fair digits, adaptive containment, 11-place fair log')


def positive_sum(s,a,k):
    # No inclusion-exclusion here. Successive binomial mass ratios decrease.
    q = G.Q
    pm = (G.ONE-G.ONE/s)**q
    alpha = G.ONE-G.ONE/(1<<a)
    risk = G.I(0)
    for r in range(1,2000):
        pm = pm*(q-r+1)/(r*(s-1))
        risk += pm*(G.ONE-alpha**r)**k
        if 2*(q-r)<(r+1)*(s-1) and pm.u<G.D('1e-150'):
            return risk+G.I(0,pm.u)
    raise ArithmeticError('tail bound not reached')


def production_checks():
    for H,a,k,_ in G.DESIGNS.values():
        s = 1<<(H-9)
        for bins in (s,s*G.P):
            v,w = positive_sum(bins,a,k),G.plain(G.Q,bins,a,k)
            assert max(v.l,w.l)<=min(v.u,w.u)
            b = G.bits(v)
            assert b.u-b.l<G.D('1e-100')
        for c in G.CAPS[1:]:
            pref,full,_,(U,vertex,d1,d2,theta) = G.fresh(G.Q,G.P,s,c,a,k)
            args = G.P,s,G.Q,U,vertex,d1,d2
            for got,ref in [(G.sigma(lambda z:G.prefix_Gstar(z,*args),a,k),pref),
                            (G.sigma(lambda z:G.full_Gstar(z,*args,theta),a,k),full)]:
                assert max(got.l,ref.l)<=min(got.u,ref.u)
                b = G.bits(got)
                assert b.u-b.l<G.D('1e-90')
    print('CHECKED positive binomial sums (both designs, two address spaces); both PGF ceilings at every production cap')


def greedy_check():
    q,c = 7,3
    for seq in product(range(2),repeat=q):
        def maximum(n,left):
            if left==0:
                return 0
            return max(j*seq[n]+maximum(n+1,left-j) for j in range(1,min(c,left)+1))
        total = left = 0
        for pref in seq:
            j = min(q-left,c if pref else 1)
            total += j*pref
            left += j
        assert total == maximum(0,q)
    print('CHECKED greedy known-prefix domination on all 128 starter paths, all allocations')


def toy():
    """Exact Bellman optima. Enumerate symmetry classes of all observations."""
    q,p,s,c,a,k = 5,2,64,2,8,3
    T = 1<<a
    gg = lambda n: (1-F(T-1,T)**n)**k
    def hh(n):
        return sum(F(comb(n,j)*(s-1)**(n-j),s**n)*gg(j) for j in range(n+1))
    assert all(hh(n+2)+hh(n)>=2*hh(n+1) for n in range(q-1))
    def update(state,i,new):
        return state[:i]+(new,)+state[i+1:]
    @lru_cache(None)
    def sizes(y,last,run):
        if sum(y)==q:
            return sum(hh(n) for n in y)/p
        def go(i,n):
            return sizes(update(y,i,y[i]+1),i,n)
        best = sum(go(i,1) for i in range(p))/p
        return max(best,go(last,run+1)) if run<c and last>=0 else best
    prefopt = sizes((0,)*p,-1,0)
    def full_game(marks):
        # An address stores its reuse count, or the distinct marks/tree.
        # Relabeling suffixes, marks and trees leaves each transition unchanged.
        @lru_cache(None)
        def jump(h):
            if not marks:
                return ((h+1,F(1)),)
            out = {}
            for inc in product((0,1),repeat=k):
                v = tuple(sorted(n+i for n,i in zip(h,inc)))
                w = prod(F(T-n if i else n,T) for n,i in zip(h,inc))
                if w:
                    out[v] = out.get(v,0)+w
            return tuple(out.items())
        @lru_cache(None)
        def val(state,left,last,run):
            if left==0:
                reward = sum((F(prod(h),T**k) if marks else gg(h))
                             for row in state for h in row)
                return reward/(p*s)
            def take(i,n):
                row = state[i]
                empty = (0,)*k if marks else 0
                res = F(0)
                for h,num in [(h,row.count(h)) for h in set(row)]+[(empty,s-len(row))]:
                    old = list(row)
                    if h != empty:
                        old.remove(h)
                    for v,w in jump(h):
                        new = tuple(sorted(old+[v]))
                        res += num*w/s*val(update(state,i,new),left-1,i,n)
                return res
            best = sum(take(i,1) for i in range(p))/p
            return max(best,take(last,run+1)) if run<c and last>=0 else best
        return val(((),)*p,q,-1,0)
    fullopt = full_game(False)
    markedopt = full_game(True)
    # Same envelopes as production. For this tiny game use EXACT simultaneous
    # prefix-failure probability, not a Chernoff estimate for a huge lifetime.
    en,ed = 3,4
    bad = 0
    for seq in product(range(p),repeat=q):
        if any(any(abs(p*seq[:n].count(i)-n)*ed>n*en for i in range(p))
               for n in range(G.ceildiv(q,c),q+1)):
            bad += 1
    d1,d2 = F(bad,p**q),F(0)
    assert d1==F(1,4)
    geom = list(G.geometry(q,p,c,en,ed))
    def score(m,l,h):
        return ((p-m)*hh(l)+m*hh(h))/p
    vtx = max(geom,key=lambda v:score(*v))
    pr = (1-d1)*score(*vtx)+d1*hh(q)
    def poly(n):
        return sum(v*F(n,s)**j for j,v in enumerate(G.stir(k)))
    mm = max(((p-m)*poly(l)+m*poly(h))/p for m,l,h in geom)
    fu = (frac_iv(mm+d1*poly(q))+G.correction(q,p,s,c,k,q))/T**k
    theta = (fu-frac_iv(pr))/frac_iv(hh(q)-pr)
    assert 0 < theta.l <= theta.u < 1
    def gs(z):
        return G.prefix_Gstar(z,p,s,q,q,vtx,frac_iv(d1),frac_iv(d2))
    def fs(z):
        return G.full_Gstar(z,p,s,q,q,vtx,frac_iv(d1),frac_iv(d2),theta)
    ep,ef = G.sigma(gs,a,k),G.sigma(fs,a,k)
    encl(ep,pr)
    assert ef.l <= fu.u and fu.l <= ef.u
    assert prefopt <= F(ep.l) and max(fullopt,markedopt) <= F(ef.l)
    # Independent PMF of each stress mixture; binomial masses are exact.
    def pm(n,r):
        return F(comb(n,r)*(s-1)**(n-r),s**n) if r<=n else 0
    m,l,h = vtx
    for j in range(q+1):
        z = F(j,8)
        bp = sum(z**r*((1-d1)*((p-m)*pm(l,r)+m*pm(h,r))/p+d1*pm(q,r))
                 for r in range(q+1))
        encl(gs(frac_iv(z)),bp)
        bq = sum(z**r*pm(q,r) for r in range(q+1))
        v = fs(frac_iv(z)); w = (G.ONE-theta)*frac_iv(bp)+theta*frac_iv(bq)
        assert max(v.l,w.l) <= min(v.u,w.u)
    assert hh(q)/p == max((hh(n)+hh(q-n))/p for n in range(q+1))
    print('CHECKED reduced optimal games: prefix, full/count, full/actual marks; both strict PGF ceilings, free optimum')


def mark_bias():
    # Conditional R=2 selects two distinct first-tree marks (P=2,S=1,k=1).
    mass = covered = 0
    for first,second,thirdpref,tgt,mark in product(range(2),repeat=5):
        active = [first,second] if tgt==0 else []
        third = thirdpref if first!=second else 0
        if third==tgt:
            active.append(0)  # arbitrary: never in the R=2 selected pair
        if len(active)==2:
            mass += 1
            covered += int(mark in active)
    assert F(covered,mass) == 1 > 1-F(1,2)**2
    print('CHECKED full-feedback conditional counterexample: 1 > 3/4')


def main():
    start = perf_counter()
    assert __debug__, 'run without -O'
    G.regression()
    fixed_checks()
    greedy_check()
    toy()
    mark_bias()
    rows = G.all_rows()
    source_check(rows)
    production_checks()
    for name,data in G.emit(rows).items():
        assert (G.ROOT/name).read_bytes()==data,name+' differs'
        print('CHECKED byte-identical',name,hashlib.sha256(data).hexdigest())
    print('CHECKED',len(rows),'rows; 21 inherited adaptive interval checks; all cap boundaries decided')
    print(f'CHECKED wall {perf_counter()-start:.3f} s')


if __name__=='__main__':
    main()
