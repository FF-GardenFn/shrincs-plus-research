"""Finite-budget FORS coverage in the independent private-trial model.

PROVED: formulas and interval arithmetic are justified in REPORT.md.
Run from the repository root with python3 -B proposal/shared-certificate/adaptive-grouping/G.py regression.
"""
from decimal import (Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING,
                     ROUND_HALF_EVEN, getcontext)
from math import comb, factorial, isqrt
from functools import lru_cache
from pathlib import Path
import sys


PREC = 176
getcontext().prec = PREC
DOWN = Context(prec=PREC, rounding=ROUND_FLOOR)
UP = Context(prec=PREC, rounding=ROUND_CEILING)
NEAR = Context(prec=PREC, rounding=ROUND_HALF_EVEN)


class I:
    """Closed real interval; finite endpoints, no binary floats."""
    __slots__ = ('l', 'u')

    def __init__(self, l, u=None):
        self.l = D(l)
        self.u = self.l if u is None else D(u)
        assert self.l <= self.u

    def __add__(self, other):
        b = iv(other)
        return I(DOWN.add(self.l, b.l), UP.add(self.u, b.u))

    __radd__ = __add__

    def __neg__(self):
        return I(self.u.copy_negate(), self.l.copy_negate())

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = iv(other)
        if self.l >= 0 and b.l >= 0:
            return I(DOWN.multiply(self.l, b.l), UP.multiply(self.u, b.u))
        p = [(x,y) for x in (self.l,self.u) for y in (b.l,b.u)]
        return I(min(DOWN.multiply(x,y) for x,y in p),
                 max(UP.multiply(x,y) for x,y in p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = iv(other)
        assert b.l > 0
        return self * I(DOWN.divide(1,b.u), UP.divide(1,b.l))

    def __pow__(self, n):
        assert isinstance(n,int) and n >= 0 and self.l >= 0
        x, y, a, b = self.l, self.u, D(1), D(1)
        while n:
            if n & 1:
                a, b = DOWN.multiply(a,x), UP.multiply(b,y)
            n >>= 1
            if n:
                x, y = DOWN.multiply(x,x), UP.multiply(y,y)
        return I(a,b)

    def ln(self):
        assert self.l > 0
        return I(NEAR.next_minus(NEAR.ln(self.l)),
                 NEAR.next_plus(NEAR.ln(self.u)))

    def sqrt(self):
        assert self.l >= 0
        return I(max(D(0),NEAR.next_minus(NEAR.sqrt(self.l))),
                 NEAR.next_plus(NEAR.sqrt(self.u)))

    def mid(self):
        return (self.l+self.u)/2


def iv(x):
    return x if isinstance(x,I) else I(x)


ONE = I(1)
LN2 = I(2).ln()
Q = 1 << 40
P = 512
CAPS = (*range(1,21),100,1000)
DESIGNS = {'draft': (45,13,10,0), 'mixed': (42,14,9,11)}


def bits(prob):
    return -prob.ln()/LN2


def sigma(G, a, k):
    alpha = ONE-ONE/(1 << a)
    return sum(((-1)**j * comb(k,j) * G(alpha**j) for j in range(k+1)), I(0))


def fair_G(z, q, p, s, c):
    n,r = divmod(q,c)
    t = ONE-(ONE-z)/s
    return (ONE-(ONE-t**c)/p)**n * (ONE-(ONE-t**r)/p)


def fair_bits(q,p,s,c,a,k):
    return bits(sigma(lambda z: fair_G(z,q,p,s,c),a,k))


def target_factor(z, s):
    return ONE-(ONE-z)/s


@lru_cache(None)
def plain(n,s,a,k):
    return sigma(lambda z: target_factor(z,s)**n,a,k)


def renewal_direct(z, q, p, s, c, m, hot):
    """PROVED: reference O(q) recurrence, including partial terminal groups."""
    t = 1+(z-1)/s
    short = 1 if hot else 1+(t-1)/(p-m)
    def long(j):
        return 1+(t**j-1)/m if hot else 1
    f = [z*0+1]
    for n in range(1,q+1):
        j = min(n,c)
        f.append(((p-m)*short*f[n-1]+m*long(j)*f[n-j])/p)
    return f[-1]


def renewal_G(z, q, p, s, c, m, hot):
    """PROVED: PGF given the target class for the paid, fixed-hot-set policy.
    Interval Perron/stationary evaluation with a finite-q mixing remainder.
    """
    if z.l == z.u == 1:
        return ONE
    assert 0 < m < p
    if c == 1:
        return target_factor(z,p*s)**q
    if q <= 4*c+30:
        return renewal_direct(z,q,p,s,c,m,hot)
    t = target_factor(z,s)
    h = I(m)/p
    A = ONE if hot else ONE-(ONE-t)/(p-m)
    B = ONE-(ONE-t**c)/m if hot else ONE
    d, e = (ONE-h)*A, h*B
    # A numerical root proposal only; the residual interval certifies it.
    x = D(1)
    for repeat in range(12):
        dx, ex = d.mid()/x, e.mid()/x**c
        step = (dx+ex-1)*x/(dx+c*ex)
        if abs(step) < D('1e-165'):
            break
        x += step
    assert 0 < x <= 1
    res = d/x + e/(I(x)**c) - ONE
    rad = (I(max(abs(res.l),abs(res.u)))/d).u  # |H'| >= d on (0,1]
    rho = I(DOWN.subtract(x,rad), min(D(1),UP.add(x,rad)))
    u, v = d/rho, e/(rho**c)
    # One common all-short block resets any two residual chains.
    blocks = q//c
    assert ((u**c)*blocks).l > 600 and B.l > D('.5')
    # K(d)=rho^d B_(c-d)/B_c. Stationary numerator 1+v*sum_{d=1}^{c-1} K(d).
    def sumpow(y):
        if y.l <= 1 <= y.u:
            return sum((y**j for j in range(1,c)),I(0))
        if y.l > 1:
            return (y**c-y)/(y-1)
        return (y-y**c)/(ONE-y)
    if hot:
        sk = ((m-1)*sumpow(rho) + t**c*sumpow(rho/t))/(m*B)
    else:
        sk = sumpow(rho)
    stat = (ONE+v*sk)/(ONE+(c-1)*v)
    # Range of K lies in [0,2]. 2 exp(-600) < 10^-250.
    return rho**q * (stat + I('-1e-250','1e-250'))


def hot_risk(q,p,s,c,m,a,k,known=False):
    if c == 1 or m == 0 or m == p:
        return sigma(lambda z: fair_G(z,q,p,s,(c if m==p else 1)),a,k)
    high = sigma(lambda z: renewal_G(z,q,p,s,c,m,True),a,k)
    if known:
        assert m == 1
        return high
    low = sigma(lambda z: renewal_G(z,q,p,s,c,m,False),a,k)
    return (m*high+(p-m)*low)/p


@lru_cache(None)
def stir(k):
    a = [1]
    for n in range(k):
        a = [0]+[a[j-1]+(j*a[j] if j<len(a) else 0) for j in range(1,len(a)+1)]
    return tuple(a)


def moment(x,k):
    out = I(0)
    for coeff in reversed(stir(k)):
        out = out*x+coeff
    return out


def isqrt_up(n):
    a = isqrt(n)
    return a + (a*a<n)


def ceildiv(n,d):
    return -(-n//d)


def geometry(q,p,c,en,ed):
    """Integer ceilings over all vertices of the ratio polytope."""
    A,B = c*(ed+en), ed-en
    for m in range(p+1):
        den = p*B+m*(A-B)
        yield m,ceildiv(q*B,den),min(q,ceildiv(q*A,den))


def count_cap(q,p,c):
    n = q*p//(p+c-1)
    # h >= mu+sqrt(500*mu)+250. ceil arithmetic only.
    h = ceildiv(n+isqrt_up(500*n*p),p)+250
    return min(q,max(c*h,q-n+h))


def correction(q,p,s,c,k,U):
    """Martingale covariance bound in units of the k-th occupancy moment."""
    x = I(U)/s
    terms = I(0)
    for j in range(2,k):
        change = sum((stir(k)[l]*factorial(l)*(x**(l-j))/factorial(l-j)
                      for l in range(j+1,k+1)),I(0))
        terms += change*((x**j)/(s*factorial(j))).sqrt()
    scale = (I(q)/(p*U)).sqrt()
    scale = I(min(D('.5'),scale.l),min(D('.5'),scale.u))
    return terms*scale


def upper_poly(n,s,k):
    return moment(I(n)/s,k)


def risk_vertex(z,p,s,m,lo,hi):
    t = target_factor(z,s)
    return ((p-m)*t**lo + m*t**hi)/p


def prefix_Gstar(z,p,s,q,U,vertex,d1,d2):
    m,lo,hi = vertex
    t = target_factor(z,s)
    return ((ONE-d1-d2)*risk_vertex(z,p,s,m,lo,hi)+d1*t**U+d2*t**q)


def full_Gstar(z,p,s,q,U,vertex,d1,d2,theta):
    return ((ONE-theta)*prefix_Gstar(z,p,s,q,U,vertex,d1,d2)
            + theta*target_factor(z,s)**q)


@lru_cache(None)
def fresh(q,p,s,c,a,k):
    """PROVED bounds for both fresh paid models; CHECKED evaluation.
    Returns prefix risk ceiling, full risk ceiling, achievable risk, metadata.
    """
    assert (q,p)==(Q,P) and 2 <= c <= 1000
    unit = (1<<a)**k
    en, ed = isqrt_up(c*10**12), 6*10**9
    U = count_cap(q,p,c)
    d1, d2 = ONE/(1<<32), ONE/(1<<350)
    # The two exact powers of 2 exceed the proved tail bounds (REPORT).
    grid = []
    for m,lo,hi in geometry(q,p,c,en,ed):
        M = ((p-m)*upper_poly(lo,s,k)+m*upper_poly(hi,s,k))/p
        grid.append((M,m,lo,hi))
    grid.sort(key=lambda v: v[0].u,reverse=True)
    mmax = I(max(v[0].l for v in grid),grid[0][0].u)
    win, vertex = None,None
    for M,m,lo,hi in grid:
        if win is not None and M.u < (win*unit).l:
            break
        H = ((p-m)*plain(lo,s,a,k)+m*plain(hi,s,a,k))/p
        if win is None or H.l > win.u:
            win, vertex = H,(m,lo,hi)
        elif H.u >= win.l:
            assert (m,lo,hi) == vertex, 'uncertified vertex ordering'
    hU, hQ = plain(U,s,a,k),plain(q,s,a,k)
    assert win.u <= hU.l and hU.u < hQ.l
    pref = (ONE-d1-d2)*win+d1*hU+d2*hQ
    delta = correction(q,p,s,c,k,U)
    full = (mmax+d1*upper_poly(U,s,k)+delta)/unit + d2
    theta = (full-pref)/(hQ-pref)
    assert 0 <= theta.l <= theta.u <= 1
    m = vertex[0]
    attained = hot_risk(q,p,s,c,m,a,k)
    assert attained.u <= pref.l <= pref.u <= full.l
    return pref,full,attained,(U,vertex,d1,d2,theta)


def regression():
    gold = {2: ('130.23771822','130.23771759','130.23739441'),
            5: ('130.23771822','130.23771569','130.23642322'),
            20: ('130.23771820','130.23770621','130.23157338'),
            100: ('130.23771810','130.23765561','130.20587659'),
            1000: ('130.23771699','130.23708642','129.93448325')}
    def check(x,expected):
        assert f'{x.l:.8f}' == expected == f'{x.u:.8f}', (x.l,x.u,expected)
        return expected
    print('CHECKED independent', check(fair_bits(Q,1,1<<45,1,13,10),'130.23771822'))
    for c,row in gold.items():
        print('CHECKED fair', c, *(check(fair_bits(Q,1<<b,1<<(45-b),c,13,10),v)
                                   for b,v in zip((9,18,27),row)))


MODELS = ('fair','prefix','full','known','free','free-known')
OLD = {
    2: (('129.91','129.92'),('129.84','129.92'),('127.71','127.72')),
    5: (('128.45','128.47'),('128.30','128.47'),('123.84','123.86')),
    6: (('128.01','128.03'),('127.84','128.03'),('122.99','123.00')),
    7: (('127.60','127.62'),('127.41','127.62'),('122.24','122.26')),
    20: (('123.85','123.88'),('123.51','123.88'),('116.52','116.53')),
    100: (('114.58','114.67'),('114.05','114.67'),('105.65','105.67')),
    1000: (('100.58','100.73'),('99.83','100.73'),('91.70','91.73'))}
ROOT = Path(__file__).resolve().parent


def all_rows():
    rows = {}
    for name,(h,a,k,f) in DESIGNS.items():
        s = 1<<(h-9)
        free = bits(plain(Q,s,a,k))
        for c in CAPS:
            fair = fair_bits(Q,P,s,c,a,k)
            def put(model,lo,hi,m='-'):
                rows[name,model,c] = (lo,hi,m)
            put('fair',fair,fair)
            put('free',free+9,free+9,1)
            put('free-known',free,free,1)
            if c==1:
                for model in ('prefix','full','known'):
                    put(model,fair,fair)
            else:
                pstar,fstar,hot,meta = fresh(Q,P,s,c,a,k)
                hi = bits(hot)
                put('prefix',bits(pstar),hi,meta[1][0])
                put('full',bits(fstar),hi,meta[1][0])
                known = bits(hot_risk(Q,P,s,c,1,a,k,True))
                put('known',known,known,1)
    for c,old in OLD.items():
        for model,(l,u) in zip(('prefix','full','known'),old):
            lo,hi,_ = rows['draft',model,c]
            assert D(l) < lo.l <= hi.u < D(u), (model,c,l,u)
    return rows


def fmt(x,digits,up):
    quantum = D('1e-'+str(digits))
    rounding = ROUND_CEILING if up else ROUND_FLOOR
    l = x.l.quantize(quantum,rounding=rounding)
    u = x.u.quantize(quantum,rounding=rounding)
    assert l == u and x.u-x.l < D('1e-90'), 'inadequate arithmetic precision'
    return format(l,'f')


def format_cell(lo,hi,prec):
    if lo is hi or (lo.l==hi.l and lo.u==hi.u):
        assert format(lo.l,f'.{prec}f') == format(lo.u,f'.{prec}f')
        return format(lo.l,f'.{prec}f')
    return fmt(lo,prec,False)+'–'+fmt(hi,prec,True)


def threshold(rows,name,model,threshold,f):
    def passes(x,y):
        if (x+f).l >= threshold.u:
            return True
        if (y+f).u < threshold.l:
            return False
        raise ArithmeticError('undecided threshold')
    h,a,k,_ = DESIGNS[name]
    if model=='fair':
        def ok(c):
            b = fair_bits(Q,P,1<<(h-9),c,a,k)
            return passes(b,b)
        if not ok(1):
            return 0
        l,r = 1,Q
        while l<r:
            m = (l+r+1)//2
            if ok(m):
                l = m
            else:
                r = m-1
        assert ok(l) and (l==Q or not ok(l+1))
        return l
    for c in range(1,21):
        v,w,_ = rows[name,model,c]
        if not passes(v,w):
            return c-1
    raise ArithmeticError('extend the cap search')


def emit(rows):
    header = ('model design cap raw_bits_lo raw_bits_hi filter_bits '
              'total_bits_lo total_bits_hi endpoint_error_bits attained_hot_prefixes status')
    table = [header.replace(' ','\t')]
    for name,(_,_,_,f) in DESIGNS.items():
        for model in MODELS:
            for c in CAPS:
                lo,hi,m = rows[name,model,c]
                status = ('CHECKED endpoints of PROVED optimum enclosure'
                          if model in ('prefix','full') and c>1 else
                          'CHECKED evaluation of PROVED exact optimum')
                table.append('\t'.join(map(str,(model,name,c,fmt(lo,80,False),fmt(hi,80,True),
                    f,fmt(lo+f,80,False),fmt(hi+f,80,True),'1e-80',m,status))))
    tables = []
    for name,shift,unit in [('draft',0,'draft raw = total'),('mixed',0,'mixed raw'),
                            ('mixed',11,'mixed total, including the 11-bit filter')]:
        tables.extend([f'**CHECKED — {unit}.** Fair and known entries are rounded to nearest; '
                       'two-ended entries round outward. Units: bits.','',
                       '| Cap | Fair | Prefix only, fresh | Full feedback, fresh | Known prefix |',
                       '|---:|---:|---:|---:|---:|'])
        for c in CAPS:
            items = []
            for model in MODELS[:4]:
                l,u,_ = rows[name,model,c]
                digits = 9 if model=='fair' else 5
                items.append(format_cell(l+shift,u+shift,digits))
            tables.append('| '+' | '.join([f'{c:,}']+items)+' |')
        tables.append('')
    tables.extend(['**CHECKED — free prefix retries, every listed cap (including 1).**','',
                   '| Target | Draft | Mixed raw | Mixed with filter |','|---|---:|---:|---:|'])
    for model,caption in (('free','Fresh uniform'),('free-known','Known prefix')):
        vals = [rows[d,model,1][0]+f for d,f in [('draft',0),('mixed',0),('mixed',11)]]
        tables.append('| '+caption+' | '+' | '.join(format_cell(v,v,9) for v in vals)+' |')
    limits = ['| Host | Draft ≥128 | Mixed raw ≥128 | Mixed +11 ≥128 | Draft loss ≤0.1 | Mixed loss ≤0.1 |',
              '|---|---:|---:|---:|---:|---:|']
    adjacent = ['| Fair design | Threshold | Last passing cap | Total bits there | Total bits at cap + 1 |',
                '|---|---|---:|---:|---:|']
    for model in MODELS:
        def bound(d,rule,add):
            base = rows[d,'fair',1][0]
            target = I(128) if rule=='128' else base+add-I('.1')
            v = threshold(rows,d,model,target,add)
            if model=='fair' and v:
                h,a,k,_ = DESIGNS[d]
                ends = [fair_bits(Q,P,1<<(h-9),i,a,k)+add for i in (v,v+1)]
                assert ends[0].l>=target.u and ends[1].u<target.l
                numbers = ' | '.join(format_cell(x,x,14) for x in ends)
                label = '128 bits' if rule=='128' else 'ungrouped − 0.1'
                adjacent.append(f'| {d} | {label} | {v:,} | '+numbers+' |')
            return f'{v:,}' if v else 'none'
        limits.append('| '+model+' | '+' | '.join([bound('draft','128',0),
                   bound('mixed','128',0),bound('mixed','128',11),
                   bound('draft','loss',0),bound('mixed','loss',11)])+' |')
    legacy = ['| Cap | Prefix only: old → new | Full: old → new | Known: old → new |',
              '|---:|---|---|---|']
    for c,columns in OLD.items():
        cells = []
        for model,(l,u) in zip(('prefix','full','known'),columns):
            lo,hi,_ = rows['draft',model,c]
            cells.append(f'{l}–{u} → '+format_cell(lo,hi,5))
        legacy.append('| '+str(c)+' | '+' | '.join(cells)+' |')
    template = (ROOT/'report.in.md').read_text(encoding='utf-8')
    for marker,body in [('@@GRID@@',tables),('@@LIMITS@@',limits),('@@OLD@@',legacy),
                        ('@@ADJACENT@@',adjacent)]:
        assert template.count(marker)==1
        template = template.replace(marker,'\n'.join(body))
    return {'results.tsv': ('\n'.join(table)+'\n').encode(), 'REPORT.md': template.encode()}


if __name__ == '__main__':
    from time import perf_counter
    start = perf_counter()
    if sys.argv[1:] == ['regression']:
        regression()
    elif sys.argv[1:] == ['build']:
        regression()
        for dest,data in emit(all_rows()).items():
            (ROOT/dest).write_bytes(data)
            print('CHECKED wrote',dest,len(data),'bytes')
    else:
        raise SystemExit('Usage: python3 -B proposal/shared-certificate/adaptive-grouping/G.py {regression|build}')
    print(f'CHECKED wall {perf_counter()-start:.3f} s')
