"""Certified routing intervals. All endpoints here are integers or fractions."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from baseline import DRAFT, LENGTH, TAIL
from partial import active

SCALE = 10**190


def ceil(x):
    return -(-x.numerator // x.denominator)


def floor(x):
    return x.numerator // x.denominator


def fixed_law(N, h, b, size, length, unit):
    """Outward coefficient bounds by repeated squaring, truncated at length."""
    def one(n):
        z = 2**(h-b)
        den = 2**b*z**n
        nums = [comb(n,i)*(z-1)**(n-i) for i in range(n+1)]
        nums[0] += (2**b-1)*z**n
        assert sum(nums) == den
        return ([x*unit//den for x in nums], [-(-x*unit//den) for x in nums])
    def product(left, right):
        def conv(a, b, upper):
            result = [0]*min(length, len(a)+len(b)-1)
            for i, x in enumerate(a):
                for j, y in enumerate(b[:length-i]):
                    result[i+j] += x*y
            return [(x+upper)//unit for x in result]
        return conv(left[0], right[0], 0), conv(left[1], right[1], unit-1)
    n, rem = divmod(N, size)
    acc, base = one(rem), one(size)
    while n:
        if n%2:
            acc = product(acc, base)
        n //= 2
        if n:
            base = product(base, base)
    return acc


@lru_cache(None)
def certified_laws():
    N, h, b, size = DRAFT
    return tuple(fixed_law(N, h, bits, size, LENGTH, SCALE) for bits in (0,b))


def boxes(p, known, upper, extra=None):
    """Intervals for masses of successful experiments with every visit active."""
    q = F(p.D-1, p.D)**p.K
    fixed = active(known,q)
    limits = active(upper,q)
    out = [(x,x) for x in fixed]
    for j in range(len(fixed),len(upper)):
        a, b = (1-q)*out[-1][0], limits[j]
        if extra and j in extra:
            l, u = extra[j]
            a, b = max(a,l), min(b,u)
        out.append((a,b))
    assert all(0 <= x <= y <= z for (x,y),z in zip(out,limits))
    return q, out


def visit_boxes(q, bounds, length=7):
    powers = [q**r for r in range(length)]
    return [tuple(sum(comb(r,j)*powers[r-j]*bounds[j][i] for j in range(r+1))
                  for i in (0,1)) for r in range(length)]


def difference_boxes(q, bounds, length=5):
    """Keep a single coefficient for each unknown mass in the difference."""
    result = []
    for r in range(length):
        lo = hi = 0
        for j, (a,b) in enumerate(bounds[:r+3]):
            def coef(t):
                return comb(t,j)*q**(t-j) if t >= j else 0
            w = coef(r+2) - 2*coef(r+1) + coef(r)
            lo += min(w*a,w*b)
            hi += max(w*a,w*b)
        result.append((lo,hi))
    return result


def extrema(rows, offset, maximize):
    """Extremize (offset + sum d_j x_j) / sum p_j x_j over a box."""
    a = offset + sum(d*l for p,d,l,u in rows)
    b = sum(p*l for p,d,l,u in rows)
    assert b > 0 and all(p > 0 for p,d,l,u in rows)
    best = F(a,b)
    for p,d,l,u in sorted(rows, key=lambda row: F(row[1],row[0]), reverse=maximize):
        a += d*(u-l)
        b += p*(u-l)
        x = F(a,b)
        best = max(best,x) if maximize else min(best,x)
    # A second test avoids slope sorting. At the true optimum the linear
    # functional "numerator minus best times denominator" has extremum zero.
    choose = max if maximize else min
    z, u = best.numerator, best.denominator
    residual = offset*u
    for p, d, low, high in rows:
        slope = u*d - z*p
        residual += choose(slope*low, slope*high)
    assert residual == 0
    return best


def logs(pair):
    """Enclose log2(1+x). The arguments are positive."""
    a,b = pair
    assert 0 < a <= b < 1
    lower = 2*sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(25))
    upper = lower + F(9,4*51*3**51)
    return (a-a*a/2)/upper, (b-b*b/2+b**3/3)/lower


@lru_cache(None)
def transformed(q):
    """Coefficients of the active masses, all in units of 1/SCALE."""
    return transform(q, certified_laws())


def transform(q, laws):
    (il,ih),(gl,gh) = laws
    length = len(il)
    powers = [q**i for i in range(length)]
    rows = []
    for j in range(length):
        weights = [comb(r,j)*powers[r-j] for r in range(j,length)]
        def dot(x):
            return sum(v*w for v,w in zip(x[j:],weights))
        rows.append((floor(dot(il)),ceil(dot(ih)),floor(dot(gl)-dot(ih)),ceil(dot(gh)-dot(il))))
    return rows


def route(q, bounds):
    """Return rational bounds for sigma_i, change and bits, including omitted tails."""
    coeff = transformed(q)
    assert len(bounds) == len(coeff)
    tail = ceil(F(TAIL)*SCALE**2)
    rows = [(*c,floor(l*SCALE),ceil(u*SCALE)) for c,(l,u) in zip(coeff,bounds)]
    sl = sum(pl*l for pl,pu,dl,du,l,u in rows)
    su = sum(pu*u for pl,pu,dl,du,l,u in rows)+tail
    dl = sum(min(x*l,x*u) for pl,pu,x,y,l,u in rows)-tail
    du = sum(max(y*l,y*u) for pl,pu,x,y,l,u in rows)+tail
    assert 0 < sl <= su and 0 < dl <= du
    # The independent tail can enter the denominator of the lower bound.
    low = [(pu,x,l,u) for pl,pu,x,y,l,u in rows]+[(tail,0,1,1)]
    high = [(pl,y,l,u) for pl,pu,x,y,l,u in rows]
    ratios = extrema(low,-tail,False), extrema(high,tail,True)
    assert F(dl,su) <= ratios[0] <= ratios[1] <= F(du,sl)
    return ((F(sl,SCALE**2), F(su,SCALE**2)), (F(dl,SCALE**2), F(du,SCALE**2)), logs(ratios))


def small_check():
    from itertools import product
    from decimal import Decimal as D, localcontext
    from parameters import TOY
    from shape import active_prefix
    from curves import independent_curves
    from enumerate_small import by_union
    laws, exact_laws = [], []
    for bits in (0,1):
        counts = [0]*6
        for addresses in product(range(4),repeat=5):
            if all(addresses[i] >> (2-bits) == addresses[i+1] >> (2-bits) for i in (0,2)):
                counts[addresses.count(0)] += 1
        lo, hi = fixed_law(5,2,bits,2,6,10**12)
        assert all(x <= F(v*10**12,sum(counts)) <= y for x,v,y in zip(lo,counts,hi))
        laws.append((lo,hi))
        exact_laws.append([F(x,sum(counts)) for x in counts])
    q = F(1,4)
    weights = transform(q,laws)
    for exact in by_union(TOY,5,True):
        masses = active(exact,q)
        i,g = (sum(x*y for x,y in zip(law,exact))*10**12 for law in exact_laws)
        lower,upper,left,right = [sum(x*y for x,y in zip(col,masses)) for col in zip(*weights)]
        assert lower <= i <= upper and left <= g-i <= right
    rows = [(14,1,1,5),(5,-1,2,4),(8,3,1,3),(2,4,0,2)]
    for offset in (2,5):
        vals = [F(offset+sum(a*x for x,(_,a,_,_) in zip(z,rows)),
                  sum(b*x for x,(b,_,_,_) in zip(z,rows)))
                for z in product(*(range(l,u+1) for _,_,l,u in rows))]
        assert extrema(rows,offset,False)==min(vals) and extrema(rows,offset,True)==max(vals)
    raw, upper = independent_curves(*TOY[:4],7)
    for exact in by_union(TOY,6,True):
        for stop in range(2,7):
            q, intervals = boxes(TOY,exact[:stop],upper)
            assert all(a<=v<=b for (a,b),v in zip(visit_boxes(q,intervals),exact))
            for j,(a,b) in enumerate(difference_boxes(q,intervals)):
                assert a <= exact[j+2]-2*exact[j+1]+exact[j] <= b
            for limit in range(2,7):
                last = active_prefix(q,intervals,limit)
                assert all(exact[r+2]-2*exact[r+1]+exact[r] > 0 for r in range(last+1))
                if stop == 6 and limit == 3:
                    # At r=0,1 only exact masses enter. Compare the prefix
                    # with the first two directly enumerated differences.
                    assert last == next((r-1 for r in range(2)
                                        if exact[r+2]-2*exact[r+1]+exact[r] <= 0),1)
    for j in range(1,10):
        t = F(j,100)
        a,b = logs((t,t))
        values = []
        for precision in (80,120):
            with localcontext() as ctx:
                ctx.prec = precision
                v = (1+D(j)/100).ln()/D(2).ln()
                assert a <= F(v) <= b
                values.append(f"{v:.60e}")
        assert values[0] == values[1]
