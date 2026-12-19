"""Exact signs, by log-concavity for the two independent-coordinate calculations
and by integer powers followed by a dominating negative term for the controls.
"""
from functools import lru_cache
from math import comb

from curves import capacity_count
from octopus import accepted


def power_interval(a, b, exponent, scale):
    """Enclose scale * (a/b)**exponent between integers, rounding out at each step."""
    lo, hi = a * scale // b, -(-a * scale // b)
    left = right = scale
    while exponent:
        if exponent & 1:
            left, right = left * lo // scale, -(-right * hi // scale)
        lo, hi = lo**2 // scale, -(-hi**2 // scale)
        exponent //= 2
    return left, right


def raw_interval(p, r, scale):
    lo = hi = 0
    for j in range(p.k + 1):
        v = (p.D - 1) * p.n + comb(p.t - j, p.k)
        a, b = power_interval(v, p.D * p.n, r, scale)
        factor = (-1)**j * comb(p.k, j)
        lo += factor * (a if factor > 0 else b)
        hi += factor * (b if factor > 0 else a)
    return max(lo, 0), min(hi, scale)


def bound_interval(p, r, scale):
    """One minus a finite lower tail of the binomial average."""
    last = min(r, (p.t - 1) // p.k)
    basis = (p.D - 1)**last
    den = p.n * basis
    num = 0
    for j in range(last + 1):
        num += basis * (p.n - capacity_count(p.t, p.k, j))
        if j < last:
            basis = basis * (r - j) // ((j + 1) * (p.D - 1))
    # The complement multiplies a small power by a possibly large integer ratio.
    factor = 1 + num // den
    a, b = power_interval(p.D - 1, p.D, r, scale * factor)
    denom = den * factor
    return max(0, scale + (-b * num // denom)), min(scale, scale - a * num // denom)


def sign(p, r, upper):
    """Sign of the second difference, with integer interval endpoints."""
    scale = 1 << 384
    interval = bound_interval if upper else raw_interval
    (a, A), (b, B), (c, C) = [interval(p, r + i, scale) for i in range(3)]
    if a**p.K + c**p.K > 2 * B**p.K:
        return 1
    if A**p.K + C**p.K < 2 * b**p.K:
        return -1
    raise ArithmeticError(f"undecided sign at {p}, {r}, upper={upper}")


@lru_cache(None)
def last_positive(p, upper):
    """Find the two adjacent strict signs. See the log-concavity proof in DETAILS.md."""
    assert p.t >= 2*p.k and p.D >= 2
    if upper:
        sizes = [capacity_count(p.t, p.k, i) for i in range((p.t - 1)//p.k + 2)]
        inc = [y - x for x, y in zip(sizes, sizes[1:])]
        assert min(inc) > 0 and sizes[-1] == p.n
        assert all(b*b >= a*c for a, b, c in zip(inc, inc[1:], inc[2:]))
    lo, hi = 0, p.D * ((p.t + p.k - 1)//p.k)
    assert sign(p, lo, upper) > 0
    while sign(p, hi, upper) > 0:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi)//2
        if sign(p, mid, upper) > 0:
            lo = mid
        else:
            hi = mid
    assert sign(p, lo, upper) == 1 and sign(p, hi, upper) == -1
    return lo


def exact_shape(p, spectrum):
    """Clear denominators. Once the leading term dominates, it does so forever."""
    total = accepted(p) * p.D**p.K
    terms = sorted((h, x * (total - h)**2) for h, x in spectrum.items() if h < total)
    assert terms[-1][1] < 0
    bases, coefficients = zip(*terms)
    signs = []
    while True:
        if sum(x for x in coefficients if x > 0) < -coefficients[-1]:
            break
        d = sum(coefficients)
        assert d != 0
        signs.append(d > 0)
        coefficients = [a*b for a, b in zip(coefficients, bases)]
    cut = sum(signs)
    assert all(signs[:cut]) and not any(signs[cut:])
    return cut - 1, len(signs)


def inclusion_extremes(p):
    """Single and same-coordinate pair inclusion, conditional on acceptance."""
    from fractions import Fraction as F
    from octopus import mass, sizes
    from selection import profiles
    other = [sizes(p.t, p.k)[p.k]] * (p.K - 1)
    den = p.D * accepted(p)
    one, two = [[F(mass([f[p.k]] + other, p.budget), den) for f, v in row]
                for row in profiles(p.t, p.k, 2)[1:]]
    return min(one), max(one), max(two)


def negative_from(p):
    """Sufficient threshold for strict concavity, using only pairs of leaves."""
    small, large, pair = inclusion_extremes(p)
    gap = min(small - pair, small * (p.D - 1) / p.D)
    assert 0 < gap < 1
    factor = (p.K * p.k - 1) * (1 + large / small)
    base = 1 - gap
    scale = 1 << 128

    def enough(r):
        _, hi = power_interval(base.numerator, base.denominator, r, scale)
        return hi * factor < scale

    lo, hi = 0, 1
    while not enough(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    assert enough(hi)
    return hi


def positive_through(p):
    """A prefix certificate using two distinct coordinates and active histories."""
    from fractions import Fraction as F
    assert p.K >= 2
    q = F(p.D - 1, p.D)**p.K
    x = (1 - q)/q
    a2_over_a1 = 2*(1 - q) + F(p.D - 1, p.D)**2 - F(1, p.D**p.K * accepted(p))
    r = 0
    while r*x <= 1:
        t = 1 - 2*r*x + comb(r, 2)*x*x
        if t < 0 or t*a2_over_a1 + (1 - q)*(r*x - 2) <= 0:
            break
        r += 1
    return r - 1


def active_prefix(q, bounds, limit=8):
    """Use known active masses and discard a nonnegative tail of the difference."""
    from math import lcm
    assert 0 < q < 1
    last = min(limit, len(bounds)-1)
    x = (1-q)/q
    u,v = x.numerator,x.denominator
    scaled = [(a/q**j,b/q**j) for j,(a,b) in enumerate(bounds[:last+1])]
    den = lcm(*(z.denominator for row in scaled for z in row))
    fixed = [(int(a*den),int(b*den)) for a,b in scaled]
    assert fixed[0] == (0,0)
    r = 0
    while r+2 <= last or 2*r*u <= last*v:
        total = 0
        prev, cur = 0,1
        for j,(lo,hi) in enumerate(fixed[1:],1):
            nxt = comb(r,j)
            factor = v*v*prev - 2*u*v*cur + u*u*nxt
            total += factor*(lo if factor>=0 else hi)
            prev,cur = cur,nxt
        if total <= 0:
            break
        r += 1
    return r-1
