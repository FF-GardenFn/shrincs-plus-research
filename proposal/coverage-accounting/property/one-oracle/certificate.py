"""Rational enclosures using positive visit-count probabilities. See PROOFS §8."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

LIMIT = 160
DIGITS = 100
UNIT = 10**DIGITS
TERMS = 32


def down(x):
    assert x >= 0
    return int(x * UNIT)


def mul(a, b):
    """Convolve lower masses in units of 1/UNIT. Drop the upper tail."""
    tmp = [0] * min(len(a)+len(b)-1, LIMIT+1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b[:len(tmp)-i]):
                tmp[i+j] += v*w
    return [v // UNIT for v in tmp]


def power(a, exponent):
    value = [UNIT]
    while exponent:
        if exponent % 2:
            value = mul(value, a)
        exponent //= 2
        if exponent:
            a = mul(a, a)
    return value


def visits(blocks, p, s):
    law = [UNIT]
    for size, count in blocks:
        v = p/s
        raw = [down((1-s if i == 0 else 0) + s*comb(size, i)*v**i*(1-v)**(size-i))
               for i in range(min(size, LIMIT)+1)]
        law = mul(law, power(raw, count))
    assert sum(law) <= UNIT
    return law


def coverage(law, t, k):
    # Round the exact curve down once per count. Allow one unit of
    # uncertainty on retained mass and arbitrary coverage on missing mass.
    accepted = 0
    for r, low in enumerate(law):
        accepted += low * down((1-F(t-1, t)**r)**k)
    return (F(accepted, UNIT**2),
            F(accepted+sum(law), UNIT**2) + 1 - F(sum(law), UNIT))


def log_interval(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    a = down(z)

    def partial(y):
        value = F(0)
        square = y*y
        for i in reversed(range(TERMS)):
            value = value*square + F(1, 2*i+1)
        return 2*y*value

    tail = 2 * F(1, 3)**(2*TERMS+1) * F(9, 8)
    return partial(F(a, UNIT)), partial(min(F(a+1, UNIT), F(1, 3))) + tail


def neglog(x):
    assert x > 0
    e = x.denominator.bit_length() - x.numerator.bit_length()
    y = x * F(2)**e
    if y < 1:
        e += 1
        y *= 2
    a, b = log_interval(y)
    c, d = log_interval(F(2))
    return e-b/c, e-a/d


def rounded(x, places):
    assert x > 0
    ticks = x*10**places + F(1, 2)
    assert ticks.denominator != 1
    v = int(ticks)
    return f"{v//10**places}.{v%10**places:0{places}d}"


def cert(lo, hi, places):
    assert lo <= hi and rounded(lo, places) == rounded(hi, places)
    return rounded(lo, places)


def scientific(pair, places):
    x, y = pair
    assert 0 < x <= y
    e = 0
    while x < 1:
        x *= 10
        y *= 10
        e -= 1
    while x >= 10:
        x /= 10
        y /= 10
        e += 1
    assert y < 10
    return cert(x, y, places) + f"e{e:+d}"


def terms():
    # Independent transcription of the reference example and illustration.
    n, p, s, t, k = 1 << 40, F(1, 1 << 45), F(1, 512), 8192, 10
    keys, q, eta = 1 << 128, 1 << 64, F(1, 1 << 54)
    leaders = (n+19)//20
    followers = n-leaders
    ideal = n + 511*followers
    cap = ideal + 2**35
    mu = (cap-leaders)*(1-eta)/512
    row_exp = int(keys*eta**2/1536)
    trial_exp = int((mu-followers)**2/(mu*2))
    tail = F(1, 2**512)
    delta = F(1024*(n+q+1), 1 << row_exp)
    assert mu > followers and delta < tail and F(1, 1 << trial_exp) < tail

    def poly(z):
        # The ratio of consecutive terms in D_k(q,z).
        term = total = 1
        for j in range(k):
            term *= F((k-j)*(q-j), j+1)*z
            total += term
        return total

    distortion = (1+eta)/(1-eta)
    budget = keys-n-q
    assert (1+eta)*keys < 512*budget and distortion < 512
    upper = (1+eta)*keys/budget * distortion**k * poly(distortion/budget)
    trial = poly(F(1, keys))
    lower = (1-delta)*((1-F((n+q)*512, keys)/(1-eta))/distortion)**k
    assert 1 <= trial <= upper < 1+F(1, 2**48)
    assert 1-F(1, 2**48) < lower <= 1

    def one(slots):
        return coverage(visits([(1, slots)], p, F(1)), t, k)

    blocks = [(20, leaders-1), (n-20*(leaders-1), 1)]
    group = coverage(visits(blocks, p, s), t, k)
    capped = one(cap)
    direct = tuple((q+1)*upper*v + tail for v in group)
    reduction = tuple((q+1+cap)*trial*v + 2*tail for v in capped)
    integers = (leaders-1, blocks[-1][0], leaders, followers, ideal, cap, row_exp, trial_exp)
    return integers, [one(n), group, one(ideal), capped, direct, reduction]


def certify():
    integers, intervals = terms()
    bits = [(neglog(y)[0], neglog(x)[1]) for x, y in intervals]
    rows = [(scientific(pair, 12), cert(*bit, 10)) for pair, bit in zip(intervals, bits)]
    gaps = []
    for i, j in ((1, 2), (1, 3), (4, 5)):
        gaps.append(cert(bits[i][0]-bits[j][1], bits[i][1]-bits[j][0], 10))
    saving = cert(bits[4][0]-bits[5][1], bits[4][1]-bits[5][0], 2)
    ratio = scientific((intervals[5][0]/intervals[4][1], intervals[5][1]/intervals[4][0]), 8)
    return integers, rows, gaps, saving, ratio


if __name__ == "__main__":
    print(certify())
