"""Reference visit laws, complete curve estimates, and rational endpoint tests."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

PARAMS = (2**40, 45, 9, 20)
PRECISIONS = (220, 280)
LIMIT = 60
TAIL = D("2e-155")


def _series_power(base, n):
    """base(z)^n modulo z^LIMIT, through the logarithm. base[0] must be positive."""
    u = [x / base[0] for x in base] + [D(0)] * LIMIT
    log = [D(0)] * LIMIT
    for m in range(1, LIMIT):
        log[m] = (m * u[m] - sum(j * log[j] * u[m - j] for j in range(1, m))) / m
    log = [n * x for x in log]
    exp = [D(1)] + [D(0)] * (LIMIT - 1)
    for m in range(1, LIMIT):
        exp[m] = sum(j * log[j] * exp[m - j] for j in range(1, m + 1)) / m
    scale = base[0] ** n
    return [scale * x for x in exp]


def _times(a, b):
    """a(z) b(z) modulo z^LIMIT."""
    return [sum(a[r - j] * b[j] for j in range(min(r, len(b) - 1) + 1) if r - j < len(a)) for r in range(LIMIT)]


def _pow(x, n):
    return D(1) if n == 0 else x ** n


def _one_group(c, h, b):
    q = D(2) ** -(h - b)
    law = [D(2) ** -b * comb(c, j) * _pow(q, j) * _pow(1 - q, c - j) for j in range(c + 1)]
    law[0] += 1 - D(2) ** -b
    return law


def _one_plain(c, h):
    p = D(2) ** -h
    return [comb(c, j) * _pow(p, j) * _pow(1 - p, c - j) for j in range(c + 1)]


def decimal(q):
    return D(q.numerator) / q.denominator


def sci(x, digits=14):
    with localcontext() as ctx:
        ctx.prec = PRECISIONS[-1]
        if isinstance(x, F):
            x = decimal(x)
        return format(x, f".{digits}e") if x else "0"


def number(x):
    return str(x) if x.denominator < 10**8 else sci(x)


def differences(curve):
    return [curve[r+2]-2*curve[r+1]+curve[r] for r in range(len(curve)-2)]


@lru_cache(None)
def laws(precision):
    """Truncated decimal laws and second-difference weights."""
    n, h, b, c = PARAMS
    g, u = divmod(n, c)
    with localcontext() as ctx:
        ctx.prec = precision
        pi = _times(_series_power(_one_plain(c, h), g), _one_plain(u, h))
        pg = _times(_series_power(_one_group(c, h, b), g), _one_group(u, h, b))
        diff = [x-y for x, y in zip(pg, pi)]
        w = [sum((r+1-i)*diff[i] for i in range(r+1)) for r in range(LIMIT-2)]
        mass = D(2)**(-2*h)*(2**b-1)*(g*comb(c, 2)+comb(u, 2))
        assert min(pi+pg+w) > 0 and abs(sum(w)-mass) < D("1e-140")
        # Rational tail check, independent of the decimal calculation.
        f = 1 + F(511, 2**(h-b))
        assert (g*(f**c-1)+f**u-1)/2**b < 16 and F(n*511, 2**h) < 16
        assert F(3**16, 512**LIMIT) < F(TAIL)
        return pi, pg, w


def evaluate(curve, prec):
    with localcontext() as ctx:
        ctx.prec = prec
        pi, pg, w = laws(prec)
        c = [decimal(x) for x in curve]
        sigma = sum(p*x for p, x in zip(pi, c))
        terms = [weight*decimal(change) for weight, change in zip(w, differences(curve))]
        delta = sum(terms)
        direct = sum(p*x for p, x in zip(pg, c))-sigma
        assert abs(delta-direct) < TAIL
        assert TAIL < min(sigma, abs(delta))*D("1e-6")
        shares = [term/delta for term in terms[:4]]
        return [sigma, delta, (1+delta/sigma).ln()/D(2).ln()]+shares


def metrics(curve):
    assert len(curve) == LIMIT and curve[0] == 0 and curve[-1] <= 1
    assert all(x <= y for x, y in zip(curve, curve[1:]))
    lo, hi = (evaluate(curve, prec) for prec in PRECISIONS)
    with localcontext() as ctx:
        ctx.prec = PRECISIONS[-1]
        for x, y in zip(lo, hi):
            assert x == y or abs(x-y) < abs(y)*D("1e-70")
    return hi


def entry(scheme, params, source, kind, curve, stats):
    return dict(scheme=scheme, parameters=params, source=source, curve=kind,
                C=[number(x) for x in curve[:7]],
                second=[number(x) for x in differences(curve[:7])],
                routing="draft", sigma_i=sci(stats[0]), change=sci(stats[1]),
                log2_ratio=sci(stats[2]), remainder_bound=sci(TAIL),
                status="NUMERICAL")


def record(name, item, stats):
    label = item["curve"]
    if label == "paper bound":
        label = "paper bound curve"
    return [
        f'{name} {label}  C[0..6]       ' + " ".join(item["C"]),
        f'{name} {label}  second[0..4]  ' + " ".join(item["second"]),
        f'{name} {label}  sigma_i {item["sigma_i"]}  change {item["change"]}  '
        f'log2_ratio {item["log2_ratio"]}  tail <= {item["remainder_bound"]}',
        f'{name} {label}  shares[0..3]  ' + " ".join(sci(x) for x in stats[3:])
    ]


def cross_check(k, bases, curve, stats):
    """Independent check via the binomial expansion and full generating functions."""
    assert len(bases) == k+1
    for r in range(7):
        assert curve[r] == sum((-1)**j*comb(k, j)*q**r for j, q in enumerate(bases))
    n, h, b, c = PARAMS
    groups, rem = divmod(n, c)
    for precision in PRECISIONS:
        with localcontext() as ctx:
            ctx.prec = precision
            independent = grouped = D(0)
            for j, q in enumerate(bases):
                miss = decimal(1-q)
                one = 1 - miss / 2**(h-b)
                full = 1 - (1-one**c)/2**b
                last = 1 - (1-one**rem)/2**b
                factor = (-1)**j*comb(k, j)
                independent += factor*(1-miss/2**h)**n
                grouped += factor*full**groups*last
            result = independent, grouped-independent, (grouped/independent).ln()/D(2).ln()
            assert all(abs(x-y) < abs(y)*D("1e-45") for x, y in zip(result, stats))


def envelope(t, k, accepted, pair, length):
    """Bonferroni lower bound and assignment upper bound for up to length-1 visits."""
    total = comb(t, k)
    p = F(k, t)

    def single(r):
        return F(accepted, total) * (1-F(accepted-1, accepted)**r)

    lo, hi = pair
    jlo = max(0, lo-single(2))
    jhi = hi-single(2)
    assert jhi >= jlo
    out = [(F(0), F(0)), (F(1, total), F(1, total)), pair]
    for r in range(3, length):
        factor = (comb(r, 2)*(1-F(r-2, accepted)) -
                  (3*comb(r, 3)+6*comb(r, 4))*p)
        lower = max(out[-1][0], single(r)+max(0, factor)*jlo)
        others = comb(k*r, k)-r-comb(r, 2)*(comb(2*k, k)-2)
        upper = min(F(accepted, total), F(comb(min(k*r, t), k), total),
                    single(r)+comb(r, 2)*jhi+F(others, total))
        assert lower <= upper
        out.append((lower, upper))
    return out[:length]


def second_box(c, j):
    a, b, d = c[j:j+3]
    return a[0]-2*b[1]+d[0], a[1]-2*b[0]+d[1]


def linear(coeff, box, upper):
    return sum(v*ends[int((v > 0) == upper)] for v, ends in zip(coeff, box))


def extreme(numer, denom, box, upper):
    """Optimize a ratio of linear forms on a box with positive denominator."""
    x = D(0)
    for _ in range(100):
        # At the optimal ratio x the extremum of numer - x*denom is zero.
        coeff = [a-x*b for a, b in zip(numer, denom)]
        vertex = [ends[int((c > 0) == upper)] for c, ends in zip(coeff, box)]
        n = sum(a*y for a, y in zip(numer, vertex))
        d = sum(b*y for b, y in zip(denom, vertex))
        assert d > 0
        if abs(n-x*d) < d*D("1e-120"):
            return n/d
        x = n/d
    raise ArithmeticError("ratio failed to converge")


def routed(curve, precision, model=None):
    with localcontext() as ctx:
        ctx.prec = precision
        pi, pg, w = laws(precision)
        # Last two coordinates are separate remainders of the two expectations.
        box = [(decimal(x), decimal(y)) for x, y in curve]+[(D(0), TAIL)]*2
        independent = pi+[D(1), D(0)]
        change = [g-i for g, i in zip(pg, pi)]+[D(-1), D(1)]
        if model is not None:
            box = [(decimal(x), decimal(y)) for x, y in model.cells]+box[-2:]
            independent = model.project(independent, decimal)
            change = model.project(change, decimal)
        assert linear(change, box, False) > 0
        result = []
        for upper in (False, True):
            sigma = linear(independent, box, upper)
            delta = linear(change, box, upper)
            log = (1+extreme(change, independent, box, upper)).ln()/D(2).ln()
            shares = []
            for j in range(4):
                part = [D(0)]*(len(curve)+2)
                part[j:j+3] = [w[j], -2*w[j], w[j]]
                if model is not None:
                    part = model.project(part, decimal)
                shares.append(extreme(part, change, box, upper))
            result.append([sigma, delta, log]+shares)
        return list(zip(*result))


def partial_metrics(curve, model=None):
    a, b = (routed(curve, p, model) for p in PRECISIONS)
    with localcontext() as ctx:
        ctx.prec = PRECISIONS[-1]
        for x, y in zip(a, b):
            assert y[0] <= y[1]
            for lo, hi in zip(x, y):
                assert lo == hi or abs(lo-hi) < abs(hi)*D("1e-70")
    return b


SCALE = 1 << 640


def law(n, h, b, size, upper):
    """One-sided coefficient enclosures on a common grid, including remainders."""
    def divide(x, y):
        return -(-x//y) if upper else x//y

    def block(c):
        q = F(1, 2**(h-b))
        match = F(1, 2**b)
        values = [match*comb(c, j)*q**j*(1-q)**(c-j) for j in range(c+1)]
        values[0] += 1-match
        return [divide(v.numerator*SCALE, v.denominator) for v in values]

    def multiply(a, b):
        out = [0]*min(LIMIT, len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b[:LIMIT-i]):
                out[i+j] += x*y
        return [divide(x, SCALE) for x in out]

    groups, rem = divmod(n, size)
    ans, power = block(rem), block(size)
    while groups:
        if groups & 1:
            ans = multiply(ans, power)
        groups >>= 1
        if groups:
            power = multiply(power, power)
    return [F(x, SCALE) for x in ans]


def check_small():
    # Exhaust all two-bit addresses with one shared bit per pair plus a singleton.
    for b in (0, 1):
        hits = [0]*4
        for prefix, x, y, last in product(range(1 << b), range(1 << (2-b)),
                                          range(1 << (2-b)), range(4)):
            r = int(last == 0) + (int(x == 0)+int(y == 0) if not prefix else 0)
            hits[r] += 1
        expected = [F(n, sum(hits)) for n in hits]
        for upper in (False, True):
            assert law(3, 2, b, 2, upper) == expected


def exponential(x):
    """Rational enclosure of 2**x - 1 for the small positive log endpoints."""
    assert 0 < x < F(1, 10)
    a = F(1, 3)
    lo = 2*x*sum(a**j/j for j in range(1, 65, 2))
    hi = lo + 2*x*a**65/(1-a*a)

    def series(y):
        return y+y*y/2+y**3/6+y**4/24

    return series(lo), series(hi)+hi**5/(1-hi)


def certify(curve, endpoints, model=None):
    """Test the printed lower and upper endpoints, including all four shares."""
    check_small()
    n, h, b, c = PARAMS
    pi = [law(n, h, 0, 1, side) for side in (False, True)]
    pg = [law(n, h, b, c, side) for side in (False, True)]
    assert len(curve) == len(pi[0]) == len(pg[0]) == LIMIT
    box = list(curve)+[(F(0), F(TAIL))]*2
    independent = [p+[F(1), F(0)] for p in pi]
    diff = [[g-i for g, i in zip(pg[s], pi[1-s])]+[F(-1), F(1)] for s in (0, 1)]
    weights = [[sum((r+1-j)*v[j] for j in range(r+1)) for r in range(4)] for v in diff]
    assert min(weights[0]) > 0
    if model is not None:
        box = model.cells+box[-2:]
        independent = [model.project(v) for v in independent]
        diff = [model.project(v) for v in diff]

    def extreme(coeff, side):
        # The box is nonnegative, so coefficient endpoints can be used directly.
        return sum(x*pair[side if x >= 0 else 1-side] for x, pair in zip(coeff, box))

    def test(numer, denom, threshold, side):
        chosen = denom[1-side if threshold >= 0 else side]
        coeff = [x-threshold*y for x, y in zip(numer[side], chosen)]
        value = extreme(coeff, side)
        assert value <= 0 if side else value >= 0

    assert len(endpoints) == 7
    for s in (0, 1):
        for coeff, interval in zip((independent, diff), endpoints[:2]):
            v = extreme(coeff[s], s)
            assert v > 0
            assert v <= interval[s] if s else v >= interval[s]
        # To bound the log from below use an upper bound for 2**x - 1.
        threshold = exponential(endpoints[2][s])[1-s]
        test(diff, independent, threshold, s)
        for r in range(4):
            part = [[F(0)]*(LIMIT+2) for _ in (0, 1)]
            for j in (0, 1):
                w = weights[j][r]
                part[j][r:r+3] = [w, -2*weights[1-j][r], w]
            if model is not None:
                part = [model.project(v) for v in part]
            test(part, diff, endpoints[3+r][s], s)


