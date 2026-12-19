"""Apply the shared draft routing to exact fractions at two decimal precisions."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

# A local copy of the repository's common routing module is included.
import routing

DRAFT = (2**40, 45, 9, 20)
PRECISIONS = (220, 280)
LENGTH = routing.DEG
TAIL = D("2e-155")


def decimal(x):
    if isinstance(x, F):
        return D(x.numerator) / x.denominator
    return D(x)


def check_laws():
    """Exhaust one group and a singleton, testing the weight functional too."""
    with localcontext() as ctx:
        ctx.prec = routing.PREC
        pi, pg, w = routing.laws(3, 2, 1, 2)
        raw = [0]*4
        grouped = [0]*4
        for rows in product(range(4), repeat=3):
            raw[rows.count(0)] += 1
            if rows[0]//2 == rows[1]//2:
                grouped[rows.count(0)] += 1
        diff = [F(g, sum(grouped)) - F(i, sum(raw)) for g, i in zip(grouped, raw)]
        exact = [diff[0], diff[3]]
        for actual, counts in ((pi, raw), (pg, grouped)):
            assert all(abs(a - D(x)/sum(counts)) < D("1e-200") for a, x in zip(actual, counts))
        assert all(abs(a - decimal(x)) < D("1e-200") for a, x in zip(w, exact))
        assert sum(exact) == F(routing.pair_mass(3, 2, 1, 2))
        for row in product(range(2), repeat=4):
            assert sum(a*b for a, b in zip(diff, row)) == sum(
                x*routing.second(row, i) for i, x in enumerate(exact))
    N, h, b, c = DRAFT
    q, p = F(1, 2**(h - b)), F(1, 2**h)
    assert c*q*511 < 1 and N*p*511/(1 - c*q*511) < 16
    assert F(3**16, 512**LENGTH) < F(TAIL)


@lru_cache(None)
def laws(precision):
    saved = routing.PREC
    try:
        routing.PREC = precision
        pi, pg, w = routing.laws(*DRAFT)
        with localcontext() as ctx:
            ctx.prec = precision
            assert all(x >= 0 for x in pi + pg + w)
            assert abs(sum(w) - routing.pair_mass(*DRAFT)) < TAIL
            assert routing.tail(*DRAFT) < TAIL
        return pi, pg, w
    finally:
        routing.PREC = saved


def point(values, precision):
    pi, pg, w = laws(precision)
    row = list(map(decimal, values))
    sigma = routing.coverage(pi, row)
    change = routing.change(w, row)
    direct = routing.coverage(pg, row) - sigma
    assert abs(direct - change) <= 3*TAIL
    assert TAIL < min(sigma, abs(change))*D("1e-6")
    ratios = [(w[r] * routing.second(row, r))/change for r in range(4)]
    return (sigma, change, (1 + change/sigma).ln() / D(2).ln(), *ratios)


def ranges(enclosure, precision):
    pi, pg, w = laws(precision)
    c, d = enclosure

    def sums(weights, pairs):
        a = sum(x*decimal(y) for x, (y, z) in zip(weights, pairs))
        b = sum(x*decimal(z) for x, (y, z) in zip(weights, pairs))
        return a, b

    sl, su = sums(pi, c)
    dl, du = sums(w, d)
    su += TAIL
    dl -= TAIL
    du += TAIL
    assert min(sl, dl) > 0
    bits = ((1 + dl/su).ln()/D(2).ln(), (1 + du/sl).ln()/D(2).ln())
    shares = []
    for r, (a, b) in enumerate(d[:4]):
        assert a > 0
        shares.extend([w[r]*decimal(a)/du, w[r]*decimal(b)/dl])
    partial_i = sum(pi[r] * decimal(a) for r, (a, b) in enumerate(c) if a == b)
    partial_d = sum(w[r] * decimal(a) for r, (a, b) in enumerate(d) if a == b)
    assert sl >= partial_i and dl >= partial_d
    return (sl, su, dl, du, *bits, *shares, partial_i, su - partial_i, partial_d, du - partial_d)


def compare(function, data):
    old = routing.PREC
    results = []
    try:
        for precision in PRECISIONS:
            with localcontext() as ctx:
                ctx.prec = routing.PREC = precision
                results.append(function(data, precision))
    finally:
        routing.PREC = old
    for a, b in zip(*results):
        assert f"{a:.24e}" == f"{b:.24e}", (a, b)
    return results[-1]


def finite_ceiling(pi, w, prefix, upper):
    """Known values and absolute remainder allowances on the retained indices.

    The last known visit is len(prefix)-1. Its last known difference is
    two indices earlier. Only products with U itself enter the allowances.
    """
    n = len(prefix)
    assert 3 <= n <= len(upper) == len(pi) == len(w)+2
    assert all(0 <= x <= u for x, u in zip(prefix, upper))
    assert all(x <= y for x, y in zip(upper, upper[1:]))
    assert min(pi) >= 0 and min(w) >= 0
    sigma = sum(x*y for x, y in zip(pi, prefix))
    change = sum(w[r]*routing.second(prefix, r) for r in range(n-2))
    err_i = sum(pi[r]*upper[r] for r in range(n, len(pi)))
    err_d = sum(2*w[r]*upper[r+2] for r in range(n-2, len(w)))
    return sigma, change, err_i, err_d


def ceiling(data, precision):
    """Bound the routed sums using only the exact prefix and the paper's ceiling."""
    known, upper = data
    pi, _, w = laws(precision)
    sigma, change, err_i, err_d = finite_ceiling(pi, w, list(map(decimal, known)), list(map(decimal, upper)))
    err_i += TAIL
    err_d += TAIL
    low, high = change-err_d, change+err_d
    assert low > 0 and sigma > 0
    logs = [(1 + x).ln()/D(2).ln() for x in (low/(sigma+err_i), change/sigma, high/sigma)]
    return sigma, err_i, sigma+err_i, change, err_d, low, high, *logs
