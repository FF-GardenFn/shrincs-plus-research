"""Draft routing, with a separate exact check on the size of both tails."""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if HERE.name == "out" and (HERE.parent / "inputs" / "routing.py").is_file():
    # Standalone input bundle. The installed folder takes the branch below.
    sys.path.insert(0, str(HERE.parent / "inputs"))
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import routing

DRAFT = (2 ** 40, 45, 9, 20)
PRECISIONS = (220, 280)
TERMS = routing.DEG
X = 512
REMAINDER = D("2e-155")


def decimal(x):
    if isinstance(x, F):
        return D(x.numerator) / D(x.denominator)
    return D(x)


def pgf_increments(args, x):
    """Sums of (factor(x)-1), with a factor per signature or per group."""
    n, h, b, c = args
    full, last = divmod(n, c)
    u = F(x - 1, 1 << h)
    base = 1 + (1 << b) * u
    return n * u, (full * (base ** c - 1) + base ** last - 1) / (1 << b)


def check_routing():
    """Enumerate 3 addresses, with the first two sharing a bit under g."""
    args = (3, 2, 1, 2)
    i = Counter(sum(z == 0 for z in row) for row in product(range(4), repeat=3))
    g = Counter((a == u == 0) + (a == v == 0) + (b == w == 0)
                for a, b, u, v, w in product(range(2), repeat=5))
    x = 4
    single = F(sum(x ** (z == 0) for z in range(4)), 4)
    pair = F(sum(x ** ((a == u == 0) + (a == v == 0))
                 for a, u, v in product(range(2), repeat=3)), 8)
    assert pgf_increments(args, x) == (3 * (single - 1), pair - 1 + single - 1)
    assert sum(v * x ** r for r, v in g.items()) / F(32) == single * pair
    pi, pg, w = routing.laws(*args)
    for law, counts in ((pi, i), (pg, g)):
        assert all(abs(law[r] - decimal(F(counts[r], sum(counts.values())))) < D("1e-190")
                   for r in range(4))
    probe = [D(0), D("0.125"), D("0.5"), D("0.875")]
    direct = sum((D(g[r]) / 32 - D(i[r]) / 64) * p for r, p in enumerate(probe))
    assert abs(routing.change(w, probe) - direct) < D("1e-190")
    assert max(pgf_increments(DRAFT, X)) < 16
    assert F(3 ** 16, X ** TERMS) < F(REMAINDER)


def laws(prec):
    """Use the supplied module at two precisions, restoring its default."""
    default = routing.PREC
    try:
        routing.PREC = prec
        with localcontext() as ctx:
            ctx.prec = prec
            pi, pg, w = routing.laws(*DRAFT)
            tail = routing.tail(*DRAFT, x=X)
            assert tail < REMAINDER and min(w) > 0
            assert abs(sum(w) - routing.pair_mass(*DRAFT)) < REMAINDER
            assert all(abs(sum(p) - 1) < REMAINDER for p in (pi, pg))
            return pi, pg, w, tail
    finally:
        routing.PREC = default


def evaluate(values, law, prec):
    pi, pg, weights, tail = law
    default = routing.PREC
    try:
        routing.PREC = prec
        with localcontext() as ctx:
            ctx.prec = prec
            c = [decimal(x) for x in values]
            sigma = routing.coverage(pi, c)
            grouped = routing.coverage(pg, c)
            change = routing.change(weights, c)
            parts = [w * routing.second(c, r) / change for r, w in enumerate(weights[:4])]
            assert abs(grouped - sigma - change) < REMAINDER
            assert REMAINDER < min(sigma, grouped, abs(change)) * D("1e-6")
            log_ratio = (1 + change / sigma).ln() / D(2).ln()
            assert abs((grouped / sigma).ln() / D(2).ln() - log_ratio) < D("1e-60")
            return (sigma, change, log_ratio, *parts)
    finally:
        routing.PREC = default


def compare(values, both):
    results = [evaluate(values, law, pr) for law, pr in zip(both, PRECISIONS)]
    for a, b in zip(*results):
        assert abs(a - b) < abs(b) * D("1e-100")
    return results[-1]
