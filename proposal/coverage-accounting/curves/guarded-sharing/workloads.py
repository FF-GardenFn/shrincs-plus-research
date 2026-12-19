"""Cross-check on the original workloads of §6, Tables 4 and 6, PDF pp. 24–25."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb

from draft import PRECISIONS, decimal

# log2(Q), h, printed floor of -log2(rho_bar).
APPLICATIONS = {
    "128s": (64, 63, "128.032"), "192s": (64, 63, "192.110"), "256s": (64, 64, "256.025"),
    "128f": (64, 66, "128.027"), "192f": (64, 66, "192.042"), "256f": (64, 68, "256.013"),
    "128-24": (24, 22, "128.018"), "192-24": (24, 21, "192.014"), "256-24": (24, 21, "256.063")
}


def partial(Q, h, c, prec):
    """Finite binomial sum and Eq. (31) bound for the omitted probability."""
    with localcontext() as ctx:
        ctx.prec = prec
        p = D(2) ** -h
        mass = (1 - p) ** Q
        total = D(0)
        for r, value in enumerate(c):
            total += mass * decimal(value)
            mass *= (Q - r) * p / ((r + 1) * (1 - p))
        return total, decimal(F(comb(Q, len(c)), 1 << (h * len(c))))


def small_binomial():
    c = [F(0), F(1, 4), F(3, 8)]
    for prec in PRECISIONS:
        total, tail = partial(4, 2, c, prec)
        r = [z.count(0) for z in product(range(4), repeat=4)]
        assert abs(total - decimal(sum(c[j] for j in r if j < len(c)) / len(r))) < D("1e-190")
        assert F(sum(j >= len(c) for j in r), len(r)) <= tail
        assert tail == F(sum(comb(j, len(c)) for j in r), len(r))


def cross(s, exact, child):
    q, h, printed = APPLICATIONS[s.name]
    # With a single coordinate, thin the address probability before summing.
    c = [s.tau * x for x in child] if s.K == 1 else exact
    width = h + (s.B.bit_length() - 1 if s.K == 1 else 0)
    results = []
    for prec in PRECISIONS:
        total, tail = partial(1 << q, width, c, prec)
        with localcontext() as ctx:
            ctx.prec = prec
            upper = -total.ln() / D(2).ln()
            lower = -(total + tail).ln() / D(2).ln()
            results.append((lower, upper))
    assert max(abs(a - b) for a, b in zip(*results)) < D("1e-100")
    a, b = results[-1]
    assert D(printed) <= a <= b < D(printed) + D("0.001"), (s.name, a, b, printed)
    return q, h, printed, a, b
