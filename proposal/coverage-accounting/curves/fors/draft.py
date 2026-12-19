"""Evaluate rational curves at the fixed draft routing and compare precisions."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import routing

PARAMS = (2**40, 45, 9, 20)
PRECISIONS = (220, 280)
LIMIT = routing.DEG
TAIL = D("2e-155")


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
    return [routing.second(curve, r) for r in range(len(curve)-2)]


@lru_cache(None)
def laws(precision):
    """Only the precision setting varies. Restore the module default on return."""
    original = routing.PREC
    try:
        routing.PREC = precision
        pi, pg, w = routing.laws(*PARAMS)
        estimate = routing.tail(*PARAMS)
        mass = routing.pair_mass(*PARAMS)
    finally:
        routing.PREC = original
    assert len(pi) == len(pg) == LIMIT == 60 and len(w) == LIMIT - 2
    assert min(pi + pg + w) > 0 and abs(sum(w) - mass) < D("1e-140")
    # A rational majorant for G(512), independent of decimal rounding.
    n, h, b, c = PARAMS
    g, u = divmod(n, c)
    f = 1 + F(511, 2**(h-b))
    assert (g*(f**c-1) + f**u-1) / 2**b < 16 and F(n*511, 2**h) < 16
    assert estimate < TAIL and F(3**16, 512**LIMIT) < F(TAIL)
    return pi, pg, w


def evaluate(curve, prec):
    with localcontext() as ctx:
        ctx.prec = prec
        pi, pg, w = laws(prec)
        c = [decimal(x) for x in curve]
        # These helpers set their own local context using routing.PREC too.
        original = routing.PREC
        try:
            routing.PREC = prec
            sigma = routing.coverage(pi, c)
            delta = routing.change(w, c)
            direct = routing.coverage(pg, c) - sigma
        finally:
            routing.PREC = original
        assert abs(delta - direct) < TAIL
        assert TAIL < min(sigma, abs(delta)) * D("1e-6")
        shares = [w[r] * decimal(routing.second(curve, r)) / delta for r in range(4)]
        return [sigma, delta, (1 + delta/sigma).ln() / D(2).ln()] + shares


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
