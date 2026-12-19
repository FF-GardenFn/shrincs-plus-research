"""Compare the supplied series with binary powering and full PGF evaluations."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path
import sys

from bounds import certificate, point, profile, tail_cap
from experiment import fors, full_changes, group, multiply, pgfs, power, quotient, second

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import routing

DRAFT = (2 ** 40, 45, 9, 20)
FEW = (512 * DRAFT[3],) + DRAFT[1:]
A, K = 13, 10
CUTOFF, X = 41, 1024
PRECISIONS = (routing.PREC, 280)
TOLERANCE = D('1e-60')


def decimal(value):
    return D(value.numerator) / value.denominator


def blocks(params):
    N, _, _, c = params
    n, rem = divmod(N, c)
    return [(c, n)] + ([(rem, 1)] if rem else [])


def powered(parts, p, B, m):
    """A second coefficient computation by truncated polynomial products."""
    pi = pg = [D(1)]
    for c, n in parts:
        plain, shared = group(c, p, B)
        pi = multiply(pi, power(plain, n, m), m)
        pg = multiply(pg, power(shared, n, m), m)
    return pi, pg, quotient(pi, pg)


def full_prefix(sizes, h, plain, shared):
    """Compare the supplied b=h series to enumerated laws and exact weights."""
    params = (sum(sizes), h, h, sizes[0])
    assert h > 0 and blocks(params) == [(size, 1) for size in sizes]
    exact = (plain, shared, quotient(plain, shared)[:-2])
    series = routing.laws(*params)
    with localcontext() as ctx:
        ctx.prec = PRECISIONS[-1]
        other = powered(blocks(params), D(2) ** -h, 2 ** h, sum(sizes) + 1)
        for law, first, second_law in zip(exact, series, other):
            assert len(first) >= len(law) and len(second_law) >= len(law)
            for truth, x, y in zip(law, first, second_law):
                assert abs(x - decimal(truth)) <= TOLERANCE
                assert abs(y - decimal(truth)) <= TOLERANCE
        assert routing.pair_mass(*params) == decimal(sum(exact[-1]))


def evaluate(params, model, points, diffs, x, precision):
    parts = blocks(params)
    m = len(points)
    with localcontext() as ctx:
        ctx.prec = precision
        p, B, mass = decimal(model.p), model.B, decimal(model.mass)
        if precision == routing.PREC:
            pi, pg, w = routing.laws(*params)
            assert mass == routing.pair_mass(*params)
        else:
            pi, pg, w = powered(parts, p, B, m)
        assert min(pi[:m]) > 0 and min(pg[:m]) > 0 and min(w[:m]) > 0
        miss = 1 - D(2) ** -A
        delta, approx = full_changes(parts, p, B, mass, miss, K)
        assert delta > 0
        lhs = abs(delta - approx)
        pi_x, pg_x = pgfs(parts, p, B, D(x))
        tail = ((pg_x - pi_x) / (x - 1) ** 2 + mass * pi_x) / D(x) ** m
        assert 0 < tail <= decimal(tail_cap(model, m, x))
        d2 = [decimal(d) for d in diffs]
        weighted = sum(w[r] * d2[r] for r in range(m))
        independent = mass * sum(pi[r] * d2[r] for r in range(m))
        assert abs(delta - weighted) + abs(approx - independent) <= tail
        values = dict(mass=mass, delta=delta, approx=approx, relative=lhs / delta, lhs=lhs, tail=tail)
        for r, pt in enumerate(points):
            rho = w[r] / (mass * pi[r])
            values['rho', r] = rho
            values['deviation', r] = rho - 1
            values['first', r] = decimal(pt.first)
            values['gap', r] = abs(rho - 1 - decimal(pt.first))
            if pt.error is not None:
                assert abs(rho - 1 - decimal(pt.finite)) <= decimal(pt.error)
                assert values['gap', r] <= decimal(pt.residual)
                assert abs(rho - 1) <= decimal(pt.epsilon)
                values['residual', r] = decimal(pt.residual)
                values['epsilon', r] = decimal(pt.epsilon)
        if all(pt.error is not None for pt in points):
            head = mass * sum(pi[r] * decimal(pt.epsilon) * abs(d2[r]) for r, pt in enumerate(points))
            values.update(head=head, rhs=head + tail)
            assert lhs <= head + tail
        return values


def example(params, m, x):
    _, h, b, _ = params
    model = profile(blocks(params), h, b)
    points = [point(model, r) for r in range(m)]
    curve = [fors(1 - F(1, 2 ** A), K, r) for r in range(m + 2)]
    diffs = [second(curve, r) for r in range(m)]
    low, high = [evaluate(params, model, points, diffs, x, prec) for prec in PRECISIONS]
    assert low.keys() == high.keys()
    with localcontext() as ctx:
        ctx.prec = PRECISIONS[-1]
        for key, result in low.items():
            assert abs(result - high[key]) <= abs(high[key]) * TOLERANCE, key
            # Also check agreement after rounding to all displayed precisions.
            for spec in (".10e", ".12e", ".10f", ".19f"):
                assert format(result, spec) == format(high[key], spec), (key, spec)
    return model, points, diffs, high


def draft():
    model, points, diffs, values = example(DRAFT, CUTOFF, X)
    assert all(pt.theta < 1 for pt in points)
    absolute, relative = certificate(model, points, diffs, X)
    assert F(values['rhs']) < absolute and F(values['relative']) < relative
    return values, points, absolute, relative


def few():
    # Only the first three positive counts are needed for this counterexample.
    _, _, _, values = example(FEW, 4, 2 ** 30)
    assert values['rho', 3] > 4 and values['gap', 3] > 1
    return values
