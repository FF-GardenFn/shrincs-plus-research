"""Integer forms of (25)–(28) for each fixed history count."""
from fractions import Fraction as F
from math import comb

from local import last_row, numerators

KINDS = ("exact", "raw histories", "paper bound")


def child_count(s, rows):
    """Numerator over N^layers * child_space^n. Each transition has
    denominator t^n N^(n+1), including the target's independent code.
    """
    n = len(rows)
    a, b = (s.t - 1) * s.N, s.N
    vec = [comb(n, m) * (s.O - 1) ** (n - m) for m in range(1, n + 1)]
    for _ in range(s.layers - 1):
        # Sum vec[m] * row[m](x) * (a + b*x)^(n-m) by Horner's rule.
        # The exponents of x start at one. The extra factor handles a
        # history at a different owner, including its free code choice.
        new = []
        for scale, row in zip(vec, rows):
            new = [scale * value + a * lo + b * hi
                   for value, lo, hi in zip(row, new + [0], [0] + new)]
        vec = new
    # Final outgoing count is auxiliary, so evaluate at x=1.
    total = 0
    for scale, row in zip(vec, rows):
        total = total * (a + b) + scale * sum(row)
    return total


def bucket(s, values):
    """(27) with denominators cleared, then the coordinate power at fixed r."""
    r = len(values) - 1
    missed = (s.B - 1) * s.child_space
    top = sum(comb(r, j) * x * missed ** (r - j) for j, x in enumerate(values) if x)
    bottom = s.N ** s.layers * (s.B * s.child_space) ** r
    return F(top, bottom) ** s.K


def curves(s, limit, child_out=None):
    """Return probabilities at 0,...,limit. 'paper bound' uses the local
    grant on PDF p. 27, without truncating the count distribution here.
    """
    H = numerators(s.caps, s.E, limit)
    matrix, upper = [], []
    child, grant = [0], [0]
    raw, bound = [F(0)], [F(0)]
    for n in range(1, limit + 1):
        matrix.append(last_row(s, n, H, False))
        child.append(child_count(s, matrix))
        raw.append(bucket(s, child))
        if n <= s.cutoff or s.N == 1:
            upper.append(matrix[-1])
            grant.append(child[-1])
            bound.append(raw[-1])
        else:
            upper.append(last_row(s, n, H, True))
            grant.append(child_count(s, upper))
            bound.append(bucket(s, grant))
        assert raw[-2] <= raw[-1] <= bound[-1] <= 1 and bound[-2] <= bound[-1]
    if child_out is not None:
        child_out.extend(F(x, s.N ** s.layers * s.child_space ** n) for n, x in enumerate(child))
    assert raw[1] == F(1, s.U)
    return dict(zip(KINDS, ([s.tau * x for x in raw], raw, [s.tau * x for x in bound])))


def example(r):
    """Plain running example, Eq. (7), PDF p. 13."""
    return (1 - F(7, 8) ** r - 2 * F(3, 4) ** r + F(11, 16) ** r
            + F(21, 32) ** r + F(5, 8) ** r - F(9, 16) ** r)
