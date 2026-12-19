"""The exact initial values and Theorem 1 constrain the remaining values jointly."""
from fractions import Fraction as F
from math import comb


def active(values, q):
    """Invert the triangular sum over histories with at least one matching bucket."""
    weights = []
    for r, x in enumerate(values):
        a = x - sum(comb(r, j)*q**(r - j)*w for j, w in enumerate(weights))
        assert a >= 0
        weights.append(a)
    return weights


def envelope(p, known, upper):
    """Separate bounds for C and its second differences, all rational."""
    q = F(p.D - 1, p.D)**p.K
    fixed, limits = active(known, q), active(upper, q)
    assert all(x <= u for x, u in zip(fixed, limits))
    powers = [q**i for i in range(len(upper))]

    def coefficient(r, j):
        if j > r:
            return 0
        return comb(r, j) * powers[r - j]

    def interval(r, second):
        lo = hi = 0
        for j in range(r + (3 if second else 1)):
            x = coefficient(r, j)
            if second:
                x += coefficient(r + 2, j) - 2*coefficient(r + 1, j)
            if j < len(fixed):
                lo += x * fixed[j]
                hi += x * fixed[j]
            elif x < 0:
                lo += x * limits[j]
            else:
                hi += x * limits[j]
        return lo, hi

    C = [interval(r, False) for r in range(len(upper))]
    second = [interval(r, True) for r in range(len(upper) - 2)]
    assert all(0 <= a <= b <= u for (a, b), u in zip(C, upper))
    assert all(a == b == x for (a, b), x in zip(C, known))
    return C, second
