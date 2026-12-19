"""Integer generating polynomials for left-filled Octopus authentication sizes."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb


def split(t):
    """Subtree leaf counts after expanding the leftmost nodes of the last full level."""
    if t == 2:
        return 1, 1
    half = 1 << ((t - 1).bit_length() - 2)
    left = min(2*half, t - half)
    return left, t - left


def product(a, b, cap):
    """Polynomial product truncated after degree cap."""
    result = [0] * min(cap + 1, len(a) + len(b) - 1)
    for i, x in enumerate(a[:len(result)]):
        if x:
            for j, y in enumerate(b[:len(result) - i]):
                result[i + j] += x * y
    return tuple(result)


def mass(polys, cap):
    result = (1,)
    for poly in polys:
        result = product(result, poly, cap)
    return sum(result)


def join(left, right, limit):
    """Polynomials by selected count. A node with one active child costs one."""
    out = []
    for j in range(min(limit, len(left) + len(right) - 2) + 1):
        row = Counter()
        for i in range(max(0, j - len(right) + 1), min(j + 1, len(left))):
            extra = int(j != 0 and i in (0, j))
            for u, x in enumerate(left[i]):
                if x:
                    for v, y in enumerate(right[j - i]):
                        if y:
                            row[u + v + extra] += x*y
        out.append(tuple(row[s] for s in range(max(row, default=-1) + 1)))
    return tuple(out)


@lru_cache(None)
def sizes(t, k):
    if t == 1:
        return ((1,), (1,))
    a, b = split(t)
    out = join(sizes(a, k), sizes(b, k), k)
    assert all(sum(poly) == comb(t, j) for j, poly in enumerate(out))
    return out


@lru_cache(None)
def accepted(p):
    """Number of accepted subset tuples with bucket labels fixed."""
    return mass([sizes(p.t, p.k)[p.k]] * p.K, p.budget)


def rate(p):
    return Fraction(accepted(p), p.n**p.K)
