"""Support counts and the signed one-coordinate terms of Eqs. (28)-(31)."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb

from parameters import depth_count


def split(t):
    """Leaf count on the left when the last level fills from the left (§2.2)."""
    base = 1 << ((t - 1).bit_length() - 1)
    return min(base, t - base // 2)


@lru_cache(None)
def supports(t, k, required=()):
    """Pairs (m, count) for k-subsets containing all specified leaf indices."""
    if len(required) > k or k > t:
        return ()
    if k == 0 or t == 1:
        return ((0, 1),)
    a = split(t)
    left = tuple(u for u in required if u < a)
    right = tuple(u - a for u in required if u >= a)
    result = Counter()
    for j in range(len(left), k - len(right) + 1):
        extra = int(j == 0 or j == k)
        for m, x in supports(a, j, left):
            for n, y in supports(t - a, k - j, right):
                result[m + n + extra] += x * y
    return tuple(sorted(result.items()))


def support_total(p, s, L):
    """W in Eq. (26)."""
    base = supports(p.t, p.k)
    assert sum(v for m, v in base) == comb(p.t, p.k)
    row = {0: 1}
    for _ in range(s):
        new = Counter()
        for a, v in row.items():
            for b, w in base:
                if a + b <= L:
                    new[a + b] += v * w
        row = new
    return sum(row.values())


@lru_cache(None)
def above(k, c, E, thresholds):
    """Count full depth tuples meeting the specified lower bounds."""
    if E < 0 or E > k * c:
        return 0
    if not thresholds:
        return depth_count(k, c, E)
    return sum(above(k - 1, c, E - d, thresholds[1:])
               for d in range(thresholds[0], min(E, c) + 1))


def coordinate_terms(p):
    """Group T by its vector of history counts. Entries start at the minimum m.

    For each subset U of T, count supports containing U and multiply by
    the number of depth assignments supplying U. Inclusion-exclusion over U
    counts matching histories avoiding T. Other buckets are unrestricted.
    """
    t, k, c, E = p.t, p.k, p.c, p.E
    base = supports(t, k)
    lo, hi = base[0][0], base[-1][0]
    other = [0] * (hi + 1)
    for m, v in base:
        other[m] = (p.B - 1) * p.N * v
    result = {}
    for j in range(k + 1):
        subsets = [u for d in range(j + 1) for u in combinations(range(j), d)]
        shapes = Counter(tuple(supports(t, k, tuple(leaves[i] for i in u)) for u in subsets)
                         for leaves in combinations(range(t), j))
        assignments = []
        for depths in product(range(min(c, E) + 1), repeat=j):
            ways = depth_count(k - j, c, E - sum(depths))
            if ways:
                factors = tuple((-1)**len(u) * above(k, c, E, tuple(sorted(depths[i] for i in u)))
                                for u in subsets)
                assignments.append(((-1)**j * ways, factors))
        for shape, mult in shapes.items():
            for w, factors in assignments:
                hist = other.copy()
                for polynomial, factor in zip(shape, factors):
                    for m, v in polynomial:
                        hist[m] += factor * v
                key = tuple(hist[lo:])
                if key not in result:
                    result[key] = [0] * (hi - lo + 1)
                for m, v in shape[-1]:
                    result[key][m - lo] += mult * w * v
    assert all(min(h) >= 0 for h in result)
    return {h: tuple(v) for h, v in result.items() if any(v)}
