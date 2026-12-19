"""The unfiltered experiment and the paper's bound, evaluated separately."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial

from counts import above
from parameters import depth_count


@lru_cache(None)
def raw_terms(t, k, c, E):
    """Collect equal avoidance counts, using invariance under leaf permutations."""
    result = Counter()
    for j in range(k + 1):
        for d in combinations_with_replacement(range(c + 1), j):
            fill = depth_count(k - j, c, E - sum(d))
            if not fill:
                continue
            count = comb(k, j) * factorial(j) * fill
            for n in Counter(d).values():
                count //= factorial(n)
            # Number of matching child choices that serve at least one mark.
            hit = sum((-1)**(a+1) * comb(t - a, k - a)
                      * sum(above(k, c, E, sub) for sub in combinations(d, a))
                      for a in range(1, j + 1))
            result[hit] += (-1)**j * count
    assert sum(result.values()) == 0
    above.cache_clear()
    return tuple((hit, m) for hit, m in result.items() if m)


@lru_cache(None)
def raw_curve(p, end):
    """One coordinate, no pruning on either side."""
    total = [0] * (end + 1)
    for hit, weight in raw_terms(p.t, p.k, p.c, p.E):
        avoid = p.B * p.D - hit
        for r in range(end + 1):
            total[r] += weight
            weight *= avoid
    return tuple(Fraction(u, p.N * (p.B * p.D)**r) for r, u in enumerate(total))


@lru_cache(None)
def virtual(k, c, E):
    """P in §4.3. A state records selected copies, historical sum, target sum."""
    states = {(0, 0, 0): 1}
    for _ in range(k):
        new = Counter()
        for (a, f, z), v in states.items():
            for d in range(min(E - f, c) + 1):
                new[a, f + d, z] += v
                for u in range(d + 1):
                    new[a + 1, f + d, z + u] += v
        states = new
    return {(a, z): v for (a, f, z), v in states.items() if f == E}


def product_poly(left, right, k, E):
    out = Counter()
    for (i, a), u in left.items():
        for (j, b), v in right.items():
            if i + j <= k and a + b <= E:
                out[i + j, a + b] += u * v
    return out


def child_bounds(p, end):
    """Eq. (16) with P=N+U. Each U contributes a positive power of x."""
    U = virtual(p.k, p.c, p.E).copy()
    assert U.pop((0, 0)) == p.N
    power = {(0, 0): 1}
    coeff = []
    for j in range(1, p.k + 1):
        power = product_poly(power, U, p.k, p.E)
        coeff.append(power[p.k, p.E] * p.N**(p.k - j))
    den = p.D * p.N**p.k
    return [min(den, sum(comb(a, j) * x for j, x in enumerate(coeff, 1)))
            for a in range(end + 1)], den


@lru_cache(None)
def bound_curve(p, end):
    """Eq. (18) for one coordinate. Keep the cap inside the binomial average."""
    nums, den = child_bounds(p, end)
    return tuple(Fraction(sum(comb(r, a) * (p.B - 1)**(r-a) * nums[a] for a in range(r + 1)),
                          den * p.B**r) for r in range(end + 1))
