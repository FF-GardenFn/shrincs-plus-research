"""Inclusion and exclusion, grouped by the statistics of a forbidden leaf set."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod

from octopus import accepted, join, mass, sizes, split


@lru_cache(None)
def profiles(t, k, max_marks=None):
    """Group S by |S| and two arrays of polynomials, each indexed by subset size.

    contain counts selected subsets containing S. avoid counts those disjoint
    from S. Identical data at a subtree can be combined before moving upward.
    """
    if max_marks is None:
        max_marks = k
    if t == 1:
        both = ((1,), (1,))
        return [{(both, both): 1}, {(((), (1,)), ((1,), ())): 1}]
    a, b = split(t)
    result = [Counter() for _ in range(min(t, max_marks) + 1)]
    for i, left in enumerate(profiles(a, k, max_marks)):
        for j, right in enumerate(profiles(b, k, max_marks)[:max_marks - i + 1]):
            for (f, g), x in left.items():
                for (h, v), y in right.items():
                    result[i + j][join(f, h, k), join(g, v, k)] += x*y
    assert all(sum(row.values()) == comb(t, j) for j, row in enumerate(result))
    return result


@lru_cache(None)
def local_terms(t, k, D):
    """Signed multiplicity, target polynomial and one-history polynomial."""
    P = sizes(t, k)[k]
    terms = Counter()
    for j, row in enumerate(profiles(t, k)):
        for (contain, avoid), count in row.items():
            F, V = contain[k], avoid[k]
            assert sum(F) == comb(t - j, k - j) and sum(V) == comb(t - j, k)
            H = tuple((D - 1)*x + y for x, y in zip(P, V + (0,)*len(P)))
            terms[F, H] += (-1)**j * count
    return [(m, F, H) for (F, H), m in terms.items() if m]


def spectrum(p):
    """Two signed counts by avoidance multiplicity, with and without the target test."""
    local = local_terms(p.t, p.k, p.D)
    joint, ambient = Counter(), Counter()
    for indices in combinations_with_replacement(range(len(local)), p.K):
        mult = factorial(p.K) // prod(factorial(v) for v in Counter(indices).values())
        weights, targets, histories = zip(*(local[i] for i in indices))
        x = mult * prod(weights)
        h = mass(histories, p.budget)
        joint[h] += x * mass(targets, p.budget)
        ambient[h] += x * prod(map(sum, targets))
    return ({h: x for h, x in joint.items() if x},
            {h: x for h, x in ambient.items() if x})


def evaluate(p, counts, r):
    histories = accepted(p) * p.D**p.K
    return Fraction(sum(x * h**r for h, x in counts.items()), p.n**p.K * histories**r)
