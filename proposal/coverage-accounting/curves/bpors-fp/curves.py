"""Raw histories and the pointwise upper bound, indexed by bottom-key visits."""
from fractions import Fraction
from functools import lru_cache
from math import comb


def child_count(t, k, m):
    """Ordered m-tuples of k-subsets covering a fixed target k-subset."""
    return sum((-1)**j * comb(k, j) * comb(t - j, k)**m for j in range(k + 1))


def capacity_count(t, k, m):
    """Number of possible targets in a union of the largest permitted size."""
    return comb(min(k * m, t), k)


@lru_cache(None)
def independent_curves(K, B, t, k, length):
    """Exact counts. A common denominator for the child and bucket choices."""
    D, n = 1 << B, comb(t, k)
    raw, bound = [], []
    for r in range(length):
        covered = sum((-1)**j * comb(k, j) * ((D - 1)*n + comb(t - j, k))**r
                      for j in range(k + 1))
        upper = sum(comb(r, m) * (D - 1)**(r - m) * capacity_count(t, k, m)
                    for m in range(r + 1))
        raw.append(Fraction(covered, (D*n)**r)**K)
        bound.append(Fraction(upper, D**r * n)**K)
        assert 0 <= raw[-1] <= bound[-1] <= 1
    return raw, bound
