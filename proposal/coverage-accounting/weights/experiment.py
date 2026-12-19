"""Finite polynomials and the two full expectations for a FORS curve."""

from itertools import accumulate
from math import comb


def multiply(a, b, limit=None):
    if not a or not b:
        return []
    length = len(a) + len(b) - 1
    if limit is not None:
        length = min(limit, length)
    coeffs = [0] * length
    for j, x in enumerate(a[:length]):
        for k, y in enumerate(b[:length - j]):
            coeffs[j + k] += x * y
    return coeffs


def power(a, n, limit=None):
    """Binary powering, optionally keeping only coefficients below limit."""
    result = [1]
    while n:
        if n % 2:
            result = multiply(result, a, limit)
        n //= 2
        if n:
            a = multiply(a, a, limit)
    return result


def group(c, p, B):
    """Coefficient lists in independent, grouped order. p is rational or decimal."""
    q = B * p
    shared = power([1 - q, q], c)
    shared[0] += B - 1
    return power([1 - p, p], c), [v / B for v in shared]


def quotient(plain, shared):
    """Prefix sums twice, including the last two zero coefficients for complete laws."""
    assert len(plain) == len(shared)
    return list(accumulate(accumulate(y - x for x, y in zip(plain, shared))))


def pgfs(blocks, p, B, z):
    """Evaluate both PGFs without truncation."""
    plain = shared = 1
    for c, n in blocks:
        f = 1 + p * (z - 1)
        g = 1 + ((1 + B * p * (z - 1)) ** c - 1) / B
        plain *= f ** (c * n)
        shared *= g ** n
    return plain, shared


def fors(miss, k, r):
    return (1 - miss ** r) ** k


def second(curve, r):
    return curve[r + 2] - 2 * curve[r + 1] + curve[r]


def full_changes(blocks, p, B, mass, miss, k):
    """Binomial expansion of the curve. Includes R=N-1,N in the approximation."""
    change = approximation = 0
    for j in range(k + 1):
        z = miss ** j
        coeff = (-1) ** j * comb(k, j)
        plain, shared = pgfs(blocks, p, B, z)
        change += coeff * (shared - plain)
        approximation += coeff * (z - 1) ** 2 * plain
    return change, mass * approximation
