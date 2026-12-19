"""Rational parameters, pointwise errors and a finite coverage certificate."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil, comb
from typing import Optional


@dataclass(frozen=True)
class Profile:
    N: int
    largest: int
    p: F
    B: int
    nu: int
    alpha: F
    beta: F

    @property
    def mass(self):
        return self.p ** 2 * self.nu


def profile(blocks, h, b):
    """blocks contains (size, multiplicity) pairs, including any final group."""
    blocks = [(c, n) for c, n in blocks if n and c]
    N = sum(n * c for c, n in blocks)
    pairs = sum(n * comb(c, 2) for c, n in blocks)
    triples = sum(n * comb(c, 3) for c, n in blocks)
    squares = sum(n * comb(c, 2) ** 2 for c, n in blocks)
    assert 1 <= b <= h and pairs > 0
    B = 2 ** b
    return Profile(N, max(c for c, n in blocks), F(1, 2 ** h), B, (B - 1) * pairs,
                   F((B - 2) * triples, pairs), F((B - 1) * (pairs ** 2 - squares), 2 * pairs))


@dataclass(frozen=True)
class Point:
    k1: F
    k2: F
    ell: F
    theta: F
    finite: F
    first: F
    error: Optional[F]

    @property
    def epsilon(self):
        assert self.error is not None
        return abs(self.finite) + self.error

    @property
    def residual(self):
        assert self.error is not None
        return abs(self.finite - self.first) + self.error


def point(model, r):
    """The two leading contributions, their large-n form and the geometric bound."""
    N, p = model.N, model.p
    assert 0 <= r <= N
    u = r - N * p
    k1 = u / (N * (1 - p))
    k2 = (u ** 2 - r + 2 * r * p - N * p ** 2) / (N * (N - 1) * (1 - p) ** 2)
    ell = (r + (N - r) * p / (1 - p)) / N
    theta = (model.B - 1) * (model.largest - 2) * ell / 3 + model.nu * ell ** 2 / 2
    finite = (model.alpha - 2) * k1 + model.beta * k2
    first = (model.alpha - 2) * u / N + model.nu * (u ** 2 - r) / (2 * N ** 2)
    error = (ell + theta) ** 2 / (1 - theta) if theta < 1 else None
    return Point(k1, k2, ell, theta, finite, first, error)


def binomial_bracket(N, p, r):
    """Bound the probability of no more hits after selecting r hits."""
    t = N - r
    scale = comb(N, r) * p ** r
    return scale * (1 - t * p), scale * (1 - t * p + comb(t, 2) * p ** 2)


def tail_cap(model, m, x):
    """Rational upper bound for (W(x) + M G_i(x)) / x^m, x an integer > 1."""
    assert x > 1
    y = 1 + model.B * model.p * (x - 1)
    exponent = ceil(model.N * model.p * (x - 1) * y ** (model.largest - 1))
    return F(3 ** exponent, x ** m) * (F(1, (x - 1) ** 2) + model.mass)


def certificate(model, points, differences, x):
    """Assume |second difference| <= 1 everywhere and nonnegative retained terms."""
    m = len(points)
    assert m == len(differences) and all(d >= 0 for d in differences)
    cap = tail_cap(model, m, x)
    lower = F(0)
    upper = F(0)
    for r, (pt, d) in enumerate(zip(points, differences)):
        lo, hi = binomial_bracket(model.N, model.p, r)
        lower += model.mass * lo * d
        upper += model.mass * hi * pt.epsilon * d
    # The same cap also covers the omitted part of the independent approximation.
    absolute = upper + cap
    change_lower = lower - cap - absolute
    assert change_lower > 0
    return absolute, absolute / change_lower
