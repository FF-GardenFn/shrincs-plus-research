"""Integer local coverage counts, Ren and Yu, §5.3, PDF pp. 21–22."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb

from parameters import coefficient


def histogram(caps, total):
    """Signed multiplicities h[a,d] in (24). Terms with a=0 vanish for v>=1."""
    L = len(caps) - 1
    counts = Counter()

    @lru_cache(None)
    def size(bounds):
        # Permute only for coefficient extraction. Depth order matters for D.
        return coefficient(tuple(sorted(bounds)), total)

    def extend(j, bounds, a, d, sign):
        # The previous positions fix S below index j. Their restricted
        # codebook size is a. Divergences at earlier positions contribute d.
        if j == L:
            counts[a, d] += sign
            if e[j]:
                fewer = size(bounds[:j] + (e[j] - 1,))
                if fewer:
                    counts[fewer, d] -= sign
            return
        extend(j + 1, bounds, a, d + (a << (L - j - 1)), sign)
        if e[j]:
            restricted = bounds[:j] + (e[j] - 1,) + bounds[j + 1:]
            fewer = size(restricted)
            if fewer:
                extend(j + 1, restricted, fewer, d, -sign)

    N = size(caps)
    seen = 0
    for e in product(*(range(c + 1) for c in caps)):
        if sum(e) == total:
            seen += 1
            extend(0, caps, N, 0, 1)
    assert N == seen
    return {key: h for key, h in counts.items() if h}


@lru_cache(None)
def numerators(caps, total, limit):
    """H[m][v] / (N**(m+1) * (t-1)**(m-v)) is f(m,v), including v=0."""
    groups = defaultdict(list)
    for (a, d), h in histogram(caps, total).items():
        groups[a].append((d, h))
    H = [[0] * (m + 1) for m in range(limit + 1)]
    for a, terms in groups.items():
        # First sum h d^i at fixed a, where i counts different-slot visits.
        moments = [0] * limit
        for d, h in terms:
            for i in range(limit):
                moments[i] += h
                h *= d
        power = 1
        for v in range(1, limit + 1):
            power *= a
            for i in range(limit + 1 - v):
                H[v + i][v] += power * moments[i]
    N = coefficient(caps, total)
    t = 1 << (len(caps) - 1)
    assert H[1][1] == N
    for m, row in enumerate(H):
        for v, value in enumerate(row):
            assert 0 <= value <= N ** (m + 1) * (t - 1) ** (m - v)
    return H


def last_row(s, m, H, relaxed):
    """Transition numerators when every child history visits the owner."""
    if relaxed and m > s.cutoff:
        row = [0] + [s.N ** (m + 1) * (s.t - 1) ** (m - v) for v in range(1, m + 1)]
    else:
        row = H[m]
    return [comb(m, v) * row[v] for v in range(1, m + 1)]
