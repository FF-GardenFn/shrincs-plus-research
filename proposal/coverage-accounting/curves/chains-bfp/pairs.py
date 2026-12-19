"""Two accepted histories on large trees, by expanding the union at each target leaf."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial

from counts import above, split, support_total, supports


@lru_cache(None)
def depth_pairs(k, c, E):
    """Depth weights for fixed sets A,B with union the entire target."""
    subsets = [(a, b) for a in range(k + 1) for b in range(a, k + 1) if a + b >= k]
    weights = Counter()
    for depths in combinations_with_replacement(range(c + 1), k):
        if sum(depths) != E:
            continue
        mult = factorial(k)
        for n in Counter(depths).values():
            mult //= factorial(n)
        # Sum over masks first. Symmetry gives the same count for each
        # fixed pair of masks of the given sizes and with full union.
        all_bits = (1 << k) - 1
        sizes = [bin(u).count('1') for u in range(1 << k)]
        ways = [above(k, c, E, tuple(d for j, d in enumerate(depths) if (u >> j) & 1))
                for u in range(1 << k)]
        for u, x in enumerate(ways):
            a = sizes[u]
            common = u
            while True:
                v = (all_bits ^ u) | common
                b = sizes[v]
                if a <= b:
                    weights[a, b] += mult * x * ways[v]
                if not common:
                    break
                common = (common - 1) & u
    answer = {}
    for a, b in subsets:
        scale = comb(k, a) * comb(a, a + b - k)
        w, rem = divmod(weights[a, b], scale)
        assert not rem
        answer[a, b] = answer[b, a] = (-1)**(a + b - k) * w
    above.cache_clear()
    return answer


def coordinate_pairs(p):
    """Counts indexed by target cost and the two history costs, target bucket fixed."""
    t, k = p.t, p.k
    base = supports(t, k)
    lo, hi = base[0][0], base[-1][0]
    n = hi - lo + 1
    depth = depth_pairs(k, p.c, p.E)
    # A profile lists sizes of maximal untouched subtrees. Its complement
    # consists of the required leaves. Store multiplicities as base-(t+1) digits.
    digits = {}

    def unit(size):
        if size not in digits:
            digits[size] = (t + 1)**len(digits)
        return digits[size]

    def merge(size, j):
        a = split(size)
        b = size - a
        empty_l, empty_r, empty = unit(a), unit(b), unit(size)
        for i in range(j + 1):
            if a == b and i > j - i:
                break
            mult = 2 if a == b and i != j - i else 1
            extra = int(i == 0 or i == j)
            left, right = profiles(a, i), profiles(b, j - i)
            for (m, u, v), x in left.items():
                r = x * mult
                for (l, w, z), y in right.items():
                    A = empty if u == empty_l and w == empty_r else u + w
                    B = empty if v == empty_l and z == empty_r else v + z
                    yield (m + l + extra, A, B), r * y

    @lru_cache(None)
    def profiles(size, j):
        if j > size:
            return {}
        if j == 0:
            return {(0, unit(size), unit(size)): 1}
        if size == 1:
            return {(0, 0, unit(1)): 1, (0, unit(1), 0): 1, (0, 0, 0): 1}
        ans = Counter()
        for key, mult in merge(size, j):
            ans[key] += mult
        return ans

    @lru_cache(None)
    def extend(parts, free):
        """Complete a containing support by selecting 'free' additional leaves."""
        if not parts:
            return ((0, 1),) if not free else ()
        count = Counter()
        for q in range(min(parts[-1], free) + 1):
            for m, x in supports(parts[-1], q):
                for l, y in extend(parts[:-1], free - q):
                    count[m + l + int(q == 0)] += x * y
        return tuple(count.items())

    # Two history polynomials are combined by an outer product. Accumulate
    # the second one in a single integer, with enough bits for the whole sum.
    width = (comb(t, k) * 3**k * p.N**3 * p.B**2 * comb(t, k)**2).bit_length() + 1
    mask = (1 << width) - 1

    @lru_cache(None)
    def choices(code):
        parts = tuple(sorted(size for size, digit in digits.items()
                             for _ in range((code // digit) % (t + 1))))
        j = t - sum(parts)
        factor = p.B if j == 0 else 1
        values = tuple((m-lo, x * factor) for m, x in extend(parts, k-j))
        assert sum(x for _, x in values) == factor * comb(t-j, k-j)
        return j, values, sum(x << (width * m) for m, x in values)

    sums = Counter()
    total = 0
    for (m, u, v), count in merge(t, k):
        total += count
        if u > v:
            continue
        a = choices(u)[0]
        b, _, packed = choices(v)
        sums[m - lo, u] += count * depth[a, b] * packed * (2 if u != v else 1)
    assert total == comb(t, k) * 3**k
    profiles.cache_clear()
    rows = [[0] * n for _ in range(n)]
    for (m, u), coefficient in sums.items():
        for i, x in choices(u)[1]:
            rows[m][i] += x * coefficient
    # We retained unordered profiles, doubling unequal ones. Symmetrise.
    result = {}
    for m in range(n):
        square = []
        for packed in rows[m]:
            line = []
            for _ in range(n):
                value = packed & mask
                if value >> (width-1):
                    value -= mask + 1
                line.append(value)
                packed = (packed - value) >> width
            assert not packed
            square.append(line)
        for i in range(n):
            for j in range(n):
                value, rem = divmod(square[i][j] + square[j][i], 2)
                assert value >= 0 and not rem
                if value:
                    result[m, i, j] = value
    return result


def pair_block(p, s, L, cube):
    """Enforce each of the three budgets in a product of s coordinate counts."""
    slack = L - s * supports(p.t, p.k)[0][0]
    assert slack >= 0
    rows = Counter()
    # No coefficient of a partial product exceeds the total mass.
    width = (sum(cube.values())**s).bit_length()
    for (m, i, j), x in cube.items():
        if max(m, i, j) <= slack:
            rows[m, i] += x << (j * width)
    limit = (1 << ((slack + 1) * width)) - 1

    def square(a):
        items = list(a.items())
        result = Counter()
        for ix, ((m, i), x) in enumerate(items):
            if 2 * max(m, i) <= slack:
                result[2*m, 2*i] += x * x
            for (l, j), y in items[:ix]:
                if m + l <= slack and i + j <= slack:
                    result[m+l, i+j] += 2 * x * y
        return {key: v & limit for key, v in result.items() if v & limit}

    # The last coordinate receives whatever remains in each budget.
    assert s in (1, 2, 3, 4, 5)
    prefix = {(0, 0): 1} if s == 1 else rows
    for _ in range((s - 1).bit_length() - 1):
        prefix = square(prefix)
    if s == 4:
        rows = Counter(prefix)  # two coordinates on each side
    field = (1 << width) - 1
    units = limit // field
    partial = {}
    total = 0
    for m in range(slack + 1):
        for i in range(slack + 1):
            acc = rows[m, i] + partial.get((m-1, i), 0) + partial.get((m, i-1), 0)
            acc -= partial.get((m-1, i-1), 0)
            partial[m, i] = acc
            total += acc * prefix.get((slack-m, slack-i), 0)
    successes = (total * units >> (slack * width)) & field
    return Fraction(successes, p.D**s * (support_total(p, s, L) * (p.B * p.N)**s)**2)
