"""Check the saved third moments by imposing the four budgets after summing over marks."""
from collections import Counter
from fractions import Fraction
from itertools import product

from counts import support_total, supports
from exact import signed_parts


def tensor(terms):
    """The entries are indexed by one target cost and three history costs."""
    parts = list(signed_parts(terms))
    n = len(parts[0][1])
    width = sum(sum(y) * sum(h)**3 for _, h, y, _ in parts).bit_length()
    mask = (1 << width) - 1
    packed = Counter()
    for _, h, y, sign in parts:
        # Distinct digit positions for each (target, last history) cost pair.
        v = sign * sum(x << (width * n * m) for m, x in enumerate(y))
        v *= sum(x << (width * m) for m, x in enumerate(h))
        for i, x in enumerate(h):
            for j in range(i + 1):
                packed[i, j] += v * (x * h[j])
    result = {}
    for (i, j), v in packed.items():
        assert v >= 0
        for m in range(n):
            for l in range(n):
                x = v & mask
                v >>= width
                if x:
                    result[m, i, j, l] = result[m, j, i, l] = x
        assert not v
    return result


def triple_block(p, s, L, counts):
    """Multiply the cost polynomials, truncating each axis separately."""
    slack = L - s * supports(p.t, p.k)[0][0]
    width = (sum(counts.values())**s).bit_length()
    mask = (1 << ((slack + 1)*width)) - 1
    entries = Counter()
    for (m, i, j, l), x in counts.items():
        if max(m, i, j, l) <= slack:
            entries[m, i, j] += x << (width * l)

    def square(poly):
        items = list(poly.items())
        out = Counter()
        for idx, ((a, b, c), x) in enumerate(items):
            if 2 * max(a, b, c) <= slack:
                out[2*a, 2*b, 2*c] += x*x
            for (d, e, f), y in items[:idx]:
                if a+d <= slack and b+e <= slack and c+f <= slack:
                    out[a+d, b+e, c+f] += 2*x*y
        return {k: v & mask for k, v in out.items() if v & mask}

    assert 1 <= s <= 5
    left = {(0, 0, 0): 1} if s == 1 else entries
    if s >= 3:
        left = square(left)
    if s == 5:
        left = square(left)
    # Prefix sums in three axes, then a capped dot product in the last.
    right = Counter(left if s == 4 else entries)
    indices = list(product(range(slack + 1), repeat=3))
    for axis in range(3):
        for idx in indices:
            if idx[axis]:
                previous = idx[:axis] + (idx[axis]-1,) + idx[axis+1:]
                right[idx] += right[previous]
    total = sum(x * right[slack-a, slack-b, slack-c] for (a, b, c), x in left.items())
    field = (1 << width) - 1
    successes = (total * (mask // field) >> (slack * width)) & field
    return Fraction(successes, p.D**s * (support_total(p, s, L) * (p.B*p.N)**s)**3)
