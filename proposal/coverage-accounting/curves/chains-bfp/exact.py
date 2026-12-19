"""Integer evaluation of Theorem 2, with coordinate permutations collected."""
from fractions import Fraction
from itertools import accumulate
from math import factorial

from counts import coordinate_terms, support_total, supports


def signed_parts(terms):
    """Split mixed signs if necessary, so every packed polynomial is nonnegative."""
    for h, y in terms.items():
        for sign in (1, -1):
            part = tuple(max(0, sign * x) for x in y)
            if any(part):
                yield next(i for i, x in enumerate(part) if x), h, part, sign


def packed_terms(p, s, L, terms):
    """A field wide enough for the entire product prevents all digit carries."""
    slack = L - s * supports(p.t, p.k)[0][0]
    assert slack >= 0
    rows = sorted(signed_parts(terms))
    widths = [max(sum(row[j]) for row in rows) ** s for j in (1, 2)]
    wh, wy = (n.bit_length() for n in widths)

    def pack(v, width):
        return sum(x << (i * width) for i, x in enumerate(v[:slack+1]))

    inner = [(cost, pack(h, wh), pack(y, wy), sign) for cost, h, y, sign in rows]

    def cumulative(v, width):
        return pack(tuple(accumulate(v + (0,) * slack)), width)

    last = [(cumulative(h, wh), cumulative(y, wy), sign)
            for cost, h, y, sign in rows]
    return slack, wh, wy, inner, last


def numerators(p, s, L, end, terms=None):
    """Return unnormalised ordered success counts, with target buckets fixed."""
    assert s >= 1 and end >= 0
    if terms is None:
        terms = coordinate_terms(p)
    slack, wh, wy, rows, last = packed_terms(p, s, L, terms)
    shift_h, shift_y = slack * wh, slack * wy
    mask_h, mask_y = (1 << wh) - 1, (1 << wy) - 1
    keep_h, keep_y = (1 << (shift_h + wh)) - 1, (1 << (shift_y + wy)) - 1
    totals = [0] * (end + 1)
    indices = range(1, end + 1)
    size = len(rows)
    visited = 0

    def extend(left, start, repeat, weight, budget, hp, yp):
        nonlocal visited
        if left > 1:
            for i in range(start, size):
                cost, h, y, sign = rows[i]
                if cost * left > budget:
                    break
                count = repeat + 1 if i == start else 1
                extend(left - 1, i, count, sign * (weight // count), budget - cost,
                       hp * h & keep_h, yp * y & keep_y)
            return

        # The last factor includes prefix sums. Extracting digit 'slack'
        # then sums coefficients through that degree in the original product.
        for i in range(start, size):
            h, y, sign = last[i]
            v = (yp * y >> shift_y) & mask_y
            if not v:  # Rows sorted by the first nonzero target coefficient.
                break
            a = (hp * h >> shift_h) & mask_h
            v *= sign * (weight // (repeat + 1) if i == start else weight)
            totals[0] += v
            for r in indices:
                v *= a
                totals[r] += v
            visited += 1

    extend(s, 0, 0, factorial(s), slack, 1, 1)
    assert totals[0] == 0
    if end:
        assert totals[1] == support_total(p, s, L) * p.N ** s
    return visited, totals


def normalize(p, s, L, totals):
    accepted = support_total(p, s, L) * (p.B * p.N)**s
    assert accepted > 0
    return [Fraction(v, p.D**s * accepted**r) for r, v in enumerate(totals)]


def block_curve(p, s, L, end):
    return normalize(p, s, L, numerators(p, s, L, end)[1])
