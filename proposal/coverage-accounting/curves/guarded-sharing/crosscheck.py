"""Independent counts for the plain example and the 128f row of Table 5.

The only inputs are the paper parameters and the routing experiment. These
checks use union of supply masks and direct polynomial multiplication.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb


def plain():
    """List all guards for every route, then test all targets against each pool."""
    routes = list(product(range(4), range(2), range(2), range(2)))
    guards = [frozenset((i, path[i], path[i + 1]) for i in range(3)) for path in routes]
    values = []
    for r in range(4):
        successes = 0
        for histories in product(guards, repeat=r):
            seen = frozenset().union(*histories)
            successes += sum(goal <= seen for goal in guards)
        values.append(F(successes, len(guards) ** (r + 1)))
    return values


def local_counts(limit):
    """128f, target slot 00. Count covered assignments by outgoing visits.

    A bit marks a supplied opening, in order from top sibling to guard.
    The target code is summed over. Every history here visits the owner.
    """
    codes = list(product(range(2), range(2), range(3)))
    codes = [e for e in codes if sum(e) == 2]
    assert len(codes) == 4
    good = [[0] * (m + 1) for m in range(limit + 1)]
    for goal in codes:
        moves = Counter()
        for x, code in product(range(4), codes):
            # A path into the other half supplies the top sibling. Slot 01
            # supplies the bottom sibling and can help on the common edge.
            if x >= 2:
                mask = 1
            elif x == 1:
                mask = 2 | int(code[0] >= goal[0])
            else:
                mask = sum(1 << j for j in range(3) if code[j] >= goal[j])
            moves[x == 0, mask] += 1
        states = {(0, 0): 1}
        for m in range(1, limit + 1):
            nxt = Counter()
            for (v, mask), ways in states.items():
                for (hit, added), count in moves.items():
                    nxt[v + hit, mask | added] += ways * count
            states = nxt
            assert sum(states.values()) == 16 ** m
            for v in range(1, m + 1):
                good[m][v] += states[v, 7]
    return good


def exact_128f(limit):
    """Count suffix completions backward, then average over the bucket choices."""
    good = local_counts(limit)
    # A history away from the target owner enters the next one in four of
    # its sixteen slot/code choices. Cache the binomial counts, including
    # for the four equiprobable initial owners (without code choices).
    owner = [[comb(n, j) * 3 ** (n - j) for j in range(n + 1)]
             for n in range(limit + 1)]
    child = [F(0)]
    for n in range(1, limit + 1):
        future = [1] * (n + 1)
        for _ in range(5):
            result = [0]
            for m in range(1, n + 1):
                incoming = owner[n - m]
                ways = sum(good[m][v] * sum(a * future[v + j] for j, a in enumerate(incoming))
                           for v in range(1, m + 1))
                result.append(ways * 4 ** (n - m))
            future = result
        num = sum(a * w for a, w in zip(owner[n], future))
        child.append(F(num, 4 ** n * (4 * 16 ** n) ** 5))
    # U = (2 * 4 * 16**5)**7 is a power of two, so the rank test always passes.
    tau = F(7 * 2 ** 21, 2 ** 32)
    return [tau * (sum(comb(r, n) * child[n] for n in range(r + 1)) / 2 ** r) ** 7
            for r in range(limit + 1)]


def routing_ratio(values, precision):
    """Direct expectations from truncated products, without routing weights."""
    with localcontext() as context:
        context.prec = precision
        size = len(values)

        def multiply(a, b):
            result = [D(0)] * min(size, len(a) + len(b) - 1)
            for j, left in enumerate(a):
                for k, right in enumerate(b[:size - j]):
                    result[j + k] += left * right
            return result

        def power(a, n):
            result = [D(1)]
            while n:
                if n & 1:
                    result = multiply(result, a)
                n //= 2
                if n:
                    a = multiply(a, a)
            return result

        def block(length):
            hit = D(1) / 2 ** 36
            poly = [x / 512 for x in power([1 - hit, hit], length)]
            poly[0] += D(511) / 512
            return poly

        hit = D(1) / 2 ** 45
        single = power([1 - hit, hit], 2 ** 40)
        groups, last = divmod(2 ** 40, 20)
        shared = multiply(power(block(20), groups), block(last))

        def mean(law):
            return sum(p * c.numerator / c.denominator for p, c in zip(law, values))

        return (mean(shared) / mean(single)).ln() / D(2).ln()
