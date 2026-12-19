"""Independent enumeration of histories, raw targets and virtual copies on small trees."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from comparisons import bound_curve, child_bounds, raw_curve
from counts import coordinate_terms, support_total, supports
from exact import block_curve
from pairs import coordinate_pairs, pair_block
from parameters import Child
from triples import tensor, triple_block

TOY = Child(0, 4, 2, 1, 1)


def paths(t):
    d = (t - 1).bit_length() - 1
    result = []
    for i in range(1 << d):
        parent = format(i, f'0{d}b') if d else ''
        if i < t - (1 << d):
            result.extend([parent + '0', parent + '1'])
        else:
            result.append(parent)
    return result


def cost(leaves):
    active = {u[:j] for u in leaves for j in range(1, len(u) + 1)}
    return sum((u[:-1] + str(1 - int(u[-1]))) not in active for u in active)


def tuples(p):
    return [v for v in product(range(p.c + 1), repeat=p.k) if sum(v) == p.E]


def space(p, s):
    tree = paths(p.t)
    depths = tuples(p)
    assert len(depths) == p.N
    values = []
    counts = Counter()
    for support in combinations(tree, p.k):
        m = cost(support)
        counts[m] += 1
        for b, d in product(range(p.B), depths):
            values.append((m, tuple(zip([b]*p.k, support, d))))
    assert sorted(counts.items()) == list(supports(p.t, p.k))
    for coords in product(values, repeat=s):
        yield sum(x for x, _ in coords), tuple((a, b, u, d) for a, (_, items) in enumerate(coords)
                                               for b, u, d in items)


def direct(p, s, L, end, equal=False):
    """Bit j of a mask refers to the j-th raw target. Keep every ordered history."""
    full = list(space(p, s))
    past = [y for m, y in full if m <= L]
    assert len(full) == (p.B * p.D)**s
    assert len(past) == support_total(p, s, L) * (p.B*p.N)**s
    masks = []
    for y in past:
        disclosed = {(a, b, u, v) for a, b, u, d in y
                     for v in ((d,) if equal else range(d + 1))}
        masks.append(tuple(sum(1 << j for j, t in enumerate(past) if t[i] in disclosed)
                           for i in range(s*p.k)))
    popcount = getattr(int, 'bit_count', lambda x: bin(x).count('1'))
    out = [Fraction(0)]
    for r in range(1, end + 1):
        success = 0
        for history in product(masks, repeat=r):
            covered = (1 << len(past)) - 1
            for matches in zip(*history):
                union = 0
                for mask in matches:
                    union |= mask
                covered &= union
            success += popcount(covered)
        out.append(Fraction(success, len(full) * len(past)**r))
    return out


def virtual_direct(p, end):
    """Select k distinct labelled copies, then enumerate their target depths."""
    depths = tuples(p)
    nums, den = child_bounds(p, end)
    child = []
    for a in range(end + 1):
        successes = 0
        for history in product(depths, repeat=a):
            copies = sum(history, ())
            for available in combinations(copies, p.k):
                for wanted in depths:
                    successes += all(x >= y for x, y in zip(available, wanted))
        value = min(Fraction(1), Fraction(successes, len(depths)**a * p.D))
        assert value == Fraction(nums[a], den)
        child.append(value)
    thinner = bound_curve(p, end)
    for r in range(end + 1):
        total = sum(child[labels.count(0)] for labels in product(range(p.B), repeat=r))
        assert total / p.B**r == thinner[r]


def tests():
    record = []
    # Include both a dependent block and a non-complete tree with bucket thinning.
    for p, s, budgets, end in [(TOY, 1, (1, 2), 6), (TOY, 2, (2, 3, 4), 3),
                                (Child(1, 5, 2, 2, 2), 1, (1, 2, 3), 3)]:
        if s == 1:
            virtual_direct(p, end)
        cube = coordinate_pairs(p)
        three = tensor(coordinate_terms(p))
        raw = [v**s for v in raw_curve(p, end)]
        bound = [v**s for v in bound_curve(p, end)]
        for L in budgets:
            C = direct(p, s, L, end)
            assert C == block_curve(p, s, L, end)
            assert C[2] == pair_block(p, s, L, cube)
            assert C[3] == triple_block(p, s, L, three)
            assert all(x <= y for x, y in zip(C, bound))
            if L == max(budgets):
                assert C == raw
            n = support_total(p, s, L) * (p.B*p.N)**s
            record.append(f'ENUM B={p.B} t={p.t} k={p.k} c={p.c} E={p.E} s={s} L={L} '
                          f'raw={(p.D*p.B)**s} accepted={n} r=0..{end} C=' + ' '.join(map(str, C)))
    # Two disjoint blocks. Test the product with a literal global experiment.
    p = Child(0, 3, 1, 0, 0)
    ys = list(space(p, 1))
    targets = list(product(ys, repeat=2))
    good = [(a, b) for a, b in targets if a[0] <= 1 and b[0] <= 2]
    for r in (1, 2, 3):
        hits = sum(all(any(t[j] == x[j] for x in h) for j in (0, 1))
                   for h in product(good, repeat=r) for t in good)
        assert Fraction(hits, len(targets)*len(good)**r) == prod(block_curve(p, 1, L, r)[r] for L in (1, 2))
    equal = direct(TOY, 1, 2, 3, equal=True)
    return record, equal
