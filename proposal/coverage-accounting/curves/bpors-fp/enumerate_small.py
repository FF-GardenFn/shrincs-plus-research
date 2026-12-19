"""Independent finite experiments. Leaf positions follow §2.2 literally."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

from curves import child_count, independent_curves
from direct_two import direct_two
from baseline import finite_ceiling
from contraction import four_coordinates, fourth_mass, tensor
from octopus import accepted, mass, rate, sizes
from parameters import Params, TOY
from partial import active, envelope
from selection import evaluate, local_terms, spectrum
from shape import (bound_interval, exact_shape, inclusion_extremes, last_positive,
                   negative_from, positive_through, raw_interval)


def oct_size(t, subset):
    h = (t - 1).bit_length()
    extra = t - 2**(h - 1)
    leaves = [format(i, f"0{h}b") for i in range(2*extra)]
    leaves.extend(format(i, f"0{h - 1}b") for i in range(extra, 2**(h - 1)))
    nodes = {leaves[i] for i in subset}
    count = 0
    while nodes and nodes != {""}:
        depth = max(map(len, nodes))
        deepest = {s for s in nodes if len(s) == depth}
        for s in deepest:
            sibling = s[:-1] + ("1" if s[-1] == "0" else "0")
            count += sibling not in nodes
        nodes = (nodes - deepest) | {s[:-1] for s in deepest}
    return count


def candidates(p):
    choices = [(b, sum(1 << i for i in S), oct_size(p.t, S))
               for b in range(p.D) for S in combinations(range(p.t), p.k)]
    for row in product(choices, repeat=p.K):
        mask = sum(v << ((p.D*c + b)*p.t) for c, (b, v, _) in enumerate(row))
        yield mask, sum(s for b, v, s in row) <= p.budget


def first_check():
    raw = list(candidates(TOY))
    good = [mask for mask, ok in raw if ok]
    assert (len(raw), len(good)) == (144, 80)
    joint = ambient = copies = 0
    for x, y in product(good, repeat=2):
        for z, ok in raw:
            if (x | y) & z == z:
                ambient += 1
                joint += ok
                if z == x or z == y:
                    assert ok
                    copies += 1
    total = len(raw)*len(good)**2
    assert F(copies,total) == (2-F(1,len(good)))/len(raw)
    marginal_product = F(ambient, total) * F(len(good), len(raw))
    bound = independent_curves(*TOY[:4], 3)[1][2]
    assert (joint, ambient, total) == (31312, 43600, 921600)
    assert (marginal_product, bound) == (F(545, 20736), F(1, 9))
    return len(raw), len(good), total, joint, ambient, marginal_product, bound


def by_union(p, through, filtered):
    """Exhaust all ordered histories, merging equal intersections with the target."""
    targets = list(candidates(p))
    histories = [x for x, ok in targets if ok or not filtered]
    joint, ambient = [0]*(through + 1), [0]*(through + 1)
    for z, ok in targets:
        hits = Counter(x & z for x in histories)
        counts = Counter({0: 1})
        for r in range(through + 1):
            ambient[r] += counts[z]
            if ok:
                joint[r] += counts[z]
            if r < through:
                nxt = Counter()
                for u, a in counts.items():
                    for v, b in hits.items():
                        nxt[u | v] += a*b
                counts = nxt
    return tuple([F(x, len(targets)*len(histories)**r) for r, x in enumerate(row)]
                 for row in (joint, ambient))


def by_capacity(p, r, active_only=False):
    """Enumerate all label histories and all subsets fitting in fixed maximum unions."""
    labels = list(product(range(p.D), repeat=p.K))
    all_sets = list(combinations(range(p.t), p.k))
    counts = [sum(max(S) < m*p.k for S in all_sets) for m in range(r + 1)]
    total = 0
    for rows in product(labels, repeat=r):
        if active_only and any(0 not in row for row in rows):
            continue
        total += prod(counts[sum(row[i] == 0 for row in rows)] for i in range(p.K))
    return F(total, len(labels)**r * len(all_sets)**p.K)


def tree_checks():
    for t in range(2, 11):
        for j, poly in enumerate(sizes(t, t)):
            counts = Counter(oct_size(t, S) for S in combinations(range(t), j))
            assert counts == {s: x for s, x in enumerate(poly) if x}
    for t in (4, 5):
        p = Params(2, 1, t, 2, 5)
        for m in range(2*p.B - 1, 2*p.B + 2*len(sizes(t, 2)[2]) + 1):
            q = p._replace(m_max=m)
            assert rate(q) == F(sum(ok for x, ok in candidates(q)), q.omega)
        subsets = [set(S) for S in combinations(range(t), 2)]
        total = Counter()
        for s in range(3):
            for S in combinations(range(t), s):
                targets = Counter(oct_size(t, U) for U in subsets if set(S) <= U)
                histories = Counter(oct_size(t, U) for b, U in product(range(2), subsets)
                                    if b or set(S).isdisjoint(U))
                def vector(row):
                    return tuple(row[i] for i in range(max(row) + 1))
                total[vector(targets), vector(histories)] += (-1)**s
        assert total == {(f, h): w for w, f, h in local_terms(t, 2, 2)}
        for u in range(3):
            missing = set(range(u))
            transitions = Counter(len(missing - S) for S in subsets)
            assert all(transitions[v] == comb(u, v)*comb(t - u, 2 - u + v)
                       for v in range(u + 1))
        for m in range(5):
            cover = sum({0, 1} <= set().union(*row) for row in product(subsets, repeat=m))
            assert cover == child_count(t, 2, m)


def tensor_checks():
    p = Params(4, 1, 5, 2, 12)
    costs = [(set(S), oct_size(p.t, S)) for S in combinations(range(p.t), p.k)]
    low, high = min(x for S, x in costs), max(x for S, x in costs)
    width = high - low + 1
    histories = [(S if b == 0 else set(), x) for b in range(p.D) for S, x in costs]
    joint, ambient = spectrum(p)
    for r in (1, 2, 3, 4):
        cells = [0]*width**(r + 1)
        for row in product(histories, repeat=r):
            seen = set().union(*(S for S, x in row))
            prefix = 0
            for S, x in row:
                prefix = prefix*width + x - low
            for target, x in costs:
                if target <= seen:
                    cells[prefix*width + x - low] += 1
        assert cells == tensor(p, r, low, width)
        assert four_coordinates(p, r) == tuple(evaluate(p, s, r) for s in (joint, ambient))
    # Complete encodings, including all histories and their budget tests.
    q = Params(4, 1, 3, 1, 10)
    ref = by_union(q, 4, True)
    for r in (1, 2, 3, 4):
        assert four_coordinates(q, r) == (ref[0][r], ref[1][r])
    raw_two = by_union(q, 2, False)[1][2]
    assert direct_two(q) == (rate(q), ref[0][2], ref[1][2], raw_two)
    for poly in ((1, 2, 1), (-3, 1, 2, 4)):
        for cap in range(4*len(poly) + 1):
            assert fourth_mass(poly, cap) == mass([poly]*4, cap)


def small_checks():
    tree_checks()
    tensor_checks()
    p = TOY
    exact, ambient = by_union(p, 6, True)
    raw = by_union(p, 6, False)[1]
    bound = [by_capacity(p, r) for r in range(7)]
    assert (raw, bound) == independent_curves(*p[:4], 7)
    assert active(bound, F(1, 4)) == [by_capacity(p, r, True) for r in range(7)]
    for counts, values in zip(spectrum(p), (exact, ambient)):
        assert [evaluate(p, counts, r) for r in range(7)] == values
    assert accepted(p) * p.D**p.K == 80
    assert exact[1] == raw[1] == 1 / F(p.omega)
    assert exact[2] == F(31312, 921600)
    assert (ambient[2], raw[2]) == (F(981, 20736), F(961, 20736))
    for upper, values, interval in [(False, raw, raw_interval), (True, bound, bound_interval)]:
        cut = last_positive(p, upper)
        for r in range(7):
            scale = 1 << 90
            a, b = interval(p, r, scale)
            assert a**p.K <= values[r] * scale**p.K <= b**p.K
        assert all((values[r+2] - 2*values[r+1] + values[r] > 0) == (r <= cut)
                   for r in range(5))
    cut, tail = exact_shape(p, spectrum(p)[0])
    assert all((exact[r+2] - 2*exact[r+1] + exact[r] > 0) == (r <= cut) for r in range(5))
    c, d = envelope(p, exact[:4], bound)
    assert all(x <= y <= z for (x, z), y in zip(c, exact))
    assert all(x <= exact[r+2] - 2*exact[r+1] + exact[r] <= z
               for r, (x, z) in enumerate(d))
    # With target buckets fixed to zero, enumerate histories having some match.
    targets = [v for v, ok in candidates(p) if ok and v & 0xf0f0 == 0]
    good = [v for v, ok in candidates(p) if ok]
    single = [F(sum(bool(x & (1 << i)) for x in good), len(good)) for i in range(p.t)]
    pairs = [F(sum(x & (1 << i) != 0 and x & (1 << j) != 0 for x in good), len(good))
             for i, j in combinations(range(p.t), 2)]
    assert (min(single), max(single), max(pairs)) == inclusion_extremes(p)
    assert 0 <= positive_through(p) <= cut < negative_from(p)
    assert exact[2] * p.omega >= 2 - F(1, len(good)) + F(1, 4)
    hit = [v for v in good if v & 0x0f0f]
    for r, x in enumerate(active(exact[:3], F(1, 4))):
        union = [0]
        for _ in range(r):
            union = [v | w for v, w in product(union, hit)]
        assert x == F(sum(z & y == z for z, y in product(targets, union)), p.n**p.K * len(good)**r)
    # Test the ceiling on every possible known prefix at six visits.
    # Enumerate routes to two addresses, sharing one bit in each pair.
    plain = Counter(sum(row) for row in product(range(2), repeat=6))
    grouped = Counter(2*sum(row) for row in product(range(2), repeat=3))
    pi = [F(plain[r], 64) for r in range(7)]
    pg = [F(grouped[r], 8) for r in range(7)]
    w = [sum((j-r-1)*(pg[j]-pi[j]) for j in range(r+2, 7)) for r in range(5)]
    for values in (exact, ambient, raw):
        full_i = sum(x*y for x, y in zip(pi, values))
        full_d = sum(x*y for x, y in zip(pg, values)) - full_i
        for length in range(3, 8):
            i, change, ei, ed = finite_ceiling(pi, w, values[:length], bound)
            assert 0 <= full_i-i <= ei and abs(full_d-change) <= ed
        for r in range(5):
            assert abs(values[r+2]-2*values[r+1]+values[r]) <= 2*bound[r+2]
    return exact, ambient, raw, bound
