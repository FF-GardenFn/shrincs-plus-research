"""Exhaustive checks on labelled leaves, histories, cut masks and visits."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb

from trees import (Tree, split, shape_distribution, exact_terms, raw, raw_terms,
                   bound, values, tight_terms, untested, intersection_moment)
from pairs import assignment_bounds, pair_bounds, histogram, joint
from routing import envelope, law
from signs import (append, bound_signs, concave_from, label, moment_signs,
                   pair_counts, signs, raw_signs)
from bounds import graph, cost_data, occupancy
from contributors import intervals, profiles, shapes, step, Contributions

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def leaves(t):
    h = (t-1).bit_length()
    expanded = t - (1 << (h-1))
    return list(range(1 << h, (1 << h) + 2*expanded)) + list(range((1 << (h-1)) + expanded, 1 << h))


def cost(active):
    # Heap labels: the leading one is the empty path.
    active = set(active)
    auth = set()
    while active and active != {1}:
        depth = max(active).bit_length()
        last = {p for p in active if p.bit_length() == depth}
        auth.update(p ^ 1 for p in last if (p ^ 1) not in active)
        active = (active-last) | {p >> 1 for p in last}
    return len(auth)


def orbit(nodes, root=1):
    if root in nodes:
        return "1"
    if not nodes:
        return "0"
    parts = [set(), set()]
    for x in nodes:
        side = (x >> (x.bit_length()-root.bit_length()-1)) & 1
        parts[side].add(x)
    child = [orbit(part, 2*root+i) for i, part in enumerate(parts)]
    return "(" + "".join(sorted(child)) + ")"


def direct(t, k, m, limit, test=True):
    universe = [frozenset(s) for s in combinations(leaves(t), k)]
    good = [s for s in universe if cost(s) <= m]
    counts = []
    for r in range(limit):
        hits = 0
        for old in product(good, repeat=r):
            pool = frozenset().union(*old)
            hits += sum(target <= pool for target in (good if test else universe))
        counts.append(F(hits, len(universe)*len(good)**r))
    return counts


def assignments(t, k, m):
    good = [frozenset(s) for s in combinations(leaves(t), k) if cost(s) <= m]
    hits = sum(2**len(x & y & target)
               for x, y in product(good, repeat=2)
               for target in good if target <= (x | y))
    return F(hits, len(good)**2)


def exercise():
    for t in range(2, 11):
        dist = Tree(t, t).distribution()
        for k in range(t+1):
            direct_costs = Counter(cost(s) for s in combinations(leaves(t), k))
            assert dist[k] == [direct_costs[m] for m in range(max(direct_costs)+1)]
            if t in (2, 4, 8) and k:
                shapes = {orbit(s): cost(s) for s in combinations(leaves(t), k)}
                counts = Counter(shapes.values())
                assert shape_distribution(t.bit_length()-1, k) == [counts[m] for m in range(max(counts)+1)]
    for t, k, ms, limit in [(4, 2, [1, 2], 7), (5, 2, [1, 2, 3], 4), (7, 3, [1, 2, 3, 4], 4),
                             (8, 3, [2, 3, 4], 3)]:
        raw_values = direct(t, k, t, limit)
        assert raw_values == raw(t, k, limit)
        assert bound(t, k, limit) == [
            F(sum(set(s) <= set(range(k*r)) for s in combinations(range(t), k)), comb(t, k))
            for r in range(limit)]
        tables = exact_terms(t, k, ms)
        if t >= 2*k:
            second = [v-2*w+x for v, w, x in zip(raw_values, raw_values[1:], raw_values[2:])]
            assert raw_signs(t, k) == signs(raw_terms(t, k), comb(t, k), second)
            b = bound(t, k, t+3)
            diffs = [v-2*w+x for v, w, x in zip(b, b[1:], b[2:])]
            runs = []
            for r, value in enumerate(diffs):
                append(runs, r, r, value)
            runs[-1][2] = "inf"
            assert label(runs) == bound_signs(t, k)
        if t in (4, 8):
            assert tables == list(tight_terms(t.bit_length()-1, k, ms))
        for m, (a, terms) in zip(ms, tables):
            exact = direct(t, k, m, limit)
            assert exact == values(terms, comb(t, k), a, limit)
            assert exact[1] == F(1, comb(t, k))
            if t == 4 and m == 1:
                toy = exact, raw_values, bound(t, k, limit)
            if t in (4, 8):
                assert direct(t, k, m, 3, False)[2] == untested(t, k, m, a)
                wanted = assignments(t, k, m)
                h = t.bit_length()-1
                positions = leaves(t)
                accepted = [s for s in combinations(positions, k) if cost(s) <= m]
                for j in range(1, k):
                    brute = sum(comb(len(set(x) & set(y)), j) for x, y in product(accepted, repeat=2))
                    assert brute == intersection_moment(h, k, m, j)
                for d, (multiplicity, count) in enumerate(pair_counts(h, k, m), 1):
                    pairs = [(u, v) for u, v in combinations(positions, 2)
                             if (u ^ v).bit_length() == d]
                    assert len(pairs) == multiplicity
                    assert all(sum(u in s and v in s for s in accepted) == count for u, v in pairs)
                if (t, m) in [(4, 2), (8, 3), (8, 4)]:
                    first = concave_from(h, k, m, a)
                    more = values(terms, comb(t, k), a, first+10)
                    assert all(more[r+2]+more[r] < 2*more[r+1] for r in range(first, first+8))
                for cut in range(1, h):
                    lo, hi = assignment_bounds(h, k, m, cut, a)
                    assert lo <= wanted <= hi
                    lo, hi = pair_bounds(h, k, m, cut, a)
                    assert lo <= exact[2] <= hi
                    assert all(x <= v <= y for (x, y), v in
                               zip(envelope(t, k, a, (lo, hi), limit), exact))
    coefficients = {b: n*(6-b)**2 for b, n in raw_terms(4, 2).items() if b < 6}
    for r, v in moment_signs(coefficients, max(coefficients), 0, 5):
        c = toy[1]
        assert v*(c[r+2]-2*c[r+1]+c[r]) > 0
    return toy


def reference(t, k, m):
    # Leaf values count triples by the number actually supplied by both.
    def visit(n):
        if n == 1:
            return Counter({((x, y, j), (0, 0, 0), x*y*j): 1
                            for x, y, j in product(range(2), repeat=3) if j <= x+y})
        l, r = split(n)
        out = Counter()
        a, b = visit(l), visit(r)
        for (u, e, z), cnt in a.items():
            for (v, f, w), val in b.items():
                size = tuple(x+y for x, y in zip(u, v))
                if max(size) > k:
                    continue
                costs = tuple(i+j+((x > 0) != (y > 0)) for x, y, i, j in zip(u, v, e, f))
                if max(costs) <= m:
                    out[size, costs, z+w] += cnt*val
        return out
    result = [0]*(k+1)
    for (size, _, z), val in visit(t).items():
        if size == (k,)*3:
            result[z] += val
    return result


def tagged_counts(good, r):
    """Canonical targets with every one of r positions used."""
    hits = all_used = 0
    for history in product(good, repeat=r):
        for target in good:
            remaining = target
            used = 0
            for s in history:
                if remaining & s:
                    used += 1
                remaining = remaining-s
            if not remaining:
                hits += 1
                all_used += used == r
    return hits, all_used


def internal(s):
    return cost(s)+len(s)-1 if s else 0


def check_graph(t, k, m, good, hits, covered):
    a, total = len(good), comb(t, k)
    positions = leaves(t)
    nodes = set()
    for leaf in positions:
        while leaf:
            nodes.add(leaf)
            leaf >>= 1
    brute = Counter()
    for node in nodes:
        under = {x for x in positions if x.bit_length() >= node.bit_length()
                 and x >> (x.bit_length()-node.bit_length()) == node}
        hist = Counter(len(s & under) for s in good)
        brute[len(under), tuple(hist[j] for j in range(min(len(under), k)+1))] += 1
    computed = Counter()
    for mult, n, row in occupancy(t, k, m):
        computed[n, tuple(row)] += mult
    assert computed == brute
    means, avg, overlap = cost_data(t, k, m, a)
    assert means == [F(sum(internal(u) for s in good for u in combinations(s, i)),
                       a*comb(k, i)) for i in range(k+1)]
    assert avg == F(sum(internal(set(u)) for x in good for y in good
                        for u in combinations(tuple(x)+tuple(y), k)), a*a*comb(2*k, k))
    assert overlap == F(sum(len(x & y) for x in good for y in good), a*a)
    c, u, ratio = graph(t, k, m)
    assert c[0] <= F(hits, total*a*a) <= c[1]
    assert u[0] <= F(covered, total*a*a) <= u[1] and F(hits, covered) <= ratio
    (strong, ux, share), (moment, cap, failed, d, prev, budget) = graph(t, k, m, True)
    known = F(sum(comb(len(x & y), 2) for x, y in product(good, repeat=2)), a*a)
    assert moment == known
    value = F(hits, total*a*a)
    free = F(covered, total*a*a)
    assert strong[0] <= value <= strong[1] <= c[1]
    assert ux[0] <= free <= ux[1] <= min(u[1], cap)
    assert failed <= free-value and value/free <= share <= ratio
    assert d == max(internal(set(x)) for x in combinations(positions, k))
    assert prev == max(internal(set(x)) for x in combinations(positions, k-1))
    assert budget == m+k-1
    if (t, k, m) == (6, 2, 2):
        assert free == u[1] == F(13, 45) and isinstance(u[1], F)


def check_masks():
    c = 3
    relative = profiles()
    def path(m):
        if not m:
            return (0,)*(c+1)
        return tuple(len({i >> level for i in range(1 << c) if (1 << i) & m})
                     for level in range(c, -1, -1))
    masks = range(1 << (1 << c))
    assert sum(n for _, n in shapes(c)) == len(masks)
    for n in masks:
        for above in (False, True):
            expected = Counter(path(j) for j in masks if n & j == (n if above else j))
            assert relative(n, c, above) == expected
    # Enumerate the possible child choices for each coloured parent.
    for parts in ((2, 1), (3, 1), (2, 2)):
        slots = [i for i, d in enumerate(parts) for _ in range(d)]
        for doubles in product(range(2), repeat=len(slots)):
            outcomes = Counter()
            for bits in product(range(2), repeat=len(slots)-sum(doubles)):
                coins = iter(bits)
                children = {(x, b) for x, two in zip(slots, doubles)
                            for b in ((0, 1) if two else (next(coins),))}
                outcomes[len(children)] += 1
            laws = step(sum(parts), len(parts), sum(doubles), max(parts))
            assert any({b: F(n, sum(v for _, v in law)) for b, n in law} ==
                       {b: F(n, sum(outcomes.values())) for b, n in outcomes.items()}
                       for law in laws)


def small():
    check_masks()
    positive_cut()
    test_visit_laws()
    for t, k, budgets in [(4, 2, [1, 2]), (5, 2, [1, 2, 3]),
                           (6, 2, [1, 2, 3]), (7, 3, [1, 2, 3, 4]), (8, 3, [2, 3, 4]),
                           (8, 2, [2, 3]), (8, 4, [1, 2]), (16, 3, [3, 4])]:
        for m in budgets:
            good = [frozenset(u) for u in combinations(leaves(t), k) if cost(u) <= m]
            expected = [0]*(k+1)
            covered = 0
            for x, y in product(good, repeat=2):
                pool = x | y
                covered += comb(len(pool), k)
                for target in good:
                    if target <= pool:
                        expected[len(target & x & y)] += 1
            assert reference(t, k, m) == expected
            hits = sum(expected)
            check_graph(t, k, m, good, hits, covered)
            if t not in (4, 8, 16):
                continue
            h, a = t.bit_length()-1, len(good)
            ans = joint(h, k, m)
            assert histogram(ans) == expected
            assert expected[k-1] == 2*sum(len(x & y) == k-1 for x in good for y in good)
            assert ans == [sum(comb(b, j)*2**(b-j)*expected[b] for b in range(j, k+1))
                           for j in range(k+1)]
            p0 = F(sum(not x & y for x in good for y in good), a*a)
            two = F(hits, a*a*comb(t, k))
            higher = {g: tagged_counts(good, g) for g in range(3, k+1)} if m < 4 else {}
            _, terms = exact_terms(t, k, [m])[0]
            curve = values(terms, comb(t, k), a, 9)
            for cut in range(1, h):
                ranges = intervals(h, k, m, cut, a, k)
                model = Contributions(t, k, two, p0, ranges, len(curve))
                residual_check(good, model, t, k)
                assert model.local(2) == (two, two)
                # Invert the expansion against an independently counted curve.
                actual = []
                for r in range(len(curve)-1):
                    val = curve[r+1]-curve[r]-sum(
                        comb(r, j)*model.eta**(r-j)*v for j, v in enumerate(actual))
                    assert model.cells[r][0] <= val <= model.cells[r][1]
                    actual.append(val)
                    if r >= 1 and model.eta:
                        difference = curve[r+1]-2*curve[r]+curve[r-1]
                        assert model.lower_second(r-1, r+1)*model.eta**(r-1) <= difference
                if t == 8 and k == 2 and cut == 1:
                    # Also check the inverted coefficients directly from
                    # labelled histories, including more visits than leaves.
                    for r in range(3, 5):
                        hit, used = tagged_counts(good, r)
                        assert used == 0 and curve[r] == F(hit, a**r*comb(t, k))
                previous, current = F(1, comb(t, k)), two
                for g, (count, used) in higher.items():
                    assert ranges[g][0] <= F(used, a**g) <= ranges[g][1]
                    exact = F(count, a**g*comb(t, k))
                    assert model.local(g)[0] <= exact <= model.local(g)[1]
                    diff = exact-2*current+previous
                    assert model.local(g-2, True)[0] <= diff <= model.local(g-2, True)[1]
                    previous, current = current, exact

def positive_cut():
    """Compute B_3 by the six first-supplier orders on each target."""
    good = [s for s in combinations(range(64), 3)
            if sum(len({x >> d for x in s}) for d in range(1, 7))-2 <= 12]
    single = Counter(x for s in good for x in s)
    pairs = Counter(q for s in good for q in combinations(s, 2))

    def both(x, y):
        return pairs[min(x, y), max(x, y)]

    count = sum((single[x]-both(x, y)-both(x, z)+1)*(single[y]-both(y, z))*single[z]
                for s in good for x, y, z in permutations(s))
    value = F(count, len(good)**3)
    lo, hi = intervals(6, 3, 12, 1, len(good), 3)[3]
    assert 0 < lo <= value == F(447064623, 31953920) <= hi


def test_visit_laws():
    """Check the law, weights, difference identity and box substitution."""
    from decimal import Decimal as D, localcontext
    from routing import extreme
    cases = (law(3, 2, 0, 1, False), law(3, 2, 1, 2, False))
    a, b = cases
    w = [sum((r+1-i)*(b[i]-a[i]) for i in range(r+1)) for r in range(2)]
    assert sum(w) == F(1, 16) and min(w) >= 0
    for curve in product(range(3), repeat=4):
        direct = sum((y-x)*z for x, y, z in zip(a, b, curve))
        assert direct == sum(w[i]*(curve[i+2]-2*curve[i+1]+curve[i]) for i in range(2))
    box = [(D(1), D(2)), (D(2), D(3)), (D(0), D(1))]
    with localcontext() as ctx:
        ctx.prec = 180
        for p in product(range(-1, 2), repeat=3):
            def ratio(x):
                return sum(v*q for v, q in zip(x, p))/sum(x)
            vals = [ratio(x) for x in product(*box)]
            for side, op in ((False, min), (True, max)):
                assert extreme(list(map(D, p)), [D(1)]*3, box, side) == op(vals)


def residual_check(good, model, t, k):
    """Direct transitions on still-missing target sets, through eight visits."""
    a = len(good)
    active = Counter({target: F(1, comb(t, k)) for target in good})
    choices = {}
    for ends in model.cells:
        nxt = Counter()
        for remaining, mass in active.items():
            if remaining not in choices:
                options = Counter(remaining-s for s in good)
                options[remaining] -= a*model.eta
                assert min(options.values()) >= 0
                choices[remaining] = options
            for left, count in choices[remaining].items():
                if count:
                    nxt[left] += mass*count/a
        assert ends[0] <= nxt[frozenset()] <= ends[1]
        nxt.pop(frozenset(), None)
        active = nxt
