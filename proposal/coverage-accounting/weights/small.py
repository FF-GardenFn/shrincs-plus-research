"""Exact checks on integer partitions and on explicitly enumerated addresses."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial

from bounds import binomial_bracket, certificate, point, profile, tail_cap
from experiment import fors, full_changes, group, multiply, pgfs, power, quotient, second


def partitions(N, least=1):
    if not N:
        yield ()
    for c in range(least, N + 1):
        for rest in partitions(N - c, c):
            yield (c,) + rest


def dot(a, b):
    assert len(a) == len(b)
    return sum(x * y for x, y in zip(a, b))


@lru_cache(None)
def local(c, h, b):
    p, B = F(1, 2 ** h), 2 ** b
    q = B * p
    plain, shared = group(c, p, B)
    assert sum(plain) == sum(shared) == 1
    assert dot(range(c + 1), plain) == dot(range(c + 1), shared) == c * p
    mass = p * (q - p) * comb(c, 2)
    d = []
    for u in range(c - 1):
        closed = sum((x - u - 1) * comb(c, x) *
                     (q ** x * (1 - q) ** (c - x) / B - p ** x * (1 - p) ** (c - x))
                     for x in range(u + 2, c + 1))
        assert closed == sum(max(0, x - u - 1) * (shared[x] - plain[x]) for x in range(c + 1))
        assert closed >= 0
        d.append(closed)
    assert quotient(plain, shared) == d + [0, 0] and sum(d) == mass

    # Sample the two marked positions explicitly, even when the mass is zero.
    U = [F(0)] * (c - 1)
    for i, j in combinations(range(c), 2):
        hits = multiply(power([1 - q, q], i), power([1 - p, p], j - i - 1))
        for u, prob in enumerate(hits):
            U[u] += F(prob, comb(c, 2))
    assert c == 1 or sum(U) == 1
    assert d == [mass * v for v in U]
    return plain, shared, d, mass, U


def check_order(groups, weights, mass):
    """Build the telescope and the random-group mixture separately."""
    telescope = [F(0)] * len(weights)
    mixture = [F(0)] * len(weights)
    for j, (_, _, d, mj, U) in enumerate(groups):
        V = [F(1)]
        for i, (plain, shared, *_) in enumerate(groups):
            if i != j:
                V = multiply(V, shared if i < j else plain)
        assert sum(V) == 1
        for r, v in enumerate(multiply(d, V)):
            telescope[r] += v
        if mj:
            for u, prob in enumerate(U):
                for v, other in enumerate(V):
                    mixture[u + v] += (mj / mass) * prob * other
    assert telescope == weights
    assert sum(mixture) == int(mass > 0)
    assert [mass * x for x in mixture] == weights


def check_different_means(plain, shared, curve):
    """Give the grouped law one extra certain visit."""
    high, low = [0] + shared, plain + [0]
    diff = [y - x for x, y in zip(low, high)]
    tails = [sum(high[r + 1:]) - sum(low[r + 1:]) for r in range(len(plain))]
    assert sum(tails) == dot(range(len(diff)), diff) == 1
    assert multiply([-1, 1], tails) == diff
    assert dot(diff, curve[:len(diff)]) == dot(tails, [curve[r + 1] - curve[r] for r in range(len(tails))])


@lru_cache(None)
def scores(N, p):
    """Enumerate all hit sets, averaging uniformly at fixed cardinality."""
    sums = [[F(0)] * (N + 1) for _ in range(N + 1)]
    for hits in product((0, 1), repeat=N):
        row = sums[sum(hits)]
        term = F(1)
        row[0] += term
        for k, hit in enumerate(hits, 1):
            term *= (hit - p) / (1 - p)
            row[k] += term
    K = [[v / comb(N, r) for v in row] for r, row in enumerate(sums)]
    plain = power([1 - p, p], N)
    for k in range(N + 1):
        coeffs = multiply(power([-p, p], k), power([1 - p, p], N - k))
        assert coeffs == [row[k] * prob for row, prob in zip(K, plain)]
    return K


def expansion(sizes, model):
    """Expand H and retain how many groups supplied a positive degree."""
    B = model.B
    terms = {(0, 0): 1}
    for c in sizes:
        nxt = defaultdict(int)
        for k in range(c + 1):
            mu = F(sum(y ** k for y in [B - 1] + [-1] * (B - 1)), B)
            assert mu == F((B - 1) ** k + (B - 1) * (-1) ** k, B) and mu >= 0
            if k >= 2:
                assert mu <= (B - 1) ** (k - 1)
                assert 3 * comb(c, k + 1) <= (model.largest - 2) * comb(c, k)
                gamma = F((B - 1) * (model.largest - 2), 3)
                assert comb(c, k) * mu <= (B - 1) * comb(c, 2) * gamma ** (k - 2)
            if mu:
                for (power_in, active), a in terms.items():
                    nxt[power_in + k, active + (k > 0)] += a * comb(c, k) * mu
        terms = nxt
    assert terms[0, 0] == 1 and terms[2, 1] == model.nu
    assert terms.get((3, 1), 0) == model.nu * model.alpha
    assert terms.get((4, 2), 0) == model.nu * model.beta
    for d in range(1, len(sizes) + 1):
        # Exactly d quadratic terms and no other active group.
        assert factorial(d) * terms.get((2 * d, d), 0) <= model.nu ** d
        assert factorial(d) >= 2 ** (d - 1)
    # Include (1-y)^2 and divide by nu*y^2. Mark a degree-two group once after the first.
    return [(degree - 2 + i, degree - active - 1 + i, F(a * v, model.nu))
            for (degree, active), a in terms.items() if active
            for i, v in enumerate((1, -2, 1))]


def check_points(sizes, model, plain, weights):
    terms = expansion(sizes, model)
    N, p = model.N, model.p
    assert all(0 <= tag <= k <= N for k, tag, v in terms)
    epsilons = []
    for r, K in enumerate(scores(N, p)):
        pt = point(model, r)
        assert (K[1], K[2]) == (pt.k1, pt.k2)
        assert all(abs(v) <= pt.ell ** k for k, v in enumerate(K))
        rho = (weights + [0, 0])[r] / (model.mass * plain[r])
        assert sum(v * K[k] for k, tag, v in terms) == rho
        assert sum(v * K[k] for k, tag, v in terms if tag == 0) == 1
        assert sum(v * K[k] for k, tag, v in terms if tag == 1) == pt.finite
        if len(set(sizes)) == 1:
            c, n, B = sizes[0], len(sizes), model.B
            u = r - N * p
            assert pt.first == (F((B - 2) * (c - 2) - 6, 3 * c) * u
                                + F((B - 1) * (c - 1), 4 * c) * (u ** 2 - r)) / n
        by_tag = defaultdict(F)
        for k, tag, v in terms:
            by_tag[tag] += abs(v) * pt.ell ** k
        for tag, value in by_tag.items():
            assert value <= sum(a * pt.theta ** (tag - i)
                                for i, a in enumerate((1, 2 * pt.ell, pt.ell ** 2)) if i <= tag)
        if pt.error is not None:
            # Remove the constant and linear coefficients of the majorant at one.
            assert (1 + pt.ell) ** 2 / (1 - pt.theta) - 1 - 2 * pt.ell - pt.theta == pt.error
            assert abs(rho - 1 - pt.finite) <= pt.error
            assert abs(rho - 1 - pt.first) <= pt.residual and abs(rho - 1) <= pt.epsilon
            assert len(epsilons) == r  # theta is nondecreasing
            epsilons.append(pt.epsilon)
    return epsilons


def check_partition(sizes, h, b):
    N, p, B = sum(sizes), F(1, 2 ** h), 2 ** b
    groups = [local(c, h, b) for c in sizes]
    plain = shared = [F(1)]
    for i, g, *_ in groups:
        plain, shared = multiply(plain, i), multiply(shared, g)
    assert plain == power([1 - p, p], N)
    assert dot(range(N + 1), plain) == dot(range(N + 1), shared) == N * p
    full = quotient(plain, shared)
    weights = full[:-2]
    assert not any(full[-2:]) and all(v >= 0 for v in weights)
    mass = sum(mj for _, _, _, mj, _ in groups)
    assert sum(weights) == mass == p ** 2 * (B - 1) * sum(comb(c, 2) for c in sizes)
    if N >= 2:
        assert multiply(weights, [1, -2, 1]) == [y - x for x, y in zip(plain, shared)]
    for order in (groups, groups[::-1]):
        check_order(order, weights, mass)

    miss, k = F(1, 2), 3
    C = [fors(miss, k, r) for r in range(N + 3)]
    d2 = [second(C, r) for r in range(N + 1)]
    change = dot(shared, C[:N + 1]) - dot(plain, C[:N + 1])
    assert change == dot(weights, d2[:len(weights)])
    check_different_means(plain, shared, C)
    blocks = list(Counter(sizes).items())
    assert full_changes(blocks, p, B, mass, miss, k) == (change, mass * dot(plain, d2))
    for r, prob in enumerate(plain):
        lo, hi = binomial_bracket(N, p, r)
        assert lo <= prob <= hi
    if not mass:
        assert plain == shared
        return False, 0
    model = profile(blocks, h, b)
    assert model.mass == mass
    epsilons = check_points(sizes, model, plain, weights)
    m, x = len(epsilons), 2
    pi_x, pg_x = pgfs(blocks, p, B, F(x))
    wx = (pg_x - pi_x) / (x - 1) ** 2
    assert wx == dot(weights, [x ** r for r in range(len(weights))])
    tail = (wx + mass * pi_x) / x ** m
    assert sum(weights[m:]) + mass * sum(plain[m:]) <= tail <= tail_cap(model, m, x)
    concave = [1 - F(1, 2) ** r for r in range(N + 3)]
    alternating = [r % 2 for r in range(N + 3)]
    for curve, cap in ((C, 1), (concave, 1), (alternating, 2)):
        differences = [second(curve, r) for r in range(N + 1)]
        assert max(map(abs, differences)) <= cap
        actual = dot(shared, curve[:-2]) - dot(plain, curve[:-2])
        assert actual == dot(weights, differences[:len(weights)])
        error = actual - mass * dot(plain, differences)
        head = sum((full[r] - mass * plain[r]) * differences[r] for r in range(m))
        bound = mass * sum(e * plain[r] * abs(differences[r]) for r, e in enumerate(epsilons))
        assert abs(error - head) <= cap * tail and abs(head) <= bound
        assert abs(error) <= bound + cap * tail
    return True, m


def enumerate_routes(sizes, h, b):
    """Fix the target at zero. Enumerate addresses, then prefixes and suffixes."""
    N = sum(sizes)
    pi, pg = [0] * (N + 1), [0] * (N + 1)
    for addresses in product(range(2 ** h), repeat=N):
        pi[addresses.count(0)] += 1
    owner = [j for j, c in enumerate(sizes) for _ in range(c)]
    for prefixes in product(range(2 ** b), repeat=len(sizes)):
        for suffixes in product(range(2 ** (h - b)), repeat=N):
            pg[sum(prefixes[j] == suffix == 0 for j, suffix in zip(owner, suffixes))] += 1
    plain, shared = [F(v, sum(pi)) for v in pi], [F(v, sum(pg)) for v in pg]
    check_i = check_g = [F(1)]
    for c in sizes:
        i, g, _, _, U = local(c, h, b)
        check_i, check_g = multiply(check_i, i), multiply(check_g, g)
        # Count suffix and address strings for each pair of marked positions.
        law = [F(0)] * (c - 1)
        for first, last in combinations(range(c), 2):
            spaces = [range(2 ** (h - b))] * first + [range(2 ** h)] * (last - first - 1)
            counts = Counter(a.count(0) for a in product(*spaces))
            for u, count in counts.items():
                law[u] += F(count, sum(counts.values()) * comb(c, 2))
        assert law == U
    assert (plain, shared) == (check_i, check_g)
    return plain, shared


def worked_example(sizes, h, b):
    """Recover all entries of the hand example from enumerated outcomes."""
    assert sizes == (3, 1)
    plain, shared = enumerate_routes(sizes, h, b)
    p, q = F(1, 2 ** h), F(1, 2 ** (h - b))
    _, _, d, mass, U = local(sizes[0], h, b)
    V, other, singleton, zero, _ = local(sizes[1], h, b)
    assert V == other and not singleton and zero == 0
    # The pairs in lexicographic order have laws 1, P, Q.
    assert U == [(1 + (1 - p) + (1 - q)) / 3, (p + q) / 3]
    assert d == [3 * p * (q - p) * x for x in U]
    result = multiply(U, V)
    weights = quotient(plain, shared)[:-2]
    assert weights == multiply(d, V) == [mass * x for x in result]
    return p, q, d, zero, U[1], V[1], result, mass, weights


def check_certificate():
    """A tiny positive-change example with a positive rational lower bound."""
    sizes, h, b = (2,), 6, 1
    plain, shared = enumerate_routes(sizes, h, b)
    model = profile(Counter(sizes).items(), h, b)
    curve = [fors(F(3, 4), 4, r) for r in range(model.N + 3)]
    diffs = [second(curve, r) for r in range(model.N + 1)]
    points = [point(model, r) for r in range(model.N + 1)]
    absolute, relative = certificate(model, points, diffs, 32)
    change = dot(shared, curve[:-2]) - dot(plain, curve[:-2])
    error = abs(change - model.mass * dot(plain, diffs))
    assert change > 0 and error <= absolute and error / change <= relative


def difference_caps():
    """Realize the two universal bounds on binary triples."""
    triples = list(product((0, 1), repeat=3))
    general = max(abs(second(t, 0)) for t in triples)
    monotone = max(abs(second(t, 0)) for t in triples if t[0] <= t[1] <= t[2])
    assert (general, monotone) == (2, 1)
    return general, monotone


def exhaustive(max_N, max_h):
    total = positive = distinct = applicable = 0
    for N in range(max_N + 1):
        for sizes in partitions(N):
            for h in range(max_h + 1):
                for b in range(h + 1):
                    active, hits = check_partition(sizes, h, b)
                    total += 1
                    positive += active
                    distinct += len(set(sizes)) > 1
                    applicable += hits
    for sizes in ((3, 3), (4, 2)):
        enumerate_routes(sizes, 3, 2)
    check_certificate()
    # Two binary coordinates, target (0,0), with every ordered history equally likely.
    for r in range(9):
        covered = sum(all(any((v >> i) & 1 == 0 for v in row) for i in (0, 1))
                      for row in product(range(4), repeat=r))
        assert F(covered, 4 ** r) == fors(F(1, 2), 2, r)
    return total, positive, distinct, applicable


def dense(sizes, h, b, a, k):
    plain, shared = enumerate_routes(sizes, h, b)
    N = sum(sizes)
    model = profile(Counter(sizes).items(), h, b)
    C = [fors(1 - F(1, 2 ** a), k, r) for r in range(N + 3)]
    terms = [model.mass * prob * second(C, r) for r, prob in enumerate(plain)]
    change = dot(shared, C[:N + 1]) - dot(plain, C[:N + 1])
    assert len(terms) == N + 1 and change > 0 > sum(terms)
    assert full_changes(Counter(sizes).items(), model.p, model.B, model.mass, 1 - F(1, 2 ** a), k) == (
        change, sum(terms))
    return change, sum(terms)
