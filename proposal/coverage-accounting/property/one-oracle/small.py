"""Independent finite tests of the counting arguments, plus optimal play."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled")

from bounds import donors, factors, falling, fors, pgf, row_risk, tail_exponents
from games import optimum
from posterior import solve


def covers(history, target):
    return all(any(row[j] == x for row in history) for j, x in enumerate(target))


def forests():
    words = list(product(range(2), repeat=2))
    curve = []
    for r in range(4):
        hits = sum(covers(row, y) for row in product(words, repeat=r) for y in words)
        curve.append(F(hits, 4**(r + 1)))
        assert curve[-1] == (1 - F(1, 2)**r)**2
    for grouped in (False, True):
        # Two slots then a singleton. The first two may share a high bit.
        hist = Counter()
        for a, b, c, y in product(range(4), repeat=4):
            if not grouped or a // 2 == b // 2:
                hist[(a, b, c).count(y)] += 1
        p, s = F(1, 4), F(1, 2 if grouped else 1)
        blocks = [(2, 1), (1, 1)]
        for z in (F(0), F(1, 3), F(1), F(2)):
            assert pgf(z, p, s, blocks) == sum(hist[i] * z**i for i in hist) / sum(hist.values())
        assert fors(p, s, blocks, F(1, 2), 2) == sum(hist[i] * curve[i] for i in hist) / sum(hist.values())
    return curve


def essential():
    """Count assignments as well as successes in the replacement argument."""
    words = list(product(range(2), repeat=2))
    q, m, d, lower = 2, 3, 2, 4
    essential_moments = Counter()
    for row in product(words, repeat=m):
        for target in words:
            if covers(row, target):
                indices = [i for i in range(m) if not covers(row[:i] + row[i+1:], target)]
                assert len(indices) <= d
                for j in range(d + 1):
                    essential_moments[j] += falling(len(indices), j)
    base = F(essential_moments[0], len(words)**(m+1))
    moment = {j: F(v, len(words)**(m+1)) for j, v in essential_moments.items()}
    # A donor can be routed into any slot with probability 1/lower, when
    # enabled. Both its flag and the private replacement marks are independent.
    counts = Counter()
    successes = total = 0
    for values in product(words, repeat=m+q+1):
        row, known, target = values[:m], values[m:m+q], values[-1]
        for enabled in product((False, True), repeat=q):
            for picks in product(range(lower), repeat=m):
                total += 1
                chosen = tuple(known[v] if v < q and enabled[v] else row[i]
                               for i, v in enumerate(picks))
                successes += covers(chosen, target)
            for j in range(d + 1):
                for subset in combinations(range(q), j):
                    if not all(enabled[v] for v in subset):
                        continue
                    for slots in permutations(range(m), j):
                        filled = list(row)
                        for i, v in zip(slots, subset):
                            filled[i] = known[v]
                        if covers(filled, target) and all(
                            not covers(filled[:i] + filled[i+1:], target) for i in slots
                        ):
                            counts[j] += lower**(m-j)
    z = F(1, 2 * lower)
    for j in range(d + 1):
        assert F(counts[j], total) == comb(q, j) * z**j * moment[j]
    envelope = F(sum(counts.values()), total)
    assert F(successes, total) <= envelope <= base * donors(d, q, z) <= base * (1 + q*z)**d
    return F(successes, total), envelope


def thinning():
    # Group flags and slot flags retain independently with probability one half.
    words = list(product(range(2), repeat=2))
    good = thinned = 0
    for a, b, c, target in product(words, repeat=4):
        row = (a, b, c)
        good += covers(row, target)
        for g, last, x, y, z in product((0, 1), repeat=5):
            chosen = [w for w, keep in zip(row, (g*x, g*y, last*z)) if keep]
            thinned += covers(chosen, target)
    assert F(good, 4**4) * F(1, 4)**2 <= F(thinned, 4**4 * 32) <= F(good, 4**4)
    return F(thinned, 4**4 * 32)


def rows_and_tails():
    for row in product(range(3), repeat=4):
        # 0,1 are valid prefixes, 2 fails. Test possible caps, including failure.
        for allowed in ((0,), (1,), (0, 1)):
            eligible = set(i for i, label in enumerate(row) if label in allowed)
            if not eligible:
                continue
            selected = Counter(next(i for i in perm if i in eligible)
                               for perm in permutations(range(4)))
            assert all(F(n, 24) == F(1, len(eligible)) for n in selected.values())
            first = Counter(next((i for i in seq if i in eligible), None)
                            for seq in product(range(4), repeat=3))
            miss = (1 - F(len(eligible), 4))**3
            assert F(first[None], 64) == miss
            assert all(F(first[i], 64) == (1 - miss) / len(eligible) for i in eligible)
    # Check at every public history of at most two exposed labels in a good row.
    lower, theta, lam, upper, floor = factors(8, 1, 1, 2, F(1), F(1, 4), 1)
    assert upper >= 1 and 0 < floor < 1
    for row in product(range(2), repeat=8):
        if not 3 <= row.count(0) <= 5:
            continue
        for label in range(2):
            count = row.count(label)
            assert lower <= count and F(3, 10) <= F(count, 8) <= lam
            for exposed in combinations(range(8), 2):
                remaining = count - sum(row[i] == label for i in exposed)
                assert F(remaining, 6) <= theta
                assert F(remaining, count) >= 1 - F(2) / lower
    histogram = Counter(sum(x) for x in product(range(2), repeat=16))
    r, _ = tail_exponents(16, F(1, 2), F(3, 4), 16, 1)
    _, v = tail_exponents(16, F(1, 2), F(0), 16, 1)
    bad = sum(n for j, n in histogram.items() if abs(j - 8) > 6)
    assert F(bad, 2**16) <= 2 * F(1, 2)**r
    assert F(histogram[0], 2**16) <= F(1, 2)**v
    # Truncated geometric tail sum plus its geometric remainder.
    prefix_trials = sum(F(sum(1 not in seq for seq in product((0, 1), repeat=i)), 2**i)
                        for i in range(8)) + 2 * F(1, 2)**8
    assert prefix_trials == 2
    return bad, histogram[0]


def counter_pool():
    # One accepted private cell, two other public positions and a raw target.
    good = 0
    for private in range(2):
        for x, y, target in product(range(3), repeat=3):
            good += target != 2 and target in (x, y, private)
    alpha = F(2, 3)
    mixture = sum(comb(2, j) * alpha**j * (1-alpha)**(2-j) *
                  alpha * (1 - F(1, 2)**(1+j)) for j in range(3))
    assert mixture == F(good, 54)
    return mixture


def raw_pool():
    # A prefix rejection can pass the verifier. Pool all other raw draws.
    # Compare the expected number of covered positions with the union formula.
    positions = 3
    total = count = any_hit = 0
    for row in product(range(8), repeat=positions):
        good = sum(row.count(y) >= 2 for y in row)
        total += 1
        count += good
        any_hit += int(good > 0)
    assert F(any_hit, total) <= F(count, total) == positions * (1 - F(7, 8)**(positions - 1))
    return F(any_hit, total), F(count, total)


def stopping_example():
    wins = success = signed = 0
    for target, a, b in product(range(4), repeat=3):
        if target == 0:
            if 0 not in (a, b):
                continue
            signed += 1
            wins += 1
        success += 1
    stopped = F(signed, 4 * success)
    assert F(wins, 64) == F(1, 4) * (1 - F(3, 4)**2) > 2 * stopped
    return F(wins, 64), stopped, 2 * stopped, F(wins, success), wins, success


def completion():
    # One probe, one request, three prepared rows. Prefer the known miss.
    counts = Counter()
    keys, limit, rows = 4, 2, 3
    for table in product(range(2), repeat=keys*rows):
        blocks = [table[i:i+keys] for i in range(0, len(table), keys)]
        selected = blocks[table[0]]
        counts["good"] += all(1 <= sum(block) <= 3 for block in blocks)
        counts["all"] += all(any(block[:limit]) for block in blocks)
        counts["counter"] += any(selected[:limit])
        for picks in product(range(keys), repeat=limit):
            counts["private"] += any(selected[i] for i in picks)
    total = 2**(keys * rows)
    private = F(counts["private"], total * keys**limit)
    public = F(counts["counter"], total)
    assert private >= F(counts["good"], total) * (1 - (1 - F(1, keys))**limit)
    assert public >= F(counts["all"], total) == (1 - F(1, 2)**limit)**rows
    return private, public


def reduction():
    # Blind output at key zero of the follower, with two independent starters.
    hits = 0
    for first, x, y, last, start_key in product(range(4), range(4), range(4), range(4), range(2)):
        hits += (start_key == 0 and first // 2 != x // 2 and
                 first // 2 == y // 2 and last == x)
    gap = F(hits, 2 * 4**4)
    assert gap == F(1, 2)**3 * F(1, 4)
    # A public probe then two uniform trials. The second row is chosen
    # adaptively. Ignore the output pair itself in the trial union.
    hit = trial_hit = total = 0
    for table in product(range(12), repeat=4):
        for i, j in product(range(2), repeat=2):
            other = j if table[i] == table[0] else j + 2
            trials = {i, other}
            possible = {0, 3} | trials
            wins = {c for c in possible if any(table[c] == table[u] for u in trials - {c})}
            hit += bool(wins)
            trial_hit += bool((wins & trials) - {0})
            total += 1
    ordinary = 1 - F(11, 12)**2
    correction = donors(1, 1, F(1, 2))
    assert F(hit, total) <= 4 * correction * ordinary
    assert F(trial_hit, total) <= 2 * correction * F(1, 12)
    assert F(hit, total) <= 2 * correction * (ordinary + F(1, 12))
    return gap, F(hit, total)


def uniform_policy(t):
    # Probe the first row and one cell of the second. A fresh third row
    # is available to sign when all three marks differ.
    wins = 0
    for a, b, c, x in product(range(t), repeat=4):
        if len({a, b, c}) == 3:
            matched = 2 if x in (a, b, c) else 0
        elif a == b or c == x:
            matched = 2
        else:
            matched = len({a, b} & {c, x})
        wins += matched * t + (2 - matched)
    return F(wins, 2 * t**5)


def counter_policy(t):
    wins = 0
    for word in product(range(t + 1), repeat=4):
        valid = [x for x in word if x < t]
        if len(valid) != len(set(valid)):
            wins += (t + 1)**2
        elif valid:
            wins += t + 1
        else:
            wins += t
    return F(wins, (t + 1)**6)


CASES = (("uniform", 1, 5, 8, 4), ("uniform", 2, 4, 16, 4),
         ("prefix", 2, 2, 6, 2), ("private", 2, 4, 10, 4),
         ("counter", 2, 4, 10, 4))


def general_bound(case, n, baseline):
    kind, keys, _, t, q = case
    if kind == "counter":
        alpha = F(t, t + 1)
        expected = sum(comb(q, j) * alpha**j * (1-alpha)**(q-j)
                       * alpha * (1 - (1 - F(1, t))**(n+j)) for j in range(q + 1))
        return min(1, (q + 1) * expected)
    alpha = F(t, t + 1) if kind == "private" else F(1)
    prefixes = 2 if kind == "prefix" else 1
    rho = alpha / prefixes
    eta = F(1, 2) if rho < 1 else F(0)
    power = keys * rho * eta**2 // 3
    delta = min(1, 2 * prefixes * (n+q+1) * F(1, 2)**power) if rho < 1 else 0
    assert row_risk(keys, rho, eta, prefixes, n + q + 1, 1) == (delta <= F(1, 2))
    upper = factors(keys, n, q, prefixes, alpha, eta, 1)[3]
    return min(1, baseline * upper + delta)


def games():
    results = []
    for name in ("uniform", "prefix", "private", "counter"):
        tiny = (name, 2, 2, 2, 1)
        assert optimum(*tiny, full=True)[0] == optimum(*tiny)[0]
    for case in CASES:
        kind, keys, messages, t, q = case
        value, states, policy = optimum(*case, policy=True)
        schedule = (0, 1) if kind == "prefix" else (0,)
        assert solve(*case, schedule, policy=policy) == value
        n = 2 if kind == "prefix" else 1
        if kind == "prefix":
            sigma = (1 - (1 - F(1, t))**2) / 2
        else:
            sigma = F(1, t + int(kind != "uniform"))
        baseline = (q+1) * sigma
        general = general_bound(case, n, baseline)
        distinct = sum(len(set(x)) == q for x in product(range(t), repeat=q))
        assert distinct == falling(t, q)
        cap = 1 - F(distinct, t**q) * (1 - min(1, F(n, t)))
        assert value <= min(cap, general)
        if kind == "uniform":
            factor = factors(keys, n, q, 1, F(1), F(0), 1)[3]
            assert factor == 1 + F(q, keys)
            assert baseline < value <= baseline * factor
            if keys == 1:
                assert value == cap
            else:
                assert value == uniform_policy(t)
        elif kind == "counter":
            assert baseline < counter_policy(t) <= value
        results.append((case, value, baseline, general, cap, states))
    return results


def run():
    checks = [("forest C", forests()), ("replacement success and witness sum", essential()),
              ("two-stage thinning", thinning()), ("row and trial bad words", rows_and_tails()),
              ("counter pool", counter_pool()), ("raw pool", raw_pool()),
              ("private and public completion", completion()), ("stopping", stopping_example()),
              ("rejected output and relaxed trial game", reduction())]
    return checks, games()
