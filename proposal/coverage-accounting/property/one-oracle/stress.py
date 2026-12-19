"""Exact stress cases for the counting proofs. All games use posterior.solve."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import comb, prod
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

import certificate
from posterior import solve


KINDS = ("uniform", "prefix", "private", "counter")


def limits(args):
    mode, keys, _, t, q, plan = args
    n = len(plan)
    alpha = F(t, t+1) if mode in ("private", "counter") else F(1)
    s = F(1, 2 if mode == "prefix" else 1)
    miss = 1 - F(1, t)
    blocks = []
    for follow in plan:
        if follow:
            blocks[-1] += 1
        else:
            blocks.append(1)
    one = alpha * (1 - prod(1-s+s*miss**c for c in blocks))
    bare = (q+1) * one

    # A raw additional supplier misses this particular leaf with
    # probability 1-alpha/t. This evaluates the binomial mixture directly.
    def public(j):
        return alpha * (1 - miss**n * (1-alpha/t)**j)

    pooled = (q+1) * public(q)
    split = public(q) + q * public(max(0, q-1))
    if mode == "counter":
        return bare, pooled, split, None
    if mode == "uniform":
        return bare, bare*(1+F(q, keys)), one*(q+1+F(q*q, keys)), split
    # With at most three keys and eta=1/2 the bad-row allowance is one.
    # For the separate unconditional estimate use unit envelopes, d=1.
    assert keys <= 3
    return bare, F(1), one*(q+1+q*q)/(alpha*s*s), split if s == 1 else None


def schedule(kind):
    return (0, 1) if kind == "prefix" else (0, 0)


def grid(games):
    cases = []
    expected = {}
    for case, value, baseline, general, _, _ in games:
        args = case + ((0, 1) if case[0] == "prefix" else (0,),)
        expected[args] = value
        bare, main, _, _ = limits(args)
        assert (bare, min(1, main)) == (baseline, general)
        cases.append(args)
    for kind, keys, messages, t, q in product(KINDS, (1, 2), (1, 2, 3), (2, 17), range(3)):
        plans = ((0, 1), (0, 1, 0)) if kind == "prefix" else ((0,), (0, 0))
        for plan in plans:
            cases.append((kind, keys, messages, t, q, plan))
    for kind, t, q in product(KINDS, (3, 31), range(3)):
        cases.append((kind, 3, 2, t, q, schedule(kind)))
    for kind in KINDS:
        cases.append((kind, 2, 2, 97, 2, schedule(kind)))
    assert len(set(cases)) == len(cases)
    counts = Counter()
    results = {}
    for args in cases:
        kind, keys, messages, t, q, plan = args
        val = solve(*args)
        if args in expected:
            assert val == expected[args]
        forced = solve(*args, force=True) if len(plan) > 1 else val
        base, main, new, pool = limits(args)
        different = prod(max(0, 1-F(i, t)) for i in range(q))
        leaf = 1 - different * (1-min(1, F(len(plan), t)))
        assert forced <= val <= min(leaf, main, new, pool if pool is not None else 1)
        counts["above"] += val > base
        counts["stop"] += val > forced
        results[args] = val, forced, main, new
    first = solve("prefix", 2, 2, 6, 2, (0,))
    best, both, _, _ = results["prefix", 2, 2, 6, 2, (0, 1)]
    assert best == prefix_policy(6) > max(first, both)
    counter, _, loose, sharp = results["counter", 2, 2, 2, 1, (0,)]
    large, _, _, unit = results["prefix", 2, 2, 97, 2, (0, 1)]
    assert counter <= sharp < loose < 1 and large <= unit < 1
    capped = 0
    for kind, cap, q in product(KINDS, (1, 2), range(3)):
        args = kind, 2, 2, 11, q, schedule(kind)
        val = solve(*args, cap=cap, return_digest=True)
        _, main, new, pool = limits(args)
        assert val <= min(main, new, pool if pool is not None else 1)
        capped += 1
    return [
        ("independent games, above bare, gain from stopping, extra capped",
         (len(cases), counts["above"], counts["stop"], capped)),
        ("prefix one, both, optional, stopping gain", (first, both, best, best-max(first, both))),
        ("counter optimum, pooled, split", (counter, loose, sharp)),
        ("prefix large alphabet and unit bound", (large, unit)),
    ]


def witnesses():
    # All monotone Boolean functions on sets of three possible marks.
    def union(values):
        mask = 0
        for i in values:
            mask |= 1 << i
        return mask

    rules = sharp = 0
    masks = range(8)
    for rule in product((0, 1), repeat=8):
        if any(rule[x] > rule[x | y] for x, y in product(masks, repeat=2)):
            continue
        rules += 1
        d = max((bin(x).count("1") for x in masks if rule[x] and not any(
            rule[y] for y in masks if y != x and (x | y) == x)), default=0)

        def covers(seq):
            return rule[union(seq)]

        for m in range(4):
            counts = Counter()
            for values in product(range(3), repeat=m):
                if not covers(values):
                    continue
                needed = tuple(i for i in range(m) if not covers(values[:i]+values[i+1:]))
                assert len(needed) <= d
                for j in range(len(needed)+1):
                    for subset in combinations(needed, j):
                        counts[subset] += 1
                # Start with a successful filled list. Give the replacement
                # positions arbitrary old marks and try every restoration.
                for j in range(min(m, 2)+1):
                    for positions in combinations(range(m), j):
                        for old in product(range(3), repeat=j):
                            def restore(keep):
                                row = list(values)
                                for pos, mark in zip(positions, old):
                                    if pos not in keep:
                                        row[pos] = mark
                                return row

                            for r in range(j+1):
                                for keep in combinations(positions, r):
                                    row = restore(keep)
                                    if covers(row) and all(not covers(restore(set(keep)-{i}))
                                                           for i in keep):
                                        assert all(not covers(row[:i]+row[i+1:]) for i in keep)
            for j in range(min(m, d)+1):
                equal = {counts[S] for S in combinations(range(m), j)}
                assert len(equal) == 1
                left, right = equal.pop()*comb(m, j), counts[()]*comb(d, j)
                assert left <= right
                sharp += int(j > 0 and left == right > 0)
    return rules, sharp


def rows():
    # The order of categories is enough to test the conditional probabilities.
    histories = 0
    worst = [F(0)] * 3
    for a, b in product(range(3, 6), repeat=2):
        hist = (a, b, 12-a-b)
        for length in range(4):
            for revealed in product(range(3), repeat=length):
                if any(revealed.count(c) > hist[c] for c in range(3)):
                    continue
                histories += 1
                for c in range(2):
                    vals = [F(hist[c]-revealed.count(c), 12-length), F(hist[c], a+b), F(1, hist[c])]
                    assert vals[0] <= F(5, 9) and F(3, 10) <= vals[1] <= F(5, 6)
                    assert vals[2] <= F(1, 3)
                    worst = [max(i, j) for i, j in zip(worst, vals)]
    for labels in product(range(3), repeat=3):
        ok = [i for i, v in enumerate(labels) if v != 2]
        for r in range(1, 4):
            for stream in (list(permutations(range(3), r)), list(product(range(3), repeat=r))):
                hit = Counter(next((x for x in seq if x in ok), None) for seq in stream)
                assert all(hit[x]*len(ok) == len(stream)-hit[None] for x in ok)
                if len(stream) == 3**r:
                    assert hit[None] == (3-len(ok))**r
    return histories, *worst


def trial_gap():
    # All six cells, both leader keys and the first two follower keys.
    unbounded = limited = total = 0
    for table in product(range(4), repeat=6):
        for a, x, y, b in product(range(2), repeat=4):
            total += 1
            pre = table[a] // 2
            if x == 0 and table[2]//2 != pre and table[3]//2 == pre and table[4+b] == table[2]:
                unbounded += 1
                limited += y == 1
    assert 2*limited == unbounded
    for cap in range(4, 10):
        miss = sum(1 not in word for word in product(range(2), repeat=cap-3))
        assert F(miss, 2**(cap-3)) == F(1, 2)**(cap-3)
    return F(unbounded, total), F(limited, total)


def prefix_policy(t):
    total = won = 0
    for a, b, c, d in product(range(2*t), repeat=4):
        cells = (a, b, c, d)
        for coin, pref in product(range(2), repeat=2):
            total += 1
            if a == b:
                signed = (coin,)
                out = 1-coin
            elif a//t == b//t:
                signed = (coin, pref)
                out = 2
            else:
                leader = 2+coin
                follower = next(i for i in (0, 1) if cells[i]//t == cells[leader]//t)
                signed = (leader, follower)
                out = 3-coin
            assert out not in signed
            won += any(cells[i] == cells[out] for i in signed)
    return F(won, total)


def real_full():
    total = hit = 0
    for table in product((0, 1), repeat=8):
        row = 4*table[0]
        for u, v, y in product(range(4), range(4), range(2)):
            total += 1
            hit += y in (table[row+u], table[row+v])
    assert F(hit, total) >= F(3, 4)*(1-F(3, 4))
    return F(hit, total)


def relaxed():
    records = []
    for keys, t, q, trials in product((1, 2), (2, 17), (0, 1), (1, 2, 3)):
        answer = solve("uniform", keys, 2, t, q, (0,)*trials, relax=True, return_digest=True)

        def cov(r):
            return 1-(1-F(1, t))**r

        bound = (1+F(q, keys))*((q+1)*cov(trials)+trials*cov(trials-1))
        assert answer <= bound
        records.append((answer/bound, answer, bound, keys, t, q, trials))
    high = max(r for r in records if r[2] < 1 and r[-1] > 1)
    return len(records), high[1], high[2]


def intervals():
    answers = []
    for s in (F(1, 2), F(1)):
        score = total = 0
        for addresses in product(range(4), repeat=4):
            if s < 1 and addresses[0]//2 != addresses[1]//2:
                continue
            for labels in product(range(4), repeat=4):
                total += 1
                score += all(any(x == addresses[-1] and (w >> z) % 2 == (labels[-1] >> z) % 2
                                 for x, w in zip(addresses[:-1], labels[:-1])) for z in range(2))
        law = certificate.visits([(2, 1), (1, 1)], F(1, 4), s)
        lo, hi = certificate.coverage(law, 2, 2)
        assert lo <= F(score, total) <= hi
        answers.append(F(score, total))
    for i in range(6):
        lo, hi = certificate.neglog(F(1, 2**i))
        assert lo <= i <= hi
    return tuple(answers)


def two_trees():
    """Exact key-only play with two uniform keys, messages, trees, slots and queries."""
    from functools import lru_cache
    from bounds import donors

    t = 8
    labels = tuple(product(range(t), repeat=2))
    cells = range(4)
    miss = 1 - F(1, t)

    def score(obs, selected, x):
        # A fixed final pair must obtain both leaves. Unobserved fields
        # are still independent across trees, conditional on this state.
        if x in selected:
            return F(0)
        unseen = sum(obs[i] is None for i in set(selected))
        answer = F(1)
        for tree in range(2):
            heard = {obs[i][tree] for i in selected if obs[i] is not None}
            if obs[x] is None:
                no_match = 1 - F(len(heard), t)
            else:
                no_match = int(obs[x][tree] not in heard)
            answer *= 1 - no_match * miss**unseen
        return answer

    @lru_cache(None)
    def best(obs, selected):
        value = max(score(obs, selected, x) for x in cells)
        if len(selected) < 2:
            for row in ((0, 1), (2, 3)):
                value = max(value, sum(best(obs, selected+(i,)) for i in row) / 2)
        used = len(obs) - obs.count(None)
        if used < 2:
            # Relabel each tree separately to put the first answer at (0,0).
            choices = labels if used else ((0, 0),)
            for i in cells:
                if obs[i] is None:
                    value = max(value, sum(best(obs[:i]+(v,)+obs[i+1:], selected)
                                           for v in choices) / len(choices))
        return value

    val = best((None,)*4, ())
    best.cache_clear()
    sigma = (1-miss**2)**2
    ordinary = donors(2, 2, F(1, 2))
    main = 3*ordinary*sigma
    split = (ordinary + 2*donors(2, 1, F(1, 2)))*sigma
    assert val <= split < main < 1
    return val, main, split


def run(games):
    return grid(games) + [
        ("two-tree optimum, general and split", two_trees()),
        ("monotone rules and tight positive moments", witnesses()),
        ("category histories and maxima", rows()),
        ("gap unlimited and cap four", trial_gap()),
        ("adaptive full mean", real_full()),
        ("relaxed games and tightest nontrivial multi-trial case", relaxed()),
        ("lower subdistributions grouped and independent", intervals()),
    ]
