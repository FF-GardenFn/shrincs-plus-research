"""Exact finite probability checks. No hash or signature implementation is needed."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def leaf_example():
    """Count four-draw words by the bit mask of leaves in the first two positions."""
    leaves = 4
    histories = Counter()
    total = first = either = interleaved = 0
    for word in range(leaves**4):
        a, b, x, y = ((word >> shift) & 3 for shift in (0, 2, 4, 6))
        mask = (1 << a) | (1 << b)
        histories[mask] += 1
        total += 1
        first += bool(mask & (1 << x))
        either += bool(mask & ((1 << x) | (1 << y)))
        # Query x after seeing a. Reveal b only on a miss, then consider x again.
        interleaved += x == a or x == b or y in (a, b)
    mean, success = F(first, total), F(either, total)
    worst = max(F(bin(mask).count("1"), leaves) for mask in histories)
    # Independent count by repeated versus distinct historical draws.
    rates = {F(1, leaves): F(1, leaves), F(2, leaves): 1 - F(1, leaves)}
    assert mean == sum(weight * s for s, weight in rates.items())
    assert success == sum(weight * (1 - (1 - s)**2) for s, weight in rates.items())
    assert interleaved == either and worst == max(rates)
    assert mean < worst and success < 2 * mean
    return total, first, either, mean, worst, success, 2 * mean


def binomial(n, hit):
    return [comb(n, r) * hit**r * (1 - hit)**(n-r) for r in range(n+1)]


def fors_and_selection():
    """Enumerate two signing slots and one raw target. Keep the first passing trial
    among two per slot, conditioning on success. The optional toy encoding test
    correlates the two tree choices, independently of the prefix test.
    """
    p, h, k, t = 2, 2, 2, 2
    addresses = range(2**h)
    fields = list(product(range(t), repeat=k))
    raw = list(product(addresses, fields))

    def image(digest):
        address, indices = digest
        return {(address, j, indices[j]) for j in range(k)}

    images = {y: image(y) for y in raw}
    uniform = binomial(p, F(1, 2**h))
    curve = [(1 - (1 - F(1, t))**r)**k for r in range(p+1)]
    X = sum(weight * c for weight, c in zip(uniform, curve))
    results = []
    for filtered in (False, True):
        accepted = [v for v in fields if not filtered or v[0] == v[1]]
        local = []
        for r in range(p+1):
            hit = sum(y in accepted and all(any(v[j] == y[j] for v in history)
                                            for j in range(k))
                      for history in product(accepted, repeat=r) for y in fields)
            local.append(F(hit, len(accepted)**r * len(fields)))
        if not filtered:
            assert local == curve

        def select(prefix):
            kept = Counter()
            for stream in product(raw, repeat=2):
                for address, v in stream:
                    if (prefix is None or address >> 1 == prefix) and v in accepted:
                        kept[address, v] += 1
                        break
            return kept

        draws = {prefix: select(prefix) for prefix in (None, 0, 1)}
        for grouped in (False, True):
            visits, hits = Counter(), Counter()
            for a, na in draws[None].items():
                for b, nb in draws[a[0] >> 1 if grouped else None].items():
                    union = images[a] | images[b]
                    for target in raw:
                        r = int(a[0] == target[0]) + int(b[0] == target[0])
                        visits[r] += na * nb
                        if target[1] in accepted and images[target] <= union:
                            hits[r] += na * nb
            total = sum(visits.values())
            law = [F(visits[r], total) for r in range(p+1)]
            assert [F(hits[r], visits[r]) for r in range(p+1)] == local
            if not grouped:
                assert law == uniform
            direct = F(sum(hits.values()), total)
            assert direct == sum(mass * c for mass, c in zip(law, local))
            results.append(direct)
    assert results[0] == X
    return results


def pruning():
    """Global budget in the note's toy model. A sibling pair costs one child node,
    any other pair costs two. Each of two coordinates has two buckets.
    """
    pairs = list(combinations(range(4), 2))
    options = [(sum(1 << (4*b+i) for i in pair), 1 if pair[0]//2 == pair[1]//2 else 2)
               for b, pair in product(range(2), pairs)]
    raw = {x | (y << 8): 2 + a + b <= 5
           for (x, a), (y, b) in product(options, repeat=2)}
    accepted = [mask for mask, passed in raw.items() if passed]
    unions = Counter(x | y for x, y in product(accepted, repeat=2))
    cover = joint = 0
    for union, count in unions.items():
        for target, passed in raw.items():
            if union & target == target:
                cover += count
                joint += count * passed
    total = len(accepted)**2 * len(raw)
    beta = sum(mass * F(comb(min(2*j, 4), 2), comb(4, 2))
               for j, mass in enumerate(binomial(2, F(1, 2))))
    assert 0 < F(joint, total) < F(cover, total) <= beta**2
    return joint, cover, total, beta**2


def chains():
    """Two independent one-coordinate blocks. Each chooses two of four chains.
    Keep siblings, and assign depths 0 and 1 in either order. Test block products
    by counting every pair of full histories and raw targets via their block events.
    """
    raw = [tuple(zip(pair, depths)) for pair in combinations(range(4), 2)
           for depths in [(0, 1), (1, 0)]]
    accepted = [x for x in raw if x[0][0] // 2 == x[1][0] // 2]
    events = []
    for x, y in product(accepted, repeat=2):
        frontier = [max((d for u, d in x+y if u == i), default=-1) for i in range(4)]
        for target in raw:
            covered = all(frontier[u] >= d for u, d in target)
            missed = any(all(dict(entry).get(u, -1) < d for entry in (x, y))
                         for u, d in target)
            assert covered == (not missed)
            events.append(target in accepted and covered)
    gamma = F(sum(events), len(events))
    joint = F(sum(a and b for a, b in product(events, repeat=2)), len(events)**2)
    assert joint == gamma**2
    return joint


def rank_and_buckets():
    """Exhaust reduced-width threshold and rank fields, including unused ranks.
    For the power and address average use a child requiring one matching label.
    """
    width, threshold, valid = 2, 3, 3
    ell = (valid - 1).bit_length()
    trials = list(product(range(2**width), range(2), range(2**ell)))
    kept = Counter((i, z) for f, i, z in trials if f < threshold and z < valid)
    tau = F(sum(kept.values()), len(trials))
    assert tau == F(threshold, 2**width) * F(valid, 2**ell)
    assert len(kept) == 2 * valid and len(set(kept.values())) == 1

    # Two coordinates, two buckets each. Use one independent threshold bit
    # for the whole target and a full rank space of bucket pairs.
    choices = list(product(range(2), repeat=3))
    counts, hits = Counter(), Counter()
    for a, b, y in product(choices, repeat=3):
        local = [entry for entry in (a, b) if entry[0] == y[0]]
        for passed in (False, True):
            counts[len(local)] += 1
            hits[len(local)] += passed and all(any(d[j] == y[j] for d in local)
                                               for j in (1, 2))
    average = F(0)
    for r, mass in enumerate(binomial(2, F(1, 2))):
        match = sum(binomial(r, F(1, 2))[1:])
        fixed = F(1, 2) * match**2
        assert F(hits[r], counts[r]) == fixed
        average += mass * fixed
    assert F(sum(hits.values()), sum(counts.values())) == average
    return tau, average
