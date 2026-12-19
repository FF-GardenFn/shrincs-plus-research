"""Independent positive counts for four coordinates and two histories.

Each state records two history subsets and a target subset of their union.
There are no marked sets, alternating sums or interpolation grids here.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def merge(left, right, k, base, root=False):
    """Join the two halves, adding the cost of each unpaired active child.

    A cost triple (i,j,l) is stored as the index i + base*j + base**2*l.
    Adding indices then adds costs without a carry, even for a pair of trees.
    """
    rows = defaultdict(dict)
    for (a, b, c), first in left.items():
        for (d, e, f), second in right.items():
            sizes = a+d, b+e, c+f
            if max(sizes) > k or (root and sizes not in ((k, k, k), (k, 0, 0))):
                continue
            shift = (bool(a) != bool(d)) + base*(bool(b) != bool(e)) + base**2*(bool(c) != bool(f))
            counts = rows[sizes]
            for i, x in first.items():
                offset = i + shift
                for j, y in second.items():
                    counts[offset+j] = counts.get(offset+j, 0) + x*y
    return rows


def coordinate(p, base):
    """Build the tree from the bottom. First assume both labels match."""
    leaf = {v: {0: 1} for v in product((0, 1), repeat=3) if v[2] <= v[0] + v[1]}
    level = 1 << (p.t.bit_length() - 1)
    extra = p.t - level
    double = merge(leaf, leaf, p.k, base)
    nodes = [(2, double)]*extra + [(1, leaf)]*(level-extra)
    while len(nodes) > 1:
        layer, cache = [], {}
        for (a, left), (b, right) in zip(nodes[::2], nodes[1::2]):
            if (a, b) not in cache:
                cache[a, b] = merge(left, right, p.k, base, len(nodes) == 2)
            layer.append((a+b, cache[a, b]))
        nodes = layer

    tree = nodes[0][1]
    single = tree[p.k, 0, 0]
    assert sum(single.values()) == comb(p.t, p.k)
    local = tree[p.k, p.k, p.k]
    # With just one matching label the matching subset must equal the target.
    # The other history has an arbitrary subset and any nonmatching label.
    for i, x in single.items():
        for j, y in single.items():
            for target_cost in (i, j):
                index = i + base*j + base**2*target_cost
                local[index] = local.get(index, 0) + (p.D-1)*x*y
    return single, local


def square(counts):
    """Count ordered pairs of coordinates by their combined costs."""
    result = {}
    items = list(counts.items())
    for pos, (i, x) in enumerate(items):
        result[2*i] = result.get(2*i, 0) + x*x
        for j, y in items[:pos]:
            result[i+j] = result.get(i+j, 0) + 2*x*y
    return result


def direct_two(p):
    """Return the acceptance rate, joint, target-test-dropped and raw values."""
    assert p.K == 4 and p.t >= 2 and p.k >= 1
    # Each selected leaf has at most this many ancestors in a single tree.
    base = 2*p.k*(p.t-1).bit_length() + 1
    single, local = coordinate(p, base)
    pair = square(single)
    accepted = sum(x*y for i, x in pair.items() for j, y in pair.items() if i+j <= p.budget)
    assert accepted > 0
    pairs = square(local)
    # Prefix sums count all choices for the second pair within three caps.
    prefix = [0]*base**3
    for index, count in pairs.items():
        prefix[index] = count
    for step in (1, base, base**2):
        for index in range(len(prefix)):
            if index // step % base:
                prefix[index] += prefix[index-step]

    joint = dropped = 0
    for index, count in pairs.items():
        target, rest = divmod(index, base**2)
        second, first = divmod(rest, base)
        if max(first, second) > p.budget:
            continue
        i = min(base-1, p.budget-first)
        j = min(base-1, p.budget-second)
        dropped += count*prefix[i + base*j + base**2*(base-1)]
        if target <= p.budget:
            limit = min(base-1, p.budget-target)
            joint += count*prefix[i + base*j + base**2*limit]
    n = comb(p.t, p.k)
    total = n**4 * (p.D**4 * accepted)**2
    raw = Fraction(sum(local.values()), n*(p.D*n)**2)**4
    return Fraction(accepted, n**4), Fraction(joint, total), Fraction(dropped, total), raw
