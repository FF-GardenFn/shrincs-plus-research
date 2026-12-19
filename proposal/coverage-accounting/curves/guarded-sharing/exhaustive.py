"""Small finite experiments independent of the transition and avoidance counts."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product

from curves import curves, example
from local import histogram, numerators
from parameters import PLAIN, Setting


class Graph:
    """One bit per vertex. The operations are in topological order."""
    def __init__(self):
        self.operations = []
        self.next_bit = 1

    def node(self, *inputs):
        bit = self.next_bit
        self.next_bit <<= 1
        if inputs:
            self.operations.append((sum(inputs), bit))
        return bit

    def chain(self, start, length):
        points = [start]
        for _ in range(length):
            points.append(self.node(points[-1]))
        return points

    def tree(self, roots, caps):
        # Paths store entire sibling chains, in root-to-leaf order.
        paths = [[] for _ in roots]
        level = roots
        for step, c in enumerate(reversed(caps)):
            edges = [self.chain(node, c) for node in level]
            for x, path in enumerate(paths):
                path.insert(0, edges[(x >> step) ^ 1])
            level = [self.node(a[-1], b[-1]) for a, b in zip(edges[::2], edges[1::2])]
        assert len(level) == 1
        return level[0], paths

    def outer(self, roots):
        root, paths = self.tree(roots, [0] * (len(roots).bit_length() - 1))
        return root, [sum(chain[0] for chain in path) for path in paths]

    def close(self, known):
        for required, output in self.operations:
            if known & required == required:
                known |= output
        return known

    def child(self, s, codes):
        """Construct from the last layer backward. Then list every signature."""
        openings = {}
        for i in reversed(range(s.layers)):
            roots = []
            for o in range(s.t if i else s.O):
                guards = [self.chain(self.node(), s.caps[-1]) for _ in range(s.t)]
                leaves = [self.node(g[-1]) if i == s.layers - 1 else self.node(g[-1], below[x])
                          for x, g in enumerate(guards)]
                root, paths = self.tree(leaves, s.caps[:-1])
                roots.append(root)
                for x in range(s.t):
                    chains = paths[x] + [guards[x]]
                    for e in codes:
                        openings[i, o, x, e] = sum(chain[-1 - depth] for chain, depth in zip(chains, e))
            below = roots
        root, initial = self.outer(roots)
        encodings = []
        for start in range(s.O):
            for route in product(product(range(s.t), codes), repeat=s.layers):
                o, mask = start, initial[start]
                for i, (x, e) in enumerate(route):
                    mask |= openings[i, o, x, e]
                    o = x
                encodings.append(mask)
        return root, encodings

    def build(self, s):
        codes = [e for e in product(*(range(c + 1) for c in s.caps)) if sum(e) == s.E]
        assert len(codes) == s.N
        coordinates, roots = [], []
        for _ in range(s.K):
            children = [self.child(s, codes) for _ in range(s.B)]
            root, paths = self.outer([v for v, _ in children])
            roots.append(root)
            coordinates.append([path | mask for path, (_, enc) in zip(paths, children) for mask in enc])
        # The multi-coordinate test has two roots.
        assert 1 <= s.K <= 2
        public = roots[0] if s.K == 1 else self.node(*roots)
        enc = [sum(masks) for masks in product(*coordinates)]
        assert len(set(enc)) == s.U == len(enc)
        assert all(self.close(mask) & public for mask in enc)
        return public, enc


def check_sign_estimates(g, routes, s):
    """Check the single and pair supply estimates for every target.
    This toy graph has no bucket or initial-owner path.
    """
    assert s.B == s.O == s.K == 1
    T = s.t ** 2
    S = T * s.N
    closed = [g.close(mask) for mask in routes]
    for goal in routes:
        bits = []
        while goal:
            bits.append(goal & -goal)
            goal ^= bits[-1]
        assert len(bits) == s.layers * (s.L + 1)

        def supplied(mask):
            return F(sum(bool(x & mask) for x in closed), len(closed))

        rare = min(map(supplied, bits))
        assert F(1, S) <= rare <= F(1, T)
        assert all(supplied(i | j) >= rare + F(1, 2 * S) for i, j in combinations(bits, 2))
    # Visits to the second target owner. Check the generating function
    # in the grant estimate by enumerating the first slot of each history.
    for r in range(5):
        counts = [slots.count(0) for slots in product(range(s.t), repeat=r)]
        moment = sum(F(1, 4 ** m) for m in counts) / len(counts)
        assert moment == (1 - F(3 * s.t, 4 * T)) ** r
        assert F(sum(m <= 1 for m in counts), len(counts)) <= 4 * moment


def enumerate_graph(s, limit):
    """Count all ordered histories, merging equal pools with multiplicities.
    Each target ranges over all legal ranks. Count raw rank and threshold
    failures separately, grouping identical low threshold bits.
    """
    g = Graph()
    public, routes = g.build(s)
    if s.name == "rank" and s.threshold == 1 << 32:
        check_sign_estimates(g, routes, s)
    assert s.threshold % (1 << 30) == 0
    accepted = Counter(z for y, z in product(range(4), range(1 << s.width))
                       if y << 30 < s.threshold and z < len(routes))
    space = 4 << s.width
    assert set(accepted) == set(range(len(routes))) and len(set(accepted.values())) == 1
    assert F(sum(accepted.values()), space) == s.tau
    if s.name == "rank":
        # Enumerate two counter trials, conditioning on at least one pass.
        # All legal ranks must be equally frequent at the first pass.
        trials = [z if (y << 30) < s.threshold and z < s.U else None
                  for y, z in product(range(4), range(1 << s.width))]
        first = Counter(a if a is not None else b for a, b in product(trials, repeat=2))
        assert F(first.pop(None, 0), space ** 2) == (1 - s.tau) ** 2
        assert set(first) == set(accepted) and len(set(first.values())) == 1
    expected = curves(s, limit)
    pools = Counter({public: 1})
    for r in range(limit + 1):
        assert sum(pools.values()) == len(routes) ** r
        successes = 0
        if r == 2:
            counts = [0] * s.U
        for mask, multiplicity in pools.items():
            known = g.close(mask)
            if r == 2:
                for i, goal in enumerate(routes):
                    if known & goal == goal:
                        counts[i] += multiplicity
            else:
                successes += multiplicity * sum(known & goal == goal for goal in routes)
        if r == 2:
            successes = sum(counts)
            # Each target has 2U-1 pairs containing it. In the exceptional
            # two-layer case only these pairs work. Every other case has
            # at least two further pairs per target, in opposite orders.
            need = [x - (2 * s.U - 1) for x in counts]
            if s.layers == 2 and s.O == s.N == s.K == 1:
                assert max(need) == min(need) == 0
            else:
                assert min(need) >= 2
            assert all(x % 2 == 0 for x in need)
        raw = F(successes, len(routes) ** (r + 1))
        exact = F(successes * accepted[0], len(routes) ** r * space)
        assert raw == expected["raw histories"][r]
        assert exact == expected["exact"][r] == expected["paper bound"][r]
        if r < limit:
            new = Counter()
            for mask, multiplicity in pools.items():
                for h in routes:
                    new[mask | h] += multiplicity
            pools = new
    return expected


def check_local():
    """Directly list suppliers of every local subset on a two-level tree."""
    caps, E = (1, 1, 2), 2
    codes = [e for e in product(range(2), range(2), range(3)) if sum(e) == E]
    h = Counter()
    same, other = [], []
    for e in codes:
        supplies = []
        for x, f in product(range(4), codes):
            # Target is slot 00. A visit to 1* reconstructs the right half,
            # a visit to 01 reconstructs its own leaf.
            hits = (x >= 2 or f[0] >= e[0],
                    x == 1 or (x == 0 and f[1] >= e[1]),
                    x == 0 and f[2] >= e[2])
            supplies.append(sum(1 << j for j, hit in enumerate(hits) if hit))
        same.append(supplies[:len(codes)])
        other.append(supplies[len(codes):])
        for S in range(8):
            a = sum(not (z & S) for z in same[-1])
            d = sum(not (z & S) for z in other[-1])
            if a:
                h[a, d] += (-1) ** bin(S).count("1")
    assert histogram(caps, E) == {k: x for k, x in h.items() if x}
    H = numerators(caps, E, 3)
    for m in range(4):
        for v in range(m + 1):
            count = 0
            for yes, no in zip(same, other):
                for history in product(*([yes] * v + [no] * (m - v))):
                    known = 0
                    for mask in history:
                        known |= mask
                    count += known == 7
            assert H[m][v] == count


def check_grant():
    """Exercise the grant branch with a deliberately lowered local cutoff."""
    s = Setting("grant test", 1, 1, 1, 2, (1, 1), 1, cutoff=1)
    words = list(product(range(2), (0, 1), range(2), (0, 1)))
    # At most one owner visit requires a slot and code match. Above that
    # cutoff the relaxed event only requires a slot match.
    total = 0
    for (x, e, y, f), a, b in product(words, repeat=3):
        matching = [h for h in (a, b) if h[0] == x]
        total += any(h[2] == y and (len(matching) > 1 or h[3] == f) for h in matching)
    c = curves(s, 2)
    assert c["exact"][2] < F(total, len(words) ** 3) == c["paper bound"][2]


def pair_counts(O, layers, t=2):
    """Fixed plain target. Compare all ordered pairs with the two-state count."""
    target = (0,) * (layers + 1)
    full = (1 << layers) - 1
    masks = [sum(1 << i for i in range(layers) if z[i:i+2] == target[i:i+2])
             for z in product(range(O), *([range(t)] * layers))]
    need = each = 0
    for x, y in product(masks, repeat=2):
        need += x != full and y != full and x | y == full
        each += x == y == full
    A, D = 1, 2 * (O - 1)
    for _ in range(layers):
        A, D = A + D, (t - 1) * (2 * A + D)
    assert each == 1 and need == A + D - 2 * len(masks) + 1
    s = Setting("pairs", 1, 1, O, layers, (0,) * t.bit_length(), 0)
    c = curves(s, 2)["exact"]
    assert F(need - each, len(masks) ** 2) == c[2] - 2 * c[1]
    return need, each, len(masks) ** 2


def small_checks():
    check_local()
    check_grant()
    target = (2, 1, 0, 1)
    routes = list(product(range(4), range(2), range(2), range(2)))
    masks = [sum(1 << i for i in range(3) if h[i:i+2] == target[i:i+2]) for h in routes]
    assert sum(x | y | z == 7 for x, y, z in product(masks, repeat=3)) == 5245
    assert sum(x != 7 and y != 7 and x | y == 7 for x, y in product(masks, repeat=2)) == 26
    assert masks.count(7) == 1
    tests = [(PLAIN, 3), (Setting("binary", 1, 1, 2, 2, (0, 0), 0), 6),
             (Setting("edges", 1, 1, 1, 2, (1, 1, 2), 2), 2),
             (Setting("buckets", 1, 2, 1, 2, (1, 1), 1), 3),
             (Setting("coordinates", 2, 2, 1, 2, (0, 0), 0), 3)]
    small = [(s, limit, enumerate_graph(s, limit)) for s, limit in tests]
    assert small[0][2]["exact"] == [example(i) for i in range(4)]
    base = Setting("rank", 1, 1, 1, 2, (2, 2), 2)
    for power in range(3):
        s = replace(base, threshold=1 << (32 - power))
        small.append((s, 3, enumerate_graph(s, 3)))
    pair_counts(2, 3, 4)
    for t in (2, 4, 8):
        need, each, _ = pair_counts(1, 3, t)
        assert need == 2 * (t - 1) ** 2 and each == 1
    # Include both sides of the sharp layer threshold, with bucket choices.
    for layers, caps, E in [(2, (0, 0), 0), (3, (1, 1), 1)]:
        s = Setting("start", 1, 2, 1, layers, caps, E, threshold=1 << 31)
        c = enumerate_graph(s, 2)["exact"]
        diff = c[2] - 2 * c[1]
        if layers == 2:
            assert diff == -s.tau / s.U ** 2
        else:
            assert diff >= s.tau / s.U ** 2
    return small
