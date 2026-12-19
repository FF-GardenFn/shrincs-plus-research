"""Left-filled binary trees, complete small curves and intersection moments."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def split(t):
    """Expand the leftmost t - 2**(h-1) bottom parents of a perfect tree."""
    if t == 2:
        return 1, 1
    quarter = 1 << ((t - 1).bit_length() - 2)
    left = min(2 * quarter, t - quarter)
    return left, t - left


class Tree:
    """Pack the coefficients in y as digits, keeping degrees in x separate."""

    def __init__(self, t, k):
        assert 1 <= k <= t
        self.t, self.k = t, k
        self.bits = 8 * ((comb(t, min(k, t // 2)).bit_length() + 8) // 8)
        self.y = 1 << self.bits
        self.unmarked = (1, 1)

    def join_at(self, left, right, s):
        # The extra sibling is needed exactly when just one side is touched.
        if s == 0:
            return left[0] * right[0]
        both = sum(left[i] * right[s-i]
                   for i in range(max(1, s+1-len(right)), min(s, len(left))))
        single = (left[s] * right[0] if s < len(left) else 0)
        single += (right[s] * left[0] if s < len(right) else 0)
        return both + (single << self.bits)

    def join(self, left, right):
        return tuple(self.join_at(left, right, s)
                     for s in range(min(self.k, len(left) + len(right) - 2) + 1))

    def coefficients(self, poly):
        size = self.bits // 8
        buf = poly.to_bytes((poly.bit_length() + 8) // 8, 'little')
        return [int.from_bytes(buf[i:i+size], 'little') for i in range(0, len(buf), size)]

    def distribution(self):
        @lru_cache(None)
        def visit(n):
            if n == 1:
                return self.unmarked
            if n & (n-1) == 0:
                # Each set of p active parents admits C(p, j-p) choices of
                # double children. Single children have two orientations.
                child = visit(n//2)
                return tuple(sum(comb(p, j-p) * child[p] << ((self.bits+1)*(2*p-j))
                                 for p in range((j+1)//2, min(j+1, len(child))))
                             for j in range(min(n, self.k)+1))
            a, b = split(n)
            return self.join(visit(a), visit(b))

        result = [self.coefficients(p) for p in visit(self.t)]
        assert all(sum(row) == comb(self.t, j) for j, row in enumerate(result))
        visit.cache_clear()
        return result


def shape_distribution(height, k):
    """Unweighted orbits of k-subsets by cost in the perfect tree."""
    tree = Tree(1 << height, k)
    poly = tree.unmarked
    for _ in range(height):
        ordered = tree.join(poly, poly)
        fixed = [0] * len(ordered)
        for i in range(0, len(ordered), 2):
            fixed[i] = sum(n << (tree.bits*2*m)
                           for m, n in enumerate(tree.coefficients(poly[i//2])))
        poly = tuple((x+y)//2 for x, y in zip(ordered, fixed))
    return tree.coefficients(poly[k])


# Inclusion and exclusion over orbits of mark sets.
def raw_terms(t, k):
    # Several terms can share base zero.
    terms = Counter()
    for j in range(k+1):
        terms[comb(t-j, k)] += (-1)**j * comb(k, j)
    return terms


def values(terms, total, histories, limit):
    """Return C(0)..C(limit-1), including the convention 0**0 = 1."""
    numbers = [0] * limit
    for b, coefficient in terms.items():
        p = coefficient
        for r in range(limit):
            numbers[r] += p
            p *= b
    return [Fraction(v, total * histories**r) for r, v in enumerate(numbers)]


def raw(t, k, limit):
    return values(raw_terms(t, k), 1, comb(t, k), limit)


def bound(t, k, limit):
    return [Fraction(comb(min(k*r, t), k), comb(t, k)) for r in range(limit)]


def shapes(tree):
    """Yield (size, multiplicity, contains, avoids) at the root, degree k only.

    A state records the orbit of marked leaves under child swaps. For large
    marked sets stream the larger child's states to keep storage bounded.
    """
    k = tree.k

    @lru_cache(None)
    def small(n, j):
        return tuple(states(n, j))

    def pairs(n, j):
        a, b = split(n)
        for i in range(max(0, j-b), min(a, j)+1):
            l = j-i
            if a == b and i > l:
                continue
            if a == b and i == l:
                group = small(a, i)
                for p, x in enumerate(group):
                    for q in range(p+1):
                        yield x, group[q], (1 if p == q else 2)
            else:
                if i > l:
                    a1, i1, b1, l1 = b, l, a, i
                else:
                    a1, i1, b1, l1 = a, i, b, l
                first = small(a1, i1)
                second = small(b1, l1) if l1 <= k//2 else states(b1, l1)
                for y in second:
                    for x in first:
                        yield x, y, (2 if a == b else 1)

    def states(n, j):
        if n == 1:
            if j == 0:
                yield 1, tree.unmarked, tree.unmarked
            else:
                yield 1, (0, 1), (1, 0)
            return
        for (u, c, d), (v, e, f), factor in pairs(n, j):
            contained = tree.join(c, e)
            yield u*v*factor, contained, tree.join(d, f) if j else contained

    for j in range(k+1):
        count = 0
        for (u, c, d), (v, e, f), factor in pairs(tree.t, j):
            mult = u*v*factor
            count += mult
            yield j, mult, tree.join_at(c, e, k), tree.join_at(d, f, k)
        assert count == comb(tree.t, j)
    small.cache_clear()


def exact_terms(t, k, thresholds):
    """Group the inclusion-exclusion sum by the avoidance count."""
    tree = Tree(t, k)
    counts = tree.distribution()[k]
    accepted = [sum(counts[:m+1]) for m in thresholds]
    assert all(accepted)
    masks = [(1 << (tree.bits*(m+1))) - 1 for m in thresholds]
    mod = tree.y - 1
    assert mod > comb(t, k)
    terms = [Counter() for _ in thresholds]
    tally = [[0]*(k+1) for _ in thresholds]
    for j, mult, inc, exc in shapes(tree):
        for mask, table, sums in zip(masks, terms, tally):
            # Digit sums through m are at most binom(t,k).
            n = (inc & mask) % mod
            if n:
                b = (exc & mask) % mod
                sums[j] += mult*n
                table[b] += (-1 if j % 2 else 1)*mult*n

    for a, sums, table in zip(accepted, tally, terms):
        assert sums == [a*comb(k, j) for j in range(k+1)]
        assert sum(table.values()) == 0 and table[a] == a
    return list(zip(accepted, terms))


# Tight budgets permit starting at the accepted shapes and deleting marks.
def tight_terms(height, k, thresholds):
    labels = {}
    # ID 0 is empty. ID 1 is one marked leaf.
    nodes = [None, (0, 0, 0)]
    weight = [1, 1]

    def orbit_size(s, h):
        return weight[s] << (h-nodes[s][0]) if s else 1

    def branch(h, x, y):
        if x > y:
            x, y = y, x
        if not x:
            return y
        key = h, x, y
        if key not in labels:
            labels[key] = len(nodes)
            nodes.append(key)
            weight.append(orbit_size(x, h-1)*orbit_size(y, h-1)*(1 if x == y else 2))
        return labels[key]

    @lru_cache(None)
    def costs(h):
        return Tree(1 << h, min(k, 1 << h)).distribution()

    @lru_cache(None)
    def select(h, j, m):
        """Exactly j marked leaves of cost m, one representative per orbit."""
        if not j:
            return (0,) if m == 0 else ()
        if not h:
            return (1,) if j == 1 and m == 0 else ()
        out = []
        valid = costs(h-1)
        for i in range(j//2+1):
            other = j-i
            if other > 1 << (h-1):
                continue
            for a in range(m+1 if i else 1):
                b = m-a-int(i == 0)
                if i == other and a > b:
                    continue
                if b < 0 or a >= len(valid[i]) or b >= len(valid[other]):
                    continue
                if not valid[i][a] or not valid[other][b]:
                    continue
                for x in select(h-1, i, a):
                    for y in select(h-1, other, b):
                        if i != other or a != b or x <= y:
                            out.append(branch(h, x, y))
        return tuple(out)

    @lru_cache(None)
    def delete(s):
        """All one-mark deletions with multiplicity."""
        if s == 1:
            return ((0, 1),)
        if not s:
            return ()
        h, x, y = nodes[s]
        dst = Counter()
        for child, n in delete(x):
            dst[branch(h, child, y)] += n
        for child, n in delete(y):
            dst[branch(h, x, child)] += n
        return tuple(dst.items())

    for m in thresholds:
        groups = [Counter() for _ in range(k+1)]
        for cost in range(m+1):
            for s in select(height, k, cost):
                groups[k][s] += orbit_size(s, height)
        accepted = sum(groups[k].values())
        assert accepted == sum(costs(height)[k][:m+1]) > 0
        for j in range(k, 0, -1):
            nxt = groups[j-1]
            for s, mult in groups[j].items():
                for r, count in delete(s):
                    nxt[r] += count*mult
            for key, val in nxt.items():
                assert val % (k-j+1) == 0
                nxt[key] = val//(k-j+1)
            assert sum(nxt.values()) == comb(k, j-1)*accepted

        terms = Counter()
        prev = {}
        for j, group in enumerate(groups):
            current = {}
            for s, mult in group.items():
                # hit[i] = (-1)^i sum of accepted superset counts over i-marks of s.
                hit = [0]*j
                for r, n in delete(s):
                    for i, count in enumerate(prev[r]):
                        hit[i] += count*n
                for i in range(j):
                    assert hit[i] % (j-i) == 0
                    hit[i] //= j-i
                size = orbit_size(s, height)
                assert mult % size == 0
                hit.append((-1)**j * (mult//size))
                current[s] = hit
                terms[sum(hit)] += (-1)**j * mult
            prev = current
        assert terms[accepted] == accepted and sum(terms.values()) == 0
        yield accepted, terms

    select.cache_clear()
    delete.cache_clear()
    costs.cache_clear()


# The target-untested curve on perfect trees.
def intersection_moment(h, k, m, j):
    """Sum of squared accepted completion counts for all j-mark sets.

    Group the marks by the number of occupied nodes at each depth.
    Along a fixed profile track only the additional, unmarked prefixes.
    """
    assert 0 < j < k
    extra = k-j
    bits = h*extra+1
    modulus = (1 << bits)-1
    masks = [(1 << (bits*(s+1)))-1 for s in range(h*extra+1)]
    full = comb((1 << h)-j, extra)**2

    @lru_cache(None)
    def transition(slots):
        # Unmarked parents have one or two active children. Each unused
        # sibling of a marked child can also become active.
        rows = []
        for a in range(extra+1):
            row = []
            for b in range(a+1):
                n = sum(comb(b, z)*2**(b-z)*comb(slots, a-b-z)
                        for z in range(min(a-b, b)+1))
                if n:
                    row.append((b, n))
            rows.append(row)
        return rows

    @lru_cache(None)
    def options(d, u):
        room = 1 << (d-1)
        return [(a, comb(u, a-u) << (2*u-a), transition(2*u-a))
                for a in range(max(u, (j+room-1)//room), min(2*u, j)+1)]

    @lru_cache(None)
    def costs(d, u):
        least = sum(max(u, (j+(1 << q)-1) >> q) for q in range(1, d+1))
        most = sum(min(j, u << q) for q in range(d))
        return least, most

    @lru_cache(None)
    def unrestricted(d, u):
        # Count completions hitting all u marked subtrees by inclusion-exclusion.
        return full*sum((-1)**q*comb(u, q)*comb((u-q) << d, j) for q in range(u+1))

    def descend(d, u, budget, counts):
        least, most = costs(d, u)
        if least > budget:
            return 0
        if most+(h-1)*extra <= budget:
            return unrestricted(d, u)
        budget -= u
        if d == 1:
            row = transition(2*u-j)[extra]
            value = sum((counts[b] << (bits*b))*n for b, n in row)
            ways = (value & masks[budget]) % modulus
            return ways**2 * (comb(u, j-u) << (2*u-j))
        result = 0
        shifted = [v << (b*bits) for b, v in enumerate(counts)]
        for a, multiplicity, matrix in options(d, u):
            nxt = [sum(shifted[b]*n for b, n in row) for row in matrix]
            result += multiplicity*descend(d-1, a, budget, nxt)
        return result

    return descend(h, 1, m+k-1, (1,)+(0,)*extra)


def untested(t, k, m, accepted, with_disjoint=False, with_counts=False):
    """U(2) on a perfect tree, using binomial moments of intersection size."""
    h = t.bit_length()-1
    assert t == 1 << h and k >= 2
    moments = [accepted**2, accepted**2*k*k//t]
    assert (accepted*k) % t == 0
    moments.extend(intersection_moment(h, k, m, j) for j in range(2, k))
    moments.append(accepted)
    # Invert the binomial moments as a second check on the counts.
    frequencies = [sum((-1)**(j-s)*comb(j, s)*moments[j] for j in range(s, k+1))
                   for s in range(k+1)]
    assert min(frequencies) >= 0 and sum(frequencies) == accepted**2
    hits = sum(n*comb(2*k-s, k) for s, n in enumerate(frequencies))
    assert hits == sum((-1)**j*n*comb(2*k-j, k-j) for j, n in enumerate(moments))
    u = Fraction(hits, accepted**2*comb(t, k))
    if with_counts:
        return u, Fraction(frequencies[0], accepted**2), frequencies
    if with_disjoint:
        return u, Fraction(frequencies[0], accepted**2)
    return u
