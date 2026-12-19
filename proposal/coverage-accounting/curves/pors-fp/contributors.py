"""Contributor counts by cut and the expansion by first completion time."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from pairs import marked_paths
from parameters import PUBLISHED
from trees import Tree

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

SCALE = 1 << 62
GRID = 1 << 64
CUT = 5
LAST = 6


def pop(mask):
    return bin(mask).count("1")


def shapes(c):
    """Representative cut masks with their orbit sizes."""
    if not c:
        return [(0, 1), (1, 1)]
    ch = shapes(c-1)
    return [(i + (j << (1 << (c-1))), a*b*(1+(i != j)))
            for i, a in ch for j, b in ch if i <= j]


def profiles():
    @lru_cache(None)
    def relative(n, c, above):
        """Count submasks or supermasks of n by prefix counts."""
        if not c:
            if above:
                return {(1,): 1} if n else {(1,): 1, (0,): 1}
            return {(0,): 1, (1,): 1} if n else {(0,): 1}
        cut = 1 << (c-1)
        a = relative(n >> cut, c-1, above)
        b = relative(n & ((1 << cut)-1), c-1, above)
        out = Counter()
        for x, v in a.items():
            for y, w in b.items():
                z = tuple(i+j for i, j in zip(x, y))
                out[(int(z[0] > 0),)+z] += v*w
        return out
    return relative


@lru_cache(None)
def partitions(q, w, r):
    """Multiplicities at the w distinct parents."""
    if w == 0:
        return ((),) if q == 0 else ()
    return tuple((i,)+other for i in range(1, min(q, r)+1)
                 for other in partitions(q-i, w-1, i))


@lru_cache(None)
def step(q, w, g, r):
    """All laws of the next union size allowed by the multiplicities."""
    options = set()
    for parts in partitions(q, w, r):
        @lru_cache(None)
        def walk(j, left):
            if j == len(parts):
                return {(0, ())} if not left else set()
            count = parts[j]
            res = set()
            for n in range(min(left, count)+1):
                for extra, singles in walk(j+1, left-n):
                    if n:
                        res.add((extra+1, singles))
                    elif count > 1:
                        res.add((extra, singles+(count,)))
                    else:
                        res.add((extra, singles))
            return res
        options.update(walk(0, g))
        walk.cache_clear()
    laws = []
    for b, groups in options:
        probs = [1]
        for d in groups:
            factor = (1 << (d-1))-1
            probs = [x+y*factor for x, y in zip(probs+[0], [0]+probs)]
        laws.append(tuple((w+b+i, n) for i, n in enumerate(probs)))
    return tuple(laws)


def future(k, r):
    @lru_cache(None)
    def remaining(levels, q):
        high = sum(min(k, q << d) for d in range(levels))
        low = sum(max(q, (k+(1 << d)-1) >> d) for d in range(1, levels+1))
        return low, high

    @lru_cache(None)
    def tail(levels, q, w, cost, need):
        if need <= 0:
            return SCALE, SCALE
        if not levels or q == w or need > q-w+(levels-1)*(k-w):
            return 0, 0
        need -= q-w
        cost -= q
        if need <= 0:
            return SCALE, SCALE
        low, high = SCALE, -1
        for a in range(q, min(2*q, k)+1):
            lo, hi = remaining(levels-1, a)
            if not lo <= cost <= hi or a << (levels-1) < k:
                continue
            for law in step(q, w, a-q, r):
                den = left = right = 0
                for b, n in law:
                    x, y = tail(levels-1, a, b, cost, need)
                    left += n*x
                    right += n*y
                    den += n
                low = min(low, left//den)
                high = max(high, -(-right//den))
        assert high >= low
        return low, high
    return tail


def singles(h, k, m, c, accepted):
    """Suffix histograms for a fixed mask. Check the totals before flooring."""
    cap = m+k-1
    bits = 8*((k*(h+1)+2+7)//8)
    out = defaultdict(dict)
    for i, hist in enumerate(marked_paths(h, k, cap, c, bits), 1):
        total = 0
        for path, val in hist.items():
            val >>= 2*bits*sum(path[:-1])
            mask = (1 << (2*bits))-1
            costs = []
            while val:
                costs.append(val & mask)
                val >>= 2*bits
            if any(costs):
                out[path][i] = costs
                ways = 1
                for u, v in zip(path, path[1:]):
                    ways *= comb(u, v-u) << (2*u-v)
                total += ways*sum(costs)
        assert total == accepted*comb(k, i)
    return out


def choices(k, r):
    return sum((-1)**(r-j)*comb(r, j)*comb(j*k, k) for j in range(r+1))


def intervals(h, k, m, c, accepted, last):
    """Use r nonempty sides for every r from two through last."""
    assert 1 <= c < h and 2 <= last <= k
    hist = singles(h, k, m, c, accepted)
    unit = (last*(GRID.bit_length()+k)+2**c+2+7)//8
    bits = 8*unit
    packed = {p: {(i, p[-1]): sum(((v*GRID)//accepted) << ((i*(h-c)-j)*bits)
                                  for j, v in enumerate(costs) if v)
                  for i, costs in data.items()} for p, data in hist.items()}
    values = [defaultdict(int) for _ in range(last+1)]
    relative = profiles()
    for n, mult in shapes(c):
        size = pop(n)
        if not 0 < size <= k:
            continue
        coeff = Counter()
        for p, val in relative(n, c, True).items():
            w = p[-1]
            if w <= k:
                coeff[sum(p[:-1]), w] += mult*val*(-1)**(w-size)
        single = defaultdict(int)
        for p, x in relative(n, c, False).items():
            for key, val in packed.get(p, {}).items():
                single[key] += val*x
        poly = single
        for r in range(2, last+1):
            nxt = defaultdict(int)
            for (i, u), val in poly.items():
                for (j, v), weight in single.items():
                    if i+j <= k and (r < last or i+j == k):
                        nxt[i+j, u+v] += val*weight
            for (i, q), val in nxt.items():
                if i == k:
                    for (cost, w), cnt in coeff.items():
                        if w <= q:
                            values[r][cost, w, q] += val*cnt
            poly = nxt
    relative.cache_clear()
    result = {}
    for r in range(2, last+1):
        lo = hi = tot = 0
        tail = future(k, r)
        loss = -(-SCALE*k*k*(r-1)//(2 << (h-c)))
        for (cost, w, q), val in values[r].items():
            assert val >= 0
            buf = val.to_bytes(((h-c)*k+1)*unit, 'little')
            for s in range((h-c)*k+1):
                offset = (h-c)*k-s
                count = int.from_bytes(buf[offset*unit:(offset+1)*unit], 'little')
                if count:
                    x, y = tail(h-c, q, w, s, s+cost-(m+k-1))
                    lo += count*max(0, x-loss)
                    hi += count*y
                    tot += count
        expected = choices(k, r)*GRID**r
        assert 0 <= tot <= expected
        hi += (expected-tot)*SCALE
        result[r] = F(lo, GRID**r*SCALE), F(hi, GRID**r*SCALE)
        tail.cache_clear()
    return result


class Contributions:
    def __init__(self, t, k, pair, disjoint, ranges, limit):
        total = comb(t, k)
        # Every target leaf is opened with probability rho. An unused
        # position before completion misses a nonempty set of at most k leaves.
        rho = F(k, t)
        eta = max(F(0), 1-k*rho)
        extra = 1-rho-eta
        self.eta = eta
        both = total*pair-1-disjoint
        assert ranges[2][0] <= both <= ranges[2][1]
        bounds = {1: (F(1),)*2, 2: (both,)*2}
        for g in range(3, k+1):
            lo, hi = ranges.get(g, (F(0), F(choices(k, g))))
            assert 0 <= lo <= hi <= choices(k, g)
            bounds[g] = lo, hi

        # Coefficients of the first-completion expansion. Positions in a gap
        # contribute either eta, or the excess avoidance probability over eta.
        self.cells = [(F(1, total),)*2, (pair-F(1+eta, total),)*2]
        assert 0 <= disjoint-eta <= extra
        # Coefficients of the product of the gap series. The i-th gap
        # has at most k-i+1 target leaves still missing.
        minimum = {1: [F(1)]+[F(0)]*(limit-1)}
        for i in range(2, k+1):
            x = max(F(0), 1-(k-i+1)*rho-eta)
            row = minimum[i-1].copy()
            for d in range(1, limit):
                row[d] += x*row[d-1]
            minimum[i] = row
        for j in range(3, limit):
            # For one used position the mean excess is known exactly.
            lower = (disjoint-eta)**(j-1)
            upper = (disjoint-eta)*extra**(j-2)
            for g in range(2, min(k, j)+1):
                lower += bounds[g][0]*minimum[g][j-g]
                upper += bounds[g][1]*comb(j-1, g-1)*extra**(j-g)
            assert 0 <= lower <= upper
            self.cells.append((lower/total, upper/total))

        self.rows = [{}]
        for r in range(1, limit):
            row = self.rows[-1].copy()
            for j in range(1, r+1):
                row[j-1] = row.get(j-1, 0) + comb(r-1, j-1)*eta**(r-j)
            self.rows.append(row)
        assert self.local(2) == (pair, pair)

    def project(self, form, cast=F):
        """Map the visit coefficients. Leave the separate two tails unchanged."""
        assert len(form) == len(self.rows)+2
        out = [cast(F(0))]*len(self.cells)
        for x, row in zip(form, self.rows):
            if x:
                for i, a in row.items():
                    out[i] += x*cast(a)
        return out + form[-2:]

    def local(self, r, second=False):
        form = [F(0)]*(len(self.rows)+2)
        form[r] = F(1)
        if second:
            form[r+1:r+3] = [F(-2), F(1)]
        weights = self.project(form)
        return tuple(sum((a*ends[side if a >= 0 else 1-side]
                          for a, ends in zip(weights, self.cells)), F(0))
                     for side in range(2))

    def lower_second(self, r, through):
        """Lower bound after removing the positive factor eta**r."""
        eta = self.eta
        assert eta > 0 and (r+1)*(1-eta) <= through
        result = -(1-eta)*self.cells[0][0]
        for j in range(2, min(through, r+2)+1):
            coeff = comb(r, j-2)*(1-(r+1)*(1-eta)/(j-1))/eta**(j-1)
            result += coeff*self.cells[j-1][int(coeff < 0)]
        return result

    def positive_end(self, through):
        """Last consecutive positive certificate, without locating a sign change."""
        r = 0
        while (r+1)*(1-self.eta) <= through and self.lower_second(r, through) > 0:
            r += 1
        return r-1


if __name__ == "__main__":
    t, k, m = PUBLISHED
    accepted = sum(Tree(t, k).distribution()[k][:m+1])
    for r, (x, y) in intervals(t.bit_length()-1, k, m, CUT, accepted, LAST).items():
        print(r, x, y)
