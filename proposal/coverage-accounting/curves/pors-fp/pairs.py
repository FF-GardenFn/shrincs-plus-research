"""Two accepted histories on perfect trees. Print the nine full pair counts."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from parameters import APPENDIX
from trees import Tree, untested

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# Depth-limited assignment enclosure.
SCALE = 10**18


def orientations(u, a):
    """u marked parents have a marked children."""
    return comb(u, a-u) << (2*u-a)


@lru_cache(None)
def transitions(p, u, k):
    """All continuations of a history, including its marked subtree."""
    out = Counter()
    for a in range(u, min(2*u, k)+1):
        # c unmarked siblings of marked children, v children of unmarked parents
        for c in range(min(2*u-a, k-a)+1):
            for v in range(p-u, min(2*(p-u), k-a-c)+1):
                out[a+c+v, a] += (orientations(u, a) * comb(2*u-a, c)
                                  * orientations(p-u, v))
    return tuple(out.items())


@lru_cache(None)
def overlap(u, v, z, a, b):
    """Distribution as counts of next shared prefixes, given both marked counts."""
    out = Counter()
    for w in range(z+1):  # shared parents doubling on the left
        if not w <= a-u <= w+u-z:
            continue
        for e in range(z+1):  # shared parents doubling on the right
            if not e <= b-v <= e+v-z:
                continue
            n = orientations(u-z, a-z-w)*orientations(v-z, b-z-e)*comb(z, w)
            for f in range(max(0, w+e-z), min(w, e)+1):  # doubling on both sides
                singles = z-w-e+f
                m = n * comb(w, f) * comb(z-w, e-f) << (z-f)
                for g in range(singles+1):  # both singles on the same child
                    out[w+e+g] += m*comb(singles, g)
    assert sum(out.values()) == orientations(u, a)*orientations(v, b)
    return tuple(out.items())


def prefix(k, cut):
    """Counts per fixed marked placement, grouped for the join with suffixes."""
    states = {((1,), 1, 0): 1}
    for _ in range(cut):
        nxt = defaultdict(int)
        for (path, p, x), count in states.items():
            u = path[-1]
            for (a, b), n in transitions(p, u, k):
                assert n % orientations(u, b) == 0
                nxt[path+(b,), a, x+p] += count*(n//orientations(u, b))
        states = nxt
    groups = defaultdict(Counter)
    for (path, p, x), count in states.items():
        groups[p, path[-1], x][path] = count
    return groups


def suffix(h, k, i, cap, cut, bits):
    """Backward count to k leaves including i marks, by both internal node counts.

    The outer digit indexes the history cost, the inner one the marked cost.
    The latter never exceeds the former. Both may be dropped past cap.
    """
    width = (cap+1)*bits
    mask = (1 << (width*(cap+1))) - 1
    states = {(k, i): 1}
    for depth in range(h-1, cut-1, -1):
        prev = {}
        for p in range(1, min(1 << depth, k)+1):
            for u in range(max(1, p-(k-i)), min(i, p)+1):
                val = sum(n*states[key] for key, n in transitions(p, u, k) if key in states)
                if val:
                    val = (val << (p*width + u*bits)) & mask
                    if val:
                        prev[p, u] = val
        states = prev
    result = {}
    for (p, u), val in states.items():
        buf = val.to_bytes((cap+1)*width//8, 'little')
        row = 0
        for x in range(cap, -1, -1):
            pos = (cap-x)*width//8
            row += int.from_bytes(buf[pos:pos+width//8], 'little')
            result[p, u, x] = row
    return result


def marked_paths(h, k, cap, cut, bits):
    """For each prefix path count completions by total marked internal nodes."""
    group = prefix(k, cut)
    for i in range(1, k):
        suffixes = suffix(h, k, i, cap, cut, bits)
        rows = Counter()
        for key, paths in group.items():
            val = suffixes.get(key, 0)
            if val:
                for path, n in paths.items():
                    rows[path] += val*n
        hist = {}
        for path, val in rows.items():
            # Double the digit width for products of two histories.
            start = sum(path[:-1])
            buf = val.to_bytes((cap+1)*bits//8, 'little')
            size = bits//8
            hist[path] = sum(int.from_bytes(buf[pos:pos+size], 'little')
                             << (2*bits*(pos//size + start)) for pos in range(0, len(buf), size))
        yield hist


@lru_cache(None)
def common(x, y):
    """Joint placement counts by current overlap and sum of past overlaps."""
    if len(x) == 1:
        return ((1, 0, 1),)
    ans = Counter()
    for z, past, c in common(x[:-1], y[:-1]):
        for o, n in overlap(x[-2], y[-2], z, x[-1], y[-1]):
            ans[o, past+z] += n*c
    return tuple((o, past, c) for (o, past), c in ans.items())


def continuations(i, j):
    """Outward bounds for further overlap >= need with no shared marked leaf."""
    @lru_cache(None)
    def tail(levels, u, v, z, need):
        if not z or not levels:
            value = SCALE if not z and need <= 0 else 0
            return value, value
        if need > z+(levels-1)*min(i, j):
            return 0, 0
        lo, hi = SCALE, 0
        room = 1 << (levels-1)
        for a in range(max(u, (i+room-1)//room), min(i, 2*u)+1):
            for b in range(max(v, (j+room-1)//room), min(j, 2*v)+1):
                nl = nu = den = 0
                for o, n in overlap(u, v, z, a, b):
                    p, q = tail(levels-1, a, b, o, max(0, need-z))
                    nl += p*n
                    nu += q*n
                    den += n
                lo = min(lo, nl//den)
                hi = max(hi, (nu+den-1)//den)
        assert lo <= hi
        return lo, hi
    return tail


def assignment_bounds(h, k, m, cut, accepted):
    """Bound the mean number of disjoint marked assignments, before deduplication."""
    assert 1 <= cut < h and k >= 2
    cap = m+k-1
    # Each one-history count is at most 2**(h*k) * 2**k.
    bits = 8*((k*(h+1)+2+7)//8)
    hist = list(marked_paths(h, k, cap, cut, bits))
    width = 2*bits
    mask = (1 << width)-1
    unit = accepted**2*SCALE
    low = high = 2*unit  # one of the marked subsets is empty
    for i in range(1, k//2+1):
        j = k-i
        agg = Counter()
        # Strip empty low digits before multiplying the two histograms.
        # The cost convolution later restores the two offsets.
        def stripped(rows):
            for path, value in rows.items():
                start = ((value & -value).bit_length()-1)//width
                yield path, value >> (start*width), start

        other = list(stripped(hist[j-1]))
        for x, p, xp in stripped(hist[i-1]):
            for y, q, yp in other:
                if i == j and x > y:
                    continue
                weight = p*q*(2 if i == j and x != y else 1)
                for o, past, n in common(x, y):
                    agg[x[-1], y[-1], o] += (weight*n) << ((xp+yp-past)*width)
        common.cache_clear()
        tail = continuations(i, j)
        left = right = count = 0
        for (a, b, z), val in agg.items():
            idx = 0
            while val:
                freq = val & mask
                if freq:
                    small, big = tail(h-cut, a, b, z, max(idx-cap, 0))
                    left += small*freq
                    right += big*freq
                    count += freq
                idx += 1
                val >>= width
        assert count == accepted**2*comb(k, i)**2
        tail.cache_clear()
        low += left*(1 if i == j else 2)
        high += right*(1 if i == j else 2)
    common.cache_clear()
    return F(low, unit), F(high, unit)


def pair_bounds(h, k, m, cut, accepted):
    """C(2) interval after assigning shared leaves to the first history."""
    t = 1 << h
    lo, hi = assignment_bounds(h, k, m, cut, accepted)
    loss = F(sum(comb(k, i)**2*(k-i)**2 for i in range(k+1)), t)
    total = comb(t, k)
    return max(F(1), lo-loss)/total, min(hi, comb(min(2*k, t), k))/total


# Exact polynomial transfer.
def limits(height, k, cap, d):
    left = height-d
    bounds = {}
    for p in range((k+(1<<left)-1)>>left, min(1<<d, k)+1):
        least = sum((p+(1<<j)-1)>>j for j in range(1, d+1))
        most = sum(min(p, 1<<j) for j in range(d))
        low = sum(max(p, (k+(1<<j)-1)>>j) for j in range(1, left+1))
        high = sum(min(k, p<<j) for j in range(left))
        top = min(cap-low, most)
        if least <= top:
            bounds[p] = (min(top, max(least, cap-high)), top)
    return bounds


def width(k, d):
    # Two independent marked sets of active prefixes.
    bound = sum(comb(1<<d, j)<<j for j in range(k+1))**2
    return (bound.bit_length()+7)//8


def recode(buf, old, new):
    # Widen each coefficient by interleaving zero bytes.
    if old == new:
        return buf
    assert len(buf)%old == 0
    result = bytearray(new*(len(buf)//old))
    for i in range(old):
        result[i::new] = buf[i::old]
    return bytes(result)


def swapped(buf, x, y, unit):
    # Horizontal history indices are exchanged, retaining the target axis.
    if x == 1 or y == 1:
        return buf
    return b''.join(buf[k+j:k+j+unit] for k in range(0, len(buf), x*y*unit)
                    for i in range(0, x*unit, unit) for j in range(i, x*y*unit, x*unit))


def advance(buf, plan, block):
    # Cumulative counts. Zeros below the first attainable cost, constant at the top.
    below, start, thru, pad, n = plan
    if below == 0 and start == 0 and thru == n and pad == 0:
        return buf
    gap = bytes(below*block)
    stride = n*block
    lo, hi = start*block, thru*block
    if stride == len(buf):
        return gap+buf[lo:hi]+buf[hi-block:hi]*pad
    if pad:
        return b''.join(gap+buf[j+lo:j+hi]+buf[j+hi-block:j+hi]*pad for j in range(0, len(buf), stride))
    if below:
        return gap + gap.join(buf[j+lo:j+hi] for j in range(0, len(buf), stride))
    return b''.join(buf[j+lo:j+hi] for j in range(0, len(buf), stride))


def layer(k, old, ranges, nexts, unit):
    size = {p:y-x+1 for p, (x, y) in ranges.items()}
    lens = {p:y-x+1 for p, (x, y) in nexts.items()}
    plans = {}
    for p, (x, y) in ranges.items():
        for r, (a, b) in nexts.items():
            if not p <= r <= 2*p or b < x+p:
                continue
            l, h = a-p, b-p
            first = min(y, max(l, x))
            last = min(y, h)
            plans[p, r] = (max(0, x-l), first-x, last-x+1, h-max(last, l), y-x+1)
            below, start, thru, pad, n = plans[p, r]
            assert below+thru-start+pad == lens[r]
    @lru_cache(None)
    def extras(u, p, r):
        bymark = []
        for a in range(u, min(2*u, r-p+u)+1):
            e = p-u
            val = sum(orientations(e, j)*comb(2*u-a, r-a-j) for j in range(e, min(2*e, r-a)+1))
            if val:
                bymark.append((a, val))
        return bymark
    @lru_cache(None)
    def marks(u, v, w, a, b):
        return [(a+b-z, n) for z, n in overlap(u, v, u+v-w, a, b) if (w, a+b-z) in plans]
    ans = defaultdict(dict)
    groups = sorted(set(old)|{(v, u, w) for u, v, w in old})
    # Accumulate separately for each triple of marked counts.
    for u, v, w in groups:
        # Each entry is a rectangular table of prefix count cumulatives,
        # with X running fastest, then Y, then the marked union.
        first = defaultdict(int)
        group = old.get((u, v, w), {})
        def sources():
            for (p, q), buf in group.items(): yield p, q, buf
            for (q, p), buf in old.get((v, u, w), {}).items():
                if (u, p) != (v, q):
                    yield p, q, swapped(buf, size[q], size[p], unit)
        for p, q, buf in sources():
            for r in range(p, min(2*p, k)+1):
                plan = plans.get((p, r))
                if plan is None:
                    continue
                entries = [(a, n) for a, n in extras(u, p, r) if a <= min(2*v, q+v, k) and r-a+q-v <= k]
                if entries:
                    val = int.from_bytes(advance(buf, plan, unit), 'little')
                    if val:
                        for a, n in entries: first[a, r, q] += n*val
        # The two extra-prefix transitions factor for fixed marks.
        second = defaultdict(int)
        for (a, r, q), value in first.items():
            buf = value.to_bytes(size[w]*lens[r]*size[q]*unit, 'little')
            for s in range(q, min(2*q, k)+1):
                plan = plans.get((q, s))
                if plan is None:
                    continue
                entries = [(b, n) for b, n in extras(v, q, s) if (a, r) <= (b, s) and r-a+s-b <= k and marks(u, v, w, a, b)]
                if entries:
                    val = int.from_bytes(advance(buf, plan, lens[r]*unit), 'little')
                    if val:
                        for b, n in entries: second[a, r, b, s] += n*val
        # The final axis uses the overlap multiplicities of both marked sets.
        for (a, r, b, s), value in second.items():
            block = lens[r]*lens[s]*unit
            buf = value.to_bytes(size[w]*block, 'little')
            for i, n in marks(u, v, w, a, b):
                val = int.from_bytes(advance(buf, plans[w, i], block), 'little')
                if val:
                    dest = ans[a, b, i]
                    dest[r, s] = dest.get((r, s), 0)+val*n
    return ans


def joint(h, k, m):
    """Coefficients by number of doubly assigned leaves. Both histories are labelled."""
    t = 1<<h
    A = sum(Tree(t, k).distribution()[k][:m+1])
    assert A > 0
    states = {(1, 1, 1):{(1, 1):1}}
    cap = m+k-1
    for d in range(h):
        unit = width(k, d+1)
        ranges = limits(h, k, cap, d)
        nexts = limits(h, k, cap, d+1)
        for (u, v, w), g in states.items():
            for (p, q), val in g.items():
                n = unit
                for x in (w, q, p): n *= ranges[x][1]-ranges[x][0]+1
                if d:
                    prev = width(k, d)
                    buf = val.to_bytes((n//unit)*prev, 'little')
                    buf = recode(buf, prev, unit)
                else:
                    buf = val.to_bytes(n, 'little')
                g[p, q] = buf
        states = layer(k, states, ranges, nexts, unit)
    ans = [0]*(k+1)
    ans[0] = 2*A*A
    for (a, b, i), g in states.items():
        assert i == k and list(g) == [(k, k)]
        ans[a+b-k] += g[k, k]*(1 if a == b else 2)
    return ans


def histogram(counts):
    """Rebase from doubly assigned to doubly supplied leaves."""
    k = len(counts)-1
    freq = [sum(comb(j, i)*(-2)**(j-i)*counts[j] for j in range(i, k+1))
            for i in range(k+1)]
    assert min(freq) >= 0
    assert sum(freq) == sum(counts[::2])-sum(counts[1::2])
    return freq


CASES = ((17, 10, 103), (16, 12, 112))


def record(h, k, m, counts):
    freq = histogram(counts)
    return [f"parameters {1<<h} {k} {m}",
            "assigned " + " ".join(map(str, counts)),
            "supplied " + " ".join(map(str, freq)),
            f"triples {sum(freq)}"]


EXTRA = tuple(dict.fromkeys((a+3, k, m) for _, _, a, k, m, _ in APPENDIX if k == 8))


def extra_rows(case):
    h, k, m = case
    counts = joint(*case)
    u, d = untested(1 << h, k, m, counts[-1], with_disjoint=True)
    return record(*case, counts)+[f"untested {u} disjoint {d}"]

if __name__ == "__main__":
    for case in CASES:
        print(*record(*case, joint(*case)), sep="\n", flush=True)
    for case in EXTRA:
        print(*extra_rows(case), sep="\n", flush=True)
