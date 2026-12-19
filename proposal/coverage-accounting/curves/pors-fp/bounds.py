"""Two-history bounds using costs of marks in a single accepted set."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
from trees import Tree, split
from parameters import APPENDIX, PUBLISHED, originals


def occupancy(t, k, m):
    """Yield (number of nodes, size, counts of accepted sets by local population)."""
    tree = Tree(t, k)
    bits = tree.bits
    mod = (1<<bits)-1
    mask = (1<<((m+1)*bits))-1
    def multiply(a, b):
        if not a or not b:
            return 0
        x = (a&-a).bit_length()-1
        y = (b&-b).bit_length()-1
        room = (m+1)*bits-x-y
        if room <= 0:
            return 0
        keep = (1<<room)-1
        return ((((a>>x)&keep)*((b>>y)&keep))&keep)<<(x+y)
    @lru_cache(None)
    def piece(n):
        if n == 1:
            return (1, 1)
        a, b = split(n)
        if a == b:
            p = piece(a)
            return tuple(sum(comb(i, j-i)*p[i]<<((2*i-j)*(bits+1))
                             for i in range((j+1)//2, min(j+1, len(p)))) & mask
                         for j in range(min(n, k)+1))
        return tuple(w&mask for w in tree.join(piece(a), piece(b)))
    A = (piece(t)[k]&mask)%mod
    def visit(n, mult, out):
        local = piece(n)
        freq = [0]+[((multiply(local[i], out[k-i])) & mask)%mod if k-i < len(out) else 0
                  for i in range(1, len(local))]
        freq[0] = A-sum(freq)
        assert freq[0] >= 0
        yield mult, n, freq
        if n > 1:
            a, b = split(n)
            for s, other in ([(a, b)] if a == b else [(a, b), (b, a)]):
                right = (1<<bits,)+piece(other)[1:]
                new = []
                for x in range(min(k, len(out)+len(right)-1)):
                    new.append(sum(multiply(out[j], right[x-j]) for j in range(max(0, x+1-len(right)), min(len(out), x+1))) & mask)
                yield from visit(s, mult*(1+(a == b)), new)
    yield from visit(t, 1, (1,))
    piece.cache_clear()


def cost_data(t, k, m, A):
    # Binomial transform. An i-mark subset avoids a node with j leaves in
    # the history in choose(k-j,i) ways.
    choose = [comb(k, i) for i in range(k+1)]
    all_marks = [A*x for x in choose]
    possible = comb(2*k, k)
    mean_numerator = [0]*(k+1)
    expected = overlap = nodes = leaves = 0
    for mult, n, freq in occupancy(t, k, m):
        assert sum(freq) == A
        if n == 1:
            overlap += mult*freq[1]**2
            leaves += mult*freq[1]
            continue
        nodes += mult
        hit = []
        for i in range(k+1):
            miss = sum(f*comb(k-j, i) for j, f in enumerate(freq))
            hit.append(all_marks[i]-miss)
            mean_numerator[i] += mult*hit[-1]
        expected += mult*(possible*A*A-sum((all_marks[i]-hit[i])*(all_marks[k-i]-hit[k-i]) for i in range(k+1)))
    assert nodes == t-1 and leaves == A*k
    return [F(x, y) for x, y in zip(mean_numerator, all_marks)], F(expected, A*A*possible), F(overlap, A*A)


def penalty(t, i, j, degree):
    """Bound 2**(-mean overlap) from below by positive rational numbers."""
    ans = F(1, 1<<j)
    scale = 1<<28
    for b in range(1, 33):
        u = sum(comb(j, a)*comb(t-i-j, j-a)<<(a*b) for a in range(j+1))
        left, right = 0, scale+1
        v = (degree.numerator*scale**b)//(degree.denominator*u)
        while left+1 < right:
            mid = (left+right)//2
            if mid**b <= v:
                left = mid
            else: right = mid
        ans = max(ans, F(left, scale))
    return ans


def geometric(row, mean, e, i):
    # Tilt the raw distribution by the saving below its maximum.
    end = len(row)-1
    save = F(end+max(0, i-1))-mean
    assert save >= 0
    fl = int(save)
    best = max(F(1), F(e, sum(row)))
    for b in [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 40, 44, 48, 56, 64, 80, 96]:
        z = F(b, 16)
        u, v = z.numerator, z.denominator
        denom = sum(x*u**(end-d)*v**d for d, x in enumerate(row) if x)
        best = max(best, F(e*v**end, denom)*z**fl*(1+(save-fl)*(1-1/z)))
    # Rounding down a few low bits keeps the final sums small.
    return F(int(best*(1<<40)), 1<<40)


def untested_bounds(t, k, A, avg):
    f = [comb(2*k-i, k) for i in range(k+1)]
    lo = max(f[j]+(avg-j)*(f[j+1]-f[j]) for j in range(k))
    def upper(a):
        slope = F(f[a]-f[0], a)
        excess = sum(comb(k, z)*comb(t-k, k-z)*(f[z]-f[0]-slope*z) for z in range(a+1, k+1))
        return f[0]+slope*avg+F(excess, A)
    return lo, min(upper(a) for a in range(1, k+1))


def pair_moment(t, k, m, accepted):
    """Mean binom(Z,2) from two forced leaves. Keep orbit multiplicities."""
    tree = Tree(t, k)
    mask = (1 << ((m+1)*tree.bits))-1

    def join(p, q):
        return tuple(value & mask for value in tree.join(p, q))

    @lru_cache(None)
    def free(n):
        if n == 1:
            return tree.unmarked
        a, b = split(n)
        return join(free(a), free(b))

    @lru_cache(None)
    def one(n):
        if n == 1:
            return [(1, (0, 1))]
        a, b = split(n)
        left = [((1+(a == b))*x, join(p, free(b))) for x, p in one(a)]
        if a != b:
            left.extend((x, join(p, free(a))) for x, p in one(b))
        return left

    def two(n):
        if n == 1:
            return
        a, b = split(n)
        # Split across the two children, or put both in one child.
        for x, p in one(a):
            for y, q in one(b):
                yield x*y, join(p, q)
        for x, p in two(a):
            yield (1+(a == b))*x, join(p, free(b))
        if a != b:
            for x, p in two(b):
                yield x, join(p, free(a))

    counts = [(weight, polynomial[k] % (tree.y-1)) for weight, polynomial in two(t)]
    free.cache_clear()
    one.cache_clear()
    assert sum(w for w, a in counts) == comb(t, 2)
    assert sum(w*a for w, a in counts) == comb(k, 2)*accepted
    return F(sum(w*a*a for w, a in counts), accepted**2)


def rejection(t, k, accepted, bad):
    """Lower bound on distinct failures from valid failed slot assignments."""
    def loss(cut):
        excess = sum(comb(k, z)*comb(t-k, k-z)*sum(
            comb(z, b)*comb(2*k-2*z, k-b)*((1 << b)-(1 << cut))
            for b in range(cut+1, z+1)) for z in range(cut+1, k+1))
        return (bad-F(excess, accepted))/(1 << cut)
    return max([F(0)]+[loss(a) for a in range(k+1)])


def graph(t, k, m, refine=False):
    """Routine bounds, optionally strengthened by the intersection pair moment."""
    assert t >= 2*k and k >= 2
    rows = Tree(t, k).distribution()
    T = comb(t, k)
    A = sum(rows[k][:m+1])
    assert A
    means, avg, overlap = cost_data(t, k, m, A)
    u_lo, u_hi = untested_bounds(t, k, A, overlap)
    terms = []
    for i in range(k+1):
        d = geometric(rows[i], means[i], A*comb(k, i), i)
        terms.append(d*penalty(t, i, k-i, d))
    lo = sum(comb(k, i)*terms[i]*terms[k-i] for i in range(k+1))/A
    lo = max(lo, 2-F(1, A))
    cap = m+k-1
    most = len(rows[k])+k-2
    assert avg <= most
    possible = comb(2*k, k)
    if refine:
        moment = pair_moment(t, k, m, A)
        quadratic = possible - comb(2*k-1, k-1)*overlap + comb(2*k-2, k-2)*moment
        u_hi = min(u_hi, quadratic)
    hi = u_hi
    failed = F(0)
    if most > cap:
        hi = min(hi, possible*(most-avg)/(most-cap))
        if avg > cap:
            # An invalid choice has at most k-1 distinct leaves.
            invalid = overlap*comb(2*k-2, k-2)
            invalid_max = len(rows[k-1])+k-3 if refine else most
            bad = (possible*(avg-cap)-invalid*max(0, invalid_max-cap))/(most-cap)
            failed = rejection(t, k, A, bad)
    hi = min(hi, u_hi-failed)
    assert lo <= hi and u_lo <= u_hi
    result = (lo/T, hi/T), (u_lo/T, u_hi/T), min(hi/u_lo, 1-failed/u_hi)
    assert all(isinstance(value, F) for value in (*result[0], *result[1], result[2]))
    if refine:
        return result, (moment, quadratic/T, failed/T, most, len(rows[k-1])+k-3, cap)
    return result


def sets():
    yield PUBLISHED
    for _, _, _, t, k, m, _ in originals():
        yield t, k, m
    for _, _, a, k, m, _ in APPENDIX:
        yield k<<a, k, m


def line(key, results):
    c, u, ratio = results
    return " ".join(map(str, (*key, *c, *u, ratio)))


if __name__ == "__main__":
    for key in dict.fromkeys(sets()):
        print(line(key, graph(*key)), flush=True)
