"""Certify the sign at every integer, including the infinite tail."""
from math import comb
from trees import raw_terms

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def label(ranges):
    return ", ".join(f"{s} {i}..{j}" if i != j else f"{s} {i}" for s, i, j in ranges)


def append(ranges, start, end, value):
    s = "+" if value > 0 else "-" if value < 0 else "0"
    if ranges and ranges[-1][0] == s:
        ranges[-1][2] = end
    else:
        ranges.append([s, start, end])


def bound_signs(t, k):
    n = (t+k-1)//k
    ranges = []
    assert t >= k >= 2
    # Strictly increasing binomial increments until the cap intervenes.
    if n >= 3:
        append(ranges, 0, n-3, 1)
    for r in range(max(0, n-2), n):
        x, y, z = (comb(min(t, k*(r+j)), k) for j in range(3))
        append(ranges, r, r, x-2*y+z)
    append(ranges, n, "inf", 0)
    return label(ranges)


def moment_signs(coeff, base, begin, end):
    """Sign of sum c_b (b/base)^r up to the dominance cutoff.

    The Newton expansion is Taylor's formula for (1-z)^r at z=0.
    One scaled integer per forward difference, updated by additions.
    """
    gap = base-min(coeff)
    weight = sum(map(abs, coeff.values()))
    degree = 1
    while (degree <= end and
           comb(end, degree)*weight*gap**degree * 10**60 > -coeff[base]*base**degree):
        degree += 1
    # The sum of all retained binomial multipliers is bounded by (end+1)^degree.
    scale = (end+1)**degree * 10**64
    err = (end+1)**degree + (scale*comb(end, degree)*weight*gap**degree // base**degree + 1)
    diffs = [0]*degree
    for b, c in coeff.items():
        z = b-base
        m = c
        for j in range(degree):
            diffs[j] += m
            m *= z
    den = 1
    for j in range(degree):
        diffs[j] = (diffs[j]*scale)//den
        den *= base
    for r in range(end):
        if r >= begin:
            assert abs(diffs[0]) > err, (r, end, degree)
            yield r, diffs[0]
        for j in range(degree-1):
            diffs[j] += diffs[j+1]


def signs(terms, a, second):
    """Read the initial signs from exact differences, then prove the rest."""
    ranges = []
    for r, x in enumerate(second):
        append(ranges, r, r, x)
    coeff = {b: n*(a-b)**2 for b, n in terms.items() if n and 0 < b < a}
    start = len(second)
    if not coeff:
        append(ranges, start, "inf", 0)
        return label(ranges)
    base = max(coeff)
    assert coeff[base] < 0
    end = start
    # An upward bound on (b/base)^end with a common denominator.
    scale = 1 << 128
    den = base**end
    power = [((pow(b, end)*scale + den - 1)//den, n)
             for b, n in coeff.items() if n > 0]
    while sum(x*n for x, n in power) >= -coeff[base]*scale:
        end *= 2
        power = [((x*x + scale-1)//scale, n) for x, n in power]
    if end > start:
        for r, value in moment_signs(coeff, base, start, end):
            append(ranges, r, r, value)
    append(ranges, end, "inf", -1)
    return label(ranges)


def pair_counts(height, k, m):
    """For each branch height, count pairs and accepted sets containing a fixed pair."""
    from trees import Tree
    t = 1 << height
    tree = Tree(t, k)
    free = [tree.unmarked]
    one = [(0, 1)]
    for _ in range(height):
        one.append(tree.join(one[-1], free[-1]))
        free.append(tree.join(free[-1], free[-1]))
    pairs = []
    for d in range(1, height+1):
        two = tree.join(one[d-1], one[d-1])
        for level in range(d, height):
            two = tree.join(two, free[level])
        count = sum(tree.coefficients(two[k])[:m+1])
        pairs.append((t*(1 << (d-1))//2, count))
    return pairs


def concave_from(height, k, m, accepted):
    """Certify eventual strict concavity by tracking one and two missing leaves."""
    t = 1 << height
    pairs = pair_counts(height, k, m)
    assert sum(n*c for n, c in pairs) == comb(k, 2)*accepted
    single, rem = divmod(k*accepted, t)
    assert not rem and 0 < single < accepted
    scale = 1 << 128
    den = accepted-single
    # For a pair of leaves let c be the number of histories containing both.
    # Bound (P[miss pair]/P[miss one])**r with upward fixed-point rounding.
    def sufficient(r):
        total = 0
        for n, c in pairs:
            if c == 0:
                continue
            assert c < single
            base = ((accepted-2*single+c)*scale + den-1)//den
            p = scale
            e = r
            while e:
                if e & 1:
                    p = (p*base + scale-1)//scale
                base = (base*base + scale-1)//scale
                e >>= 1
            total += 2*n*c*(single**2+(single-c)**2)*p
        return total < k*accepted*single**2*scale

    lo, hi = 0, 1
    while not sufficient(hi):
        lo, hi = hi, hi*2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if sufficient(mid):
            hi = mid
        else:
            lo = mid
    assert sufficient(hi)
    return hi


def raw_signs(t, k):
    total = comb(t, k)
    assert 2 <= k and t >= 2*k
    # Number of raw histories taking i missing leaves to j missing leaves.
    rows = [[comb(i, j)*comb(t-i, k-i+j) for j in range(i+1)] for i in range(k+1)]
    assert all(sum(row) == total for row in rows)
    for i, row in enumerate(rows[1:], 1):
        d = sum(n*rows[j][0] for j, n in enumerate(row))-2*row[0]*total
        assert d < 0 if i == 1 else d > 0

    coeff = {b: n*(total-b)**2 for b, n in raw_terms(t, k).items() if b < total}
    largest = max(coeff)
    scale = 1 << 384

    def value_at(r):
        lower = upper = 0
        for b, c in coeff.items():
            x, y = b*scale//largest, (b*scale+largest-1)//largest
            a = z = scale
            n = r
            while n:
                if n & 1:
                    a, z = a*x//scale, (z*y+scale-1)//scale
                x, y = x*x//scale, (y*y+scale-1)//scale
                n >>= 1
            lower += c*(a if c > 0 else z)
            upper += c*(z if c > 0 else a)
        assert lower > 0 or upper < 0
        return lower > 0

    lo, hi = 0, 1
    while value_at(hi):
        lo, hi = hi, hi*2
    while hi > lo+1:
        mid = (lo+hi)//2
        if value_at(mid):
            lo = mid
        else:
            hi = mid
    assert value_at(lo) and not value_at(hi)
    return ("+ 0" if not lo else f"+ 0..{lo}") + f", - {hi}..inf"
