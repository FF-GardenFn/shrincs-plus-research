"""F5 split ordering, specialized to SHRINCS. Integers are unsigned on the wire."""
from math import comb
from random import Random
from baseline import L, W, SUM

HALF = L // 2
assert 2 * HALF == L and SUM == (W - 1) * HALF
rows = []


def n(i, j):
    if not 0 <= j <= (W - 1) * i:
        return 0
    if i == 0:
        return 1
    return rows[i-1][min(j, (W - 1) * i - j)]


adds = subs = 0
for i in range(1, HALF + 1):
    row = []
    val = 0
    for j in range((W - 1) * i // 2 + 1):
        val += n(i - 1, j)
        adds += 1
        if j >= W:
            val -= n(i - 1, j - W)
            subs += 1
        row.append(val)
    rows.append(row)

prefix = []
acc = 0
for j in range(SUM // 2):
    acc += n(HALF, j)**2
    prefix.append(acc)
C = 2 * acc + n(HALF, SUM // 2)**2


def H(u):
    if u < 0:
        return 0
    if u < len(prefix):
        return prefix[u]
    return C - H(SUM - 1 - u)


def half_unrank(t, r):
    ds = []
    for rem in range(HALF - 1, 0, -1):
        for d in range(W):
            count = n(rem, t - d)
            if r < count:
                break
            r -= count
        else:
            raise ValueError("rank outside half")
        t -= d
        ds.append(d)
    assert r == 0 and 0 <= t < W
    return ds + [t]


def unrank(r):
    if not 0 <= r < C:
        raise ValueError("rank outside codebook")
    lo, hi = 0, SUM
    while lo < hi:
        m = (lo + hi) // 2
        if r < H(m):
            hi = m
        else:
            lo = m + 1
    a, b = divmod(r - H(lo - 1), n(HALF, SUM - lo))
    return half_unrank(lo, a) + half_unrank(SUM - lo, b)


def half_rank(ds):
    total, r = sum(ds), 0
    for i, d in enumerate(ds[:-1]):
        r += sum(n(len(ds) - 1 - i, total - e) for e in range(d))
        total -= d
    return r


def rank(ds):
    left, right = ds[:HALF], ds[HALF:]
    u = sum(left)
    return H(u - 1) + half_rank(left) * n(HALF, SUM - u) + half_rank(right)


def coefficient(l, s):
    # Independent inclusion-exclusion expansion of (1-x**w)**l/(1-x)**l.
    return sum((-1)**j * comb(l, j) * comb(s - W*j + l - 1, l - 1)
               for j in range(min(l, s // W) + 1))


def counted(i, j):
    """No stored counts: reflect first to bound inclusion-exclusion to eight terms."""
    if not 0 <= j <= (W-1)*i:
        return 0
    if i == 0:
        return 1
    return coefficient(i, min(j, (W-1)*i-j))


def unrank_without_table(r, cardinality):
    """Same wire order. The only nontrivial embedded constant needed is cardinality."""
    if not 0 <= r < cardinality:
        raise ValueError("rank outside codebook")
    for u in range(SUM + 1):
        half_count = counted(HALF, u)
        weight = half_count * half_count
        if r < weight:
            break
        r -= weight
    a, b = divmod(r, half_count)
    ds = []
    for t, part in ((u, a), (SUM-u, b)):
        for rem in range(HALF-1, 0, -1):
            for d in range(W):
                count = counted(rem, t-d)
                if part < count:
                    break
                part -= count
            t -= d
            ds.append(d)
        ds.append(t)
    return ds


def gated(x, bits):
    # Adapt F5 to a uniform SHRINCS word, big endian, zero-based.
    if not 0 <= x < C << bits:
        return None
    return x & ((1 << bits) - 1), unrank(x >> bits)


if __name__ == "__main__":
    assert C == coefficient(L, SUM)
    assert all(0 <= v < 1 << 64 for row in rows for v in row)
    assert all(0 <= h < 1 << 128 for h in prefix + [C])
    # Actual unpadded fixed-width table bytes; no descriptors or pointer table.
    data = b"".join(v.to_bytes(8, "big") for row in rows for v in row)
    split = b"".join(h.to_bytes(16, "big") for h in prefix + [C])
    print(f"C={C} count cells={len(data)//8} rows={len(data)} bytes"
          f" prefixes+C={len(split)} total={len(data)+len(split)} bytes")
    print(f"build rows: {adds} adds {subs} subtracts;"
          f" split: {len(prefix)+1} squares {len(prefix)+1} adds 1 shift")
    print(f"unrank bounds: {SUM.bit_length()} split comparisons, 1 divmod,"
          f" {L-2+SUM} digit probes, {SUM} skipped digits")
    rng = Random(118)
    cases = {0, C-1}
    for u in range(SUM):
        cases.update([H(u)-1, H(u)])
    cases.update(rng.randrange(C) for _ in range(300))
    for r in cases:
        ds = unrank(r)
        assert sum(ds) == SUM and len(ds) == L and all(0 <= d < W for d in ds)
        assert rank(ds) == r
        for label in (0, 63):
            assert gated(64*r+label, 6) == (label, ds)
    assert gated(C << 6, 6) is None
    print(f"checked {len(cases)} ranks including both sides of every split; gate OK")
    for i in range(HALF+1):
        for j in range((W-1)*i+1):
            assert counted(i, j) == n(i, j)
    for r in (0, 1, C//3, C//2, C-2, C-1, H(119)-1, H(119)):
        assert unrank_without_table(r, C) == unrank(r)
    queries = (SUM+1) + (L-2+SUM)
    terms = (SUM//2)//W+1
    # binom(i,k) uses <=7 mul/exact-div steps; binom(j-16k+i-1,i-1) uses <=15.
    print(f"no-table alternative: 16 constant bytes, <={queries} counts,"
          f" <={queries*terms} terms, <={queries*terms*(terms-1+HALF-1)} small mul/div pairs,"
          f" <={SUM+1} squares, 1 divmod; identical ordering")
