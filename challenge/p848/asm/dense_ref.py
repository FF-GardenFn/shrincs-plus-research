"""E1: Python reference of the dense layer decoder of f5/SPEC.md section 2 (step 1, 2,870 bytes).

For layer l: L = htL, w = htW, s = htTargetSum, C = layerCount (F5_2871/Digits.lean), P = denseP = [15, 16, 15, 14],
T = 2^P. A word pair (lo, hi) flattens to X = lo + 2^64 hi; valid iff 1 <= X <= T C; label = (X - 1) mod T;
rank = (X - 1) div T; digits = unrank(rank). Rank order (frozen): a = L div 2, b = L - a; tuples sorted by
(d[0] + .. + d[a-1], d[0], .., d[L-1]). Counts n(i, j) of (Fin w)^i with sum j; split prefixes
H(u) = sum_{j = u0}^{u} n(a, j) n(b, s - j), u0 = max(0, s - b (w - 1)), u1 = min(s, a (w - 1)), H(u1) = C.
Names follow F5d/DenseRank.lean where one exists there (cnt, split_prefix = splitPrefix, unrank, rank_of = rankOf).

    python3 -B dense_ref.py      self-tests; last line DENSE_REF SELF-TESTS PASSED
"""
import itertools, random
from functools import lru_cache

import params as PR
HT = [dict(L=p["L"], w=p["w"], s=p["s"]) for p in PR.LAYERS]          # p852: from the parameter record
DENSE_P = [p["P"] for p in PR.LAYERS]
LAYER_COUNT = [3418449920471024551570952801083752, 2713312013995216978874149322722690,   # K's Digits.lean layerCount
               2773052965765384470690874424931125, 4690545194501433563173108072828660]
X_CEIL = PR.DOMAIN                    # K: the digest flattens below 35 * 2^122


class Shape:
    """One parameter set (L, w, s); P only matters for the word level."""

    def __init__(self, L, w, s, P=None, C_given=None):
        self.L, self.w, self.s, self.P = L, w, s, P
        self.a = L // 2
        self.b = L - self.a
        self.U = min(s, self.b * (w - 1))                  # last column stored in the count rows
        self.u0 = max(0, s - self.b * (w - 1))
        self.u1 = min(s, self.a * (w - 1))
        self.m = self.u1 - self.u0 + 1                     # number of split entries
        self.rows = self._rows()
        self.H = []
        acc = 0
        for u in range(self.u0, self.u1 + 1):
            acc += self.n(self.a, u) * self.n(self.b, s - u)
            self.H.append(acc)
        self.C = acc
        assert self.C == self.n(L, s)
        if C_given is not None:
            assert self.C == C_given, (L, w, s, self.C, C_given)
        self.T = 1 << P if P is not None else None

    def _rows(self):
        rows = [[1]]
        for i in range(1, max(self.b, self.L) + 1):
            prev = rows[-1]
            rows.append([sum(prev[j - d] for d in range(self.w) if 0 <= j - d < len(prev))
                         for j in range(i * (self.w - 1) + 1)])
        return rows

    def n(self, i, j):
        """cnt w i j: tuples in (Fin w)^i with sum j (0 outside 0 <= j <= i (w - 1))."""
        if j < 0 or i < 0:
            return 0
        r = self.rows[i]
        return r[j] if j < len(r) else 0

    def split_prefix(self, u):
        """H(u) for any u (0 below u0, C from u1 on): DenseRank.splitPrefix."""
        return sum(self.n(self.a, j) * self.n(self.b, self.s - j) for j in range(0, min(u, self.s) + 1))

    # ---------------------------------------------------------------- unrank and rank
    def half_unrank(self, m, t, r):
        """Lexicographic unrank among (Fin w)^m with sum t (first digit most significant)."""
        out = []
        while m > 1:
            d = 0
            while True:
                c = self.n(m - 1, t - d) if d <= t else 0
                if r < c:
                    break
                r -= c
                d += 1
                assert d < self.w, "rank out of range"
            out.append(d)
            t -= d
            m -= 1
        if m == 1:
            out.append(t)
        return out

    def half_rank(self, ds):
        r, t = 0, sum(ds)
        for k, x in enumerate(ds):
            m = len(ds) - k
            r += sum(self.n(m - 1, t - e) for e in range(x) if e <= t)
            t -= x
        return r

    def split_search(self, r):
        """(u, r - H(u - 1)) for the first u with r < H(u)."""
        lo, hi = 0, self.m - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if r < self.H[mid]:
                hi = mid
            else:
                lo = mid + 1
        prev = self.H[lo - 1] if lo > 0 else 0
        return self.u0 + lo, r - prev

    def unrank(self, r):
        assert 0 <= r < self.C
        u, rp = self.split_search(r)
        nb = self.n(self.b, self.s - u)
        rl, rr = divmod(rp, nb)
        return self.half_unrank(self.a, u, rl) + self.half_unrank(self.b, self.s - u, rr)

    def rank_of(self, d):
        assert len(d) == self.L and sum(d) == self.s and all(0 <= x < self.w for x in d)
        left, right = d[:self.a], d[self.a:]
        u = sum(left)
        k = u - self.u0
        before = self.H[k - 1] if k > 0 else 0
        return before + self.half_rank(left) * self.n(self.b, self.s - u) + self.half_rank(right)

    def key(self, d):
        return (sum(d[:self.a]),) + tuple(d)

    # ---------------------------------------------------------------- the word level (needs P)
    def flat(self, lo, hi):
        return lo + (hi << 64)

    def valid(self, lo, hi):
        X = self.flat(lo, hi)
        return 1 <= X <= self.T * self.C

    def label(self, lo, hi):
        return (self.flat(lo, hi) - 1) % self.T

    def rank(self, lo, hi):
        return (self.flat(lo, hi) - 1) // self.T

    def digits(self, lo, hi):
        return self.unrank(self.rank(lo, hi))

    def accept(self, lo, hi, t):
        return self.valid(lo, hi) and self.label(lo, hi) == t

    def word_of(self, t, r):
        """The accepted word for label t and rank r: X = 1 + t + T r, split at bit 64."""
        X = 1 + t + self.T * r
        return X & ((1 << 64) - 1), X >> 64


LAYERS = [Shape(p["L"], p["w"], p["s"], DENSE_P[l], LAYER_COUNT[l]) for l, p in enumerate(HT)]


def decode(l, lo, hi):
    """(valid, label, digits or None): the routine's contract (label 0 and no digits when invalid)."""
    sh = LAYERS[l]
    if not sh.valid(lo, hi):
        return False, 0, None
    return True, sh.label(lo, hi), sh.digits(lo, hi)


def boundary_ranks(sh):
    """0, C - 1, and both sides of every split boundary."""
    out = {0, sh.C - 1}
    for h in sh.H[:-1]:
        out |= {h - 1, h}
    return sorted(out)


def self_test(n_random=300):
    rng = random.Random(2870)
    # the gate of SPEC section 2, and the counts against the leader's literals (C_given asserted in Shape)
    for l, sh in enumerate(LAYERS):
        assert sh.T * sh.C < X_CEIL, l                     # the freeze: T C < 35 * 2^122 (no lower gate)
        assert sh.H[-1] == sh.C and sh.split_prefix(sh.u1) == sh.C and sh.split_prefix(sh.u0 - 1) == 0
        assert all(sh.n(i, j) < 1 << 63 for i in range(sh.b + 1) for j in range(sh.U + 1)), l
        assert sh.C < 1 << 113
    assert [(sh.a, sh.b) for sh in LAYERS] == [(11, 12), (11, 11), (10, 11), (10, 10)]   # K: L = 23, 22, 21, 20
    # exhaustive on small shapes: unrank(r) = the r-th tuple in the frozen order; rank_of inverts it
    small = [Shape(4, 3, 4), Shape(5, 4, 7), Shape(6, 3, 5), Shape(3, 5, 6), Shape(1, 4, 2)]
    for sh in small:
        tuples = sorted((d for d in itertools.product(range(sh.w), repeat=sh.L) if sum(d) == sh.s), key=sh.key)
        assert len(tuples) == sh.C, (sh.L, sh.w, sh.s)
        for r, d in enumerate(tuples):
            assert tuple(sh.unrank(r)) == d and sh.rank_of(list(d)) == r
    # the four layers: random ranks, 0, C - 1, both sides of every split boundary
    nb = 0
    for l, sh in enumerate(LAYERS):
        rs = boundary_ranks(sh) + [rng.randrange(sh.C) for _ in range(n_random)]
        for r in rs:
            d = sh.unrank(r)
            assert len(d) == sh.L and sum(d) == sh.s and all(0 <= x < sh.w for x in d), (l, r)
            assert sh.rank_of(d) == r, (l, r)
            nb += 1
        # the word level: X = 0 invalid, 1 valid (label 0, rank 0), T C valid (label T - 1, rank C - 1), T C + 1 invalid
        T, C = sh.T, sh.C
        for X, ok in ((0, False), (1, True), (T * C, True), (T * C + 1, False), (X_CEIL - 1, False)):
            lo, hi = X & ((1 << 64) - 1), X >> 64
            assert sh.valid(lo, hi) == ok, (l, X)
        assert sh.label(1, 0) == 0 and sh.rank(1, 0) == 0
        lo, hi = (T * C) & ((1 << 64) - 1), (T * C) >> 64
        assert sh.label(lo, hi) == T - 1 and sh.rank(lo, hi) == C - 1
        for _ in range(100):
            t, r = rng.randrange(T), rng.randrange(C)
            lo, hi = sh.word_of(t, r)
            assert sh.accept(lo, hi, t) and sh.rank(lo, hi) == r and not sh.accept(lo, hi, (t + 1) % T)
    return nb


if __name__ == "__main__":
    nb = self_test()
    for l, sh in enumerate(LAYERS):
        print(f"layer {l}: L {sh.L} w {sh.w} s {sh.s} a {sh.a} b {sh.b} u0 {sh.u0} u1 {sh.u1} m {sh.m} U {sh.U} "
              f"P {sh.P} T*C = {(sh.T * sh.C) / (1 << 122):.2f} * 2^122 ({sh.T * sh.C / PR.DOMAIN:.3f} of 35 * 2^122)")
    print(f"{nb} ranks round-tripped on the four layers; 5 small shapes exhaustive")
    print("DENSE_REF SELF-TESTS PASSED")
