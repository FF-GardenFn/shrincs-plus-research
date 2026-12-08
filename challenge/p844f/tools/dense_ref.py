"""Changed from submission ecd2db1d: instantiate the logical rank model for the four 15-bit layers.

The full count recurrence and lexicographic unranking are independent of descriptor addresses,
reflection and the omitted split prefix.
"""
import params as PR


class Shape:
    """One parameter set (L, w, s); P only matters for the word level."""

    def __init__(self, L, w, s, P=None, C_given=None):
        self.L, self.w, self.s, self.P = L, w, s, P
        self.a = L // 2
        self.b = L - self.a
        self.U = min(s, self.b * (w - 1))                  # last logical column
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


LAYERS = [Shape(**p, C_given=c) for p, c in zip(PR.LAYERS, PR.LAYER_COUNT)]
assert all(sh.T * sh.C < PR.DOMAIN for sh in LAYERS)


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
