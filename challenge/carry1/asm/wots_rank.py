"""Python reference of the dense WOTS+C ranking on the 2,881-byte leader (Carry1, package G).

Written directly from `../lean/ShrincsGolfCandidate/Carry1/WotsRank.lean` (the earlier accepted family's
meet-in-the-middle rank and unrank, re-instantiated on the leader's layer parameters) and the leader's `dpCnt`
(`Bgs4/Codebook.lean:553`). Every function keeps the Lean name and recursion; natural-number subtraction is
truncated (`nsub`) and division or remainder by zero follow Lean (`n / 0 = 0`, `n % 0 = n`) so that the functions
agree with Lean on every input, not only the valid ones.

Layer parameters `(w, b, H, V)`: `(65, 63, 10, 521)` on layers 0 and 1, `(43, 41, 11, 402)` on layers 2 and 3,
`b = w - 2` the step-1 digit, `L = 2H` chains. The digest test follows the earlier family's convention
(`O/Bgs4/Codebook.lean:1569`, `decodeHWotsCarry`): `x = hWotsX136 ans` = the low 136 bits of the answer, read as
the little-endian integer of its 32 bytes (the machine reads dwords 0, 1 and byte 16 of HOUT); accept iff
`x < K * T * N`; word = `unrankWots l (x % N)`; digit = `(x / N) % T`.

    python3 -B wots_rank.py            # self-tests; last line WOTS_RANK SELF-TESTS PASSED
"""
from functools import lru_cache
from pathlib import Path
import random, re, sys

K = 474                                              # WOTS_HIT_K (Bgs4/Params.lean:95)
N_HTX_0 = 3163201056764455851279095795159280         # Bgs4/Codebook.lean:760 (layers 0, 1)
N_HTX_2 = 3361878186677697584292042842708536         # Bgs4/Codebook.lean:761 (layers 2, 3)
T01, T23 = 58099, 54666                              # floor(2^136 / (K * N)), checked in the self-tests
X_BITS = 136


def nsub(a, b):
    return a - b if a >= b else 0


def ndiv(a, b):
    return a // b if b else 0


def nmod(a, b):
    return a % b if b else a


# ---- layer parameters (Bgs4/Params.lean: htL, htW, htV) -----------------------------------------------------
def htW(l):
    return 65 if l < 2 else 43


def htL(l):
    return 20 if l < 2 else 22


def htV(l):
    return 521 if l < 2 else 402


def htHalfL(l):
    return htL(l) // 2


def N_HTX(l):
    return N_HTX_0 if l < 2 else N_HTX_2


def htT(l):
    return T01 if l < 2 else T23


def shape(l):
    """(w, b, H, V) of layer l."""
    return htW(l), htW(l) - 2, htHalfL(l), htV(l)


# ---- dpCnt (Bgs4/Codebook.lean:553) -------------------------------------------------------------------------
@lru_cache(maxsize=None)
def _dp_rows(w, b, kmax, smax):
    """rows[c][k][s] = dpCnt w b k c s for c in {0, 1}, k <= kmax, s <= smax (the Lean recursion, tabulated)."""
    rows = [[[0] * (smax + 1) for _ in range(kmax + 1)] for _ in range(2)]
    rows[0][0][0] = 1
    for k in range(kmax):
        for c in range(2):
            for s in range(smax + 1):
                t = 0
                for d in range(min(w - 1, s) + 1):
                    if d == b:
                        if c != 0:
                            t += rows[c - 1][k][s - d]
                    else:
                        t += rows[c][k][s - d]
                rows[c][k + 1][s] = t
    return rows


def dpCnt(w, b, k, c, s):
    if c > 1:
        raise ValueError("dpCnt with c > 1 is not tabulated")
    smax = 640 if w == 65 else 480
    if s > smax or k > 24:
        return _dpCnt_direct(w, b, k, c, s)
    return _dp_rows(w, b, 24, smax)[c][k][s] if (w, b) in ((65, 63), (43, 41)) else _dpCnt_direct(w, b, k, c, s)


@lru_cache(maxsize=None)
def _dpCnt_direct(w, b, k, c, s):
    if k == 0:
        return 1 if s == 0 and c == 0 else 0
    t = 0
    for d in range(w):
        if d <= s:
            if d == b:
                t += 0 if c == 0 else _dpCnt_direct(w, b, k - 1, c - 1, s - d)
            else:
                t += _dpCnt_direct(w, b, k - 1, c, s - d)
    return t


# ---- WotsRank.lean -----------------------------------------------------------------------------------------
def dp1H(w, b, H, s):
    return H * dpCnt(w, b, H - 1, 0, s - b) if (0 < H and b <= s) else 0


def unrankHalf0Find(w, b, k, s, r, d):
    while True:
        if d < w:
            if d == b:
                d += 1
                continue
            if d <= s:
                c = dpCnt(w, b, k, 0, s - d)
                if r < c:
                    return d, r
                r, d = r - c, d + 1
                continue
            return 0, 0
        return 0, 0


def unrankHalf0(w, b, k, s, r):
    out = []
    while k > 0:
        k -= 1
        d, r = unrankHalf0Find(w, b, k, s, r, 0)
        out.append(d)
        s = nsub(s, d)
    return out


def dp0Seg(w, b, k, s, lo, hi):
    return sum(0 if d == b else (dpCnt(w, b, k, 0, s - d) if d <= s else 0) for d in range(lo, hi))


def rankHalf0(w, b, u):
    r = 0
    for i, d in enumerate(u):
        rest = u[i + 1:]
        r += dp0Seg(w, b, len(rest), d + sum(rest), 0, d)
    return r


def unrankHalf1(w, b, H, s, r):
    denom = dpCnt(w, b, nsub(H, 1), 0, nsub(s, b))
    pos, r0 = ndiv(r, denom), nmod(r, denom)
    rest = unrankHalf0(w, b, nsub(H, 1), nsub(s, b), r0)
    return rest[:pos] + [b] + rest[pos:]


def firstIdxOf(b, u):
    for i, x in enumerate(u):
        if x == b:
            return i
    return len(u)


def rankHalf1(w, b, u):
    pos = firstIdxOf(b, u)
    rest = u[:pos] + u[pos + 1:]
    return pos * dpCnt(w, b, nsub(len(u), 1), 0, nsub(sum(u), b)) + rankHalf0(w, b, rest)


def mitmCnt0(w, b, H, V, sA):
    sB = nsub(V, sA)
    return dpCnt(w, b, H, 0, sA) * (dpCnt(w, b, H, 0, sB) + dp1H(w, b, H, sB))


def mitmCnt1(w, b, H, V, sA):
    sB = nsub(V, sA)
    return dp1H(w, b, H, sA) * dpCnt(w, b, H, 0, sB)


def mitmCnt(w, b, H, V, sA):
    return mitmCnt0(w, b, H, V, sA) + mitmCnt1(w, b, H, V, sA)


@lru_cache(maxsize=None)
def _pref_table(w, b, H, V):
    p = [0]
    for i in range(V + 1):
        p.append(p[-1] + mitmCnt(w, b, H, V, i))
    return tuple(p)


def mitmPref(w, b, H, V, n):
    if n <= V + 1:
        return _pref_table(w, b, H, V)[n]
    return _pref_table(w, b, H, V)[V + 1] + sum(mitmCnt(w, b, H, V, i) for i in range(V + 1, n))


def mitmFindSA(w, b, H, V, r, sA):
    while sA <= V:
        c = mitmCnt(w, b, H, V, sA)
        if r < c:
            return sA, r
        r, sA = r - c, sA + 1
    return 0, 0


def unrankMitm(w, b, H, V, r):
    sA, rem = mitmFindSA(w, b, H, V, r, 0)
    sB = nsub(V, sA)
    dA0 = dpCnt(w, b, H, 0, sA)
    dB0 = dpCnt(w, b, H, 0, sB)
    sumB = dB0 + dp1H(w, b, H, sB)
    cnt0 = dA0 * sumB
    if rem < cnt0:
        q, rB = ndiv(rem, sumB), nmod(rem, sumB)
        uA = unrankHalf0(w, b, H, sA, q)
        uB = unrankHalf0(w, b, H, sB, rB) if rB < dB0 else unrankHalf1(w, b, H, sB, rB - dB0)
        return uA + uB
    rem1 = rem - cnt0
    q, rB = ndiv(rem1, dB0), nmod(rem1, dB0)
    return unrankHalf1(w, b, H, sA, q) + unrankHalf0(w, b, H, sB, rB)


def rankMitm(w, b, H, V, u):
    uA, uB = u[:H], u[H:]
    sA = sum(uA)
    sB = nsub(V, sA)
    dA0 = dpCnt(w, b, H, 0, sA)
    dB0 = dpCnt(w, b, H, 0, sB)
    sumB = dB0 + dp1H(w, b, H, sB)
    if uA.count(b) == 0:
        rA = rankHalf0(w, b, uA)
        rB = rankHalf0(w, b, uB) if uB.count(b) == 0 else dB0 + rankHalf1(w, b, uB)
        return mitmPref(w, b, H, V, sA) + (rA * sumB + rB)
    rA = rankHalf1(w, b, uA)
    rB = rankHalf0(w, b, uB)
    return mitmPref(w, b, H, V, sA) + (dA0 * sumB + (rA * dB0 + rB))


def unrank(l, r):
    """`unrankWots l r`, as its active `htL l` digits (the Lean value is this list zero-padded to 24)."""
    w, b, H, V = shape(l)
    return unrankMitm(w, b, H, V, r)


def rank(l, v):
    """`rankWots l v` on the first `htL l` digits of v."""
    w, b, H, V = shape(l)
    return rankMitm(w, b, H, V, list(v[:htL(l)]))


def to_wots_digits(u):
    """`listToWotsDigits`: zero-padded to 24, entries >= 80 become 0."""
    return [x if x < 80 else 0 for x in (list(u) + [0] * 24)[:24]]


def step1_idx(l, v):
    """`SchemeCodec.step1Idx` of the earlier family: first index of the step-1 digit `w - 2`, or 0."""
    w = htW(l)
    for i in range(htL(l)):
        if v[i] == w - 2:
            return i
    return 0


def valid(l, v):
    """`wotsValidX l` on the active digits: length L, digits < w, sum V, at most one step-1 digit."""
    w, b, H, V = shape(l)
    return len(v) == 2 * H and all(0 <= d < w for d in v) and sum(v) == V and v.count(b) <= 1


def hwots_x136(ans):
    return int.from_bytes(bytes(ans), "little") & ((1 << X_BITS) - 1)


def limit(l):
    return K * htT(l) * N_HTX(l)


def decode_pair(l, ans_bytes):
    """`decodeHWotsCarry l ans` (earlier family's convention) on a 32-byte answer: `(digits, digit)` or None."""
    x = hwots_x136(ans_bytes)
    N = N_HTX(l)
    if x < limit(l):
        return unrank(l, x % N), (x // N) % htT(l)
    return None


# ---- machine-facing tables (what wots_build_dp must write) ------------------------------------------------
def nhalf(V):
    return V // 2 + 1


def qmax(V):
    return (V + 4) & ~3


def dp_row(w, b, k, n):
    return [dpCnt(w, b, k, 0, s) for s in range(n)]


def pref_half(w, b, H, V):
    return [mitmPref(w, b, H, V, k) for k in range(nhalf(V) + 1)]


# ---- self-tests ------------------------------------------------------------------------------------------------
def _leader_constants():
    """N_HTX_0, N_HTX_2 and WOTS_HIT_K read from the leader's Lean files (cross-check of the constants above)."""
    ch = Path(__file__).resolve().parents[2]
    b4 = ch / ".cache/master881/tree/submission/ShrincsGolfCandidate/Bgs4"
    cb = (b4 / "Codebook.lean").read_text()
    pa = (b4 / "Params.lean").read_text()
    n0 = int(re.search(r"def N_HTX_0 : Nat := (\d+)", cb).group(1))
    n2 = int(re.search(r"def N_HTX_2 : Nat := (\d+)", cb).group(1))
    k = int(re.search(r"def WOTS_HIT_K : Nat := (\d+)", pa).group(1))
    return n0, n2, k


def _brute_small():
    """Exhaustive check on small shapes of both parities: unrankMitm is a bijection from [0, N) onto the valid
    words, rankMitm inverts it, and N = mitmPref (V + 1) = dpCnt (2H) 0 V + dpCnt (2H) 1 V."""
    import itertools
    for (w, H, V) in ((5, 2, 6), (5, 2, 7), (6, 3, 8), (6, 3, 9), (4, 2, 5)):
        b = w - 2
        words = {u for u in itertools.product(range(w), repeat=2 * H) if sum(u) == V and u.count(b) <= 1}
        N = mitmPref(w, b, H, V, V + 1)
        assert N == len(words) == _dpCnt_direct(w, b, 2 * H, 0, V) + _dpCnt_direct(w, b, 2 * H, 1, V), (w, H, V)
        seen = set()
        for r in range(N):
            u = tuple(unrankMitm(w, b, H, V, r))
            assert u in words and u not in seen, (w, H, V, r, u)
            seen.add(u)
            assert rankMitm(w, b, H, V, list(u)) == r
        assert seen == words
        for sA in range(V + 1):
            assert mitmCnt(w, b, H, V, sA) == mitmCnt(w, b, H, V, V - sA)


def self_test(n_random=2000, seed=20261205):
    rng = random.Random(seed)
    n0, n2, k = _leader_constants()
    assert (n0, n2, k) == (N_HTX_0, N_HTX_2, K)
    _brute_small()
    for l in (0, 2):
        w, b, H, V = shape(l)
        N = N_HTX(l)
        assert mitmPref(w, b, H, V, V + 1) == N, l                                        # mitmPref_total
        assert dpCnt(w, b, 2 * H, 0, V) + dpCnt(w, b, 2 * H, 1, V) == N, l               # card_validWotsX
        assert dpCnt(w, b, 2 * H, 0, V) == _dpCnt_direct(w, b, 2 * H, 0, V)
        assert htT(l) == (1 << X_BITS) // (K * N), (l, (1 << X_BITS) // (K * N))
        assert limit(l) <= (1 << X_BITS) < limit(l) + K * N
        for sA in range(V + 1):
            assert mitmCnt(w, b, H, V, sA) == mitmCnt(w, b, H, V, V - sA)                # the machine's half table
        assert all(max(dp_row(w, b, kk, V + 1)) < (1 << 64) for kk in range(H + 1))      # 64-bit DP entries
        assert dpCnt(w, b, H, 0, V // 2) + dp1H(w, b, H, V // 2) < (1 << 64)
        P = _pref_table(w, b, H, V)
        ranks = [0, 1, N - 2, N - 1, P[nhalf(V)] - 1, P[nhalf(V)], P[nhalf(V) - 1], P[V // 2 + 1] - 1]
        for sA in sorted({0, 1, b - 1, b, b + 1, V // 2 - 1, V // 2, (V + 1) // 2, V - 1, V}):
            lo, cnt = P[sA], P[sA + 1] - P[sA]
            if cnt:
                ranks += [lo, lo + cnt - 1, lo + cnt // 2]
        ranks += [rng.randrange(N) for _ in range(n_random)]
        cnt_case = {"c0_half0": 0, "c0_half1": 0, "c1": 0}
        for r in ranks:
            v = unrank(l, r)
            assert valid(l, v), (l, r, v)
            assert rank(l, v) == r, (l, r)
            assert rank(l, to_wots_digits(v)) == r
            sA = sum(v[:H])
            assert P[sA] <= r < P[sA + 1]
            if v[:H].count(b):
                cnt_case["c1"] += 1
            elif v[H:].count(b):
                cnt_case["c0_half1"] += 1
            else:
                cnt_case["c0_half0"] += 1
        assert all(cnt_case.values()), cnt_case
        # the digest convention
        lim = limit(l)
        for x in (0, 1, N - 1, N, lim - 1):
            ans = x.to_bytes(17, "little") + bytes(rng.randrange(256) for _ in range(15))
            d = decode_pair(l, ans)
            assert d == (unrank(l, x % N), (x // N) % htT(l))
            assert d[1] < htT(l)
        for x in (lim, (1 << X_BITS) - 1):
            assert decode_pair(l, x.to_bytes(17, "little") + b"\xff" * 15) is None
        print(f"layer shape {l}: (w, b, H, V) = {(w, b, H, V)}, N = {N}, T = {htT(l)}, K*T = {K * htT(l)}, "
              f"{len(ranks)} ranks round-tripped, cases {cnt_case}")
    print("WOTS_RANK SELF-TESTS PASSED")


if __name__ == "__main__":
    self_test(int(sys.argv[1]) if len(sys.argv) > 1 else 2000)
