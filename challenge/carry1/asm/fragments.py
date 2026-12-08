"""Carry1 package G, machine code: the dense WOTS+C decoder group, as assembler source in the `rv.py` encoder.

Derived from the earlier accepted contest entry (the organizer's repository, Apache License 2.0): the six
routines `check_hwots_carry`, `wots_build_dp`, `divmod128_64`, `unrank_half0`, `unrank_half1`, `wots_unrank` of
#403's `signCode` words 695..1130 (= `verifyCode` 710..1145), specified in that entry's
`Bgs4/Machine/UnrankWots.lean`. The source below was written by reading those words through the LLVM
disassembler and that file; it keeps the donor's instruction sequence word for word and parameterizes every
constant (`GroupParams`). `build.py` assembles it with the donor's constants (`DONOR`) and requires the donor's
436 words bit for bit, then assembles it with the leader's constants (`LEADER`).

Layer shapes on the 2,881-byte leader: g = 0 (layers 0, 1) `(w, b, H, V) = (65, 63, 10, 521)`; g = 1 (layers 2,
3) `(43, 41, 11, 402)`. The donor had `V = 528, 403`: the parities of both digit sums swapped. What depends on V
in the code is `V` itself, `nhalf = floor(V/2) + 1` (the number of stored half-prefix entries; the back half is
read through `mitmCnt sA = mitmCnt (V - sA)`, which holds for either parity) and the table sizes; the derivations
are in `GroupParams.derive` and checked there.

All six routines are position independent (their only control transfers are PC-relative branches and `jal`s
inside the group; the order and spacing of the routines is fixed: `unrank_half1` calls `unrank_half0` 80 bytes
before it, `wots_unrank` calls `divmod128_64`, `unrank_half0`, `unrank_half1` at -284, -224, -144 bytes).

Memory the group reads (all 8-byte aligned):
  HT_PARAMS[l] = HTP + 128 l: +32 N lo, +40 N hi, +48 D = floor(N / 2^72), +56 K*T, +112 T (layer l < 4)
  HOUT = 0x1200: the 32-byte answer; x = dword 0 + 2^64 dword 1 + 2^128 byte 16 (136 bits)
  DIGITS = 0x1300: output bytes of wots_unrank (htL l <= 22 bytes, inside [0x1300, 0x1318))
  the DP and half-prefix tables of each group, written by wots_build_dp (`GroupParams.regions`)
"""
from dataclasses import dataclass, field
import rv

HTP_DEFAULT = 0x2C00      # ADDR_HT_PARAMS (leader and donor)
HOUT_DEFAULT = 0x1200     # ADDR_HOUT
DIGITS_DEFAULT = 0x1300   # ADDR_DIGITS


@dataclass
class Shape:
    """One DP group. `dp_base` is the start of the reserved region; row k of `dp0` starts at
    `dp_ptr + k * stride` with `dp_ptr = dp_base + pad`; the half-prefix table (16-byte entries
    `mitmPref 0 .. mitmPref nhalf`) starts at `pref_base`."""
    w: int
    H: int
    V: int
    dp_base: int
    stride: int
    pref_base: int
    pad: int = None
    b: int = field(init=False)
    nhalf: int = field(init=False)
    qmax: int = field(init=False)
    dp_ptr: int = field(init=False)
    dp_end: int = field(init=False)
    pref_end: int = field(init=False)

    def __post_init__(self):
        self.b = self.w - 2
        self.pad = 8 * self.w if self.pad is None else self.pad
        self.nhalf = self.V // 2 + 1
        self.qmax = (self.V + 4) & ~3
        self.dp_ptr = self.dp_base + self.pad
        self.dp_end = self.dp_ptr + self.H * self.stride + 8 * self.qmax      # one past the last dword written
        self.pref_end = self.pref_base + 16 * (self.nhalf + 1)

    def derive(self):
        """The conditions the code relies on, re-derived for these numbers (asserted)."""
        w, b, H, V = self.w, self.b, self.H, self.V
        # rows: row k computes ((min((w-1)k, V) + 4) & ~3) entries, 4 per unrolled cell iteration; the last row
        # computes qmax entries, which covers indices 0..V
        assert self.qmax > V and self.qmax % 4 == 0
        assert (w - 1) * H >= V, "the last row is capped at V"
        # row 1 is written for its first w entries; the others must already be zero (WotsDpZeroed)
        assert w <= self.qmax
        # negative indices: every read below a row start is at index >= -w (prev[s - b], dp0[H-1][s - b]) and must
        # find zeros: row 0 by the pad, row k >= 1 by the zero tail of row k - 1 (entries qmax .. stride/8 - 1)
        assert self.pad >= 8 * w and self.stride % 8 == 0 and self.stride // 8 - self.qmax >= w
        # the prefix loop reads dp0[H-1][V - sA - b] for sA <= floor(V/2): index >= 0
        assert V - b - V // 2 >= 0
        # regions disjoint and inside one group
        assert self.dp_end <= self.pref_base or self.pref_end <= self.dp_base
        # immediates: H, w, V, nhalf fit an addi; `slli t3, s6, 4` addresses nhalf entries
        for v in (H, w, V, self.nhalf):
            assert 0 < v < 2048
        return True

    def regions(self):
        return [(self.dp_base, self.dp_end), (self.pref_base, self.pref_end)]


@dataclass
class GroupParams:
    g0: Shape
    g1: Shape
    htp: int = HTP_DEFAULT
    hout: int = HOUT_DEFAULT
    digits: int = DIGITS_DEFAULT

    def derive(self):
        self.g0.derive()
        self.g1.derive()
        (a0, a1), (b0, b1) = self.g0.regions()
        (c0, c1), (d0, d1) = self.g1.regions()
        rs = sorted([(a0, a1), (b0, b1), (c0, c1), (d0, d1)])
        assert all(rs[i][1] <= rs[i + 1][0] for i in range(3)), rs
        # the 22-byte output and the fixed scratch the group reads lie below the tables
        assert max(self.htp + 512, self.hout + 32, self.digits + 0x18) <= rs[0][0]
        return True


# The donor (#403): V = 528 / 403, tables at 0x40000 / 0x50000 (UnrankWots.lean:1469..1480)
DONOR = GroupParams(Shape(w=65, H=10, V=528, dp_base=0x40000, stride=5120, pref_base=0x4E000),
                    Shape(w=43, H=11, V=403, dp_base=0x50000, stride=4096, pref_base=0x5C000))
# The leader (#418): V = 521 / 402. Same reserved regions (unused by the leader: see README, memory map).
LEADER = GroupParams(Shape(w=65, H=10, V=521, dp_base=0x40000, stride=5120, pref_base=0x4E000),
                     Shape(w=43, H=11, V=402, dp_base=0x50000, stride=4096, pref_base=0x5C000))


def rank_fields(l):
    """The HT_PARAMS[l] fields the group reads, re-derived for the leader's N (donor `TablesAndCtrs.lean`:
    +32 N_lo, +40 N_hi, +48 N_top40 = N_hi >> 8, +56 K*T, +112 T), with the conditions check_hwots_carry needs."""
    import wots_rank as R
    N, T, K = R.N_HTX(l), R.htT(l), R.K
    D, KT = N >> 72, K * T
    assert T == (1 << 136) // (K * N)                    # T = floor(2^136 / (K N))
    assert KT * N <= (1 << 136) < (KT + K) * N           # the accept limit K*T*N is a 136-bit number
    assert ((1 << 136) - 1) >> 72 < (1 << 64)            # x' = x >> 72 is one dword (limbs: dword, dword, byte)
    assert D << 72 <= N < (D + 1) << 72                  # q' = floor(x' / D) >= q = floor(x / N)
    assert (1 << 136) <= N * D                           # x < N D, so x / (2^72 D) < x/N + 1: q' <= q + 1
    assert 0 < D < (1 << 63) and KT < (1 << 63) and N < (1 << 128)
    assert (((1 << 136) - 1) >> 72) // D < (1 << 32)     # q' and q' * N fit (a7; a1, a3, t3)
    return dict(N=N, N_lo=N & ((1 << 64) - 1), N_hi=N >> 64, D=D, KT=KT, T=T)


def ht_params_blob(P, layers=4):
    """`128 * layers` bytes for HT_PARAMS (the group's fields only; the leader's other fields are not touched by
    the group and are zero here)."""
    blob = bytearray(128 * layers)
    for l in range(layers):
        f = rank_fields(l)
        for off, v in ((32, f["N_lo"]), (40, f["N_hi"]), (48, f["D"]), (56, f["KT"]), (112, f["T"])):
            blob[128 * l + off:128 * l + off + 8] = v.to_bytes(8, "little")
    return bytes(blob)


def li32(A, rd, v, note=""):
    """`v` into `rd` with the fewest words (`addi` | `lui` | `lui; addi`), the standard split."""
    if -2048 <= v < 2048:
        A("li", rd, v, note=note)
        return
    hi = (v + 0x800) >> 12
    lo = v - (hi << 12)
    A("lui", rd, hi & 0xFFFFF, note=note)
    if lo:
        A("addi", rd, rd, lo, note=note)


# ---------------------------------------------------------------------------------------------------------------
def check_hwots_carry(A, P):
    """`check_hwots_carry` (51 words in the donor). Contract (donor `checkHwotsCarry_spec`):

    in:  a0 = l < 4; HT_PARAMS[l] fields +32, +40 (N), +48 (D = floor(N / 2^72)), +56 (K*T), +112 (T);
         HOUT holds the answer: x = [HOUT] + 2^64 [HOUT+8] + 2^128 byte[HOUT+16]  (x < 2^136)
    out: a0 = 1 iff x < K*T*N; then a1 = (x mod N) mod 2^64, a3 = (x mod N) / 2^64 (the rank), a2 = (x / N) mod T
         (the digit), a7 = x / N
    clobbers t0-t6, a0-a7; preserves ra, sp, s0-s11; writes no memory.

    Quotient estimate: x' = floor(x / 2^72) (64 bits), q' = floor(x' / D). D * 2^72 <= N gives q' >= q =
    floor(x / N); x / N < 2^136 / N < 2^25 and D > 2^39 give q' <= q + 1 (`derive_check`). If q' * N > x the
    remainder is corrected once (q = q' - 1, rem = x - q' N + N); otherwise q = q'. Reject iff q' > K*T, or
    q = q' >= K*T."""
    A.label("check_hwots_carry")
    A("slli", "t0", "a0", 7)
    li32(A, "t1", P.htp, "HT_PARAMS")
    A("add", "t0", "t0", "t1")
    li32(A, "t1", P.hout, "HOUT")
    A("ld", "a4", 0, "t1")
    A("ld", "a5", 8, "t1")
    A("lbu", "a6", 16, "t1")
    A("slli", "t2", "a6", 56)
    A("srli", "t3", "a5", 8)
    A("or", "t2", "t2", "t3", note="x >> 72")
    A("ld", "t3", 48, "t0", note="D")
    A("divu", "a7", "t2", "t3", note="q'")
    A("ld", "t4", 56, "t0", note="K*T")
    A("bltu", "t4", "a7", "chc_fail")
    A("ld", "t5", 32, "t0", note="N lo")
    A("ld", "t6", 40, "t0", note="N hi")
    A("mul", "a1", "a7", "t5")
    A("mulhu", "t2", "a7", "t5")
    A("mul", "a3", "a7", "t6")
    A("mulhu", "t3", "a7", "t6")
    A("add", "a3", "a3", "t2")
    A("sltu", "t2", "a3", "t2")
    A("add", "t3", "t3", "t2", note="q' N = (a1, a3, t3)")
    A("bltu", "a6", "t3", "chc_sub1")
    A("bne", "a6", "t3", "chc_ge")
    A("bltu", "a5", "a3", "chc_sub1")
    A("bne", "a5", "a3", "chc_ge")
    A("bgeu", "a4", "a1", "chc_ge")
    A.label("chc_sub1")
    A("addi", "a7", "a7", -1)
    A("sltu", "t2", "a4", "a1")
    A("sub", "a1", "a4", "a1")
    A("sub", "a3", "a5", "a3")
    A("sub", "a3", "a3", "t2")
    A("add", "a1", "a1", "t5")
    A("sltu", "t2", "a1", "t5")
    A("add", "a3", "a3", "t6")
    A("add", "a3", "a3", "t2")
    A("j", "chc_ok")
    A.label("chc_ge")
    A("bgeu", "a7", "t4", "chc_fail")
    A("sltu", "t2", "a4", "a1")
    A("sub", "a1", "a4", "a1")
    A("sub", "a3", "a5", "a3")
    A("sub", "a3", "a3", "t2")
    A.label("chc_ok")
    A("ld", "t2", 112, "t0", note="T")
    A("remu", "a2", "a7", "t2")
    A("li", "a0", 1)
    A("ret")
    A.label("chc_fail")
    A("li", "a0", 0)
    A("ret")


def _grp_consts_build(A, S, short):
    A("li", "s0", S.H, note="H")
    A("li", "s1", S.w, note="w")
    A("li", "s2", S.V, note="V")
    li32(A, "s3", S.dp_ptr, "dp0 row 0")
    li32(A, "s4", S.stride, "row stride")
    li32(A, "s5", S.pref_base, "half-prefix table")


def wots_build_dp(A, P):
    """`wots_build_dp` (136 words in the donor). Contract (donor `wotsBuildDp_spec`):

    in:  a0 = g (0: layers 0, 1; else layers 2, 3); the group's regions zero (`WotsDpZeroed`); sp 8-aligned
    out: dp0[k][s] = dpCnt w b k 0 s at dp_ptr + k*stride + 8 s for k <= H, s < qmax; zeros at the w dwords below
         every row start; mitmPref w b H V k at pref_base + 16 k (lo, hi) for k <= nhalf (entry 0 stays 0)
    clobbers t0-t6, a0-a7; preserves ra, sp, s0-s11; writes only the group's regions and [sp - 48, sp).

    Rows: row 0 = [1], row 1 = w ones with entry b zeroed; row k >= 2 by the sliding window
    cur[s] = A(s) - prev[s - b], A(s) = A(s - 1) + prev[s] - prev[s - w] (w = b + 2), 4 entries per iteration,
    ((min((w-1)k, V) + 4) & ~3) entries. Half prefix: for sA = 0 .. floor(V/2),
    acc += dp0[H][sA] (dp0[H][V-sA] + H dp0[H-1][V-sA-b]) + H dp0[H-1][sA-b] dp0[H][V-sA] (128-bit)."""
    g0, g1 = P.g0, P.g1
    A.label("wots_build_dp")
    A("addi", "sp", "sp", -48)
    for i, r in enumerate(("s0", "s1", "s2", "s3", "s4", "s5")):
        A("sd", r, 8 * i, "sp")
    A("bnez", "a0", "wbd_g1")
    _grp_consts_build(A, g0, False)
    A("j", "wbd_init")
    A.label("wbd_g1")
    _grp_consts_build(A, g1, True)
    A.label("wbd_init")
    A("li", "t1", 1)
    A("sd", "t1", 0, "s3", note="dp0[0][0] = 1")
    A("add", "t2", "s3", "s4")
    A("mv", "t3", "s1")
    A.label("wbd_r1")
    A("sd", "t1", 0, "t2")
    A("addi", "t2", "t2", 8)
    A("addi", "t3", "t3", -1)
    A("bnez", "t3", "wbd_r1")
    A("addi", "t3", "s1", -2)
    A("slli", "t3", "t3", 3)
    A("add", "t2", "s3", "s4")
    A("add", "t2", "t2", "t3")
    A("sd", "zero", 0, "t2", note="dp0[1][b] = 0")
    A("li", "a5", 2)
    A("add", "a6", "s3", "s4")
    A("addi", "a7", "s1", -2)
    A("slli", "a7", "a7", 3)
    A("addi", "t6", "s0", 1)
    A.label("wbd_row")
    A("addi", "t0", "s1", -1)
    A("mul", "t0", "t0", "a5")
    A("blt", "t0", "s2", "wbd_lim_ok")
    A("mv", "t0", "s2")
    A.label("wbd_lim_ok")
    A("addi", "t0", "t0", 4)
    A("andi", "t0", "t0", -4)
    A("slli", "t0", "t0", 3)
    A("add", "a1", "a6", "s4")
    A("add", "a2", "a1", "t0")
    A("mv", "a3", "a6")
    A("sub", "t1", "a3", "a7")
    A("li", "a0", 0)
    A("li", "t4", 0)
    A("li", "t5", 0)
    A.label("wbd_cell")
    for (off, rl, rs, rn) in ((0, "t2", "t4", "t4"), (8, "t3", "t5", "t5"), (16, "t4", "t2", "t2"), (24, "t5", "t3", "t3")):
        A("ld", "t0", off, "a3")
        A("ld", rl, off, "t1")
        A("add", "a0", "a0", "t0")
        A("sub", "a0", "a0", rs)
        A("sub", rn, "a0", rl)
        A("sd", rn, off, "a1")
    A("addi", "a3", "a3", 32)
    A("addi", "t1", "t1", 32)
    A("addi", "a1", "a1", 32)
    A("bltu", "a1", "a2", "wbd_cell")
    A("add", "a6", "a6", "s4")
    A("addi", "a5", "a5", 1)
    A("blt", "a5", "t6", "wbd_row")
    A("mv", "t0", "a6")
    A("slli", "t1", "s2", 3)
    A("add", "t1", "a6", "t1")
    A("sub", "t2", "a6", "s4")
    A("sub", "t2", "t2", "a7")
    A("slli", "t3", "s2", 3)
    A("add", "t3", "t2", "t3")
    A("addi", "t4", "s5", 16)
    A("srli", "t5", "s2", 1)
    A("addi", "t5", "t5", 1, note="nhalf")
    A("li", "a0", 0)
    A("li", "a1", 0)
    A.label("wbd_pref")
    A("ld", "a2", 0, "t0")
    A("ld", "a3", 0, "t1")
    A("ld", "a4", 0, "t3")
    A("mul", "a5", "a4", "s0")
    A("add", "a5", "a5", "a3")
    A("mul", "a4", "a2", "a5")
    A("mulhu", "a6", "a2", "a5")
    A("add", "a0", "a0", "a4")
    A("sltu", "t6", "a0", "a4")
    A("add", "a1", "a1", "a6")
    A("add", "a1", "a1", "t6")
    A("ld", "a4", 0, "t2")
    A("beqz", "a4", "wbd_pno1")
    A("mul", "a5", "a4", "s0")
    A("mul", "a4", "a5", "a3")
    A("mulhu", "a6", "a5", "a3")
    A("add", "a0", "a0", "a4")
    A("sltu", "t6", "a0", "a4")
    A("add", "a1", "a1", "a6")
    A("add", "a1", "a1", "t6")
    A.label("wbd_pno1")
    A("sd", "a0", 0, "t4")
    A("sd", "a1", 8, "t4")
    A("addi", "t0", "t0", 8)
    A("addi", "t1", "t1", -8)
    A("addi", "t2", "t2", 8)
    A("addi", "t3", "t3", -8)
    A("addi", "t4", "t4", 16)
    A("addi", "t5", "t5", -1)
    A("bnez", "t5", "wbd_pref")
    for i, r in enumerate(("s0", "s1", "s2", "s3", "s4", "s5")):
        A("ld", r, 8 * i, "sp")
    A("addi", "sp", "sp", 48)
    A("ret")


def divmod128_64(A, P):
    """`divmod128_64` (15 words). Contract (donor `divmod128_64_spec`):
    in: a0 = hi, a1 = lo, a2 = d with hi < d < 2^63. out: a0 = (hi 2^64 + lo) / d, a1 = (hi 2^64 + lo) mod d.
    clobbers t0, t1, t2, a0, a1; no memory. 64 restoring steps."""
    A.label("divmod128_64")
    A("li", "t0", 0)
    A("li", "t1", 64)
    A.label("dm128_loop")
    A("srli", "t2", "a1", 63)
    A("slli", "a1", "a1", 1)
    A("slli", "a0", "a0", 1)
    A("or", "a0", "a0", "t2")
    A("slli", "t0", "t0", 1)
    A("bltu", "a0", "a2", "dm128_no")
    A("sub", "a0", "a0", "a2")
    A("addi", "t0", "t0", 1)
    A.label("dm128_no")
    A("addi", "t1", "t1", -1)
    A("bnez", "t1", "dm128_loop")
    A("mv", "a1", "a0")
    A("mv", "a0", "t0")
    A("ret")


def unrank_half0(A, P):
    """`unrank_half0` (20 words). Contract (donor `unrankHalf0_spec`):
    in: a0 = k <= H, a1 = s, a2 = r < dpCnt w b k 0 s, a3 = out, a4 = dp_ptr, a5 = stride, a6 = w (b = w - 2), the
        group's table. out: bytes unrankHalf0 w b k s r at [out, out + k); a3 = out + k.
    clobbers t0, t1, t2, t3, t6, a0-a3; preserves a4-a7, s0-s11, sp, ra.
    Per position: d = 0, 1, ... (skipping b), subtract dp0[k-1][s-d] until r < dp0[k-1][s-d]."""
    A.label("unrank_half0")
    A("addi", "t6", "a6", -2)
    A.label("uh0_pos")
    A("beqz", "a0", "uh0_done")
    A("addi", "a0", "a0", -1)
    A("mul", "t0", "a0", "a5")
    A("add", "t0", "t0", "a4")
    A("slli", "t1", "a1", 3)
    A("add", "t0", "t0", "t1")
    A("li", "t2", 0)
    A.label("uh0_d")
    A("beq", "t2", "t6", "uh0_skip")
    A("ld", "t3", 0, "t0")
    A("bltu", "a2", "t3", "uh0_pick")
    A("sub", "a2", "a2", "t3")
    A.label("uh0_skip")
    A("addi", "t2", "t2", 1)
    A("addi", "t0", "t0", -8)
    A("j", "uh0_d")
    A.label("uh0_pick")
    A("sb", "t2", 0, "a3")
    A("addi", "a3", "a3", 1)
    A("sub", "a1", "a1", "t2")
    A("j", "uh0_pos")
    A.label("uh0_done")
    A("ret")


def unrank_half1(A, P):
    """`unrank_half1` (36 words; calls unrank_half0). Contract (donor `unrankHalf1_spec`):
    in: a0 = H, a1 = s, a2 = r < dp1H w b H s, a3 = out, a4 = dp_ptr, a5 = stride, a6 = w; the group's table.
    out: bytes unrankHalf1 w b H s r at [out, out + H); a0 = pos = r / dp0[H-1][s-b] (the index of b).
    clobbers t0, t1, t2, t3, t6, a0-a3; preserves a4-a7, s0-s11, sp, ra; writes [sp - 32, sp)."""
    A.label("unrank_half1")
    A("addi", "sp", "sp", -32)
    for i, r in enumerate(("ra", "s0", "s1", "s2")):
        A("sd", r, 8 * i, "sp")
    A("addi", "t0", "a0", -1)
    A("addi", "t1", "a6", -2)
    A("sub", "a1", "a1", "t1")
    A("mul", "t2", "t0", "a5")
    A("add", "t2", "t2", "a4")
    A("slli", "t3", "a1", 3)
    A("add", "t2", "t2", "t3")
    A("ld", "t2", 0, "t2", note="dp0[H-1][s-b]")
    A("divu", "s0", "a2", "t2", note="pos")
    A("remu", "a2", "a2", "t2")
    A("mv", "s1", "a3")
    A("mv", "s2", "a0")
    A("mv", "a0", "t0")
    A("jal", "ra", "unrank_half0")
    A("addi", "t0", "s2", -1)
    A.label("uh1_sh")
    A("beq", "t0", "s0", "uh1_ins")
    A("add", "t1", "s1", "t0")
    A("lbu", "t2", -1, "t1")
    A("sb", "t2", 0, "t1")
    A("addi", "t0", "t0", -1)
    A("j", "uh1_sh")
    A.label("uh1_ins")
    A("add", "t1", "s1", "s0")
    A("addi", "t2", "a6", -2)
    A("sb", "t2", 0, "t1")
    A("mv", "a0", "s0")
    for i, r in enumerate(("ra", "s0", "s1", "s2")):
        A("ld", r, 8 * i, "sp")
    A("addi", "sp", "sp", 32)
    A("ret")


def _grp_consts_unrank(A, S):
    A("li", "s0", S.H, note="H")
    A("li", "s1", S.V, note="V")
    A("li", "s2", S.w, note="w")
    li32(A, "s4", S.dp_ptr, "dp0 row 0")
    li32(A, "s5", S.stride, "row stride")
    A("li", "s6", S.nhalf, note="nhalf = floor(V/2) + 1")
    li32(A, "t5", S.pref_base, "half-prefix table")


def wots_unrank(A, P):
    """`wots_unrank` (178 words in the donor). Contract (donor `wotsUnrank_spec`):

    in:  a0 = l < 4, a1 = rank mod 2^64, a2 = rank / 2^64 with rank < N_HTX l; HT_PARAMS[l] +32, +40 (N); the
         table of group (l < 2 ? 0 : 1); sp 8-aligned with 96 bytes below it
    out: bytes unrankWots l rank at [DIGITS, DIGITS + htL l); a0 = step1Idx (first index of b, or 0)
    clobbers t0-t6, a0-a7; preserves ra, sp, s0-s11; writes [DIGITS, DIGITS + htL l) and [sp - 96, sp).

    sA by binary search over the stored half prefix (entries 0 .. nhalf); a rank r >= mitmPref nhalf is mapped to
    r' = N - 1 - r, searched, and mapped back (sA = V - sA', rem = mitmPref (sA'+1) - 1 - r'), by the symmetry
    mitmCnt sA = mitmCnt (V - sA). Then the three cases of `unrankMitm` with one 128/64 division each."""
    g0, g1 = P.g0, P.g1
    A.label("wots_unrank")
    A("addi", "sp", "sp", -64)
    for i, r in enumerate(("ra", "s0", "s1", "s2", "s3", "s4", "s5", "s6")):
        A("sd", r, 8 * i, "sp")
    A("slli", "t0", "a0", 7)
    li32(A, "t1", P.htp, "HT_PARAMS")
    A("add", "t0", "t0", "t1")
    A("ld", "a4", 32, "t0", note="N lo")
    A("ld", "a5", 40, "t0", note="N hi")
    li32(A, "s3", P.digits, "DIGITS")
    A("li", "t1", 2)
    A("bge", "a0", "t1", "wu_g1")
    _grp_consts_unrank(A, g0)
    A("j", "wu_sym")
    A.label("wu_g1")
    _grp_consts_unrank(A, g1)
    A.label("wu_sym")
    A("slli", "t3", "s6", 4)
    A("add", "t3", "t5", "t3")
    A("ld", "t4", 0, "t3")
    A("ld", "t6", 8, "t3", note="mitmPref nhalf")
    A("li", "a3", 0)
    A("bltu", "a2", "t6", "wu_bs")
    A("bne", "a2", "t6", "wu_mk_back")
    A("bltu", "a1", "t4", "wu_bs")
    A.label("wu_mk_back")
    A("li", "a3", 1)
    A("addi", "t0", "a4", -1)
    A("sltu", "t2", "t0", "a1")
    A("sub", "a1", "t0", "a1")
    A("sub", "a2", "a5", "a2")
    A("sub", "a2", "a2", "t2", note="r' = N - 1 - r")
    A.label("wu_bs")
    A("li", "t0", 0)
    A("addi", "t1", "s6", -1)
    A.label("wu_bs_loop")
    A("bge", "t0", "t1", "wu_bs_done")
    A("add", "t2", "t0", "t1")
    A("addi", "t2", "t2", 1)
    A("srli", "t2", "t2", 1)
    A("slli", "t3", "t2", 4)
    A("add", "t3", "t5", "t3")
    A("ld", "t4", 8, "t3")
    A("bltu", "a2", "t4", "wu_bs_hi")
    A("bne", "a2", "t4", "wu_bs_lo")
    A("ld", "t4", 0, "t3")
    A("bltu", "a1", "t4", "wu_bs_hi")
    A.label("wu_bs_lo")
    A("mv", "t0", "t2")
    A("j", "wu_bs_loop")
    A.label("wu_bs_hi")
    A("addi", "t1", "t2", -1)
    A("j", "wu_bs_loop")
    A.label("wu_bs_done")
    A("bnez", "a3", "wu_fix_back")
    A("slli", "t3", "t0", 4)
    A("add", "t3", "t5", "t3")
    A("ld", "t4", 0, "t3")
    A("ld", "t6", 8, "t3")
    A("sltu", "t2", "a1", "t4")
    A("sub", "a1", "a1", "t4")
    A("sub", "a2", "a2", "t6")
    A("sub", "a2", "a2", "t2")
    A("j", "wu_have_sa")
    A.label("wu_fix_back")
    A("addi", "t3", "t0", 1)
    A("slli", "t3", "t3", 4)
    A("add", "t3", "t5", "t3")
    A("ld", "t4", 0, "t3")
    A("ld", "t6", 8, "t3")
    A("sltiu", "t2", "t4", 1)
    A("addi", "t4", "t4", -1)
    A("sub", "t6", "t6", "t2")
    A("sltu", "t2", "t4", "a1")
    A("sub", "a1", "t4", "a1")
    A("sub", "a2", "t6", "a2")
    A("sub", "a2", "a2", "t2")
    A("sub", "t0", "s1", "t0", note="sA = V - sA'")
    A.label("wu_have_sa")
    A("sub", "t1", "s1", "t0", note="sB")
    A("mul", "t4", "s0", "s5")
    A("add", "t4", "t4", "s4", note="row H")
    A("slli", "t6", "t0", 3)
    A("add", "t6", "t4", "t6")
    A("ld", "t2", 0, "t6", note="dA0")
    A("slli", "t6", "t1", 3)
    A("add", "t6", "t4", "t6")
    A("ld", "a5", 0, "t6", note="dB0")
    A("sub", "t6", "t4", "s5")
    A("addi", "t3", "s2", -2)
    A("sub", "t3", "t1", "t3")
    A("slli", "t3", "t3", 3)
    A("add", "t6", "t6", "t3")
    A("ld", "t3", 0, "t6")
    A("mul", "t3", "t3", "s0")
    A("add", "t3", "t3", "a5", note="sumB")
    A("mul", "t5", "t2", "t3")
    A("mulhu", "t6", "t2", "t3", note="cnt0")
    A("mv", "a6", "t0")
    A("mv", "a7", "t1")
    A("mv", "s1", "a6")
    A("mv", "s6", "a7")
    A("mv", "a7", "a5")
    A("bltu", "a2", "t6", "wu_c0")
    A("bne", "a2", "t6", "wu_c1")
    A("bltu", "a1", "t5", "wu_c0")
    A.label("wu_c1")
    A("sltu", "t2", "a1", "t5")
    A("sub", "a1", "a1", "t5")
    A("sub", "a2", "a2", "t6")
    A("sub", "a2", "a2", "t2")
    A("mv", "a0", "a2")
    A("mv", "a2", "a7")
    A("jal", "ra", "divmod128_64")
    A("mv", "a4", "s4")
    A("mv", "a5", "s5")
    A("mv", "a6", "s2")
    A("mv", "a2", "a0")
    A("mv", "a7", "a1")
    A("mv", "t0", "a1")
    A("mv", "a1", "s1")
    A("mv", "s1", "t0")
    A("mv", "a0", "s0")
    A("mv", "a3", "s3")
    A("jal", "ra", "unrank_half1")
    A("mv", "a7", "a0")
    A("mv", "a0", "s0")
    A("mv", "a1", "s6")
    A("mv", "a2", "s1")
    A("add", "a3", "s3", "s0")
    A("jal", "ra", "unrank_half0")
    A("mv", "a0", "a7")
    A("j", "wu_ret")
    A.label("wu_c0")
    A("mv", "a0", "a2")
    A("mv", "a2", "t3")
    A("jal", "ra", "divmod128_64")
    A("mv", "a4", "s4")
    A("mv", "a5", "s5")
    A("mv", "a6", "s2")
    A("mv", "a2", "a0")
    A("mv", "t0", "a1")
    A("mv", "a1", "s1")
    A("mv", "s1", "t0")
    A("mv", "a0", "s0")
    A("mv", "a3", "s3")
    A("jal", "ra", "unrank_half0")
    A("mv", "a0", "s0")
    A("mv", "a1", "s6")
    A("add", "a3", "s3", "s0")
    A("bltu", "s1", "a7", "wu_c00")
    A("sub", "a2", "s1", "a7")
    A("jal", "ra", "unrank_half1")
    A("add", "a0", "a0", "s0")
    A("j", "wu_ret")
    A.label("wu_c00")
    A("mv", "a2", "s1")
    A("jal", "ra", "unrank_half0")
    A("li", "a0", 0)
    A.label("wu_ret")
    for i, r in enumerate(("ra", "s0", "s1", "s2", "s3", "s4", "s5", "s6")):
        A("ld", r, 8 * i, "sp")
    A("addi", "sp", "sp", 64)
    A("ret")


ROUTINES = ("check_hwots_carry", "wots_build_dp", "divmod128_64", "unrank_half0", "unrank_half1", "wots_unrank")
DONOR_WORDS = {"check_hwots_carry": 51, "wots_build_dp": 136, "divmod128_64": 15, "unrank_half0": 20,
               "unrank_half1": 36, "wots_unrank": 178}
# clobber sets (bit i = x_i) of the contracts, for the interpreter's register check
_X = lambda *r: sum(1 << rv.REG[x] for x in r)
CLOB = {
    "check_hwots_carry": _X("t0", "t1", "t2", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t3", "t4", "t5", "t6"),
    "wots_build_dp": _X("t0", "t1", "t2", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t3", "t4", "t5", "t6"),
    "divmod128_64": _X("t0", "t1", "t2", "a0", "a1"),
    "unrank_half0": _X("t0", "t1", "t2", "a0", "a1", "a2", "a3", "t3", "t6"),
    "unrank_half1": _X("t0", "t1", "t2", "a0", "a1", "a2", "a3", "t3", "t6"),
    "wots_unrank": _X("t0", "t1", "t2", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t3", "t4", "t5", "t6"),
}


def group(base, P, labels=None):
    """Assemble the six routines at `base` in the donor's order. Returns the `rv.Asm` (words, labels, lines)."""
    P.derive()
    A = rv.Asm(base, labels)
    check_hwots_carry(A, P)
    wots_build_dp(A, P)
    divmod128_64(A, P)
    unrank_half0(A, P)
    unrank_half1(A, P)
    wots_unrank(A, P)
    A.assemble()
    L = A.labels
    assert L["unrank_half1"] - L["unrank_half0"] == 80
    assert L["wots_unrank"] - L["divmod128_64"] == 284 and L["wots_unrank"] - L["unrank_half0"] == 224
    assert L["wots_unrank"] - L["unrank_half1"] == 144
    return A


def sizes(A):
    L = A.labels
    starts = [L[r] for r in ROUTINES] + [A.base + 4 * len(A.words)]
    return {r: (starts[i + 1] - starts[i]) // 4 for i, r in enumerate(ROUTINES)}
