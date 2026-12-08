"""Carry1 stage 2: the changed sign and verify flows on the 2,881-byte leader (#418), as `rv.py` source.

Derived from the leader's code (the organizer's repository, Apache License 2.0). Layout: `LAYOUT.md`. Each new
routine below is appended after the leader's code together with the decoder group of `fragments.py`; the leader's
words are changed only at the places listed in `SIGN_PATCHES` and `VERIFY_PATCHES` (index, the leader's word, the
new instruction). Every patched leader word is checked against its expected old value by `build.py`.

Names starting with `L_` are the leader's labels (Images.lean / AutoLayout.lean), resolved by `build.py`.

RAM added (all inside [0x2e00, 0x3000), unused by the leader: between HT_PARAMS and NARR):
  TG    0x2e00  signer: for the two top halves j = 0, 1, five dwords (d0, d1, d2, d3, sq) of node TBL(8, j)
  TGT   0x2e60  signer: the four target digits of the current position (TG[1 - b], b = top leaf index >= 256)
  NSBUF 0x2e80  signer: node_split output for pack_sig's digit of wire node 179
  DIGV  0x2ec0  verifier: the digit read from each layer's digest, d0..d3
plus the decoder group's tables (fragments.LEADER) and HT_PARAMS[l] +32, +40, +48, +56, +112 (rewritten by cinit).
"""
import fragments as F

TG, TGT, NSBUF, DIGV = 0x2E00, 0x2E60, 0x2E80, 0x2EC0
NARR, HIDIG, HTP = 0x3000, 0x4900, 0x2C00
NARR179 = NARR + 32 * 179           # 0x4660
TOP_AUTH0 = 139 + 32                 # 171 = 139 + htAuthBase 3: layer 3's first authentication node (level 0)
T01, T23, K = 58099, 54666, 474
NOP = ("addi", "zero", "zero", 0)


def li64(A, rd, v):
    """64-bit constant into rd (lui/addi when it is a sign-extended 32-bit value, else recursively + slli + addi)."""
    v &= (1 << 64) - 1
    sv = v - (1 << 64) if v >> 63 else v
    lo = ((sv & 0xFFF) ^ 0x800) - 0x800
    if -(1 << 31) <= sv - lo < (1 << 31):
        hi = (sv - lo) >> 12
        if hi:
            A("lui", rd, hi & 0xFFFFF)
            if lo:
                A("addi", rd, rd, lo)
        else:
            A("li", rd, lo)
        return
    rest, sh = (sv - lo) >> 12, 12
    while rest & 1 == 0:
        rest >>= 1
        sh += 1
    li64(A, rd, rest)
    A("slli", rd, rd, sh)
    if lo:
        A("addi", rd, rd, lo)


# ------------------------------------------------------------------------------------------------- both images --
def cinit(A, P):
    """`cinit` (replaces `jal bgs_build_dp` at word 1 of sign and verify): calls the leader's `bgs_build_dp`, writes
    the decoder group's fields of HT_PARAMS[l] for l = 0..3 (+32 N lo, +40 N hi, +48 D = N_hi >> 8, +56 K*T,
    +112 T; `fragments.rank_fields`), then `wots_build_dp(0)`, `wots_build_dp(1)` on the zero regions.
    Clobbers t0-t6, a0-a7; preserves s0-s11, sp; 16 bytes of stack (and the callees')."""
    A.label("cinit")
    A("addi", "sp", "sp", -16)
    A("sd", "ra", 0, "sp")
    A("jal", "ra", "L_bgs_build_dp")
    F.li32(A, "t0", P.htp)
    for g, l0 in ((0, 0), (1, 2)):
        f = F.rank_fields(l0)
        li64(A, "t1", f["N_lo"])
        for l in (l0, l0 + 1):
            A("sd", "t1", 128 * l + 32, "t0")
        li64(A, "t1", f["N_hi"])
        A("srli", "t2", "t1", 8)
        for l in (l0, l0 + 1):
            A("sd", "t1", 128 * l + 40, "t0")
            A("sd", "t2", 128 * l + 48, "t0")
        F.li32(A, "t1", f["T"])
        A("li", "t2", K)
        A("mul", "t2", "t2", "t1")
        for l in (l0, l0 + 1):
            A("sd", "t1", 128 * l + 112, "t0")
            A("sd", "t2", 128 * l + 56, "t0")
    A("li", "a0", 0)
    A("jal", "ra", "wots_build_dp")
    A("li", "a0", 1)
    A("jal", "ra", "wots_build_dp")
    A("ld", "ra", 0, "sp")
    A("addi", "sp", "sp", 16)
    A("ret")


def ctr_radix(A, P):
    """`ctr_radix` (replaces `lui a0, 98` of the counter radix 402,717 in pack_sig's and unpack_sig's counter
    loops; the next word, `addi a0, a0, 1309`, becomes a nop): a0 = HT_PARAMS[s1] + 64 = htMaxCtr s1 (the loops'
    layer index is s1). Clobbers t0 only."""
    A.label("ctr_radix")
    A("slli", "a0", "s1", 7)
    A("lui", "t0", 3)
    A("add", "a0", "a0", "t0")
    A("ld", "a0", P.htp + 64 - 0x3000, "a0")
    A("ret")


# ------------------------------------------------------------------------------------------------------- sign --
def node_split(A, P):
    """`node_split`: in a4 = lo0, a5 = lo1 of a node x < 2^128, a2 = out. Writes out[l] = d_l (l = 0..3) and
    out[4] = sq where q = x >> 58 = d0 + T0 (d1 + T1 (d2 + T2 (d3 + T3 sq))), T = (58099, 58099, 54666, 54666)
    (for x < 69 * 2^121: sq < 64). Clobbers t0, t1, t2, a0, a1, a2 (= T0), a3 (= out); 16 bytes of stack; calls
    divmod128_64 (q >> 64 < 2^6 < T0 < 2^63)."""
    A.label("node_split")
    A("addi", "sp", "sp", -16)
    A("sd", "ra", 0, "sp")
    A("mv", "a3", "a2")
    A("srli", "a1", "a4", 58)
    A("slli", "t0", "a5", 6)
    A("or", "a1", "a1", "t0", note="q lo")
    A("srli", "a0", "a5", 58, note="q hi")
    F.li32(A, "a2", T01)
    A("jal", "ra", "divmod128_64")
    A("sd", "a1", 0, "a3", note="d0")
    A("remu", "t1", "a0", "a2")
    A("sd", "t1", 8, "a3", note="d1")
    A("divu", "a0", "a0", "a2")
    F.li32(A, "t0", T23)
    A("remu", "t1", "a0", "t0")
    A("sd", "t1", 16, "a3", note="d2")
    A("divu", "a0", "a0", "t0")
    A("remu", "t1", "a0", "t0")
    A("sd", "t1", 24, "a3", note="d3")
    A("divu", "a0", "a0", "t0")
    A("sd", "a0", 32, "a3", note="sq")
    A("ld", "ra", 0, "sp")
    A("addi", "sp", "sp", 16)
    A("ret")


def tsetup(A, P):
    """`tsetup` (replaces `jal ttab` at sign word 30): calls the leader's `ttab` (the two top halves into TBL), then
    `node_split` of TBL(8, 0) = TBL + 64 into TG and of TBL(8, 1) = TBL + 96 into TG + 40. Preserves s0-s11 as
    `ttab` leaves them (s0, s1 = R, s5 = 0); clobbers t0-t2, a0-a5; 16 bytes of stack."""
    A.label("tsetup")
    A("addi", "sp", "sp", -16)
    A("sd", "ra", 0, "sp")
    A("jal", "ra", "L_ttab")
    for j in (0, 1):
        A("lui", "t0", 0x20)
        A("ld", "a4", 64 + 32 * j, "t0")
        A("ld", "a5", 72 + 32 * j, "t0")
        F.li32(A, "a2", TG + 40 * j)
        A("jal", "ra", "node_split")
    A("ld", "ra", 0, "sp")
    A("addi", "sp", "sp", 16)
    A("ret")


def htsel(A, P):
    """`htsel` (replaces `li gp, 0` at sign word 227, the entry of the HT phase; tp = pos < 2^37): gp = 0 and
    TGT[l] = TG[1 - b][l] for l = 0..3 with b = tp >> 36 (the top leaf index is >= 256): the targets are the digits
    of the root child opposite to the target leaf, the node the signature sends as auth[3][8]. Clobbers t0-t2."""
    A.label("htsel")
    A("li", "gp", 0)
    A("srli", "t0", "tp", 36)
    A("xori", "t0", "t0", 1)
    A("slli", "t1", "t0", 5)
    A("slli", "t0", "t0", 3)
    A("add", "t0", "t0", "t1", note="40 (1 - b)")
    A("lui", "t1", 3)
    A("add", "t0", "t0", "t1")
    for l in range(4):
        A("ld", "t2", TG - 0x3000 + 8 * l, "t0")
        A("sd", "t2", TGT - 0x3000 + 8 * l, "t1")
    A("ret")


def sdec(A, P):
    """`sdec` (replaces `jal decode_wots` at sign word 278, the signer's counter loop): a0 = l = gp, HOUT = the layer
    digest. a0 = 1 iff check_hwots_carry accepts AND its digit equals TGT[l] (the target decoder); then wots_unrank
    writes the word at DIGITS and a1 = step1Idx. Else a0 = 0. Preserves s0-s11, gp, tp; clobbers t0-t6, a0-a7;
    16 + 96 bytes of stack."""
    A.label("sdec")
    A("addi", "sp", "sp", -16)
    A("sd", "ra", 0, "sp")
    A("jal", "ra", "check_hwots_carry")
    A("beqz", "a0", "sdec_ret")
    A("slli", "t0", "gp", 3)
    A("lui", "t1", 3)
    A("add", "t0", "t0", "t1")
    A("ld", "t1", TGT - 0x3000, "t0", note="TGT[l]")
    A("li", "a0", 0)
    A("bne", "a2", "t1", "sdec_ret")
    A("mv", "a2", "a3")
    A("mv", "a0", "gp")
    A("jal", "ra", "wots_unrank")
    A("mv", "a1", "a0")
    A("li", "a0", 1)
    A.label("sdec_ret")
    A("ld", "ra", 0, "sp")
    A("addi", "sp", "sp", 16)
    A("ret")


def hdig(A, P):
    """`hdig` (replaces `jal muladd_limbs` in pack_sig's Horner loop over wire nodes 179..0, sign word 1383): for
    s1 = 179 the digit is sq = node_split(NARR[179])[4] instead of x >> 121 (the radix in a0 is 69 as before; it
    multiplies the zero accumulator: node 179's digit is the most significant); other nodes go straight to
    muladd_limbs. a4, a5 = NARR[179] from the loop's read_sig_node. Clobbers t0-t3, a2, a3, a7."""
    A.label("hdig")
    A("li", "t0", 179)
    A("bne", "s1", "t0", "L_muladd_limbs")
    A("mv", "a7", "ra")
    F.li32(A, "a2", NSBUF)
    A("jal", "ra", "node_split")
    A("li", "a0", 69)
    A("ld", "a1", 32, "a3", note="sq")
    A("mv", "ra", "a7")
    A("j", "L_muladd_limbs")


def gcpk2(A, P):
    """`gcpk2` (replaces the gate-carry stub gcpk; pack_sig word 1436 jumps here after the raw walk of nodes
    0..178, s2 = the stream position): wire node 179 = the 42 bits (NARR[179] >> 16) mod 2^42 (node bits 16..57);
    then back to pack_sig word 1437 with t0 = WBUF. The pad bit after it stays zero (WBUF was zeroed)."""
    A.label("gcpk2")
    A("li", "a0", 179)
    A("jal", "ra", "L_read_sig_node")
    A("mv", "a0", "s2")
    A("li", "a1", 42)
    A("srli", "a2", "a4", 16)
    A("jal", "ra", "L_put_bits")
    A("lui", "t0", 5)
    A("j", "L_pack_sig_1437")


# ----------------------------------------------------------------------------------------------------- verify --
def vdec(A, P):
    """`vdec` (replaces `jal decode_wots` at verify word 316; the next word's retry branch now goes to ver_fail):
    a0 = l = gp, HOUT = the layer digest made with the transmitted counter. One probe: a0 = 1 iff
    check_hwots_carry accepts; then DIGV[l] = its digit (any digit is accepted and recorded), wots_unrank writes
    the word at DIGITS and a1 = step1Idx. Preserves s0-s11, gp, tp; clobbers t0-t6, a0-a7."""
    A.label("vdec")
    A("addi", "sp", "sp", -16)
    A("sd", "ra", 0, "sp")
    A("jal", "ra", "check_hwots_carry")
    A("beqz", "a0", "vdec_ret")
    A("slli", "t0", "gp", 3)
    A("lui", "t1", 3)
    A("add", "t0", "t0", "t1")
    A("sd", "a2", DIGV - 0x3000, "t0", note="DIGV[l] = digit")
    A("mv", "a2", "a3")
    A("mv", "a0", "gp")
    A("jal", "ra", "wots_unrank")
    A("mv", "a1", "a0")
    A("li", "a0", 1)
    A.label("vdec_ret")
    A("ld", "ra", 0, "sp")
    A("addi", "sp", "sp", 16)
    A("ret")


def rsn179(A, P):
    """`rsn179` (replaces `jal read_sig_node` in ht_ver_tree's auth loop, verify word 939): read_sig_node, except
    that on the read of wire node 171 (layer 3's first authentication node, level 0: read exactly once, right after
    the layer-3 leaf hash and before any climb hash) wire node 179 (auth[3][8], read at level 8) is first completed:
    q = d0 + T0 (d1 + T1 (d2 + T2 (d3 + T3 sq))) from DIGV and sq = HIDIG[178]; q >= 69 * 2^63 jumps to ver_fail
    (no climb hash issued, as in the ideal `verifyHtLoop`); else NARR[179].lo0 |= (q mod 64) << 58 and
    NARR[179].lo1 = q >> 6 (lo0 already holds gate16 | r << 16); then node 171 is read as read_sig_node would.
    (Stage 2 triggered on node 179 itself, at level 8, after eight climb hashes.) Clobbers t0, t1, a1, a2, a3, a7
    (dead in the auth loop) besides read_sig_node's t0, t1, a4-a6."""
    A.label("rsn179")
    A("li", "t0", TOP_AUTH0)
    A("bne", "a0", "t0", "L_read_sig_node")
    A("lui", "t0", 3)
    A("lui", "t1", 5)
    A("lbu", "a2", HIDIG + 178 - 0x5000, "t1", note="sq")
    F.li32(A, "t1", T23)
    for l in (3, 2):
        A("ld", "a3", DIGV - 0x3000 + 8 * l, "t0")
        A("mul", "a2", "a2", "t1")
        A("add", "a2", "a2", "a3")
    F.li32(A, "t1", T01)
    A("ld", "a3", DIGV - 0x3000 + 8, "t0")
    A("mul", "a2", "a2", "t1")
    A("add", "a2", "a2", "a3")
    A("ld", "a3", DIGV - 0x3000, "t0")
    A("mul", "a1", "a2", "t1")
    A("mulhu", "a7", "a2", "t1")
    A("add", "a1", "a1", "a3")
    A("sltu", "a3", "a1", "a3")
    A("add", "a7", "a7", "a3", note="q = (a7, a1)")
    A("slli", "t1", "a7", 1)
    A("srli", "a3", "a1", 63)
    A("or", "t1", "t1", "a3", note="q >> 63")
    A("li", "a3", 69)
    A("bgeu", "t1", "a3", "L_ver_fail")
    A("lui", "t0", 4)
    A("ld", "t1", NARR179 - 0x4000, "t0")
    A("slli", "a3", "a1", 58)
    A("or", "t1", "t1", "a3")
    A("sd", "t1", NARR179 - 0x4000, "t0")
    A("srli", "a3", "a1", 6)
    A("slli", "a7", "a7", 58)
    A("or", "a3", "a3", "a7")
    A("sd", "a3", NARR179 + 8 - 0x4000, "t0")
    A("li", "a0", TOP_AUTH0)
    A("j", "L_read_sig_node")


def vf179n(A, P):
    """`vf179n` (replaces the gate-carry stub vf179; unpack_sig word 1159 jumps here after the raw walk of nodes
    0..178, s1 = 179, s2 = the stream position): NARR[179] = (the 42 raw bits) << 16 (lo1 = hi = 0); then the pad
    bit after it must be zero (else us_fail, a0 = 1); a0 = 0 and back through us_ret. sq stays in HIDIG[178]."""
    A.label("vf179n")
    A("mv", "a0", "s2")
    A("li", "a1", 42)
    A("jal", "ra", "L_get_bits")
    A("slli", "a4", "a2", 16)
    A("li", "a5", 0)
    A("li", "a6", 0)
    A("mv", "a0", "s1")
    A("jal", "ra", "L_write_sig_node")
    A("addi", "a0", "s2", 42)
    A("li", "a1", 1)
    A("jal", "ra", "L_get_bits")
    A("bnez", "a2", "L_us_fail", note="the pad bit")
    A("li", "a0", 0)
    A("j", "L_us_ret")


SIGN_STUBS = (cinit, ctr_radix, node_split, tsetup, htsel, sdec, hdig, gcpk2)
VERIFY_STUBS = (cinit, ctr_radix, vdec, rsn179, vf179n)

# (leader word index, leader word, new instruction, why). Branch and jump targets are labels.
SIGN_PATCHES = [
    (1, 0x7FC000EF, ("jal", "ra", "cinit"), "_start: bgs_build_dp -> cinit (+ rank fields, both WOTS DP tables)"),
    (30, 0x0A1010EF, ("jal", "ra", "tsetup"), "_start: ttab -> tsetup (+ the digits of both top halves)"),
    (227, 0x00000193, ("jal", "ra", "htsel"), "HT entry: li gp, 0 -> htsel (+ this position's targets)"),
    (278, 0x634000EF, ("jal", "ra", "sdec"), "counter loop: decode_wots -> sdec (target decoder)"),
    (290, 0x02647433, NOP, "remu s0, s0, 402717 -> nop: the counter is stored in full"),
    (1326, 0x02500393, ("li", "t2", 38), "muladd_limbs: 37 -> 38 limbs"),
    (1383, 0xF15FF0EF, ("jal", "ra", "hdig"), "pack_sig Horner: node 179's digit is sq"),
    (1387, 0x00062537, ("jal", "ra", "ctr_radix"), "pack_sig counters: radix htMaxCtr l (was 402,717)"),
    (1388, 0x51D50513, NOP, "the radix constant's addi -> nop"),
    (1399, 0x02400393, ("li", "t2", 37), "LIMBS -> WBUF: 37 + 1 = 38 limbs"),
    (1409, 0x49F00913, ("li", "s2", 1189), "raw stream starts at bit 1,189 (was 1,183)"),
    (1436, 0x2780006F, ("j", "gcpk2"), "node 179: 42 raw bits (gcpk2 replaces gcpk)"),
    (1439, 0xB4138393, ("addi", "t2", "t2", -1222), "output 2,874 bytes (was 2,881)"),
]
VERIFY_PATCHES = [
    (1, 0x0B1000EF, ("jal", "ra", "cinit"), "_start: bgs_build_dp -> cinit"),
    (316, 0x650000EF, ("jal", "ra", "vdec"), "HT loop: decode_wots -> vdec (one probe, digit recorded)"),
    (317, 0x04050E63, ("beqz", "a0", "L_ver_fail"), "a failed probe rejects (was: retry with the next candidate)"),
    (939, 0xEADFF0EF, ("jal", "ra", "rsn179"), "ht_ver_tree auth loop: read_sig_node -> rsn179 (the splice, on node 171)"),
    (1025, 0x89028293, ("addi", "t0", "t0", -1900), "divmod_limbs: top limb at 0x4894 (38 limbs)"),
    (1027, 0x02500393, ("li", "t2", 38), "divmod_limbs: 38 limbs"),
    (1049, 0x02400393, ("li", "t2", 37), "SIG -> LIMBS: 37 whole words"),
    (1056, 0x48000513, ("li", "a0", 1184), "limb 37 = get_bits(1184, 5)"),
    (1057, 0x01F00593, ("li", "a1", 5), "limb 37 is 5 bits"),
    (1060, 0x89030313, ("addi", "t1", "t1", -1900), "limb 37 at 0x4894"),
    (1063, 0x00062537, ("jal", "ra", "ctr_radix"), "counters: radix htMaxCtr l (was 402,717)"),
    (1064, 0x51D50513, NOP, "the radix constant's addi -> nop"),
    (1107, 0x04500513, ("li", "a0", 64), "the last digit (node 179's, sq) has radix 64 (was 69)"),
    (1113, 0x02500313, ("li", "t1", 38), "final-quotient zero check over 38 limbs"),
    (1122, 0x49F00913, ("li", "s2", 1189), "raw stream starts at bit 1,189"),
    (1159, 0x0680006F, ("j", "vf179n"), "node 179: 42 raw bits + the pad check (vf179n replaces vf179)"),
]
