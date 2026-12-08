"""The four hand-written Tail7 fragments (sources) and the three images built from the parent's words.

Tail8 port (2026-12-05): the parent is master #403 (`8de4a048`, S = 2,887). Against the first version: the agreed
field is node bits 88..95 (`lo1` bits 24..31, 8 bits), the cap is 28,672 = 0x7000, the Merkle radix of
`merkleNodeOf` is 130 (the parent's change, was 132), and `hout_red` moved to the end of the parent's images
(verify 0x2994, was 0x2288). Every other address the fragments use is the parent's unchanged value; build.py
re-derives each one from the parent's labels and code and asserts it.

Frames (all `wireH`, one 64-byte block, tag 0, kind 2 = H_HT, layer 3, hiMask 0 unless stated):
  word0 = packHdr0 0 2 3 nodeIdx heightField 0 hiMask = 0x3200 | nodeIdx<<16 | heightField<<28 | hiMask<<40
  word1 = tree (or the counter c), words 2..5 = left.lo0, left.lo1, right.lo0, right.lo1, words 6, 7 = 0.
Top-tree cache slot (h, idx) at 0x80000 + 32 * (2^(9-h) + idx), dwords lo0, lo1, hi.
"""
import rv

# ---- parent addresses (#403 Images.lean, SG_/VR_ labels; checked by build.find_call_sites) ---------
SG_HT_BUILD_TREE = 0x26EC
SG_POST_L3 = 0x10B4        # continuation after sign word 44
SG_SIGN_FAIL = 0x1180
SG_WORD44 = 44             # 0x10b0: jal ra, ht_build_tree (0x63c010ef), the single layer-3 cache build
VR_HT_VER_TREE = 0x22FC
VR_HOUT_RED = 0x2994       # #403 moved hout_red to the end of the verify image (was 0x2288 on #375)
VR_READ_SIG_NODE = 0x22E0
VR_POST_TREE = 0x1584      # continuation after verify word 352
VR_WORD352 = 352           # 0x1580: jal ra, ht_ver_tree (0x57d000ef), the single call

MERKLE_RADIX_HI = 130      # merkleNodeOf: hi = ans[128..191] % 130 (#403; was 132 on #375)
SEARCH_CAP = 28672         # 0x7000 = lui 7
F7_SHIFT, F7_MASK = 24, 255  # f7 = node bits 88..95 = lo1 bits 24..31

HDR_F1 = 0x50073200        # packHdr0 0 2 3 7 5 0 0  (handle, node 7, height field 5)
HDR_F2 = 0x60033200        # packHdr0 0 2 3 3 6 0 0  (node 3, height field 6)
HDR_F3 = 0x70013200        # packHdr0 0 2 3 1 7 0 0  (right root child, node 1, height field 7)
HDR_ROOT = 0x80003200      # packHdr0 0 2 3 0 8 0 0  (root, node 0, height field 8)


def match_search(base):
    """match_search: issues exactly the queries of `matchLoop kl kr s6 s7 xL 28672 0`.

    in : ra = return address; the L3 cache at 0x80000 (slots (5,14), (5,15), (6,6), (7,2), (8,0) read).
    out: a0 = 0 and slots (6,7) <- merkleNodeOf a, (7,3) <- merkleNodeOf b, (8,1) <- merkleNodeOf y
         (lo0/lo1 dwords only; the hi dwords stay 0) when bits 24..31 of lo1 agree with (8,0);
         a0 = 1 after 28,672 failed trials, cache unchanged.
    clobbers: t0-t6, a0-a7; memory [0x1000, 0x10c0) (three frame buffers B1 B2 B3), [0x1200, 0x1220) (HOUT),
         and on success the six dwords above. Preserves sp, ra, gp, tp, s0-s11. Uses no stack.
    position independent: no AUIPC, no JAL, one JALR (the final `ret`, twice), branches are pc-relative.
    """
    A = rv.Asm(base)
    A("lui", "t1", 0x80, note="t1 = 0x80000, L3 cache")
    A("lui", "a7", 1, note="a7 = 0x1000 = B1 (F1); B2 = a7+64 (F2); B3 = a7+128 (F3)")
    A("ld", "t2", 0x3C0, "t1", note="kl.lo0, slot (5,14)")
    A("sd", "t2", 16, "a7", note="B1.w2")
    A("ld", "t2", 0x3C8, "t1", note="kl.lo1")
    A("sd", "t2", 24, "a7", note="B1.w3")
    A("ld", "t2", 0x3E0, "t1", note="kr.lo0, slot (5,15)")
    A("sd", "t2", 32, "a7", note="B1.w4")
    A("ld", "t2", 0x3E8, "t1", note="kr.lo1")
    A("sd", "t2", 40, "a7", note="B1.w5")
    A("ld", "t2", 0x1C0, "t1", note="s6.lo0, slot (6,6)")
    A("sd", "t2", 80, "a7", note="B2.w2")
    A("ld", "t2", 0x1C8, "t1", note="s6.lo1")
    A("sd", "t2", 88, "a7", note="B2.w3")
    A("ld", "t2", 0xC0, "t1", note="s7.lo0, slot (7,2)")
    A("sd", "t2", 144, "a7", note="B3.w2")
    A("ld", "t2", 0xC8, "t1", note="s7.lo1")
    A("sd", "t2", 152, "a7", note="B3.w3")
    A("ld", "a6", 0x48, "t1", note="a6 = xL.lo1, slot (8,0)")
    A("sd", "zero", 48, "a7", note="B1.w6 = 0")
    A("sd", "zero", 56, "a7", note="B1.w7 = 0")
    A("sd", "zero", 72, "a7", note="B2.w1 = 0 (tree)")
    A("sd", "zero", 112, "a7", note="B2.w6 = 0")
    A("sd", "zero", 120, "a7", note="B2.w7 = 0")
    A("sd", "zero", 136, "a7", note="B3.w1 = 0 (tree)")
    A("sd", "zero", 176, "a7", note="B3.w6 = 0")
    A("sd", "zero", 184, "a7", note="B3.w7 = 0")
    A("lui", "t2", HDR_F1 >> 12, note="0x50073000")
    A("addi", "t2", "t2", HDR_F1 & 0xFFF, note="t2 = 0x50073200 = packHdr0 0 2 3 7 5 0 0")
    A("sd", "t2", 0, "a7", note="B1.w0")
    A("lui", "t2", HDR_F2 >> 12, note="0x60033000")
    A("addi", "t2", "t2", HDR_F2 & 0xFFF, note="t2 = 0x60033200 = packHdr0 0 2 3 3 6 0 0")
    A("sd", "t2", 64, "a7", note="B2.w0")
    A("lui", "t2", HDR_F3 >> 12, note="0x70013000")
    A("addi", "t2", "t2", HDR_F3 & 0xFFF, note="t2 = 0x70013200 = packHdr0 0 2 3 1 7 0 0")
    A("sd", "t2", 128, "a7", note="B3.w0")
    A("li", "a3", 0, note="a3 = c = 0")
    A("lui", "a4", SEARCH_CAP >> 12, note="a4 = 0x7000 = 28672 = SEARCH_CAP")
    A("li", "a5", MERKLE_RADIX_HI, note="a5 = 130 (Merkle radix)")
    A("li", "t0", 0, note="t0 = 0: HASH")
    A("li", "a1", 64, note="a1 = 64 bytes")
    A("addi", "a2", "a7", 0x200, note="a2 = 0x1200 = HOUT")
    A.label("ms_loop")
    A("sd", "a3", 8, "a7", note="B1.w1 = c")
    A("mv", "a0", "a7", note="a0 = B1")
    A("ecall", note="HOUT = a = H(wireH 3 c 7 5 kl kr)")
    A("ld", "t1", 0, "a2", note="t1 = a.w0 = p.lo0")
    A("ld", "t2", 8, "a2", note="a.w1")
    A("ld", "t5", 16, "a2", note="a.w2")
    A("remu", "t5", "t5", "a5", note="a.w2 % 130")
    A("slli", "t2", "t2", 8, note="")
    A("srli", "t2", "t2", 8, note="a.w1 bits 0..55")
    A("slli", "t5", "t5", 56)
    A("or", "t2", "t2", "t5", note="t2 = p.lo1 (p = merkleNodeOf a)")
    A("sd", "t1", 96, "a7", note="B2.w4 = p.lo0")
    A("sd", "t2", 104, "a7", note="B2.w5 = p.lo1")
    A("addi", "a0", "a7", 64, note="a0 = B2")
    A("ecall", note="HOUT = b = H(wireH 3 0 3 6 s6 p)")
    A("ld", "t3", 0, "a2", note="t3 = b.w0 = q.lo0")
    A("ld", "t4", 8, "a2", note="b.w1")
    A("ld", "t5", 16, "a2", note="b.w2")
    A("remu", "t5", "t5", "a5")
    A("slli", "t4", "t4", 8)
    A("srli", "t4", "t4", 8)
    A("slli", "t5", "t5", 56)
    A("or", "t4", "t4", "t5", note="t4 = q.lo1 (q = merkleNodeOf b)")
    A("sd", "t3", 160, "a7", note="B3.w4 = q.lo0")
    A("sd", "t4", 168, "a7", note="B3.w5 = q.lo1")
    A("addi", "a0", "a7", 128, note="a0 = B3")
    A("ecall", note="HOUT = y = H(wireH 3 0 1 7 s7 q)")
    A("ld", "t5", 8, "a2", note="t5 = y.w1 (bits 0..55 = xR.lo1 bits 0..55)")
    A("xor", "t6", "t5", "a6", note="against xL.lo1")
    A("srli", "t6", "t6", F7_SHIFT)
    A("andi", "t6", "t6", F7_MASK, note="t6 = f7 xR xor f7 xL (node bits 88..95 = lo1 bits 24..31)")
    A("beqz", "t6", "ms_found")
    A("addi", "a3", "a3", 1, note="c = c + 1")
    A("bltu", "a3", "a4", "ms_loop", note="c < 28672")
    A("li", "a0", 1, note="a0 = 1: cap reached")
    A("ret")
    A.label("ms_found")
    A("ld", "t6", 16, "a2", note="y.w2")
    A("remu", "t6", "t6", "a5")
    A("slli", "t5", "t5", 8)
    A("srli", "t5", "t5", 8)
    A("slli", "t6", "t6", 56)
    A("or", "t5", "t5", "t6", note="t5 = xR.lo1 (xR = merkleNodeOf y)")
    A("ld", "t6", 0, "a2", note="t6 = y.w0 = xR.lo0")
    A("lui", "a0", 0x80, note="a0 = 0x80000")
    A("sd", "t1", 0x1E0, "a0", note="slot (6,7).lo0 = p.lo0")
    A("sd", "t2", 0x1E8, "a0", note="slot (6,7).lo1 = p.lo1")
    A("sd", "t3", 0xE0, "a0", note="slot (7,3).lo0 = q.lo0")
    A("sd", "t4", 0xE8, "a0", note="slot (7,3).lo1 = q.lo1")
    A("sd", "t6", 0x60, "a0", note="slot (8,1).lo0 = xR.lo0")
    A("sd", "t5", 0x68, "a0", note="slot (8,1).lo1 = xR.lo1")
    A("li", "a0", 0, note="a0 = 0: found")
    A("ret")
    A.assemble()
    return A


def sign_tramp(base, ms_base):
    """W, the signer's trampoline, entered by `jal ra, W` at sign word 44 (0x10b0, unchanged on #403).

    in : the registers of the parent at 0x10b0 (the build's arguments s1=3, s2=0, s3=9, s4=-1, s10=22,
         s11=42, s0 = ab, x21 = 0), ra = 0x10b4 (not used).
    out: on success, pc = 0x10b4 with the cache built and searched; on a cap miss, pc = sign_fail (0x1180),
         a0 = 1. Clobbers what ht_build_tree and match_search clobber, and ra.
    """
    A = rv.Asm(base)
    A("jal", "ra", SG_HT_BUILD_TREE, note="call ht_build_tree (the parent's single cache build)")
    A("jal", "ra", ms_base, note="call match_search")
    A("bnez", "a0", "w_fail", note="a0 = 1: cap reached")
    A("jal", "zero", SG_POST_L3, note="j 0x10b4 (postL3, the original continuation)")
    A.label("w_fail")
    A("jal", "zero", SG_SIGN_FAIL, note="j sign_fail (0x1180: li t0,1; li a0,1; ecall)")
    A.assemble()
    return A


def verify_tail(base):
    """VW, the verifier's tail, entered by `jal ra, VW` at verify word 352 (0x1580, unchanged on #403), ra = 0x1584.

    in : the registers of the parent at 0x1580 (gp = layer, s0 = ab, s1 = layer, s2 = tree, s3 = height,
         s4 = leaf, s5 = ob, s8 = L, s9 = w-1).
    layers 0..2 (gp != 3): tail call ht_ver_tree with ra = 0x1584 untouched, so the routine returns to 0x1584.
    layer 3: s3 = height - 1 = 8; call ht_ver_tree (climbs 8 levels, HOUT = raw answer `cur` of the on-path
         root child); reduce it with hout_red; read auth[8] = NARR[ab + 8]; copy bits 88..95 (lo1 bits
         24..31) of merkleNodeOf cur into it (copy7); order the two children by bit 8 of the leaf; hash
         wireH 3 tree 0 8 left right into HOUT; jump to 0x1584.
    clobbers: t0-t6, a0-a7, ra, s3 (8 on the top layer); HBUF [0x1000, 0x1040), HOUT, and what ht_ver_tree,
         hout_red, read_sig_node clobber.
    """
    A = rv.Asm(base)
    A("li", "t0", 3)
    A("beq", "gp", "t0", "vw_top", note="layer 3?")
    A("jal", "zero", VR_HT_VER_TREE, note="layers 0..2: tail call ht_ver_tree (returns to 0x1584)")
    A.label("vw_top")
    A("addi", "s3", "s3", -1, note="height 9 -> 8")
    A("jal", "ra", VR_HT_VER_TREE, note="call ht_ver_tree: HOUT = cur (raw answer of the on-path root child)")
    A("li", "a0", 56)
    A("jal", "ra", VR_HOUT_RED, note="a4,a5,a6 = lo0,lo1,hi of merkleNodeOf cur")
    A("mv", "t3", "a4", note="t3 = cur.lo0")
    A("mv", "t4", "a5", note="t4 = cur.lo1")
    A("mv", "t5", "a6", note="t5 = cur.hi")
    A("addi", "a0", "s0", 8)
    A("jal", "ra", VR_READ_SIG_NODE, note="a4,a5,a6 = auth[8] = NARR[ab+8]")
    A("li", "t1", F7_MASK)
    A("slli", "t1", "t1", F7_SHIFT, note="t1 = mask of lo1 bits 24..31 (node bits 88..95)")
    A("and", "t2", "t4", "t1", note="cur bits")
    A("xori", "t1", "t1", -1, note="not mask")
    A("and", "a5", "a5", "t1")
    A("or", "a5", "a5", "t2", note="a5 = sib.lo1 with bits 24..31 of cur.lo1 (copy7)")
    A("lui", "t1", 1, note="t1 = HBUF 0x1000")
    A("srli", "t0", "s4", 8, note="idx = leaf >> 8")
    A("andi", "t0", "t0", 1, note="idx % 2")
    A("bnez", "t0", "vw_cur_right")
    A("sd", "t3", 16, "t1", note="left = cur")
    A("sd", "t4", 24, "t1")
    A("sd", "a4", 32, "t1", note="right = sib")
    A("sd", "a5", 40, "t1")
    A("slli", "t2", "a6", 1)
    A("or", "t5", "t5", "t2", note="hiMask = cur.hi | sib.hi << 1")
    A("j", "vw_hdr")
    A.label("vw_cur_right")
    A("sd", "a4", 16, "t1", note="left = sib")
    A("sd", "a5", 24, "t1")
    A("sd", "t3", 32, "t1", note="right = cur")
    A("sd", "t4", 40, "t1")
    A("slli", "t5", "t5", 1)
    A("or", "t5", "a6", "t5", note="hiMask = sib.hi | cur.hi << 1")
    A.label("vw_hdr")
    A("lui", "t0", 0x40002, note="0x40002000")
    A("addi", "t0", "t0", -1792, note="0x40001900")
    A("slli", "t0", "t0", 1, note="t0 = 0x80003200 = packHdr0 0 2 3 0 8 0 0 (node idx = leaf >> 9 = 0)")
    A("slli", "t5", "t5", 40)
    A("or", "t0", "t0", "t5", note="| hiMask << 40")
    A("sd", "t0", 0, "t1", note="w0")
    A("sd", "s2", 8, "t1", note="w1 = tree")
    A("sd", "zero", 48, "t1", note="w6 = 0")
    A("sd", "zero", 56, "t1", note="w7 = 0")
    A("li", "t0", 0)
    A("mv", "a0", "t1")
    A("li", "a1", 64)
    A("addi", "a2", "t1", 512, note="HOUT = 0x1200")
    A("ecall", note="HOUT = H(wireH 3 tree 0 8 left right) = topRoot")
    A("jal", "zero", VR_POST_TREE, note="j 0x1584 (the original continuation)")
    A.assemble()
    return A


def keygen_glue(base, bt_base, ms_base):
    """K1 glue at 0x1000: build the cache, search, hash the root, halt.

    in : initial state (registers 0 except sp = 0x1000000, so s2 = x18 = 0 and s5 = x21 = 0; sk at 0..31).
    out: HALT 0 with pk = low 128 bits of H(wireH 3 0 0 8 xL xR) at 32..47 (the HASH writes its 32-byte answer
         at 32..63); HALT 1 when the search reaches the cap.
    """
    A = rv.Asm(base)
    A("li", "s1", 3, note="layer 3")
    A("li", "s3", 9, note="height 9")
    A("li", "s4", -1, note="targetLeaf none")
    A("li", "s10", 22, note="htL 3")
    A("li", "s11", 42, note="htW 3 - 1")
    A("li", "t1", 416, note="htN 3")
    A("lui", "t0", 3)
    A("addi", "t0", "t0", -560, note="t0 = 0x2dd0 = htNAddr 3")
    A("sd", "t1", 0, "t0", note="HT_PARAMS[3].N = 416")
    A("jal", "ra", bt_base, note="call ht_build_tree (cs = 13: builds the L3 cache)")
    A("jal", "ra", ms_base, note="call match_search")
    A("bnez", "a0", "kg_halt", note="a0 = 1: cap reached, halt 1")
    A("lui", "t1", 1, note="t1 = HBUF 0x1000")
    A("lui", "t0", 0x40002)
    A("addi", "t0", "t0", -1792)
    A("slli", "t0", "t0", 1, note="t0 = 0x80003200 = packHdr0 0 2 3 0 8 0 0")
    A("sd", "t0", 0, "t1", note="w0")
    A("sd", "zero", 8, "t1", note="w1 = tree 0")
    A("lui", "t0", 0x80, note="t0 = 0x80000, L3 cache")
    A("ld", "t2", 0x40, "t0", note="xL.lo0, slot (8,0)")
    A("sd", "t2", 16, "t1")
    A("ld", "t2", 0x48, "t0", note="xL.lo1")
    A("sd", "t2", 24, "t1")
    A("ld", "t2", 0x60, "t0", note="xR.lo0, slot (8,1)")
    A("sd", "t2", 32, "t1")
    A("ld", "t2", 0x68, "t0", note="xR.lo1")
    A("sd", "t2", 40, "t1")
    A("sd", "zero", 48, "t1", note="w6 = 0")
    A("sd", "zero", 56, "t1", note="w7 = 0")
    A("li", "t0", 0)
    A("mv", "a0", "t1")
    A("li", "a1", 64)
    A("li", "a2", 32, note="answer at the public-key address 32")
    A("ecall", note="[32, 64) = H(wireH 3 0 0 8 xL xR)")
    A("li", "a0", 0)
    A.label("kg_halt")
    A("li", "t0", 1)
    A("ecall", note="HALT a0")
    A.assemble()
    return A
