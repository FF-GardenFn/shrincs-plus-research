# LAYOUT: the 2,870-byte dense images (step 1 of f5/SPEC.md)

Facts a machine proof can use, with the script that produces or checks each. Base: the accepted leader
(`de9b7034946b`), its images as extracted in `images/f5_*` (MAP.md). Built by `tables.py` then `build_f5d.py`
(`build/f5d_{keygen,sign,verify}.{code,data}`); checked by `test_f5d.py`, `footprint_f5d.py`, `plant_f5d.py`.
The tables of sections 1, 2, 4 (build_f5d.py) and 3, 6 (footprint_f5d.py) are written between their markers.

## 1 · Images (written by build_f5d.py)

<!-- BEGIN images -->
| Image | Code | Data | Bytes |
|---|---|---|---|
| keygen | 208 words, the leader's, byte for byte | none (sp = 2^24) | 832 |
| sign | 1,603 words = the leader's 1,473 (23 words patched) + `dense_eval` 130 at word 1,473 (0x2704) | 235,216 | 241,628 |
| verify | 1,323 words = the leader's 1,193 (28 words patched) + `dense_eval` 130 at word 1,193 (0x22a4) | 235,216 | 240,508 |

A = 832 + 241,628 + 240,508 = **482,968**; every image is below 2^20 bytes.
<!-- END images -->

No existing word moved: every label of the leader's AutoLayout.lean keeps its address (checked by `build_f5d.py`);
`dense_eval` follows the leader's code, the same words in both images. The data of sign and verify is the same list.

## 2 · Data (sign and verify)

`dataBase = 16 floor((2^24 - D) / 16)` (RULES.md, Riscv.lean `dataBase`), D the data length; the loader's sp is the
data base. In Lean: `data = denseTables ++ List.replicate (8 + STACK_ROOM) 0 ++ rodataBytes` (emit_lean.py).

<!-- BEGIN data -->
| Range | Bytes | Content |
|---|---|---|
| [0xfc6930, 0xffeca8) | 230,264 | the dense tables, layers 0, 1, 2, 3, each: count block, then split block |
| [0xffeca8, 0xffecb0) | 8 | zero (pad) |
| [0xffecb0, 0xfffcb0) | 4,096 | zero: the stack room |
| [0xfffcb0, 0x1000000) | 848 | the leader's legacy bytes at their old address, 28 dwords changed (section 4) |

D = 235,216 bytes; data base 0xfc6930.

| Layer | Rows | Columns | count_base | Stride | split_base | u0..u1 (m) | Bytes |
|---|---|---|---|---|---|---|---|
| 0 | 13 (i = 0..12) | 420 (j = 0..419) | 0xfc6930 | 3,360 | 0xfd13d0 | 0..385 (386) | 43,680 + 6,176 = 49,856 |
| 1 | 12 (i = 0..11) | 452 (j = 0..451) | 0xfd2bf0 | 3,616 | 0xfdd570 | 43..451 (409) | 43,392 + 6,544 = 49,936 |
| 2 | 12 (i = 0..11) | 562 (j = 0..561) | 0xfdef00 | 4,496 | 0xfec1c0 | 27..510 (484) | 53,952 + 7,744 = 61,696 |
| 3 | 11 (i = 0..10) | 681 (j = 0..680) | 0xfee000 | 5,448 | 0xffca18 | 128..680 (553) | 59,928 + 8,848 = 68,776 |
<!-- END data -->

Per layer (`a = L / 2`, `b = L - a`, `U = min(s, b (w - 1))`, `u0 = max(0, s - b (w - 1))`, `u1 = min(s, a (w - 1))`,
`m = u1 - u0 + 1`):

- count block: for i = 0..b (outer), j = 0..U (inner): `cnt w i j` as a little-endian 64-bit word. Entry (i, j) at
  `count_base + 8 ((U + 1) i + j)`; row stride `8 (U + 1)`. Every entry is below 2^63.
- split block: for u = u0..u1: `splitPrefix l u` (DenseRank.lean: the number of valid tuples with left-half sum at
  most u; `H u` of the SPEC) as a little-endian 128-bit value, low word first. Entry u at `split_base + 16 (u - u0)`.
  The last entry is `layerCount l`.

Each block starts where the previous one ends (layer l + 1's count block right after layer l's split block). The
decoder reads the counts only at rows i <= b and columns j <= U, and the splits only at u0..u1 (by its arithmetic:
the left half's sums stay <= u1 <= U, the right half's <= s - u0 <= U).

## 3 · Entry, stack, and what is never written

Addresses a proof can cite (the static ones from `images/f5d_layout.json`, the measured ones from f5run's `sp_min`
on the runs named; written by footprint_f5d.py):

<!-- BEGIN facts -->
| Fact (sign and verify unless named) | Value |
|---|---|
| data base = the loader's initial sp (measured at pc 0x1000: sign 0xfc6930, verify 0xfc6930) | 0xfc6930 |
| data: 235,216 bytes | first byte 0xfc6930, last byte 0xffffff |
| layer 0 counts (13 x 420 words) | first byte 0xfc6930, last byte 0xfd13cf |
| layer 0 split prefixes (386 x 16 bytes) | first byte 0xfd13d0, last byte 0xfd2bef |
| layer 1 counts (12 x 452 words) | first byte 0xfd2bf0, last byte 0xfdd56f |
| layer 1 split prefixes (409 x 16 bytes) | first byte 0xfdd570, last byte 0xfdeeff |
| layer 2 counts (12 x 562 words) | first byte 0xfdef00, last byte 0xfec1bf |
| layer 2 split prefixes (484 x 16 bytes) | first byte 0xfec1c0, last byte 0xfedfff |
| layer 3 counts (11 x 681 words) | first byte 0xfee000, last byte 0xffca17 |
| layer 3 split prefixes (553 x 16 bytes) | first byte 0xffca18, last byte 0xffeca7 |
| all tables | [0xfc6930, 0xffeca8): first 0xfc6930, last 0xffeca7 |
| pad (8 zero bytes) | first 0xffeca8, last 0xffecaf |
| stack room (4,096 zero bytes) | first 0xffecb0, last 0xfffcaf |
| legacy bytes (848) | first 0xfffcb0, last 0xffffff |
| sp after the entry shim (at pc 0x1004; measured: sign 0xfffcb0, verify 0xfffcb0) | 0xfffcb0 |
| deepest sp, sign (measured, honest signature) | 0xfffbc0 (240 bytes below 0xfffcb0) |
| deepest sp, verify (measured, honest and six rejected) | 0xfffc40 (112 bytes below 0xfffcb0) |
| keygen (no data): sp = 0x1000000 at entry | no instruction writes sp: no stack use (measured) |
| margin: deepest sp minus the stack room's first byte | sign 3,856 bytes, verify 3,984 bytes |
<!-- END facts -->

- **Entry shim.** Word 0 of sign is `jal zero, sg_entry_shim` (sign words 341..344: `lui sp, 0x1000; addi sp, sp,
  -848; lui t0, 0x1` (the displaced word 0); `jal zero, 0x1004`). Word 0 of verify is `jal ra, vf_entry_shim`
  (verify words 314..316: `lui sp, 0x1000; addi sp, sp, -848; jal zero, unpack_sig`; unpack_sig returns to 0x1004
  through ra). From word 1 on, the leader's code runs with the leader's sp, 0xfffcb0, and the leader's registers
  (word 0's effects included). No instruction of the leader's code transfers control to word 0 (checked), so the shim
  runs once.
- **Stack.** The deepest frame chain is 240 bytes (sign: `ht_sign` 128 + `wots_leaf_sign` 112; verify:
  `bgs_verify` or `ht_verify` 112); `dense_eval` and the shims use no stack. So sp stays in [0xfffbc0, 0xfffcb0],
  far inside the stack room (above).
- **Never written.** No routine writes the tables, the pad or the legacy bytes: every store and every HASH answer
  of the sign and verify images lands below the data base (the RAM regions of MAP.md section 5, all below 0x8400) or
  in the stack room. MEASURED over an honest signature, an honest verification and six rejected ones
  (`footprint_f5d.py`, section 6; it asserts the property).
- **Decisions.** The study's layout. The stack room is 4,096 bytes (program bytes only break
  ties, and a proof may bound a routine's stack use coarsely; 240 bytes are used). Every address the leader's code and
  proofs use is unchanged: code addresses, the legacy data at 0xfffcb0, the initial sp seen by the leader's code (set
  by the shim), and every RAM buffer. Without the shim the images would still work (the frames would sit below the
  data base, in free RAM; checked: the "sp not set" variant passes test_f5d), but the proofs' concrete stack
  addresses would move: the shim keeps them. The stack room is `STACK_ROOM` in `tables.py`.

## 4 · Patched words and data (written by build_f5d.py)

Changed legacy dwords: per layer row (0xfffcb0 + 128 l) the fields +32 / +40 (T·C, two words), +48 (count base),
+56 (split base), +64 (row stride), +72 (u0 | m << 32) and +88 (P). The fields +32..+72 were read only by the
leader's `wots_eval_digest` (MAP.md section 4) and are now read only by `dense_eval`; +88 (P) is read by `ht_sign`
(the target mask, words 1318..1322, and the clear, words 1398..1400: they take the new P with no code change) and
by `dense_eval`. The verifier's splice (`or t2, t2, s4`, verify word 1119) ORs the label into a node whose low P
bits unpack has left zero: no code change.

<!-- BEGIN patches -->
| Image | Word | pc | Old | New | Why |
|---|---|---|---|---|---|
| sign | 0 | 0x1000 | `lui t0, 0x1` (000012b7) | `jal zero, +1364` (5540006f) | entry: via the sp shim (word 0 replayed there) (was `lui t0, 0x1`) |
| sign | 340 | 0x1550 | `lui t0, 0x1` (000012b7) | `jal zero, +4532` (1b40106f) | wots_eval_digest -> the dense decoder (appended); old body words below now dead or shims (was `lui t0, 0x1`) |
| sign | 341 | 0x1554 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts at the data base (LAYOUT.md); set sp = 0xfffcb0 (the leader's initial sp) before any frame (was `addi t0, t0, 64`) |
| sign | 342 | 0x1558 | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -848` (cb010113) | entry shim: the data now starts at the data base (LAYOUT.md); set sp = 0xfffcb0 (the leader's initial sp) before any frame (was `ld t3, 0(t0)`) |
| sign | 343 | 0x155c | `ld t4, 8(t0)` (0082be83) | `lui t0, 0x1` (000012b7) | entry shim: the displaced word 0 (was `ld t4, 8(t0)`) |
| sign | 344 | 0x1560 | `slli t4, t4, 3` (003e9e93) | `jal zero, -1372` (aa5ff06f) | entry shim: back to word 1 (was `slli t4, t4, 3`) |
| sign | 492 | 0x17b0 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 5: P = 15 (was `addi s5, zero, 13`) |
| sign | 496 | 0x17c0 | `addi s5, zero, 14` (00e00a93) | `addi s5, zero, 16` (01000a93) | carried slot 15: P = 16 (was `addi s5, zero, 14`) |
| sign | 500 | 0x17d0 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 25: P = 15 (was `addi s5, zero, 13`) |
| sign | 504 | 0x17e0 | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 14` (00e00a93) | carried slot 34: P = 14 (was `addi s5, zero, 11`) |
| sign | 554 | 0x18a8 | `addi t3, zero, 171` (0ab00e13) | `addi t3, zero, 170` (0aa00e13) | 170 middle bytes (was `addi t3, zero, 171`) |
| sign | 561 | 0x18c4 | `lbu t0, 171(t0)` (0ab2c283) | `lbu t0, 170(t0)` (0aa2c283) | remMid = middle bits 1360..1365 (MIDBUF byte 170) (was `lbu t0, 171(t0)`) |
| sign | 576 | 0x1900 | `slli t5, t2, 7` (00739f13) | `slli t5, t2, 6` (00639f13) | salt at top bit 6 (was `slli t5, t2, 7`) |
| sign | 578 | 0x1908 | `srli t6, t2, 57` (0393df93) | `srli t6, t2, 58` (03a3df93) | salt at top bit 6 (was `srli t6, t2, 57`) |
| sign | 579 | 0x190c | `slli a4, t3, 7` (007e1713) | `slli a4, t3, 6` (006e1713) | salt at top bit 6 (was `slli a4, t3, 7`) |
| sign | 581 | 0x1914 | `srli a4, t3, 57` (039e5713) | `srli a4, t3, 58` (03ae5713) | salt at top bit 6 (was `srli a4, t3, 57`) |
| sign | 582 | 0x1918 | `slli a5, t4, 7` (007e9793) | `slli a5, t4, 6` (006e9793) | salt bit 128 = top bit 134 (was `slli a5, t4, 7`) |
| sign | 584 | 0x1920 | `slli a5, a0, 8` (00851793) | `slli a5, a0, 7` (00751793) | ctr0 at top bit 135 (was `slli a5, a0, 8`) |
| sign | 586 | 0x1928 | `slli a5, a1, 31` (01f59793) | `slli a5, a1, 30` (01e59793) | ctr1 at top bit 158 (was `slli a5, a1, 31`) |
| sign | 588 | 0x1930 | `slli a5, a2, 55` (03761793) | `slli a5, a2, 54` (03661793) | ctr2 low 20 at top bit 182 (was `slli a5, a2, 55`) |
| sign | 590 | 0x1938 | `srli a5, a2, 9` (00965793) | `srli a5, a2, 10` (00a65793) | ctr2: the 10 bits above the third word (was `srli a5, a2, 9`) |
| sign | 591 | 0x193c | `slli a6, a3, 11` (00b69813) | `slli a6, a3, 10` (00a69813) | ctr3 at top bit 202 = bit 10 of limb 6 (was `slli a6, a3, 11`) |
| sign | 652 | 0x1a30 | `addi s0, s0, -1225` (b3740413) | `addi s0, s0, -1226` (b3640413) | tail at wire byte 2790 (was `addi s0, s0, -1225`) |
| verify | 0 | 0x1000 | `jal ra, +1708` (6ac000ef) | `jal ra, +1256` (4e8000ef) | entry: via the sp shim (ra = 0x1004, unpack_sig returns to word 1) (was `jal ra, unpack_sig`) |
| verify | 313 | 0x14e4 | `lui t0, 0x1` (000012b7) | `jal zero, +3520` (5c10006f) | wots_eval_digest -> the dense decoder (appended); old body words below now dead or shims (was `lui t0, 0x1`) |
| verify | 314 | 0x14e8 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts at the data base (LAYOUT.md); set sp = 0xfffcb0 (the leader's initial sp) before any frame (was `addi t0, t0, 64`) |
| verify | 315 | 0x14ec | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -848` (cb010113) | entry shim: the data now starts at the data base (LAYOUT.md); set sp = 0xfffcb0 (the leader's initial sp) before any frame (was `ld t3, 0(t0)`) |
| verify | 316 | 0x14f0 | `ld t4, 8(t0)` (0082be83) | `jal zero, +444` (1bc0006f) | entry shim: tail-jump to unpack_sig (returns to 0x1004) (was `ld t4, 8(t0)`) |
| verify | 317 | 0x14f4 | `slli t4, t4, 3` (003e9e93) | `ld t2, -8(t0)` (ff82b383) | canonical tail: start the OR with limb 6 >> 31 (top < 2^223) (was `slli t4, t4, 3`) |
| verify | 318 | 0x14f8 | `srli t4, t4, 3` (003ede93) | `srli t2, t2, 31` (01f3d393) | canonical tail: bit 223 of the quotient = bit 31 of limb 6 (was `srli t4, t4, 3`) |
| verify | 319 | 0x14fc | `ld t1, 16(t0)` (0102b303) | `jal zero, +660` (2940006f) | canonical tail: back into the limb 7..19 loop (was `ld t1, 16(t0)`) |
| verify | 436 | 0x16d0 | `addi s0, s0, -1225` (b3740413) | `addi s0, s0, -1226` (b3640413) | tail at wire byte 2790 (80 + 2790 = 2870) (was `addi s0, s0, -1225`) |
| verify | 483 | 0x178c | `addi t2, zero, 0` (00000393) | `jal zero, -664` (d69ff06f) | canonical tail: t2 = limb 6 >> 31 instead of 0 (shim) (was `addi t2, zero, 0`) |
| verify | 504 | 0x17e0 | `andi s5, t1, 127` (07f37a93) | `andi s5, t1, 63` (03f37a93) | remMid 6 bits (was `andi s5, t1, 127`) |
| verify | 505 | 0x17e4 | `srli t5, t1, 7` (00735f13) | `srli t5, t1, 6` (00635f13) | salt at top bit 6 (was `srli t5, t1, 7`) |
| verify | 506 | 0x17e8 | `slli t6, t2, 57` (03939f93) | `slli t6, t2, 58` (03a39f93) | salt at top bit 6 (was `slli t6, t2, 57`) |
| verify | 511 | 0x17fc | `srli t5, t2, 7` (0073df13) | `srli t5, t2, 6` (0063df13) | salt at top bit 6 (was `srli t5, t2, 7`) |
| verify | 512 | 0x1800 | `slli t6, t3, 57` (039e1f93) | `slli t6, t3, 58` (03ae1f93) | salt at top bit 6 (was `slli t6, t3, 57`) |
| verify | 515 | 0x180c | `srli t5, t3, 7` (007e5f13) | `srli t5, t3, 6` (006e5f13) | salt bit 128 = top bit 134 (was `srli t5, t3, 7`) |
| verify | 520 | 0x1820 | `srli t5, t3, 8` (008e5f13) | `srli t5, t3, 7` (007e5f13) | ctr0 at top bit 135 (was `srli t5, t3, 8`) |
| verify | 524 | 0x1830 | `srli t5, t3, 31` (01fe5f13) | `srli t5, t3, 30` (01ee5f13) | ctr1 at top bit 158 (was `srli t5, t3, 31`) |
| verify | 528 | 0x1840 | `srli t5, t3, 55` (037e5f13) | `srli t5, t3, 54` (036e5f13) | ctr2 low 20 at top bit 182: 10 bits of the third word (was `srli t5, t3, 55`) |
| verify | 529 | 0x1844 | `andi t6, t4, 2047` (7ffeff93) | `andi t6, t4, 1023` (3ffeff93) | ctr2: 10 bits of limb 6 (was `andi t6, t4, 2047`) |
| verify | 530 | 0x1848 | `slli t6, t6, 9` (009f9f93) | `slli t6, t6, 10` (00af9f93) | ctr2: after the 10 bits of the third word (was `slli t6, t6, 9`) |
| verify | 535 | 0x185c | `srli t5, t4, 11` (00bedf13) | `srli t5, t4, 10` (00aedf13) | ctr3 at top bit 202 = bit 10 of limb 6 (was `srli t5, t4, 11`) |
| verify | 551 | 0x189c | `addi t3, zero, 171` (0ab00e13) | `addi t3, zero, 170` (0aa00e13) | 170 middle bytes (was `addi t3, zero, 171`) |
| verify | 558 | 0x18b8 | `sb s5, 171(t1)` (0b5305a3) | `sb s5, 170(t1)` (0b530523) | remMid = middle bits 1360..1365 (MIDBUF byte 170) (was `sb s5, 171(t1)`) |
| verify | 588 | 0x1930 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 5: P = 15 (was `addi s5, zero, 13`) |
| verify | 592 | 0x1940 | `addi s5, zero, 14` (00e00a93) | `addi s5, zero, 16` (01000a93) | carried slot 15: P = 16 (was `addi s5, zero, 14`) |
| verify | 596 | 0x1950 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 25: P = 15 (was `addi s5, zero, 13`) |
| verify | 600 | 0x1960 | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 14` (00e00a93) | carried slot 34: P = 14 (was `addi s5, zero, 11`) |

Appended: `dense_eval` and its labels, 130 words, at sign word 1473 (0x2704) and verify word 1193 (0x22a4); the same 130 words in both images.

| Legacy data offset | Address | Layer | Field | Old | New |
|---|---|---|---|---|---|
| +32 | 0xfffcd0 | 0 | T*C low word | 0xb | 0xd0d67065c2d00000 |
| +40 | 0xfffcd8 | 0 | T*C high word | 0xb | 0x73f15266324d5e4d |
| +48 | 0xfffce0 | 0 | count table base address | 0x1d39d3e06400000 | 0xfc6930 |
| +56 | 0xfffce8 | 0 | split table base address | 0x1d39d3e06400000 | 0xfd13d0 |
| +64 | 0xfffcf0 | 0 | count row stride (bytes) | 0x80 | 0xd20 |
| +72 | 0xfffcf8 | 0 | u0 (low 32 bits) | m << 32 | 0x40 | 0x18200000000 |
| +88 | 0xfffd08 | 0 | P (dense: 15, 16, 15, 14) | 0xd | 0xf |
| +160 | 0xfffd50 | 1 | T*C low word | 0xa | 0x424bef718d820000 |
| +168 | 0xfffd58 | 1 | T*C high word | 0xb | 0x85c6cff5c8b7aed8 |
| +176 | 0xfffd60 | 1 | count table base address | 0x3cae5985bc6400 | 0xfd2bf0 |
| +184 | 0xfffd68 | 1 | split table base address | 0x9f49aaff0e86800 | 0xfdd570 |
| +192 | 0xfffd70 | 1 | count row stride (bytes) | 0x400 | 0xe20 |
| +200 | 0xfffd78 | 1 | u0 (low 32 bits) | m << 32 | 0x10 | 0x1990000002b |
| +216 | 0xfffd88 | 1 | P (dense: 15, 16, 15, 14) | 0xe | 0x10 |
| +288 | 0xfffdd0 | 2 | T*C low word | 0xb | 0x9155ef72d6528000 |
| +296 | 0xfffdd8 | 2 | T*C high word | 0x9 | 0x742459d09d1119aa |
| +304 | 0xfffde0 | 2 | count table base address | 0x6851455acd400000 | 0xfdef00 |
| +312 | 0xfffde8 | 2 | split table base address | 0x9e04f46b40000 | 0xfec1c0 |
| +320 | 0xfffdf0 | 2 | count row stride (bytes) | 0x2 | 0x1190 |
| +328 | 0xfffdf8 | 2 | u0 (low 32 bits) | m << 32 | 0x1000 | 0x1e40000001b |
| +344 | 0xfffe08 | 2 | P (dense: 15, 16, 15, 14) | 0xd | 0xf |
| +416 | 0xfffe50 | 3 | T*C low word | 0x9 | 0x29032c69da3c4000 |
| +424 | 0xfffe58 | 3 | T*C high word | 0xa | 0x772b96b8931faefc |
| +432 | 0xfffe60 | 3 | count table base address | 0x7df37c6dfc47a5 | 0xfee000 |
| +440 | 0xfffe68 | 3 | split table base address | 0x21f2a089a4ff4f79 | 0xffca18 |
| +448 | 0xfffe70 | 3 | count row stride (bytes) | 0x200 | 0x1548 |
| +456 | 0xfffe78 | 3 | u0 (low 32 bits) | m << 32 | 0x4 | 0x22900000080 |
| +472 | 0xfffe88 | 3 | P (dense: 15, 16, 15, 14) | 0xb | 0xe |
<!-- END patches -->

## 5 · `dense_eval` (src/f5d_dense.s)

- Interface, the leader's: in a0 layer, a1 signer flag, a2 target; out a0 1 / 0, a1 label / 0; digits d[c] at
  0x1500 + 8 c (written only when a0 = 1); reads HOUT, the layer row, the tables. Registers changed: t0..t6, a0, a1,
  a3..a7 (the leader's list); a2, ra, sp, gp, tp, s0..s11 kept; no stack. Write footprint [0x1500, 0x1500 + 8 L)
  (the leader's was [0x1500, 0x15b8) at most).
- Order of work: merkleWords; X - 1 with borrow; valid iff X - 1 < T·C (unsigned 128-bit; X = 0 wraps); label =
  (X - 1) mod T; signer: reject a label other than the target; rank = (X - 1) >> P; binary search of the first k with
  rank < H[k] (ceil(log2 m) probes); subtract H[k - 1]; divide by n(b, s - u) (64-step restoring division: the high
  word is below the divisor, the divisor below 2^63); left half (rank, sum u, length a) then right half (remainder,
  sum s - u, length b), digit by digit (SPEC section 2).
- Cycles (including the entry jump and the return). Bound, by counting the longest path: a valid word costs at most
  `692 + 12 ceil(log2 m) + 12 (L - 2) + 6 s` = **3,566 / 4,004 / 4,556 / 5,876** for layers 0..3 (the study's
  3,751 / 4,181 / 4,725 / 6,037); a rejected word (invalid, or a signer's wrong label) at most 46. MEASURED maxima
  (unit_dense.py, 5,140 answers): 3,481 / 3,922 / 4,471 / 5,786 valid, 43 rejected. Verifier: about 15,000 cycles
  more per verification than the leader (452,122 at most on test_f5d's honest runs, C = 574,000). Signer: a failed
  trial is no dearer than the leader's (at most 46 here, 42 measured for the leader); one winner per layer.

## 6 · Write footprint per routine (written by footprint_f5d.py)

<!-- BEGIN footprint -->
| Image | Routine | Bytes written (union over the runs; spans per region) |
|---|---|---|
| sign | `bgs_build_owner` | HBUF/HOUT [0x1000, 0x1060), OSTACK [0x1d00, 0x1d78), NARR [0x2000, 0x2618), stack [0xfffbd0, 0xfffc60) |
| sign | `bgs_sign` | CLAIM [0x1080, 0x10a0), NARR [0x30e0, 0x3198), ROW_A [0x4000, 0x5ff8), ROW_B [0x6000, 0x7ff8), TOP [0x8000, 0x83f8), stack [0xfffc60, 0xfffca0) |
| sign | `bit_put` | MIDBUF [0x1800, 0x18ad) |
| sign | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffc70, 0xfffca0) |
| sign | `dense_eval` | WOTS_DIG [0x1500, 0x15b8) |
| sign | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `ht_sign` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), CTRS [0x10c0, 0x10e0), AUTH0 [0x1a00, 0x1a18), MSTACK [0x1b00, 0x1c38), NARR [0x31a0, 0x3638), stack [0xfffc30, 0xfffc98) |
| sign | `muladd_u32` | TAIL [0x1900, 0x19a0) |
| sign | `pack_sig` | sig [0xa8c, 0xb36), MIDBUF [0x1800, 0x18c0), TAIL [0x1900, 0x19a0), stack [0xfffc70, 0xfffcb0) |
| sign | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `start` | HBUF/HOUT/DIG [0x1000, 0x1080), SALT [0x10a0, 0x10b8) |
| sign | `store_le_bytes` | sig [0x50, 0xb86) |
| sign | `unrank_shape` | DIGS [0x1200, 0x14e0) |
| sign | `wots_leaf_sign` | HBUF/HOUT [0x1000, 0x1060), WBUF [0x1600, 0x1780), NARR [0x2620, 0x30d8), stack [0xfffbc0, 0xfffc18) |
| verify | `bgs_verify` | CLAIM [0x1080, 0x10a0), stack [0xfffc40, 0xfffca8) |
| verify | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffc70, 0xfffca0) |
| verify | `dense_eval` | WOTS_DIG [0x1500, 0x15b8) |
| verify | `divmod_u32` | TAIL [0x1900, 0x19a0) |
| verify | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `ht_verify` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), WBUF [0x1600, 0x1780), stack [0xfffc40, 0xfffca0) |
| verify | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `start` | HBUF [0x1000, 0x1040), DIG [0x1060, 0x1080) |
| verify | `unpack_sig` | SALT [0x10a0, 0x10b8), CTRS [0x10c0, 0x10e0), MIDBUF [0x1800, 0x18c0), TAIL [0x1900, 0x19a0), NARR [0x2000, 0x3638), stack [0xfffc70, 0xfffcb0) |
| verify | `unrank_shape` | DIGS [0x1200, 0x14e0) |

Runs: sign honest: exit 0, 3676186 blocks, lowest sp 0xfffbc0; verify honest: exit 0, 2349 blocks, lowest sp 0xfffc40; verify tail out of range: exit 1, 0 blocks, lowest sp 0xfffc70; verify salt bit 0 (message gate or later): exit 1, 1 blocks, lowest sp 0xfffc70; verify ctr0 + 1: exit 1, 2349 blocks, lowest sp 0xfffc40; verify forced X = 0 at layer 3: exit 1, 1783 blocks, lowest sp 0xfffc40; verify chain 130 bit 0: exit 1, 2349 blocks, lowest sp 0xfffc40.
<!-- END footprint -->
