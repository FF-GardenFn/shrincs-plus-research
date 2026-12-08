# Layout of the 2,852-byte dense images

The image layout below gives the addresses and sizes used in the machine proofs and identifies the script that checks each. The base is the accepted entry N
(organizer master `895cd3c650af`, 2,854 bytes), its images as extracted in `images/f5_*`. Every number comes from
one record, `params.py`; `tables.py` builds the tables and the legacy-data patch, `mk_src.py` writes the patched
sources `src/f5d_{sign,verify}.s` (lines marked PATCH), `build_f5d.py` assembles `build/f5d_*.{code,data}`.
Checked by `unit_dense.py`, `test_f5d.py`, `footprint_f5d.py`, `plant_f5d.py`. Sections 1, 2, 4 are written by
build_f5d.py, sections 3 and 6 by footprint_f5d.py, between their markers. Same structure as
`CH/f5/asm/LAYOUT.md`; what differs is said where it differs.

## 1 · Images (written by build_f5d.py)

<!-- BEGIN images -->
| Image | Code | Data | Bytes |
|---|---|---|---|
| keygen | 208 words, identical to the base image | none (sp = 2^24) | 832 |
| sign | 1,784 words = the base image's 1,654 (30 words patched) + `dense_eval` 130 at word 1,654 (0x29d8) | 238,096 | 245,232 |
| verify | 1,338 words = the base image's 1,208 (33 words patched) + `dense_eval` 130 at word 1,208 (0x22e0) | 238,096 | 243,448 |

A = 832 + 245,232 + 243,448 = **489,512**; every image is below 2^20 bytes.
<!-- END images -->

No existing word moved: every label of N's AutoLayout.lean keeps its address (checked by `build_f5d.py`), including
N's gate-carry stubs `gc_tb`, `gc_gx`, `gc_l3` (sign words 1473..1653, unchanged, not one word patched) and
`gc_hook`, `gc_cstub` (verify words 1193..1207, unchanged). `dense_eval` follows N's last code word in each image
(sign word 1654, verify word 1208); the same 130 words in both. The data of sign and verify is the same list.

## 2 · Data (sign and verify)

`dataBase = 16 floor((2^24 - D) / 16)`, D the data length; the loader's sp is the data base. In Lean:
`data = denseTables ++ List.replicate (PAD + STACK_ROOM) 0 ++ rodataBytes` (emit_lean.py); PAD = 8 here.

<!-- BEGIN data -->
| Range | Bytes | Content |
|---|---|---|
| [0xfc5df0, 0xffeca8) | 233,144 | the dense tables, layers 0, 1, 2, 3, each: count block, then split block |
| [0xffeca8, 0xffecb0) | 8 | zero (pad) |
| [0xffecb0, 0xfffcb0) | 4,096 | zero: the stack room |
| [0xfffcb0, 0x1000000) | 848 | the base image's legacy bytes at their old address, 30 dwords changed (section 4) |

D = 238,096 bytes; data base 0xfc5df0.

| Layer | Rows | Columns | count_base | Stride | split_base | u0..u1 (m) | Bytes |
|---|---|---|---|---|---|---|---|
| 0 | 12 (i = 0..11) | 463 (j = 0..462) | 0xfc5df0 | 3,704 | 0xfd0b90 | 46..462 (417) | 44,448 + 6,672 = 51,120 |
| 1 | 12 (i = 0..11) | 463 (j = 0..462) | 0xfd25a0 | 3,704 | 0xfdd340 | 46..462 (417) | 44,448 + 6,672 = 51,120 |
| 2 | 12 (i = 0..11) | 573 (j = 0..572) | 0xfded50 | 4,584 | 0xfec430 | 50..520 (471) | 55,008 + 7,536 = 62,544 |
| 3 | 11 (i = 0..10) | 681 (j = 0..680) | 0xfee1a0 | 5,448 | 0xffcbb8 | 154..680 (527) | 59,928 + 8,432 = 68,360 |
<!-- END data -->

Per layer (`a = L / 2`, `b = L - a`, `U = min(s, b (w - 1))`, `u0 = max(0, s - b (w - 1))`, `u1 = min(s, a (w - 1))`,
`m = u1 - u0 + 1`), as before:

- count block: for i = 0..b (outer), j = 0..U (inner): `cnt w i j` as a little-endian 64-bit word. Entry (i, j) at
  `count_base + 8 ((U + 1) i + j)`; row stride `8 (U + 1)`. Every entry is below 2^63.
- split block: for u = u0..u1: `splitPrefix l u` as a little-endian 128-bit value, low word first. Entry u at
  `split_base + 16 (u - u0)`. The last entry is `layerCount l`.

Each block starts where the previous one ends. Layers 0 and 1 have the same parameters (22, 43, 508) and so the same
table bytes, but each layer keeps its own copy (the row of layer l points into layer l's blocks), so the Lean
definitions are the same per-layer function as before.

## 3 · Entry, stack, and what is never written

<!-- BEGIN facts -->
| Fact (sign and verify unless named) | Value |
|---|---|
| data base = the loader's initial sp (measured at pc 0x1000: sign 0xfc5df0, verify 0xfc5df0) | 0xfc5df0 |
| data: 238,096 bytes | first byte 0xfc5df0, last byte 0xffffff |
| layer 0 counts (12 x 463 words) | first byte 0xfc5df0, last byte 0xfd0b8f |
| layer 0 split prefixes (417 x 16 bytes) | first byte 0xfd0b90, last byte 0xfd259f |
| layer 1 counts (12 x 463 words) | first byte 0xfd25a0, last byte 0xfdd33f |
| layer 1 split prefixes (417 x 16 bytes) | first byte 0xfdd340, last byte 0xfded4f |
| layer 2 counts (12 x 573 words) | first byte 0xfded50, last byte 0xfec42f |
| layer 2 split prefixes (471 x 16 bytes) | first byte 0xfec430, last byte 0xfee19f |
| layer 3 counts (11 x 681 words) | first byte 0xfee1a0, last byte 0xffcbb7 |
| layer 3 split prefixes (527 x 16 bytes) | first byte 0xffcbb8, last byte 0xffeca7 |
| all tables | [0xfc5df0, 0xffeca8): first 0xfc5df0, last 0xffeca7 |
| pad (8 zero bytes) | first 0xffeca8, last 0xffecaf |
| stack room (4,096 zero bytes) | first 0xffecb0, last 0xfffcaf |
| legacy bytes (848) | first 0xfffcb0, last 0xffffff |
| sp at pc 0x1004 (measured: sign 0xfffcb0, after the shim and N's gc_tb; verify 0xfffcb0, after the shim and unpack_sig) | 0xfffcb0 |
| deepest sp, sign (measured, honest signature) | 0xfffbc0 (240 bytes below 0xfffcb0) |
| deepest sp, verify (measured, honest and five rejected) | 0xfffc40 (112 bytes below 0xfffcb0) |
| keygen (no data): sp = 0x1000000 at entry | no instruction writes sp: no stack use (measured) |
| margin: deepest sp minus the stack room's first byte | sign 3,856 bytes, verify 3,984 bytes |
<!-- END facts -->

- **Entry shims.** Sign word 0 was N's `jal ra, gc_tb`; it is now `jal ra, sg_entry_shim` (sign words 341..343:
  `lui sp, 0x1000; addi sp, sp, -848; jal zero, gc_tb`). ra = 0x1004 exactly as N's word 0 left it, and gc_tb ends
  by returning to word 1 through ra, as in N. Verify word 0 is `jal ra, vf_entry_shim` (verify words 314..316:
  `lui sp, 0x1000; addi sp, sp, -848; jal zero, unpack_sig`; unpack_sig returns to 0x1004 through ra). From then
  on N's code runs with N's sp, 0xfffcb0 (= N's DATA_BASE), and N's registers. No word of N's code transfers
  control to word 0 or into the shims (checked by build_f5d.py: no branch or jump of N's code targets the old
  `wots_eval_digest` body except its entry).
- **N's RAM.** N's layer-3 top table lives at 0x20000 (written in [0x20040, 0x24000)); all of the data
  ([0xfc5df0, 2^24)) is far above it. The other RAM buffers are N's, below 0x8400.
- **Never written.** No routine writes the tables, the pad or the legacy bytes: every store and every HASH answer of
  sign and verify lands below the data base or in the stack room (section 6, measured; footprint_f5d.py asserts it).

## 4 · Patched words and data (written by build_f5d.py)

Changed legacy dwords: per layer row (0xfffcb0 + 128 l) the fields +32 / +40 (T·C, two words), +48 (count base),
+56 (split base), +64 (row stride), +72 (u0 | m << 32), +80 (the target sum s: 508 on layers 0 and 1, was 507) and
+88 (P = 15). +88 is read by N's `ht_sign` and by N's `gc_l3` (the target mask and the clear of auth[l][0]; they take
the new P with no code change) and by `dense_eval`. Slot 41 (the gate carry, P = 16 in `gc_cstub` and sign word 502)
is untouched.

Two shims beyond the entry shims, both placed in N's dead `wots_eval_digest` body:

- **sign `ps_top_shim`** (words 344..349, 0x1560): the top's last 64-bit word now holds 33 bits (top bits
  192..224), and every tail limb must be below 2^32. Word 610 (N: `sd a5, 48(t0)`) jumps there; the shim stores
  limb 6 = a5 mod 2^32 and limb 7 = a5 >> 32, then returns to word 611; word 612's start of the tail-zero loop moves
  from limb 7 to limb 8 (`addi t1, t1, -1728`).
- **verify `us_c3_shim`** (words 317..321, 0x14f4): ctr3 is top bits 203..224, so its last bit is bit 0 of limb 7.
  Word 536 (N: `slli t5, t5, 42`) jumps there; the shim ORs `limb7 << 21` into `t5 = limb6 >> 11` and returns to
  word 538 (N's store of ctr3); word 537 is dead. No mask is needed: limb 6 < 2^32 and limb 7 < 2 (the range
  check). The range check itself is N's loop moved one limb up: OR of limbs 8..19 (words 480, 481) and
  `limb7 >> 1` (word 483), so the verifier accepts exactly `top < 2^225`.

<!-- BEGIN patches -->
| Image | Word | pc | Old | New | Why |
|---|---|---|---|---|---|
| sign | 0 | 0x1000 | `jal ra, +5892` (704010ef) | `jal ra, +1364` (554000ef) | entry: through the sp shim, which tail-jumps to N's gc_tb (ra = 0x1004 as in N) (was `jal ra, gc_tb`) |
| sign | 340 | 0x1550 | `lui t0, 0x1` (000012b7) | `jal zero, +5256` (4880106f) | wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`) |
| sign | 341 | 0x1554 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (N's initial sp) first (was `addi t0, t0, 64`) |
| sign | 342 | 0x1558 | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -848` (cb010113) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (N's initial sp) first (was `ld t3, 0(t0)`) |
| sign | 343 | 0x155c | `ld t4, 8(t0)` (0082be83) | `jal zero, +4520` (1a80106f) | entry shim: N's word 0 called gc_tb; gc_tb ends by jumping to word 1 (was `ld t4, 8(t0)`) |
| sign | 344 | 0x1560 | `slli t4, t4, 3` (003e9e93) | `slli t1, a5, 32` (02079313) | pack top shim: limb 6 = the low 32 bits of the top's last word (was `slli t4, t4, 3`) |
| sign | 345 | 0x1564 | `srli t4, t4, 3` (003ede93) | `srli t1, t1, 32` (02035313) | pack top shim (was `srli t4, t4, 3`) |
| sign | 346 | 0x1568 | `ld t1, 16(t0)` (0102b303) | `sd t1, 48(t0)` (0262b823) | pack top shim: limb 6 (was `ld t1, 16(t0)`) |
| sign | 347 | 0x156c | `ld t2, 24(t0)` (0182b383) | `srli t1, a5, 32` (0207d313) | pack top shim: limb 7 = top bits 224..224 (was `ld t2, 24(t0)`) |
| sign | 348 | 0x1570 | `addi t5, zero, 5` (00500f13) | `sd t1, 56(t0)` (0262bc23) | pack top shim: limb 7 (was `addi t5, zero, 5`) |
| sign | 349 | 0x1574 | `remu t1, t1, t5` (03e37333) | `jal zero, +1048` (4180006f) | pack top shim: back to the tail-zero loop (was `remu t1, t1, t5`) |
| sign | 490 | 0x17a8 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 5: P (was `addi s5, zero, 13`) |
| sign | 493 | 0x17b4 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 15: P (was `addi s5, zero, 13`) |
| sign | 496 | 0x17c0 | `addi s5, zero, 12` (00c00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 25: P (was `addi s5, zero, 12`) |
| sign | 499 | 0x17cc | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 34: P (was `addi s5, zero, 11`) |
| sign | 554 | 0x18a8 | `addi t3, zero, 171` (0ab00e13) | `addi t3, zero, 169` (0a900e13) | 169 middle bytes (was `addi t3, zero, 171`) |
| sign | 561 | 0x18c4 | `lbu t0, 171(t0)` (0ab2c283) | `lbu t0, 169(t0)` (0a92c283) | remMid = MIDBUF byte 169 (was `lbu t0, 171(t0)`) |
| sign | 576 | 0x1900 | `slli t5, t2, 3` (00339f13) | `slli t5, t2, 8` (00839f13) | salt at top bit 8 (was `slli t5, t2, 3`) |
| sign | 578 | 0x1908 | `srli t6, t2, 61` (03d3df93) | `srli t6, t2, 56` (0383df93) | salt at top bit 8 (was `srli t6, t2, 61`) |
| sign | 579 | 0x190c | `slli a4, t3, 3` (003e1713) | `slli a4, t3, 8` (008e1713) | salt at top bit 8 (was `slli a4, t3, 3`) |
| sign | 581 | 0x1914 | `srli a4, t3, 61` (03de5713) | `srli a4, t3, 56` (038e5713) | salt at top bit 8 (was `srli a4, t3, 61`) |
| sign | 582 | 0x1918 | `slli a5, t4, 3` (003e9793) | `slli a5, t4, 8` (008e9793) | salt bit 128 at top bit 136 (was `slli a5, t4, 3`) |
| sign | 584 | 0x1920 | `slli a5, a0, 4` (00451793) | `slli a5, a0, 9` (00951793) | ctr0 at top bit 137 (was `slli a5, a0, 4`) |
| sign | 586 | 0x1928 | `slli a5, a1, 27` (01b59793) | `slli a5, a1, 32` (02059793) | ctr1 at top bit 160 (was `slli a5, a1, 27`) |
| sign | 588 | 0x1930 | `slli a5, a2, 50` (03261793) | `slli a5, a2, 55` (03761793) | ctr2Lo at top bit 183 (was `slli a5, a2, 50`) |
| sign | 590 | 0x1938 | `srli a5, a2, 14` (00e65793) | `srli a5, a2, 9` (00965793) | ctr2Lo: its bits above top bit 191 (was `srli a5, a2, 14`) |
| sign | 591 | 0x193c | `slli a6, a3, 6` (00669813) | `slli a6, a3, 11` (00b69813) | ctr3 at top bit 203 (was `slli a6, a3, 6`) |
| sign | 610 | 0x1988 | `sd a5, 48(t0)` (02f2b823) | `jal zero, -1064` (bd9ff06f) | the top's last word has 33 bits: limbs 6 and 7 stored by the shim (was `sd a5, 48(t0)`) |
| sign | 612 | 0x1990 | `addi t1, t1, -1736` (93830313) | `addi t1, t1, -1728` (94030313) | tail-zero loop from limb 8 (limb 7 written by the shim) (was `addi t1, t1, -1736`) |
| sign | 652 | 0x1a30 | `addi s0, s0, -1242` (b2640413) | `addi s0, s0, -1244` (b2440413) | tail at wire byte 2772 (was `addi s0, s0, -1242`) |
| verify | 0 | 0x1000 | `jal ra, +1708` (6ac000ef) | `jal ra, +1256` (4e8000ef) | entry: through the sp shim (ra = 0x1004; unpack_sig returns to word 1) (was `jal ra, unpack_sig`) |
| verify | 313 | 0x14e4 | `lui t0, 0x1` (000012b7) | `jal zero, +3580` (5fd0006f) | wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`) |
| verify | 314 | 0x14e8 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (N's initial sp) first (was `addi t0, t0, 64`) |
| verify | 315 | 0x14ec | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -848` (cb010113) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (N's initial sp) first (was `ld t3, 0(t0)`) |
| verify | 316 | 0x14f0 | `ld t4, 8(t0)` (0082be83) | `jal zero, +444` (1bc0006f) | entry shim: tail-jump to unpack_sig (returns to 0x1004) (was `ld t4, 8(t0)`) |
| verify | 317 | 0x14f4 | `slli t4, t4, 3` (003e9e93) | `lui t6, 0x2` (00002fb7) | unpack ctr3 shim: limb 7 holds top bit 224 (was `slli t4, t4, 3`) |
| verify | 318 | 0x14f8 | `srli t4, t4, 3` (003ede93) | `ld t6, -1736(t6)` (938fbf83) | unpack ctr3 shim: limb 7 (0 or 1 after the range check) (was `srli t4, t4, 3`) |
| verify | 319 | 0x14fc | `ld t1, 16(t0)` (0102b303) | `slli t6, t6, 21` (015f9f93) | unpack ctr3 shim (was `ld t1, 16(t0)`) |
| verify | 320 | 0x1500 | `ld t2, 24(t0)` (0182b383) | `or t5, t5, t6` (01ff6f33) | unpack ctr3 shim (was `ld t2, 24(t0)`) |
| verify | 321 | 0x1504 | `addi t5, zero, 5` (00500f13) | `jal zero, +868` (3640006f) | unpack ctr3 shim: back to the store of ctr3 (was `addi t5, zero, 5`) |
| verify | 436 | 0x16d0 | `addi s0, s0, -1242` (b2640413) | `addi s0, s0, -1244` (b2440413) | tail at wire byte 2772 (was `addi s0, s0, -1242`) |
| verify | 480 | 0x1780 | `addi t0, t0, -1736` (93828293) | `addi t0, t0, -1728` (94028293) | range check: the OR loop from limb 8 (was `addi t0, t0, -1736`) |
| verify | 481 | 0x1784 | `addi t1, t0, 104` (06828313) | `addi t1, t0, 96` (06028313) | range check: to limb 19 (was `addi t1, t0, 104`) |
| verify | 483 | 0x178c | `srli t2, t2, 28` (01c3d393) | `srli t2, t2, 1` (0013d393) | range check: top < 2^225 (limb 7 above bit 0) (was `srli t2, t2, 28`) |
| verify | 504 | 0x17e0 | `andi s5, t1, 7` (00737a93) | `andi s5, t1, 255` (0ff37a93) | remMid 8 bits (was `andi s5, t1, 7`) |
| verify | 505 | 0x17e4 | `srli t5, t1, 3` (00335f13) | `srli t5, t1, 8` (00835f13) | salt at top bit 8 (was `srli t5, t1, 3`) |
| verify | 506 | 0x17e8 | `slli t6, t2, 61` (03d39f93) | `slli t6, t2, 56` (03839f93) | salt at top bit 8 (was `slli t6, t2, 61`) |
| verify | 511 | 0x17fc | `srli t5, t2, 3` (0033df13) | `srli t5, t2, 8` (0083df13) | salt at top bit 8 (was `srli t5, t2, 3`) |
| verify | 512 | 0x1800 | `slli t6, t3, 61` (03de1f93) | `slli t6, t3, 56` (038e1f93) | salt at top bit 8 (was `slli t6, t3, 61`) |
| verify | 515 | 0x180c | `srli t5, t3, 3` (003e5f13) | `srli t5, t3, 8` (008e5f13) | salt bit 128 at top bit 136 (was `srli t5, t3, 3`) |
| verify | 520 | 0x1820 | `srli t5, t3, 4` (004e5f13) | `srli t5, t3, 9` (009e5f13) | ctr0 at top bit 137 (was `srli t5, t3, 4`) |
| verify | 524 | 0x1830 | `srli t5, t3, 27` (01be5f13) | `srli t5, t3, 32` (020e5f13) | ctr1 at top bit 160 (was `srli t5, t3, 27`) |
| verify | 528 | 0x1840 | `srli t5, t3, 50` (032e5f13) | `srli t5, t3, 55` (037e5f13) | ctr2Lo at top bit 183 (was `srli t5, t3, 50`) |
| verify | 529 | 0x1844 | `andi t6, t4, 63` (03feff93) | `andi t6, t4, 2047` (7ffeff93) | ctr2Lo: its bits in limb 6 (was `andi t6, t4, 63`) |
| verify | 530 | 0x1848 | `slli t6, t6, 14` (00ef9f93) | `slli t6, t6, 9` (009f9f93) | ctr2Lo: after its bits in the third word (was `slli t6, t6, 14`) |
| verify | 535 | 0x185c | `srli t5, t4, 6` (006edf13) | `srli t5, t4, 11` (00bedf13) | ctr3 at top bit 203: 21 bits from limb 6 (was `srli t5, t4, 6`) |
| verify | 536 | 0x1860 | `slli t5, t5, 42` (02af1f13) | `jal zero, -876` (c95ff06f) | ctr3: its last bit from limb 7 (shim) (was `slli t5, t5, 42`) |
| verify | 551 | 0x189c | `addi t3, zero, 171` (0ab00e13) | `addi t3, zero, 169` (0a900e13) | 169 middle bytes (was `addi t3, zero, 171`) |
| verify | 558 | 0x18b8 | `sb s5, 171(t1)` (0b5305a3) | `sb s5, 169(t1)` (0b5304a3) | remMid = MIDBUF byte 169 (was `sb s5, 171(t1)`) |
| verify | 588 | 0x1930 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 5: P (was `addi s5, zero, 13`) |
| verify | 592 | 0x1940 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 15: P (was `addi s5, zero, 13`) |
| verify | 596 | 0x1950 | `addi s5, zero, 12` (00c00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 25: P (was `addi s5, zero, 12`) |
| verify | 600 | 0x1960 | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 15` (00f00a93) | carried slot 34: P (was `addi s5, zero, 11`) |

Appended: `dense_eval` and its labels, 130 words, at sign word 1654 (0x29d8) and verify word 1208 (0x22e0); the same 130 words in both images.

| Legacy data offset | Address | Layer | Field | Old | New |
|---|---|---|---|---|---|
| +32 | 0xfffcd0 | 0 | T*C low word | 0xb | 0xc28af207319e0000 |
| +40 | 0xfffcd8 | 0 | T*C high word | 0xa | 0x6adb0f5b48e03175 |
| +48 | 0xfffce0 | 0 | count table base address | 0xce583bb812d37b3 | 0xfc5df0 |
| +56 | 0xfffce8 | 0 | split table base address | 0x4cc787565a5a99 | 0xfd0b90 |
| +64 | 0xfffcf0 | 0 | count row stride (bytes) | 0x10 | 0xe78 |
| +72 | 0xfffcf8 | 0 | u0 (low 32 bits) | m << 32 | 0x200 | 0x1a10000002e |
| +80 | 0xfffd00 | 0 | S (target sum) | 0x1fb | 0x1fc |
| +88 | 0xfffd08 | 0 | P (dense label width) | 0xd | 0xf |
| +160 | 0xfffd50 | 1 | T*C low word | 0xb | 0xc28af207319e0000 |
| +168 | 0xfffd58 | 1 | T*C high word | 0xa | 0x6adb0f5b48e03175 |
| +176 | 0xfffd60 | 1 | count table base address | 0xce583bb812d37b3 | 0xfd25a0 |
| +184 | 0xfffd68 | 1 | split table base address | 0x4cc787565a5a99 | 0xfdd340 |
| +192 | 0xfffd70 | 1 | count row stride (bytes) | 0x10 | 0xe78 |
| +200 | 0xfffd78 | 1 | u0 (low 32 bits) | m << 32 | 0x200 | 0x1a10000002e |
| +208 | 0xfffd80 | 1 | S (target sum) | 0x1fb | 0x1fc |
| +216 | 0xfffd88 | 1 | P (dense label width) | 0xd | 0xf |
| +288 | 0xfffdd0 | 2 | T*C low word | 0xa | 0xdaa946c847f20000 |
| +296 | 0xfffdd8 | 2 | T*C high word | 0xa | 0x7f2912aaedfd9449 |
| +304 | 0xfffde0 | 2 | count table base address | 0x26d533a4acd9559 | 0xfded50 |
| +312 | 0xfffde8 | 2 | split table base address | 0x26d533a4acd9559 | 0xfec430 |
| +320 | 0xfffdf0 | 2 | count row stride (bytes) | 0x40 | 0x11e8 |
| +328 | 0xfffdf8 | 2 | u0 (low 32 bits) | m << 32 | 0x40 | 0x1d700000032 |
| +344 | 0xfffe08 | 2 | P (dense label width) | 0xc | 0xf |
| +416 | 0xfffe50 | 3 | T*C low word | 0x9 | 0x1b18aa4e21910000 |
| +424 | 0xfffe58 | 3 | T*C high word | 0xa | 0x96812d9a7bd410b3 |
| +432 | 0xfffe60 | 3 | count table base address | 0x7df37c6dfc47a5 | 0xfee1a0 |
| +440 | 0xfffe68 | 3 | split table base address | 0x21f2a089a4ff4f79 | 0xffcbb8 |
| +448 | 0xfffe70 | 3 | count row stride (bytes) | 0x200 | 0x1548 |
| +456 | 0xfffe78 | 3 | u0 (low 32 bits) | m << 32 | 0x4 | 0x20f0000009a |
| +472 | 0xfffe88 | 3 | P (dense label width) | 0xb | 0xf |
<!-- END patches -->

## 5 · `dense_eval` (src/f5d_dense.s, unchanged from the earlier version)

- Interface, N's: in a0 layer, a1 signer flag, a2 target; out a0 1 / 0, a1 label / 0; digits d[c] at 0x1500 + 8 c
  (written only when a0 = 1); reads HOUT, the layer row, the tables. Registers changed: t0..t6, a0, a1, a3..a7;
  a2, ra, sp, gp, tp, s0..s11 kept; no stack. Write footprint [0x1500, 0x1500 + 8 L). Both callers of the old entry
  0x1550 in sign (`ht_sign` and N's `gc_l3`) reach it through the jump at that word.
- Order of work: as before (CH/f5/asm/LAYOUT.md section 5).
- Cycles, including the entry jump and the return: a valid word at most `692 + 12 ceil(log2 m) + 12 (L - 2) + 6 s`
  = **4,088 / 4,088 / 4,760 / 6,032** for layers 0..3 (m = 417, 417, 471, 527); a rejected word at most 46.
  MEASURED maxima (unit_dense.py, 5,140 answers on the verify image): 4,009 / 4,009 / 4,680 / 5,937 valid,
  43 rejected.

## 6 · Write footprint per routine (written by footprint_f5d.py)

<!-- BEGIN footprint -->
| Image | Routine | Bytes written (union over the runs; spans per region) |
|---|---|---|
| sign | `bgs_build_owner` | HBUF/HOUT [0x1000, 0x1060), OSTACK [0x1d00, 0x1d78), NARR [0x2000, 0x2618), stack [0xfffbd0, 0xfffc60) |
| sign | `bgs_sign` | CLAIM [0x1080, 0x10a0), NARR [0x30c0, 0x3178), ROW_A [0x4000, 0x5ff8), ROW_B [0x6000, 0x7ff8), TOP [0x8000, 0x83f8), stack [0xfffc60, 0xfffca0) |
| sign | `bit_put` | MIDBUF [0x1800, 0x18ac) |
| sign | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffc70, 0xfffca0) |
| sign | `dense_eval` | WOTS_DIG [0x1500, 0x15b0) |
| sign | `gc_gx` | DIG [0x1060, 0x1068) |
| sign | `gc_l3` | HBUF/HOUT [0x1000, 0x1060), CTRS [0x10d8, 0x10e0), AUTH0 [0x1a00, 0x1a18), NARR [0x3520, 0x3618) |
| sign | `gc_tb` | GC_TOPTABLE [0x20040, 0x23ff8) |
| sign | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `ht_sign` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), CTRS [0x10c0, 0x10d8), AUTH0 [0x1a00, 0x1a18), MSTACK [0x1b00, 0x1c38), NARR [0x3180, 0x3518), stack [0xfffc30, 0xfffc98) |
| sign | `muladd_u32` | TAIL [0x1900, 0x19a0) |
| sign | `pack_sig` | sig [0xa7b, 0xb24), MIDBUF [0x1800, 0x18c0), TAIL [0x1900, 0x19a0), stack [0xfffc70, 0xfffcb0) |
| sign | `ps_top_shim` | TAIL [0x1930, 0x1940) |
| sign | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `start` | HBUF/HOUT/DIG [0x1000, 0x1080), SALT [0x10a0, 0x10b8) |
| sign | `store_le_bytes` | sig [0x50, 0xb74) |
| sign | `unrank_shape` | DIGS [0x1200, 0x14e0) |
| sign | `wots_leaf_sign` | HBUF/HOUT [0x1000, 0x1060), WBUF [0x1600, 0x1780), NARR [0x2620, 0x30b8), stack [0xfffbc0, 0xfffc18) |
| verify | `bgs_verify` | CLAIM [0x1080, 0x10a0), stack [0xfffc40, 0xfffca8) |
| verify | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffc70, 0xfffca0) |
| verify | `dense_eval` | WOTS_DIG [0x1500, 0x15b0) |
| verify | `divmod_u32` | TAIL [0x1900, 0x19a0) |
| verify | `gc_hook` | DIG [0x1060, 0x1068), NARR [0x3600, 0x3608) |
| verify | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `ht_verify` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), WBUF [0x1600, 0x1780), stack [0xfffc40, 0xfffca0) |
| verify | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `start` | HBUF [0x1000, 0x1040), DIG [0x1060, 0x1080) |
| verify | `unpack_sig` | SALT [0x10a0, 0x10b8), CTRS [0x10c0, 0x10e0), MIDBUF [0x1800, 0x18c0), TAIL [0x1900, 0x19a0), NARR [0x2000, 0x3620), stack [0xfffc70, 0xfffcb0) |
| verify | `unrank_shape` | DIGS [0x1200, 0x14e0) |

Runs: sign honest: exit 0, 3679465 blocks, lowest sp 0xfffbc0; verify honest: exit 0, 2339 blocks, lowest sp 0xfffc40; verify tail out of range: exit 1, 0 blocks, lowest sp 0xfffc70; verify salt bit 0 (message gate or later): exit 1, 447 blocks, lowest sp 0xfffc40; verify ctr0 + 1: exit 1, 2339 blocks, lowest sp 0xfffc40; verify forced X = 0 at layer 3: exit 1, 1799 blocks, lowest sp 0xfffc40; verify chain 130 bit 0: exit 1, 2339 blocks, lowest sp 0xfffc40.
<!-- END footprint -->
