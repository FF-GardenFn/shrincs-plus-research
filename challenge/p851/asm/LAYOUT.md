# LAYOUT: the 2,851-byte dense images on accepted tree 76f70a6ac409 (pull request 483)

Regenerating the images from the accepted tree (organizer master 76f70a6ac409) reproduced the prepared images
with identical results. The images were run and measured (`test_p851.py`, `footprint_f5d.py`, `plant_p851.py`). Every number comes from
`params.py`; the port design is authoritative. Built the same way as the
2,852 images (`../../p852/asm/LAYOUT.md`):
- `tables.py`: the tables and the legacy-data patch;
- `mk_src.py`: the patched sources, with lines marked PATCH and every patched word's 483 text checked;
- `build_f5d.py`: `build/f5d_*`, and sections 1, 2 and 4 below.

## 1 · Images (written by build_f5d.py)

<!-- BEGIN images -->
| Image | Code | Data | Bytes |
|---|---|---|---|
| keygen | 208 words, identical to the base image | none (sp = 2^24) | 832 |
| sign | 2,025 words = the base image's 1,895 (12 words patched) + `dense_eval` 130 at word 1,895 (0x2d9c) | 238,080 | 246,180 |
| verify | 1,595 words = the base image's 1,465 (13 words patched) + `dense_eval` 130 at word 1,465 (0x26e4) | 238,080 | 244,460 |

A = 832 + 246,180 + 244,460 = **491,472**; every image is below 2^20 bytes.
<!-- END images -->

No existing word moved: every label of 483's AutoLayout.lean keeps its address (checked by build_f5d.py). That
includes 483's `pack_sig2` (sign word 1654), `sym_horner` (1878) and `unpack_sig2` (verify word 1208), whose
addresses its proofs hard-code, and the gate-carry stubs. `dense_eval` follows 483's last code word in each image
(sign word 1895, verify word 1465); the same 130 words in both, unchanged from the 2,852 port.

## 2 · Data (sign and verify)

`dataBase = 16 floor((2^24 - D) / 16)`. Data = `denseTables ++ List.replicate (8 + 4096) 0 ++ rodataBytes` (483's
848 bytes at 0xfffcb0, its counter caps in field 13 kept). Per-layer table shapes as in the 2,852 port.

<!-- BEGIN data -->
| Range | Bytes | Content |
|---|---|---|
| [0xfc5e00, 0xffeca8) | 233,128 | the dense tables, layers 0, 1, 2, 3, each: count block, then split block |
| [0xffeca8, 0xffecb0) | 8 | zero (pad) |
| [0xffecb0, 0xfffcb0) | 4,096 | zero: the stack room |
| [0xfffcb0, 0x1000000) | 848 | the base image's legacy bytes at their old address, 29 dwords changed (section 4) |

D = 238,080 bytes; data base 0xfc5e00.

| Layer | Rows | Columns | count_base | Stride | split_base | u0..u1 (m) | Bytes |
|---|---|---|---|---|---|---|---|
| 0 | 12 (i = 0..11) | 463 (j = 0..462) | 0xfc5e00 | 3,704 | 0xfd0ba0 | 45..462 (418) | 44,448 + 6,688 = 51,136 |
| 1 | 12 (i = 0..11) | 463 (j = 0..462) | 0xfd25c0 | 3,704 | 0xfdd360 | 46..462 (417) | 44,448 + 6,672 = 51,120 |
| 2 | 12 (i = 0..11) | 573 (j = 0..572) | 0xfded70 | 4,584 | 0xfec450 | 52..520 (469) | 55,008 + 7,504 = 62,512 |
| 3 | 11 (i = 0..10) | 681 (j = 0..680) | 0xfee1a0 | 5,448 | 0xffcbb8 | 154..680 (527) | 59,928 + 8,432 = 68,360 |
<!-- END data -->

## 3 · Entry, stack, and what is never written

<!-- BEGIN facts -->
| Fact (sign and verify unless named) | Value |
|---|---|
| data base = the loader's initial sp (measured at pc 0x1000: sign 0xfc5e00, verify 0xfc5e00) | 0xfc5e00 |
| data: 238,080 bytes | first byte 0xfc5e00, last byte 0xffffff |
| layer 0 counts (12 x 463 words) | first byte 0xfc5e00, last byte 0xfd0b9f |
| layer 0 split prefixes (418 x 16 bytes) | first byte 0xfd0ba0, last byte 0xfd25bf |
| layer 1 counts (12 x 463 words) | first byte 0xfd25c0, last byte 0xfdd35f |
| layer 1 split prefixes (417 x 16 bytes) | first byte 0xfdd360, last byte 0xfded6f |
| layer 2 counts (12 x 573 words) | first byte 0xfded70, last byte 0xfec44f |
| layer 2 split prefixes (469 x 16 bytes) | first byte 0xfec450, last byte 0xfee19f |
| layer 3 counts (11 x 681 words) | first byte 0xfee1a0, last byte 0xffcbb7 |
| layer 3 split prefixes (527 x 16 bytes) | first byte 0xffcbb8, last byte 0xffeca7 |
| all tables | [0xfc5e00, 0xffeca8): first 0xfc5e00, last 0xffeca7 |
| pad (8 zero bytes) | first 0xffeca8, last 0xffecaf |
| stack room (4,096 zero bytes) | first 0xffecb0, last 0xfffcaf |
| legacy bytes (848) | first 0xfffcb0, last 0xffffff |
| sp at pc 0x1004 (measured: sign 0xfffcb0, after the shim and gc_tb; verify 0xfffcb0, after the shim and unpack_sig2) | 0xfffcb0 |
| deepest sp, sign (measured, honest signature) | 0xfffbc0 (240 bytes below 0xfffcb0) |
| deepest sp, verify (measured, honest and five rejected) | 0xfffc40 (112 bytes below 0xfffcb0) |
| keygen (no data): sp = 0x1000000 at entry | no instruction writes sp: no stack use (measured) |
| margin: deepest sp minus the stack room's first byte | sign 3,856 bytes, verify 3,984 bytes |
<!-- END facts -->

- **Entry shims**:
  - **Sign:** unchanged from the 2,852 port. Word 0 is `jal ra, sg_entry_shim`; words 341..343 are `lui sp,
    0x1000; addi sp, sp, -848; jal zero, gc_tb`. 483 does not touch sign word 0 or the old decoder body.
  - **Verify:** word 0 (483: `jal ra, unpack_sig2`) becomes `jal ra, vf_entry_shim`. Words 314..316 are `lui sp,
    0x1000; addi sp, sp, -848; jal zero, unpack_sig2`; ra = 0x1004 as 483's word 0 left it.
  - `unpack_sig2` and `pack_sig2` keep their frames at 0xfffc70 (DATA_BASE - 64), inside the stack room.
- **Dropped from the 2,852 port:**
  - the two top-limb shims (`ps_top_shim`, `us_c3_shim`). 483's codec works on 48 limbs, and its topBits field (204
    bits) ends inside limb 6.
  - every patch in the old `pack_sig` / `unpack_sig`, which are dead code in 483.
- **Never written** (measurement outstanding in this layout estimate): 483's pack and unpack write the limbs [0x3800, 0x3980), NARR,
  MIDBUF and the stack frames, all below the tables or inside the stack room (port map section 4, item 8).

## 4 · Patched words and data (written by build_f5d.py)

Changed legacy dwords, per layer row (0xfffcb0 + 128 l):
- fields +32 / +40 (T·C), +48 (count base), +56 (split base), +64 (row stride), +72 (u0 | m << 32) and +88 (P = 15);
- +80 (the target sum) on layer 1 only: 508 (483: 507). Layers 0, 2 and 3 keep 483's 507, 624 and 834.

483's counter caps (+104) are untouched. The 15 words in 483's routines (port map section 4) are: the carried P in
`pack_sig2` and `unpack_sig2`, the middle bytes (59), the leftover byte (MIDBUF byte 59), the tail address (wire
byte 2662) and the canonical-tail shift (limb 6 >> 12).

Left unchanged on purpose (mk_src.py checks their text):
- slot 41's P = 16 (sign 1705, verify 1385);
- the leftover bits' shift (sign 1806 `slli t0, s5, 9`, verify 1323 `srli s5, t4, 9`). The leftover field sits at
  topBits 201.., so these shifts do not move.

<!-- BEGIN patches -->
| Image | Word | pc | Old | New | Why |
|---|---|---|---|---|---|
| sign | 0 | 0x1000 | `jal ra, +5892` (704010ef) | `jal ra, +1364` (554000ef) | entry: through the sp shim, which tail-jumps to gc_tb (ra = 0x1004 as in the base) (was `jal ra, gc_tb`) |
| sign | 340 | 0x1550 | `lui t0, 0x1` (000012b7) | `jal zero, +6220` (04d0106f) | wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`) |
| sign | 341 | 0x1554 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (the base's initial sp) first (was `addi t0, t0, 64`) |
| sign | 342 | 0x1558 | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -848` (cb010113) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (the base's initial sp) first (was `ld t3, 0(t0)`) |
| sign | 343 | 0x155c | `ld t4, 8(t0)` (0082be83) | `jal zero, +4520` (1a80106f) | entry shim: the base's word 0 called gc_tb; gc_tb returns to word 1 (was `ld t4, 8(t0)`) |
| sign | 1693 | 0x2a74 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | pack_sig2: carried slot 5: P (was `addi s5, zero, 13`) |
| sign | 1696 | 0x2a80 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | pack_sig2: carried slot 15: P (was `addi s5, zero, 13`) |
| sign | 1699 | 0x2a8c | `addi s5, zero, 12` (00c00a93) | `addi s5, zero, 15` (00f00a93) | pack_sig2: carried slot 25: P (was `addi s5, zero, 12`) |
| sign | 1702 | 0x2a98 | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 15` (00f00a93) | pack_sig2: carried slot 34: P (was `addi s5, zero, 11`) |
| sign | 1759 | 0x2b7c | `addi t3, zero, 60` (03c00e13) | `addi t3, zero, 59` (03b00e13) | pack_sig2: 59 middle bytes (was `addi t3, zero, 60`) |
| sign | 1766 | 0x2b98 | `lbu s5, 60(t0)` (03c2ca83) | `lbu s5, 59(t0)` (03b2ca83) | pack_sig2: leftover middle bits = MIDBUF byte 59 (was `lbu s5, 60(t0)`) |
| sign | 1852 | 0x2cf0 | `addi s0, s0, -1353` (ab740413) | `addi s0, s0, -1354` (ab640413) | pack_sig2: tail at wire byte 2662 (was `addi s0, s0, -1353`) |
| verify | 0 | 0x1000 | `jal ra, +4832` (2e0010ef) | `jal ra, +1256` (4e8000ef) | entry: through the sp shim (ra = 0x1004; unpack_sig2 returns to word 1) (was `jal ra, unpack_sig2`) |
| verify | 313 | 0x14e4 | `lui t0, 0x1` (000012b7) | `jal zero, +4608` (2000106f) | wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`) |
| verify | 314 | 0x14e8 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (the base's initial sp) first (was `addi t0, t0, 64`) |
| verify | 315 | 0x14ec | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -848` (cb010113) | entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (the base's initial sp) first (was `ld t3, 0(t0)`) |
| verify | 316 | 0x14f0 | `ld t4, 8(t0)` (0082be83) | `jal zero, +3568` (5f10006f) | entry shim: tail-jump to unpack_sig2 (returns to 0x1004) (was `ld t4, 8(t0)`) |
| verify | 1217 | 0x2304 | `addi s0, s0, -1353` (ab740413) | `addi s0, s0, -1354` (ab640413) | unpack_sig2: tail at wire byte 2662 (was `addi s0, s0, -1353`) |
| verify | 1270 | 0x23d8 | `srli t2, t2, 15` (00f3d393) | `srli t2, t2, 12` (00c3d393) | unpack_sig2: canonical tail, topBits < 2^204 (limb 6 >> 12) (was `srli t2, t2, 15`) |
| verify | 1339 | 0x24ec | `addi t3, zero, 60` (03c00e13) | `addi t3, zero, 59` (03b00e13) | unpack_sig2: 59 middle bytes (was `addi t3, zero, 60`) |
| verify | 1346 | 0x2508 | `sb s5, 60(t1)` (03530e23) | `sb s5, 59(t1)` (03530da3) | unpack_sig2: leftover middle bits = MIDBUF byte 59 (was `sb s5, 60(t1)`) |
| verify | 1373 | 0x2574 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | unpack_sig2: carried slot 5: P (was `addi s5, zero, 13`) |
| verify | 1376 | 0x2580 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | unpack_sig2: carried slot 15: P (was `addi s5, zero, 13`) |
| verify | 1379 | 0x258c | `addi s5, zero, 12` (00c00a93) | `addi s5, zero, 15` (00f00a93) | unpack_sig2: carried slot 25: P (was `addi s5, zero, 12`) |
| verify | 1382 | 0x2598 | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 15` (00f00a93) | unpack_sig2: carried slot 34: P (was `addi s5, zero, 11`) |

Appended: `dense_eval` and its labels, 130 words, at sign word 1895 (0x2d9c) and verify word 1465 (0x26e4); the same 130 words in both images.

| Legacy data offset | Address | Layer | Field | Old | New |
|---|---|---|---|---|---|
| +32 | 0xfffcd0 | 0 | T*C low word | 0xb | 0x21cf5e77bc9e0000 |
| +40 | 0xfffcd8 | 0 | T*C high word | 0xa | 0x6c44ca39b026f2a4 |
| +48 | 0xfffce0 | 0 | count table base address | 0xce583bb812d37b3 | 0xfc5e00 |
| +56 | 0xfffce8 | 0 | split table base address | 0x4cc787565a5a99 | 0xfd0ba0 |
| +64 | 0xfffcf0 | 0 | count row stride (bytes) | 0x10 | 0xe78 |
| +72 | 0xfffcf8 | 0 | u0 (low 32 bits) | m << 32 | 0x200 | 0x1a20000002d |
| +88 | 0xfffd08 | 0 | P (dense label width) | 0xd | 0xf |
| +160 | 0xfffd50 | 1 | T*C low word | 0xb | 0xc28af207319e0000 |
| +168 | 0xfffd58 | 1 | T*C high word | 0xa | 0x6adb0f5b48e03175 |
| +176 | 0xfffd60 | 1 | count table base address | 0xce583bb812d37b3 | 0xfd25c0 |
| +184 | 0xfffd68 | 1 | split table base address | 0x4cc787565a5a99 | 0xfdd360 |
| +192 | 0xfffd70 | 1 | count row stride (bytes) | 0x10 | 0xe78 |
| +200 | 0xfffd78 | 1 | u0 (low 32 bits) | m << 32 | 0x200 | 0x1a10000002e |
| +208 | 0xfffd80 | 1 | S (target sum) | 0x1fb | 0x1fc |
| +216 | 0xfffd88 | 1 | P (dense label width) | 0xd | 0xf |
| +288 | 0xfffdd0 | 2 | T*C low word | 0xa | 0xcb70a04995160000 |
| +296 | 0xfffdd8 | 2 | T*C high word | 0xa | 0x7b4de7721fddadf6 |
| +304 | 0xfffde0 | 2 | count table base address | 0x26d533a4acd9559 | 0xfded70 |
| +312 | 0xfffde8 | 2 | split table base address | 0x26d533a4acd9559 | 0xfec450 |
| +320 | 0xfffdf0 | 2 | count row stride (bytes) | 0x40 | 0x11e8 |
| +328 | 0xfffdf8 | 2 | u0 (low 32 bits) | m << 32 | 0x40 | 0x1d500000034 |
| +344 | 0xfffe08 | 2 | P (dense label width) | 0xc | 0xf |
| +416 | 0xfffe50 | 3 | T*C low word | 0x9 | 0x1b18aa4e21910000 |
| +424 | 0xfffe58 | 3 | T*C high word | 0xa | 0x96812d9a7bd410b3 |
| +432 | 0xfffe60 | 3 | count table base address | 0x7df37c6dfc47a5 | 0xfee1a0 |
| +440 | 0xfffe68 | 3 | split table base address | 0x21f2a089a4ff4f79 | 0xffcbb8 |
| +448 | 0xfffe70 | 3 | count row stride (bytes) | 0x200 | 0x1548 |
| +456 | 0xfffe78 | 3 | u0 (low 32 bits) | m << 32 | 0x4 | 0x20f0000009a |
| +472 | 0xfffe88 | 3 | P (dense label width) | 0xb | 0xf |
<!-- END patches -->

## 5 · `dense_eval`

The 130 words of the 2,852 port, at sign word 1895 and verify word 1465. It is entered from the first word of
483's `wots_eval_digest` (sign 340, verify 313), whose words 483 left as in N.
- It reads HOUT itself with the radix-5 digest parse. 483 keeps that parse for the WOTS digest (its
  `digestNodeM` / `merkleWords`); only the chain and Merkle node maps went to radix 155.
- Cycle bound from the decoder formula: `denseEvalCycles` 4,082 / 4,088 / 4,772 / 6,032 (port map section 6).

## 6 · Write footprint per routine

<!-- BEGIN footprint -->
| Image | Routine | Bytes written (union over the runs; spans per region) |
|---|---|---|
| sign | `bgs_build_owner` | HBUF/HOUT [0x1000, 0x1060), OSTACK [0x1d00, 0x1d78), NARR [0x2000, 0x2618), stack [0xfffbd0, 0xfffc60) |
| sign | `bgs_sign` | CLAIM [0x1080, 0x10a0), NARR [0x30c0, 0x3178), ROW_A [0x4000, 0x5ff8), ROW_B [0x6000, 0x7ff8), TOP [0x8000, 0x83f8), stack [0xfffc60, 0xfffca0) |
| sign | `bit_put` | MIDBUF [0x1800, 0x183e) |
| sign | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffc70, 0xfffca0) |
| sign | `dense_eval` | WOTS_DIG [0x1500, 0x15b0) |
| sign | `gc_gx` | DIG [0x1060, 0x1068) |
| sign | `gc_l3` | HBUF/HOUT [0x1000, 0x1060), CTRS [0x10d8, 0x10e0), AUTH0 [0x1a00, 0x1a18), NARR [0x3520, 0x3618) |
| sign | `gc_tb` | GC_TOPTABLE [0x20040, 0x23ff8) |
| sign | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `ht_sign` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), CTRS [0x10c0, 0x10d8), AUTH0 [0x1a00, 0x1a18), MSTACK [0x1b00, 0x1c38), NARR [0x3180, 0x3518), stack [0xfffc30, 0xfffc98) |
| sign | `muladd_u32` | LIMBS [0x3800, 0x3980) |
| sign | `pack_sig2` | sig [0xa7b, 0xab6), MIDBUF [0x1800, 0x1870), LIMBS [0x3800, 0x3980), stack [0xfffc70, 0xfffcb0) |
| sign | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `start` | HBUF/HOUT/DIG [0x1000, 0x1080), SALT [0x10a0, 0x10b8) |
| sign | `store_le_bytes` | sig [0x50, 0xb73) |
| sign | `unrank_shape` | DIGS [0x1200, 0x14e0) |
| sign | `wots_leaf_sign` | HBUF/HOUT [0x1000, 0x1060), WBUF [0x1600, 0x1780), NARR [0x2620, 0x30b8), stack [0xfffbc0, 0xfffc18) |
| verify | `bgs_verify` | CLAIM [0x1080, 0x10a0), stack [0xfffc40, 0xfffca8) |
| verify | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffc70, 0xfffca0) |
| verify | `dense_eval` | WOTS_DIG [0x1500, 0x15b0) |
| verify | `divmod_u32` | LIMBS [0x3800, 0x3980) |
| verify | `gc_hook` | DIG [0x1060, 0x1068), NARR [0x3600, 0x3608) |
| verify | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `ht_verify` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), WBUF [0x1600, 0x1780), stack [0xfffc40, 0xfffca0) |
| verify | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `start` | HBUF [0x1000, 0x1040), DIG [0x1060, 0x1080) |
| verify | `unpack_sig2` | SALT [0x10a0, 0x10b8), CTRS [0x10c0, 0x10e0), MIDBUF [0x1800, 0x1870), NARR [0x2000, 0x3618), LIMBS [0x3800, 0x3980), stack [0xfffc70, 0xfffcb0) |
| verify | `unrank_shape` | DIGS [0x1200, 0x14e0) |

Runs: sign honest: exit 0, 3664691 blocks, lowest sp 0xfffbc0; verify honest: exit 0, 2338 blocks, lowest sp 0xfffc40; verify tail out of range: exit 1, 0 blocks, lowest sp 0xfffc70; verify salt bit 0 (message gate or later): exit 1, 881 blocks, lowest sp 0xfffc40; verify ctr0 bit 0 flipped: exit 1, 1314 blocks, lowest sp 0xfffc40; verify forced X = 0 at layer 3: exit 1, 1798 blocks, lowest sp 0xfffc40; verify chain 130 bit 0: exit 1, 2338 blocks, lowest sp 0xfffc40.
<!-- END footprint -->
