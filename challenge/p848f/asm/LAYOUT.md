# LAYOUT · the 2,848-byte dense images

The table generator supplies the layer fields and the data bytes; the assembly and image checks use the same
layout record. The generated Lean images define the tables from the counts and split prefixes.

## 1 · Images (written by build_f5d.py)

<!-- BEGIN images -->
| Image | Code | Data | Bytes |
|---|---|---|---|
| keygen | 211 words, identical to the base image | none (sp = 2^24) | 844 |
| sign | 1,822 words = the base image's 1,665 (14 words patched) + `dense_eval` 157 at word 1,665 (0x2a04) | 80,944 | 88,232 |
| verify | 1,368 words = the base image's 1,211 (14 words patched) + `dense_eval` 157 at word 1,211 (0x22ec) | 80,944 | 86,416 |

A = 844 + 88,232 + 86,416 = **175,492**; every image is below 2^20 bytes.
<!-- END images -->

No word of K moved: every label of K's AutoLayout keeps its address (checked).

## 2 · Data (sign and verify)

The 1,200 legacy bytes begin at `0xfffb50`. The layer rows remain at `0xfffb50 + 128 l`, with
L, s, P and the counter cap at +16, +80, +88 and +104. Each image stores the tables, alignment pad,
256 stack bytes, then the legacy bytes.

Let `z = i(w−1)`, `V = count_base + 32i`, and let `R` point to the payload of row i. At
`V−32, V−24, V−16, V−8` the directory stores `V+8z, V+8⌊z/2⌋, R−V, R+V+8z`.
The payload contains columns 0 through ⌊z/2⌋. A supported column j reads the word for
`min(j,z−j)`; a larger column returns zero. No descriptor or payload is stored for row 0.
The split length at +76 includes the implicit terminal prefix; only its predecessors occupy memory.

<!-- BEGIN data -->
| Range | Bytes | Content |
|---|---|---|
| [0xfec3d0, 0xfffa50) | 79,488 | the dense tables, layers 0, 1, 2, 3, each: count block, then split block |
| [0xfffa50, 0xfffa50) | 0 | zero (pad) |
| [0xfffa50, 0xfffb50) | 256 | zero: the stack room |
| [0xfffb50, 0x1000000) | 1200 | the base image's legacy bytes at their old address, 28 dwords changed (section 4) |

D = 80,944 bytes; data base 0xfec3d0.

| Layer | Rows | Stored columns in row i | count_base | Stride | split_base | u0..u1 (stored prefixes) | Bytes |
|---|---|---|---|---|---|---|---|
| 0 | 12 (i = 1..12) | 0..⌊i·35/2⌋ | 0xfec3d0 | 32 | 0xfef040 | 26..385 (359) | 11,376 + 5,744 = 17,120 |
| 1 | 11 (i = 1..11) | 0..⌊i·41/2⌋ | 0xff06b0 | 32 | 0xff3298 | 43..451 (408) | 11,240 + 6,528 = 17,768 |
| 2 | 11 (i = 1..11) | 0..⌊i·50/2⌋ | 0xff4c18 | 32 | 0xff8160 | 38..500 (462) | 13,640 + 7,392 = 21,032 |
| 3 | 10 (i = 1..10) | 0..⌊i·68/2⌋ | 0xff9e40 | 32 | 0xffda40 | 167..680 (513) | 15,360 + 8,208 = 23,568 |
<!-- END data -->

## 3 · Entry, stack, and what is never written

<!-- BEGIN facts -->
| Fact (sign and verify unless named) | Value |
|---|---|
| data base = the loader's initial sp (measured at pc 0x1000: sign 0xfec3d0, verify 0xfec3d0) | 0xfec3d0 |
| data: 80,944 bytes | first byte 0xfec3d0, last byte 0xffffff |
| layer 0 counts (12 x 421 words) | first byte 0xfec3d0, last byte 0xfef03f |
| layer 0 split prefixes (360 x 16 bytes) | first byte 0xfef040, last byte 0xff06af |
| layer 1 counts (11 x 452 words) | first byte 0xff06b0, last byte 0xff3297 |
| layer 1 split prefixes (409 x 16 bytes) | first byte 0xff3298, last byte 0xff4c17 |
| layer 2 counts (11 x 551 words) | first byte 0xff4c18, last byte 0xff815f |
| layer 2 split prefixes (463 x 16 bytes) | first byte 0xff8160, last byte 0xff9e3f |
| layer 3 counts (10 x 681 words) | first byte 0xff9e40, last byte 0xffda3f |
| layer 3 split prefixes (514 x 16 bytes) | first byte 0xffda40, last byte 0xfffa4f |
| all tables | [0xfec3d0, 0xfffa50): first 0xfec3d0, last 0xfffa4f |
| pad (0 zero bytes) | first 0xfffa50, last 0xfffa4f |
| stack room (256 zero bytes) | first 0xfffa50, last 0xfffb4f |
| legacy bytes (848) | first 0xfffb50, last 0xffffff |
| sp at pc 0x1004 (measured: sign 0xfffb50, after the shim and gc_tb; verify 0xfffb50, after the shim and unpack_sig) | 0xfffb50 |
| deepest sp, sign (measured, honest signature) | 0xfffa60 (240 bytes below 0xfffb50) |
| deepest sp, verify (measured, honest and five rejected) | 0xfffae0 (112 bytes below 0xfffb50) |
| keygen (no data): sp = 0x1000000 at entry | no instruction writes sp: no stack use (measured) |
| margin: deepest sp minus the stack room's first byte | sign 16 bytes, verify 144 bytes |
<!-- END facts -->

- **Entry shims** (in the dead body of K's `wots_eval_digest`):
  - **Sign:** word 0 (K: `jal ra, gc_tb`) becomes `jal ra, sg_entry_shim`. Words 345..347 are `lui sp, 0x1000;
    addi sp, sp, -1200; jal zero, gc_tb`.
  - **Verify:** word 0 (K: `jal ra, unpack_sig`) becomes `jal ra, vf_entry_shim`. Words 318..320 are `lui sp,
    0x1000; addi sp, sp, -1200; jal zero, unpack_sig`.
- **Decoder entry:** sign word 344 (0x1560) and verify word 317 (0x14f4) become `jal zero, dense_eval`.
- **Stack:** K's frames stay where K put them: WL_SP_FRAME 0xfffa60 and HS_SP_FRAME 0xfffad0 lie inside the stack
  room [0xfffa50, 0xfffb50), above the tables' end 0xfffa50.
- **Row values:** T·C (hi, lo) = (0x2a22b9dacc9ccef6, 0x554a0ff8785a0000), (0x42e367fae45bd76c, 0x2125f7b8c6c10000),
  (0x445c6cb16e910660, 0x1993701ed99a8000), (0x39d0c03bcc80b717, 0x78159dbff3bd0000). They agree with the
  independent rank calculation.
- **No top-limb shims.** With widths summing to 58, the 24 leftover middle bits, K's whole 244-bit top field, its
  tail routine and its canonical check stay as they are.

## 4 · Patched words and data (written by build_f5d.py)

Legacy dwords per row: +32/+40 (T·C), +48, +56, +64, +72 (the rank table fields) and +88 (P = 14, 15, 15, 14). No target
sum changes. In K's pack and unpack, 9 words each change: the four carried P, the middle copy count (100), the three
leftover byte offsets (100/101/102) and the tail address (2704). K's slot-41 P = 16 (sign 507, verify 606) and every
top-field word stay; mk_src.py checks their text.

<!-- BEGIN patches -->
| Image | Word | pc | Old | New | Why |
|---|---|---|---|---|---|
| sign | 0 | 0x1000 | `jal ra, +5936` (730010ef) | `jal ra, +1380` (564000ef) | entry: through the sp shim, which tail-jumps to gc_tb (ra = 0x1004 as in the base) (was `jal ra, gc_tb`) |
| sign | 344 | 0x1560 | `lui t0, 0x1` (000012b7) | `jal zero, +5284` (4a40106f) | wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`) |
| sign | 345 | 0x1564 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `addi t0, t0, 64`) |
| sign | 346 | 0x1568 | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -1200` (b5010113) | entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `ld t3, 0(t0)`) |
| sign | 347 | 0x156c | `ld t4, 8(t0)` (0082be83) | `jal zero, +4548` (1c40106f) | entry shim: the base's word 0 called gc_tb; gc_tb returns to word 1 (was `ld t4, 8(t0)`) |
| sign | 495 | 0x17bc | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 14` (00e00a93) | carried layer-0 slot: P (was `addi s5, zero, 13`) |
| sign | 498 | 0x17c8 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried layer-1 slot: P (was `addi s5, zero, 13`) |
| sign | 501 | 0x17d4 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried layer-2 slot: P (was `addi s5, zero, 13`) |
| sign | 504 | 0x17e0 | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 14` (00e00a93) | carried layer-3 slot: P (was `addi s5, zero, 11`) |
| sign | 558 | 0x18b8 | `addi t3, zero, 101` (06500e13) | `addi t3, zero, 100` (06400e13) | 100 middle bytes (was `addi t3, zero, 101`) |
| sign | 565 | 0x18d4 | `lbu t1, 101(t0)` (0652c303) | `lbu t1, 100(t0)` (0642c303) | remMid (24 bits) from MIDBUF byte 100 (was `lbu t1, 101(t0)`) |
| sign | 566 | 0x18d8 | `lbu t2, 102(t0)` (0662c383) | `lbu t2, 101(t0)` (0652c383) | remMid (was `lbu t2, 102(t0)`) |
| sign | 569 | 0x18e4 | `lbu t2, 103(t0)` (0672c383) | `lbu t2, 102(t0)` (0662c383) | remMid (was `lbu t2, 103(t0)`) |
| sign | 663 | 0x1a5c | `addi s0, s0, -1311` (ae140413) | `addi s0, s0, -1312` (ae040413) | tail at wire byte 2704 (was `addi s0, s0, -1311`) |
| verify | 0 | 0x1000 | `jal ra, +1728` (6c0000ef) | `jal ra, +1272` (4f8000ef) | entry: through the sp shim (ra = 0x1004; unpack_sig returns to word 1) (was `jal ra, unpack_sig`) |
| verify | 317 | 0x14f4 | `lui t0, 0x1` (000012b7) | `jal zero, +3576` (5f90006f) | wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`) |
| verify | 318 | 0x14f8 | `addi t0, t0, 64` (04028293) | `lui sp, 0x1000` (01000137) | entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `addi t0, t0, 64`) |
| verify | 319 | 0x14fc | `ld t3, 0(t0)` (0002be03) | `addi sp, sp, -1200` (b5010113) | entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `ld t3, 0(t0)`) |
| verify | 320 | 0x1500 | `ld t4, 8(t0)` (0082be83) | `jal zero, +448` (1c00006f) | entry shim: tail-jump to unpack_sig (returns to 0x1004) (was `ld t4, 8(t0)`) |
| verify | 441 | 0x16e4 | `addi s0, s0, -1311` (ae140413) | `addi s0, s0, -1312` (ae040413) | tail at wire byte 2704 (was `addi s0, s0, -1311`) |
| verify | 555 | 0x18ac | `addi t3, zero, 101` (06500e13) | `addi t3, zero, 100` (06400e13) | 100 middle bytes (was `addi t3, zero, 101`) |
| verify | 562 | 0x18c8 | `sb s5, 101(t1)` (075302a3) | `sb s5, 100(t1)` (07530223) | remMid to MIDBUF byte 100 (was `sb s5, 101(t1)`) |
| verify | 564 | 0x18d0 | `sb t5, 102(t1)` (07e30323) | `sb t5, 101(t1)` (07e302a3) | remMid (was `sb t5, 102(t1)`) |
| verify | 566 | 0x18d8 | `sb t5, 103(t1)` (07e303a3) | `sb t5, 102(t1)` (07e30323) | remMid (was `sb t5, 103(t1)`) |
| verify | 594 | 0x1948 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 14` (00e00a93) | carried layer-0 slot: P (was `addi s5, zero, 13`) |
| verify | 597 | 0x1954 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried layer-1 slot: P (was `addi s5, zero, 13`) |
| verify | 600 | 0x1960 | `addi s5, zero, 13` (00d00a93) | `addi s5, zero, 15` (00f00a93) | carried layer-2 slot: P (was `addi s5, zero, 13`) |
| verify | 603 | 0x196c | `addi s5, zero, 11` (00b00a93) | `addi s5, zero, 14` (00e00a93) | carried layer-3 slot: P (was `addi s5, zero, 11`) |

Appended: `dense_eval` and its labels, 157 words, at sign word 1665 (0x2a04) and verify word 1211 (0x22ec); the same 157 words in both images.

| Legacy data offset | Address | Layer | Field | Old | New |
|---|---|---|---|---|---|
| +32 | 0xfffb70 | 0 | T*C low word | 0xa | 0x554a0ff8785a0000 |
| +40 | 0xfffb78 | 0 | T*C high word | 0xc | 0x2a22b9dacc9ccef6 |
| +48 | 0xfffb80 | 0 | count table base address | 0xcfd41b9100000 | 0xfec3d0 |
| +56 | 0xfffb88 | 0 | split table base address | 0x41c21cb8e1000000 | 0xfef040 |
| +64 | 0xfffb90 | 0 | count descriptor stride (bytes) | 0x1000 | 0x20 |
| +72 | 0xfffb98 | 0 | u0 (low 32 bits) &#124; m << 32 | 0x2 | 0x1680000001a |
| +88 | 0xfffba8 | 0 | P (dense label width) | 0xd | 0xe |
| +160 | 0xfffbf0 | 1 | T*C low word | 0xa | 0x2125f7b8c6c10000 |
| +168 | 0xfffbf8 | 1 | T*C high word | 0xb | 0x42e367fae45bd76c |
| +176 | 0xfffc00 | 1 | count table base address | 0x3cae5985bc6400 | 0xff06b0 |
| +184 | 0xfffc08 | 1 | split table base address | 0x9f49aaff0e86800 | 0xff3298 |
| +192 | 0xfffc10 | 1 | count descriptor stride (bytes) | 0x400 | 0x20 |
| +200 | 0xfffc18 | 1 | u0 (low 32 bits) &#124; m << 32 | 0x8 | 0x1990000002b |
| +216 | 0xfffc28 | 1 | P (dense label width) | 0xd | 0xf |
| +288 | 0xfffc70 | 2 | T*C low word | 0xa | 0x1993701ed99a8000 |
| +296 | 0xfffc78 | 2 | T*C high word | 0xa | 0x445c6cb16e910660 |
| +304 | 0xfffc80 | 2 | count table base address | 0x1a6ec7429724549 | 0xff4c18 |
| +312 | 0xfffc88 | 2 | split table base address | 0x1a6ec7429724549 | 0xff8160 |
| +320 | 0xfffc90 | 2 | count descriptor stride (bytes) | 0x80 | 0x20 |
| +328 | 0xfffc98 | 2 | u0 (low 32 bits) &#124; m << 32 | 0x40 | 0x1cf00000026 |
| +344 | 0xfffca8 | 2 | P (dense label width) | 0xd | 0xf |
| +416 | 0xfffcf0 | 3 | T*C low word | 0x9 | 0x78159dbff3bd0000 |
| +424 | 0xfffcf8 | 3 | T*C high word | 0xa | 0x39d0c03bcc80b717 |
| +432 | 0xfffd00 | 3 | count table base address | 0x7df37c6dfc47a5 | 0xff9e40 |
| +440 | 0xfffd08 | 3 | split table base address | 0x21f2a089a4ff4f79 | 0xffda40 |
| +448 | 0xfffd10 | 3 | count descriptor stride (bytes) | 0x200 | 0x20 |
| +456 | 0xfffd18 | 3 | u0 (low 32 bits) &#124; m << 32 | 0x4 | 0x202000000a7 |
| +472 | 0xfffd28 | 3 | P (dense label width) | 0xb | 0xe |
<!-- END patches -->

## 5 · `dense_eval` (src/f5d_dense.s)

157 words. The divisor reader recovers `V` from the virtual pointer and reads a supported column;
the digit reader checks the last supported pointer before choosing a direct or reflected load.
Both use 64-bit loads. All original instruction indices are retained.

The isolated regression covers 4,972 digests. Maximum observed cycles on accepted calls are
7,385 / 8,042 / 9,332 / 12,944; on rejected calls they are 46 in every layer. These measurements
start at `dense_eval`. The bounds including its caller's entry jump are 7,473 / 8,125 / 9,421 / 13,039
cycles on acceptance and 47 cycles on rejection. In both images, a signer call at `X = T·C`
with target 0 takes exactly 38 steps and 47 cycles, including that jump, on all four layers.

## 6 · Write footprint per routine

Reference runs with the rectangular tables; the folded readers introduce no stores.

<!-- BEGIN footprint -->
| Image | Routine | Bytes written (union over the runs; spans per region) |
|---|---|---|
| sign | `bgs_build_owner` | HBUF/HOUT [0x1000, 0x1060), OSTACK [0x1d00, 0x1d78), NARR [0x2000, 0x2618), stack [0xfffa70, 0xfffb00) |
| sign | `bgs_sign` | CLAIM [0x1080, 0x10a0), NARR [0x30e0, 0x3178), ROW_A [0x4000, 0x5ff8), ROW_B [0x6000, 0x7ff8), TOP [0x8000, 0x81f8), stack [0xfffb00, 0xfffb40) |
| sign | `bit_put` | MIDBUF [0x1800, 0x1869) |
| sign | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffb10, 0xfffb40) |
| sign | `dense_eval` | WOTS_DIG [0x1500, 0x15b8) |
| sign | `gc_gx` | DIG [0x1060, 0x1068) |
| sign | `gc_l3` | HBUF/HOUT [0x1000, 0x1060), CTRS [0x10d8, 0x10e0), AUTH0 [0x1a00, 0x1a18), NARR [0x3520, 0x3618) |
| sign | `gc_tb` | GC_TOPTABLE [0x20040, 0x23ff8) |
| sign | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `ht_sign` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), CTRS [0x10c0, 0x10d8), AUTH0 [0x1a00, 0x1a18), MSTACK [0x1b00, 0x1c38), NARR [0x3180, 0x3518), stack [0xfffad0, 0xfffb38) |
| sign | `muladd_u32` | TAIL [0x18c0, 0x19e0) |
| sign | `pack_sig` | sig [0xa7c, 0xae0), MIDBUF [0x1800, 0x1880), TAIL [0x18c0, 0x19e0), stack [0xfffb10, 0xfffb50) |
| sign | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| sign | `start` | HBUF/HOUT/DIG [0x1000, 0x1080), SALT [0x10a0, 0x10b8) |
| sign | `store_le_bytes` | sig [0x50, 0xb70) |
| sign | `unrank_shape` | DIGS [0x1200, 0x14e0) |
| sign | `wots_leaf_sign` | HBUF/HOUT [0x1000, 0x1060), WBUF [0x1600, 0x1780), NARR [0x2620, 0x30d8), stack [0xfffa60, 0xfffab8) |
| verify | `bgs_verify` | CLAIM [0x1080, 0x10a0), stack [0xfffae0, 0xfffb48) |
| verify | `decode_hmsg` | POS/UINIT/EDGES/OWNERS [0x1100, 0x11d0), stack [0xfffb10, 0xfffb40) |
| verify | `dense_eval` | WOTS_DIG [0x1500, 0x15b8) |
| verify | `divmod_u32` | TAIL [0x18c0, 0x19e0) |
| verify | `gc_hook` | DIG [0x1060, 0x1068), NARR [0x3600, 0x3608) |
| verify | `hash_merge_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `hash_merge_m` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `ht_verify` | HBUF/HOUT [0x1000, 0x1060), CLAIM [0x1080, 0x10a0), WBUF [0x1600, 0x1780), stack [0xfffae0, 0xfffb40) |
| verify | `run_chain_c` | HBUF/HOUT [0x1000, 0x1060) |
| verify | `start` | HBUF [0x1000, 0x1040), DIG [0x1060, 0x1080) |
| verify | `unpack_sig` | SALT [0x10a0, 0x10b8), CTRS [0x10c0, 0x10e0), MIDBUF [0x1800, 0x1880), TAIL [0x18c0, 0x19e0), NARR [0x2000, 0x3620), stack [0xfffb10, 0xfffb50) |
| verify | `unrank_shape` | DIGS [0x1200, 0x14e0) |

Runs: sign honest: exit 0, 3536784 blocks, lowest sp 0xfffa60; verify honest: exit 0, 2336 blocks, lowest sp 0xfffae0; verify tail out of range: exit 1, 0 blocks, lowest sp 0xfffb10; verify salt bit 0 (message gate or later): exit 1, 530 blocks, lowest sp 0xfffae0; verify ctr0 bit 0 flipped: exit 1, 530 blocks, lowest sp 0xfffae0; verify forced X = 0 at layer 3: exit 1, 1809 blocks, lowest sp 0xfffae0; verify chain 130 bit 0: exit 1, 2336 blocks, lowest sp 0xfffae0.
<!-- END footprint -->
