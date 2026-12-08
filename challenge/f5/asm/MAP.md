# MAP: signing and verification routines in the accepted F5_2871 images

The leader: organizer master `de9b7034946b` ("Accept submission 89d567f1-..."); images in `F5_2871/Machine/Images.lean`, labels in `Machine/AutoLayout.lean`. Word indices are into
`signCode` / `verifyCode`; pc = 0x1000 + 4 x word. Listings with labels: `images/f5_{sign,verify}.lst`; the
re-assemblable source: `src/f5_{sign,verify}.s` (labels `<label>__<n>` are generated: n words after `<label>`).
The measured tables below are written by `python3 -B mapdata.py` (after `test_f5.py`) between the BEGIN/END markers;
the rest is read from the listings and checked where a test is named.

Grades: MEASURED (one or more interpreter runs, named), READ (from the listing), CHECKED (a test of this package
holds it on every D3 run).

## 0 · Shape

- verify: `start` (0..39) -> `unpack_sig` -> H_msg request and hash -> `check_hmsg` -> `decode_hmsg` -> `bgs_verify`
  -> `ht_verify` -> HALT 0 / 1 (`ver_fail`, word 37).
- sign: `start` (0..66): PRF_MSG -> salt walk (`sg_fts_loop`: H_msg with the salt's low word XOR i, i < 2^25,
  until `check_hmsg`) -> `decode_hmsg` -> `bgs_sign` -> `ht_sign` -> `pack_sig` -> HALT 0 / 1 (`sg_fail`, word 64).
- Shared code: sign words 67..405 and verify words 40..378 are byte-identical (CHECKED by script: `hout_nodec`,
  `hout_nodem`, `hash_merge_c`, `hash_merge_m`, `run_chain_c`, `unrank_shape`, `check_hmsg`, `decode_hmsg`,
  `wots_eval_digest`); sign index = verify index + 27 inside this block. Keygen (208 words) carries its own copies of
  `hout_nodec`, `hout_nodem`, `hash_merge_m`, `run_chain_c`.
- Calling convention (READ, and MEASURED: callee-saved registers unchanged across every call of every routine on an
  honest sign and verify, `--measure` with the caller-saved mask): arguments and results in a0..a7, t0..t6 free,
  routines with a frame save ra and the s-registers they use; the leaf routines (`hout_*`, `hash_merge_*`,
  `run_chain_c`, `unrank_shape`, `check_hmsg`, `wots_eval_digest`, the codec helpers) have no frame, use only
  t/a registers and call nothing.

## 1 · Routines

Node registers: a NodeC or NodeM travels as three registers (lo64, hi, quint): hi is 62 bits for a chain node, 61
for a Merkle node. HBUF 0x1000 (64 B, one hash block), HOUT 0x1040 (32 B, the last answer).

### verify

| Routine | Words | What it does | Registers in -> out |
|---|---|---|---|
| `start` | 0..39 | the program; H_msg request `[3 + 256 top1, 0, salt lo, salt hi, msg]` in HBUF, hash to DIG | - -> HALT a0 |
| `hout_nodec` | 40..53 | loNodeC of HOUT | - -> a0 lo, a1 hi62, a2 quint |
| `hout_nodem` | 54..67 | loNodeM of HOUT | - -> a0 lo, a1 hi61, a2 quint |
| `hash_merge_c` | 68..83 | one block `[a0, a1, a2, a3, a5, a6, a4, a7]` (w0, tree index, left lo/hi, right lo/hi, the two quints) hashed to HOUT: BGS leaf, edge merge, top level 5 | a0..a7 -> HOUT |
| `hash_merge_m` | 84..103 | one block `[a0, a1, a2, a3 \| a4 << 61, a5, a6 \| a7 << 61, 0, 0]` (packNodeM pairs) hashed to HOUT: XMSS and BGS top merges | a0..a7 -> HOUT |
| `run_chain_c` | 104..142 | a7 chain steps from node (a0, a1, a2): block `[a3 \| a6 << a5, a4, lo, hi, 0, 0, q, 0]`, a6 the step index (shifted by a5 = 24 guard, 28 edge, 32 WOTS) | a0..a7 -> a0..a2 end node (a7 = 0: unchanged) |
| `unrank_shape` | 143..175 | lexicographic unrank of a capped digit vector of shape a0 (0 round 0, 1 guardless, 2 round 5, 3 round 11) from rank a1 into the 8-byte cells at a2 | a0, a1, a2 -> DIGS row |
| `check_hmsg` | 176..193 | message gate: `w0 >> 37 < 1390`, `w2 < LIM2`, `w3 < LIM3` on DIG | - -> a0 1 accept / 0 |
| `decode_hmsg` | 194..312 | DIG -> POS (w0 mod 2^37), UINIT, EDGES[0..11], OWNERS, and the 12 BGS digit rows (w2 mod M2: round 0 by 262, six guardless by 151; w3 mod M3: three guardless, round 5 by 1003, round 11 by 431) | - -> RAM |
| `wots_eval_digest` | 313..378 | the layer digest decoder, section 2 | a0 layer, a1 check target?, a2 target -> a0 ok, a1 payload |
| `divmod_u32` | 379..393 | TAIL (20 u32 limbs, one per dword, little end first) divided by a0 < 2^32 in place | a0 -> a0 remainder |
| `bit_get` | 394..414 | bits [a0, a0 + a1) of MIDBUF (4-byte window) | a0, a1 -> a0 |
| `load_le_bytes` | 415..426 | little-endian value of a1 bytes at a0 | a0, a1 -> a0 |
| `unpack_sig` | 427..663 | the wire decoder, section 3 | - -> a0 0 / 1 (tail out of range) |
| `bgs_verify` | 664..967 | BGS climbs rounds 11 down to 0 (guard chain on rounds 5 and 11, leaf, edge chains of both children, merges), then the top climb with uPath0 (NARR 135) and uPath (NARR 136..140); the 256-bit BGS root to CLAIM. No failure exit: always 454 blocks | - -> CLAIM |
| `ht_verify` | 968..1192 | the four hypertree layers: digest, decode, splice, chains, compress, climb; layer 3's top NodeM against the public key | - -> a0 0 accept / 1 |

### sign

| Routine | Words | What it does | Registers in -> out |
|---|---|---|---|
| `start` | 0..66 | PRF_MSG `[2, 0, skPrf, msg]` -> base salt (129 bits of HOUT); salt walk; SALT = the folded salt | - -> HALT a0 |
| shared block | 67..405 | as in verify, 27 words later | |
| `muladd_u32` | 406..420 | TAIL = TAIL x a0 + a1 over 20 u32 limbs (no overflow check; pack's values fit) | a0, a1 -> TAIL |
| `bit_put` | 421..442 | MIDBUF bits [a0, ...) \|= a1 (4-byte window, OR into zeroed bytes) | a0, a1 -> MIDBUF |
| `store_le_bytes` | 443..449 | a2 low bytes of a1 to a0, little endian | a0, a1, a2 -> RAM |
| `pack_sig` | 450..673 | the wire encoder, section 3 | - -> signature at 80 |
| `bgs_build_owner` | 674..980 | one owner subtree of round a0, owner a1: per leaf the guard chain (rounds 5, 11), the leaf hash over the child root (from the previous round's row a2, zero at round 11), edge chains and merges up a stack (OSTACK); if a3 (this owner is on the signing path) the guard and edge sibling chains are stopped at the digits and written to NARR | a0..a3 -> a0..a2 owner root |
| `bgs_sign` | 981..1131 | rounds 11 down to 0: every owner (256, round 0: 64) through `bgs_build_owner` into ROW_A / ROW_B alternately; the 6-level top tree (32 level-5 merges into TOP, then levels 4..0), uPath0 -> NARR 135, uPath -> NARR 136..140, the root -> CLAIM | - -> CLAIM, NARR |
| `wots_leaf_sign` | 1132..1276 | one WOTS leaf of layer a0, leaf a1, tree address a2: per chain the PRF, w - 1 steps; if a3, the chain stopped at its digit (WOTS_DIG) is written to NARR (cbase + c) and resumed; the 6-block compress | a0..a3 -> a0..a2 leaf NodeM |
| `ht_sign` | 1277..1472 | per layer: target, counter search, tree hash with the auth path to NARR, the root to CLAIM (section 2) | - -> a0 0 / 1 (search exhausted) |

### RAM per routine (MEASURED on one honest run; byte spans per AutoLayout region)

Verify:

<!-- BEGIN verify-ram -->
- `start`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: msg [0x30,0x50) 32 B, HBUF [0x1000,0x1040) 64 B, SALT [0x10a0,0x10b8) 24 B. Written: HBUF [0x1000,0x1040) 64 B, DIG [0x1060,0x1080) 32 B.
- `hout_nodec`: registers written (with callees) t0 t1 t2 a0 a1 a2; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B. Written: -.
- `hout_nodem`: registers written (with callees) t0 t1 t2 a0 a1 a2; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B. Written: -.
- `hash_merge_c`: registers written (with callees) t0 t1 a0 a1 a2; callee-saved registers changed across a call: 0. Read: HBUF [0x1000,0x1040) 64 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B.
- `hash_merge_m`: registers written (with callees) t0 t1 t2 a0 a1 a2 t3; callee-saved registers changed across a call: 0. Read: HBUF [0x1000,0x1040) 64 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B.
- `run_chain_c`: registers written (with callees) t0 t1 t2 a0 a1 a2 a6 a7 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: HBUF/HOUT [0x1000,0x1060) 96 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B.
- `unrank_shape`: registers written (with callees) t0 t1 t2 a1 a3 a4 a5 a6 t3 t4 t5; callee-saved registers changed across a call: 0. Read: rodata [0xfffed0,0xfffff8) 99 B. Written: DIGS [0x1200,0x14e0) 392 B.
- `check_hmsg`: registers written (with callees) t0 t1 t2 a0 t3; callee-saved registers changed across a call: 0. Read: DIG [0x1060,0x1080) 24 B, rodata [0xfffeb0,0xfffec8) 16 B. Written: -.
- `decode_hmsg`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 s2 s3 s4 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: DIG [0x1060,0x1080) 32 B, stack [0xfffc70,0xfffca0) 48 B, rodata [0xfffeb8,0xfffed0) 16 B. Written: POS/UINIT/EDGES/OWNERS [0x1100,0x11d0) 208 B, stack [0xfffc70,0xfffca0) 48 B.
- `wots_eval_digest`: registers written (with callees) t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B, rodata [0xfffcc8,0xfffe88) 256 B. Written: WOTS_DIG [0x1500,0x15b8) 184 B.
- `divmod_u32`: registers written (with callees) t0 t1 t2 a0 t3 t4 t5; callee-saved registers changed across a call: 0. Read: TAIL [0x1900,0x19a0) 160 B. Written: TAIL [0x1900,0x19a0) 160 B.
- `bit_get`: registers written (with callees) t0 t1 t2 a0 t3 t4; callee-saved registers changed across a call: 0. Read: MIDBUF [0x1800,0x18ae) 174 B. Written: -.
- `load_le_bytes`: registers written (with callees) t0 t1 t2 a0 t3 t4; callee-saved registers changed across a call: 0. Read: sig [0x50,0xb87) 2700 B. Written: -.
- `unpack_sig`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 s2 s3 s4 s5 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: sig [0xa8c,0xb37) 171 B, TAIL [0x1900,0x19a0) 160 B, NARR [0x31b8,0x3560) 32 B, stack [0xfffc70,0xfffcb0) 64 B. Written: SALT [0x10a0,0x10b8) 24 B, CTRS [0x10c0,0x10e0) 32 B, MIDBUF [0x1800,0x18c0) 192 B, TAIL [0x1900,0x19a0) 160 B, NARR [0x2000,0x3638) 4304 B, stack [0xfffc70,0xfffcb0) 64 B.
- `bgs_verify`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B, POS/UINIT/EDGES/OWNERS [0x1100,0x11d0) 208 B, DIGS [0x1200,0x14e0) 392 B, NARR [0x2000,0x3198) 1320 B, stack [0xfffc40,0xfffca8) 104 B, rodata [0xfffed0,0xfffeec) 17 B. Written: CLAIM [0x1080,0x10a0) 32 B, stack [0xfffc40,0xfffca8) 104 B.
- `ht_verify`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: pk [0x20,0x30) 16 B, HBUF/HOUT [0x1000,0x1060) 96 B, CLAIM [0x1080,0x10a0) 32 B, CTRS [0x10c0,0x10e0) 32 B, POS [0x1100,0x1108) 8 B, WOTS_DIG [0x1500,0x15b8) 184 B, WBUF [0x1600,0x1780) 384 B, NARR [0x2620,0x3638) 2952 B, stack [0xfffc40,0xfffca0) 96 B, rodata [0xfffcb0,0xfffeb0) 192 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B, CLAIM [0x1080,0x10a0) 32 B, WBUF [0x1600,0x1780) 384 B, stack [0xfffc40,0xfffca0) 96 B.
<!-- END verify-ram -->

Sign:

<!-- BEGIN sign-ram -->
- `start`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: sk [0x10,0x20) 16 B, msg [0x30,0x50) 32 B, HBUF/HOUT [0x1000,0x1058) 88 B. Written: HBUF/HOUT/DIG [0x1000,0x1080) 128 B, SALT [0x10a0,0x10b8) 24 B.
- `hout_nodec`: registers written (with callees) t0 t1 t2 a0 a1 a2; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B. Written: -.
- `hout_nodem`: registers written (with callees) t0 t1 t2 a0 a1 a2; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B. Written: -.
- `hash_merge_c`: registers written (with callees) t0 t1 a0 a1 a2; callee-saved registers changed across a call: 0. Read: HBUF [0x1000,0x1040) 64 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B.
- `hash_merge_m`: registers written (with callees) t0 t1 t2 a0 a1 a2 t3; callee-saved registers changed across a call: 0. Read: HBUF [0x1000,0x1040) 64 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B.
- `run_chain_c`: registers written (with callees) t0 t1 t2 a0 a1 a2 a6 a7 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: HBUF/HOUT [0x1000,0x1060) 96 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B.
- `unrank_shape`: registers written (with callees) t0 t1 t2 a1 a3 a4 a5 a6 t3 t4 t5; callee-saved registers changed across a call: 0. Read: rodata [0xfffed0,0xfffff8) 99 B. Written: DIGS [0x1200,0x14e0) 392 B.
- `check_hmsg`: registers written (with callees) t0 t1 t2 a0 t3; callee-saved registers changed across a call: 0. Read: DIG [0x1060,0x1080) 24 B, rodata [0xfffeb0,0xfffec8) 16 B. Written: -.
- `decode_hmsg`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 s2 s3 s4 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: DIG [0x1060,0x1080) 32 B, stack [0xfffc70,0xfffca0) 48 B, rodata [0xfffeb8,0xfffed0) 16 B. Written: POS/UINIT/EDGES/OWNERS [0x1100,0x11d0) 208 B, stack [0xfffc70,0xfffca0) 48 B.
- `wots_eval_digest`: registers written (with callees) t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B, rodata [0xfffcc8,0xfffe88) 256 B. Written: WOTS_DIG [0x1500,0x15b8) 184 B.
- `muladd_u32`: registers written (with callees) t0 t1 t2 t3 t4 t5; callee-saved registers changed across a call: 0. Read: TAIL [0x1900,0x19a0) 160 B. Written: TAIL [0x1900,0x19a0) 160 B.
- `bit_put`: registers written (with callees) t0 t1 t2 t3 t4; callee-saved registers changed across a call: 0. Read: MIDBUF [0x1800,0x18ae) 174 B. Written: MIDBUF [0x1800,0x18ae) 174 B.
- `store_le_bytes`: registers written (with callees) t0 t1 a1; callee-saved registers changed across a call: 0. Read: -. Written: sig [0x50,0xb87) 2700 B.
- `pack_sig`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: SALT [0x10a0,0x10b8) 24 B, CTRS [0x10c0,0x10e0) 32 B, MIDBUF [0x1800,0x18ac) 172 B, TAIL [0x1900,0x19a0) 160 B, NARR [0x2000,0x3638) 4272 B, stack [0xfffc70,0xfffcb0) 64 B. Written: sig [0xa8c,0xb37) 171 B, MIDBUF [0x1800,0x18c0) 192 B, TAIL [0x1900,0x19a0) 160 B, stack [0xfffc70,0xfffcb0) 64 B.
- `bgs_build_owner`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: sk [0x0,0x10) 16 B, HBUF [0x1000,0x1040) 64 B, POS [0x1100,0x1108) 8 B, EDGES [0x1110,0x1170) 96 B, DIGS [0x1200,0x14e0) 392 B, OSTACK [0x1d00,0x1d78) 96 B, ROW_A [0x4000,0x5ff8) 6144 B, ROW_B [0x6000,0x7ff8) 6144 B, stack [0xfffbd0,0xfffc60) 144 B, rodata [0xfffed0,0xfffeec) 17 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B, OSTACK [0x1d00,0x1d78) 96 B, NARR [0x2000,0x2618) 1176 B, stack [0xfffbd0,0xfffc60) 144 B.
- `bgs_sign`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: HOUT [0x1040,0x1060) 32 B, POS/UINIT [0x1100,0x1110) 16 B, OWNERS [0x1170,0x11d0) 96 B, ROW_B [0x6000,0x67f8) 1536 B, TOP [0x8000,0x83f8) 768 B, stack [0xfffc60,0xfffca0) 64 B. Written: CLAIM [0x1080,0x10a0) 32 B, NARR [0x30e0,0x3198) 144 B, ROW_A [0x4000,0x5ff8) 6144 B, ROW_B [0x6000,0x7ff8) 6144 B, TOP [0x8000,0x83f8) 768 B, stack [0xfffc60,0xfffca0) 64 B.
- `wots_leaf_sign`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: sk [0x0,0x10) 16 B, HBUF [0x1000,0x1040) 64 B, WOTS_DIG [0x1500,0x15b8) 184 B, WBUF [0x1600,0x1780) 384 B, stack [0xfffbc0,0xfffc18) 88 B, rodata [0xfffcc0,0xfffea8) 96 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B, WBUF [0x1600,0x1780) 384 B, NARR [0x2620,0x30d8) 2064 B, stack [0xfffbc0,0xfffc18) 88 B.
- `ht_sign`: registers written (with callees) ra sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6; callee-saved registers changed across a call: 0. Read: HBUF/HOUT [0x1000,0x1060) 96 B, CLAIM [0x1080,0x10a0) 32 B, POS [0x1100,0x1108) 8 B, AUTH0 [0x1a00,0x1a18) 24 B, MSTACK [0x1b00,0x1c38) 240 B, stack [0xfffc30,0xfffc98) 104 B, rodata [0xfffcb0,0xfffeb0) 192 B. Written: HBUF/HOUT [0x1000,0x1060) 96 B, CLAIM [0x1080,0x10a0) 32 B, CTRS [0x10c0,0x10e0) 32 B, AUTH0 [0x1a00,0x1a18) 24 B, MSTACK [0x1b00,0x1c38) 240 B, NARR [0x31a0,0x3638) 888 B, stack [0xfffc30,0xfffc98) 104 B.
<!-- END sign-ram -->

### Proof files (the Machine/*.lean files that name each routine)

In the tables of section 6 (last column): a file names a routine when it mentions `<SG|VF>_PC_<name>`,
`codeAt_<SG|VF>_<name>`, `<SG|VF>_CODE_<name>` or `CODE_<name>` (AutoLayout and Images excluded). The top-level
theorems: `SignProof` (`sign_*`), `VerifyProof` (`verify_output`, `verify_compressions` <= `VERIFY_COMPS` = 2,349,
`verify_cycles` <= 574,200 = C), `KeygenProof`.

## 2 · (a) The layer digest: digits and carried payload; (b) the splice and the clear

### The decoder `wots_eval_digest` (verify 313..378; sign 340..405, the same words)

Entered right after the layer digest's HASH, with the answer in HOUT. Layer row `r` = rodata + 128 l (section 4).

| Verify words | Step |
|---|---|
| 313..327 | `lo = w0`; `hi = (w1 & (2^61 - 1)) \| quintOf << 61`, quintOf = (w2 mod 5 + w3 mod 5) mod 5 (Requests.lean `merkleWords`) |
| 328..331 | row pointer rodata + 128 a0 |
| 332..336 | `q0 = lo / limLo`, `lo = lo mod limLo`; fail if `q0 >= R` |
| 337..341 | `q1 = hi / limHiC`, `hi = hi mod limHiC`; fail if `q1 >= Q1` |
| 342..343 | payload `t = R q1 + q0` |
| 344..345 | if a1 != 0: fail if `t != a2` (the signer's target; the verifier passes a1 = 0) |
| 346..359 | `lLo` digits of lo, base w, low first, to WOTS_DIG[0..lLo) (8 B each), summed |
| 360..367 | `lHiC` digits of hi to WOTS_DIG[lLo..L-1), summed |
| 368..371 | fail if `S < sum` (369) or `S - sum >= w` (371) |
| 372..375 | WOTS_DIG[L-1] = S - sum; return a0 = 1, a1 = t |
| 376..378 | `wed_fail`: a0 = 0, a1 = 0 |

This is DigitsCarry.lean `wotsValidC` / `wotsAcceptC`, `carryDigit`, `extractDigitC`, `payloadC` (CHECKED on all 16
layer digests of the D3 signatures and 674,773 signer trials by `f5format.py`, and on 968 rejected or swept verify
runs by `test_f5.py`'s reference audit). Observation: word 369 is redundant: with `sum > S` the unsigned `S - sum`
wraps and word 371 fails it anyway; D3 passes with word 369 replaced by a no-op (one word, one cycle per digest).

### Signer: the counter search (`ht_sign`, sign words)

| Sign words | Step |
|---|---|
| 1292..1307 | layer row; `lf = (pos >> shift) & (2^h - 1)` (s2), `ta = pos >> (shift + h)` (s3) |
| 1308..1317 | `wots_leaf_sign(l, lf ^ 1, ta, 0)`: the sibling leaf = raw auth[l][0], kept in AUTH0 (0x1a00) |
| 1318..1322 | target `s6 = AUTH0.lo & (2^P - 1)` (Spec `htTargetF`) |
| 1323..1336 | HBUF words 1..7 once: ta, the child root from CLAIM (w2..w5), 0, 0 |
| 1337..1342 | `s7 = 36 + 256 l + 4096 lf`; counter s4 = 0; cap s5 = row +104 (htCtrCap: 2^23, 2^24, 5 x 2^20, 2^21) |
| 1343..1359 | `hs_grind_loop`, per trial: HBUF w0 = s7 \| s4 << 24; HASH (1 block); `wots_eval_digest(l, 1, s6)`; on accept go to 1362; s4 += 1 while s4 < s5 |
| 1360..1361 | search exhausted: a0 = 1 (sign fails) |
| 1362..1366 | `hs_grind_ok`: CTRS[l] = s4 |

Per trial the tests run in the order of the table above: q0 < R, q1 < Q1, payload = target, then the digit sum. The
trial count lives in s4 (callee-saved; ht_sign's own) until it is stored to CTRS (0x10c0 + 8 l). The digits of the
accepted trial stay in WOTS_DIG for `wots_leaf_sign`'s tap. MEASURED: a trial costs 42 cycles in the decoder when it
fails before the digit loops; an honest signature makes 278,667 decoder calls (sign of key 0, message 0) and the
signer's blocks are exactly SIGN_DET_COMPS 3,403,900 + the salt walk's H_msg trials (219,511) + the digest trials
(278,667) = 3,902,078.

### Verifier: the digest (`ht_verify`, verify words)

| Verify words | Step |
|---|---|
| 982..997 | layer row (s1); lf (s2), ta (s3) from POS |
| 998..1023 | HBUF = `[36 + 256 l + 4096 lf + 2^24 ctr_l, ta, CLAIM w0..w3, 0, 0]` (ctr_l from CTRS) |
| 1024..1029 | HASH (1 block) |
| 1030..1035 | `wots_eval_digest(l, 0, 0)`; reject (`hv_fail`) if a0 = 0; payload -> s4 |

### (b) The splice (verifier) and the clear (signer)

- Verifier splice, `hv_xmss_loop` 1111..1119: the k-th authentication node is loaded from NARR[mbase + k]
  (mbase = row +120 = 141, 151, 161, 170); at k = 0 (1118 `bne s5, zero`) word 1119 `or t2, t2, s4` ORs the payload
  into its lo word. The node's low P bits are zero by construction (unpack shifts the carried value left by P), so the
  OR is Spec's `carrySplice`. There is no explicit `carryTarget = 0` test in the machine: the decoder cannot produce
  a nonzero one (Wire.lean `decode_cleared`). CHECKED (`f5format.py`: the spliced node equals
  `carry_splice(auth[l][0], payloadC)` on the 16 layers).
- Signer clear, `hs_stack_loop` / `hs_auth_store` 1388..1403: when the tree hash reaches the authentication node of
  level s9 (`s10 = (lf >> s9) ^ 1`), it is written to NARR[mbase + s9]; at s9 = 0 words 1398..1400 (`srl` / `sll` by
  P = row +88) clear its low P bits first (Spec `carryClear`). CHECKED (the cleared value equals
  `carry_clear(AUTH0)` and the signature's decoded auth[l][0], 16 layers).
- Chain step counts. Verifier `hv_wots_loop` 1058..1094: chain c starts at its digit d (a6, WOTS_DIG[c]) for
  `a7 = w - 1 - d` steps (1070..1071) with w0 base `24 + 256 l + 4096 lf + 2^24 c` (1072..1077); the end node's slot
  words go to WBUF + 8 + 16 c (lo, hi \| (q & 3) << 62) and q >> 2 into the overflow mask (WBUF + 376). Then the
  384-byte compress (1095..1104) and `hout_nodem`. Signer `wots_leaf_sign` 1205..1231 (tapped leaf): d steps from
  the PRF value, the node to NARR[cbase + c], then w - 1 - d more; untapped 1233..1238: w - 1 steps. CHECKED (every
  verifier chain's start, steps and node, 344 chains).

## 3 · (c) Pack and unpack

Wire (Wire.lean; the signature as one little-endian integer): chainLo bytes 0..2039 (136 x 120 bits), merkleLo
2040..2619 (38 x 112 + 4 x 96), midLo 2620..2790 (the low 1,368 of 1,375 mid bits: 136 x 6 chain, then the Merkle
mids), tail 2791..2870 (640 bits = pack5(179 quints) + 5^179 x top224; top = remMid 7 | salt 129 | ctr0 23 | ctr1
24 | ctr2 low 20 | ctr3 21; quint 178 = ctr2 >> 20). NARR (0x2000) holds node k at 0x2000 + 32 k: +0 lo, +8 hi,
+16 quint; k = 0..135 chain slots, 136..177 Merkle slots j = k - 136. MIDBUF (0x1800) holds allMid as bytes
(171 from the wire + byte 171 = remMid). TAIL (0x1900) holds the 640-bit tail as 20 u32 limbs, one per dword.

### `unpack_sig` (verify 427..663)

| Verify words | Step |
|---|---|
| 435..448 | 20 x 4 bytes from 2871 (= 80 + 2791) into TAIL |
| 449..465 | 13 x: TAIL /= 5^13 (`divmod_u32`, a0 = 0x48c27395); the remainder's 13 base-5 digits -> NARR[k].quint, k = 0..168 |
| 466..478 | TAIL /= 5^10 (0x9502f9): 9 digits -> NARR[169..177].quint; the 10th (s4) = quint 178 = ctr2's top digit |
| 479..488 | the tail range check: limbs 7..19 of the quotient must be 0 (top < 2^224, i.e. tail < 5^179 2^224); else `us_invalid` (a0 = 1) |
| 489..538 | top224 from limbs 0..6: remMid (s5), SALT (+0 lo, +8 hi, +16 top bit), CTRS: ctr0 = top[136, 159) (518..523), ctr1 = top[159, 183) (524..527), ctr2 = top[183, 203) \| quint178 << 20 (528..534), ctr3 = top[203, 224) (535..538) |
| 539..558 | MIDBUF zeroed (192 B), 171 mid bytes copied, byte 171 = remMid |
| 559..582 | chain loop: node i = 8 bytes lo + 7 bytes (56 bits) \| `bit_get(6 i, 6)` << 56 |
| 583..601 | Merkle loop: slots 5, 15, 25, 34 select P = 13, 14, 13, 11 (the four carried nodes, Wire.lean slots of auth[l][0]) |
| 602..618 | uncarried: 8 bytes lo + 6 bytes \| `bit_get(mid, 13)` << 48; wire cursor + 14, mid cursor + 13 |
| 619..648 | carried: v = 8 bytes (lo96 low) + 4 bytes + `bit_get(mid, 29 - P)` << 32, then node = v << P (lo = lo64 << P, hi = lo64 >> (64 - P) \| upper << P); wire cursor + 12, mid cursor + 29 - P |
| 652..663 | a0 = 0, return |

No counter range check exists or is needed: each counter is a fixed bit field and ctr2's top digit is a base-5
digit, so ctr2 < 5 x 2^20 by construction.

### `pack_sig` (sign 450..673)

| Sign words | Step |
|---|---|
| 458..464 | MIDBUF zeroed |
| 465..486 | chain loop: 8 bytes lo, 7 bytes of hi, `bit_put(6 i, hi >> 56)` |
| 487..505 | Merkle slot selection (the same four slots and P) |
| 506..520 | uncarried: 8 + 6 bytes, `bit_put(mid, hi >> 48)` |
| 521..545 | carried: v >> P: lo' = lo >> P \| hi << (64 - P) (8 bytes), hi' = hi >> P (4 bytes), `bit_put(mid, hi' >> 32)` (29 - P bits) |
| 549..561 | 171 mid bytes to 2700 (= 80 + 2620); remMid = MIDBUF byte 171 |
| 562..610 | top224 assembled from remMid, SALT, CTRS (ctr0 << 8, ctr1 << 31, ctr2 low 20 << 55 of the third word, ctr2 >> 9 \| ctr3 << 11 in the fourth; quint 178 = ctr2 >> 20 in s4) into TAIL limbs 0..6 |
| 611..617 | TAIL limbs 7..19 zeroed |
| 618..631 | Horner over quints 177..169 starting from quint 178: a 10-digit value, TAIL = TAIL x 5^10 + it |
| 632..650 | 13 groups s0 = 12..0: Horner over quints 13 s0 + 12 .. 13 s0, TAIL = TAIL x 5^13 + it |
| 651..664 | 20 limbs x 4 bytes to 2871 |

CHECKED: `f5format.encode(decode(sig)) == sig` on the D3 signatures; D3's field edits re-encoded by the reference
are decoded by the machine to exactly the reference's fields (their verdicts and stopping points match).

## 4 · (d) The constant data (848 bytes at 0xfffcb0 = DATA_BASE, sign and verify)

| Offset | Bytes | Table | Readers (MEASURED, honest runs) |
|---|---|---|---|
| 0..511 | 4 x 128 | layer rows l = 0..3, 16 dwords: +0 h, +8 N, +16 L, +24 w, +32 lLo, +40 lHiC, +48 w^lLo, +56 w^lHiC, +64 R, +72 Q1, +80 S, +88 P, +96 shift, +104 ctr cap, +112 first chain slot (49, 72, 94, 115), +120 first Merkle NARR index (141, 151, 161, 170) | `wots_eval_digest` (+24..+80), `ht_verify` (+0, +16, +24, +96, +112, +120), `ht_sign` (+0, +8, +88, +96, +104, +120), `wots_leaf_sign` (+16, +24, +112) |
| 512..543 | 4 x 8 | H_msg: LIM2 = 5939 M2, M2 = 262 x 151^6, LIM3 = 12393976 M3, M3 = 151^3 x 1003 x 431 (BgsCode.lean) | `check_hmsg` (512, 528), `decode_hmsg` (520, 536) |
| 544..575 | 4 x 8 | BGS shapes 0 (round 0), 1 (guardless), 2 (round 5, guarded), 3 (round 11): bytes 0..4 the digit caps (rowCap), 5 the digit count, 6 the digit sum, 7 the first count row | `unrank_shape` (all), `bgs_verify` and `bgs_build_owner` (the caps) |
| 576..847 | 17 x 16 | count rows for `unrank_shape`: per shape and position, the number of completions by remaining sum (rows 0..3 shape 0, 4..7 shape 1, 8..12 shape 2, 13..16 shape 3) | `unrank_shape` |

`f5format.py` checks the layer rows against the Lean parameters (Digits.lean, DigitsCarry.lean, Spec `htShift`).

## 5 · (e) RAM, free RAM, the stack

| Range | Name | Use | Written by (sign / verify) |
|---|---|---|---|
| [0, 0x20) [0x20, 0x30) [0x30, 0x50) [0x50, 0xb87) | sk, pk, msg, sig | inputs and output (claim.json layout) | sign: the signature (`store_le_bytes`) |
| [0x1000, 0x1040) | HBUF | the one-block hash input | both (`start`, `hash_merge_*`, `run_chain_c`, the digest requests) |
| [0x1040, 0x1060) | HOUT | the last hash answer | both |
| [0x1060, 0x1080) | DIG | the H_msg answer | `start` |
| [0x1080, 0x10a0) | CLAIM | the child root of the next layer (256 bits) | `bgs_*`, `ht_*` |
| [0x10a0, 0x10b8) | SALT | lo, hi, top bit | sign `start`; verify `unpack_sig` |
| [0x10c0, 0x10e0) | CTRS | four counters | sign `ht_sign`; verify `unpack_sig` |
| [0x1100, 0x11d0) | POS, UINIT, EDGES (12), OWNERS | decoded H_msg | `decode_hmsg` |
| [0x1200, 0x14e0) | DIGS | 12 BGS digit rows of 64 B | `unrank_shape` |
| [0x1500, 0x15b8) | WOTS_DIG | L <= 23 digits of the current layer | `wots_eval_digest` |
| [0x1600, 0x1780) | WBUF | the 6-block WOTS compress input | `wots_leaf_sign`, `ht_verify` |
| [0x1800, 0x18c0) | MIDBUF | allMid bytes | `pack_sig`, `unpack_sig` |
| [0x1900, 0x19a0) | TAIL | 20 u32 limbs | `pack_sig`, `unpack_sig` |
| [0x1a00, 0x1a18) | AUTH0 | the raw sibling leaf of the signing leaf (target source) | sign only |
| [0x1b00, 0x1c38) | MSTACK | XMSS tree-hash stack, 32 B per height (h <= 10) | sign only |
| [0x1d00, 0x1d78) | OSTACK | BGS owner subtree stack, 32 B per height (<= 4) | sign only |
| [0x2000, 0x3640) | NARR | 178 nodes x 32 B (+24 a scratch dword in unpack's carried branch, zeroed after) | sign: BGS taps, WOTS taps, auth path, uPath; verify: `unpack_sig` |
| [0x4000, 0x6000), [0x6000, 0x8000) | ROW_A, ROW_B | 256 owner roots x 32 B, alternating rounds | sign only |
| [0x8000, 0x8400) | TOP | BGS top tree level nodes | sign only |
| below 0xfffcb0 | stack | sign: down to 0xfffbc0 (240 B: `ht_sign` 128 + `wots_leaf_sign` 112; `bgs_sign` 80 + `bgs_build_owner` 144 = 224); verify: down to 0xfffc40 (112 B: `bgs_verify` or `ht_verify`) | |
| [0xfffcb0, 0x1000000) | rodata | section 4 | none (read only) |

Free on honest runs (MEASURED with `--memmap` over all routines; paths not taken were not watched): verify uses
nothing in [0xb87, 0x1000), [0x10b8, 0x10c0), [0x10e0, 0x1100), [0x11d0, 0x1200), [0x14e0, 0x1500),
[0x15b8, 0x1600), [0x1780, 0x1800), [0x18c0, 0x1900), [0x19a0, 0x2000), [0x3638, 0xfffc40); sign leaves the same low
gaps except AUTH0, MSTACK and OSTACK, and [0x3638, 0x4000), [0x83f8, 0xfffbc0). Stack discipline: one frame per
non-leaf routine (`addi sp, sp, -F` / restore), ra and the used s-registers saved at offsets 0, 8, ...; the frames
are 64 (`decode_hmsg`, `unpack_sig`, `pack_sig`), 80 (`bgs_sign`), 112 (`bgs_verify`, `ht_verify`,
`wots_leaf_sign`), 128 (`ht_sign`), 144 (`bgs_build_owner`); `unpack_sig` uses its frame's slot +56 for the carried
node's lo word, `bgs_build_owner` slots +104..+136 for its round metadata. `start` has no frame.

## 6 · (f) Cycles

### Verify, per routine

Inclusive cycles per call (`--measure`, from the call to the return; HASH cycles included) and exclusive cycles
(`--profile`: the routine's own words, a HASH charged at its ECALL).

<!-- BEGIN verify-table -->
One honest verify run (key 0, message 0 of test_f5.py): 436,978 cycles, 2,349 blocks.

| Routine | Words | Size | Calls | Incl. cycles/call (min..max) | Excl. cycles | Callees | Proof files |
|---|---|---|---|---|---|---|---|
| `start` | 0..39 | 40 | 1 | - | 166 | bgs_verify, check_hmsg, decode_hmsg, ht_verify, unpack_sig | VerifyProof |
| `hout_nodec` | 40..53 | 14 | 59 | 23..23 | 1,357 | - | Base, BgsVerifyProof |
| `hout_nodem` | 54..67 | 14 | 43 | 23..23 | 989 | - | Base, BgsVerifyProof, HtVerifyProof |
| `hash_merge_c` | 68..83 | 16 | 60 | 145..145 | 8,700 | - | Base, BgsVerifyProof |
| `hash_merge_m` | 84..103 | 20 | 42 | 149..149 | 6,258 | - | Base, BgsVerifyProof, HtVerifyProof |
| `run_chain_c` | 104..142 | 39 | 182 | 2..10,181 | 365,986 | - | Base, BgsVerifyProof, HtVerifyProof |
| `unrank_shape` | 143..175 | 33 | 12 | 131..172 | 1,713 | - | DecodeHMsgProof, UnrankProof, VerifyProof |
| `check_hmsg` | 176..193 | 18 | 1 | 16..16 | 16 | - | UnrankProof, VerifyProof |
| `decode_hmsg` | 194..312 | 119 | 1 | 2,093..2,093 | 380 | unrank_shape | DecodeHMsgProof, VerifyProof |
| `wots_eval_digest` | 313..378 | 66 | 4 | 319..358 | 1,354 | - | HtVerifyProof, WotsEvalProof |
| `divmod_u32` | 379..393 | 15 | 14 | 287..287 | 4,018 | - | SigCodecHelpers, UnpackSigTail |
| `bit_get` | 394..414 | 21 | 178 | 21..21 | 3,738 | - | SigCodecHelpers, UnpackSigProof |
| `load_le_bytes` | 415..426 | 12 | 376 | 33..61 | 20,780 | - | SigCodecHelpers, UnpackSigProof, UnpackSigTail |
| `unpack_sig` | 427..663 | 237 | 1 | 36,048..36,048 | 7,512 | bit_get, divmod_u32, load_le_bytes | UnpackSigProof, UnpackSigTail |
| `bgs_verify` | 664..967 | 304 | 1 | 80,778..80,778 | 4,916 | hash_merge_c, hash_merge_m, hout_nodec, hout_nodem, run_chain_c | BgsVerifyProof |
| `ht_verify` | 968..1192 | 225 | 1 | 317,877..317,877 | 9,095 | hash_merge_m, hout_nodem, run_chain_c, wots_eval_digest | HtVerifyProof |
<!-- END verify-table -->

### Verify, by phase (`--snap` at the phase boundaries)

<!-- BEGIN verify-phases -->
| Phase | Cycles |
|---|---|
| unpack_sig (wire decode, tail range check) | 36,049 |
| H_msg request and hash (1 block) | 156 |
| check_hmsg (message gate) | 17 |
| decode_hmsg (pos, edges, BGS digits) | 2,095 |
| bgs_verify (454 blocks) | 80,779 |
| layer 0: digest request, hash, decode (1 block) | 539 |
| layer 0: 23 chains, 386 blocks | 64,608 |
| layer 0: leaf compress (6 blocks) | 816 |
| layer 0: climb (10 blocks) | 2,042 |
| layer 0: copy root to CLAIM | 16 |
| layer 1: digest request, hash, decode (1 block) | 526 |
| layer 1: 22 chains, 408 blocks | 68,166 |
| layer 1: leaf compress (6 blocks) | 816 |
| layer 1: climb (10 blocks) | 2,043 |
| layer 1: copy root to CLAIM | 16 |
| layer 2: digest request, hash, decode (1 block) | 513 |
| layer 2: 21 chains, 483 blocks | 80,427 |
| layer 2: leaf compress (6 blocks) | 816 |
| layer 2: climb (9 blocks) | 1,834 |
| layer 2: copy root to CLAIM | 16 |
| layer 3: digest request, hash, decode (1 block) | 500 |
| layer 3: 20 chains, 552 blocks | 91,682 |
| layer 3: leaf compress (6 blocks) | 816 |
| layer 3: climb (8 blocks) | 1,623 |
| layer 3: public key compare | 48 |
| ht_verify prologue/epilogue, final HALT | 19 |
| total | 436,978 |
<!-- END verify-phases -->

Hashing is 2,349 x 130 = 305,370 cycles of the total; the rest is instructions. Across the D3 runs the honest
verifier took 436,907..436,992 cycles; the largest on any rejected input (the 200 altered signatures and the 768
sweep runs) is printed by `test_f5.py`: 436,990 on the altered signatures, 437,001 on a sweep run (a counter
accepted at its layer, rejected at the public key), above the honest maximum but 137,199 under C. The claim's C = 574,200 is also the
leader's proved bound (`verify_cycles`): the measured margin is about 137,200 cycles.

### Sign, per routine

<!-- BEGIN sign-table -->
One honest sign run (key 0, message 0 of test_f5.py): 659,708,062 cycles, 3,902,078 blocks.

| Routine | Words | Size | Calls | Incl. cycles/call (min..max) | Excl. cycles | Callees | Proof files |
|---|---|---|---|---|---|---|---|
| `start` | 0..66 | 67 | 1 | - | 31,170,739 | bgs_sign, check_hmsg, decode_hmsg, ht_sign, pack_sig | SignProof |
| `hout_nodec` | 67..80 | 14 | 153,280 | 23..23 | 3,525,440 | - | Base, BgsBuildOwnerProof, WotsLeafSignProof |
| `hout_nodem` | 81..94 | 14 | 5,686 | 23..23 | 130,778 | - | Base, BgsSignProof, HtTreeSignProof, WotsLeafSignProof |
| `hash_merge_c` | 95..110 | 16 | 85,216 | 145..145 | 12,356,320 | - | Base, BgsBuildOwnerProof, BgsSignProof |
| `hash_merge_m` | 111..130 | 20 | 2,843 | 149..149 | 423,607 | - | Base, BgsSignProof, HtTreeSignProof |
| `run_chain_c` | 131..169 | 39 | 150,535 | 2..11,165 | 531,815,851 | - | Base, BgsBuildOwnerProof, WotsLeafSignProof |
| `unrank_shape` | 170..202 | 33 | 12 | 131..172 | 1,713 | - | DecodeHMsgProof, SignProof, UnrankProof |
| `check_hmsg` | 203..220 | 18 | 219,511 | 10..16 | 2,195,116 | - | SignProof, UnrankProof |
| `decode_hmsg` | 221..339 | 119 | 1 | 2,093..2,093 | 380 | unrank_shape | DecodeHMsgProof, SignProof |
| `wots_eval_digest` | 340..405 | 66 | 278,667 | 42..359 | 16,332,276 | - | HtSignProof, WotsEvalProof |
| `muladd_u32` | 406..420 | 15 | 14 | 246..246 | 3,444 | - | PackSigProof, SigCodecHelpers |
| `bit_put` | 421..442 | 22 | 178 | 22..22 | 3,916 | - | PackSigNodes, SigCodecHelpers |
| `store_le_bytes` | 443..449 | 7 | 376 | 22..42 | 14,252 | - | PackSigNodes, PackSigProof, SigCodecHelpers |
| `pack_sig` | 450..673 | 224 | 1 | 28,127..28,127 | 6,515 | bit_put, muladd_u32, store_le_bytes | PackSigNodes, PackSigProof |
| `bgs_build_owner` | 674..980 | 307 | 2,880 | 38,145..66,178 | 6,906,591 | hash_merge_c, hout_nodec, run_chain_c | BgsBuildOwnerProof |
| `bgs_sign` | 981..1131 | 151 | 1 | 118,723,451..118,723,451 | 39,281 | bgs_build_owner, hash_merge_c, hash_merge_m, hout_nodem | BgsSignProof |
| `wots_leaf_sign` | 1132..1276 | 145 | 2,816 | 137,997..229,058 | 13,929,828 | hout_nodec, hout_nodem, run_chain_c | WotsLeafSignProof |
| `ht_sign` | 1277..1472 | 196 | 1 | 507,588,536..507,588,536 | 40,852,015 | hash_merge_m, hout_nodem, wots_eval_digest, wots_leaf_sign | HtSignProof, HtTreeSignProof |
<!-- END sign-table -->
