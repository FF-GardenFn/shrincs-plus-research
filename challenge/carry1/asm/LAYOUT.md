# Carry1 stage 2: the 2,874-byte machine layout

Base: the accepted 2,881-byte leader (#418). Design: [../SPEC.md](../SPEC.md)
(second version). Code: [flows.py](flows.py) (stubs and patches),
[fragments.py](fragments.py) (decoder group), [build.py](build.py). Reference: [sigformat.py](sigformat.py),
[wots_rank.py](wots_rank.py). Key generation is the leader's, unchanged. Every number below is what `build.py`
emits and `test.py` checks. The machine layout is the reference for the Lean comparison.

## 1. Signature: 2,874 bytes = 22,992 bits

The signature is one little-endian integer `V` (bit `p` = bit `p mod 8` of byte `p div 8`), read by the verifier at
address 80 and written there by the signer.

| Bits | Field |
|---|---|
| `[0, 1189)` | `SMALL`, the mixed-radix block (section 2) |
| `[1189, 2762)` | wire nodes 0..12 (HT step-1 slots), 121 bits each: `x mod 2^121` |
| `[2762, 2859)` | wire node 13 (`R`), 97 bits |
| `[2859, 18109)` | wire nodes 14..138 (chain nodes), 122 bits each: `x mod 2^122` |
| `[18109, 22949)` | wire nodes 139..178 (Merkle nodes), 121 bits each: `x mod 2^121` |
| `[22949, 22991)` | wire node 179 (Merkle slot 40 = `auth[3][8]`): 42 bits `r = (x >> 16) mod 2^42` (node bits 16..57) |
| `22991` | pad bit, must be 0 (the verifier rejects 1) |

Node `i`'s raw field starts at `1189 + sum of the field widths of nodes 0..i-1`; inside a field the low 64 bits come
first (`lo0`), then the rest of `lo1`. Unchanged from the leader except: the stream starts at 1,189 (was 1,183);
node 179's field is 42 bits (was 105 = `(x >> 16) mod 2^105`); one pad bit (the leader had none). Raw total 21,802
bits (leader 21,865).

## 2. `SMALL`: 183 digits, 1,189 bits, 38 limbs

`SMALL = sum_i D_i * prod_{j<i} R_j`, digits least significant first:

| Index `i` | Digit `D_i` | Radix `R_i` |
|---|---|---|
| 0, 1, 2, 3 | the full counter of layer `i` | `htMaxCtr i` = 1,208,151, 1,208,151, 1,136,753, 1,136,753 |
| 4..16 | hi digit of wire node `i - 4` (nodes 0..12): `x >> 121` | 150 |
| 17..141 | hi digit of wire node `i - 3` (nodes 14..138, chain): `x >> 122` | 69 |
| 142..181 | hi digit of wire node `i - 3` (nodes 139..178, Merkle): `x >> 121` | 69 |
| 182 | `sq` of node 179 (section 3) | 64 |

`prod R_i < 2^1189` (log2 = 1,188.523). The verifier rejects `SMALL >= prod R_i` (a nonzero quotient after the last
digit). Changes against the leader: the four counter radices (were 402,717 each, counters sent mod 402,717); digit
182 (node 179's) has radix 64 and is `sq` (was radix 69, `x >> 121`); 1,189 bits (was 1,183).

Limbs: `LIMBS` = 38 little-endian 32-bit words at `0x4800..0x4898`, limb `k` = bits `[32k, 32k + 32)` of `SMALL`;
limb 37 holds bits `[1184, 1189)` (5 bits). The signer zeroes `[0x4800, 0x5b80)`, Horner-multiplies the 38 limbs
(`muladd_limbs`, 38 limbs from `0x4800` up) over the digits 182 down to 0 (node 179's digit first; its radix only
multiplies the zero accumulator), copies 37 limbs and then limb 37 into `WBUF`, and ORs the raw stream in from bit
1,189. The verifier copies the 37 low words of the signature into limbs 0..36 and `get_bits(1184, 5)` into limb 37,
divides (`divmod_limbs`, 38 limbs from `0x4894` down) by the four counter radices (`HT_PARAMS[l] + 64`), then three
chunks of `150^4` and one 150, then 33 chunks of `69^5`, then the radix 64, writing the 179 hi digits to `HIDIG`
(`0x4900`, bytes; node 179's `sq` at `HIDIG[178] = 0x49b2`), and checks that the 38 limbs are zero.

A counter at or above its radix cannot be carried by the codec: digit 0..3 is a remainder by `htMaxCtr`.

## 3. Node 179 (`auth[3][8]`, the root child the signature sends)

`x < 69 * 2^121`, `y = x >> 16 < 69 * 2^105`, `r = y mod 2^42` (node bits 16..57), `q = y >> 42 = x >> 58 < 69 * 2^63`.
With `T = (T0, T1, T2, T3) = (58099, 58099, 54666, 54666)`:

`q = d0 + T0 * (d1 + T1 * (d2 + T2 * (d3 + T3 * sq)))`, `d_l < T_l`, `sq <= 63` (`floor((69 * 2^63 - 1) / (T0 T1 T2 T3)) = 63`;
`64 * T0 T1 T2 T3 > 69 * 2^63`, hence the range check).

| Bits of `x` | Carried by |
|---|---|
| 0..15 | the message digest's 16 gate bits (the leader's gate carry, unchanged) |
| 16..57 | `r`, 42 raw bits on the wire |
| 58..127 | `q`: `d_l` by layer `l`'s digest (`l` = 0 the bottom layer .. 3 the top), `sq` by `SMALL` digit 182 |

Verifier splice, `rsn179` (section 6): `q` from `DIGV[0..3]` and `HIDIG[178]`; reject if `q >= 69 * 2^63`
(`(q >> 63) >= 69`); else `NARR[179].lo0 |= (q mod 64) << 58`, `NARR[179].lo1 = q >> 6` (64 bits), `NARR[179].hi = 0`.
Before it `NARR[179].lo0 = gate16 | r << 16` (`vf179n` writes `r << 16`, the leader's `vgate` ORs `gate16` in).
So the node is `gate16 | r << 16 | q << 58`. The splice runs when `ht_ver_tree` reads wire node 171 (layer 3's
first authentication node, `139 + htAuthBase 3`, level 0), which happens exactly once, right after the layer-3 leaf
hash and before any climb hash: a range failure stops the verifier there (2,343 blocks), where the ideal
`verifyHtLoop` checks the range (after the top layer's leaf, before its climb). Node 171 is then read as
`read_sig_node` does, and node 179, complete, is read with a plain read at level 8. (Stage 2 triggered on node 179
itself, at level 8, after eight climb hashes: 2,351 blocks on a range failure.)

## 4. Layer digests (the digit order)

Layer `l` (0..3), frame unchanged from the leader except that the counter field (`w0` bits 24..47) holds the FULL
counter `c_l < htMaxCtr l` (below `2^24`). On the answer `a`: `x = a mod 2^136` (bytes 0..16 little endian),
accept iff `x < K * T_l * N_l` (`K = 474`; `N_0 = N_1 = 3163201056764455851279095795159280`,
`N_2 = N_3 = 3361878186677697584292042842708536`); word `= unrankWots l (x mod N_l)` (`Carry1/WotsRank.lean`); digit
`= (x / N_l) mod T_l`.

- Signer (`sdec` in the counter loop): accepts the first `c` in `[0, htMaxCtr l)` whose digest is accepted AND whose
  digit equals the target `TGT[l]`; the target vector `TGT = TG[1 - b]`, `b = pos >> 36` (the top leaf index is
  >= 256), `TG[j]` = the digits of `TBL(8, j)` (the top half `j`, built by the leader's `ttab`). The signer sends
  `TBL(8, 1 - b)` as node 179 (the leader's `gtree` copy). Exhausting the range takes the leader's `memo_reject`.
- Verifier (`vdec`): one digest per layer with the transmitted counter; a rejected digest rejects the signature
  (no candidate loop); any digit is accepted and recorded in `DIGV[l]`.

## 5. RAM

| Range | Use | Image |
|---|---|---|
| `HT_PARAMS[l] = 0x2c00 + 128 l`: +32, +40, +48, +56, +112 | `N` lo, `N` hi, `D = N >> 72`, `K * T`, `T` (written by `cinit` after `init_tables`; the leader's `decode_wots` constants at +32..+56 are overwritten; +112 was unused) | both |
| `[0x2e00, 0x2e50)` `TG` | `TG[j]` = `(d0, d1, d2, d3, sq)` of `TBL(8, j)`, `j` = 0, 1 | sign |
| `[0x2e60, 0x2e80)` `TGT` | the four target digits of the current position | sign |
| `[0x2e80, 0x2ea8)` `NSBUF` | `node_split` output for `pack_sig`'s digit 182 | sign |
| `[0x2ec0, 0x2ee0)` `DIGV` | the digit of each layer's digest | verify |
| `[0x40000, 0x4da68)`, `[0x4e000, 0x4f060)` | DP table and half prefix, layers 0/1 (stage 1 README) | both |
| `[0x50000, 0x5bdf8)`, `[0x5c000, 0x5ccb0)` | DP table and half prefix, layers 2/3 | both |
| `LIMBS` `[0x4800, 0x4898)` | 38 limbs (was 37, `[0x4800, 0x4894)`) | both |

`[0x2e00, 0x3000)` lies between `HT_PARAMS` and `NARR` and is unused by the leader (measured writes); the DP regions
are zero at start in both programs. Stack: at most 16 + 96 bytes more below the deepest caller (measured lowest new
stack write in the verifier `0xffedb0`).

## 6. Leader words changed, routines added

Sign (leader 1,683 words, 11,332 bytes) -> 2,291 words = 9,164 + 4,600 data = **13,764 bytes**. Thirteen words
replaced, 608 appended at `0x2a4c`:

| Word | PC | Leader | New | Routine |
|---|---|---|---|---|
| 1 | `0x1004` | `jal bgs_build_dp` | `jal cinit` | `_start` |
| 30 | `0x1078` | `jal ttab` | `jal tsetup` | `_start` |
| 227 | `0x138c` | `li gp, 0` | `jal htsel` | `_start` (HT entry) |
| 278 | `0x1458` | `jal decode_wots` | `jal sdec` | `_start` (counter loop) |
| 290 | `0x1488` | `remu s0, s0, t1` (mod 402,717) | `nop` | `_start` (full counter to `CTRS[1 + l]`) |
| 1326 | `0x24b8` | `li t2, 37` | `li t2, 38` | `muladd_limbs` |
| 1383 | `0x259c` | `jal muladd_limbs` | `jal hdig` | `pack_sig` |
| 1387 | `0x25ac` | `lui a0, 0x62` | `jal ctr_radix` | `pack_sig` |
| 1388 | `0x25b0` | `addi a0, a0, 1309` | `nop` | `pack_sig` |
| 1399 | `0x25dc` | `li t2, 36` | `li t2, 37` | `pack_sig` |
| 1409 | `0x2604` | `li s2, 1183` | `li s2, 1189` | `pack_sig` |
| 1436 | `0x2670` | `j gcpk` | `j gcpk2` | `pack_sig` |
| 1439 | `0x267c` | `addi t2, t2, -1215` (2,881 bytes) | `addi t2, t2, -1222` (2,874) | `pack_sig` |

Appended (sign): `cinit` `0x2a4c` 70 words, `ctr_radix` `0x2b64` 5, `node_split` `0x2b78` 26, `tsetup` `0x2be0` 18,
`htsel` `0x2c28` 17, `sdec` `0x2c6c` 18, `hdig` `0x2cb4` 10, `gcpk2` `0x2cdc` 8, then the group at `0x2cfc`
(`check_hwots_carry` `0x2cfc`, `wots_build_dp` `0x2dc8`, `divmod128_64` `0x2fe8`, `unrank_half0` `0x3024`,
`unrank_half1` `0x3074`, `wots_unrank` `0x3104`; 436 words). Now unreachable in sign: `decode_wots` (words 675..746,
72 words) and `gcpk` (words 1594..1605, 12 words), kept so that no leader address moves.

Verify (leader 1,200 words, 9,400 bytes) -> 1,781 words = 7,124 + 4,600 data = **11,724 bytes**. Sixteen words
replaced, 581 appended at `0x22c0`:

| Word | PC | Leader | New | Routine |
|---|---|---|---|---|
| 1 | `0x1004` | `jal bgs_build_dp` | `jal cinit` | `_start` |
| 316 | `0x14f0` | `jal decode_wots` | `jal vdec` | `_start` (HT loop) |
| 317 | `0x14f4` | `beqz a0, ver_ht_retry` | `beqz a0, ver_fail` | `_start` (one probe) |
| 939 | `0x1eac` | `jal read_sig_node` | `jal rsn179` | `ht_ver_tree` (auth loop) |
| 1025 | `0x2004` | `addi t0, t0, -1904` (`0x4890`) | `addi t0, t0, -1900` (`0x4894`) | `divmod_limbs` |
| 1027 | `0x200c` | `li t2, 37` | `li t2, 38` | `divmod_limbs` |
| 1049 | `0x2064` | `li t2, 36` | `li t2, 37` | `unpack_sig` |
| 1056 | `0x2080` | `li a0, 1152` | `li a0, 1184` | `unpack_sig` |
| 1057 | `0x2084` | `li a1, 31` | `li a1, 5` | `unpack_sig` |
| 1060 | `0x2090` | `addi t1, t1, -1904` | `addi t1, t1, -1900` | `unpack_sig` |
| 1063 | `0x209c` | `lui a0, 0x62` | `jal ctr_radix` | `unpack_sig` |
| 1064 | `0x20a0` | `addi a0, a0, 1309` | `nop` | `unpack_sig` |
| 1107 | `0x214c` | `li a0, 69` | `li a0, 64` | `unpack_sig` (digit 182) |
| 1113 | `0x2164` | `li t1, 37` | `li t1, 38` | `unpack_sig` (zero check) |
| 1122 | `0x2188` | `li s2, 1183` | `li s2, 1189` | `unpack_sig` |
| 1159 | `0x221c` | `j vf179` | `j vf179n` | `unpack_sig` |

Appended (verify): `cinit` `0x22c0` 70 words, `ctr_radix` `0x23d8` 5, `vdec` `0x23ec` 16, `rsn179` `0x242c` 40,
`vf179n` `0x24cc` 14, then the group at `0x2504` (`check_hwots_carry` `0x2504`, `wots_build_dp` `0x25d0`,
`divmod128_64` `0x27f0`, `unrank_half0` `0x282c`, `unrank_half1` `0x287c`, `wots_unrank` `0x290c`). Now unreachable
in verify: `decode_wots` (words 720..791, 72 words), `ver_ht_retry` (words 340..349, 10 words), `vf179` (words
1185..1199, 15 words).

Images: keygen 1,452 (unchanged) + sign 13,764 + verify 11,724 = **A = 26,940 bytes** (leader 22,184).
`images/layout.json` holds every replaced word (old, new, text) and every appended label.

Contracts of the appended routines: the docstrings of `flows.py` (stubs) and `fragments.py` (group). Register
use at each patch point was read from the leader's code: `rsn179` clobbers only `t0, t1, a1, a2, a3, a7` (dead in
`ht_ver_tree`'s auth loop) besides `read_sig_node`'s; `ctr_radix` only `t0`; `hdig` `t0-t3, a2, a3, a7` (unused in
`pack_sig`); `htsel` `t0-t2` (dead at word 228); `sdec` and `vdec` preserve `s0-s11, gp, tp` (the loops' state).

## 7. Verifier control flow (new)

`init_tables`; `cinit` (`bgs_build_dp`, rank fields, both WOTS DP tables); `unpack_sig` (section 2, `vf179n`: node
179's 42 bits, the pad bit) -> reject on a nonzero quotient or a set pad bit; `R`, `H_msg`; `vgate` (gate16 into
`NARR[179]`, unchanged) and the message gate; BGS; HT loop, layers 0..3: frame with the transmitted counter, one
digest, `vdec` (reject or record `d_l`, unrank), `ht_ver_tree` (layer 3: after the leaf hash, on the read of node 171,
`rsn179` completes node 179 or rejects `q >= 69 * 2^63`; the climb's level 8 reads node 179; then the root hash); the
PK compare. Measured on 9 honest signatures: 2,352 blocks; cycles
509,197 to 509,949 (leader 429,666 to 429,950 on its own signatures), of which DP builds 62,966 (exact), four
unranks 17,321 mean / 17,486 max, four checks 224, `unpack_sig` 38,591 (leader 37,931), the 37 hook entries 386.

## 8. Where the verifier stops on each rejection (blocks issued), against the ideal

| Rejection | Machine stops after | Blocks | Ideal (`Bgs4/Scheme.lean`) |
|---|---|---|---|
| pad bit set; `SMALL >= prod R_i` (a nonzero quotient after digit 182, including a top digit `sq >= 64`) | `unpack_sig` (`us_fail`), before any hash | 0 | `decodeSig` fails before any query |
| a counter `>= htMaxCtr l` | cannot occur: counter digits are remainders by `htMaxCtr` (unpack `divmod_limbs`); `test_codec.py` unit E | - | `probeHWots` would reject before hashing; never reached on a decoded signature |
| message gate (`H_msg` digest outside the gate) | the message digest | 1 | `decodeHMsg` none after the one `H_msg` query |
| layer `l`'s digest rejected by the dense decoder (`x >= 474 T N`) | that digest, `vdec` -> `ver_fail` | 445, 981, 1,517, 1,935 (`l` = 0..3) | `probeHWots` returns none after its one query |
| `q >= 69 * 2^63` (the recomposed top node) | the layer-3 leaf hash; `rsn179` on the read of node 171, before any climb hash | 2,343 | `verifyHtLoop`, top layer: range check after the leaf, before the climb |
| wrong root (any other forgery, wrong message past the gate, wrong key) | the root hash, then the PK compare | 2,352 | the root compare |

With `HT_START = 444` (1 message digest + 443 BGS blocks) and layer cost `1 + V_l + 6 + climb_l` (`V` = 521, 521,
402, 402; climb 8, 8, 9, 9): 536, 536, 418, 418 (the ideal's `htVerBound` 418, 836, 1,372, 1,908 from the top). The
dense stop of layer `l` is `444 + sum_{i<l} cost_i + 1`; the range stop is `2,352 - 9`.

Every negative of `test.py` stops at one of these points (asserted), and the deterministic classes at their exact
count (asserted): pad bit, `SMALL = 2^1189 - 1`, `sq + 64`: 0; dense reject on layer `l`: 445, 981, 1,517, 1,935;
`q >= 69 * 2^63`: 2,343.
