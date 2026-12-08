# Carry1: proof map of the new machine code (stage 3)

One row per routine added or changed in the Carry1 images ([LAYOUT.md](LAYOUT.md),
[flows.py](flows.py), [fragments.py](fragments.py)). Lean names: the integrated overlay
`carry1/main/lean/ShrincsGolfCandidate/` (`Bgs4/...`, `Carry1/...`); the 2,881 leader `L` =
`submission/ShrincsGolfCandidate/Bgs4/Machine/`; the earlier accepted family `O` (#403) =
`submission/ShrincsGolfCandidate/Bgs4/Machine/`. Layout names (`SG_PC_*`, `SG_CODE_*`,
`codeAt_SG_*`, `signCode_word<i>`, the same with `VR_` / `verifyCode`): `carry1/main/.../Machine/AutoLayout.lean`
(generated, compiled). Overlay line numbers refer to sources based on commit `7553273a5`; declaration names identify the routines. Cycles: measured maxima from honest runs of 3 keys x 3 messages (`proofmap.py`), and for the decoder group
from its unit tests (`test_group.py`, 11,158 unranks); callees included. Data behind this file: `proofmap.py`
(cycles; which leader files pin each patched word).

## 1. Appended routines

| Routine | Image, PC range (words) | Computes (refines) | Max cycles | Model proof |
|---|---|---|---|---|
| `cinit` | sign `0x2a4c..0x2b64` (70); verify `0x22c0..0x23d8` (70) | `bgs_build_dp`, then `HT_PARAMS[l]` +32/+40 = `N_HTX l` lo/hi, +48 = `N_HTX l >> 72`, +56 = `474 * htDigitRadix l`, +112 = `htDigitRadix l` (`Carry1/TopNode.lean:45`, `Carry1/DecodeC.lean:48` `hwCap`), then the two DP tables (`WotsDpTableAt 0`, `1` of `O/UnrankWots.lean:1502`) | 69,701 (both) | `L/TablesAndCtrs.lean` `initTables_spec` (`:346`, straight-line stores) + `O/UnrankWots.lean` `wotsBuildDp_spec` |
| `ctr_radix` | sign `0x2b64..0x2b78` (5); verify `0x23d8..0x23ec` (5) | `a0 = htMaxCtr s1` (`Bgs4/Params.lean:125`, = `htWireRadix`, `:139`) from `HT_PARAMS[s1] + 64` | 5 | inline in `L/SigPack.lean` Phase 2 / `L/SigUnpack.lean` Phase 2 (the radix constant becomes this call) |
| `node_split` | sign `0x2b78..0x2be0` (26) | `out[l] = nodeDigit l x` (`Carry1/TopNode.lean:102`, `topQ` `:98`, radices `topRadices` `:68`), `l = 0..4` (`out[4] = sq`) for a node in `a4, a5` | 631 | `O/UnrankWots.lean` `divmod128_64_spec` (one call, `q >> 64 < T0`) + 3 x 64-bit `divu/remu`; the carry-by-division pattern of `O/SignHMsg.lean` |
| `tsetup` | sign `0x2be0..0x2c28` (18) | `ttab` (the top table), then `TG[j] = (nodeDigit 0..4)` of `merkleNodeOf (tbl 8 j)` for `j = 0, 1` | 62,476,044 (`ttab` included) | `L/GcTableProof.lean` (`ttab` at word 30) + `node_split` |
| `htsel` | sign `0x2c28..0x2c6c` (17) | `gp = 0`; `TGT[l] = layerTgt tbl pos l` (`Bgs4/Scheme.lean:651`, via `topNodeOf` `:638`: half `(pos >> 36) xor 1`) for `l < 4` | 17 | `L/SignHt.lean` block `tcLi` (word 227) + the half selection of `L/GcGate.lean` (`gx`, `gateTgt`) |
| `sdec` | sign `0x2c6c..0x2cb4` (18) | one step of `searchLoop … (decodeTargetC l (tg l))` (`Bgs4/Scheme.lean:628`, `Carry1/DecodeC.lean:74`): `a0 = 1` iff the target decoder accepts the answer at `HOUT`; then the word `unrankWots l (hwX ans % N)` at `DIGITS`, `a1 = step1Idx` | 73 on a miss, 4,858 on a hit | `O/SignHtPre.lean` `hwSearch` (`:701`, the target-carry search) + `L/SignHt.lean` (the `decode_wots` call contract) |
| `hdig` | sign `0x2cb4..0x2cdc` (10) | in `pack_sig`'s Horner loop: digit 182 of `smallRadices` (`Bgs4/SchemeCodec.lean:226`) = `sq` = `nodeDigit 4` of `NARR[179]`; other nodes: unchanged | 1,063 (node 179; others ~424 incl. `muladd_limbs`) | `L/SigPack.lean` Phase 1 (Horner over the hi digits) |
| `gcpk2` | sign `0x2cdc..0x2cfc` (8) | slot 40's raw field of `encodeSig` (`Bgs4/SchemeCodec.lean:324`): `topRaw x` (`Carry1/TopNode.lean:95`), 42 bits at 22,949 | 35 | `L/SigPack.lean` section "Gate carry: wire node 179 … gcpk" |
| `vdec` | verify `0x23ec..0x242c` (16) | `probeHWots` (`Bgs4/Scheme.lean:810`): `decodePairC l ans` (`Carry1/DecodeC.lean:68`): reject, or `DIGV[l] = d` (the `ds ++ [d]` of `verifyHtLoop`, `:821`) and the word at `DIGITS`, `a1 = step1Idx` | 4,856 | `O/VerHtLoopPre.lean` `htPre_spec` (`:400`, one full-counter frame) + `L/VerHtLoop.lean` (the `decode_wots` call) |
| `rsn179` | verify `0x242c..0x24cc` (40) | `read_sig_node`, except on the read of node 171 (layer 3 level 0, right after the leaf hash, before any climb hash), which first completes node 179 (read later at level 8): `topSpliceOk` / `topJoin` (`Carry1/TopNode.lean:118`, `:121`; `topRecomp` `:402`): `q = FracCodec.encode topRadices [d0..d3, sq]`, reject `q >= TOP_Q_LIMIT` (`:65`), node `= gate + 2^16 (r + 2^42 q)`; the climb's `topSpliceAuth` (`Bgs4/SchemeCodec.lean:658`) | 62 (splice); 9 on the other 36 reads | `O/VerHtLoopPre.lean` `htCarrySplice_spec` (`:792`) and `O/VerifyProof.lean` `auth38Splice_spec` (`:648`) |
| `vf179n` | verify `0x24cc..0x2504` (14) | `decodeSig`'s slot-40 field (42 raw bits, `Bgs4/SchemeCodec.lean:329`) and the pad bit (`decodeSig_pad`): `NARR[179] = r << 16`, reject a set pad bit | 51 | `L/SigUnpack.lean` section "Gate carry: wire node 179 … vf179" |
| `check_hwots_carry` | sign `0x2cfc..0x2dc8` (51); verify `0x2504..0x25d0` | `decodePairC`'s test and pair (`Carry1/DecodeC.lean:68`, `hwX` `:62`, `hwCap` `:48`): `x < 474 T N`, rank `x % N`, digit `(x / N) % T` | 62 accept / 48 reject | `O/UnrankWots.lean` `checkHwotsCarry_spec` (`:1294`) |
| `wots_build_dp` | sign `0x2dc8..0x2fe8` (136); verify `0x25d0..0x27f0` | `dpCnt w b k 0 s` (the leader's `Bgs4/Codebook.lean:553`) and `mitmPref` (`Carry1/WotsRank.lean:482`) tables at `WOTS_DP_BASE g` / `WOTS_PREF_BASE g` (Images.lean) | 34,955 (g 0) / 28,011 (g 1), deterministic | `O/UnrankWots.lean` `wotsBuildDp_spec` (`:3201`); constants `wotsGrpV` 521 / 402, `wotsGrpQMax` 524 / 404, `wotsGrpNHalf` 261 / 202, `wotsGrpEnd` `0x4f060` / `0x5ccb0` |
| `divmod128_64` | sign `0x2fe8..0x3024` (15); verify `0x27f0..0x282c` | `(hi 2^64 + lo) / d`, `% d` for `hi < d < 2^63` | 645 | `O/UnrankWots.lean` `divmod128_64_spec` (`:4015`) |
| `unrank_half0` | sign `0x3024..0x3074` (20); verify `0x282c..0x287c` | `unrankHalf0` (`Carry1/WotsRank.lean:258`) | within `3 + 17k + 7u` (reached) | `O/UnrankWots.lean` `unrankHalf0_spec` (`:4601`) |
| `unrank_half1` | sign `0x3074..0x3104` (36); verify `0x287c..0x290c` | `unrankHalf1` (`:373`), `a0 = pos` | within `43 + 23(H-1) + 7(u-b)` (reached) | `O/UnrankWots.lean` `unrankHalf1_spec` (`:4909`) |
| `wots_unrank` | sign `0x3104..0x33cc` (178); verify `0x290c..0x2bd4` | `unrankWots l r` (`:778`) at `DIGITS`, `a0 = step1Idx` | 4,807 (layers 0/1) / 3,995 (2/3) measured; `O`'s bound 5,200 / 4,400 to re-prove for V = 521 / 402 | `O/UnrankWots.lean` `wotsUnrank_spec` (`:7921`), `_sign` / `_verify` (`:8107`, `:8133`) |

The group is position independent: `VR_CODE_<r>_eq_SG` (rfl) for the six routines and `ctr_radix`. The
earlier family reached the group through `Base.lean` aliases (`O/Base.lean:709-714`: `checkHwotsCarryCode :=
AutoLayout.SG_CODE_check_hwots_carry`, ...; `codeAt_*_sign/_verify` at `:760-795`); the overlay's `Base.lean`
needs those six aliases and witnesses before `UnrankWots.lean` is ported. The internal call offsets the
donor's `wotsUnrank_spec` assumes hold: `wots_unrank - 284 = divmod128_64`, `- 224 = unrank_half0`, `- 144 =
unrank_half1` in both images.

## 2. Patched leader words, and the leader proof files they invalidate

"Pinned by": leader files whose proofs fix the word (a symbolic block over a slice containing it, a literal code
list containing it, or a spec that quotes the routine's code by name); `proofmap.py` finds them by scanning every
`L/*.lean` for `sb`/`hb` slices, `drop/take` slices, AutoLayout and `Base.lean` slice names and literal lists located
in the leader images. `Base.lean` itself only aliases slices (its `CodeAt` witnesses are generic) and stays valid.

| Image, word, PC | New | Refines | Pinned by (to redo) |
|---|---|---|---|
| sign 1 `0x1004` | `jal cinit` | `cinit` above | `SignStart.lean` (`codeAt_c1`) |
| sign 30 `0x1078` | `jal tsetup` | `tsetup` | `GcTableProof.lean` (`(signCode.drop 30).take 1`) |
| sign 227 `0x138c` | `jal htsel` | `htsel` | `SignHt.lean` (`tcLi`) |
| sign 278 `0x1458` | `jal sdec` | `sdec`; the loop becomes `searchLoop … decodeTargetC` | `SignHt.lean` (`tcCdw`) |
| sign 290 `0x1488` | `nop` (was `remu` by 402,717) | `CTRS[1 + l]` = the full counter (`ctrL` of `signHtLoopG`) | `SignHt.lean` (`tcOk1`) |
| sign 1326 `0x24b8` | `li t2, 38` | `muladd_limbs` over 38 limbs (`SMALL_LIMBS = 38`) | `SigMem.lean` (`mulAddLimbs_spec`, `:603`), `SigPack.lean` |
| sign 1383, 1387, 1388, 1399, 1409, 1436, 1439 | `jal hdig`; `jal ctr_radix`, `nop`; `li t2, 37`; `li s2, 1189`; `j gcpk2`; output 2,874 | `encodeSig` with `smallRadices` (digit 182 radix 64, counters `htMaxCtr`), 38 limbs, raw from 1,189, slot 40 42 bits | `SigPack.lean` (`packSig_spec`, `:1586`), `SignFinal.lean`, `SignPackGen.lean` |
| verify 1 `0x1004` | `jal cinit` | `cinit` | `VerTree.lean` (`verifyTopCode`, literal words 0..352), and by that name `BgsVerify.lean`, `VerHtLoop.lean`, `VerifyProof.lean` |
| verify 316, 317 `0x14f0`, `0x14f4` | `jal vdec`; `beqz a0, ver_fail` | `probeHWots` (one probe; no `resolveHWots` retry) | `VerTree.lean` (`verifyTopCode`), `VerHtLoop.lean` (the HT loop and the retry stub words 340..349), `VerifyProof.lean`, `BgsVerify.lean` (by name only: its words 30..263 are unchanged, re-check after `verifyTopCode` is updated) |
| verify 939 `0x1eac` | `jal rsn179` | the range check and splice at the top layer's first auth read (as `verifyHtLoop` checks after the leaf, before the climb); `topSpliceAuth`: level 8 reads the spliced node | `VerTree.lean` (`htVerTreeCode`, literal), `VerHtLoop.lean` |
| verify 1025, 1027 `0x2004`, `0x200c` | top limb `0x4894`; 38 limbs | `divmod_limbs` over 38 limbs | `SigMem.lean` (`divModLimbs_spec`, `:334`), `SigUnpack.lean` |
| verify 1049, 1056, 1057, 1060, 1063, 1064, 1107, 1113, 1122, 1159 | 37 words + `get_bits(1184, 5)`; `jal ctr_radix`, `nop`; last digit radix 64; zero check 38; raw from 1,189; `j vf179n` | `decodeSig` (`Bgs4/SchemeCodec.lean:329`) on the 2,874-byte layout | `SigUnpack.lean` (`unpackSig_spec`, `:1975`), `VerifyProof.lean` |

Downstream (import a pinned file; their statements quote what changed, to restate and rebuild):
`GcHtIface.lean` (`HtSpecHyp`: counters `ctr % htWireRadix l` in `CTRS[1..4]` become `ctr`; `decode_wots`),
`SignTrial.lean`, `SignLoop.lean`, `SignProofG.lean`, `SignProof.lean` (the signer's per-counter cost and budget:
a trial now costs at most 73 cycles of `sdec` instead of `decode_wots`' 546), `SignBgs.lean`, `SigCodec.lean`
(`smallRadices`, limb count, wire positions), `SignCompact.lean` (output 2,874 bytes), `TablesAndCtrs.lean`
(`HtParamsTableAt` holds after `init_tables`; after `cinit` +32..+56 and +112 hold the group's fields: a new
invariant for the HT phase), `CodebookHelpers.lean` (`decode_wots` specs stay true but the routine is now
unreachable in both images).

Unreachable leader code kept so no address moves: sign `decode_wots` (words 675..746), `gcpk` (1594..1605);
verify `decode_wots` (720..791), `ver_ht_retry` (340..349), `vf179` (1185..1199).
