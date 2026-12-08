Working notes from the build of the F5 wire codec and carry proofs; kept for their technical detail.

# Wire and CarryFacts at 2,870 bytes

The source map covers the unmodified `Wire.lean` and `CarryFacts.lean` in the parent tree (`F` = `submission/ShrincsGolfCandidate/F5_2871`).
Design: `SPEC.md` §4; study `../radical/d4-f5dense.md` §1 ("Wire arithmetic and
canonicality", "Tail and byte count") and §4 package 3.

## Sizes: leader (2,871 bytes) and target (2,870 bytes)

| Quantity | Leader | Target | Where it appears in `F/Wire.lean` (count of literal occurrences) |
|---|---|---|---|
| carried widths `P` | 13, 14, 13, 11 (`htP`) | 15, 16, 15, 14 (`htP` = `denseP`, from `DigitsCarry`) | `htP` 31 times |
| carried mid width `29 - P` | 16, 15, 16, 18 | 14, 13, 14, 15 | `carriedMid`, `mkCarriedNodeM` |
| premise on `P` | `P ≤ 14`, `htP_le_14` | `P ≤ 16`, `htP_le_16` | lines 274, 287, 300, 320 (4 premises, 2 uses of `htP_le_14`) |
| Merkle lows | 4,640 bits (38 × 112 + 4 × 96) | 4,640, unchanged | `4640` 15 times |
| Merkle mids | 559 bits (38 × 13 + 65) | 550 (38 × 13 + 56) | `559` 13 times |
| all mids | 1,375 bits (136 × 6 + 559) | 1,366 | `1375` 5 times |
| mid bits in region 2 | 1,368 (bytes 2620 to 2790, 171 bytes) | 1,360 (bytes 2620 to 2789, `MID_BYTES = 170`) | `1368` 18 times |
| mid bits in the tail (`remMid`) | 7 | 6 (`REM_MID_BITS`) | via `TOP_BITS` |
| top bits | 224 | 223 (`TOP_BITS`) | `TOP_BITS` 14 times, `224` once |
| tail | bytes 2791 to 2870, 640 bits | bytes 2790 to 2869, 640 bits | `640` 23 times, `2791` and `2790` once each |
| tail check | `tail < 5^179 * 2^224` | reject `tail ≥ 5^179 * 2^223` | `validTail` lives in `Spec` |

The module docstring (lines 3 to 18) states the leader's layout and must be rewritten with the new numbers.

## Declarations by group (`F/Wire.lean` line numbers)

- Base 5 and chunks, unchanged: `pack5Nat` (33), `pack5Nat_lt`, `unpack5_pack5Nat`, `pack5Nat_unpack5`, `packChunks` (96),
  `extractChunk_packChunks`, `packChunks_extractChunk`.
- Chain nodes, unchanged: `chainLo120`, `chainMid6`, `mkNodeC` and lemmas (188 to 222).
- Uncarried Merkle nodes, unchanged: `merkleLo112`, `merkleMid13`, `mkNodeM` and lemmas (223 to 258).
- Carried nodes (generalize `P ≤ 14` to `P ≤ 16`): `nodeM125` (259), `carriedLo96` (262), `carriedMid` (266),
  `mkCarriedNodeM` (270), `nodeM125_mkCarriedNodeM` (274), `carryTarget_mkCarriedNodeM` (284, uses `htP_le_14`),
  `carriedLo96_mkCarriedNodeM` (300), `carriedMid_mkCarriedNodeM` (320), `mkCarriedNodeM_parts` (341).
- Signature parts: `sigChainNode` (394), `sigMerkleNode` (408), `sigQuint` (415), `sigFromNodes` (421) and its
  lemmas (448 to 506).
- Codec (restate widths `559 → 550`, `1368 → 1360`, `1375 → 1366`, `224 → 223`, tail offset `2791 → 2790`):
  `encodeMerkleLo` (619), `encodeMerkleMid` (631, `BitVec 559`), `decodeMerkleNode` (643), `encodeSig` (669),
  `decodeSigParts` (684, private), `decodeSig` (710); the private round-trip lemmas `decodeMerkleNode_encode` (760),
  `encodeMerkleLo_decode` (860), `encodeMerkleMid_decode` (939), `decodeMerkleNode_quint` (1018),
  `decodeSigParts_of` (1062).
- Public results to keep with their statements: `decode_cleared` (1026), `decode_ctr` (1043), `decode_encode` (1083),
  `encode_decode` (1192), `instance : WireCodec` (1310).

## Users of Wire's names elsewhere in the leader tree

| Name | Users outside `Wire.lean` |
|---|---|
| `nodeM125`, `carriedLo96`, `carriedMid`, `encodeMerkleLo`, `encodeMerkleMid`, `merkleLo112`, `merkleMid13` | `Machine/PackSigNodes.lean` |
| `mkCarriedNodeM`, `decodeMerkleNode` | `Machine/UnpackSigProof.lean` |
| `encodeSig` | `Spec`, `CarryFacts`, `Completeness`, `Security`, `SecFinishBase`, `SecFinishMid`, `SecFinishTail`, `SecFinishWots`, `SecFinishTransfer`, `SecPlantedTransfer`, `Machine/PackSigProof`, `Machine/SignProof`, `Machine/PackSigNodes` |
| `decodeSig` | `Spec`, `SecFinishBase`, `SecFinishWots`, `SecCarryHit`, `Machine/UnpackSigProof`, `Machine/VerifyProof`, `Machine/UnpackSigTail` |
| `decode_cleared` | `Spec`, `SecCarryHit`, `Machine/VerifyProof` |
| `decode_ctr`, `decode_encode` | `Spec` |
| `encode_decode` | `Spec`, `SecFinishWots` |
| `decodeSigParts`, the `*_mkCarriedNodeM` lemmas, `mkCarriedNodeM_parts` | none (Wire only) |

The security files use `encodeSig` and `decodeSig` only through their names and the public round-trip theorems, so
they should recompile unchanged if those statements keep their shape. The machine files (`PackSigNodes`,
`UnpackSigProof`, `UnpackSigTail`) depend on the bit widths and offsets themselves; they belong to the study's
package 6b and change with any width change here.

## CarryFacts (`F/CarryFacts.lean`, 85 lines)

`wots_pos_chainC` (41), `wots_incomparableC` (54; its proof ends in `apply acceptC_inj l t hp hq` at 65),
`verify_steps_sumC` (74). The study keeps all three statements. The core restates `acceptC_inj` on all `extractDigitC`
coordinates, so the proof of `wots_incomparableC` must first derive coordinate equality from the fixed digit sum (the
leader's `Digits.wots_incomparable` pattern: pointwise `≤` with equal sums gives equality) and then apply the new
`acceptC_inj`.

## The dense lemmas this package can use (`F5d/DenseFiber.lean`, built)

`flat`, `denseValid`, `denseLabel`, `denseRank`, `denseAccept`, `flat_injective`, `flat_eq`, `denseRank_lt`,
`dense_eq_of_label_rank`, `denseP_le_16` (in `DenseGate`). Exact signatures: `NOTES-fiber.md`.

---

## The compiled wire and carry modules

The line numbers above refer to the parent. Below, `O` = `f5/lean/ShrincsGolfCandidate/F5_2871` (the overlay), `F` = the parent tree.

## State

| File | State |
|---|---|
| `O/Wire.lean` (1,335 lines) | done; repository-overlay build `BUILD_EXIT=0`, `f-wire-20261206T043129.log` |
| `O/CarryFacts.lean` (87 lines) | done; repository-overlay build `BUILD_EXIT=0`, `f-wire-20261206T043214.log` |

Both files keep the leader's header and add a derivation paragraph (leader's file, master `de9b7034946b`,
Apache 2.0, what changed). Wire ends with `#print axioms` for `decode_encode` and `encode_decode`; CarryFacts with
one for `wots_incomparableC`. No `sorry`, `admit`, `axiom`, `#eval`, `run_cmd`, `native_decide` in either file.

## The layout as coded (bit offsets inside each region)

| Region | Leader | Here |
|---|---|---|
| raw slices in `decodeSig` | `0 16320`, `16320 4640`, `20960 1368`, `22328 640` | `0 16320`, `16320 4640`, `20960 1360`, `22320 640` (`22960 = 8 * 2870`) |
| carried `P` in `encodeMerkleLo/Mid`, `decodeMerkleNode` | 13, 14, 13, 11 | 15, 16, 15, 14 (literals, defeq to `htP ⟨l, _⟩`) |
| Merkle lows (4,640 bits) | offsets 0, 560, 656, 1664, 1760, 2768, 2864, 3760, 3856 | unchanged |
| Merkle middle | 559 bits: 0 (65), 65 (16), 81 (117), 198 (15), 213 (117), 330 (16), 346 (104), 450 (18), 468 (91) | 550 bits: 0 (65), 65 (14), 79 (117), 196 (13), 209 (117), 326 (14), 340 (104), 444 (15), 459 (91) |
| `allMid = mMid ++ cMid` | 1,375 (`cMid` 816 at 0, `mMid` 559 at 816) | 1,366 (`cMid` 816 at 0, `mMid` 550 at 816) |
| `midLo`, `remMid` | `allMid[0, 1368)`, `allMid[1368, 1375)` | `allMid[0, 1360)`, `allMid[1360, 1366)` |
| `topBits` (low first) | remMid 0 (7), salt 7, ctr0 136, ctr1 159, ctr2Lo 183, ctr3 203 (224) | remMid 0 (6), salt 6, ctr0 135, ctr1 158, ctr2Lo 182, ctr3 202 (223) |

The tail check is Spec's `TAIL_LIMIT = 5^179 * 2^TOP_BITS` (`Spec`, `TOP_BITS = 223`): a tail
`≥ 5^179 * 2^223` decodes with `validTail = false`. Canonicity in both directions is `decode_encode` (every `s`
with `validTail`, `CarryCleared`, `CtrInBounds`) and `encode_decode` (every raw input with `validTail = true`),
both proved with the leader's statements. The 223-bit top field no longer fills whole limbs: the Lean side needs
nothing more than `tailNat < TAIL_LIMIT`; the machine's unpacker must reject a set bit 31 of limb 6 as well as
nonzero limbs 7 to 19 (study §3, "Codec machine change") to match it.

## Names: restated, retired, unchanged (with their users in `F`)

Users found by a scan of every `.lean` file under `F` for the bare name (script, not ugrep), excluding `Wire.lean`.
"Same statement" means the text of the type is the leader's; definitions marked "content" keep their type and
change what they compute.

| Name (line in `O/Wire.lean`) | Change | Users outside Wire |
|---|---|---|
| `nodeM125_mkCarriedNodeM` (287) | **restated**: premise `P ≤ 14` → `P ≤ 16` | none |
| `carriedLo96_mkCarriedNodeM` (313) | **restated**: premise `P ≤ 14` → `P ≤ 16` | none |
| `carriedMid_mkCarriedNodeM` (333) | **restated**: premise `P ≤ 14` → `P ≤ 16` | none |
| `carryTarget_mkCarriedNodeM` (297), `mkCarriedNodeM_parts` (354) | same statement; proof uses `htP_le_16` | none |
| `nodeM125`, `carriedLo96`, `carriedMid`, `mkCarriedNodeM` (272 to 283) | same definitions (generic in `P`) | `nodeM125`: `Machine/PackSigNodes.lean:492,513,536`; `carriedLo96`: `PackSigNodes.lean:373,513,536`; `carriedMid`: `PackSigNodes.lean:375,492`; `mkCarriedNodeM`: `Machine/UnpackSigProof.lean:148,150,172,190,847` (all applied at the leader's `P` literals) |
| `encodeMerkleLo` (632) | content (carried `P` literals) | `Machine/PackSigNodes.lean` (7 lines, 173 to 427) |
| `encodeMerkleMid` (644) | **type** `BitVec 559` → `BitVec 550`, and content | `Machine/PackSigNodes.lean` (8 lines, 45 to 427) |
| `decodeMerkleNode` (656) | **type**: argument `mMid : BitVec 559` → `BitVec 550`, and content | `Machine/UnpackSigProof.lean` (9 lines, 137 to 1502) |
| `encodeSig` (682), `decodeSig` (723) | content; type `Bytes SIG_BYTES` (now 2,870 bytes through Spec) | bare: `Machine/PackSigNodes.lean` (21 lines), `Machine/PackSigProof.lean` (11), `Machine/SignProof.lean:769,847,1100`, `Machine/UnpackSigProof.lean` (22), `Machine/UnpackSigTail.lean` (9), `Spec.lean:172-177`; through `WireCodec.encodeSig/decodeSig` (the instance only): `CarryFacts`, `Completeness`, `Security`, `SecCarryHit`, `SecFinishBase/Mid/Tail/Transfer/Wots`, `SecPlantedTransfer`, `Machine/SignProof`, `Machine/VerifyProof` |
| `decodeSigParts` (697, private) | type: `midLo : BitVec 1368` → `BitVec 1360`; content | none (private) |
| `decodeMerkleNode_encode`, `encodeMerkleLo_decode`, `encodeMerkleMid_decode`, `decodeMerkleNode_quint`, `decodeSigParts_of` (private) | widths 559 → 550, 1368 → 1360, 1375 → 1366 in their types | none (private) |
| `decode_cleared` (1039), `decode_ctr` (1056), `decode_encode` (1096), `encode_decode` (1205), `instance : WireCodec` (1323) | same statements | `Spec.lean:174-177` (the class fields); qualified `Wire.decodeSig`, `Wire.decode_cleared` in `Machine/VerifyProof.lean:45,57,60,64,69,74,77,81,86,231` |
| `pack5Nat` and lemmas, `packChunks` and lemmas, `chainLo120`, `chainMid6`, `mkNodeC`, `merkleLo112`, `merkleMid13`, `mkNodeM` and their lemmas, `sigChainNode`, `sigMerkleNode`, `sigQuint`, `sigFromNodes` and lemmas | unchanged text | as in the leader (machine files; `Machine/Base.lean:2324,2325` use `sigChainNode`, `sigMerkleNode`) |
| `f5Sub` (`O/CarryFacts.lean:28`) | same definition; `sizes.signature` is now 2870 through `SIG_BYTES` | as in the leader |
| `wots_pos_chainC` (46), `verify_steps_sumC` (73) | same statement, same proof | `Extraction.lean:1504`, `SecFinish.lean:1607`; `Machine/HtVerifyProof.lean:350,1844`, `SecFinalTransfer.lean:413` |
| `wots_incomparableC` (59) | same statement; proof ends `exact acceptC_inj l t hp hq heq` (no `htL_eq`, no `carryDigit`) | `Extraction.lean:1520` |

Retired in Wire and CarryFacts: nothing. The retired names these files used to touch are defined in
`DigitsCarry`: `htP_le_14` (was `F/Wire.lean:287,343`; also `Machine/HtTreeSignProof.lean:426`,
`Machine/WotsEvalProof.lean:520`) and `htL_eq` (was `F/CarryFacts.lean:67`); both are gone from our files.

Literal widths of the old layout still present in the machine files (for package 6b): `559` in
`Machine/UnpackSigProof.lean` (12 lines); `1375` in `PackSigNodes` (13), `UnpackSigProof` (10), `UnpackSigTail` (6);
`1368` in `PackSigProof` (9), `UnpackSigProof` (6), `UnpackSigTail` (6); `22328` in `UnpackSigProof` (13),
`UnpackSigTail` (13); `2791` in `PackSigProof` (17), `UnpackSigTail` (10).

## Proof notes

- Every proof is the leader's with the literals changed; no new lemma. The only `decide`s are the leader's: small
  `Nat` comparisons of bit offsets below 22,960 inside `extract_append_shift _ _ (by decide)` and `Fin` literal
  bounds. No `decide +kernel`, no evaluation of a large number in Wire. The tail bound comes from Spec's
  `tail_limit_lt` (a kernel decision on `5^179 < 2^416` and `2^639 < 2^640`).
- The carried widths are literals (15, 16, 15, 14) in `encodeMerkleLo/Mid` and `decodeMerkleNode`, as in the
  leader; `mkCarriedNodeM_parts ⟨l, _⟩` and `carryTarget_mkCarriedNodeM ⟨l, _⟩` meet them because
  `htP ⟨0, _⟩` reduces to `15` (the core’s `htP` is a `match` like the leader's). If `htP` ever becomes a non-reducing
  definition, those four `exact`s in `decodeMerkleNode_encode` and `decode_cleared` need a `rw [htP_eq …]`.
- With the leader's literals left in place against the new `htP` (dependency check, log
  `f-core-20261206T041112.log`), `decodeMerkleNode_encode` timed out and `decode_cleared` hit maximum recursion:
  that was `13 =?= 15` failing deep inside `exact`, not a real cost; with consistent literals Wire builds in 14 s.

## Build record (build host, `tools/vmbuild.sh f-wire …`)

| Overlay | Target | Result | Log |
|---|---|---|---|
| repository | `Wire` | `BUILD_EXIT=1`: `DigitsCarry.lean` unknown `F5d.unrank_lt`, `unrank_sum`, `rankOf_unrank` (DenseRank not yet carrying its theorems) | `f-wire-20261206T042435.log` |
| scratch (repository files + 5 `sorry` stubs of the SPEC §3 rank theorems in a scratch `DenseRank`, outside the repository) | `Wire` | `BUILD_EXIT=0`; `decode_encode`, `encode_decode`: `[propext, Classical.choice, Quot.sound]` (Wire does not reach the stubs) | `f-wire-20261206T042602.log` |
| scratch | `CarryFacts` | `BUILD_EXIT=0` (`wots_incomparableC` shows `sorryAx` from the stubs, through `acceptC_inj`) | `f-wire-20261206T042643.log` |
| scratch | `Machine.Base` | `BUILD_EXIT=1` at `Machine/Images.lean:458` (below) | `f-wire-20261206T042702.log` |
| scratch + `Machine/Images.lean:458` literal `2871 → 2870` (scratch only) | `Machine.Base` | `BUILD_EXIT=1` (below) | `f-wire-20261206T042726.log` |
| repository | `Wire` | `BUILD_EXIT=1`: `F5d/DenseRank.lean:786:49` omega | `f-wire-20261206T042837.log` |
| repository | `Wire` | `BUILD_EXIT=1`: the same DenseRank error | `f-wire-20261206T042953.log` |
| **repository** (DenseRank proved, no `sorry`) | **`Wire`** | **`BUILD_EXIT=0`**; `decode_encode`, `encode_decode`: `[propext, Classical.choice, Quot.sound]`; Wire compiles in 14 s | **`f-wire-20261206T043129.log`** |
| **repository** | **`CarryFacts`** | **`BUILD_EXIT=0`**; `wots_incomparableC`: `[propext, Classical.choice, Quot.sound]` | **`f-wire-20261206T043214.log`** |
| repository (with `Machine/Images.lean`, `Machine/AutoLayout.lean`) | `Machine.Base` | `BUILD_EXIT=1` before Base: `F5d/DenseRank.lean:959:2` `simp` made no progress | `f-wire-20261206T043228.log` |

## `Machine.Base` built unchanged against this Wire

1. As the tree stands, `Machine.Base` is not reached: its import `Machine.Images` fails first,
   `Machine/Images.lean:458:0` "Not a definitional equality: the left-hand side `submission.sizes.signature` is not
   definitionally equal to the right-hand side `2871`" and `:458:63` type mismatch of `rfl` (the theorem
   `signature_bytes : submission.sizes.signature = 2871 := rfl`, in the image module).
2. With that one literal set to 2870 in a scratch copy only, `Machine/Base.lean` itself fails at:
   `:2202:9` unknown identifier `htLHiC`; `:2204:9` `htLimHiC`; `:2205:9` `htR`; `:2206:9` `htQ1` (the
   `htParamField` table, fields 5, 7, 8, 9: names retired by `DigitsCarry`); `:2218:2` `decide` failed for
   `checkHtParams` (the image's parameter words against `htParamField`, which now holds the new `htP` and the
   broken fields). No error in Base comes from a Wire name: `SigInMem` at `:2324-2325` (`sigChainNode`,
   `sigMerkleNode`) and the rest of the file elaborate. The Wire-dependent breakage is downstream, in
   `PackSigNodes`, `PackSigProof`, `UnpackSigProof`, `UnpackSigTail` (package 6b), which were not built here.

## What is left

- Both files built in the repository overlay. For `Machine.Base`, the check against `F5d/DenseRank.lean` stopped before Base; the scratch build above tested Base separately.
- The codec machine proofs (6b) use the layout table above.
