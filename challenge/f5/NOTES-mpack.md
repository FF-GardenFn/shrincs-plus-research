Working notes from the build of the F5 signature packer; kept for their technical detail.

# The signer’s `pack_sig` at 2,870 bytes

Paths: `CH` = `challenge`, `F` = the leader's
`submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = the overlay
`CH/f5/lean/ShrincsGolfCandidate`.

Files: `O/F5_2871/Machine/PackSigNodes.lean`, `O/F5_2871/Machine/PackSigProof.lean`
(patched copies of the leader's). The scratch directory holds the leader copies, the patched files and a scratch-only `UnpackSigProof.scratch.lean`;
`scripts/transform.py` regenerates the patched files from the leader's by explicit, counted replacements;
`scripts/topbits_new.lean` is the rewritten `topBits_limbs_eq`.

## State

- DONE. Both patched copies are in the shared overlay (sha256 `e0ab74ff…c1b2` PackSigNodes,
  `ae049b1c…3b9c` PackSigProof) and build there against the pinned `UnpackSigTail.lean` /
  `UnpackSigProof.lean` (build record below). No stub, no `sorry`; each file ends with a `#print axioms` line
  (`ps_phase1_nodes`, `packSig_spec`). `packSig_spec`: `[propext, Classical.choice, Quot.sound]`.
- `packSig_spec`, `ps_phase1_nodes`, `packSigClob`, `psPhase1Clob` keep the leader's text exactly (checked by
  script against the leader's file). Cost bounds unchanged (`st ≤ 30000`, `cyc ≤ 32000`; phase 1 `st ≤ 23000`).
- Compile time: `PackSigProof` 26 to 29 s on the host; `PackSigNodes` well under a minute (whole first build
  ~40 s); no data term is touched by either file.
- Both targets depend on the names and statements of the seven unpack helpers.

## What the code change is (sign image, `pack_sig` at `0x1708`, word `k` of `SG_CODE_pack_sig` = image word `450 + k`)

| Image word | `pack_sig` word | Old | New | Proof impact |
|---|---|---|---|---|
| 492, 496, 500, 504 | 42, 46, 50, 54 | `addi s5, zero, 13/14/13/11` | `15/16/15/14` | none in text: the dispatch proof reads `merkleCarryP` |
| 554 | 104 | `addi t3, zero, 171` | `170` | `ps_mid_copy_loop` 171 -> 170 |
| 561 | 111 | `lbu t0, 171(t0)` (`0x0ab2c283`) | `lbu t0, 170(t0)` (`0x0aa2c283`) | `packSig_spec` remMid load |
| 576 to 591 | 126 to 141 | top shifts `7, 57, 7, 57, 7, 8, 31, 55, 9, 11` | `6, 58, 6, 58, 6, 7, 30, 54, 10, 10` | `topBits_limbs_eq` rewritten; `hs6_*` shift facts |
| 652 | 202 | `addi s0, s0, -1225` | `-1226` (tail at wire byte 2790) | `ps_tail_store_loop`, readBuffer split |

## Shared unpack helpers

From `UnpackSigProof.lean`: `merkleCarryP` (now 15, 16, 15, 14), `merkleByteOff` (unchanged), `merkleBitOff`
(now `816 + 13j`, `895 + 13(j-6)`, `1025 + 13(j-16)`, `1156 + 13(j-26)`, `1275 + 13(j-35)`), `merkleByteOff_succ`,
`merkleBitOff_succ`, `merkleByteOff_le` (statements unchanged), `merkleBitOff_le` (bound 1375 -> 1366).
From `SigCodecHelpers.lean` (no width in them; expected unchanged): `MidBufHolds`, `CtrInBounds`, `TailLimbsHold`,
`SigInMem.of_memEqOutside`, `bitPut_spec`, `storeLeBytes_spec`, `muladdU32_spec`. From `UnpackSigTail.lean`: none.

## Restated leader names (old -> new)

PackSigNodes:

| Name | Leader | Here |
|---|---|---|
| `sigAllMid` | `BitVec 1375` | `BitVec 1366` (same definition text) |
| `maskLow1536_1375_zeroExtend` | `x : BitVec 1375`, mask 1375 | retired; `maskLow1536_1366_zeroExtend` (`x : BitVec 1366`, mask 1366) |
| `encodeMerkle_region_uncarried/carried` (private) | middle offsets 81, 213, 346, 468; carried 65 (16b), 198 (15b), 330 (16b), 450 (18b) | 79, 209, 340, 459; carried 65 (14b), 196 (13b), 326 (14b), 444 (15b) |
| `encodeSig_merkle_carried` (private), `ps_merkle_loop` | `11 ≤ P ≤ 14`, bound 1375 | `14 ≤ P ≤ 16`, bound 1366 |
| `ps_phase1_nodes` | | statement unchanged (`st ≤ 23000`) |

PackSigProof:

| Name | Leader | Here |
|---|---|---|
| `sigTopBits` | `... ++ (sigAllMid s).extractLsb' 1368 7` | `... ++ (sigAllMid s).extractLsb' 1360 6` |
| `encodeSig_mid_byte` (private) | `k < 171`, region 1368 bits | `k < 170`, 1360 |
| `encodeSig_tail_byte` (private) | byte `2791 + 4i + b` | `2790 + 4i + b` |
| `topBits_limbs_eq` (private) | byte 171, shifts above | byte 170, new shifts; T3 still stated as `extractLsb' 192 32` (bit 223 reads false) |
| `ps_mid_copy_loop` (private) | 171 rounds, frame `2871` | 170 rounds, `2870` |
| `ps_tail_store_loop` (private) | `80 + 2791`, frame `2871 + 4i`, `2951` | `80 + 2790`, `2870 + 4i`, `2950` |
| `packSig_spec` | | statement unchanged: `st ≤ 30000`, `cyc ≤ 32000` (the copy loop is 6 steps shorter) |

## Build record

| Overlay | Target | Result | Log |
|---|---|---|---|
| scratch (shared + pins + the packer proofs + a test file with only the seven helpers, proved; no UnpackSigTail) | `PackSigNodes` | `BUILD_EXIT=0` | `f-mpack-20261206T064435.log` |
| same scratch | `PackSigProof` | `BUILD_EXIT=0` (28 s) | `f-mpack-20261206T064518.log` |
| same scratch, `#print axioms` lines added | `PackSigProof` | `BUILD_EXIT=0`; `packSig_spec`: `[propext, Classical.choice, Quot.sound]` | `f-mpack-20261206T064604.log` |
| **shared** (pins applied; `UnpackSigTail`, `UnpackSigProof`) | **`PackSigProof`** | **`BUILD_EXIT=0`** (29 s); `packSig_spec`: `[propext, Classical.choice, Quot.sound]` | **`f-mpack-20261206T064725.log`** |
| shared | `PackSigNodes`, `PackSigProof` | `BUILD_EXIT=0` (replayed) | `f-mpack-20261206T064939.log` |
