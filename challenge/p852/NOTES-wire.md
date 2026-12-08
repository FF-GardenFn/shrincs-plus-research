Working notes from the build of the 2,852-byte wire codec and carry facts; kept for their technical detail.

# Wire and CarryFacts at 2,852 bytes

`N` = the 2,854-byte base
(`submission/ShrincsGolfCandidate/F5_2871`, read only).

## State

| File | State |
|---|---|
| `Wire.lean` | **done**, based on `N/Wire.lean`: only literals change and `htP_le_14` becomes `htP_le_16` |
| `CarryFacts.lean` | **done**, `N`'s file equals the 2,871-byte base file, the earlier change applies unchanged (proof of `wots_incomparableC` ends `exact acceptC_inj l t hp hq heq`); header and `f5Sub` docstring say 2,852 |

## Layout as coded (checked: 16,200 + 4,624 + 1,352 + 640 = 22,816 = 8 · 2,852)

| | `N` (2,854) | here (2,852) |
|---|---|---|
| raw slices | `0 16200`, `16200 4624`, `20824 1368`, `22192 640` | `0 16200`, `16200 4624`, `20824 1352`, `22176 640` |
| carried `P` (slots 5, 15, 25, 34) | 13, 13, 12, 11 | 15, 15, 15, 15 (literals, defeq to `htP ⟨l, _⟩`) |
| slot 41 | `GC_BITS = 16`, lo at 4528, mid 13 bits | unchanged; mid at 537 |
| Merkle lows | 4,624 bits, offsets unchanged | unchanged |
| Merkle middle | 561: 0 (65), 65 (16), 81 (117), 198 (16), 214 (117), 331 (17), 348 (104), 452 (18), 470 (78), 548 (13) | 550: 0 (65), 65 (14), 79 (117), 196 (14), 210 (117), 327 (14), 341 (104), 445 (14), 459 (78), 537 (13) |
| `allMid` | 1,371 (`cMid` 810 at 0, `mMid` 561 at 810) | 1,360 (`cMid` 810 at 0, `mMid` 550 at 810) |
| `midLo`, `remMid` | `[0, 1368)`, `[1368, 1371)` | `[0, 1352)`, `[1352, 1360)` |
| `topBits` low first | remMid 0 (3), salt 3, ctr0 132, ctr1 155, ctr2Lo 178, ctr3 198 (220) | remMid 0 (8), salt 8, ctr0 137, ctr1 160, ctr2Lo 183, ctr3 203 (225) |

## Confirmed wire dependencies

`Spec`: `SIG_BYTES = 2852`, `MID_BYTES = 169`, `REM_MID_BITS = 8`, `TOP_BITS = 225`, `TAIL_LIMIT = 5 ^ N_QUINTS *
2 ^ TOP_BITS`, `tail_limit_lt` (same statement), and `N`'s `GC_BITS`, `gcTarget`, `gcIdx`, `GcCleared`,
`CarryCleared`, `CtrInBounds`, `WireCodec`. `DigitsCarry`: `htP` = 15 on every layer as a `match`, `carryTarget` as
`N`, `htP_le_16 (l) : htP l ≤ 16` (Wire uses it at `carryTarget_mkCarriedNodeM` and `mkCarriedNodeM_parts`),
`acceptC_inj` restated on all `extractDigitC` coordinates (CarryFacts).

## Names (against `N`)

- Restated types: `encodeMerkleMid : … → BitVec 550` (was 561); `decodeMerkleNode` takes `mMid : BitVec 550`;
  private `decodeSigParts` takes `midLo : BitVec 1352`. Content changes: `encodeMerkleLo`, `encodeSig`, `decodeSig`.
- Same statements: `decode_cleared`, `decode_ctr`, `decode_gc`, `decode_encode`, `encode_decode`, the instance,
  every carried-node lemma (`N` already had `P ≤ 16`), `mkCarriedNodeM_parts_gc`, `gcTarget_mkCarriedNodeM`.
- `htP_le_14` is no longer used here. Other users of it in `N`: `Machine/GcL3Proof.lean`,
  `Machine/HtTreeSignProof.lean`, `Machine/WotsEvalProof.lean`.

## Build record

| Configuration | Targets | Result | Log |
|---|---|---|---|
| `Spec`, `DigitsCarry`, `F5d/*` and the two wire files | `Wire`, `CarryFacts` | `BUILD_EXIT=0` (3,396 jobs); `encode_decode`, `wots_incomparableC`: `[propext, Classical.choice, Quot.sound]`; no error or warning | `f-wire-20261206T105244.log` |
| With revised headers (comments only) | `Wire`, `CarryFacts` | `BUILD_EXIT=0`; same axioms | `f-wire-20261206T105616.log` |

The unpack and pack offsets were confirmed identical to the table above.

## Sensitivity to wire constants

No changes remain for these constants. A change of `TOP_BITS`, `MID_BYTES` or a carried
width requires a literal edit in `Wire.lean`; the table above lists every one.
