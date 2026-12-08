Working notes from the build of the 2,852-byte signature unpacker; kept for their technical detail.

# Unpacking the 2,852-byte wire

`N` = the 2,854-byte base. Files: `Machine/UnpackSigTail.lean`,
`Machine/UnpackSigProof.lean`, re-done on `N`'s files (not the merge) with the earlier edit as the pattern. The scratch `*_edit.py` scripts applied counted replacements to `N`'s copies.

## Verified code words (`asm/LAYOUT.md`, verifier)

436 tail at 2772; 480/481/483 range check from limb 8 with `limb 7 >>> 1`; 504..530 remMid 8, salt at 8, ctr0 137,
ctr1 160, ctr2Lo 183 (`andi 2047`, `slli 9`); 535 `srli t5, t4, 11`; 536 `jal us_c3_shim` (words 317..321 at
0x14f4: `lui t6, 2; ld t6, -1736(t6); slli t6, t6, 21; or t5, t5, t6; jal 538`), word 537 skipped; 551/558 169
middle bytes, remMid byte 169 (`0x0b5304a3`); 588..600 P = 15.

## Statements (against `N`)

UnpackSigTail: `us_phase1_tail`, `us_phase2_top_mid` same statements with tail bit 22176 (was 22192) and
`allMid : BitVec 1360 := topBits.extractLsb' 0 8 ++ raw.extractLsb' 20824 1352` (was 1371 = 0 3 ++ 1368); bounds
kept. New private `topNat_lt_pow256_iff_limbs_zero`, `topNat_lt_pow225_iff` (retire `topNat_lt_pow220_iff`);
`tailNat_lt_limit_iff` at 2^225; `bv_word_of_limbs` at 2^225; T3 is now `(topBits.extractLsb' 192 32).zeroExtend 64`
(limb 6 only); new symbolic blocks `usSymC3Shim` (`VF_CODE_us_c3_shim`), `usSymCtrSt3` (word 111).

UnpackSigProof (helpers used for packing): `merkleCarryP` 5/15/25/34 -> 15 (was 13, 13, 12, 11), 41 -> 16
unchanged; `merkleByteOff` unchanged; `merkleBitOff` 810 + 13j, 889 + 13(j-6), 1020 + 13(j-16), 1151 + 13(j-26),
1269 + 13(j-35) (was 891, 1024, 1158, 1280); `merkleBitOff_le` bound 1360 (was 1371); `_succ` and `merkleByteOff_le`
same text. `unpackSig_spec` same statement and bounds.

## Build record

| Configuration | Target | Result | Log |
|---|---|---|---|
| `F5d/MunpackPure` (the Merkle helpers and the decode lemmas, Wire only) | `F5d.MunpackPure` | `BUILD_EXIT=0` | `f-munpack-20261206T105854.log` |
| `Digits`, `Images`, `AutoLayout`, revised `Base`, draft `CommonHelpers` and the unpack sources | `Machine.UnpackSigProof` (builds `UnpackSigTail`) | **`BUILD_EXIT=0`**, no stub; `unpackSig_spec`: `[propext, Classical.choice, Quot.sound]` | `f-munpack-20261206T110401.log`, `...110918.log` |
| With N's Base | `Machine.UnpackSigProof` | `BUILD_EXIT=1` in N's `Machine/Base.lean` before the unpack proofs | `f-munpack-20261206T110942.log` |
| With Base, DenseAt, CommonHelpers, Digits, Images and AutoLayout | **`Machine.UnpackSigProof`** | **`BUILD_EXIT=0`**; `unpackSig_spec`: `[propext, Classical.choice, Quot.sound]` | **`f-munpack-20261206T112310.log`** |

## Result

- Both files compile together without a stub, with the axioms listed above.
