Working notes from the build of the F5 signature unpacker; kept for their technical detail.

# The verifier’s `unpack_sig` at 2,870 bytes

Paths: `CH` = `challenge`, `F` = the leader's
`submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = the overlay
`CH/f5/lean/ShrincsGolfCandidate/F5_2871`. `ov/` denotes the scratch overlay.

The overlay includes `O/Machine/UnpackSigTail.lean` and `O/Machine/UnpackSigProof.lean`, patched from the parent.
`Machine/SigCodecHelpers.lean` builds unchanged: it contains no width, offset or size literal and is not in the overlay.

## The code (verify image, `VF_CODE_unpack_sig`, 237 words at `0x16ac`, unchanged length)

Changed words (index in the routine: old -> new): 9 `addi s0, s0, -1225 -> -1226` (tail at wire byte 2790);
56 `addi t2, zero, 0 -> jal zero, us_top_shim`; 77 `andi s5, t1, 127 -> 63`; 78, 79, 84, 85, 88 (salt at top bit 6:
shifts 7/57 -> 6/58); 93 (ctr0 `srli 8 -> 7`); 97 (ctr1 `srli 31 -> 30`); 101, 102, 103 (ctr2: `srli 55 -> 54`,
`andi 2047 -> 1023`, `slli 9 -> 10`); 108 (ctr3 `srli 11 -> 10`); 124 (`addi t3, zero, 171 -> 170`); 131
(`sb s5, 171(t1) -> 170(t1)`); 161, 165, 169, 173 (carried P 13, 14, 13, 11 -> 15, 16, 15, 14). New code outside the
routine: `us_top_shim` = `VF_CODE_us_top_shim` at `0x14f4` (verify words 317..319): `ld t2, -8(t0)` (limb 6),
`srli t2, t2, 31`, `jal zero, us_chk_top` (word 57 of the routine). Checked by diffing the leader's and the new
`VF_CODE_unpack_sig` word lists (AutoLayout): exactly these 20 indices differ; `divmod_u32`, `bit_get`,
`load_le_bytes` are unchanged.

## Restated (old -> new)

UnpackSigTail:
- new `usSymTopShim` (symbolic block of `VF_CODE_us_top_shim`), `usIndepTopShim`, `usMemNilTopShim` (private).
- `us_tail_load_loop` (private): `80 + 2791 + 4i -> 80 + 2790 + 4i`, `raw.extractLsb' 22328 640 -> 22320 640`.
- new `topNat_lt_pow223_iff_limbs_zero` (private): `(topNat / 2^(32*6)) % 2^32 / 2^31 = 0 ∧ (limbs 7..19 zero)
  ↔ topNat < 2^223` (for `topNat < 2^640`); the leader's 224-bit lemma is kept and used by it.
- `tailNat_lt_limit_iff` (private): `tailNat / 5^N_QUINTS < 2^224 -> < 2^223 ↔ tailNat < TAIL_LIMIT`.
- `us_phase1_tail` (public): same statement with `tailNat := (raw.extractLsb' 22320 640).toNat` (was 22328); bounds
  kept (4,700 steps, 7,500 cycles; three more steps through the shim).
- `us_mid_copy_loop` (private): 171 bytes -> 170.
- `bv_word_of_limbs` (private): premise `topNat < 2^224 -> < 2^223`.
- `us_phase2_top_mid` (public): `allMid : BitVec 1375 := topBits.extractLsb' 0 7 ++ raw.extractLsb' 20960 1368`
  -> `BitVec 1366 := topBits.extractLsb' 0 6 ++ raw.extractLsb' 20960 1360`; tail offset 22320; bounds kept (1,300).
- `us_epilogue`, `usSub`, `us_q_inner_loop`, `us_q13_grp_loop`, `us_chk_top_loop`, `us_mid_zero_loop`: unchanged.

UnpackSigProof:
- `merkleCarryP`: 5/15/25/34 -> 15, 16, 15, 14 (was 13, 14, 13, 11).
- `merkleByteOff`: unchanged.
- `merkleBitOff`: 816 + 13j (j <= 5); 895 + 13(j-6) (j <= 15); 1025 + 13(j-16) (j <= 25); 1156 + 13(j-26)
  (j <= 34); 1275 + 13(j-35) (was 897, 1029, 1162, 1284).
- `merkleByteOff_succ`, `merkleBitOff_succ`, `merkleByteOff_le`: same statements.
- `merkleBitOff_le`: bound 1375 -> 1366.
- `decodeSig_eq_sigFromNodes`, `us_chain_loop`, `decodeMerkleNode_uncarried`, `decodeMerkleNode_carried`,
  `us_merkle_loop`, `sigMerkleNode_decodeSig_q` (private): `allMid : BitVec 1366`, mMid `816 550`, tail 22320, top
  field offsets 6/135/158/182/202, Merkle middle offsets 0, 65 (14), 79, 196 (13), 209, 326 (14), 340, 444 (15), 459.
- `carried_shift_lo_eq`, `carried_shift_hi_eq` (private): premise `P ≤ 14 -> P ≤ 16`.
- `unpackSig_spec` (public): statement and bounds unchanged (36,000 steps, 40,000 cycles).

## Build record

| Overlay | Target | Result | Log |
|---|---|---|---|
| scratch (shared overlay + every pin + the two unpack modules) | `Machine.UnpackSigProof` (builds `UnpackSigTail` too) | `BUILD_EXIT=0`, no stub | `f-munpack-20261206T064438.log` |
| scratch, `#print axioms` added | `Machine.UnpackSigProof` | `BUILD_EXIT=0`; `unpackSig_spec`: `[propext, Classical.choice, Quot.sound]`; 41 s wall for the run | `f-munpack-20261206T064612.log` |
| **shared overlay (pins applied by the script)** | **`Machine.UnpackSigProof`** | **`BUILD_EXIT=0`** (same bytes as the scratch run) | **`f-munpack-20261206T064703.log`** |

## Result

Both files are in the shared overlay, compile, contain no stub, `sorry`, `admit`, `axiom`, `#eval`, `run_cmd` or
`native_decide`, and end (UnpackSigProof) with `#print axioms` for `us_phase1_tail`, `us_phase2_top_mid`,
`unpackSig_spec`. `unpackSig_spec` keeps the leader's statement and bounds (36,000 steps, 40,000 cycles):
The top-level machine proof uses it unchanged. The shim's three steps fit inside phase 1's unchanged bounds (4,700 / 7,500).
