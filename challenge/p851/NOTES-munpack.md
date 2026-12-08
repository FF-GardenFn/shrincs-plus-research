Working notes from the build of the 2,851-byte signature unpacker; kept for their technical detail.

# Unpack changes and build on 483's tree, 2,851 bytes

- **Changed against 483's `Unpack2Tail.lean` / `Unpack2Proof.lean`** (prep/…/Machine/, built by counted replacements):
  tail at byte 2662 (bit 21296, was 2663/21304); top 204 bits (`u2_topNat_lt_pow204_iff`, was `…207_iff`;
  `>>> 12`, was 15; `u2_tail_lt_limit_iff` at `2^204`); `u2AllMid : BitVec 475 = top[201..203] ++ raw 20824 472`
  (was 486 = 6 ++ 480), `MidBuf112Holds` on 475 bits, `u2_mid6_eq` with 3 bits (name kept); 59 middle bytes copied,
  leftover byte `sb s5, 59(t1)` = `0x03530da3` at routine word 138; `u2CarryP` 15/15/15/15 (41 stays 16);
  `u2BitOff` 135/184/265/346/419 (end 475); mMid 340 bits with offsets 0 (40), 40 (9), 49 (72), 121 (9), 130 (72),
  202 (9), 211 (64), 275 (9), 284 (48), 332 (8); `u2BitOff_le` 475. Every statement used by other modules keeps its text.
- **Source check:** proof elaboration requires compilation. The eight verify words match the
  port map's section 4 (1217 `-1354`, 1270 `srli 12`, 1339 `59`, 1346 `0x03530da3`, 1373..1382 P = 15; the
  leftover-bit extraction `srli s5, t4, 9` unchanged); every slice and `decodeMerkleNode` offset above matches the
  Wire source; the source was 483's corrected text (identical to the merged-tree copy);
  every "60" replaced was a middle-byte count. Unknown: `topM_mkCarried'`'s side condition at P = 15.
- **Most sensitive proof steps:** the four carried-slot `rfl`s in `u2_merkle_carried` (offset or width mismatch with
  Wire), then `u2_decodeSig_eq` (`rfl`), then the remMid byte proof at i = 59 (3-bit split) in `u2_phase2_top_mid`.

## Compilation on 483

- `Machine.Unpack2Proof` from the shared overlay: `BUILD_EXIT=1` (`f-munpack-20261206T130041.log`): the four
  dispatch lemmas `u2_chk0..3` state the carried P as literals (13, 13, 12, 11) in `v.getReg .x21 = …`; fixed to 15.
- **`Machine.Unpack2Proof` (shared overlay, builds `Unpack2Tail` too): `BUILD_EXIT=0`,
  `f-munpack-20261206T130717.log`.** Axioms (scratch module importing it, `f-munpack-20261206T130824.log`):
  `unpackSig2_spec`, `u2_phase1_tail`: `[propext, Classical.choice, Quot.sound]`. No stub.
