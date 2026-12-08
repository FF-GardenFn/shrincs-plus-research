Working notes from the build of the 2,852-byte signature packer; kept for their technical detail.

# `pack_sig` on the 2,852-byte wire

`N` = the 2,854-byte base (`submission/ShrincsGolfCandidate/F5_2871`).
Files: `lean/ShrincsGolfCandidate/F5_2871/Machine/PackSigNodes.lean`, `PackSigProof.lean`: patched copies of `N`'s files.
The patches apply directly to `N`; both `N`'s originals and the patched files are retained. `scripts/nodes.py`, `scripts/proof.py` regenerate them from `N` by
counted replacements; `scripts/topbits_new.lean`, `scripts/topstore_new.lean` are the two rewritten blocks.

## State

- Both files BUILD in isolation (`f-mpack-20261206T111426.log`) with `Images`,
  `AutoLayout`, `Digits`, `Base`, `DenseAt` and a draft `CommonHelpers`. `packSig_spec`:
  `[propext, Classical.choice, Quot.sound]`. The combined proof depends on `Base` and `CommonHelpers`.
- One more change found at the first build: `N`'s dispatch triples `ps_triple39/42/45/48` state the loaded `s5`
  literally (13, 13, 12, 11): now 15 each (51 stays 16).
- No dependency on the unpack proof: `N`'s `PackSigNodes` imports `SigCodecHelpers` and has its own `psCarryP`,
  `psByteOff`, `psBitOff`.

## Code checked against `asm/mk_src.py`

Sign words (pack word = image word - 450): 490, 493, 496, 499 `li s5, 15` (slot 41 stays 16); 554 `li t3, 169`;
561 `lbu t0, 169(t0)`; 576..591 top shifts `8, 56, 8, 56, 8, 9, 32, 55, 9, 11`; **610 `jal zero, ps_top_shim`**;
**612 `addi t1, t1, -1728`** (zero loop from limb 8); 652 `addi s0, s0, -1244` (tail at byte 2772).
`ps_top_shim` = sign words 344..349 (0x1560): `slli t1,a5,32; srli t1,t1,32; sd t1,48(t0); srli t1,a5,32;
sd t1,56(t0); jal zero,0x198c`. Reason: the 225-bit top's last word has 33 bits; limbs must be below 2^32.

## Changes against `N`

PackSigNodes: `sigAllMid : BitVec 1360` (was 1371); `psCarryP` 15, 15, 15, 15, 16 (was 13, 13, 12, 11, 16);
`psBitOff` `810+13j`, `889+13(j-6)`, `1020+13(j-16)`, `1151+13(j-26)`, `1269+13(j-35)`; `psBitOff_le` bound 1360;
`maskLow1536_1375_zeroExtend` keeps `N`'s name at width 1360; region lemmas on the new middle offsets (65, 14, 117,
14, 117, 14, 104, 14, 78, 13; carried at 65, 196, 327, 445, slot 41 at 537). `ps_phase1_nodes`: `N`'s statement.

PackSigProof: `sigTopBits ... ++ (sigAllMid s).extractLsb' 1352 8`; `topBits_limbs_eq` rewritten (four words, the
fourth `= (sigTopBits s).extractLsb' 192 64`); `topBits_limb_lo/hi` take `k < 4`; `encodeSig_mid_byte` (`k < 169`),
`encodeSig_tail_byte` (2772), `ps_mid_copy_loop` (169 rounds), `ps_tail_zero_loop` (limbs 8..19, 12 rounds),
`ps_tail_store_loop` (2772); in `packSig_spec` the top store is three blocks (`[143..160]`, the shim, `[161..164]`).
`packSig_spec`: `N`'s statement and bounds (`st ≤ 30000`, `cyc ≤ 32000`).

## Build record

| Configuration | Target | Result | Log |
|---|---|---|---|
| Initial `Images` | `PackSigNodes` | 1: `Images` | `f-mpack-20261206T110321.log` |
| With assembly `Digits` | `PackSigNodes` | 1: `CommonHelpers` (N's, needs the whole-program change) | `f-mpack-20261206T110431.log` |
| With draft `CommonHelpers` | `PackSigNodes` | 1: dispatch triples state 13/13/12/11 | `f-mpack-20261206T110743.log` |
| Dispatch triples corrected | `PackSigNodes` | **0** | `f-mpack-20261206T111058.log` |
| Same | `PackSigProof` | **0** (41 s); `packSig_spec` clean axioms | `f-mpack-20261206T111324.log` |
| Combined `Images`/`AutoLayout`/`Digits` | both | **0** | `f-mpack-20261206T111426.log` |
