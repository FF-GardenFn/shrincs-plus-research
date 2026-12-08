Working notes from the build of the 2,831-byte pilot verifier proofs; kept for their technical detail.

# Machine proofs for verification

## Modules compiled in the working build
- BUILD_EXIT=0: Images (local), LayoutVerify, VfCommonHelpers, the 7 Wide unpack files, VfBgsVerify*,
  VfHtVerifyChains, PilotLastJoin, VfHtVerifyClimbLoop, VfHtVerifyClimb, VfHtVerifyLayer, VfHtVerifyProof,
  PilotExpand, PilotVerifyCounts, VfStartStages.
- VerifyProof: BUILD_EXIT=0 LOG=mv-20261207T044528.log (builds every module above as
  its dependency). Scan of all changed and new files: no sorry, axiom, native_decide, #eval, run_cmd, elab/macro/syntax.

## What is proved (shapes)
- `PilotExpand.vf_expand_spec`: from `0x28b0` with `readBuffer s 80 S_BYTES = C`, exactly 1069 steps/cycles to
  `0x1ccc` with `readBuffer t 80 WIDE_BYTES = expandCompact C`; only t0..t2 change; memory only in words
  `[0xa50, 0xb60)`. Loop invariant `ExpandBytes` (bytes `(0xa55 + j, 0xb5f]` hold their left neighbour).
- `PilotLastJoin.vf_restore_spec`: `restore_byte` + `restore_product` = `authTopRestore q0 r x` exactly;
  `none` → `ht_verify[255]` (hv_fail), <= 23 steps / 35 cycles, no store; `some y` → `ht_verify[197]` with
  `NodeAt AUTH_TOP y`, <= 26 steps / 38 cycles, writes only `[0x1340, 0x1358)`. Arithmetic: `restore_byte_word`
  (wrapping SUB/MUL mod 256 = Nat `99 (x + 255 r) mod 256`), `restore_q_words` (q0 | d = q0 + d, high limb kept),
  `restore_q_lt` (q0 + d < 132·2^104), then the accepted `u128_mul_add_merkle` (strict y < M, equality rejected).
- `VfHtVerifyClimbLoop`: `hv_mk_tail_spec` ([197..227], <= 58 / 190), ordinary `hv_mk_iter_spec` (not ly=3 ∧ k=8),
  `hv_mk_loop_spec` (rem+1 iterations; exit 182 if more remain else 228; x24/x25/x26 tracked), and
  `hv_mk_top_spec` (layer 3, k = 8: [182..189] → restore → tail; <= 93 steps / 237 cycles; ideal is literally the
  Scheme's `match authTopRestore … | some y => let (left,right) := if lf/256 = 0 …; hQuery (wireH 3 tree 0 8 …)`).
- `hv_climb_finish_spec`: Option-valued; layer 3 = 8 ordinary joins + top iteration; bound
  `26 + 67·htClimbN ly + (if ly = 3 then 26 else 0)` steps, `… 199… + 38` cycles; frame adds `[0x1340,0x1358)`;
  `hvClimbFinishClob` gains x30, x31.
- `hv_layer_spec`: third argument is the residue `carryMsg`; new hypotheses `p.authTopRem % 256 = 0`,
  `carryMsg < HMSG_T_MSG`, restore code sites; bounds `if ly = 2 then 37000 else if ly = 3 then 18326 else 18300`
  steps and `… 107100 / 76638 / 76600` cycles.
- `htVerify_spec`: `htVerifyIdealM gd p carryMsg …`; the accepted 92,000 steps / 337,000 cycles still hold
  (the old sum left 62 / 62 of slack; the top layer adds 26 / 38). Frame adds `(0x1340, 0x1358)`.
- `VfStartStages`: `vf_skip_spec` ([30] → [52], 1 step) replaces `vf_authTop_spec`; `verifyIdeal_bounded` on
  `CompactSig`.
- `VerifyProof.verify_execSim` (CompactSig input): `exit`, `compressions = compBlocks`, `cycles ≤ 549263`.
  Exports `verify_output`, `verify_compressions_eq`, `verify_compressions` (≤ 2,322 via
  `PilotVerifyCounts.pv_compBlocks_verifyIdeal_le`), `verify_cycles_le_549263`, `verify_cycles` (≤ 566,200),
  `verify_hashCalls`, `verify_bounded`.

## Decisions
- SchemeCounts (accepted) does not compile against the pilot Scheme (BUILD_EXIT=1, lines 161/171, buildL3HeapM);
  the verifier chain used only `compBlocks_verifyIdeal_le` from it. So `VfBgsVerifyHelpers`,
  `VfCommonHelpers`, `VfStartStages` import `Scheme` instead (nothing else was used), and the pilot bound is
  `M167_2831/Machine/PilotVerifyCounts.lean` (accepted counting lemmas copied under `pv_` names, own namespace;
  no clash with the port of SchemeCounts). The one-line import change to VfBgsVerifyHelpers is the only edit there.
- Unpack shards: `readBuffer s 80 S_BYTES = raw` with `raw : Sig` no longer typechecks (S_BYTES = 2831,
  Sig = Bytes WIDE_BYTES); `S_BYTES` → `WIDE_BYTES` in VfDivmodLimbsProof, VfUnpackSig{Loops,Small,R2,R0c,R0m1,
  Proof}. Pure rename; the statements are the accepted Wide statements (MACHINE.md listed these files as
  byte-identical; CHANGES-def.md correctly predicted the type error).
- LayoutVerify binds `CODE_vf_start`/`CODE_ht_verify` to `PilotLayout`'s lists (MACHINE.md proof-port map).
- Restore blocks are addressed from the ht_verify base: `restore_byte = base + 0x460`,
  `restore_product = base - 0x13f8`; the generic HT specs carry the two extra `CodeAt` hypotheses.
- `htAuthList` (VfHtVerifyHelpers, unchanged) still appends a top sibling on layer 3; the pilot climb uses
  `auth0 :: midAuth` for 8 joins. `htVerifyClimbM_congr` + `htAuthList3_getD_lt` (VfHtVerifyClimb) relate them
  (only entries < 8 are read), so the helpers file stays unchanged.
- Differences from MACHINE.md: none in substance. MACHINE.md's per-layer top bound 18,326 / 76,638 is what
  `hv_layer_spec` states; its whole-HT 92,026 / 337,038 is not needed (the accepted 92,000 / 337,000 absorb it),
  and the post-H_msg 499,000 envelope also absorbs the +38 (the removed early block cost up to 35), so the proved
  total is 549,263 exactly as MACHINE.md's sum (the proof's own tally is 549,224 + slack).

## Remaining dependencies
- Images.lean requires a binding with `verifyImage = ⟨PilotImages verify words, rodataBytes⟩`.
- Refines.lean still names `compBlocks_verifyIdeal_le` (SchemeCounts) and `verify_cycles … ≤ 566400`;
  the pilot exports are `PilotVerifyCounts.pv_compBlocks_verifyIdeal_le` and `verify_cycles … ≤ 566200`.
