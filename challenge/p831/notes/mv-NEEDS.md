Working notes from the build of the pilot verifier interfaces; kept for their technical detail.

# Verifier dependencies

1. `Machine/Images.lean`. The verify proofs need only `Images.verifyImage` to reduce to
   `⟨PilotImages verify words, rodataBytes⟩` (LayoutVerify's `decide +kernel` witnesses, `dataBase_verify`).
   `VfCommonHelpers.verify_init_mem` unfolds `submission`, `m167Layout`, `m167Images`, `verifyImage` with
   `simp only` and needs `dataBase_verify`; if those names change, that one `simp only` list needs the new names.
   `submission.sizes.signature` must be `S_BYTES` (2,831): the verify input is `CompactSig`.

2. `SchemeCounts.lean`. Not needed by the verifier chain any more: `VfBgsVerifyHelpers`,
   `VfCommonHelpers` and `VfStartStages` import `Scheme`; the pilot bound is
   `PilotVerifyCounts.pv_compBlocks_verifyIdeal_le`. `compBlocks_verifyIdeal_le` (if kept) is independent.

3. `Machine/Refines.lean`. The verify exports changed type/strength:
   `verify_output / verify_compressions_eq / verify_hashCalls / verify_bounded` take `raw : CompactSig`;
   `verify_cycles` now states `≤ 566200` (also `verify_cycles_le_549263`), so
   `verification_cycles : submission.VerificationCycles 566400` must become `566200` (or keep 566400 via
   `le_trans (verify_cycles …) (by decide)`); `termination`'s verify case still works with `verify_cycles`.
   Any use of `Scheme.compBlocks_verifyIdeal_le` should become `PilotVerifyCounts.pv_compBlocks_verifyIdeal_le`.

4. The verifier changes leave Params, Codec, Scheme, Sec*, Budget*, SchemeCorrect, SchemeCounts, Refines, and the
   keygen/sign files unchanged. `VfBgsVerifyHelpers.lean` changed one import line only (SchemeCounts → Scheme).

5. With the pilot keygen/sign bindings, Images.lean used the accepted verifier locally. The combined configuration uses the pilot verify code.
   LayoutVerify certifies the pilot `CODE_vf_start`/`CODE_ht_verify` and the tail sites. With that binding,
   LayoutKeygen, LayoutSign and LayoutVerify hold against the same three pilot images bound by Images.lean (pilot verifier binding).
