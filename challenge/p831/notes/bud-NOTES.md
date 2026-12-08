Working notes from the build of the pilot budget and completeness proofs; kept for their technical detail.

# Budgets and completeness for the 2,831-byte pilot

## Compilation and proof checks
- `ShrincsGolfCandidate.M167_2832.BudgetsCompleteness` BUILD_EXIT=0 (build b8, log bud-20261207T064757; recorded in work/STAGE1-DONE).
- `BudgetWitnesses` BUILD_EXIT=0 (b1, source unchanged).
- b2/b3: `BudgetsInfra` compiles (one fix: `z_base_le` final ENNReal rpow conversion).
- b4/b5: `BudgetsQueries` compiles. Changes: `ordinaryL3` removed, `ordinaryL3BuildM` used
  everywhere; the build is factored through `buildL3HeapM_eq`/`finishL3`/`cost_finishL3`
  (no local re-proof of the program shape); `padOK` redefined (see CHANGED STATEMENTS);
  `onlyQueries_*` proofs go through the one-step equations `searchL3NonzeroM_succ_eq`,
  `searchL3SpineM_eq`; `geo_step` proved by `linear_combination` from `padGeo * D = p r²`;
  local `ev_const_pc` (the library `expectedValue_const` is not imported here).
- b5: `BudgetsSign`: one error (`one_le_Ujt` last case), fixed.

- b6/b7: `BudgetsCapCore` compiles (hvr via `.trans` on `href`, not `rw`: the verify input's
  signature is typed `Bytes (m167Sub ..).sizes.signature`).
- b8: `BudgetsCompleteness` compiles. `afterPad` and `Dc` made `irreducible_def` (kernel-opaque):
  with `footprint (afterPad ..)` in `Dc`, elaborator whnf (`by_cases ConcBad32`, `memDm_fts`) and the
  kernel (on `afterPad_failure`) unfolded the footprint of the 392,638-block build (max recursion /
  kernel deep recursion). New lemma `footprint_afterPad_subset_Dc`; `completeness_core` rewritten with
  explicit programs (no `let`-bound programs, `rw [if_pos rfl]` instead of `rfl` across `ite`).

- b9/b10: `Budgets` and `PRTail` compile (b10: BUILD_EXIT=0, log bud-20261207T065004, 3,499 jobs).
  `Budgets.honest_sign_charge`: the draft's `simp [Submission.honest, ...]` on `m167Sub layout image`
  gave a kernel deep recursion; replaced by an abstract-submission lemma
  `evalWithAnswerFn_honest_sign_comp_none` (generalize the keygen run, as the accepted `_aux` lemmas do).
  `PRTail.lean` unchanged (accepted file).
- b11/b12: axiom check (temporary module `BudAxiomCheck`, retired to work/): `#guard_msgs` on
  `#print axioms` of a probe using submission_completeness, submission_compressionBudgets,
  submission_verificationCompressionLimit, completeness_core, V_keygenIdeal_pilot, V_signIdeal_le,
  V_signIdealWithFuel_pilot, prob_pad_exhausted, afterPad_failure, fiber_cap_bound, canonL3Heap_hOf,
  eval_signing_preamble, signIdeal_loop_none, PRTail.pr_tail_keyOracle, PRTail.keyAvg_le:
  exactly [propext, Classical.choice, Quot.sound] (BUILD_EXIT=0, log bud-20261207T065108).

## Final numbers (as compiled)
- `V_keygenIdeal_pilot sk : V zKey (keygenIdeal sk) ∅ ≤ 61772` (zKey = 2^(16/395,263)), so the keygen
  moment is ≤ 61,772 < 65,536 = 2^16.
- `V_signIdealWithFuel_pilot : ... ≤ 61640`, `V_signIdeal_le : V zSign (signIdeal sk msg) ∅ ≤ 2^16`.
- Completeness: `Pr[all messages fail] ≤ 2^-184 (prob_pad_exhausted) + 2^-145 (afterPad_failure) ≤ 2^-128`.

## Open
- CapReduce.lean was not part of this build. It imports SecTransfer.

## CHANGED STATEMENTS
- `padOK seed` (new in the draft, BudgetsQueries): now `ordinaryL3BuildM seed >>= fun hp =>
  padFound <$> searchL3SpineM hp` (was `(match ...) <$> buildL3HeapM seed false`). Same queries
  and the same Boolean (`eval_padOK : evalWithAnswerFn h (padOK seed) = padFound (l3SearchResult h seed)`),
  stated through the observed search result.
- `eval_signing_preamble`: the security statement is unchanged; its proof uses
  `eval_signingPreamble_search` and `eval_padOK`.
- `canonL3Heap_hOf`: statement unchanged.
- `targetFnFix`, `fiber_cap_bound`, `CapEv`: unchanged (draft = accepted statements).
- `signIdeal_loop_none`: as in the draft (one extra premise vs accepted:
  `hp : evalWithAnswerFn h (padOK (skSeedOf sk)) = true`).
- `afterPad` and `Dc` (BudgetsCompleteness, draft definitions): same bodies, now `noncomputable irreducible_def`
  (kernel-opaque). Unfold with `afterPad_def`, `Dc_def`; new `footprint_afterPad_subset_Dc`.
- `ordinaryL3` (draft, BudgetsQueries): removed; `ordinaryL3BuildM` everywhere. Draft-private
  `finishHeap`/`build_factor` removed (`finishL3`/`buildL3HeapM_eq`).
- `idealProgram .keygen sk = keygenIdeal sk` (draft change vs accepted `some <$> keygenIdeal sk`):
  kept, so `OutputRefines` for keygen states the optional key.
- New: `padFound`, `eval_padOK`, `onlyQueries_padOK`, `onlyQueries_ordinaryL3BuildM`,
  `compBlocks_finishL3_le`, `ev_const_pc`.
- Exports `submission_completeness`, `submission_compressionBudgets`,
  `submission_verificationCompressionLimit`: statements as accepted.

## Decisions
- Every evaluation of the build goes through the kernel-safe lemmas (`eval_buildL3HeapM_from_search`,
  `eval_signingPreamble_search`, `canonL3Heap_eq_build`); no `rfl` across two matchers on an evaluated
  program (see SC-NOTES).
