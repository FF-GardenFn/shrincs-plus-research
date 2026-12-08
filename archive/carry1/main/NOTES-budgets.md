Working notes from the build of the Carry1 budget proofs; kept for their technical detail.

# Carry1 budget proofs: compiled files and changed declarations

Base: the accepted 2,881 B leader's budget files (`submission/ShrincsGolfCandidate/Bgs4`).
Overlay: `carry1/main/lean/ShrincsGolfCandidate/Bgs4/`. Build of the complete budget chain:
`CARRY_OVERLAY=carry1/main/lean carry1/tools/vmbuild.sh c-bud ShrincsGolfCandidate.Bgs4.Budgets`,
`BUILD_EXIT=0 LOG=c-bud-20261206T023543.log`. Axiom receipt (a temporary theorem bundling the three
exports and referencing the lemmas added for CapReduce, printed and then removed, log
`c-bud-20261206T023529.log`): depends on `[propext, Classical.choice, Quot.sound]`.
`BudgetsCompleteness.lean` now also imports `Ext2899/Ext16b/PRScheme2899.lean` (it imports only
`Ext12/PosOnlyPR2899` → `Scheme`) to reuse its `T01`, `t01_ne_hmsg`, `canonTgt_congr`, `tgtX`, `tgtX_lt`.

## Per file

| File | State | In the overlay |
|---|---|---|
| `BudgetsInfra.lean` | done | yes: additions only |
| `BudgetsQueries.lean` | done, compiles unchanged | no (the leader's) |
| `BudgetsSign.lean` | done | yes |
| `BudgetsSignNum.lean` | done, compiles unchanged (numeric certificate closes as is) | no |
| `BudgetsSignPot.lean` | done, compiles unchanged | no |
| `BudgetsSignMain.lean` | done, compiles unchanged (`V_signIdeal_le`, the same `≤ 65315.48 ≤ 2^16`) | no |
| `BudgetsCompleteness.lean` | done | yes |
| `Budgets.lean` | done: proofs unchanged, comments updated (2,874 B, 2,352 blocks, `5024 · 2352 ≤ 4121 · 2874`) | yes |

No number changed: `HB`, `htSf`, the potential, `conc_tail`, `fm_pow_le_qq`, `ht_range_fail`
(`(1 − 474·N_l/2^136)^htMaxCtr l ≤ 2^-30`), `msg_tail`, `cap_tail`, `total_tail` are the leader's. With full counters
the verifier makes one probe per layer; the leader's completeness had no candidate-ambiguity term, and none is added.

## Why the leader's numbers carry over

The signer's layer-`l` search uses `decodeTargetC l (layerTgt tbl pos l)`. For every digit `c < T_l` exactly
`474 · N_HTX l · 2^120` answers are accepted, so `failMass (decodeTargetC l c) = failMass (decodeHWots l)`
(`failMass_decodeTargetC`); the targets are below their radices (`nodeDigit_lt`). In the completeness argument the
target of a path is a digit of the canonical top node, a function of circuit / `PRF` answers only (`canonTgt_congr`),
so over the eager table each block `(l, x)` has a fixed decoder `decB sk glo l x` with the leader's fail mass.

## Changed or added names

`BudgetsInfra.lean` (added, after `failMass_decodeHWots`): `hwBuildC`, `hwX_hwBuildC`, `hi_hwBuildC`, `hwBuildC_eta`,
`decodeTargetC_isSome_iff`, private `cslab_mod/div/digit/hit/lt/hit_lt/eta`, `card_decodeTargetC_some`
(`Fintype.card {a // (decodeTargetC l c a).isSome} = N_ACC l * 2^120` for `c < htDigitRadix l`),
`failMass_decodeTargetC_eq` (`= (2^136 − N_ACC l)/2^136`), `failMass_decodeTargetC`
(`failMass (decodeTargetC l c) = failMass (decodeHWots l)`). Nothing removed.

`BudgetsSign.lean`:
- `V_signHtLoopEG_attempt skSeed tbl pos hpos c0 L0 hSf hfr k X hkf hks` →
  `V_signHtLoopEG_attempt skSeed tbl tg htg pos hpos c0 L0 hSf hfr k X hkf hks`, new
  `(tg : Nat → Nat) (htg : ∀ l, l < D_LAYERS → tg l < Carry1.htDigitRadix l)`; the program is
  `signHtLoopEG skSeed tbl tg rem …`. `hSf` keeps the leader's form (`failMass (decodeHWots l)`).
- `V_attempt`, `V_trial_step`: same statements; the program inside carries `layerTgt tbl gd.pos.toNat`.
- Added `layerTgt_lt : l < D_LAYERS → layerTgt tbl pos l < Carry1.htDigitRadix l`.
- `HB`, `htSf`, `Sub`, `LoopInv`, `dangerSet`, `posWeight`, `ev_decodeHMsgT_le`: unchanged.

`BudgetsCompleteness.lean`:
- `layerFails_iff`: the miss is `Carry1.decodeTargetC l (canonTgt h skSeed pos l) (h …) = none` (was `decodeHWots l`).
- Reused from `Ext16b/PRScheme2899` (not redefined): `canonTgt_congr` (hypothesis `∀ q, T01 q → h q = h' q`),
  `tgtX`, `tgtX_lt`, `t01_ne_hmsg`.
- Added `lt3_of_t01`, `canonTgt_hOf`, `decB sk glo l x` (`= decodeTargetC l (Ext16b.tgtX (hLo sk glo) (skSeedOf sk)
  l x)`), `failMass_decB`.
- Added for the CapReduce path-rejection proof:
  `ratio_count_ge_blocks n k R Q hQcard hdisj (Bad : Nat → BitVec 256 → Prop) [∀ x, DecidablePred (Bad x)] f
  (hf : ∀ x < n, card {u // Bad x u} / 2^256 ≤ f) : ratio ≤ C(n,k) · f^(k R)`;
  `ratio_count_ge_card … Bad m (hm : ∀ x < n, card {u // Bad x u} = m) : ratio ≤ C(n,k) · (m/2^256)^(k R)`
  (the leader's `ratio_count_ge` with per-block predicates; `badQblk` is the per-query predicate);
  `ratio_count_ge_dep` (the same with a decoder per block and `failMass (dec x) ≤ f`, used by `fiber_bound`);
  `failMass_decodeTargetC_eqR l t (ht : t < htDigitRadix l) : failMass (decodeTargetC l t) = ofReal (fmR l)`;
  `fm_pow_le_qq_tgt (hl : l < D_LAYERS) (ht : t < htDigitRadix l) : failMass (decodeTargetC l t) ^ htMaxCtr l ≤ qq`.
  The count itself is `BudgetsInfra.card_decodeTargetC_some` (accepted `= N_ACC l · 2^120`) and
  `failMass_decodeTargetC` (`= failMass (decodeHWots l)`); `PRTail2899.card_rejSetT` is not imported (its imports
  reach the security modules).
- `canonCur_congr`, `layerFails_congr_hash`: hypotheses unchanged (`tag < 2`, `tag ≠ TAG_H_MSG`).
- `layerFails_iff_QB`, `badSet`, `blockBad`, `BadQ`: the decoder is `decB sk glo l x` (was `decodeHWots l`).
- `fiber_bound`: uses `ratio_count_ge_dep` (`ratio_count_ge` kept, now unused).
- Calls of `layerFails_congr` take the new `(hl4 : l < D_LAYERS)`; `evalWithAnswerFn_signHtLoopEG_gd` takes the
  target `layerTgt …`, rewritten to `canonTgt …` by `layerTgt_canon` (in `eval_signTryLoop_isSome_of_good`, `cap_link`).
- Same statements: `completeness_core`, `fail_cases`, `cap_link`, `rr_le`, `card_gw_allBad`, `badPos_card_le`, every tail.

`Budgets.lean`: no name or statement changed (`submission_completeness`, `submission_compressionBudgets`,
`submission_verificationCompressionLimit`, `submission_keygenBudget`); `OutputRefines`, `CompRefines` (in
`BudgetsInfra.lean`) unchanged.
