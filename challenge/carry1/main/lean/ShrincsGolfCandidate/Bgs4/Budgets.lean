import ShrincsGolfCandidate.Bgs4.BudgetsCompleteness

/-!
# `S = 2,874 B` Budgets (Carry1 on the `9L5` + gate-carry leader, full counters): Completeness and Compression Budgets

Carry1: the layer digests carry the four digits of the top node `auth[3][8]`; the signer aims each layer search at
its digit (`decodeTargetC l (layerTgt tbl pos l)`), whose fail mass under any fixed digit is the leader's
(`failMass_decodeTargetC`), so the sign moment and the completeness tails are the leader's. Counters are sent in
full (`HT_CANDS = 1`): the verifier makes one probe per layer.

Under the RV64IM refinement contracts `OutputRefines` / `CompRefines` (the images compute `idealProgram` and spend
exactly `compBlocks`), for the memoized-path-rejection signer (`9L5` butterfly, `K = 2300`, `htN 3 = 418`) with the
gate carry (the top tree is built once before the `H_msg` loop, `topTableM`; `decodeHMsgT` acceptance):

* `submission_completeness` — `submission.Completeness` (`≥ 1 - 2^-128` over all `2^256` messages, every key).
  Proof (`BudgetsCompleteness`): the memo never changes the returned signature (`Scheme.evalWithAnswerFn_signIdeal_eq_plain`);
  concentration of the shared rejected-path sets by a union bound over `n_l/16`-subsets of prefixes (`≤ 4 · 2^-362`,
  no i.i.d. assumption), message no-good-trial tail `≤ 2^-150`, and capped pattern tail `≤ 2^-129`; total `≤ 2^-128`.
* `submission_compressionBudgets` — `submission.CompressionBudgets`:
  keygen `394,507 ≤ 395,263` (deterministic); sign `E[2^(16 N / 3,744,996)] ≤ 65315.48 ≤ 2^16`
  (`BudgetsSign*`: `PRF_msg` × top table `zSign^394506` × a lazy-oracle moment with a potential over the number of
  path rejections, each attempt's layer `3` = `leafSkipM ≤ 941`).
* `submission_verificationCompressionLimit` — every verify run spends `≤ 2,352` blocks (one probe per layer) and
  `5024 · 2352 ≤ 4121 · 2874`.

The un-memoized (frozen v1) signer's SIGN budget is false (`sign_retry_ratio_gt_one`; and a layer-3-only memo is
false too, `analysis/lb_l3only.py`), which is why `signIdeal` memoizes layers 2 and 3.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Images (submission)
open scoped BigOperators ENNReal

/-- **Completeness.** -/
theorem submission_completeness (href : OutputRefines) : submission.Completeness :=
  completeness_core href

/-! ### Compression budgets -/

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only
    rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none =>
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only
    rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none =>
      simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

private theorem evalWithAnswerFn_honest_keygen_comp (hcomp : CompRefines)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.honest sk msg)).compressions .keygen = KEYGEN_PAD_BLOCKS :=
  evalWithAnswerFn_honest_keygen_comp_aux submission h sk msg KEYGEN_PAD_BLOCKS
    ((hcomp h .keygen sk).trans (compBlocks_keygenIdeal h sk))

private theorem evalWithAnswerFn_honest_sign_comp (href : OutputRefines) (hcomp : CompRefines)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.honest sk msg)).compressions .sign =
      compBlocks h (signIdeal (sk, msg)) := by
  have hkg : (evalWithAnswerFn h (submission.run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (keygenIdeal sk)).isSome = true
    rcases evalWithAnswerFn_keygenIdeal_exists h sk with ⟨pk, hpk⟩
    rw [hpk]; rfl
  exact evalWithAnswerFn_honest_sign_comp_aux submission h sk msg _ hkg
    ((hcomp h .sign (sk, msg)).trans (PublicScheme.compBlocks_public_sign h (sk, msg)))

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

private theorem moment_of_bound (lambda budget count : Nat) (hpos : 0 < budget)
    (hle : count ≤ budget) :
    (2 : ENNReal) ^ ((lambda : ℝ) * count / budget) ≤ (2 : ENNReal) ^ lambda := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg lambda)

/-- **Compression budgets** (`.keygen` deterministic `394,507 ≤ 395,263`; `.sign` memoized PR moment `≤ 2^16`). -/
theorem submission_compressionBudgets (href : OutputRefines) (hcomp : CompRefines) :
    submission.CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    apply expectedValue_le_of_support
    intro result hr
    rw [withRandomOracle, StateT.run'_eq, support_map] at hr
    obtain ⟨⟨value, cache⟩, hc, heq⟩ := hr
    dsimp only at heq; subst heq
    obtain ⟨h, _, hh⟩ :=
      (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
        (submission.honest sk msg) ∅ value).mpr ⟨cache, hc⟩
    rw [← hh, evalWithAnswerFn_honest_keygen_comp hcomp h sk msg]
    exact moment_of_bound COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN KEYGEN_PAD_BLOCKS
      (by unfold BUDGET_KEYGEN; norm_num) keygen_pad_blocks_le
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n
      unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle (submission.honest sk msg))
          (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> submission.honest sk msg))
          (fun n => zSign ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    rw [expectedValue_withRandomOracle_congr
      ((fun r => r.compressions .sign) <$> submission.honest sk msg)
      (Prod.snd <$> countBlocks (signIdeal (sk, msg)))
      (fun h => by
        rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
        exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg)]
    have hmap2 : expectedValue (withRandomOracle (Prod.snd <$> countBlocks (signIdeal (sk, msg))))
          (fun n => zSign ^ n) = V zSign (signIdeal (sk, msg)) ∅ := by
      rw [withRandomOracle_map', ev_map, withRandomOracle, StateT.run'_eq, ev_map]
      rfl
    rw [hmap2]
    exact V_signIdeal_le sk msg

/-- EXT-6's keygen-only statement (kept for compatibility): needs only `CompRefines`. -/
theorem submission_keygenBudget (hcomp : CompRefines) :
    ∀ secretKey (budget : Nat), Program.keygen.budget = some budget →
      expectedValue (do let message ← ($ᵗ Message : ProbComp Message)
                        withRandomOracle (submission.honest secretKey message))
        (fun result => (2 : ENNReal) ^
          ((COMPRESSION_TAIL_PARAMETER : ℝ) * (result.compressions .keygen : ℝ) / budget))
        ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  intro sk budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  simp only [Program.budget, Option.some.injEq] at hbudget
  subst hbudget
  apply expectedValue_le_of_support
  intro result hr
  rw [withRandomOracle, StateT.run'_eq, support_map] at hr
  obtain ⟨⟨value, cache⟩, hc, heq⟩ := hr
  dsimp only at heq; subst heq
  obtain ⟨h, _, hh⟩ :=
    (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
      (submission.honest sk msg) ∅ value).mpr ⟨cache, hc⟩
  rw [← hh, evalWithAnswerFn_honest_keygen_comp hcomp h sk msg]
  exact moment_of_bound COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN KEYGEN_PAD_BLOCKS
    (by unfold BUDGET_KEYGEN; norm_num) keygen_pad_blocks_le

/-- **Verification compression limit**: every verify input spends `≤ 2,352` blocks, `5024 · 2352 ≤ 4121 · 2874`. -/
theorem submission_verificationCompressionLimit (hcomp : CompRefines) :
    submission.VerificationCompressionLimit := by
  intro h input
  obtain ⟨msg, pk, w⟩ := input
  rw [hcomp h .verify (msg, pk, w)]
  have hle : compBlocks h (verifyIdeal (msg, pk, PublicWire.widen w)) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h (msg, pk, PublicWire.widen w)
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle) verify_blocks_le

end ShrincsGolfCandidate.Bgs4.Budgets
