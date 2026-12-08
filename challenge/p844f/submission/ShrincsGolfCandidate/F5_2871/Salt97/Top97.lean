import ShrincsGolfCandidate.F5_2871.SecFinishMid
import ShrincsGolfCandidate.F5_2871.Salt97.Rates97

/-!
# SALT97 P4 (top): the security combination with the flag coupling

Under SALT97 the `advance` event of the F5 proof changes meaning: an early hit (a raw `H_MSG` query on a message's
accepted salt before it is signed) is no longer a loss; it is *flagged* and its answer is an early-tape cell, so the
signer replays it. What remains a loss is
* a flagged answer covered by the cap set (charged per raw tag-3 call inside `advanceRate = rHi`,
  `Rates97.heavy_fee_le` / `flagRate_le_rHi`), and
* more than `EARLY_CAP` flags (`≤ 2^-367` for the whole game, `Salt97.flag_count_tail`).
So the only change at the top is that the advance hypothesis gains the additive constant `2^-367`, which the
keygen-call allowance absorbs (`Rates97.combine97`). Coverage (`hc`) is the cap-set coverage (`Cover97.coverage97`, load
`≤ L97`), still `≤ Q · rLo`.

Both theorems below are PROVED; they are drop-in replacements for `Security.trace_risk_bound_precise` and
`SecFinish.planted_bound_of_monitor` (same arguments, `ha` with `+ 2^-367`).
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Top

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Requests Spec SecAdvance Rates
open scoped ENNReal

/-- SALT97 replacement of `Security.trace_risk_bound_precise`: `ha` carries the flag-cap overflow `2^-367`. -/
theorem trace_risk_bound_precise97 {α : Type} (p : ProbComp α) (qs : α → List Query) (Q : Nat)
    (enough : Spec.KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q - Spec.KEYGEN_CALLS)
    (key advance coverage binding : α → Prop)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map Security.keyRate).sum))
    (ha : Pr[advance | p] ≤
      expectedValue p (fun z => ((qs z).map advanceRate).sum) + ((2 : ℝ≥0∞) ^ 367)⁻¹)
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map Security.bindingRate).sum))
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * rLo) :
    Pr[fun z => ((key z ∨ advance z) ∨ binding z) ∨ coverage z | p] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  have charged : expectedValue p (fun z => ((qs z).map Security.keyRate).sum) +
      expectedValue p (fun z => ((qs z).map advanceRate).sum) +
      expectedValue p (fun z => ((qs z).map Security.bindingRate).sum) ≤
      ((Q - Spec.KEYGEN_CALLS : Nat) : ENNReal) * (rHi + pairRisk) := by
    simp only [← expectedValue_add]
    refine (expectedValue_mono_of_support
      (fun z hz => (Security.precise_trace_rates (qs z)).trans ?_)).trans_eq (SecCoverage.mean_const p _)
    exact mul_le_mul' (by exact_mod_cast bounded z hz) le_rfl
  calc
    _ ≤ Pr[fun z => (key z ∨ advance z) ∨ binding z | p] + Pr[coverage | p] :=
      probEvent_or_le _ _ _
    _ ≤ Pr[key | p] + Pr[advance | p] + Pr[binding | p] + Pr[coverage | p] :=
      add_le_add ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)) le_rfl
    _ ≤ expectedValue p (fun z => ((qs z).map Security.keyRate).sum) +
          (expectedValue p (fun z => ((qs z).map advanceRate).sum) + ((2 : ℝ≥0∞) ^ 367)⁻¹) +
          expectedValue p (fun z => ((qs z).map Security.bindingRate).sum) + Pr[coverage | p] :=
      add_le_add (add_le_add (add_le_add hk ha) hb) le_rfl
    _ = (expectedValue p (fun z => ((qs z).map Security.keyRate).sum) +
          expectedValue p (fun z => ((qs z).map advanceRate).sum) +
          expectedValue p (fun z => ((qs z).map Security.bindingRate).sum)) + Pr[coverage | p] +
          ((2 : ℝ≥0∞) ^ 367)⁻¹ := by ring
    _ ≤ _ := by
      rw [SECURITY_BITS]
      exact Salt97.Rates97.combine97 Q Spec.KEYGEN_CALLS enough small (by decide) charged hc le_rfl

/-- SALT97 replacement of `SecFinish.planted_bound_of_monitor` (same arguments; `ha` with `+ 2^-367`). -/
theorem planted_bound_of_monitor97 (layout : Layout) (image : Program → Riscv.Image)
    {α : Type} (a : F5Adversary) (residual : Finset Query)
    (Q : Nat) (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (p : ProbComp α) (qs : α → List Query)
    (key advance coverage binding : α → Prop)
    (transfer : Pr[CutWin Won Q | plantedRun layout image a residual] ≤
      Pr[fun z => ((key z ∨ advance z) ∨ binding z) ∨ coverage z | p])
    (bounded : ∀ z ∈ support p, (qs z).length ≤ Q - KEYGEN_CALLS)
    (hk : Pr[key | p] ≤ expectedValue p (fun z => ((qs z).map Security.keyRate).sum))
    (ha : Pr[advance | p] ≤
      expectedValue p (fun z => ((qs z).map SecAdvance.advanceRate).sum) + ((2 : ℝ≥0∞) ^ 367)⁻¹)
    (hb : Pr[binding | p] ≤ expectedValue p (fun z => ((qs z).map Security.bindingRate).sum))
    (hc : Pr[coverage | p] ≤ (Q : ENNReal) * Rates.rLo) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment (f5Sub layout image) Security.entries a (addedQueries a residual)] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  rw [idealExperiment_planted]
  exact transfer.trans (trace_risk_bound_precise97 p qs Q enough small bounded
    key advance coverage binding hk ha hb hc)

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Top
