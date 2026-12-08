import ShrincsGolfCandidate.F5_2871.SecGame97
import ShrincsGolfCandidate.F5_2871.Salt97.Cover97
import ShrincsGolfCandidate.F5_2871.Salt97.Margin97

/-!
# SALT97 cap-set coverage

The coverage history of the flagged game is the cap set `capHistory d e = earlyHistory d ++ earlyHistory e`: the decoded
digest tape (`LIFETIME` i.i.d. uniform accepted answers) followed by the decoded early tape (`EARLY_CAP` more). Its law is a
uniform history of length `LIFETIME + EARLY_CAP = L97`, which `Cover97.coverage97` prices at `Rates.rLo` at the gate
`BGS_GATE_LIM = 1889`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode BgsCover
open SecAdvance (Row)
open SecPlanting (Circuit)
open Salt97.Program97 Salt97.FlagStep
open scoped ENNReal

variable {tgt : Nat → Nat}

variable (tgt) in
/-- The coverage bound at the cap-set load (`SecCoverage.CoverageBound` with `L97` for `2^40`). -/
def CoverageBound97 (r : ℝ≥0∞) : Prop :=
  ∀ n, n ≤ Salt97.GateA.L97 →
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        (hmsgAcceptT tgt) p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ r

/-- `Cover97.coverage97` at the tree's gate. -/
theorem f5_coverageBound97 : CoverageBound97 tgt Rates.rLo := fun n hn =>
  Salt97.Cover97.coverage97 BGS_GATE_LIM (by decide) tgt n hn

/-- `Cover97.coverage97_margin` at the tree's gate (the rate that leaves room for the flagged-cover term). -/
theorem f5_coverageBound97_margin : CoverageBound97 tgt Salt97.Cover97.rLoM := fun n hn =>
  Salt97.Cover97.coverage97_margin BGS_GATE_LIM (by decide) tgt n hn

theorem mean_density97 {r : ℝ≥0∞} (cov : CoverageBound97 tgt r) (n : Nat) (hn : n ≤ Salt97.GateA.L97) :
    expectedValue (List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))) (SecCoverage.density tgt) ≤ r := by
  have ht := cov n hn
  rw [probEvent_bind_eq_expectedValue] at ht
  apply le_trans _ ht
  apply expectedValue_mono
  intro history
  rw [show (do
      let x ← ($ᵗ BitVec 256)
      pure (history, x)) = (fun x => (history, x)) <$> ($ᵗ BitVec 256) by
        simp [map_eq_bind_pure_comp], probEvent_map]
  exact le_rfl

/-- The early tape is `sampleList` of one early cell. -/
theorem sampleEarly_eq (k : Nat) : sampleEarly tgt k = sampleList (drawEarly tgt) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sampleEarly, sampleList, ih]

/-- `sampleList` of a sum length splits into two independent lists. -/
theorem sampleList_add {α : Type} (p : ProbComp α) (n k : Nat) :
    sampleList p (n + k) = (do
      let a ← sampleList p n
      let b ← sampleList p k
      pure (a ++ b)) := by
  induction n with
  | zero => simp [sampleList]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [sampleList, ih, bind_assoc, pure_bind, List.cons_append]

/-- `F / (F * S) = S⁻¹` in `ℝ≥0∞` for a nonzero natural `F`. -/
private theorem div_natCast_mul_self (F Sp : Nat) (hF : F ≠ 0) :
    (F : ℝ≥0∞) / ((F * Sp : Nat) : ℝ≥0∞) = ((Sp : Nat) : ℝ≥0∞)⁻¹ := by
  have h0 : (F : ℝ≥0∞) ≠ 0 := by exact_mod_cast hF
  have ht : (F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht),
    mul_comm _ ((Sp : ℝ≥0∞))⁻¹, mul_assoc, ENNReal.inv_mul_cancel h0 ht, mul_one]

/-- One early cell, decoded, is a uniform decoded tuple: every decoded fibre of the keyed gate has the same size. -/
theorem drawEarly_decode : 𝒮[decodeHMsg <$> drawEarly tgt] = 𝒮[$ᵗ HMsgDecoded] := by
  classical
  set A : Finset (BitVec 256) := Finset.univ.filter (fun a : BitVec 256 => hmsgAcceptT tgt a = true) with hA
  have hcardA : A.card = HMSG_ACCEPT_COUNT := (card_hmsgAcceptT_eq tgt).trans card_hmsgAccept
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hcardA]; decide)
  have : Nonempty A := hne.to_subtype
  let _ : SampleableType A := SampleableType.ofFintype _
  have hdraw : drawEarly tgt = (fun z : A => z.1) <$> ($ᵗ A) := by
    unfold drawEarly drawAcc uniformOf; rw [dif_pos hne]
  apply evalSPMF_ext_iff.mpr
  intro d
  rw [hdraw, Functor.map_map, ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_uniformSample,
    probOutput_uniformSample, card_HMsgDecoded]
  have hfib : (Finset.univ.filter ((fun x => x = d) ∘ fun a : A => decodeHMsg a.1)).card =
      HMSG_FIBER_SIZE := by
    rw [← card_hmsgAcceptT_fiber tgt d]
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hz ⊢
      exact ⟨(Finset.mem_filter.mp z.2).2, hz⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]; exact hx.2, rfl⟩
  rw [hfib, Fintype.card_coe, hcardA, hmsg_accept_eq_mul]
  exact div_natCast_mul_self _ _ (by decide)

/-- The decoded early tape is a uniform list. -/
theorem sampleEarly_decode (k : Nat) :
    𝒮[List.map decodeHMsg <$> sampleEarly tgt k] = 𝒮[List.ofFn <$> ($ᵗ (Fin k → HMsgDecoded))] := by
  rw [sampleEarly_eq]
  exact (sampleList_map _ _ _ drawEarly_decode k).trans (uniformList k)

/-- Concatenating two independent uniform lists gives a uniform list of the sum length. -/
theorem uniformList_append (n k : Nat) :
    𝒮[(do
      let a ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
      let b ← List.ofFn <$> ($ᵗ (Fin k → HMsgDecoded))
      pure (a ++ b))] = 𝒮[List.ofFn <$> ($ᵗ (Fin (n + k) → HMsgDecoded))] := by
  rw [← uniformList (n + k), sampleList_add, evalSPMF_bind, evalSPMF_bind, uniformList n]
  congr 1
  funext a
  rw [evalSPMF_bind, evalSPMF_bind, uniformList k]

/-- The cap-set load: `LIFETIME + EARLY_CAP = L97`. -/
theorem lifetime_add_early : LIFETIME + Salt97.EARLY_CAP = Salt97.GateA.L97 := by
  unfold LIFETIME Salt97.EARLY_CAP Salt97.GateA.L97
  norm_num

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
/-- Cap-set coverage for any tape sizes with `n + k ≤ L97`. -/
theorem capCoverage_gen {r : ℝ≥0∞} (cov : CoverageBound97 tgt r) (n k : Nat) (hnk : n + k ≤ Salt97.GateA.L97) :
    expectedValue (sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => pure (d, e))
      (fun p => (SecCoverage.density tgt) (capHistory p.1 p.2)) ≤ r := by
  have swapMean {α : Type} (p q : ProbComp α) (eq : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
      expectedValue p f = expectedValue q f := by
    simp only [expectedValue, probOutput_def, eq]
  let joint : ProbComp (List (BitVec 256) × List (BitVec 256)) :=
    sampleEarly tgt n >>= fun d => sampleEarly tgt k >>= fun e => pure (d, e)
  have capLaw : 𝒮[(fun p : List (BitVec 256) × List (BitVec 256) => capHistory p.1 p.2) <$> joint] =
      𝒮[List.ofFn <$> ($ᵗ (Fin (n + k) → HMsgDecoded))] := by
    have h1 : (fun p : List (BitVec 256) × List (BitVec 256) => capHistory p.1 p.2) <$> joint =
        (List.map decodeHMsg <$> sampleEarly tgt n) >>= fun a =>
          (List.map decodeHMsg <$> sampleEarly tgt k) >>= fun b => pure (a ++ b) := by
      simp only [joint, capHistory, earlyHistory, map_bind, map_pure, bind_map_left]
    rw [h1, ← uniformList_append n k, evalSPMF_bind, evalSPMF_bind, sampleEarly_decode n]
    apply bind_congr
    intro a
    rw [evalSPMF_bind, evalSPMF_bind, sampleEarly_decode k]
  rw [← expectedValue_map joint (fun p : List (BitVec 256) × List (BitVec 256) => capHistory p.1 p.2)
    (SecCoverage.density tgt), swapMean _ _ capLaw]
  exact mean_density97 cov (n + k) hnk

/-- **Cap-set coverage (S4)** at the game's sizes: `LIFETIME` digest cells and `EARLY_CAP` early cells. -/
theorem capCoverage97 {r : ℝ≥0∞} (cov : CoverageBound97 tgt r) :
    expectedValue (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e => pure (d, e))
      (fun p => (SecCoverage.density tgt) (capHistory p.1 p.2)) ≤ r :=
  capCoverage_gen cov LIFETIME Salt97.EARLY_CAP (le_of_eq lifetime_add_early)

/-- Cap-set coverage under a per-run budget (counterpart of `tapeCoverage_budget`). -/
theorem capCoverage_budget97 {r : ℝ≥0∞} (cov : CoverageBound97 tgt r) {α : Type} (Q : Nat)
    (run : List (BitVec 256) → List (BitVec 256) → ProbComp α) (covered : α → Prop)
    (charge : ∀ d e, Pr[covered | run d e] ≤ (Q : ENNReal) * (SecCoverage.density tgt) (capHistory d e)) :
    Pr[covered | sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e => run d e] ≤
      (Q : ENNReal) * r := by
  have hsplit : (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e => run d e) =
      (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e => pure (d, e)) >>=
        fun p => run p.1 p.2 := by
    simp only [bind_assoc, pure_bind]
  rw [hsplit, probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
    pure (d, e)) (fun p : List (BitVec 256) × List (BitVec 256) => charge p.1 p.2)).trans ?_
  have factor :
      expectedValue (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e => pure (d, e))
          (fun p => (Q : ENNReal) * (SecCoverage.density tgt) (capHistory p.1 p.2)) =
        (Q : ENNReal) *
          expectedValue (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e => pure (d, e))
            (fun p => (SecCoverage.density tgt) (capHistory p.1 p.2)) := by
    simp only [expectedValue, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => mul_left_comm _ _ _
  rw [factor]
  exact mul_le_mul' le_rfl (capCoverage97 cov)

/-- **Adaptive cap-set coverage** (counterpart of `adaptiveTapeCoverage`): for any program run under the flagged
observer on the cap set, given the one-step charge of `step97` and a budget of `Q` probes, a covered fresh answer has
probability at most `Q · rLo`. -/
theorem adaptiveCapCoverage97 {r : ℝ≥0∞} (cov : CoverageBound97 tgt r) {α : Type} (Q : Nat)
    (charge : ∀ d e, SecObserve97.StepCharge97 tgt (capHistory d e))
    (program : List (BitVec 256) → List (BitVec 256) → OracleComp SecAdvance.TapeSpec α)
    (bounded : ∀ d e z, z ∈ support ((SecObserve97.observe97 tgt) (capHistory d e) (program d e)
      (init97 d e, d)) → z.calls.length ≤ Q) :
    Pr[fun z => z.hit = true | sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
      (SecObserve97.observe97 tgt) (capHistory d e) (program d e) (init97 d e, d)] ≤
      (Q : ENNReal) * r := by
  apply capCoverage_budget97 cov Q
  intro t e
  let history := capHistory t e
  have sum_le (qs : List Query) :
      (qs.map ((SecCoverage.rate tgt) history)).sum ≤ (qs.length : ENNReal) * (SecCoverage.density tgt) history := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have step : (SecCoverage.rate tgt) history q ≤ (SecCoverage.density tgt) history := by
        unfold SecCoverage.rate; split <;> simp
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm ((qs.length : ENNReal) * (SecCoverage.density tgt) history)]
      exact add_le_add step ih
  refine (SecObserve97.coverage97_charge history (charge t e) (program t e) _).trans ?_
  refine (expectedValue_mono_of_support (fun z hz => (sum_le z.calls).trans ?_)).trans_eq
    (SecCoverage.mean_const _ _)
  exact mul_le_mul' (by exact_mod_cast bounded t e z hz) le_rfl

end ShrincsGolfCandidate.F5_2871.SecFinish
