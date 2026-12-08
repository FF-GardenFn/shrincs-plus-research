import ShrincsGolfCandidate.Tail7.Security.Back
import ShrincsGolfCandidate.Tail7.Security.WeightGame
import ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899Final

/-!
# Tail7 security, package `Back`: per-environment cost, survivors by independence, and the weighted theorem

`tail7/SECURITY-ROUTE.md`, sections 5 and 7 (corrections 4 and 5).

* `ev_sampleEnv_indep`: under `sampleEnv` a function of `(e.v, gN)` and a function of `e.wotsRaw` are independent.
* `ev_wOf_bad_le` (deliverable 5): `E_E[wOf E · 1[bad survivors]] ≤ ε_PR · E_E[wOf E]`.
* `detachedW_final_le` (deliverable 6, first half): `Pr[finalBad ∧ w] ≤ (β(Q) + 2 ε_PR) · Pr[w]`.
* `wpt_of_front` (deliverable 6): WPT from the `Front` package's two inequalities, through the parent's numeric
  closure `O5_2899_cap`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (sampleVec Disclosed2899)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (r97Cost detBadH detGameO)
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS

/-! ### 5. Survivors by independence (deliverable 5) -/

theorem ev_sampleEnv_eq (D : Finset Query) (adv : Adversary bgs4Sizes)
    (F : ProjH.Sec → (Query → BitVec 256) → ℝ≥0∞) :
    expectedValue (ProjH.sampleEnv D adv) (fun E => F E.e E.gN) =
      expectedValue (ProjH.sampleSecNoPm D) (fun e => expectedValue (ProjH.SN D) (fun gN => F e gN)) := by
  unfold ProjH.sampleEnv
  simp only [ProjH.ev_bind, ProjO2.expectedValue_pure_eq, R97.ev_const]

theorem ev_sampleSecNoPm_eq (D : Finset Query)
    (H : CircuitVals → (WotsLeaf → Fin M_WOTS → BitVec 256) → ℝ≥0∞) :
    expectedValue (ProjH.sampleSecNoPm D) (fun e => H e.v e.wotsRaw) =
      expectedValue (sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))) (fun sv =>
        expectedValue (sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))) (fun av =>
          expectedValue (sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)) (fun w => H ⟨sv, av⟩ w))) := by
  unfold ProjH.sampleSecNoPm
  simp only [ProjH.ev_bind, ProjO2.expectedValue_pure_eq, R97.ev_const]

/-- **Independence under `sampleEnv`.** A function of `(e.v, gN)` and a function of `e.wotsRaw` factor. -/
theorem ev_sampleEnv_indep (D : Finset Query) (adv : Adversary bgs4Sizes)
    (G : CircuitVals → (Query → BitVec 256) → ℝ≥0∞) (B : (WotsLeaf → Fin M_WOTS → BitVec 256) → ℝ≥0∞) :
    expectedValue (ProjH.sampleEnv D adv) (fun E => G E.e.v E.gN * B E.e.wotsRaw) =
      expectedValue (ProjH.sampleEnv D adv) (fun E => G E.e.v E.gN) *
        expectedValue (ProjH.sampleEnv D adv) (fun E => B E.e.wotsRaw) := by
  have e1 : expectedValue (ProjH.sampleEnv D adv) (fun E => G E.e.v E.gN * B E.e.wotsRaw) =
      expectedValue (ProjH.sampleSecNoPm D) (fun e => expectedValue (ProjH.SN D) (fun gN =>
        G e.v gN * B e.wotsRaw)) :=
    ev_sampleEnv_eq D adv (fun e gN => G e.v gN * B e.wotsRaw)
  have e2 : expectedValue (ProjH.sampleEnv D adv) (fun E => G E.e.v E.gN) =
      expectedValue (ProjH.sampleSecNoPm D) (fun e => expectedValue (ProjH.SN D) (fun gN => G e.v gN)) :=
    ev_sampleEnv_eq D adv (fun e gN => G e.v gN)
  have e3 : expectedValue (ProjH.sampleEnv D adv) (fun E => B E.e.wotsRaw) =
      expectedValue (ProjH.sampleSecNoPm D) (fun e => expectedValue (ProjH.SN D) (fun _ => B e.wotsRaw)) :=
    ev_sampleEnv_eq D adv (fun e _ => B e.wotsRaw)
  rw [e1, e2, e3]
  simp only [expectedValue_mul_const, R97.ev_const]
  have f1 : expectedValue (ProjH.sampleSecNoPm D) (fun e =>
        expectedValue (ProjH.SN D) (fun gN => G e.v gN) * B e.wotsRaw) =
      expectedValue (sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))) (fun sv =>
        expectedValue (sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))) (fun av =>
          expectedValue (sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)) (fun w =>
            expectedValue (ProjH.SN D) (fun gN => G ⟨sv, av⟩ gN) * B w))) :=
    ev_sampleSecNoPm_eq D (fun v w => expectedValue (ProjH.SN D) (fun gN => G v gN) * B w)
  have f2 : expectedValue (ProjH.sampleSecNoPm D) (fun e => expectedValue (ProjH.SN D) (fun gN => G e.v gN)) =
      expectedValue (sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))) (fun sv =>
        expectedValue (sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))) (fun av =>
          expectedValue (sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)) (fun _ =>
            expectedValue (ProjH.SN D) (fun gN => G ⟨sv, av⟩ gN)))) :=
    ev_sampleSecNoPm_eq D (fun v _ => expectedValue (ProjH.SN D) (fun gN => G v gN))
  have f3 : expectedValue (ProjH.sampleSecNoPm D) (fun e => B e.wotsRaw) =
      expectedValue (sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))) (fun _ =>
        expectedValue (sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))) (fun _ =>
          expectedValue (sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)) (fun w => B w))) :=
    ev_sampleSecNoPm_eq D (fun _ w => B w)
  rw [f1, f2, f3]
  simp only [R97.ev_const_mul, R97.ev_const, expectedValue_mul_const]

/-- The survivor event of the parent's path rejection, read from `wotsRaw`. -/
def BadSurv (w : WotsLeaf → Fin M_WOTS → BitVec 256) : Prop :=
  ¬ (Ext12.M_PR ≤ (Ext12.survivors (Fwots w)).card)

theorem prob_badSurv_le (Q : ℕ) (adv : Adversary bgs4Sizes) :
    Pr[fun E : ProjH.Env => BadSurv E.e.wotsRaw | ProjH.sampleEnv (allDomain signPlain Q adv) adv] ≤
      ENNReal.ofReal Ext12.epsPR := by
  have heq : (fun E : ProjH.Env => BadSurv E.e.wotsRaw) =
      (fun E : ProjH.Env => (Ext12.survivors (Fwots E.e.wotsRaw)).card < Ext12.M_PR) := by
    funext E; exact propext not_le
  rw [heq]
  exact Ext12.pr_tail (ProjH.sampleEnv (allDomain signPlain Q adv) adv) (fun E : ProjH.Env => Fwots E.e.wotsRaw)
    (prTailHyp_sampleEnv Q adv)

/-- **Deliverable 5.** The weight (a function of `(e.v, gN)`) and the bad-survivor event (a function of
    `e.wotsRaw`) are independent under `sampleEnv`: `E_E[wOf E · 1[bad]] ≤ ε_PR · E_E[wOf E]`. -/
theorem ev_wOf_bad_le (Q : ℕ) (adv : Adversary bgs4Sizes) (c : ℕ) :
    expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv)
        (fun E => wOf c E * R97.ind (BadSurv E.e.wotsRaw)) ≤
      ENNReal.ofReal Ext12.epsPR * expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv)
        (fun E => wOf c E) := by
  set D := allDomain signPlain Q adv with hD
  have hind : expectedValue (ProjH.sampleEnv D adv) (fun E => wOf c E * R97.ind (BadSurv E.e.wotsRaw)) =
      expectedValue (ProjH.sampleEnv D adv) (fun E => wOf c E) *
        expectedValue (ProjH.sampleEnv D adv) (fun E => R97.ind (BadSurv E.e.wotsRaw)) :=
    ev_sampleEnv_indep D adv (fun v gN => if tailVal c v gN = true then 1 else 0)
      (fun w => R97.ind (BadSurv w))
  rw [hind, ← R97.probEvent_eq_ev_ind]
  exact (mul_comm _ _).le.trans (mul_le_mul' (prob_badSurv_le Q adv) le_rfl)

/-! ### 6. The weighted theorem (deliverable 6) -/

/-- The parent's per-environment cost bound, pointwise (`IdealSecure2899Final.lean`, inside
    `ideal_secure_2899_of_O`). -/
theorem r97Cost_le_beta_bad {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (adv : Adversary bgs4Sizes) (E : ProjH.Env) :
    r97Cost (ProjH.Pfam E.e) covGT c2899 (ProjH.Aof E adv Q) Q L2899 ≤
      beta2899 Q + (2 : ℝ≥0∞) * R97.ind (BadSurv E.e.wotsRaw) := by
  by_cases hg : Ext12.M_PR ≤ (Ext12.survivors (Fwots E.e.wotsRaw)).card
  · exact (r97Cost_Pfam_le_beta E adv hQ hg).trans le_self_add
  · unfold R97.ind BadSurv
    rw [if_pos hg, mul_one]
    exact (r97Cost_le_two (ProjH.Pfam E.e) covGT (ProjH.Aof E adv Q) hQ).trans le_add_self

/-- **Deliverable 6, first half.** For `Q ≤ 2^127`:
    `Pr[finalBad ∧ w | detachedWinStW signPlain] ≤ (β(Q) + 2 ε_PR) · Pr[w | detachedWinStW signPlain]`. -/
theorem detachedW_final_le (Q : ℕ) (hQ : Q ≤ 2 ^ 127) (adv : Adversary bgs4Sizes) (c : ℕ)
    (hDomT : DomT signPlain Q adv c) (hInner : WInner c) :
    Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW signPlain Q adv c] ≤
      (beta2899 Q + 2 * ENNReal.ofReal Ext12.epsPR) *
        Pr[fun r => r.2 = true | detachedWinStW signPlain Q adv c] := by
  have h4 := detachedW_finalBad_le_plain Q adv c hDomT hInner
  have hW := detachedW_weight_eq signPlain Q adv c hDomT
  have hpt : ∀ E : ProjH.Env,
      wOf c E * r97Cost (ProjH.Pfam E.e) covGT c2899 (ProjH.Aof E adv Q) Q L2899 ≤
        beta2899 Q * wOf c E + 2 * (wOf c E * R97.ind (BadSurv E.e.wotsRaw)) := by
    intro E
    calc wOf c E * r97Cost (ProjH.Pfam E.e) covGT c2899 (ProjH.Aof E adv Q) Q L2899
        ≤ wOf c E * (beta2899 Q + (2 : ℝ≥0∞) * R97.ind (BadSurv E.e.wotsRaw)) :=
          mul_le_mul' le_rfl (r97Cost_le_beta_bad hQ adv E)
      _ = beta2899 Q * wOf c E + 2 * (wOf c E * R97.ind (BadSurv E.e.wotsRaw)) := by ring
  rw [hW]
  calc Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW signPlain Q adv c]
      ≤ expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv)
          (fun E => wOf c E * r97Cost (ProjH.Pfam E.e) covGT c2899 (ProjH.Aof E adv Q) Q L2899) := h4
    _ ≤ expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv)
          (fun E => beta2899 Q * wOf c E + 2 * (wOf c E * R97.ind (BadSurv E.e.wotsRaw))) :=
        expectedValue_mono _ hpt
    _ = beta2899 Q * expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv) (fun E => wOf c E) +
          2 * expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv) (fun E => wOf c E * R97.ind (BadSurv E.e.wotsRaw)) := by
        rw [expectedValue_add, R97.ev_const_mul, R97.ev_const_mul]
    _ ≤ beta2899 Q * expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv) (fun E => wOf c E) +
          2 * (ENNReal.ofReal Ext12.epsPR * expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv) (fun E => wOf c E)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (ev_wOf_bad_le Q adv c))
    _ = (beta2899 Q + 2 * ENNReal.ofReal Ext12.epsPR) *
          expectedValue (ProjH.sampleEnv (allDomain signPlain Q adv) adv) (fun E => wOf c E) := by ring

/-- The parent's numeric closure (`O5_2899_cap`, as at the end of `ideal_secure_2899_of_O`):
    `β(Q) + 2 ε_PR + 2^-145 ≤ Q / 2^127` for `1 ≤ Q ≤ 2^127`. -/
theorem beta_eps_cap_le (Q : ℕ) (hQ1 : 1 ≤ Q) (hQ : Q ≤ 2 ^ 127) :
    beta2899 Q + ((2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  have hQq : (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 93)⁻¹ ≤ 2 ^ 34 := by
    calc (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 93)⁻¹
        ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ 93)⁻¹ := by
          gcongr; exact_mod_cast hQ
      _ = 2 ^ 34 := by
          rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 34 * 2 ^ 93 by rw [← pow_add],
            mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  have hε : (2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) ≤
      ENNReal.ofReal (2 * Ext12.epsPR + (1 / 2 : ℝ) ^ 145) := by
    rw [ENNReal.ofReal_add (by unfold Ext12.epsPR; positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hO5 := Ext12.O5_2899_cap Q hQ1 le_rfl hQq hε
  unfold beta2899
  exact hO5

/-- **WPT (deliverable 6).** From the `Front` package's two inequalities `hFront`, `hW`, the weighted inner
    bound `hInner` and the domain fact `hDomT`: for `1 ≤ Q ≤ 2^127`,
    `Pr[gameTrimmedW idealProgram Q adv c] ≤ (Q / 2^127) · Pr[fparGame c]`. -/
theorem wpt_of_front (Q : ℕ) (hQ1 : 1 ≤ Q) (hQ : Q ≤ 2 ^ 127) (adv : Adversary bgs4Sizes) (c : ℕ)
    (hDomT : DomT signPlain Q adv c) (hInner : WInner c)
    (hFront : Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW signPlain Q adv c] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅])
    (hW : Pr[fun r => r.2 = true | detachedWinStW signPlain Q adv c] ≤
      Pr[= true | (simulateQ shared (fparGame c)).run' ∅]) :
    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] := by
  have h6 := detachedW_final_le Q hQ adv c hDomT hInner
  calc Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅]
      ≤ Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW signPlain Q adv c] +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] := hFront
    _ ≤ (beta2899 Q + 2 * ENNReal.ofReal Ext12.epsPR) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] :=
        add_le_add (h6.trans (mul_le_mul' le_rfl hW)) le_rfl
    _ = (beta2899 Q + ((2 : ℝ≥0∞) * ENNReal.ofReal Ext12.epsPR + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145))) *
          Pr[= true | (simulateQ shared (fparGame c)).run' ∅] := by
        ring
    _ ≤ ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] :=
        mul_le_mul' (beta_eps_cap_le Q hQ1 hQ) le_rfl

#print axioms ev_sampleEnv_indep
#print axioms ev_wOf_bad_le
#print axioms detachedW_final_le
#print axioms beta_eps_cap_le
#print axioms wpt_of_front

end ShrincsGolfCandidate.Tail7.Security
