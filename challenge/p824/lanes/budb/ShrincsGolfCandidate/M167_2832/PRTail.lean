import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness
import ShrincsGolfCandidate.M167_2832.VarDecomp

/-!
# `M167_2832` Path-Rejection Surviving-Count Tail (`PRTail.lean`)

Proves `Pr_key[|survivors| < M_PR] ≤ 2^-160` (`M_PR = 209,076,912,225`) directly from
`BudgetsCapCore` (`nL`, `bwL`, `posPref`, `layerFails`, `ratio_count_ge_dep`),
`BudgetsCompleteness` (`Q_ht`, `QB`, `badSet`, `Dlo`, `Dm`, `Dw`, `hOf`),
and `BudgetWitnesses.{mpr_loss_ok, prTailRatio_0, prTailRatio_1, prTailNat_2, prTailNat_3}`:
- `prT = [80000, 200, 18, 2]` (`htPrBits = [23, 23, 30, 92]`)
- Layers 0 & 1 via factorial-free Stirling ratio lemma `tail_stirling_ratio` (`≤ 2^-164` each)
- Layers 2 & 3 via direct exact `tail_num` (`≤ 2^-164`, `≤ 2^-161`)
- Total failure probability `≤ 3 · 2^-164 + 2^-161 ≤ 2^-160 = epsPR`!
-/

namespace ShrincsGolfCandidate.M167_2832.PRTail

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

section ClassicalPR
open Classical

private theorem probEvent_eq_ev_ind' {α : Type} (mx : ProbComp α) (P : α → Prop) :
    Pr[P | mx] = expectedValue mx (fun x => VarDecomp.ind (P x)) := by
  rw [probEvent_eq_tsum_ite, expectedValue_def]
  refine tsum_congr fun x => by unfold VarDecomp.ind; split_ifs <;> simp

/-! ### 1. Per-Layer Thresholds & Deterministic Loss Bound -/

/-- Per-layer failure thresholds certifying `HT_INST - ∑ bwL l * (prT l - 1) ≥ M_PR`. -/
def prT : Fin 4 → Nat
  | 0 => 80000
  | 1 => 200
  | 2 => 18
  | 3 => 2

/-- Path-rejection key-failure budget `2^-160`. -/
noncomputable def epsPR : ℝ := ((2 : ℝ) ^ 160)⁻¹

/-- Surviving `HTPos` positions under oracle `h` and `skSeed`. -/
noncomputable def survivors (h : Hash) (skSeed : BitVec 128) : Finset HTPos :=
  Finset.univ.filter fun p : HTPos => ∀ l : Fin 4, ¬ layerFails h skSeed l.val p

/-- Number of failed layer-`l` prefixes under oracle `h` and `skSeed`. -/
noncomputable def failCount (h : Hash) (skSeed : BitVec 128) (l : Fin 4) : Nat :=
  ((Finset.range (nL l.val)).filter fun x => layerFails h skSeed l.val (repPos l.val x)).card

theorem card_fail_layer (h : Hash) (skSeed : BitVec 128) (l : Fin 4) :
    (Finset.univ.filter fun p : HTPos => layerFails h skSeed l.val p).card ≤
      bwL l.val * failCount h skSeed l := by
  have hl : l.val < D_LAYERS := l.isLt
  have hsub : (Finset.univ.filter fun p : HTPos => layerFails h skSeed l.val p) ⊆
      ((Finset.range (nL l.val)).filter fun x => layerFails h skSeed l.val (repPos l.val x)).biUnion
        (fun x => Finset.univ.filter fun p : HTPos => posPref l.val p = x) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    have hx := posPref_lt hl p
    refine ⟨posPref l.val p, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr hx,
        (layerFails_congr_pref h skSeed hl (posPref_repPos hl hx).symm).mp hp.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
      (Finset.card_le_card fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact hp).trans
        (card_posPref_le l.val x hl))
  unfold failCount
  rw [Nat.mul_comm]
  exact h1

/-- Deterministic loss structure: `HT_INST ≤ |survivors| + ∑_l bwL l * failCount l`. -/
theorem lost_le (h : Hash) (skSeed : BitVec 128) :
    HT_INST ≤ (survivors h skSeed).card + ∑ l : Fin 4, bwL l.val * failCount h skSeed l := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset HTPos))
    (fun p : HTPos => ∀ l : Fin 4, ¬ layerFails h skSeed l.val p)
  rw [Finset.card_univ, card_htPos] at hsplit
  have hsub : (Finset.univ.filter fun p : HTPos => ¬ ∀ l : Fin 4, ¬ layerFails h skSeed l.val p) ⊆
      Finset.univ.biUnion fun l : Fin 4 =>
        Finset.univ.filter fun p : HTPos => layerFails h skSeed l.val p := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, not_forall, not_not] at hp ⊢
    exact hp
  have h2 : (Finset.univ.filter fun p : HTPos => ¬ ∀ l : Fin 4, ¬ layerFails h skSeed l.val p).card ≤
      ∑ l : Fin 4, (Finset.univ.filter fun p : HTPos => layerFails h skSeed l.val p).card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have h3 : ∑ l : Fin 4, (Finset.univ.filter fun p : HTPos => layerFails h skSeed l.val p).card ≤
      ∑ l : Fin 4, bwL l.val * failCount h skSeed l :=
    Finset.sum_le_sum fun l _ => (congrArg Finset.card (by ext p; simp)).trans_le (card_fail_layer h skSeed l)
  have hsurv : (Finset.univ.filter fun p : HTPos => ∀ l : Fin 4, ¬ layerFails h skSeed l.val p).card =
      (survivors h skSeed).card := congrArg Finset.card (by ext p; simp [survivors])
  omega

theorem lt_mpr_implies_layer_ge (h : Hash) (skSeed : BitVec 128)
    (hlt : (survivors h skSeed).card < M_PR) :
    ∃ l : Fin 4, prT l ≤ failCount h skSeed l := by
  by_contra hno
  push Not at hno
  have hl := lost_le h skSeed
  have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, bwL, prT] at hl h0 h1 h2 h3
  have hok := mpr_loss_ok
  have hH : HT_INST = 209597759488 := rfl
  have hM : M_PR = 209076912225 := rfl
  omega

/-- A fixed structural oracle determines all frozen children, including on exhaustion.
    Below the four block thresholds at least M_PR positions survive. -/
theorem survivor_floor (h : Hash) (seed : BitVec 128)
    (below : ∀ l : Fin 4, failCount h seed l < prT l) :
    M_PR ≤ (survivors h seed).card := by
  by_contra! small
  obtain ⟨l,hl⟩ := lt_mpr_implies_layer_ge h seed small
  exact (Nat.not_le_of_lt (below l)) hl

/-! ### 2. Stirling-Ratio & Direct Numeric Layer Tails -/

private theorem pow_le_three_pow_mul_factorial : ∀ k : Nat, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_three_pow_mul_factorial k
    have hstep : ((k + 1 : Nat) : ℝ) ^ (k + 1) ≤ (3 : ℝ) * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := by
      cases k with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) < (m + 1 : Nat) := by positivity
        have h1 : ((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ) = 1 + 1 / ((m + 1 : Nat) : ℝ) := by
          push_cast; field_simp
        have hexp : (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : Nat) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m + 1 : Nat) : ℝ))]) _
            _ = Real.exp (((m + 1 : Nat) : ℝ) * (1 / ((m + 1 : Nat) : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hrat : (((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ 3 := by
          rw [h1]; exact hexp.trans he3
        rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hrat
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ ((m + 1 + 1 : Nat) : ℝ) by positivity)
        linarith
    calc ((k + 1 : Nat) : ℝ) ^ (k + 1)
        ≤ 3 * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := hstep
      _ ≤ 3 * ((k + 1 : Nat) : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

/-- Factorial-free Stirling ratio bound matching `BudgetWitnesses.prTailRatio_{0,1}`:
    if `3 * n * d ≤ a * k * 2^b`, `a^m * 2 ≤ d^m`, and `E ≤ k / m`, then
    `C(n, k) · (2^-b)^k ≤ 2^-E`. -/
theorem tail_stirling_ratio {n k b a d m E : Nat} (hk0 : 0 < k) (hd0 : 0 < d) (hm0 : 0 < m)
    (h1 : 3 * n * d ≤ a * k * 2 ^ b) (h2 : a ^ m * 2 ≤ d ^ m) (h3 : E ≤ k / m) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hst := pow_le_three_pow_mul_factorial k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hkr : (k : ℝ) ^ k / k.factorial ≤ (3 : ℝ) ^ k := (div_le_iff₀ hf).mpr hst
  have hch : (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkpos k)]
    calc (n.choose k : ℝ) * (k : ℝ) ^ k
        ≤ ((n : ℝ) ^ k / k.factorial) * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by ring
      _ ≤ (n : ℝ) ^ k * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_left hkr (by positivity)
      _ = (3 : ℝ) ^ k * (n : ℝ) ^ k := mul_comm _ _
  have hratio : 3 * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ (a : ℝ) / (d : ℝ) := by
    have hR : (3 * n * d : ℝ) ≤ (a * k * 2 ^ b : ℝ) := by exact_mod_cast h1
    have hden : (0 : ℝ) < (k : ℝ) * (2 : ℝ) ^ b := mul_pos hkpos (by positivity)
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ hden hdpos]
    linarith
  have had_pow : ((a : ℝ) / (d : ℝ)) ^ m ≤ (2 : ℝ)⁻¹ := by
    rw [div_pow, div_le_iff₀ (pow_pos hdpos m)]
    have hR : ((a ^ m * 2 : Nat) : ℝ) ≤ ((d ^ m : Nat) : ℝ) := by exact_mod_cast h2
    push_cast at hR
    linarith
  have had_le1 : (a : ℝ) / (d : ℝ) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow1 : (1 : ℝ) < ((a : ℝ) / (d : ℝ)) ^ m := one_lt_pow₀ hgt hm0.ne'
    linarith
  have hmE : m * E ≤ k := by
    have := Nat.mul_div_le k m
    exact (Nat.mul_le_mul_left m h3).trans this
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k
      ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k * (((2 : ℝ) ^ b)⁻¹) ^ k := mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (3 * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((a : ℝ) / (d : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ ≤ ((a : ℝ) / (d : ℝ)) ^ (m * E) := pow_le_pow_of_le_one (by positivity) had_le1 hmE
    _ = (((a : ℝ) / (d : ℝ)) ^ m) ^ E := pow_mul _ m E
    _ ≤ ((2 : ℝ)⁻¹) ^ E := pow_le_pow_left₀ (by positivity) had_pow E
    _ = ((2 : ℝ) ^ E)⁻¹ := by rw [inv_pow]

theorem tail_num {n k b E : Nat} (h : n ^ k * 2 ^ E ≤ k.factorial * 2 ^ (b * k)) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hh : ((n ^ k * 2 ^ E : Nat) : ℝ) ≤ ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) := by exact_mod_cast h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hD : (0 : ℝ) < ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) := by positivity
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ (n : ℝ) ^ k / k.factorial * (((2 : ℝ) ^ b)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((n ^ k * 2 ^ E : Nat) : ℝ) / ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) * ((2 : ℝ) ^ E)⁻¹ := by
        push_cast; rw [pow_mul]; field_simp
        rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ 1 * ((2 : ℝ) ^ E)⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one hD).mpr hh) (by positivity)
    _ = ((2 : ℝ) ^ E)⁻¹ := one_mul _

/-- Per-layer certified bound `(nL l).choose (prT l) * failMass_l ^ (prT l * htMaxCtr l) ≤ 2^-(exp l)`. -/
private def prExp : Fin 4 → Nat
  | 0 => 164
  | 1 => 164
  | 2 => 164
  | 3 => 161

private theorem pr_layer_num (l : Fin 4) :
    ((nL l.val).choose (prT l) : ENNReal) *
        failMass (decodeHWotsTarget l.val 0) ^ (prT l * htMaxCtr l.val) ≤
      ENNReal.ofReal (((2 : ℝ) ^ prExp l)⁻¹) := by
  set fmR : ℝ := ((2 ^ 144 - N_ACC l.val : Nat) : ℝ) / 2 ^ 144
  have hfm0 : 0 ≤ fmR := by positivity
  rw [failMass_decodeHWotsTarget_zero_ofReal, mul_comm (prT l), pow_mul, ← ENNReal.ofReal_pow hfm0,
    ← ENNReal.ofReal_pow (pow_nonneg hfm0 _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hR : fmR ^ htMaxCtr l.val ≤ ((2 : ℝ) ^ htPrBits l.val)⁻¹ := by
    have h := ht_range_fail l.val l.isLt
    rwa [one_div, inv_pow] at h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hfm0 _) hR (prT l)) (Nat.cast_nonneg _)).trans ?_
  fin_cases l
  · change ((209597759488 : Nat).choose 80000 : ℝ) * (((2 : ℝ) ^ 23)⁻¹) ^ 80000 ≤ ((2 : ℝ) ^ 164)⁻¹
    exact tail_stirling_ratio (n := 209597759488) (k := 80000) (b := 23) (a := 15) (d := 16) (m := 11) (E := 164)
      (by decide) (by decide) (by decide)
      prTailRatio_0.1 prTailRatio_0.2.1 prTailRatio_0.2.2
  · change ((211288064 : Nat).choose 200 : ℝ) * (((2 : ℝ) ^ 23)⁻¹) ^ 200 ≤ ((2 : ℝ) ^ 164)⁻¹
    exact tail_stirling_ratio (n := 211288064) (k := 200) (b := 23) (a := 1) (d := 2) (m := 1) (E := 164)
      (by decide) (by decide) (by decide)
      prTailRatio_1.1 prTailRatio_1.2.1 prTailRatio_1.2.2
  · change ((212992 : Nat).choose 18 : ℝ) * (((2 : ℝ) ^ 30)⁻¹) ^ 18 ≤ ((2 : ℝ) ^ 164)⁻¹
    exact tail_num (n := 212992) (k := 18) (b := 30) (E := 164) prTailNat_2
  · change ((416 : Nat).choose 2 : ℝ) * (((2 : ℝ) ^ 92)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ 161)⁻¹
    exact tail_num (n := 416) (k := 2) (b := 92) (E := 161) prTailNat_3

/-! ### 3. Key-Oracle Surviving-Count Tail (`Pr[|survivors| < M_PR] ≤ 2^-160`) -/

/-- The key/oracle law of the real game on any finite domain `D`. -/
noncomputable def keyOracleDraw (D : Finset Query) : ProbComp (SecretKey × (D → BitVec 256)) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let g ← tableDraw D
  pure (sk, g)

/-- Fixed-`(sk, glo, gm)` fiber bound on `Dw D`: `Pr_gw[|survivors| < M_PR] ≤ 2^-160`. -/
theorem fiber_pr_gw_bound (D : Finset Query) (hht : Q_ht ⊆ D) (skSeed : BitVec 128)
    (glo : Dlo D → BitVec 256) (gm : Dm D → BitVec 256) :
    ((Finset.univ.filter fun gw : Dw D → BitVec 256 =>
        (survivors (hOf D glo gm gw) skSeed).card < M_PR).card : ENNReal) ≤
      ENNReal.ofReal epsPR * Fintype.card (Dw D → BitVec 256) := by
  set Bw := Fintype.card (Dw D → BitVec 256)
  have hfail_eq : ∀ (gw : Dw D → BitVec 256) (l : Fin 4),
      failCount (hOf D glo gm gw) skSeed l = (badSet D hht skSeed glo gw l.val).card := by
    intro gw l
    unfold failCount badSet
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hx => layerFails_iff_QB D hht skSeed glo gm gw l.isLt hx
  have hsub : (Finset.univ.filter fun gw : Dw D → BitVec 256 =>
        (survivors (hOf D glo gm gw) skSeed).card < M_PR) ⊆
      Finset.univ.biUnion (fun l : Fin 4 =>
        Finset.univ.filter fun gw : Dw D → BitVec 256 => prT l ≤ (badSet D hht skSeed glo gw l.val).card) := by
    intro gw hgw
    obtain ⟨l, hl⟩ := lt_mpr_implies_layer_ge (hOf D glo gm gw) skSeed (Finset.mem_filter.mp hgw).2
    rw [hfail_eq gw l] at hl
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  have hlayer : ∀ l : Fin 4,
      ((Finset.univ.filter fun gw : Dw D → BitVec 256 =>
          prT l ≤ (badSet D hht skSeed glo gw l.val).card).card : ENNReal) ≤
        ENNReal.ofReal (((2 : ℝ) ^ prExp l)⁻¹) * Bw := fun l => by
    have h := ratio_count_ge_dep (α := Dw D) (nL l.val) (prT l) (htMaxCtr l.val)
      (QB D hht skSeed glo l.val)
      (fun x hx => QB_card D hht skSeed glo l.isLt hx) (QB_disj D hht skSeed glo l.isLt)
      (fun x => decodeHWotsTarget l.val (carryFix D skSeed glo l.val (repPos l.val x)))
      (failMass (decodeHWotsTarget l.val 0))
      (fun x _ => le_of_eq (failMass_decodeHWotsTarget_eq_zero l.val _ (carryFix_lt D skSeed glo l.val _)))
      (fun gw => badSet D hht skSeed glo gw l.val)
      (fun gw x => by simp only [badSet, Finset.mem_filter, Finset.mem_range])
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul' (pr_layer_num l) le_rfl))
    exact congrArg Nat.cast (congrArg Finset.card (by ext gw; simp))
  have hsum4 : ∑ l : Fin 4, ENNReal.ofReal (((2 : ℝ) ^ prExp l)⁻¹) ≤ ENNReal.ofReal epsPR := by
    simp only [Fin.sum_univ_four, prExp]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold epsPR; norm_num
  calc ((Finset.univ.filter fun gw : Dw D → BitVec 256 =>
          (survivors (hOf D glo gm gw) skSeed).card < M_PR).card : ENNReal)
      ≤ (((Finset.univ.biUnion fun l : Fin 4 =>
            Finset.univ.filter fun gw : Dw D → BitVec 256 =>
              prT l ≤ (badSet D hht skSeed glo gw l.val).card).card : Nat) : ENNReal) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ l : Fin 4, ((Finset.univ.filter fun gw : Dw D → BitVec 256 =>
            prT l ≤ (badSet D hht skSeed glo gw l.val).card).card : ENNReal) := by
        rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ l : Fin 4, ENNReal.ofReal (((2 : ℝ) ^ prExp l)⁻¹) * Bw := Finset.sum_le_sum fun l _ => hlayer l
    _ = (∑ l : Fin 4, ENNReal.ofReal (((2 : ℝ) ^ prExp l)⁻¹)) * Bw := (Finset.sum_mul _ _ _).symm
    _ ≤ ENNReal.ofReal epsPR * Bw := mul_le_mul' hsum4 le_rfl

/-- Fixed-`skSeed` surviving-count tail over uniform `tableDraw D` (`Q_ht ⊆ D`). -/
theorem pr_tail_tableDraw (D : Finset Query) (hht : Q_ht ⊆ D) (skSeed : BitVec 128) :
    Pr[fun g : D → BitVec 256 => (survivors (extend D ∅ g) skSeed).card < M_PR | tableDraw D] ≤
      ENNReal.ofReal epsPR := by
  have hcard_D : (Fintype.card (D → BitVec 256) : ENNReal) =
      (Fintype.card (Dlo D → BitVec 256) : ENNReal) *
      ((Fintype.card (Dm D → BitVec 256) : ENNReal) * (Fintype.card (Dw D → BitVec 256) : ENNReal)) := by
    let eAll := (splitD D).trans (Equiv.prodCongr (Equiv.refl _) (splitH D))
    rw [Fintype.card_congr eAll, Fintype.card_prod, Fintype.card_prod]; push_cast; rfl
  rw [probEvent_eq_ev_ind', expectedValue_def]
  have htd : ∀ g : D → BitVec 256, Pr[= g | tableDraw D] = (Fintype.card (D → BitVec 256) : ENNReal)⁻¹ := by
    intro g; unfold tableDraw
    simp only [probOutput_uniformSample]
  simp_rw [htd, tsum_fintype, ← Finset.mul_sum]
  have hsum_eq : (∑ g : D → BitVec 256, VarDecomp.ind ((survivors (extend D ∅ g) skSeed).card < M_PR)) =
      ((Finset.univ.filter fun g : D → BitVec 256 => (survivors (extend D ∅ g) skSeed).card < M_PR).card : ENNReal) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ => by unfold VarDecomp.ind; split_ifs <;> simp
  rw [hsum_eq]
  let eAll := (splitD D).trans (Equiv.prodCongr (Equiv.refl _) (splitH D))
  have hcard_ev : ((Finset.univ.filter fun g : D → BitVec 256 =>
        (survivors (extend D ∅ g) skSeed).card < M_PR).card : ENNReal) ≤
      ENNReal.ofReal epsPR * (Fintype.card (D → BitVec 256) : ENNReal) := by
    have hbij : (Finset.univ.filter fun g : D → BitVec 256 =>
          (survivors (extend D ∅ g) skSeed).card < M_PR).card =
        ∑ glo : Dlo D → BitVec 256, ∑ gm : Dm D → BitVec 256,
          (Finset.univ.filter fun gw : Dw D → BitVec 256 =>
            (survivors (hOf D glo gm gw) skSeed).card < M_PR).card := by
      have h1 : (Finset.univ.filter fun g : D → BitVec 256 =>
            (survivors (extend D ∅ g) skSeed).card < M_PR).card =
          (Finset.univ.filter fun p : (Dlo D → BitVec 256) × (Dm D → BitVec 256) × (Dw D → BitVec 256) =>
            (survivors (hOf D p.1 p.2.1 p.2.2) skSeed).card < M_PR).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr (eAll.subtypeEquiv fun g => by
          have : hOf D (eAll g).1 (eAll g).2.1 (eAll g).2.2 = extend D ∅ g := by
            unfold hOf
            have hsymm : (splitD D).symm ((eAll g).1, (splitH D).symm ((eAll g).2.1, (eAll g).2.2)) = g :=
              eAll.symm_apply_apply g
            rw [hsymm]
          rw [this])
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun glo _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun gm _ => (Finset.card_filter _ _).symm
    rw [hbij, Nat.cast_sum]
    calc ∑ glo : Dlo D → BitVec 256, ((∑ gm : Dm D → BitVec 256,
            (Finset.univ.filter fun gw : Dw D → BitVec 256 =>
              (survivors (hOf D glo gm gw) skSeed).card < M_PR).card : Nat) : ENNReal)
        = ∑ glo : Dlo D → BitVec 256, ∑ gm : Dm D → BitVec 256,
            ((Finset.univ.filter fun gw : Dw D → BitVec 256 =>
              (survivors (hOf D glo gm gw) skSeed).card < M_PR).card : ENNReal) := by
          refine Finset.sum_congr rfl fun _ _ => Nat.cast_sum _ _
      _ ≤ ∑ _glo : Dlo D → BitVec 256, ∑ _gm : Dm D → BitVec 256,
            ENNReal.ofReal epsPR * Fintype.card (Dw D → BitVec 256) :=
          Finset.sum_le_sum fun glo _ => Finset.sum_le_sum fun gm _ =>
            fiber_pr_gw_bound D hht skSeed glo gm
      _ = ENNReal.ofReal epsPR * (Fintype.card (D → BitVec 256) : ENNReal) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_D]; ring
  calc (Fintype.card (D → BitVec 256) : ENNReal)⁻¹ *
        ((Finset.univ.filter fun g : D → BitVec 256 => (survivors (extend D ∅ g) skSeed).card < M_PR).card : ENNReal)
      ≤ (Fintype.card (D → BitVec 256) : ENNReal)⁻¹ *
          (ENNReal.ofReal epsPR * (Fintype.card (D → BitVec 256) : ENNReal)) := mul_le_mul' le_rfl hcard_ev
    _ = ENNReal.ofReal epsPR * ((Fintype.card (D → BitVec 256) : ENNReal)⁻¹ * (Fintype.card (D → BitVec 256) : ENNReal)) := by
        ring
    _ = ENNReal.ofReal epsPR := by
        rw [ENNReal.inv_mul_cancel (card_fun_ne_zero D) (card_fun_ne_top D), mul_one]

/-- **Key-Oracle Surviving-Count Tail (`M167_2832`):**
    `Pr[(sk, g) ← keyOracleDraw D | |survivors| < M_PR] ≤ 2^-160`. -/
theorem pr_tail_keyOracle (D : Finset Query) (hht : Q_ht ⊆ D) :
    Pr[fun ω : SecretKey × (D → BitVec 256) =>
        (survivors (extend D ∅ ω.2) (skSeedOf ω.1)).card < M_PR | keyOracleDraw D] ≤
      ENNReal.ofReal epsPR := by
  unfold keyOracleDraw
  rw [probEvent_bind_eq_tsum]
  calc ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun ω => (survivors (extend D ∅ ω.2) (skSeedOf ω.1)).card < M_PR |
            tableDraw D >>= fun g => pure (sk, g)]
      = ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun g : D → BitVec 256 => (survivors (extend D ∅ g) (skSeedOf sk)).card < M_PR | tableDraw D] := by
        refine tsum_congr fun sk => congrArg _ ?_
        rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
        refine tsum_congr fun g => ?_
        simp [probEvent_pure]
    _ ≤ ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] * ENNReal.ofReal epsPR :=
        ENNReal.tsum_le_tsum fun sk => mul_le_mul' le_rfl (pr_tail_tableDraw D hht (skSeedOf sk))
    _ = ENNReal.ofReal epsPR := by
        rw [ENNReal.tsum_mul_right]
        have h1 : (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)]) = 1 := by
          rw [tsum_fintype]
          simp only [probOutput_uniformSample, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
        rw [h1, one_mul]

/-- Generic key-averaging helper: `f ≤ β` on good keys, `f ≤ 1` always, `Pr[¬ good] ≤ ε` ⇒ `E[f] ≤ β + ε`. -/
theorem keyAvg_le {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (good : Ω → Prop) {β ε : ℝ≥0∞}
    (hf1 : ∀ ω, f ω ≤ 1) (hgood : ∀ ω, good ω → f ω ≤ β) (hbad : Pr[fun ω => ¬ good ω | σ] ≤ ε) :
    expectedValue σ f ≤ β + ε := by
  have hpt : ∀ ω, f ω ≤ β + VarDecomp.ind (¬ good ω) := fun ω => by
    by_cases hg : good ω
    · exact (hgood ω hg).trans le_self_add
    · unfold VarDecomp.ind; rw [if_pos hg]; exact (hf1 ω).trans le_add_self
  calc expectedValue σ f ≤ expectedValue σ (fun ω => β + VarDecomp.ind (¬ good ω)) := expectedValue_mono σ hpt
    _ = β + Pr[fun ω => ¬ good ω | σ] := by
        rw [expectedValue_add, expectedValue_const (VarDecomp.probFailure_probComp σ), probEvent_eq_ev_ind']
    _ ≤ β + ε := add_le_add le_rfl hbad

end ClassicalPR

end ShrincsGolfCandidate.M167_2832.PRTail
