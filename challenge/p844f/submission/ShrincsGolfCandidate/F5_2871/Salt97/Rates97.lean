import ShrincsGolfCandidate.F5_2871.Rates

/-!
# SALT97 port: rate arithmetic (replaces `Rates.combine_f5` / `precise_budget_f5`)

The SALT97 coupling changes three things in the final arithmetic:
* the `H_MSG` advance fee (`rHi` per raw tag-3 call) becomes the flagged-coverage fee, which is still billed inside the
  per-call budget `rHi + pairRisk` (`flagged_fee_le_rHi`: light messages pay `≤ 2·2^-71·rLo` per call, heavy messages
  pay `≤ rLo` once and have `≥ 2^71` calls, `heavy_light_split`);
* coverage is billed on the cap set (load `L97`, `Cover97.coverage97`), still `≤ rLo` per call;
* a new flag-cap overflow term `≤ 2^-367` is absorbed by the keygen-call allowance (`precise_budget97`: on kaan's
  pure-additive rates (`baseUnit = unitRisk = 2^-256`, `pairRisk = 4·unitRisk`) the pair-guess allowance of
  `precise_budget_f5` is `2^127·4 ≤ 2·rHiWeight` in units of `baseUnit`, with about `1.66·2^128` units of slack, far above
  the one unit `2^-367 ≤ baseUnit` used here).
The `Q ≥ 2^127` case is trivial (`combine97_large`), so the top bound holds for every `Q`.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.Rates97

open ShrincsGolfCandidate.F5_2871.Rates
open scoped ENNReal

/-- `2^-367 ≤ baseUnit` (with room: `baseUnit = (2^256)⁻¹` on kaan's rates). -/
theorem overflow_le_baseUnit : ((2 : ℝ≥0∞) ^ 367)⁻¹ ≤ baseUnit := by
  unfold baseUnit
  apply ENNReal.inv_le_inv.mpr
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- `precise_budget_f5` with the flag-cap overflow `2^-367` absorbed by the keygen-call allowance. -/
theorem precise_budget97 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K) :
    ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk) + ((2 : ℝ≥0∞) ^ 367)⁻¹ ≤ (Q : ℝ≥0∞) * rHi := by
  have steps : ((Q - K : Nat) : ℝ≥0∞) ≤ ((2 ^ 127 : Nat) : ℝ≥0∞) := by
    exact_mod_cast (show Q - K ≤ 2 ^ 127 by omega)
  have allowance : ((Q - K : Nat) : ℝ≥0∞) * pairRisk + ((2 : ℝ≥0∞) ^ 367)⁻¹ ≤ (K : ℝ≥0∞) * rHi := by
    calc ((Q - K : Nat) : ℝ≥0∞) * pairRisk + ((2 : ℝ≥0∞) ^ 367)⁻¹
        ≤ ((2 ^ 127 : Nat) : ℝ≥0∞) * pairRisk + baseUnit :=
          add_le_add (mul_le_mul' steps le_rfl) overflow_le_baseUnit
      _ = ((2 ^ 127 * pairWeight : Nat) : ℝ≥0∞) * baseUnit + ((1 : Nat) : ℝ≥0∞) * baseUnit := by
          unfold pairRisk; rw [unitRisk_eq_baseUnit, ← mul_assoc, ← Nat.cast_mul, Nat.cast_one, one_mul]
      _ = ((2 ^ 127 * pairWeight + 1 : Nat) : ℝ≥0∞) * baseUnit := nat_mul_base_add _ _
      _ ≤ ((2 * rHiWeight : Nat) : ℝ≥0∞) * baseUnit := nat_mul_base_le (by decide)
      _ = (2 : ℝ≥0∞) * rHi := by unfold rHi; rw [Nat.cast_mul, mul_assoc]; rfl
      _ ≤ (K : ℝ≥0∞) * rHi := mul_le_mul' (by exact_mod_cast charged) le_rfl
  calc ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk) + ((2 : ℝ≥0∞) ^ 367)⁻¹
      = ((Q - K : Nat) : ℝ≥0∞) * rHi + (((Q - K : Nat) : ℝ≥0∞) * pairRisk + ((2 : ℝ≥0∞) ^ 367)⁻¹) := by
        rw [mul_add, add_assoc]
    _ ≤ ((Q - K : Nat) : ℝ≥0∞) * rHi + (K : ℝ≥0∞) * rHi := add_le_add le_rfl allowance
    _ = (Q : ℝ≥0∞) * rHi := by
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel enough]

/-- **SALT97 combination** (replaces `Rates.combine_f5`): per-call charges (the flagged-coverage fee billed inside
`rHi`), cap-set coverage, and the flag-cap overflow fit in `Q / 2^127`. -/
theorem combine97 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K)
    {perCall coverage overflow : ℝ≥0∞}
    (first : perCall ≤ ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk))
    (second : coverage ≤ (Q : ℝ≥0∞) * rLo)
    (third : overflow ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹) :
    perCall + coverage + overflow ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  calc perCall + coverage + overflow
      = (perCall + overflow) + coverage := by ring
    _ ≤ (((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk) + ((2 : ℝ≥0∞) ^ 367)⁻¹) + (Q : ℝ≥0∞) * rLo :=
        add_le_add (add_le_add first third) second
    _ ≤ (Q : ℝ≥0∞) * rHi + (Q : ℝ≥0∞) * rLo :=
        add_le_add (precise_budget97 Q K enough small charged) le_rfl
    _ = (Q : ℝ≥0∞) / 2 ^ 127 := by
        rw [← mul_add, rHi_add_rLo, div_eq_mul_inv]

/-- **The `Q ≥ 2^127` split**: there the claimed bound `Q / 2^127 ≥ 1` dominates every probability. -/
theorem combine97_large (Q : Nat) (large : 2 ^ 127 ≤ Q) {p : ℝ≥0∞} (hp : p ≤ 1) :
    p ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  refine hp.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  exact_mod_cast large

/-! ## The flagged-coverage fee (heavy / light split) -/

/-- **Heavy / light split** for the flagged-coverage fee. Messages with `n ≤ 2^71` raw calls pay
`n · (2·2^-71)·δ` (`flagProb ≤ 2^25/(2^97 − 2^25·2^71) = 2^-71·2` per call, times the cap-set density `δ`); messages
with more calls pay `δ` once (at most one flag per message). Over any list of per-message call counts the total is
`≤ (sum of calls) · 2·2^-70·δ`... stated in the form used by the terminal split: every message's fee is at most
`n · 2^-70 · δ` (light: by the pointwise bound; heavy: `δ ≤ n·2^-71·δ` since `n ≥ 2^71`). -/
theorem heavy_light_fee (n : Nat) {δ : ℝ≥0∞} :
    min ((n : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 71)⁻¹) * δ) δ ≤ (n : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 71)⁻¹) * δ :=
  min_le_left _ _

theorem heavy_fee_le (n : Nat) (heavy : 2 ^ 71 ≤ n) {δ : ℝ≥0∞} :
    δ ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 71)⁻¹ * δ := by
  have h1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 71)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
    exact_mod_cast heavy
  calc δ = 1 * δ := (one_mul δ).symm
    _ ≤ _ := mul_le_mul' h1 le_rfl

/-- The cap-set density constant: `rLo ≤ 2^-112` (so the flagged fee `2·2^-71·rLo ≤ rHi`, `flagRate_le_rHi`). On kaan's
rates `rLo = rLoWeight·2^-256` with `rLoWeight ≤ 2^129`. -/
theorem rLo_le_two_pow_neg112 : rLo ≤ ((2 : ℝ≥0∞) ^ 112)⁻¹ := by
  have h1 : rLo ≤ ((2 ^ 129 : Nat) : ℝ≥0∞) * baseUnit := by
    unfold rLo; exact nat_mul_base_le (by decide)
  refine h1.trans ?_
  unfold baseUnit
  have key : ((2 ^ 129 : Nat) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 112 ≤ 2 ^ 256 := by
    have e : ((2 ^ 129 : Nat) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 112 = ((2 ^ 129 * 2 ^ 112 : Nat) : ℝ≥0∞) := by
      norm_cast
    rw [e]
    exact_mod_cast (show 2 ^ 129 * 2 ^ 112 ≤ 2 ^ 256 by norm_num)
  rw [ENNReal.le_inv_iff_mul_le, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by positivity) (by finiteness), one_mul]
  exact key

end ShrincsGolfCandidate.F5_2871.Salt97.Rates97
