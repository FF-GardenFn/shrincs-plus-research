import ShrincsGolf
-- Ported from 0dd17b80 `Bgs4/Ext2899/EarlyChernoff2899.lean` for SALT97: the arithmetic only;
-- the two `expectedValue` helpers it used from the game file `EarlyFresh2899` are restated below.
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# EXT-10 · From factorial moments to the second moment and the Chernoff tail (`EarlyChernoff2899.lean`)

`FMHyp mx K Q q` is EXT-2's `AdaptiveEarlyHitBound` read on a `ProbComp` in `ℝ≥0∞`:
`E[C(K, j)] ≤ C(Q, j)·q^j` for every `j`.

* `ev_sq_le_of_FM`: `E[K²] ≤ Q·q + (Q·q)²`.
* `ev_pow_le_of_FM`: `E[(1 + w)^K] ≤ (1 + w·q)^Q` for every `w` (the binomial MGF).
* `tail_le_of_FM`: `Pr[N < K] ≤ (1 + w·q)^Q / (1 + w)^(N+1)` (Markov on the MGF).
* `tail_cap_le`: with `w = 2⁻¹¹`, `Q·q ≤ 2^31` and the cap `N = 2^31 + 2^20`, `Pr[N < K] ≤ e^-255`.
  Derivation (no Poisson heuristics): `(1 + wq)^Q ≤ e^{wQq} ≤ e^{2^20}` and
  `(1 + w)^{N+1} ≥ e^{(N+1)(w − w²/2)}`, from `e^{w − w²/2} ≤ 1 + w` (Taylor bound `Real.exp_bound`, n = 3).
  The exponent is `2^20 − (2^31 + 2^20 + 1)(2⁻¹¹ − 2⁻²³) = −255.875 + 2⁻¹¹ − 2⁻²³ ≤ −255`.
  (`e^-256` does **not** follow from `Q·q ≤ 2^31` alone: the exact Poisson exponent is
  `μ((1+δ)ln(1+δ) − δ) ≈ 256 − 1/24`. Carrying `p ≥ 2^-16.4` in `q = (2 − p)/2^97` would raise it to about 262;
  that is not needed, since the closure only needs `τ ≪ 2^-127`.)
* `exp_neg255_le`: `e^-255 ≤ 2^-367`.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.EarlyTail

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option maxHeartbeats 1000000

theorem ev_const {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    expectedValue mx (fun _ => c) = c := by
  rw [expectedValue_def, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub]
  simp

theorem ev_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * F x) = c * expectedValue mx F := by
  rw [show (fun x => c * F x) = (fun x => F x * c) by funext x; ring, expectedValue_mul_const, mul_comm]

/-- EXT-2's interface `AdaptiveEarlyHitBound`, read on a `ProbComp` in `ℝ≥0∞`. -/
def FMHyp {α : Type} (mx : ProbComp α) (K : α → ℕ) (Q : ℕ) (q : ℝ≥0∞) : Prop :=
  ∀ j, expectedValue mx (fun x => ((K x).choose j : ℝ≥0∞)) ≤ (Q.choose j : ℝ≥0∞) * q ^ j

theorem sq_eq_add_two_choose : ∀ n : ℕ, n ^ 2 = n + 2 * n.choose 2
  | 0 => rfl
  | n + 1 => by
      have ih := sq_eq_add_two_choose n
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith [ih]

/-- **Second moment** from the first two factorial moments: `E[K²] ≤ Q·q + (Q·q)²`. -/
theorem ev_sq_le_of_FM {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) :
    expectedValue mx (fun x => (K x : ℝ≥0∞) ^ 2) ≤ (Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2 := by
  have hpt : (fun x => (K x : ℝ≥0∞) ^ 2) =
      (fun x => ((K x).choose 1 : ℝ≥0∞) + 2 * ((K x).choose 2 : ℝ≥0∞)) := by
    funext x
    rw [Nat.choose_one_right]
    exact_mod_cast sq_eq_add_two_choose (K x)
  rw [hpt, expectedValue_add, ev_const_mul]
  have h1 := h 1
  have h2 := h 2
  rw [Nat.choose_one_right, pow_one] at h1
  refine add_le_add h1 ((mul_le_mul' le_rfl h2).trans ?_)
  have hQ : (2 * (Q.choose 2 : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) ^ 2 := by
    have := sq_eq_add_two_choose Q
    exact_mod_cast (show 2 * Q.choose 2 ≤ Q ^ 2 by omega)
  calc 2 * ((Q.choose 2 : ℝ≥0∞) * q ^ 2) = (2 * (Q.choose 2 : ℝ≥0∞)) * q ^ 2 := by ring
    _ ≤ (Q : ℝ≥0∞) ^ 2 * q ^ 2 := mul_le_mul' hQ le_rfl
    _ = ((Q : ℝ≥0∞) * q) ^ 2 := by ring

theorem one_add_pow_eq_tsum (w : ℝ≥0∞) (n : ℕ) :
    (1 + w) ^ n = ∑' j, (n.choose j : ℝ≥0∞) * w ^ j := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- **Binomial MGF**: `E[(1 + w)^K] ≤ (1 + w·q)^Q`. -/
theorem ev_pow_le_of_FM {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (w : ℝ≥0∞) :
    expectedValue mx (fun x => (1 + w) ^ K x) ≤ (1 + w * q) ^ Q := by
  simp_rw [one_add_pow_eq_tsum]
  rw [expectedValue_def]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  calc ∑' x, Pr[= x | mx] * (((K x).choose j : ℝ≥0∞) * w ^ j)
      = (∑' x, Pr[= x | mx] * ((K x).choose j : ℝ≥0∞)) * w ^ j := by
        rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun x => ?_; ring
    _ = expectedValue mx (fun x => ((K x).choose j : ℝ≥0∞)) * w ^ j := by rw [expectedValue_def]
    _ ≤ ((Q.choose j : ℝ≥0∞) * q ^ j) * w ^ j := mul_le_mul' (h j) le_rfl
    _ = (Q.choose j : ℝ≥0∞) * (w * q) ^ j := by ring

/-- **Markov on the MGF**: `Pr[N < K] ≤ (1 + w·q)^Q / (1 + w)^(N+1)`. -/
theorem tail_le_of_FM {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (w : ℝ≥0∞) (hw : w ≠ ⊤) (N : ℕ) :
    Pr[fun x => N < K x | mx] ≤ (1 + w * q) ^ Q / (1 + w) ^ (N + 1) := by
  classical
  have hpos : (1 + w) ^ (N + 1) ≠ 0 := pow_ne_zero _ (by simp)
  have htop : (1 + w) ^ (N + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, hw⟩)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)]
  refine le_trans ?_ (ev_pow_le_of_FM h w)
  rw [← expectedValue_ite_one, ← expectedValue_mul_const]
  apply expectedValue_mono; intro x
  split_ifs with hx
  · rw [one_mul]
    exact pow_le_pow_right₀ le_self_add (by omega)
  · rw [zero_mul]; exact bot_le

/-! ### The numbers at the cap `N = 2^31 + 2^20` -/

theorem exp_w_le : Real.exp (1 / 2048 - (1 / 2048) ^ 2 / 2) ≤ 1 + 1 / 2048 := by
  set x : ℝ := 1 / 2048 - (1 / 2048) ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by rw [hx]; norm_num
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0, hx]; norm_num
  have hb := Real.exp_bound hx1 (n := 3) (by norm_num)
  have hb' := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_nonneg hx0] at hb'
  norm_num at hb'
  rw [hx]
  norm_num
  linarith

theorem exp_neg255_le : Real.exp (-255) ≤ 1 / 2 ^ 367 := by
  rw [le_div_iff₀ (by positivity), ← Real.rpow_natCast, Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ 367 = Real.exp (367 * Real.log 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  rw [h2, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have := Real.log_two_lt_d9
  linarith

/-- The cap arithmetic: `(1 + wq)^Q/(1 + w)^(N+1) ≤ e^-255` for `w = 1/2048`, `Q·q ≤ 2^31`,
    `N = 2^31 + 2^20`. -/
theorem cap_ratio_le (Q : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
    (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2048)) ^ (2 ^ 31 + 2 ^ 20 + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ 2 ^ 31 := by
    have h := ENNReal.toReal_mono (by norm_num) hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    simpa using h
  set n : ℕ := 2 ^ 31 + 2 ^ 20 + 1 with hn
  -- numerator
  have hnum : (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q = ENNReal.ofReal ((1 + qr / 2048) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 2; ring
  have hnum_le : (1 + qr / 2048) ^ Q ≤ Real.exp (2 ^ 20) := by
    calc (1 + qr / 2048) ^ Q ≤ Real.exp (qr / 2048) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (qr / 2048)]
      _ = Real.exp (Q * (qr / 2048)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 ^ 20) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  -- denominator
  have hden : (1 + ENNReal.ofReal (1 / 2048)) ^ n = ENNReal.ofReal ((1 + 1 / 2048) ^ n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
  have hden_ge : Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) ≤ (1 + 1 / 2048) ^ n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_w_le n
  have hdpos : 0 < ((1 : ℝ) + 1 / 2048) ^ n := by positivity
  rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hdpos]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + qr / 2048) ^ Q / (1 + 1 / 2048) ^ n
      ≤ Real.exp (2 ^ 20) / Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (2 ^ 20 - n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr
        rw [hn]; push_cast; norm_num

/-- **Chernoff tail at the cap.** With EXT-2's factorial moments at rate `q` and `Q·q ≤ 2^31`
    (the design: `Q ≤ 2^127`, `q = (2 − p)/2^97`), `Pr[2^31 + 2^20 < K] ≤ e^-255 ≤ 2^-367`. -/
theorem tail_cap_le {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
    Pr[fun x => 2 ^ 31 + 2 ^ 20 < K x | mx] ≤ ENNReal.ofReal (Real.exp (-255)) :=
  (tail_le_of_FM h (ENNReal.ofReal (1 / 2048)) ENNReal.ofReal_ne_top (2 ^ 31 + 2 ^ 20)).trans (cap_ratio_le Q q hq hQq)

theorem ofReal_exp_neg255_le : ENNReal.ofReal (Real.exp (-255)) ≤ (2 ^ 367 : ℝ≥0∞)⁻¹ := by
  calc ENNReal.ofReal (Real.exp (-255)) ≤ ENNReal.ofReal (1 / 2 ^ 367) :=
        ENNReal.ofReal_le_ofReal exp_neg255_le
    _ = (2 ^ 367 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat]

end ShrincsGolfCandidate.F5_2871.Salt97.EarlyTail
