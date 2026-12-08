import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5_2871 4-Layer Pure Power-of-2 Hypertree Parameters, WOTS+C Tuple Counts, and Fermat-5 Residue Counts

Derived from submission ecf9306b's file of the same name (Apache 2.0). Changed for the dense layer labels
(FF-GardenFn, submissions 8e750bc8 and c25fe452): this header. The layer digest is read as one number and
ranked over all tuples of sum `S` (`DigitsCarry`), so every layer carries `P = 15` label bits; `htLLo` and `htLHi`
remain as definitions. Changed for the layer parameters: `htW` (`w = 43` on layer 1, `w = 52` on layer 2),
`htTargetSum`, `htVerifyChains_values` and `layerCount` (exact counts of the tuples, by inclusion-exclusion).

4 hypertree layers (`T = 2^37`, `htGrpShift = 0`, full transmitted WOTS counters):
- Layer 0: `N = 1024 (h = 10), l = 23, w = 36, V = 361, S = 444, P = 15, ctrBits = 23`
- Layer 1: `N = 1024 (h = 10), l = 22, w = 43, V = 407, S = 517, P = 15, ctrBits = 23`
- Layer 2: `N =  512 (h =  9), l = 21, w = 52, V = 461, S = 610, P = 15, ctrBits = 23`
- Layer 3: `N =  256 (h =  8), l = 20, w = 69, V = 509, S = 851, P = 15, ctrBits = 22`
-/

namespace ShrincsGolfCandidate.F5_2871.Digits

open BigOperators

def htN : Fin 4 → Nat
  | ⟨0, _⟩ => 1024
  | ⟨1, _⟩ => 1024
  | ⟨2, _⟩ => 512
  | ⟨3, _⟩ => 256

def htH : Fin 4 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 8

def htW : Fin 4 → Nat
  | ⟨0, _⟩ => 36
  | ⟨1, _⟩ => 43
  | ⟨2, _⟩ => 52
  | ⟨3, _⟩ => 69

def htLLo : Fin 4 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 9

/-- High digits including the derived last digit (`htLHiC = htLHi - 1`). -/
def htLHi : Fin 4 → Nat
  | ⟨0, _⟩ => 13
  | ⟨1, _⟩ => 12
  | ⟨2, _⟩ => 11
  | ⟨3, _⟩ => 11

def htL (layer : Fin 4) : Nat := htLLo layer + htLHi layer

def htLimLo (layer : Fin 4) : Nat := (htW layer) ^ (htLLo layer)

def htTargetSum : Fin 4 → Nat
  | ⟨0, _⟩ => 444
  | ⟨1, _⟩ => 517
  | ⟨2, _⟩ => 610
  | ⟨3, _⟩ => 851

def htVerifyChains (layer : Fin 4) : Nat := htL layer * (htW layer - 1) - htTargetSum layer

def htCtrBits : Fin 4 → Nat
  | ⟨0, _⟩ => 23
  | ⟨1, _⟩ => 23
  | ⟨2, _⟩ => 23
  | ⟨3, _⟩ => 22

/-- Exact per-layer WOTS counter search capacity (all 4 layers pure powers of 2). -/
def htCtrCap : Fin 4 → Nat
  | ⟨0, _⟩ => 2 ^ 23
  | ⟨1, _⟩ => 2 ^ 23
  | ⟨2, _⟩ => 2 ^ 23
  | ⟨3, _⟩ => 2 ^ 22

theorem htCtrCap_pos (layer : Fin 4) : 0 < htCtrCap layer := by fin_cases layer <;> decide
theorem htCtrCap_le_bits (layer : Fin 4) : htCtrCap layer ≤ 2 ^ htCtrBits layer := by fin_cases layer <;> decide

def htGm (layer : Fin 4) : Nat := htCtrCap layer - 1

theorem htL_values :
    htL ⟨0, by decide⟩ = 23 ∧ htL ⟨1, by decide⟩ = 22 ∧
    htL ⟨2, by decide⟩ = 21 ∧ htL ⟨3, by decide⟩ = 20 := by decide

theorem htVerifyChains_values :
    htVerifyChains ⟨0, by decide⟩ = 361 ∧ htVerifyChains ⟨1, by decide⟩ = 407 ∧
    htVerifyChains ⟨2, by decide⟩ = 461 ∧ htVerifyChains ⟨3, by decide⟩ = 509 := by decide

theorem htL_le_23 (layer : Fin 4) : htL layer ≤ 23 := by
  fin_cases layer <;> decide

theorem htW_pos (layer : Fin 4) : 0 < htW layer := by
  fin_cases layer <;> decide

theorem htLimLo_pos (layer : Fin 4) : 0 < htLimLo layer := by
  fin_cases layer <;> decide

theorem htLimLo_lt (layer : Fin 4) : htLimLo layer < 2 ^ 64 := by
  fin_cases layer <;> decide

theorem htN_eq_pow (layer : Fin 4) : htN layer = 2 ^ htH layer := by
  fin_cases layer <;> decide

theorem htH_pos (layer : Fin 4) : 0 < htH layer := by
  fin_cases layer <;> decide

/-- Extract `i`-th base-`w` digit of `x`. -/
def baseWDigit (w x i : Nat) : Nat := (x / w ^ i) % w

/-- Reassemble `k` base-`w` digits into a natural `< w^k`. -/
def ofBaseW (w k : Nat) (f : Fin k → Nat) : Nat :=
  ∑ i : Fin k, f i * w ^ i.val

theorem ofBaseW_lt (w : Nat) (_hw : 0 < w) (k : Nat) (f : Fin k → Nat) (hf : ∀ i, f i < w) :
    ofBaseW w k f < w ^ k := by
  induction k with
  | zero => simp [ofBaseW]
  | succ k ih =>
    unfold ofBaseW
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last k) + 1 ≤ w := hf (Fin.last k)
    calc (∑ i : Fin k, f i.castSucc * w ^ i.val) + f (Fin.last k) * w ^ k
        < w ^ k + f (Fin.last k) * w ^ k := Nat.add_lt_add_right h1 _
      _ = (f (Fin.last k) + 1) * w ^ k := by ring
      _ ≤ w * w ^ k := Nat.mul_le_mul_right _ h2
      _ = w ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem baseWDigit_ofBaseW (w : Nat) (hw : 0 < w) (k : Nat) (f : Fin k → Nat)
    (hf : ∀ i, f i < w) (j : Fin k) :
    baseWDigit w (ofBaseW w k f) j.val = f j := by
  unfold baseWDigit ofBaseW
  have hsplit :
      (∑ i : Fin k, f i * w ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val) +
      f j * w ^ j.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * w ^ i.val) := by
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin k => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hu : ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val) < w ^ j.val := by
    have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val) =
        ofBaseW w j.val (fun i => f ⟨i.val, by omega⟩) := by
      unfold ofBaseW
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]; exact ofBaseW_lt w hw j.val _ (fun i => hf _)
  have hhi : ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * w ^ i.val) =
      q * w ^ (j.val + 1) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * w ^ (i.val - (j.val + 1)), ?_⟩
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]; congr 2; omega
  obtain ⟨q, hq⟩ := hhi
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * w ^ i.val
  have hpow : w ^ (j.val + 1) = w * w ^ j.val := by rw [pow_succ, mul_comm]
  rw [hpow, show lo + f j * w ^ j.val + q * (w * w ^ j.val) = lo + (f j + q * w) * w ^ j.val by ring]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hw), Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf j)]

theorem ofBaseW_baseWDigit (w : Nat) (_hw : 0 < w) (k x : Nat) (hx : x < w ^ k) :
    ofBaseW w k (fun i => baseWDigit w x i.val) = x := by
  induction k generalizing x with
  | zero => simp only [pow_zero] at hx; simp [ofBaseW]; omega
  | succ k ih =>
    unfold ofBaseW baseWDigit
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv_lt : x / w < w ^ k := by
      rw [pow_succ, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hsub : (∑ i : Fin k, ((x / w ^ (i.val + 1)) % w) * w ^ (i.val + 1)) =
        w * ofBaseW w k (fun i => baseWDigit w (x / w) i.val) := by
      unfold ofBaseW baseWDigit
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hsub, ih (x / w) hdiv_lt, add_comm, Nat.div_add_mod]

/-- WOTS+C incomparability: equal digit sums and pointwise `≤` imply pointwise equality. -/
theorem wots_incomparable {k : Nat} {d₁ d₂ : Fin k → Nat}
    (hsum : (∑ i : Fin k, d₁ i) = ∑ i : Fin k, d₂ i)
    (hle : ∀ i : Fin k, d₁ i ≤ d₂ i) :
    ∀ i : Fin k, d₁ i = d₂ i := by
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  have hlt : d₁ j < d₂ j := Nat.lt_of_le_of_ne (hle j) hj
  have hsum_lt : (∑ i : Fin k, d₁ i) < ∑ i : Fin k, d₂ i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
  omega

/-- Exact number of tuples in `(Fin w)^l` summing to `htTargetSum layer`. -/
def layerCount : Fin 4 → Nat
  | ⟨0, _⟩ => 3535134770306161933811723357283680
  | ⟨1, _⟩ => 3800864655108282568197987214697380
  | ⟨2, _⟩ => 3527723737377588651634916705773161
  | ⟨3, _⟩ => 4305270769137141355009978598234700

/-- Exact count of `(w2, w3) : BitVec 64 × BitVec 64` with `(w2 % 35 + 16 * (w3 % 35)) % 35 = r` (`r < 11`). -/
def QUINT_PAIR_0 : Nat := 2 ^ 128 / 35 + 1

/-- Exact count of `(w2, w3) : BitVec 64 × BitVec 64` with `(w2 % 35 + 16 * (w3 % 35)) % 35 = r` (`11 ≤ r < 35`). -/
def QUINT_PAIR_NZ : Nat := 2 ^ 128 / 35

theorem quint_pair_spec : 35 * QUINT_PAIR_NZ + 11 = 2 ^ 128 := by decide

/-! ### Exact Inclusion–Exclusion Counting via Generating Polynomials -/

section InclExcl
open Polynomial

private noncomputable def polyUnitZ (w : Nat) : Polynomial ℤ :=
  ∑ i ∈ Finset.range w, X ^ i

private theorem polyUnitZ_mul_one_sub_X (w : Nat) :
    polyUnitZ w * (1 - X) = 1 - X ^ w := by
  unfold polyUnitZ
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private theorem polyUnitZ_pow_coeff (w k s : Nat) :
    ((polyUnitZ w) ^ k).coeff s =
      ((Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s)).card : ℤ) := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    have hpoly : ∀ b, (polyUnitZ w).coeff b = if b < w then 1 else 0 := by
      intro b
      unfold polyUnitZ
      rw [finsetSum_coeff]
      simp only [coeff_X_pow]
      by_cases hb : b < w
      · rw [Finset.sum_eq_single b]
        · simp [hb]
        · intro i _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_range.mpr hb) h
      · rw [Finset.sum_eq_zero]
        · simp [hb]
        · intro i hi
          have : i < w := Finset.mem_range.mp hi
          simp [show b ≠ i by omega]
    simp only [hpoly, ih]
    have hcard :
        (Finset.univ.filter (fun f : Fin (k + 1) → Fin w => (∑ i : Fin (k + 1), (f i).val) = s)).card =
        ∑ x ∈ Finset.antidiagonal s,
          if x.2 < w then
            (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = x.1)).card
          else 0 := by
      have hbi :
          (Finset.univ.filter (fun f : Fin (k + 1) → Fin w => (∑ i : Fin (k + 1), (f i).val) = s)).card =
          ∑ d : Fin w,
            (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) + d.val = s)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun f _ => ⟨f (Fin.last k), fun i => f i.castSucc⟩)
          (fun f hf => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hf ⊢
            simpa [Fin.sum_univ_castSucc] using hf)
          (fun f₁ _ f₂ _ h => by
            have hlast : f₁ (Fin.last k) = f₂ (Fin.last k) := congrArg Sigma.fst h
            have hinit : (fun i : Fin k => f₁ i.castSucc) = (fun i : Fin k => f₂ i.castSucc) :=
              eq_of_heq (Sigma.mk.inj h).2
            funext i
            refine Fin.lastCases hlast (fun j => congrFun hinit j) i)
          (fun p hp => by
            refine ⟨Fin.snoc p.2 p.1, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
              simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hp
            · refine Sigma.ext (by simp [Fin.snoc_last]) (heq_of_eq (funext fun i => by simp [Fin.snoc_castSucc])))
      rw [hbi]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        if b < w then (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = a)).card else 0)]
      have h1 : (∑ d : Fin w, (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) + d.val = s)).card) =
          ∑ b ∈ Finset.range (s + 1),
            if b < w then (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s - b)).card else 0 := by
        rw [← Finset.sum_filter (p := fun b => b < w)]
        refine Finset.sum_bij_ne_zero (fun d _ _ => d.val) ?_ ?_ ?_ ?_
        · intro d _ hne
          have hle : d.val ≤ s := by
            by_contra hgt
            push Not at hgt
            apply hne
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro f _; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), d.isLt⟩
        · intro a _ _ b _ _ h; exact Fin.ext h
        · intro b hb hne
          have hb' := Finset.mem_filter.mp hb
          have hle : b ≤ s := by have := Finset.mem_range.mp hb'.1; omega
          refine ⟨⟨b, hb'.2⟩, Finset.mem_univ _, ?_, rfl⟩
          intro hz
          have heq : (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) + b = s)) =
              Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s - b) := by
            ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq] at hz; exact hne hz
        · intro d _ hne
          have hle : d.val ≤ s := by
            by_contra hgt; push Not at hgt; apply hne
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro f _; omega
          congr 1; ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h1]
      refine (Finset.sum_range_reflect (fun b =>
        if b < w then (Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s - b)).card else 0) (s + 1)).symm.trans ?_
      refine Finset.sum_congr rfl fun i hi => ?_
      have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : s + 1 - 1 - i = s - i := by omega
      have hsub2 : s - (s - i) = i := by omega
      simp only [hsub, hsub2]
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

private noncomputable def invPoly (S k : Nat) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (S + 1), C (Nat.choose (t + k) k : ℤ) * X ^ t

private theorem invPoly_coeff (S k t : Nat) :
    (invPoly S k).coeff t = if t ≤ S then (Nat.choose (t + k) k : ℤ) else 0 := by
  unfold invPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases ht : t ≤ S
  · rw [Finset.sum_eq_single t]
    · simp [ht]
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero]
    · simp [ht]
    · intro i hi
      have : i ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show t ≠ i by omega]

private theorem mul_coeff_congr_right {S : Nat} {p q₁ q₂ : Polynomial ℤ} {t : Nat} (ht : t ≤ S)
    (hq : ∀ j ≤ S, q₁.coeff j = q₂.coeff j) :
    (p * q₁).coeff t = (p * q₂).coeff t := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx2 : x.2 ≤ S := by have := Finset.mem_antidiagonal.mp hx; omega
  rw [hq x.2 hx2]

private theorem one_sub_X_mul_coeff (p : Polynomial ℤ) (t : Nat) :
    ((1 - X) * p).coeff t = p.coeff t - (if t = 0 then 0 else p.coeff (t - 1)) := by
  have h1 : (1 - X) * p = p - X * p := by ring
  rw [h1, coeff_sub]
  cases t with
  | zero => simp
  | succ m => simp

private theorem one_sub_X_mul_invPoly_coeff (S k t : Nat) (ht : t ≤ S) :
    ((1 - X) * invPoly S (k + 1)).coeff t = (invPoly S k).coeff t := by
  rw [one_sub_X_mul_coeff]
  cases t with
  | zero => simp [invPoly_coeff]
  | succ m =>
    have hm : m ≤ S := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      invPoly_coeff, ht, hm]
    have hpas : Nat.choose (m + 1 + (k + 1)) (k + 1) =
        Nat.choose (m + (k + 1)) (k + 1) + Nat.choose (m + 1 + k) k := by
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      have h2 : m + (k + 1) = m + 1 + k := by omega
      rw [h1, h2, Nat.choose_succ_succ, add_comm]
    omega

private theorem one_sub_X_pow_mul_invPoly_coeff (S : Nat) :
    ∀ (k t : Nat), t ≤ S →
      (((1 - X) ^ (k + 1)) * invPoly S k).coeff t = if t = 0 then 1 else 0
  | 0, t, ht => by
    rw [pow_one, one_sub_X_mul_coeff]
    cases t with
    | zero => simp [invPoly_coeff]
    | succ m =>
      have hm : m ≤ S := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        invPoly_coeff, ht, hm, Nat.add_zero, Nat.choose_zero_right, sub_self]
  | k + 1, t, ht => by
    have hpow : (1 - X : Polynomial ℤ) ^ (k + 2) * invPoly S (k + 1) =
        (1 - X) ^ (k + 1) * ((1 - X) * invPoly S (k + 1)) := by ring
    rw [hpow, mul_coeff_congr_right ht (fun j hj => one_sub_X_mul_invPoly_coeff S k j hj)]
    exact one_sub_X_pow_mul_invPoly_coeff S k t ht

def inclExclCount (w k s : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1),
    if j * w ≤ s then
      (-1 : Int) ^ j * (Nat.choose k j : Int) * (Nat.choose (s - j * w + (k - 1)) (k - 1) : Int)
    else 0

theorem card_tuples_sum_eq_inclExcl (w k s : Nat) (hk : 1 ≤ k) :
    ((Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s)).card : Int) =
      inclExclCount w k s := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hid :
      (polyUnitZ w) ^ (k' + 1) * ((1 - X) ^ (k' + 1) * invPoly s k') =
      (1 - X ^ w) ^ (k' + 1) * invPoly s k' := by
    rw [← mul_assoc, ← mul_pow, polyUnitZ_mul_one_sub_X]
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff s) hid
  have hlhs :
      ((polyUnitZ w) ^ (k' + 1) * ((1 - X) ^ (k' + 1) * invPoly s k')).coeff s =
      ((polyUnitZ w) ^ (k' + 1)).coeff s := by
    rw [coeff_mul, Finset.sum_eq_single (s, 0)]
    · rw [one_sub_X_pow_mul_invPoly_coeff s k' 0 (Nat.zero_le s)]; simp
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by intro h0; apply hne; ext <;> [dsimp; exact h0]; omega
      rw [one_sub_X_pow_mul_invPoly_coeff s k' x.2 (by omega), if_neg hx2, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hbin :
      (1 - (X : Polynomial ℤ) ^ w) ^ (k' + 1) =
      ∑ j ∈ Finset.range (k' + 2),
        C ((-1 : ℤ) ^ j * (Nat.choose (k' + 1) j : ℤ)) * X ^ (j * w) := by
    have hsub : (1 - (X : Polynomial ℤ) ^ w) = (-((X : Polynomial ℤ) ^ w)) + 1 := by ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm w j]
    simp [mul_assoc, mul_comm]
  have hrhs :
      ((1 - X ^ w) ^ (k' + 1) * invPoly s k').coeff s = inclExclCount w (k' + 1) s := by
    rw [hbin, Finset.sum_mul, finsetSum_coeff]
    unfold inclExclCount
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hle
    · rw [invPoly_coeff s k' (s - j * w), if_pos (Nat.sub_le s (j * w))]
      simp only [Nat.add_sub_cancel]
    · ring
  rw [← polyUnitZ_pow_coeff, ← hlhs, hcoeff, hrhs]

private def fastChoose (n k : Nat) : Nat := n.descFactorial k / k.factorial

private def inclExclFast (w k s : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1),
    if j * w ≤ s then
      (-1 : Int) ^ j * (fastChoose k j : Int) * (fastChoose (s - j * w + (k - 1)) (k - 1) : Int)
    else 0

private theorem inclExclCount_eq_fast (w k s : Nat) :
    inclExclCount w k s = inclExclFast w k s := by
  unfold inclExclCount inclExclFast fastChoose
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.choose_eq_descFactorial_div_factorial]

theorem inclExclCount_eq_layerCount (layer : Fin 4) :
    inclExclCount (htW layer) (htL layer) (htTargetSum layer) = (layerCount layer : Int) := by
  rw [inclExclCount_eq_fast]
  fin_cases layer <;> decide

theorem card_tuples_sum_eq_layerCount (layer : Fin 4) :
    (Finset.univ.filter (fun f : Fin (htL layer) → Fin (htW layer) =>
      (∑ i : Fin (htL layer), (f i).val) = htTargetSum layer)).card = layerCount layer := by
  have hk : 1 ≤ htL layer := by fin_cases layer <;> decide
  have hz := card_tuples_sum_eq_inclExcl (htW layer) (htL layer) (htTargetSum layer) hk
  rw [inclExclCount_eq_layerCount layer] at hz
  exact Int.ofNat.inj hz

end InclExcl

/-! ### Exact Radix-35 Modular Residue Counting (`2^128 = 35 * QUINT_PAIR_NZ + 11`) -/

/-- Count of `w : BitVec 128` with `w.toNat % 35 = r`. -/
theorem card_bv128_mod35 (r : Nat) (hr : r < 35) :
    (Finset.univ.filter (fun w : BitVec 128 => w.toNat % 35 = r)).card =
      if r < 11 then QUINT_PAIR_0 else QUINT_PAIR_NZ := by
  have hq : 2 ^ 128 = 35 * QUINT_PAIR_NZ + 11 := quint_pair_spec.symm
  let N := if r < 11 then QUINT_PAIR_0 else QUINT_PAIR_NZ
  change _ = N
  rw [show N = (Finset.univ : Finset (Fin N)).card by simp]
  refine Finset.card_bij
    (fun w hw => ⟨w.toNat / 35, by
      have hmod : w.toNat % 35 = r := (Finset.mem_filter.mp hw).2
      have hlt : w.toNat < 2 ^ 128 := w.isLt
      have hdm := Nat.div_add_mod w.toNat 35
      dsimp only [N]; unfold QUINT_PAIR_0 QUINT_PAIR_NZ at *; split_ifs <;> omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb heq => by
      have ha' : a.toNat % 35 = r := (Finset.mem_filter.mp ha).2
      have hb' : b.toNat % 35 = r := (Finset.mem_filter.mp hb).2
      have hd : a.toNat / 35 = b.toNat / 35 := congrArg Fin.val heq
      apply BitVec.eq_of_toNat_eq
      have := Nat.div_add_mod a.toNat 35
      have := Nat.div_add_mod b.toNat 35
      omega)
    (fun k _ => by
      have hk : 35 * k.val + r < 2 ^ 128 := by
        have := k.isLt; dsimp only [N] at this; unfold QUINT_PAIR_0 QUINT_PAIR_NZ at *; split_ifs at this <;> omega
      refine ⟨BitVec.ofNat 128 (35 * k.val + r), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hk]
        omega
      · apply Fin.ext
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega)

private def pair64Equiv128 : BitVec 64 × BitVec 64 ≃ BitVec 128 where
  toFun p := p.2 ++ p.1
  invFun w := (w.extractLsb' 0 64, w.extractLsb' 64 64)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
        BitVec.getLsbD_append, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  right_inv w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h64 : i < 64
    · rw [if_pos h64, BitVec.getLsbD_extractLsb']; simp [h64]
    · rw [if_neg h64, BitVec.getLsbD_extractLsb']
      have h1 : i - 64 < 64 := by omega
      have h2 : 64 + (i - 64) = i := by omega
      simp [h1, h2]

private theorem pair64Equiv128_toNat (p : BitVec 64 × BitVec 64) :
    (pair64Equiv128 p).toNat = p.1.toNat + 2 ^ 64 * p.2.toNat := by
  have hlo : (pair64Equiv128 p).toNat % 2 ^ 64 = p.1.toNat := by
    have h := congrArg (fun q : BitVec 64 × BitVec 64 => q.1.toNat) (pair64Equiv128.left_inv p)
    simpa only [pair64Equiv128, Equiv.symm_mk, Equiv.coe_fn_mk, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero] using h
  have hhi : (pair64Equiv128 p).toNat / 2 ^ 64 = p.2.toNat := by
    have h := congrArg (fun q : BitVec 64 × BitVec 64 => q.2.toNat) (pair64Equiv128.left_inv p)
    have hlt : (p.2 ++ p.1).toNat / 2 ^ 64 < 2 ^ 64 := by
      have := (p.2 ++ p.1).isLt; omega
    simpa only [pair64Equiv128, Equiv.symm_mk, Equiv.coe_fn_mk, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt] using h
  rw [← hlo, ← hhi]
  exact (Nat.mod_add_div (pair64Equiv128 p).toNat (2 ^ 64)).symm

set_option linter.constructorNameAsVariable false in
/-- Exact count of `(w2, w3) : BitVec 64 × BitVec 64` with `(w2 % 35 + 16 * (w3 % 35)) % 35 = t`. -/
theorem card_bv64_pair_quint (t : Fin 35) :
    (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
      (q.1.toNat % 35 + 16 * (q.2.toNat % 35)) % 35 = t.val)).card =
      if t.val < 11 then QUINT_PAIR_0 else QUINT_PAIR_NZ := by
  have hmod (q : BitVec 64 × BitVec 64) :
      (pair64Equiv128 q).toNat % 35 = (q.1.toNat % 35 + 16 * (q.2.toNat % 35)) % 35 := by
    rw [pair64Equiv128_toNat, Nat.add_mod, Nat.mul_mod, show (2 ^ 64 : Nat) % 35 = 16 by decide]
    simp [Nat.add_mod, Nat.mul_mod]
  have hbij :
      (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
        (q.1.toNat % 35 + 16 * (q.2.toNat % 35)) % 35 = t.val)).card =
      (Finset.univ.filter (fun w : BitVec 128 => w.toNat % 35 = t.val)).card := by
    refine Finset.card_bij (fun q _ => pair64Equiv128 q) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [hmod]; exact hq
    · intro _ _ _ _ h; exact pair64Equiv128.injective h
    · intro w hw
      refine ⟨pair64Equiv128.symm w, ?_, pair64Equiv128.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← hmod, pair64Equiv128.apply_symm_apply]; exact hw
  rw [hbij, card_bv128_mod35 t.val t.isLt]

end ShrincsGolfCandidate.F5_2871.Digits
