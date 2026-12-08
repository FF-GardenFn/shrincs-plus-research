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

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels: the
target sum of layer 1 is 508 (was 507), with its tuple count `layerCount` and verifier chain steps `V = 416` (were
417). The layer digest is read as one number and ranked over all tuples of sum `S` (`DigitsCarry`), so every layer
carries `P = 15` label bits; `htLLo` and `htLHi` remain as definitions.

4 hypertree layers (`T = 2^37`, `htGrpShift = 0`, full transmitted WOTS counters; capacities in `htCtrCap`):
- Layer 0: `N = 1024 (h = 10), l = 22, w = 43, V = 417, S = 507, P = 15, ctrBits = 23`
- Layer 1: `N = 1024 (h = 10), l = 22, w = 43, V = 416, S = 508, P = 15, ctrBits = 23`
- Layer 2: `N =  512 (h =  9), l = 21, w = 53, V = 468, S = 624, P = 15, ctrBits = 23`
- Layer 3: `N =  256 (h =  8), l = 20, w = 69, V = 526, S = 834, P = 15, ctrBits = 22`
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
  | ⟨0, _⟩ => 43
  | ⟨1, _⟩ => 43
  | ⟨2, _⟩ => 53
  | ⟨3, _⟩ => 69

def htLLo : Fin 4 → Nat
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 9

/-- High digits including the derived last digit (`htLHiC = htLHi - 1`). -/
def htLHi : Fin 4 → Nat
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 11
  | ⟨3, _⟩ => 11

def htL (layer : Fin 4) : Nat := htLLo layer + htLHi layer

def htLimLo (layer : Fin 4) : Nat := (htW layer) ^ (htLLo layer)

def htTargetSum : Fin 4 → Nat
  | ⟨0, _⟩ => 507
  | ⟨1, _⟩ => 508
  | ⟨2, _⟩ => 624
  | ⟨3, _⟩ => 834

def htVerifyChains (layer : Fin 4) : Nat := htL layer * (htW layer - 1) - htTargetSum layer

def htCtrBits : Fin 4 → Nat
  | ⟨0, _⟩ => 23
  | ⟨1, _⟩ => 23
  | ⟨2, _⟩ => 23
  | ⟨3, _⟩ => 22

/-- Exact per-layer WOTS counter search capacity `k * 2^18` (`22 * 2^18`, `22 * 2^18`, `17 * 2^18`, `13 * 2^18`):
the low 18 bits ride as plain bits and the factors `22, 22, 17, 13` as one mixed-radix digit `< 106,964`
of the wire's tail integer. -/
def htCtrCap : Fin 4 → Nat
  | ⟨0, _⟩ => 22 * 2 ^ 18
  | ⟨1, _⟩ => 22 * 2 ^ 18
  | ⟨2, _⟩ => 17 * 2 ^ 18
  | ⟨3, _⟩ => 13 * 2 ^ 18

theorem htCtrCap_pos (layer : Fin 4) : 0 < htCtrCap layer := by fin_cases layer <;> decide
theorem htCtrCap_le_bits (layer : Fin 4) : htCtrCap layer ≤ 2 ^ htCtrBits layer := by fin_cases layer <;> decide

def htGm (layer : Fin 4) : Nat := htCtrCap layer - 1

theorem htL_values :
    htL ⟨0, by decide⟩ = 22 ∧ htL ⟨1, by decide⟩ = 22 ∧
    htL ⟨2, by decide⟩ = 21 ∧ htL ⟨3, by decide⟩ = 20 := by decide

theorem htVerifyChains_values :
    htVerifyChains ⟨0, by decide⟩ = 417 ∧ htVerifyChains ⟨1, by decide⟩ = 416 ∧
    htVerifyChains ⟨2, by decide⟩ = 468 ∧ htVerifyChains ⟨3, by decide⟩ = 526 := by decide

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
  | ⟨0, _⟩ => 4391900675915921943754191796140348
  | ⟨1, _⟩ => 4334582276418487762772776163631932
  | ⟨2, _⟩ => 5001817157536097219516724728244780
  | ⟨3, _⟩ => 6105191974193743669589102714176290

/-- Exact count of `(w2, w3) : BitVec 64 × BitVec 64` with `(w2 % 5 + w3 % 5) % 5 = 0`. -/
def QUINT_PAIR_0 : Nat := (2 ^ 128 - 1) / 5 + 1

/-- Exact count of `(w2, w3) : BitVec 64 × BitVec 64` with `(w2 % 5 + w3 % 5) % 5 = r` (`r ∈ {1,2,3,4}`). -/
def QUINT_PAIR_NZ : Nat := (2 ^ 128 - 1) / 5

theorem quint_pair_spec : 5 * QUINT_PAIR_NZ + 1 = 2 ^ 128 := by decide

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

/-! ### Exact Fermat-5 Modular Residue Counting (`5 | 2^64 - 1`) -/

/-- Count of `w : BitVec 64` with `w.toNat % 5 = r`. -/
theorem card_bv64_mod5 (r : Nat) (hr : r < 5) :
    (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 5 = r)).card =
      if r = 0 then (2 ^ 64 - 1) / 5 + 1 else (2 ^ 64 - 1) / 5 := by
  have hq : 2 ^ 64 = 5 * ((2 ^ 64 - 1) / 5) + 1 := by decide
  let N := if r = 0 then (2 ^ 64 - 1) / 5 + 1 else (2 ^ 64 - 1) / 5
  change _ = N
  rw [show N = (Finset.univ : Finset (Fin N)).card by simp]
  refine Finset.card_bij
    (fun w hw => ⟨w.toNat / 5, by
      have hmod : w.toNat % 5 = r := (Finset.mem_filter.mp hw).2
      have hlt : w.toNat < 2 ^ 64 := w.isLt
      have hdm := Nat.div_add_mod w.toNat 5
      dsimp only [N]; split_ifs <;> omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb heq => by
      have ha' : a.toNat % 5 = r := (Finset.mem_filter.mp ha).2
      have hb' : b.toNat % 5 = r := (Finset.mem_filter.mp hb).2
      have hd : a.toNat / 5 = b.toNat / 5 := congrArg Fin.val heq
      apply BitVec.eq_of_toNat_eq
      have := Nat.div_add_mod a.toNat 5
      have := Nat.div_add_mod b.toNat 5
      omega)
    (fun k _ => by
      have hk : 5 * k.val + r < 2 ^ 64 := by
        have := k.isLt; dsimp only [N] at this; split_ifs at this <;> omega
      refine ⟨BitVec.ofNat 64 (5 * k.val + r), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hk]
        omega
      · apply Fin.ext
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega)

set_option linter.constructorNameAsVariable false in
/-- Exact count of `(w2, w3) : BitVec 64 × BitVec 64` with `(w2 % 5 + w3 % 5) % 5 = t`. -/
theorem card_bv64_pair_quint (t : Fin 5) :
    (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
      (q.1.toNat % 5 + q.2.toNat % 5) % 5 = t.val)).card =
      if t.val = 0 then QUINT_PAIR_0 else QUINT_PAIR_NZ := by
  let S : Nat → Finset (BitVec 64) := fun r => Finset.univ.filter (fun w : BitVec 64 => w.toNat % 5 = r)
  have hpart :
      (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
        (q.1.toNat % 5 + q.2.toNat % 5) % 5 = t.val)) =
      ((S 0 ×ˢ S (t.val % 5)) ∪ (S 1 ×ˢ S ((t.val + 4) % 5))) ∪
      (((S 2 ×ˢ S ((t.val + 3) % 5)) ∪ (S 3 ×ˢ S ((t.val + 2) % 5))) ∪
       (S 4 ×ˢ S ((t.val + 1) % 5))) := by
    ext ⟨a, b⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product]
    have ha : a.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
    have hb : b.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
    have ht : t.val < 5 := t.isLt
    omega
  have hd01 : Disjoint (S 0 ×ˢ S (t.val % 5)) (S 1 ×ˢ S ((t.val + 4) % 5)) := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd23 : Disjoint (S 2 ×ˢ S ((t.val + 3) % 5)) (S 3 ×ˢ S ((t.val + 2) % 5)) := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd234 : Disjoint ((S 2 ×ˢ S ((t.val + 3) % 5)) ∪ (S 3 ×ˢ S ((t.val + 2) % 5)))
      (S 4 ×ˢ S ((t.val + 1) % 5)) := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [S, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hd_all : Disjoint ((S 0 ×ˢ S (t.val % 5)) ∪ (S 1 ×ˢ S ((t.val + 4) % 5)))
      (((S 2 ×ˢ S ((t.val + 3) % 5)) ∪ (S 3 ×ˢ S ((t.val + 2) % 5))) ∪
       (S 4 ×ˢ S ((t.val + 1) % 5))) := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [S, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with (h2 | h2) | h2 <;> omega
  rw [hpart, Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint hd01,
    Finset.card_union_of_disjoint hd234, Finset.card_union_of_disjoint hd23,
    Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_product]
  have c0 : (S 0).card = (2 ^ 64 - 1) / 5 + 1 := by simpa [S] using card_bv64_mod5 0 (by decide)
  have c1 : (S 1).card = (2 ^ 64 - 1) / 5 := by simpa [S] using card_bv64_mod5 1 (by decide)
  have c2 : (S 2).card = (2 ^ 64 - 1) / 5 := by simpa [S] using card_bv64_mod5 2 (by decide)
  have c3 : (S 3).card = (2 ^ 64 - 1) / 5 := by simpa [S] using card_bv64_mod5 3 (by decide)
  have c4 : (S 4).card = (2 ^ 64 - 1) / 5 := by simpa [S] using card_bv64_mod5 4 (by decide)
  unfold QUINT_PAIR_0 QUINT_PAIR_NZ
  fin_cases t
  · simp only [↓reduceIte,
      show 0 % 5 = 0 by decide, show (0 + 4) % 5 = 4 by decide,
      show (0 + 3) % 5 = 3 by decide, show (0 + 2) % 5 = 2 by decide,
      show (0 + 1) % 5 = 1 by decide, c0, c1, c2, c3, c4]; norm_num
  · simp only [one_ne_zero, ↓reduceIte,
      show 1 % 5 = 1 by decide, show (1 + 4) % 5 = 0 by decide,
      show (1 + 3) % 5 = 4 by decide, show (1 + 2) % 5 = 3 by decide,
      show (1 + 1) % 5 = 2 by decide, c0, c1, c2, c3, c4]; norm_num
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte,
      show 2 % 5 = 2 by decide, show (2 + 4) % 5 = 1 by decide,
      show (2 + 3) % 5 = 0 by decide, show (2 + 2) % 5 = 4 by decide,
      show (2 + 1) % 5 = 3 by decide, c0, c1, c2, c3, c4]; norm_num
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte,
      show 3 % 5 = 3 by decide, show (3 + 4) % 5 = 2 by decide,
      show (3 + 3) % 5 = 1 by decide, show (3 + 2) % 5 = 0 by decide,
      show (3 + 1) % 5 = 4 by decide, c0, c1, c2, c3, c4]; norm_num
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte,
      show 4 % 5 = 4 by decide, show (4 + 4) % 5 = 3 by decide,
      show (4 + 3) % 5 = 2 by decide, show (4 + 2) % 5 = 1 by decide,
      show (4 + 1) % 5 = 0 by decide, c0, c1, c2, c3, c4]; norm_num

end ShrincsGolfCandidate.F5_2871.Digits
