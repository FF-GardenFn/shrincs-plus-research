import ShrincsGolfCandidate.M167_2832.Params
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `M167_2832` Full-Capacity `C = 1` Unranked WOTS+C MitM Codebook & 144-Bit Carry (`WotsCode.lean`)

Live unranking order and carry window with the 418-row counts (`unrank_wots_mitm`, `decode_hwots_c1`, `decode_hwots_c1_match`):
- Generalized 64-bit Meet-in-the-Middle half-DP supporting BOTH `(11, 11)` (`L=22, W=43, V=418`)
  and `(10, 11)` (`L=21, W=53, V=471`).
- Lexicographic unranking of left half (exact `c0 ∈ {0, 1}` step-1 digits) and right half
  (at most `1 - c0` step-1 digits) matching `wave3_ref.c` bit-for-bit.
- Exact bijection `unrankWotsEquiv : Fin (N_HTX l) ≃ {v : WotsDigits // wotsValidX l v}`.
- 144-bit window `K_HIT_144 = 123,361` (`decodeHWotsCarry`, `decodeHWotsTarget`), exact fiber
  counts `card_decodeHWotsTarget_some`, and measure-preserving `carryShift`.
-/

namespace ShrincsGolfCandidate.M167_2832.WotsCode

open ShrincsGolfCandidate.M167_2832
open scoped BigOperators

/-! ### WOTS+C Codeword Type & Validity (`C = 1`) -/

/-- Length-22 padded WOTS+C digit vector (`< 64`, zero-padded at index 21 for layer 2). -/
abbrev WotsDigits := Fin 22 → Fin 64

def wotsNat (v : WotsDigits) (i : Nat) : Nat :=
  if h : i < 22 then (v ⟨i, h⟩).val else 0

def wotsSum (v : WotsDigits) : Nat := ∑ i : Fin 22, (v i).val

def wotsStep1Count (l : Nat) (v : WotsDigits) : Nat :=
  ∑ i : Fin 22, if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0

def wotsValid (l : Nat) (v : WotsDigits) : Prop :=
  (∀ i : Fin 22, (v i).val < htW l) ∧
  (∀ i : Fin 22, htL l ≤ i.val → (v i).val = 0) ∧
  wotsSum v = htV l

def wotsValidX (l : Nat) (v : WotsDigits) : Prop :=
  wotsValid l v ∧ wotsStep1Count l v ≤ 1

instance (l : Nat) : DecidablePred (wotsValid l) := fun v => by unfold wotsValid; infer_instance
instance (l : Nat) : DecidablePred (wotsValidX l) := fun v => by unfold wotsValidX; infer_instance

theorem htL_le_22 (l : Nat) : htL l ≤ 22 := by rcases l with _ | _ | _ | _ | k <;> simp [htL]
theorem htW_le_64 (l : Nat) : htW l ≤ 64 := by rcases l with _ | _ | _ | _ | k <;> simp [htW]
theorem htW_ge_2 (l : Nat) : 2 ≤ htW l := by rcases l with _ | _ | _ | _ | k <;> simp [htW]
theorem htW_pos (l : Nat) : 0 < htW l := by have := htW_ge_2 l; omega

/-- Index of the unique step-1 chain (`v i = w - 2`), or `0` if none (bit-exact with `step1_idx`). -/
def step1Idx (l : Nat) (v : WotsDigits) : Nat :=
  let s1 := htW l - 2
  ((List.range (htL l)).find? (fun i => wotsNat v i == s1)).getD 0

theorem step1Idx_lt (l : Nat) (v : WotsDigits) : step1Idx l v < htL l := by
  unfold step1Idx; dsimp only
  cases h : (List.range (htL l)).find? (fun i => wotsNat v i == htW l - 2) with
  | none => simp only [Option.getD_none]; rcases l with _ | _ | _ | _ | k <;> simp [htL]
  | some i => simp only [Option.getD_some]; exact List.mem_range.mp (List.mem_of_find?_eq_some h)

/-! ### Exact 2-State DP (`dpCnt w b k c s`) & Fast Evaluator -/

/-- `dpCnt w b k c s`: number of length-`k` tuples in `[0, w)^k` with sum `s` and
    EXACTLY `c` entries equal to `b`. -/
def dpCnt (w b : Nat) : Nat → Nat → Nat → Nat
  | 0, c, s => if c = 0 ∧ s = 0 then 1 else 0
  | k + 1, c, s =>
    ∑ d ∈ Finset.range w,
      if d ≤ s then
        if d = b then
          if c = 0 then 0 else dpCnt w b k (c - 1) (s - d)
        else dpCnt w b k c (s - d)
      else 0

/-- At-most-`c` variant: `dpAtMost w b k maxC s = ∑ j ≤ maxC, dpCnt w b k j s` (for `maxC ≤ 1`). -/
def dpAtMost (w b k maxC s : Nat) : Nat :=
  if maxC = 0 then dpCnt w b k 0 s else dpCnt w b k 0 s + dpCnt w b k 1 s

/-- Exact recurrence for `dpAtMost w b (k+1) maxC s` (`maxC ≤ 1`). -/
theorem dpAtMost_succ (w b k maxC s : Nat) (hmax : maxC ≤ 1) :
    dpAtMost w b (k + 1) maxC s =
      ∑ d ∈ Finset.range w,
        if d ≤ s then
          if d = b then
            if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - d)
          else dpAtMost w b k maxC (s - d)
        else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmax with rfl | rfl
  · simp only [dpAtMost, ↓reduceIte, dpCnt]
  · simp only [dpAtMost, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, dpCnt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    by_cases hds : d ≤ s
    · rw [if_pos hds, if_pos hds, if_pos hds]
      by_cases hdb : d = b <;> simp [hdb]
    · simp [hds]

/-! ### Exact Cardinality of Tuples & Convolution Identity -/

theorem card_tuples_exact (w b : Nat) (hw : w ≤ 64) :
    ∀ k c s,
      (Finset.univ.filter (fun u : Fin k → Fin 64 =>
        (∀ i : Fin k, (u i).val < w) ∧
        (∑ i : Fin k, (u i).val) = s ∧
        (∑ i : Fin k, if (u i).val = b then 1 else 0) = c)).card = dpCnt w b k c s := by
  intro k
  induction k with
  | zero =>
    intro c s
    unfold dpCnt
    by_cases hcs : c = 0 ∧ s = 0
    · rcases hcs with ⟨rfl, rfl⟩; simp
    · rw [if_neg hcs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ ⟨_, h1, h2⟩
      simp only [Fin.sum_univ_zero] at h1 h2
      exact hcs ⟨h2.symm, h1.symm⟩
  | succ k ih =>
    intro c s
    rw [dpCnt]
    have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → Fin 64 =>
        (∀ i : Fin (k + 1), (u i).val < w) ∧
        (∑ i : Fin (k + 1), (u i).val) = s ∧
        (∑ i : Fin (k + 1), if (u i).val = b then 1 else 0) = c),
        (u 0).val ∈ Finset.range w := by
      intro u hu; exact Finset.mem_range.mpr ((Finset.mem_filter.mp hu).2.1 0)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl; intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    have hd64 : d < 64 := lt_of_lt_of_le hdw hw
    by_cases hds : d ≤ s
    · rw [if_pos hds]
      by_cases hdb : d = b
      · rw [if_pos hdb]
        by_cases hc0 : c = 0
        · subst hc0; rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu h0
          have hcnt := (Finset.mem_filter.mp hu).2.2.2
          rw [Fin.sum_univ_succ, h0, if_pos hdb] at hcnt; omega
        · rw [if_neg hc0, ← ih (c - 1) (s - d)]
          apply Finset.card_bij (fun (u : Fin (k + 1) → Fin 64) _ => fun i : Fin k => u i.succ)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hu.2, if_pos hdb] at hu
            exact ⟨fun i => hu.1.1 i.succ, by omega, by omega⟩
          · intro u1 hu1 u2 hu2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
            funext i; refine Fin.cases (Fin.ext (hu1.2.trans hu2.2.symm)) (fun j => congrFun heq j) i
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            refine ⟨Fin.cons ⟨d, hd64⟩ v, ?_, by funext j; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
              Fin.cons_zero, Fin.cons_succ, if_pos hdb]
            refine ⟨⟨fun i => Fin.cases hdw (fun j => hv.1 j) i, by omega, by omega⟩, trivial⟩
      · rw [if_neg hdb, ← ih c (s - d)]
        apply Finset.card_bij (fun (u : Fin (k + 1) → Fin 64) _ => fun i : Fin k => u i.succ)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hu.2, if_neg hdb] at hu
          exact ⟨fun i => hu.1.1 i.succ, by omega, by omega⟩
        · intro u1 hu1 u2 hu2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
          funext i; refine Fin.cases (Fin.ext (hu1.2.trans hu2.2.symm)) (fun j => congrFun heq j) i
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨Fin.cons ⟨d, hd64⟩ v, ?_, by funext j; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
            Fin.cons_zero, Fin.cons_succ, if_neg hdb]
          refine ⟨⟨fun i => Fin.cases hdw (fun j => hv.1 j) i, by omega, by omega⟩, trivial⟩
    · rw [if_neg hds, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu h0
      have hsum := (Finset.mem_filter.mp hu).2.2.1
      rw [Fin.sum_univ_succ, h0] at hsum; omega

theorem dpCnt_add_zero (w b k1 : Nat) : ∀ k2 s,
    dpCnt w b (k1 + k2) 0 s = ∑ sA ∈ Finset.range (s + 1), dpCnt w b k1 0 sA * dpCnt w b k2 0 (s - sA) := by
  intro k2
  induction k2 with
  | zero =>
    intro s; rw [Nat.add_zero, Finset.sum_eq_single s]
    · simp [dpCnt]
    · intro x hx hne; simp [dpCnt, show s - x ≠ 0 by have := Finset.mem_range.mp hx; omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  | succ k2 ih =>
    intro s; rw [← Nat.add_assoc, dpCnt]
    have h1 : ∀ d ∈ Finset.range w,
        (if d ≤ s then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b (k1 + k2) (0 - 1) (s - d))
          else dpCnt w b (k1 + k2) 0 (s - d)) else 0) =
        ∑ sA ∈ Finset.range (s + 1), dpCnt w b k1 0 sA *
          (if d ≤ s - sA then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b k2 (0 - 1) (s - sA - d))
            else dpCnt w b k2 0 (s - sA - d)) else 0) := by
      intro d _; simp only [↓reduceIte]
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        by_cases hdb : d = b
        · simp [hdb]
        · rw [if_neg hdb, ih (s - d)]
          conv_rhs => rw [show s + 1 = (s - d + 1) + d by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range d, dpCnt w b k1 0 (s - d + 1 + x) *
              (if d ≤ s - (s - d + 1 + x) then (if d = b then 0 else dpCnt w b k2 0 (s - (s - d + 1 + x) - d)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have := Finset.mem_range.mp hx; rw [if_neg (by omega), mul_zero]
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), if_neg hdb, show s - sA - d = s - d - sA by omega]
      · rw [if_neg hds]; symm; apply Finset.sum_eq_zero; intro sA _
        rw [if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sA _; rw [← Finset.mul_sum]; rfl

theorem dpCnt_add_one (w b k1 : Nat) : ∀ k2 s,
    dpCnt w b (k1 + k2) 1 s =
      ∑ sA ∈ Finset.range (s + 1),
        (dpCnt w b k1 0 sA * dpCnt w b k2 1 (s - sA) + dpCnt w b k1 1 sA * dpCnt w b k2 0 (s - sA)) := by
  intro k2
  induction k2 with
  | zero =>
    intro s; rw [Nat.add_zero, Finset.sum_eq_single s]
    · simp [dpCnt]
    · intro x hx hne; simp [dpCnt, show s - x ≠ 0 by have := Finset.mem_range.mp hx; omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  | succ k2 ih =>
    intro s; rw [← Nat.add_assoc, dpCnt]
    have h1 : ∀ d ∈ Finset.range w,
        (if d ≤ s then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b (k1 + k2) (1 - 1) (s - d))
          else dpCnt w b (k1 + k2) 1 (s - d)) else 0) =
        ∑ sA ∈ Finset.range (s + 1),
          (dpCnt w b k1 0 sA *
            (if d ≤ s - sA then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k2 (1 - 1) (s - sA - d))
              else dpCnt w b k2 1 (s - sA - d)) else 0) +
           dpCnt w b k1 1 sA *
            (if d ≤ s - sA then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b k2 (0 - 1) (s - sA - d))
              else dpCnt w b k2 0 (s - sA - d)) else 0)) := by
      intro d _; simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        by_cases hdb : d = b
        · simp only [hdb, ↓reduceIte, dpCnt_add_zero]
          conv_rhs => rw [show s + 1 = (s - b + 1) + b by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range b,
              (dpCnt w b k1 0 (s - b + 1 + x) * (if b ≤ s - (s - b + 1 + x) then dpCnt w b k2 0 (s - (s - b + 1 + x) - b) else 0) +
               dpCnt w b k1 1 (s - b + 1 + x) * (if b ≤ s - (s - b + 1 + x) then 0 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have := Finset.mem_range.mp hx; rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), show s - sA - b = s - b - sA by omega]; simp
        · rw [if_neg hdb, ih (s - d)]
          conv_rhs => rw [show s + 1 = (s - d + 1) + d by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range d,
              (dpCnt w b k1 0 (s - d + 1 + x) *
                (if d ≤ s - (s - d + 1 + x) then (if d = b then dpCnt w b k2 0 (s - (s - d + 1 + x) - d)
                  else dpCnt w b k2 1 (s - (s - d + 1 + x) - d)) else 0) +
               dpCnt w b k1 1 (s - d + 1 + x) *
                (if d ≤ s - (s - d + 1 + x) then (if d = b then 0 else dpCnt w b k2 0 (s - (s - d + 1 + x) - d)) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have := Finset.mem_range.mp hx; rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), if_neg hdb, if_pos (by omega), if_neg hdb, show s - sA - d = s - d - sA by omega]
      · rw [if_neg hds]; symm; apply Finset.sum_eq_zero; intro sA _
        rw [if_neg (by omega), if_neg (by omega)]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sA _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

/-! ### Exact Cardinality of `wotsValidX l` (`N_HTX l`) via O(V) Sliding-Window Row DP -/

private def convWinGo : Nat → Nat → List Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, _, _, acc => acc.reverse
  | rem + 1, pref, front, back, lag, acc =>
    let x := front.headD 0
    let front' := front.tail
    let p1 := pref + x
    if lag > 0 then
      convWinGo rem p1 front' back (lag - 1) (p1 :: acc)
    else
      let y := back.headD 0
      let p2 := p1 - y
      convWinGo rem p2 front' back.tail 0 (p2 :: acc)

private def convWin (w maxS : Nat) (cur : List Nat) : List Nat :=
  convWinGo (maxS + 1) 0 cur cur w []

private def convSpec (w : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0

private theorem convSpec_zero (w : Nat) (f : Nat → Nat) :
    convSpec w f 0 = if w = 0 then 0 else f 0 := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    unfold convSpec
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h0 : ∑ k ∈ Finset.range w, (if k + 1 ≤ 0 then f (0 - (k + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp
    rw [h0, Nat.zero_add]; rfl

private theorem convSpec_succ (w : Nat) (f : Nat → Nat) (s : Nat) :
    convSpec w f (s + 1) =
      if w = 0 then 0
      else convSpec w f s + f (s + 1) - (if w ≤ s + 1 then f (s + 1 - w) else 0) := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, convSpec]
    have hbal :
        (∑ d ∈ Finset.range (w + 1), if d ≤ s + 1 then f (s + 1 - d) else 0) +
          (if w + 1 ≤ s + 1 then f (s + 1 - (w + 1)) else 0) =
        (∑ d ∈ Finset.range (w + 1), if d ≤ s then f (s - d) else 0) + f (s + 1) := by
      rw [← Finset.sum_range_succ (fun d => if d ≤ s + 1 then f (s + 1 - d) else 0) (w + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl; intro d _
      by_cases hd : d ≤ s
      · simp [hd, show d + 1 ≤ s + 1 by omega, show s + 1 - (d + 1) = s - d by omega]
      · simp [hd, show ¬ (d + 1 ≤ s + 1) by omega]
    omega

private theorem getD_drop (l : List Nat) (k i : Nat) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem headD_drop (l : List Nat) (k : Nat) :
    (l.drop k).headD 0 = l.getD k 0 := by
  have h := getD_drop l k 0; rw [Nat.add_zero] at h; rw [← h]; cases l.drop k <;> rfl

private theorem tail_drop (l : List Nat) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by rw [List.tail_drop]

private theorem convWinGo_spec (w : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s, cur.getD s 0 = f s) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = convSpec w f i) →
      ∀ (pref : Nat),
      (if k = 0 then pref = 0 else pref = convSpec w f (k - 1)) →
      let res := convWinGo rem pref (cur.drop k) (cur.drop (k - w)) (w - k) acc
      res.length = k + rem ∧ ∀ i < k + rem, res.getD i 0 = convSpec w f i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hlen hacc pref _
    simp only [convWinGo, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro k acc hlen hacc pref hpref
    simp only [convWinGo, headD_drop, tail_drop, hcur]
    have hstep_val :
        (if w - k > 0 then pref + f k else pref + f k - f (k - w)) = convSpec w f k := by
      cases k with
      | zero =>
        simp only [↓reduceIte] at hpref
        have hpos : w - 0 > 0 := by omega
        simp only [hpos, ↓reduceIte, hpref, Nat.zero_add, convSpec_zero, show w ≠ 0 by omega]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hpref
        rw [hpref, convSpec_succ w f k']
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : k' + 1 < w
        · simp [show w - (k' + 1) > 0 by omega, show ¬ (w ≤ k' + 1) by omega]
        · simp [show w ≤ k' + 1 by omega]
    have hacc' : ∀ (v : Nat), v = convSpec w f k →
        ∀ i < k + 1, (v :: acc).reverse.getD i 0 = convSpec w f i := by
      intro v hv i hi
      rw [List.reverse_cons]
      by_cases hlt : i < k
      · have hlenr : acc.reverse.length = k := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = k := by omega
        have hlenr : acc.reverse.length = k := by simp [hlen]
        subst heq; simp [List.getD_eq_getElem?_getD, hlenr, hv]
    by_cases hlag : w - k > 0
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w) = cur.drop (k + 1 - w) := by
        rw [show k - w = 0 by omega, show k + 1 - w = 0 by omega]
      have hlag' : w - k - 1 = w - (k + 1) := by omega
      rw [hback, hlag']
      have hres := ih (k + 1) ((pref + f k) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k) (by simp [hstep_val])
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w + 1) = cur.drop (k + 1 - w) := by
        rw [show k - w + 1 = k + 1 - w by omega]
      have hres := ih (k + 1) ((pref + f k - f (k - w)) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k - f (k - w)) (by simp [hstep_val])
      rw [show w - (k + 1) = 0 by omega] at hres
      rw [hback]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem convWin_spec (w maxS : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s ≤ maxS, cur.getD s 0 = f s) (hcur0 : ∀ s > maxS, cur.getD s 0 = 0) :
    (convWin w maxS cur).length = maxS + 1 ∧
      ∀ s ≤ maxS, (convWin w maxS cur).getD s 0 = convSpec w f s := by
  let g : Nat → Nat := fun s => if s ≤ maxS then f s else 0
  have hg : ∀ s, cur.getD s 0 = g s := by
    intro s; by_cases hs : s ≤ maxS
    · simp only [g, hs, ↓reduceIte]; exact hcur s hs
    · simp only [g, hs, ↓reduceIte]; exact hcur0 s (by omega)
  have hgo := convWinGo_spec w hw cur g hg (maxS + 1) 0 [] rfl (by intro i hi; cases hi) 0 rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, List.drop_zero] at hgo
  refine ⟨hgo.1, fun s hs => ?_⟩
  rw [convWin, hgo.2 s (by omega)]
  apply Finset.sum_congr rfl; intro d _
  by_cases hd : d ≤ s
  · simp [hd, g, show s - d ≤ maxS by omega]
  · simp [hd]

private def dpRowStep (w b V : Nat) (r : List Nat × List Nat) : List Nat × List Nat :=
  (List.zipWith (· - ·) (convWin w V r.1) (List.replicate b 0 ++ r.1),
   List.zipWith (· + ·) (List.zipWith (· - ·) (convWin w V r.2) (List.replicate b 0 ++ r.2))
     (List.replicate b 0 ++ r.1))

private def dpRows (w b V : Nat) : Nat → List Nat × List Nat
  | 0 => (1 :: List.replicate V 0, List.replicate (V + 1) 0)
  | k + 1 => dpRowStep w b V (dpRows w b V k)

private theorem getD_zipWith' (f : Nat → Nat → Nat) (l1 l2 : List Nat) (s : Nat)
    (h1 : s < l1.length) (h2 : s < l2.length) :
    (List.zipWith f l1 l2).getD s 0 = f (l1.getD s 0) (l2.getD s 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

private theorem getD_shift (b : Nat) (r : List Nat) (s : Nat) :
    (List.replicate b 0 ++ r).getD s 0 = if b ≤ s then r.getD (s - b) 0 else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simp [show s < b by omega]

private theorem dpCnt_succ_split (w b : Nat) (hb : b < w) (k c s : Nat) :
    dpCnt w b (k + 1) c s + (if b ≤ s then dpCnt w b k c (s - b) else 0) =
      convSpec w (dpCnt w b k c) s +
        (if b ≤ s then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - b)) else 0) := by
  have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
  simp only [dpCnt, convSpec]
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : (∑ d ∈ (Finset.range w).erase b,
      if d ≤ s then (if d = b then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - d))
        else dpCnt w b k c (s - d)) else 0) =
      ∑ d ∈ (Finset.range w).erase b, if d ≤ s then dpCnt w b k c (s - d) else 0 := by
    apply Finset.sum_congr rfl; intro d hd
    rw [if_neg (Finset.ne_of_mem_erase hd)]
  rw [hrest]
  by_cases hbs : b ≤ s
  · simp only [hbs, ↓reduceIte]; omega
  · simp only [hbs, ↓reduceIte]

private theorem convSpec_ge (w : Nat) (g : Nat → Nat) (s b : Nat) (hb : b < w) (hbs : b ≤ s) :
    g (s - b) ≤ convSpec w g s := by
  unfold convSpec
  have := Finset.single_le_sum (f := fun d => if d ≤ s then g (s - d) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
  simpa [hbs] using this

private theorem dpRows_spec (w b V : Nat) (hw : 0 < w) (hb : b < w) : ∀ k,
    (dpRows w b V k).1.length = V + 1 ∧ (dpRows w b V k).2.length = V + 1 ∧
      ∀ s ≤ V, (dpRows w b V k).1.getD s 0 = dpCnt w b k 0 s ∧
        (dpRows w b V k).2.getD s 0 = dpCnt w b k 1 s := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [dpRows], by simp [dpRows], fun s hs => ?_⟩
    cases s with
    | zero => simp [dpRows, dpCnt]
    | succ s' =>
      simp [dpRows, dpCnt, List.getD_eq_getElem?_getD, show s' + 1 < V + 1 by omega]
  | succ k ih =>
    obtain ⟨hl0, hl1, hget⟩ := ih
    set r := dpRows w b V k
    have hc0 := convWin_spec w V hw r.1 (dpCnt w b k 0) (fun s hs => (hget s hs).1)
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hc1 := convWin_spec w V hw r.2 (dpCnt w b k 1) (fun s hs => (hget s hs).2)
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hsh0 : (List.replicate b 0 ++ r.1).length = b + (V + 1) := by simp [hl0]
    have hsh1 : (List.replicate b 0 ++ r.2).length = b + (V + 1) := by simp [hl1]
    show (dpRowStep w b V r).1.length = V + 1 ∧ (dpRowStep w b V r).2.length = V + 1 ∧
      ∀ s ≤ V, (dpRowStep w b V r).1.getD s 0 = dpCnt w b (k + 1) 0 s ∧
        (dpRowStep w b V r).2.getD s 0 = dpCnt w b (k + 1) 1 s
    simp only [dpRowStep]
    refine ⟨by rw [List.length_zipWith, hc0.1, hsh0]; omega,
      by rw [List.length_zipWith, List.length_zipWith, hc1.1, hsh1, hsh0]; omega, fun s hs => ⟨?_, ?_⟩⟩
    · rw [getD_zipWith' _ _ _ _ (by rw [hc0.1]; omega) (by rw [hsh0]; omega), hc0.2 s hs, getD_shift]
      have hsp := dpCnt_succ_split w b hb k 0 s
      have hsh : (if b ≤ s then r.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 0 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).1
        · rfl
      rw [hsh]; simp only [↓reduceIte, ite_self, Nat.add_zero] at hsp; omega
    · rw [getD_zipWith' _ _ _ _ (by rw [List.length_zipWith, hc1.1, hsh1]; omega) (by rw [hsh0]; omega),
        getD_zipWith' _ _ _ _ (by rw [hc1.1]; omega) (by rw [hsh1]; omega), hc1.2 s hs,
        getD_shift, getD_shift]
      have hsp := dpCnt_succ_split w b hb k 1 s
      have hsh1' : (if b ≤ s then r.2.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 1 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).2
        · rfl
      have hsh0' : (if b ≤ s then r.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 0 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).1
        · rfl
      rw [hsh1', hsh0']
      by_cases hbs : b ≤ s
      · have hge := convSpec_ge w (dpCnt w b k 1) s b hb hbs
        simp only [hbs, ↓reduceIte, one_ne_zero, Nat.sub_self] at hsp ⊢; omega
      · simp only [hbs, ↓reduceIte] at hsp ⊢; omega

private theorem list_sum_eq_finset_sum (l : List Nat) :
    l.sum = ∑ s ∈ Finset.range l.length, l.getD s 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [Nat.add_comm]

private theorem listDot_reverse_eq (V : Nat) (a b : List Nat)
    (ha : a.length = V + 1) (hb : b.length = V + 1) :
    (List.zipWith (· * ·) a b.reverse).sum =
      ∑ s ∈ Finset.range (V + 1), a.getD s 0 * b.getD (V - s) 0 := by
  have hlen : (List.zipWith (· * ·) a b.reverse).length = V + 1 := by
    rw [List.length_zipWith, ha, List.length_reverse, hb]; omega
  rw [list_sum_eq_finset_sum, hlen]
  apply Finset.sum_congr rfl; intro s hs
  have hs' : s < V + 1 := Finset.mem_range.mp hs
  rw [getD_zipWith' _ _ _ _ (by omega) (by rw [List.length_reverse]; omega)]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
    List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some,
    List.getElem_reverse]
  congr 1; omega

private def dpHalfEval (w b l0 l1 V : Nat) : Nat :=
  let L := dpRows w b V l0
  let R := dpRows w b V l1
  let r0Rev := R.1.reverse
  let r1Rev := R.2.reverse
  (List.zipWith (· * ·) L.1 r0Rev).sum +
  (List.zipWith (· * ·) L.1 r1Rev).sum +
  (List.zipWith (· * ·) L.2 r0Rev).sum

private theorem dpHalfEval_spec (w b l0 l1 V : Nat) (hw : 0 < w) (hb : b < w) :
    dpHalfEval w b l0 l1 V = dpCnt w b (l0 + l1) 0 V + dpCnt w b (l0 + l1) 1 V := by
  unfold dpHalfEval; dsimp only
  have hL := dpRows_spec w b V hw hb l0
  have hR := dpRows_spec w b V hw hb l1
  rw [listDot_reverse_eq V _ _ hL.1 hR.1,
      listDot_reverse_eq V _ _ hL.1 hR.2.1,
      listDot_reverse_eq V _ _ hL.2.1 hR.1,
      dpCnt_add_zero, dpCnt_add_one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s hs
  have hs' : s ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [(hL.2.2 s hs').1, (hL.2.2 s hs').2, (hR.2.2 (V - s) (by omega)).1, (hR.2.2 (V - s) (by omega)).2]
  ring

private theorem dpHalfEval_0 : dpHalfEval 43 41 11 11 418 = N_HTX_0 := by decide +kernel
private theorem dpHalfEval_2 : dpHalfEval 53 51 10 11 471 = N_HTX_2 := by decide +kernel

theorem dpCnt_total_eq (l : Nat) :
    dpCnt (htW l) (htW l - 2) (htL l) 0 (htV l) +
    dpCnt (htW l) (htW l - 2) (htL l) 1 (htV l) = N_HTX l := by
  rw [htL_eq_half_add l, ← dpHalfEval_spec _ _ _ _ _ (htW_pos l) (by have := htW_ge_2 l; omega)]
  rcases l with _ | _ | _ | _ | k
  · exact dpHalfEval_0
  · exact dpHalfEval_0
  · exact dpHalfEval_2
  · exact dpHalfEval_0
  · exact dpHalfEval_0

set_option linter.constructorNameAsVariable false in
theorem card_validWotsX (l : Nat) :
    (Finset.univ.filter (wotsValidX l)).card = N_HTX l := by
  rw [← dpCnt_total_eq l]
  have hdisj : Disjoint
      (Finset.univ.filter fun v : WotsDigits => wotsValid l v ∧ wotsStep1Count l v = 0)
      (Finset.univ.filter fun v : WotsDigits => wotsValid l v ∧ wotsStep1Count l v = 1) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2
      exact absurd (h1.2.2.symm.trans h2.2.2) (by decide)
  have hunion : Finset.univ.filter (wotsValidX l) =
      (Finset.univ.filter fun v : WotsDigits => wotsValid l v ∧ wotsStep1Count l v = 0) ∪
      (Finset.univ.filter fun v : WotsDigits => wotsValid l v ∧ wotsStep1Count l v = 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, wotsValidX]
    constructor
    · intro ⟨hv, hc⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, h1⟩
    · rintro (⟨hv, h0⟩ | ⟨hv, h1⟩)
      · exact ⟨hv, by rw [h0]; decide⟩
      · exact ⟨hv, by rw [h1]⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hpiece : ∀ c : Nat,
      (Finset.univ.filter fun v : WotsDigits => wotsValid l v ∧ wotsStep1Count l v = c).card =
        dpCnt (htW l) (htW l - 2) (htL l) c (htV l) := by
    intro c
    rw [← card_tuples_exact (htW l) (htW l - 2) (htW_le_64 l) (htL l) c (htV l)]
    have hL22 := htL_le_22 l
    apply Finset.card_bij (fun (v : WotsDigits) _ => fun i : Fin (htL l) => v ⟨i.val, by omega⟩)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨⟨hbw, hzero, hsum⟩, hcnt⟩ := hv
      refine ⟨fun i => hbw _, ?_, ?_⟩
      · rw [← hsum]; unfold wotsSum
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL l) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
            (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        · intro i _ hi; exact hzero i (by simp at hi; omega)
      · rw [← hcnt]; unfold wotsStep1Count
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL l) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
            (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ => by simp [i.isLt])
        · intro i _ hi; simp at hi; simp [show ¬ i.val < htL l by omega]
    · intro v1 hv1 v2 hv2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      funext i
      by_cases hi : i.val < htL l
      · exact congrFun heq ⟨i.val, hi⟩
      · exact Fin.ext ((hv1.1.2.1 i (by omega)).trans (hv2.1.2.1 i (by omega)).symm)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨fun i => if h : i.val < htL l then u ⟨i.val, h⟩ else ⟨0, by decide⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨fun i => by dsimp; split_ifs with h; exact hu.1 _; exact htW_pos l,
                fun i hi => by dsimp; rw [dif_neg (by omega)]; rfl, ?_⟩, ?_⟩
        · unfold wotsSum
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL l) (Finset.subset_univ _)]
          · rw [← hu.2.1]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
              (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
              (fun i hi => by dsimp; rw [dif_pos (Finset.mem_filter.mp hi).2])
          · intro i _ hi; simp at hi; simp [show ¬ i.val < htL l by omega]
        · unfold wotsStep1Count
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL l) (Finset.subset_univ _)]
          · rw [← hu.2.2]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
              (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
              (fun i hi => by have h := (Finset.mem_filter.mp hi).2; simp [h])
          · intro i _ hi; simp at hi; simp [show ¬ i.val < htL l by omega]
      · funext j; simp [j.isLt]
  rw [hpiece 0, hpiece 1]

/-! ### Bit-Exact Lexicographic MitM Unranking (matching `wave3_ref.c` `unrank_wots_mitm`) -/

/-- Partial sum of exact-`c` left-half counts for `d ∈ [lo, hi)`. -/
def dpExactSeg (w b k c s lo hi : Nat) : Nat :=
  ∑ d ∈ Finset.Ico lo hi,
    if d ≤ s then
      if d = b then if c = 0 then 0 else dpCnt w b k (c - 1) (s - d)
      else dpCnt w b k c (s - d)
    else 0

/-- Partial sum of at-most-`maxC` right-half counts for `d ∈ [lo, hi)`. -/
def dpAtMostSeg (w b k maxC s lo hi : Nat) : Nat :=
  ∑ d ∈ Finset.Ico lo hi,
    if d ≤ s then
      if d = b then if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - d)
      else dpAtMost w b k maxC (s - d)
    else 0

/-- Lexicographic digit scan for left half (exact `c`). -/
def unrankExactFind (w b k c s r d : Nat) : Nat × Nat :=
  if d < w then
    if d ≤ s then
      let cnt := if d = b then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - d))
                 else dpCnt w b k c (s - d)
      if r < cnt then (d, r)
      else unrankExactFind w b k c s (r - cnt) (d + 1)
    else (0, 0)
  else (0, 0)
termination_by w - d

def unrankExact (w b : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | k + 1, c, s, r =>
    let res := unrankExactFind w b k c s r 0
    let nc := if res.1 = b then c - 1 else c
    res.1 :: unrankExact w b k nc (s - res.1) res.2

def rankExact (w b : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest =>
    let c := (d :: rest).count b
    dpExactSeg w b rest.length c (d + rest.sum) 0 d + rankExact w b rest

/-- Lexicographic digit scan for right half (at most `maxC ≤ 1`). -/
def unrankAtMostFind (w b k maxC s r d : Nat) : Nat × Nat :=
  if d < w then
    if d ≤ s then
      let cnt := if d = b then (if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - d))
                 else dpAtMost w b k maxC (s - d)
      if r < cnt then (d, r)
      else unrankAtMostFind w b k maxC s (r - cnt) (d + 1)
    else (0, 0)
  else (0, 0)
termination_by w - d

def unrankAtMost (w b : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | k + 1, maxC, s, r =>
    let res := unrankAtMostFind w b k maxC s r 0
    let nc := if res.1 = b then maxC - 1 else maxC
    res.1 :: unrankAtMost w b k nc (s - res.1) res.2

def rankAtMost (w b : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | maxC, d :: rest =>
    let nc := if d = b then maxC - 1 else maxC
    dpAtMostSeg w b rest.length maxC (d + rest.sum) 0 d + rankAtMost w b nc rest

private theorem dpExactSeg_full (w b k c s : Nat) :
    dpExactSeg w b k c s 0 w = dpCnt w b (k + 1) c s := by
  unfold dpExactSeg; rw [Nat.Ico_zero_eq_range, dpCnt]

private theorem dpExactSeg_succ (w b k c s lo hi : Nat) (h : lo < hi) :
    dpExactSeg w b k c s lo hi =
      (if lo ≤ s then
        if lo = b then if c = 0 then 0 else dpCnt w b k (c - 1) (s - lo)
        else dpCnt w b k c (s - lo)
       else 0) + dpExactSeg w b k c s (lo + 1) hi := by
  unfold dpExactSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

private theorem dpExactSeg_zero_above (w b k c s lo hi : Nat) (h : s < lo) :
    dpExactSeg w b k c s lo hi = 0 := by
  unfold dpExactSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

private theorem unrankExactFind_spec (w b k c s : Nat) :
    ∀ d r, d ≤ w → r < dpExactSeg w b k c s d w →
      let res := unrankExactFind w b k c s r d
      let nc := if res.1 = b then c - 1 else c
      d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ s ∧ (res.1 = b → 0 < c) ∧
      res.2 < dpCnt w b k nc (s - res.1) ∧
      dpExactSeg w b k c s d res.1 + res.2 = r := by
  intro d
  induction hrem : w - d generalizing d with
  | zero =>
    intro r hdw hr; have : d = w := by omega
    subst this; unfold dpExactSeg at hr; simp at hr
  | succ m ih =>
    intro r hdw hr
    have hlt : d < w := by omega
    rw [unrankExactFind, if_pos hlt]
    rw [dpExactSeg_succ w b k c s d w hlt] at hr
    by_cases hds : d ≤ s
    · rw [if_pos hds]; rw [if_pos hds] at hr
      set cnt := if d = b then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - d))
                 else dpCnt w b k c (s - d)
      by_cases hrc : r < cnt
      · rw [if_pos hrc]
        have hpos : d = b → 0 < c := by
          intro hdb; by_contra h0; push Not at h0
          have hc0 : c = 0 := by omega
          simp [cnt, hdb, hc0] at hrc
        have hr2 : r < dpCnt w b k (if d = b then c - 1 else c) (s - d) := by
          by_cases hdb : d = b
          · have hc0 : c ≠ 0 := by have := hpos hdb; omega
            simpa [cnt, hdb, hc0] using hrc
          · simpa [cnt, hdb] using hrc
        exact ⟨le_rfl, hlt, hds, hpos, hr2, by simp [dpExactSeg]⟩
      · rw [if_neg hrc]
        have hr' : r - cnt < dpExactSeg w b k c s (d + 1) w := by omega
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (d + 1) (by omega) (r - cnt) (by omega) hr'
        refine ⟨by omega, h2, h3, h4, h5, ?_⟩
        rw [dpExactSeg_succ w b k c s d _ (by omega), if_pos hds]; omega
    · exfalso
      rw [if_neg hds, Nat.zero_add, dpExactSeg_zero_above w b k c s (d + 1) w (by omega)] at hr; omega

theorem unrankExact_spec (w b : Nat) : ∀ k c s r, r < dpCnt w b k c s →
    let u := unrankExact w b k c s r
    u.length = k ∧ u.sum = s ∧ (∀ x ∈ u, x < w) ∧ u.count b = c ∧ rankExact w b u = r := by
  intro k
  induction k with
  | zero =>
    intro c s r hr; unfold dpCnt at hr
    by_cases hcs : c = 0 ∧ s = 0
    · rcases hcs with ⟨rfl, rfl⟩; simp at hr; simp [unrankExact, rankExact]; omega
    · rw [if_neg hcs] at hr; omega
  | succ k ih =>
    intro c s r hr
    have hr' : r < dpExactSeg w b k c s 0 w := by rw [dpExactSeg_full]; exact hr
    obtain ⟨_, hdw, hds, hpos, hr2, hseg⟩ := unrankExactFind_spec w b k c s 0 r (Nat.zero_le _) hr'
    set res := unrankExactFind w b k c s r 0
    set nc := if res.1 = b then c - 1 else c
    obtain ⟨hlen, hsum, hmem, hcnt, hrk⟩ := ih nc (s - res.1) res.2 hr2
    change (res.1 :: unrankExact w b k nc (s - res.1) res.2).length = k + 1 ∧
      (res.1 :: unrankExact w b k nc (s - res.1) res.2).sum = s ∧
      (∀ x ∈ res.1 :: unrankExact w b k nc (s - res.1) res.2, x < w) ∧
      (res.1 :: unrankExact w b k nc (s - res.1) res.2).count b = c ∧
      rankExact w b (res.1 :: unrankExact w b k nc (s - res.1) res.2) = r
    have hcnt' : (res.1 :: unrankExact w b k nc (s - res.1) res.2).count b = c := by
      rw [List.count_cons, hcnt]
      by_cases hdb : res.1 = b
      · have := hpos hdb; simp [nc, hdb]; omega
      · simp [nc, hdb]
    refine ⟨by simp [hlen], by simp [hsum]; omega, ?_, hcnt', ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hdw; exact hmem x hx
    · simp only [rankExact, hcnt', hlen, hsum, show res.1 + (s - res.1) = s by omega, hrk]; exact hseg

private theorem dpAtMostSeg_full (w b k maxC s : Nat) (hmax : maxC ≤ 1) :
    dpAtMostSeg w b k maxC s 0 w = dpAtMost w b (k + 1) maxC s := by
  unfold dpAtMostSeg; rw [Nat.Ico_zero_eq_range, dpAtMost_succ w b k maxC s hmax]

private theorem dpAtMostSeg_succ (w b k maxC s lo hi : Nat) (h : lo < hi) :
    dpAtMostSeg w b k maxC s lo hi =
      (if lo ≤ s then
        if lo = b then if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - lo)
        else dpAtMost w b k maxC (s - lo)
       else 0) + dpAtMostSeg w b k maxC s (lo + 1) hi := by
  unfold dpAtMostSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

private theorem dpAtMostSeg_zero_above (w b k maxC s lo hi : Nat) (h : s < lo) :
    dpAtMostSeg w b k maxC s lo hi = 0 := by
  unfold dpAtMostSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

private theorem unrankAtMostFind_spec (w b k maxC s : Nat) :
    ∀ d r, d ≤ w → r < dpAtMostSeg w b k maxC s d w →
      let res := unrankAtMostFind w b k maxC s r d
      let nc := if res.1 = b then maxC - 1 else maxC
      d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ s ∧ (res.1 = b → 0 < maxC) ∧
      res.2 < dpAtMost w b k nc (s - res.1) ∧
      dpAtMostSeg w b k maxC s d res.1 + res.2 = r := by
  intro d
  induction hrem : w - d generalizing d with
  | zero =>
    intro r hdw hr; have : d = w := by omega
    subst this; unfold dpAtMostSeg at hr; simp at hr
  | succ m ih =>
    intro r hdw hr
    have hlt : d < w := by omega
    rw [unrankAtMostFind, if_pos hlt]
    rw [dpAtMostSeg_succ w b k maxC s d w hlt] at hr
    by_cases hds : d ≤ s
    · rw [if_pos hds]; rw [if_pos hds] at hr
      set cnt := if d = b then (if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - d))
                 else dpAtMost w b k maxC (s - d)
      by_cases hrc : r < cnt
      · rw [if_pos hrc]
        have hpos : d = b → 0 < maxC := by
          intro hdb; by_contra h0; push Not at h0
          have hc0 : maxC = 0 := by omega
          simp [cnt, hdb, hc0] at hrc
        have hr2 : r < dpAtMost w b k (if d = b then maxC - 1 else maxC) (s - d) := by
          by_cases hdb : d = b
          · have hc0 : maxC ≠ 0 := by have := hpos hdb; omega
            simpa [cnt, hdb, hc0] using hrc
          · simpa [cnt, hdb] using hrc
        exact ⟨le_rfl, hlt, hds, hpos, hr2, by simp [dpAtMostSeg]⟩
      · rw [if_neg hrc]
        have hr' : r - cnt < dpAtMostSeg w b k maxC s (d + 1) w := by omega
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (d + 1) (by omega) (r - cnt) (by omega) hr'
        refine ⟨by omega, h2, h3, h4, h5, ?_⟩
        rw [dpAtMostSeg_succ w b k maxC s d _ (by omega), if_pos hds]; omega
    · exfalso
      rw [if_neg hds, Nat.zero_add, dpAtMostSeg_zero_above w b k maxC s (d + 1) w (by omega)] at hr; omega

theorem unrankAtMost_spec (w b : Nat) : ∀ k maxC s r, maxC ≤ 1 → r < dpAtMost w b k maxC s →
    let u := unrankAtMost w b k maxC s r
    u.length = k ∧ u.sum = s ∧ (∀ x ∈ u, x < w) ∧ u.count b ≤ maxC ∧ rankAtMost w b maxC u = r := by
  intro k
  induction k with
  | zero =>
    intro maxC s r hmax hr
    unfold dpAtMost dpCnt at hr
    have hs0 : s = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmax with rfl | rfl <;>
        (by_contra hs; simp [hs] at hr)
    subst hs0
    have hr0 : r = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmax with rfl | rfl <;> simp at hr <;> omega
    simp [unrankAtMost, rankAtMost, hr0]
  | succ k ih =>
    intro maxC s r hmax hr
    have hr' : r < dpAtMostSeg w b k maxC s 0 w := by rw [dpAtMostSeg_full w b k maxC s hmax]; exact hr
    obtain ⟨_, hdw, hds, hpos, hr2, hseg⟩ := unrankAtMostFind_spec w b k maxC s 0 r (Nat.zero_le _) hr'
    set res := unrankAtMostFind w b k maxC s r 0
    set nc := if res.1 = b then maxC - 1 else maxC
    have hnc : nc ≤ 1 := by dsimp [nc]; split_ifs <;> omega
    obtain ⟨hlen, hsum, hmem, hcnt, hrk⟩ := ih nc (s - res.1) res.2 hnc hr2
    change (res.1 :: unrankAtMost w b k nc (s - res.1) res.2).length = k + 1 ∧
      (res.1 :: unrankAtMost w b k nc (s - res.1) res.2).sum = s ∧
      (∀ x ∈ res.1 :: unrankAtMost w b k nc (s - res.1) res.2, x < w) ∧
      (res.1 :: unrankAtMost w b k nc (s - res.1) res.2).count b ≤ maxC ∧
      rankAtMost w b maxC (res.1 :: unrankAtMost w b k nc (s - res.1) res.2) = r
    refine ⟨by simp [hlen], by simp [hsum]; omega, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hdw; exact hmem x hx
    · rw [List.count_cons]
      by_cases hdb : res.1 = b
      · have hpos' := hpos hdb
        have hncEq : nc = maxC - 1 := by simp [nc, hdb]
        simp only [beq_iff_eq.mpr hdb, ↓reduceIte]; omega
      · have hncEq : nc = maxC := by simp [nc, hdb]
        simp only [beq_eq_false_iff_ne.mpr hdb, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [rankAtMost, hlen, hsum, show res.1 + (s - res.1) = s by omega]
      change dpAtMostSeg w b k maxC s 0 res.1 +
        rankAtMost w b nc (unrankAtMost w b k nc (s - res.1) res.2) = r
      rw [hrk]; exact hseg

/-! ### Full Meet-in-the-Middle Split & Bijection `(l0, l1)` -/

def mitmCnt0 (w b l0 l1 V s0 : Nat) : Nat :=
  dpCnt w b l0 0 s0 * dpAtMost w b l1 1 (V - s0)

def mitmCnt1 (w b l0 l1 V s0 : Nat) : Nat :=
  dpCnt w b l0 1 s0 * dpAtMost w b l1 0 (V - s0)

def mitmCnt (w b l0 l1 V s0 : Nat) : Nat :=
  mitmCnt0 w b l0 l1 V s0 + mitmCnt1 w b l0 l1 V s0

def mitmPref (w b l0 l1 V : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mitmPref w b l0 l1 V n + mitmCnt w b l0 l1 V n

private theorem mitmPref_eq_sum (w b l0 l1 V : Nat) : ∀ n,
    mitmPref w b l0 l1 V n = ∑ i ∈ Finset.range n, mitmCnt w b l0 l1 V i := by
  intro n; induction n with
  | zero => simp [mitmPref]
  | succ n ih => rw [mitmPref, Finset.sum_range_succ, ih]

theorem mitmPref_eq_dpCnt (w b l0 l1 V : Nat) :
    mitmPref w b l0 l1 V (V + 1) = dpCnt w b (l0 + l1) 0 V + dpCnt w b (l0 + l1) 1 V := by
  rw [mitmPref_eq_sum, dpCnt_add_zero, dpCnt_add_one, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s0 _
  unfold mitmCnt mitmCnt0 mitmCnt1 dpAtMost; simp; ring

theorem mitmPref_total (l : Nat) :
    mitmPref (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) (htV l + 1) = N_HTX l := by
  rw [mitmPref_eq_dpCnt, ← htL_eq_half_add, dpCnt_total_eq]

def mitmFindS0 (w b l0 l1 V r s0 : Nat) : Nat × Nat :=
  if s0 ≤ V then
    let c := mitmCnt w b l0 l1 V s0
    if r < c then (s0, r)
    else mitmFindS0 w b l0 l1 V (r - c) (s0 + 1)
  else (0, 0)
termination_by V + 1 - s0

private theorem mitmFindS0_spec (w b l0 l1 V : Nat) :
    ∀ s0 r, s0 ≤ V + 1 → mitmPref w b l0 l1 V s0 + r < mitmPref w b l0 l1 V (V + 1) →
      let res := mitmFindS0 w b l0 l1 V r s0
      s0 ≤ res.1 ∧ res.1 ≤ V ∧ res.2 < mitmCnt w b l0 l1 V res.1 ∧
        mitmPref w b l0 l1 V res.1 + res.2 = mitmPref w b l0 l1 V s0 + r := by
  intro s0
  induction hrem : V + 1 - s0 generalizing s0 with
  | zero =>
    intro r hs0 hr
    have hs0Eq : s0 = V + 1 := by omega
    rw [hs0Eq] at hr
    omega
  | succ m ih =>
    intro r hs0 hr
    have hle : s0 ≤ V := by omega
    rw [mitmFindS0, if_pos hle]
    by_cases hrc : r < mitmCnt w b l0 l1 V s0
    · rw [if_pos hrc]; exact ⟨le_rfl, hle, hrc, rfl⟩
    · rw [if_neg hrc]
      have hpr : mitmPref w b l0 l1 V (s0 + 1) + (r - mitmCnt w b l0 l1 V s0) =
          mitmPref w b l0 l1 V s0 + r := by rw [mitmPref]; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (s0 + 1) (by omega) (r - mitmCnt w b l0 l1 V s0) (by omega) (by omega)
      exact ⟨by omega, h2, h3, by omega⟩

/-- Bit-exact `wave3_ref.c` Meet-in-the-Middle unranker. -/
def unrankMitm (w b l0 l1 V r : Nat) : List Nat :=
  let (s0, rem) := mitmFindS0 w b l0 l1 V r 0
  let s1 := V - s0
  let cnt0 := mitmCnt0 w b l0 l1 V s0
  if rem < cnt0 then
    let rCnt := dpAtMost w b l1 1 s1
    unrankExact w b l0 0 s0 (rem / rCnt) ++ unrankAtMost w b l1 1 s1 (rem % rCnt)
  else
    let rem1 := rem - cnt0
    let rCnt := dpAtMost w b l1 0 s1
    unrankExact w b l0 1 s0 (rem1 / rCnt) ++ unrankAtMost w b l1 0 s1 (rem1 % rCnt)

def rankMitm (w b l0 l1 V : Nat) (u : List Nat) : Nat :=
  let uL := u.take l0
  let uR := u.drop l0
  let s0 := uL.sum
  let s1 := V - s0
  let c0 := uL.count b
  if c0 = 0 then
    let rCnt := dpAtMost w b l1 1 s1
    mitmPref w b l0 l1 V s0 + (rankExact w b uL * rCnt + rankAtMost w b 1 uR)
  else
    let rCnt := dpAtMost w b l1 0 s1
    mitmPref w b l0 l1 V s0 + (mitmCnt0 w b l0 l1 V s0 + (rankExact w b uL * rCnt + rankAtMost w b 0 uR))

theorem unrankMitm_spec (w b l0 l1 V r : Nat) (hr : r < mitmPref w b l0 l1 V (V + 1)) :
    let u := unrankMitm w b l0 l1 V r
    u.length = l0 + l1 ∧ u.sum = V ∧ (∀ x ∈ u, x < w) ∧ u.count b ≤ 1 ∧ rankMitm w b l0 l1 V u = r := by
  obtain ⟨_, hs0V, hrem, hpref⟩ := mitmFindS0_spec w b l0 l1 V 0 r (Nat.zero_le _) (by simpa [mitmPref] using hr)
  set res := mitmFindS0 w b l0 l1 V r 0
  set s0 := res.1; set rem := res.2; set s1 := V - s0
  set cnt0 := mitmCnt0 w b l0 l1 V s0
  have hpref0 : mitmPref w b l0 l1 V s0 + rem = r := by simpa [mitmPref] using hpref
  unfold unrankMitm
  change let u := (if rem < cnt0 then
      unrankExact w b l0 0 s0 (rem / dpAtMost w b l1 1 s1) ++
      unrankAtMost w b l1 1 s1 (rem % dpAtMost w b l1 1 s1)
    else
      unrankExact w b l0 1 s0 ((rem - cnt0) / dpAtMost w b l1 0 s1) ++
      unrankAtMost w b l1 0 s1 ((rem - cnt0) % dpAtMost w b l1 0 s1))
    u.length = l0 + l1 ∧ u.sum = V ∧ (∀ x ∈ u, x < w) ∧ u.count b ≤ 1 ∧ rankMitm w b l0 l1 V u = r
  by_cases hlt0 : rem < cnt0
  · rw [if_pos hlt0]
    set rCnt := dpAtMost w b l1 1 s1
    have hrPos : 0 < rCnt := by
      by_contra h0; push Not at h0
      have hr0 : dpAtMost w b l1 1 (V - s0) = 0 := Nat.eq_zero_of_le_zero h0
      have : cnt0 = 0 := by unfold cnt0 mitmCnt0; rw [hr0, mul_zero]
      omega
    have hq : rem / rCnt < dpCnt w b l0 0 s0 := (Nat.div_lt_iff_lt_mul hrPos).mpr hlt0
    have hrm : rem % rCnt < rCnt := Nat.mod_lt _ hrPos
    obtain ⟨hlL, hsL, hmL, hcL, hrkL⟩ := unrankExact_spec w b l0 0 s0 (rem / rCnt) hq
    obtain ⟨hlR, hsR, hmR, hcR, hrkR⟩ := unrankAtMost_spec w b l1 1 s1 (rem % rCnt) le_rfl hrm
    refine ⟨by simp [hlL, hlR], by simp [hsL, hsR]; omega, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_append.mp hx with hx | hx; exact hmL x hx; exact hmR x hx
    · rw [List.count_append, hcL, Nat.zero_add]; exact hcR
    · unfold rankMitm; dsimp only
      rw [List.take_left' hlL, List.drop_left' hlL, hsL, hcL, if_pos rfl, hrkL, hrkR,
        Nat.mul_comm _ rCnt, Nat.div_add_mod, hpref0]
  · rw [if_neg hlt0]
    set rCnt := dpAtMost w b l1 0 s1
    have hrem1 : rem - cnt0 < dpCnt w b l0 1 s0 * rCnt := by
      have : mitmCnt w b l0 l1 V s0 = cnt0 + dpCnt w b l0 1 s0 * rCnt := rfl
      omega
    have hrPos : 0 < rCnt := by
      by_contra h0; push Not at h0
      have : rCnt = 0 := by omega
      rw [this, mul_zero] at hrem1; omega
    have hq : (rem - cnt0) / rCnt < dpCnt w b l0 1 s0 := (Nat.div_lt_iff_lt_mul hrPos).mpr hrem1
    have hrm : (rem - cnt0) % rCnt < rCnt := Nat.mod_lt _ hrPos
    obtain ⟨hlL, hsL, hmL, hcL, hrkL⟩ := unrankExact_spec w b l0 1 s0 ((rem - cnt0) / rCnt) hq
    obtain ⟨hlR, hsR, hmR, hcR, hrkR⟩ := unrankAtMost_spec w b l1 0 s1 ((rem - cnt0) % rCnt) (Nat.zero_le _) hrm
    refine ⟨by simp [hlL, hlR], by simp [hsL, hsR]; omega, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_append.mp hx with hx | hx; exact hmL x hx; exact hmR x hx
    · rw [List.count_append, hcL]; omega
    · unfold rankMitm; dsimp only
      rw [List.take_left' hlL, List.drop_left' hlL, hsL, hcL, if_neg (by decide : (1 : Nat) ≠ 0),
        hrkL, hrkR, Nat.mul_comm _ rCnt, Nat.div_add_mod]
      change mitmPref w b l0 l1 V s0 + (cnt0 + (rem - cnt0)) = r
      omega

def listToWotsDigits (u : List Nat) : WotsDigits :=
  fun i => let x := u.getD i.val 0; if h : x < 64 then ⟨x, h⟩ else ⟨0, by decide⟩

def wotsDigitsToList (l : Nat) (v : WotsDigits) : List Nat :=
  (List.range (htL l)).map (wotsNat v)

def unrankWots (l r : Nat) : WotsDigits :=
  listToWotsDigits (unrankMitm (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) r)

def rankWots (l : Nat) (v : WotsDigits) : Nat :=
  rankMitm (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) (wotsDigitsToList l v)

private theorem list_sum_eq_fin_sum (u : List Nat) :
    u.sum = ∑ i : Fin u.length, u.getD i.val 0 := by
  induction u with
  | nil => simp
  | cons x xs ih => rw [List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]; simp

private theorem list_count_eq_fin_sum (b : Nat) (u : List Nat) :
    u.count b = ∑ i : Fin u.length, if u.getD i.val 0 = b then 1 else 0 := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, List.length_cons, Fin.sum_univ_succ, ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    by_cases hxb : x = b <;> simp [hxb, Nat.add_comm]

private theorem wotsDigitsToList_listToWotsDigits (l : Nat) (u : List Nat)
    (hlen : u.length = htL l) (hlt : ∀ x ∈ u, x < 64) :
    wotsDigitsToList l (listToWotsDigits u) = u := by
  have hL22 := htL_le_22 l
  apply List.ext_getElem
  · simp [wotsDigitsToList, hlen]
  · intro i hi1 hi2
    simp only [wotsDigitsToList, List.getElem_map, List.getElem_range, wotsNat,
      show i < 22 by omega, ↓reduceDIte, listToWotsDigits]
    have hget : u.getD i 0 = u[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    have hx64 : u.getD i 0 < 64 := by rw [hget]; exact hlt u[i] (List.getElem_mem hi2)
    change (if h : u.getD i 0 < 64 then (⟨u.getD i 0, h⟩ : Fin 64) else ⟨0, by decide⟩).val = u[i]
    rw [dif_pos hx64]; exact hget

private theorem listToWotsDigits_validX (l : Nat) (u : List Nat)
    (hlenL : u.length = htL l) (hsum : u.sum = htV l)
    (hmem : ∀ x ∈ u, x < htW l) (hcnt : u.count (htW l - 2) ≤ 1) :
    wotsValidX l (listToWotsDigits u) := by
  have hw64 := htW_le_64 l
  have hL22 := htL_le_22 l
  have hval : ∀ i : Fin 22, (listToWotsDigits u i).val = u.getD i.val 0 := by
    intro i; unfold listToWotsDigits; dsimp only
    by_cases hi : i.val < u.length
    · have hget : u.getD i.val 0 = u[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hx64 : u.getD i.val 0 < 64 := by
        rw [hget]; exact lt_of_lt_of_le (hmem u[i.val] (List.getElem_mem hi)) hw64
      rw [dif_pos hx64]
    · have hget : u.getD i.val 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [dif_pos (by omega : u.getD i.val 0 < 64)]
  have hzero : ∀ i : Fin 22, htL l ≤ i.val → (listToWotsDigits u i).val = 0 := fun i hi => by
    rw [hval i, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  refine ⟨⟨fun i => ?_, hzero, ?_⟩, ?_⟩
  · rw [hval i]
    by_cases hi : i.val < u.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hmem u[i.val] (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact htW_pos l
  · unfold wotsSum
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL l) (Finset.subset_univ _)]
    · have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 22 => i.val < htL l), (listToWotsDigits u i).val) =
          ∑ i : Fin u.length, u.getD i.val 0 :=
        Finset.sum_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
          (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j.val < htL l by have := j.isLt; omega⟩, Fin.ext rfl⟩)
          (fun i _ => hval i)
      rw [hs1, ← list_sum_eq_fin_sum, hsum]
    · intro i _ hi; exact hzero i (by simp at hi; omega)
  · unfold wotsStep1Count
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL l) (Finset.subset_univ _)]
    · have hc1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 22 => i.val < htL l),
          if i.val < htL l ∧ (listToWotsDigits u i).val = htW l - 2 then 1 else 0) =
          ∑ i : Fin u.length, if u.getD i.val 0 = htW l - 2 then 1 else 0 :=
        Finset.sum_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
          (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j.val < htL l by have := j.isLt; omega⟩, Fin.ext rfl⟩)
          (fun i hi => by have := (Finset.mem_filter.mp hi).2; simp [this, hval i])
      rw [hc1, ← list_count_eq_fin_sum]; exact hcnt
    · intro i _ hi; simp at hi; simp [show ¬ i.val < htL l by omega]

theorem unrankWots_validX {l r : Nat} (hr : r < N_HTX l) : wotsValidX l (unrankWots l r) := by
  have hr' : r < mitmPref (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) (htV l + 1) := by
    rw [mitmPref_total]; exact hr
  obtain ⟨hlen, hsum, hmem, hcnt, _⟩ := unrankMitm_spec (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) r hr'
  exact listToWotsDigits_validX l _ (hlen.trans (htL_eq_half_add l).symm) hsum hmem hcnt

theorem rankWots_unrankWots {l r : Nat} (hr : r < N_HTX l) :
    rankWots l (unrankWots l r) = r := by
  have hr' : r < mitmPref (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) (htV l + 1) := by
    rw [mitmPref_total]; exact hr
  obtain ⟨hlen, _, hmem, _, hrk⟩ := unrankMitm_spec (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) r hr'
  have hlenL : (unrankMitm (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htV l) r).length = htL l := by
    rw [hlen, ← htL_eq_half_add]
  unfold rankWots unrankWots
  rw [wotsDigitsToList_listToWotsDigits l _ hlenL (fun x hx => lt_of_lt_of_le (hmem x hx) (htW_le_64 l))]
  exact hrk

theorem unrankWots_inj (l : Nat) {r1 r2 : Nat} (h1 : r1 < N_HTX l) (h2 : r2 < N_HTX l)
    (heq : unrankWots l r1 = unrankWots l r2) : r1 = r2 := by
  have := congrArg (rankWots l) heq; rwa [rankWots_unrankWots h1, rankWots_unrankWots h2] at this

noncomputable def unrankWotsEquiv (l : Nat) : Fin (N_HTX l) ≃ {v : WotsDigits // wotsValidX l v} :=
  Equiv.ofBijective
    (fun r => ⟨unrankWots l r.val, unrankWots_validX r.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => Fin.ext (unrankWots_inj l a.isLt b.isLt (congrArg Subtype.val h)),
       by rw [Fintype.card_fin, Fintype.card_subtype, card_validWotsX]⟩)

theorem rankWots_lt {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) : rankWots l v < N_HTX l := by
  let r := (unrankWotsEquiv l).symm ⟨v, hv⟩
  have hEq : unrankWots l r.val = v := congrArg Subtype.val ((unrankWotsEquiv l).apply_symm_apply ⟨v, hv⟩)
  rw [← hEq, rankWots_unrankWots r.isLt]; exact r.isLt

theorem unrankWots_rankWots {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) :
    unrankWots l (rankWots l v) = v := by
  let r := (unrankWotsEquiv l).symm ⟨v, hv⟩
  have hEq : unrankWots l r.val = v := congrArg Subtype.val ((unrankWotsEquiv l).apply_symm_apply ⟨v, hv⟩)
  rw [← hEq, rankWots_unrankWots r.isLt]

/-! ### 144-Bit Unranked `H_wots` B1 Carry (`K_HIT_144 = 123,361`) & `carryShift` -/

def hWotsX144 (ans : BitVec 256) : Nat := (ans.extractLsb' 0 144).toNat

theorem hWotsX144_lt (ans : BitVec 256) : hWotsX144 ans < 2 ^ 144 := (ans.extractLsb' 0 144).isLt

theorem wots_x144_cap (l : Nat) : K_HIT_144 * htCarryT l * N_HTX l < 2 ^ 144 - 1 := by
  rcases l with _ | _ | _ | _ | k <;> simp only [K_HIT_144, htCarryT, N_HTX, N_HTX_0, N_HTX_2] <;> norm_num

theorem htCarryT_mul_nHtx_le_merkle (l : Nat) : htCarryT l * N_HTX l ≤ MERKLE_RADIX := by
  rcases l with _ | _ | _ | _ | k <;> simp only [htCarryT, N_HTX, N_HTX_0, N_HTX_2, MERKLE_RADIX, HI_A, LO_A] <;> norm_num

def hwBuild144 (hi : BitVec 112) (x : Nat) : BitVec 256 := hi ++ BitVec.ofNat 144 x

theorem hWotsX144_hwBuild144 (hi : BitVec 112) (x : Nat) :
    hWotsX144 (hwBuild144 hi x) = x % 2 ^ 144 := by
  have : (hwBuild144 hi x).extractLsb' 0 144 = BitVec.ofNat 144 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hwBuild144, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]; simp [hi']
  unfold hWotsX144; rw [this, BitVec.toNat_ofNat]

theorem hi_hwBuild144 (hi : BitVec 112) (x : Nat) :
    (hwBuild144 hi x).extractLsb' 144 112 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hwBuild144, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi', show ¬ (144 + i < 144) by omega, show 144 + i - 144 = i by omega]

theorem hwBuild144_eta (a : BitVec 256) :
    hwBuild144 (a.extractLsb' 144 112) (hWotsX144 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hwBuild144, hWotsX144, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 144
  · simp [h1]
  · simp [h1, show i - 144 < 112 by omega, show 144 + (i - 144) = i by omega]

def decodeHWotsCarry (l : Nat) (ans : BitVec 256) : Option (WotsDigits × Nat) :=
  let x := hWotsX144 ans
  if x < K_HIT_144 * htCarryT l * N_HTX l then
    some (unrankWots l (x % N_HTX l), (x / N_HTX l) % htCarryT l)
  else none

def decodeHWotsTarget (l targetCarry : Nat) (ans : BitVec 256) : Option WotsDigits :=
  match decodeHWotsCarry l ans with
  | some (v, c) => if c = targetCarry then some v else none
  | none => none

theorem decodeHWotsCarry_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) (c : Nat) :
    decodeHWotsCarry l ans = some (v, c) ↔
      wotsValidX l v ∧ c < htCarryT l ∧
      hWotsX144 ans < K_HIT_144 * htCarryT l * N_HTX l ∧
      hWotsX144 ans % N_HTX l = rankWots l v ∧
      (hWotsX144 ans / N_HTX l) % htCarryT l = c := by
  unfold decodeHWotsCarry; dsimp only
  constructor
  · intro h; split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have hrm : hWotsX144 ans % N_HTX l < N_HTX l := Nat.mod_lt _ (nHtx_pos l)
    exact ⟨unrankWots_validX hrm, Nat.mod_lt _ (htCarryT_pos l), hlt,
      (rankWots_unrankWots hrm).symm, rfl⟩
  · rintro ⟨hv, _, hlt, hmod, hcy⟩
    rw [if_pos hlt, hmod, unrankWots_rankWots hv, hcy]

theorem decodeHWotsTarget_some_iff (l c : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWotsTarget l c ans = some v ↔ decodeHWotsCarry l ans = some (v, c) := by
  unfold decodeHWotsTarget
  cases h : decodeHWotsCarry l ans with
  | none => simp
  | some p =>
    rcases p with ⟨v', c'⟩; simp only [Option.some.injEq, Prod.mk.injEq]
    by_cases hc : c' = c
    · subst hc; simp
    · simp [hc]

private theorem pow144_pred_lt : 2 ^ 144 - 1 < 2 ^ 144 :=
  Nat.sub_lt (by positivity) (by decide)

private theorem packed144_lt {N T K r c j : Nat} (hr : r < N) (hc : c < T) (hj : j < K) :
    r + (c + T * j) * N < K * T * N := by
  have h1 : c + T * j < K * T := by
    have hmul : T * j + T ≤ T * K := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left T hj
    rw [Nat.mul_comm K T]; omega
  have h2 : (c + T * j) * N + N ≤ (K * T) * N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N h1
  omega

theorem decodeHWotsCarry_hwBuild144 (l : Nat) (hi : BitVec 112) {r c j : Nat}
    (hr : r < N_HTX l) (hc : c < htCarryT l) (hj : j < K_HIT_144) :
    decodeHWotsCarry l (hwBuild144 hi (r + (c + htCarryT l * j) * N_HTX l)) =
      some (unrankWots l r, c) := by
  have hN := nHtx_pos l
  have hlt : r + (c + htCarryT l * j) * N_HTX l < K_HIT_144 * htCarryT l * N_HTX l :=
    packed144_lt hr hc hj
  have hlt144 : r + (c + htCarryT l * j) * N_HTX l < 2 ^ 144 :=
    lt_trans hlt (lt_trans (wots_x144_cap l) pow144_pred_lt)
  unfold decodeHWotsCarry
  rw [hWotsX144_hwBuild144, Nat.mod_eq_of_lt hlt144, if_pos hlt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem decodeHWotsTarget_isSome_iff (l c : Nat) (a : BitVec 256) :
    (decodeHWotsTarget l c a).isSome = true ↔
      hWotsX144 a < K_HIT_144 * htCarryT l * N_HTX l ∧ (hWotsX144 a / N_HTX l) % htCarryT l = c := by
  unfold decodeHWotsTarget decodeHWotsCarry; dsimp only
  by_cases hlt : hWotsX144 a < K_HIT_144 * htCarryT l * N_HTX l
  · rw [if_pos hlt]; dsimp only
    by_cases hcy : (hWotsX144 a / N_HTX l) % htCarryT l = c
    · simp [hlt, hcy]
    · simp [hlt, hcy]
  · simp [hlt]

private def decodeHWotsTargetToFun (l c : Nat)
    (a : {x : BitVec 256 // (decodeHWotsTarget l c x).isSome = true}) :
    Fin (N_HTX l) × Fin K_HIT_144 × BitVec 112 :=
  let hsp := (decodeHWotsTarget_isSome_iff l c a.1).mp a.2
  (⟨hWotsX144 a.1 % N_HTX l, Nat.mod_lt _ (nHtx_pos l)⟩,
   ⟨(hWotsX144 a.1 / N_HTX l) / htCarryT l, by
     rw [Nat.div_lt_iff_lt_mul (htCarryT_pos l), Nat.div_lt_iff_lt_mul (nHtx_pos l)]
     exact hsp.1⟩,
   a.1.extractLsb' 144 112)

private def decodeHWotsTargetInvFun (l c : Nat) (hc : c < htCarryT l)
    (p : Fin (N_HTX l) × Fin K_HIT_144 × BitVec 112) :
    {x : BitVec 256 // (decodeHWotsTarget l c x).isSome = true} :=
  let x := p.1.val + (c + htCarryT l * p.2.1.val) * N_HTX l
  ⟨hwBuild144 p.2.2 x, by
    have hlt : x < K_HIT_144 * htCarryT l * N_HTX l := packed144_lt p.1.isLt hc p.2.1.isLt
    have hlt144 : x < 2 ^ 144 := lt_trans hlt (lt_trans (wots_x144_cap l) pow144_pred_lt)
    rw [decodeHWotsTarget_isSome_iff, hWotsX144_hwBuild144, Nat.mod_eq_of_lt hlt144,
      Nat.add_mul_div_right _ _ (nHtx_pos l), Nat.div_eq_of_lt p.1.isLt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    exact ⟨hlt, rfl⟩⟩

def decodeHWotsTargetEquiv (l c : Nat) (hc : c < htCarryT l) :
    {x : BitVec 256 // (decodeHWotsTarget l c x).isSome = true} ≃
      Fin (N_HTX l) × Fin K_HIT_144 × BitVec 112 where
  toFun := decodeHWotsTargetToFun l c
  invFun := decodeHWotsTargetInvFun l c hc
  left_inv := fun ⟨y, hy⟩ => by
    apply Subtype.ext
    have hsp := (decodeHWotsTarget_isSome_iff l c y).mp hy
    unfold decodeHWotsTargetInvFun decodeHWotsTargetToFun; dsimp only
    have hq : c + htCarryT l * (hWotsX144 y / N_HTX l / htCarryT l) = hWotsX144 y / N_HTX l := by
      rw [← hsp.2, Nat.add_comm, Nat.div_add_mod]
    have hx : hWotsX144 y % N_HTX l + (c + htCarryT l * (hWotsX144 y / N_HTX l / htCarryT l)) * N_HTX l =
        hWotsX144 y := by
      rw [hq, Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
    rw [hx, hwBuild144_eta]
  right_inv := fun ⟨r, j, hi⟩ => by
    unfold decodeHWotsTargetToFun decodeHWotsTargetInvFun; dsimp only
    let x := r.val + (c + htCarryT l * j.val) * N_HTX l
    have hlt : x < K_HIT_144 * htCarryT l * N_HTX l := packed144_lt r.isLt hc j.isLt
    have hlt144 : x < 2 ^ 144 := lt_trans hlt (lt_trans (wots_x144_cap l) pow144_pred_lt)
    have hxEq : hWotsX144 (hwBuild144 hi x) = x := by rw [hWotsX144_hwBuild144, Nat.mod_eq_of_lt hlt144]
    have hdiv : x / N_HTX l = c + htCarryT l * j.val := by
      rw [Nat.add_mul_div_right _ _ (nHtx_pos l), Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (hi_hwBuild144 hi x))
    · dsimp only; rw [hxEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · dsimp only; rw [hxEq, hdiv, Nat.add_mul_div_left _ _ (htCarryT_pos l), Nat.div_eq_of_lt hc, Nat.zero_add]

theorem card_decodeHWotsTarget_some (l c : Nat) (hc : c < htCarryT l) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsTarget l c a).isSome)).card =
      K_HIT_144 * N_HTX l * 2 ^ 112 := by
  rw [← Fintype.card_subtype]
  let i1 : Fintype (Fin (N_HTX l)) := inferInstance
  let i2 : Fintype (Fin K_HIT_144) := inferInstance
  let i3 : Fintype (BitVec 112) := inferInstance
  let i23 : Fintype (Fin K_HIT_144 × BitVec 112) := @instFintypeProd _ _ i2 i3
  let i123 : Fintype (Fin (N_HTX l) × Fin K_HIT_144 × BitVec 112) := @instFintypeProd _ _ i1 i23
  rw [@Fintype.card_congr _ _ _ i123 (decodeHWotsTargetEquiv l c hc),
    @Fintype.card_prod _ _ i1 i23, @Fintype.card_prod _ _ i2 i3,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bitVec,
    Nat.mul_left_comm, Nat.mul_assoc]

def carryShiftX (l d x : Nat) : Nat :=
  if x < K_HIT_144 * htCarryT l * N_HTX l then
    let n := N_HTX l; let t := htCarryT l
    x % n + (((x / n) % t + d) % t + t * ((x / n) / t)) * n
  else x

theorem carryShiftX_lt_cap {l d x : Nat} (hx : x < K_HIT_144 * htCarryT l * N_HTX l) :
    carryShiftX l d x < K_HIT_144 * htCarryT l * N_HTX l := by
  unfold carryShiftX; rw [if_pos hx]; dsimp only
  have hN := nHtx_pos l; have hT := htCarryT_pos l
  have hj : (x / N_HTX l) / htCarryT l < K_HIT_144 := by
    rw [Nat.div_lt_iff_lt_mul hT, Nat.div_lt_iff_lt_mul hN]; exact hx
  exact packed144_lt (Nat.mod_lt _ hN) (Nat.mod_lt _ hT) hj

theorem carryShiftX_lt144 {l d x : Nat} (hx : x < 2 ^ 144) : carryShiftX l d x < 2 ^ 144 := by
  by_cases hc : x < K_HIT_144 * htCarryT l * N_HTX l
  · exact lt_trans (carryShiftX_lt_cap hc) (lt_trans (wots_x144_cap l) pow144_pred_lt)
  · unfold carryShiftX; rw [if_neg hc]; exact hx

theorem carryShiftX_inv (l d x : Nat) :
    carryShiftX l (htCarryT l - d % htCarryT l) (carryShiftX l d x) = x := by
  have hN := nHtx_pos l; have hT := htCarryT_pos l
  by_cases hc : x < K_HIT_144 * htCarryT l * N_HTX l
  · have hc' : carryShiftX l d x < K_HIT_144 * htCarryT l * N_HTX l := carryShiftX_lt_cap hc
    unfold carryShiftX at hc' ⊢; rw [if_pos hc] at hc' ⊢; rw [if_pos hc']; dsimp only
    set r := x % N_HTX l; set q := x / N_HTX l; set cy := (q % htCarryT l + d) % htCarryT l
    have hrm : r < N_HTX l := Nat.mod_lt _ hN
    have hcy : cy < htCarryT l := Nat.mod_lt _ hT
    have hmod : (r + (cy + htCarryT l * (q / htCarryT l)) * N_HTX l) % N_HTX l = r := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
    have hdiv : (r + (cy + htCarryT l * (q / htCarryT l)) * N_HTX l) / N_HTX l =
        cy + htCarryT l * (q / htCarryT l) := by
      rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hrm, Nat.zero_add]
    have hcy2 : (cy + (htCarryT l - d % htCarryT l)) % htCarryT l = q % htCarryT l := by
      have hdlt : d % htCarryT l < htCarryT l := Nat.mod_lt _ hT
      rw [Nat.mod_add_mod]
      have heq : q % htCarryT l + d + (htCarryT l - d % htCarryT l) =
          q % htCarryT l + htCarryT l * (d / htCarryT l + 1) := by
        have hdm := Nat.div_add_mod d (htCarryT l)
        have : htCarryT l * (d / htCarryT l + 1) = htCarryT l * (d / htCarryT l) + htCarryT l := by ring
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_mod]
    rw [hmod, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcy, hcy2,
      Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hcy, Nat.zero_add,
      Nat.add_comm (q % htCarryT l), Nat.div_add_mod q (htCarryT l),
      Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  · unfold carryShiftX; rw [if_neg hc, if_neg hc]

def carryShiftFn (l d : Nat) (y : BitVec 256) : BitVec 256 :=
  hwBuild144 (y.extractLsb' 144 112) (carryShiftX l d (hWotsX144 y))

private theorem carryShiftFn_inv (l d : Nat) (y : BitVec 256) :
    carryShiftFn l (htCarryT l - d % htCarryT l) (carryShiftFn l d y) = y := by
  unfold carryShiftFn
  rw [hi_hwBuild144, hWotsX144_hwBuild144,
    Nat.mod_eq_of_lt (carryShiftX_lt144 (hWotsX144_lt y)),
    carryShiftX_inv, hwBuild144_eta]

def carryShift (l c : Nat) : BitVec 256 ≃ BitVec 256 where
  toFun := carryShiftFn l c
  invFun := carryShiftFn l (htCarryT l - c % htCarryT l)
  left_inv := carryShiftFn_inv l c
  right_inv y := by
    have hT := htCarryT_pos l
    have h1 := carryShiftFn_inv l (htCarryT l - c % htCarryT l) y
    have hsub : htCarryT l - (htCarryT l - c % htCarryT l) % htCarryT l =
        if c % htCarryT l = 0 then htCarryT l else c % htCarryT l := by
      have hclt : c % htCarryT l < htCarryT l := Nat.mod_lt _ hT
      by_cases h0 : c % htCarryT l = 0
      · simp [h0]
      · rw [if_neg h0, Nat.mod_eq_of_lt (by omega)]; omega
    have hfnEq : ∀ d1 d2 : Nat, d1 % htCarryT l = d2 % htCarryT l →
        carryShiftFn l d1 = carryShiftFn l d2 := by
      intro d1 d2 heq; funext z; unfold carryShiftFn carryShiftX
      by_cases hc : hWotsX144 z < K_HIT_144 * htCarryT l * N_HTX l
      · simp only [if_pos hc]
        have hm : ((hWotsX144 z / N_HTX l) % htCarryT l + d1) % htCarryT l =
            ((hWotsX144 z / N_HTX l) % htCarryT l + d2) % htCarryT l := by
          rw [Nat.add_mod, heq, ← Nat.add_mod]
        rw [hm]
      · simp only [if_neg hc]
    have hm2 : (htCarryT l - (htCarryT l - c % htCarryT l) % htCarryT l) % htCarryT l = c % htCarryT l := by
      rw [hsub]; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_mod _ _
    rwa [hfnEq _ c hm2] at h1

theorem carryShift_decodeHWotsTarget {l c : Nat} (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c (carryShift l c y) = decodeHWotsTarget l 0 y := by
  have hN := nHtx_pos l; have hT := htCarryT_pos l
  change decodeHWotsTarget l c (carryShiftFn l c y) = decodeHWotsTarget l 0 y
  unfold decodeHWotsTarget decodeHWotsCarry carryShiftFn; dsimp only
  rw [hWotsX144_hwBuild144, Nat.mod_eq_of_lt (carryShiftX_lt144 (hWotsX144_lt y))]
  by_cases hlt : hWotsX144 y < K_HIT_144 * htCarryT l * N_HTX l
  · have hlt' := carryShiftX_lt_cap (d := c) hlt
    rw [if_pos hlt', if_pos hlt]
    unfold carryShiftX; rw [if_pos hlt]; dsimp only
    set r := hWotsX144 y % N_HTX l; set q := hWotsX144 y / N_HTX l
    have hrm : r < N_HTX l := Nat.mod_lt _ hN
    have hcy : (q % htCarryT l + c) % htCarryT l < htCarryT l := Nat.mod_lt _ hT
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm,
      Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hrm, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcy]
    have hiff : (q % htCarryT l + c) % htCarryT l = c ↔ q % htCarryT l = 0 := by
      have hqlt : q % htCarryT l < htCarryT l := Nat.mod_lt _ hT
      constructor
      · intro h
        by_cases hsum : q % htCarryT l + c < htCarryT l
        · rw [Nat.mod_eq_of_lt hsum] at h; omega
        · rw [show q % htCarryT l + c = (q % htCarryT l + c - htCarryT l) + htCarryT l by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
      · intro h0; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hc]
    by_cases h0 : q % htCarryT l = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (hiff.mp h)), if_neg h0]
  · have hlt' : ¬ carryShiftX l c (hWotsX144 y) < K_HIT_144 * htCarryT l * N_HTX l := by
      unfold carryShiftX; rw [if_neg hlt]; exact hlt
    rw [if_neg hlt', if_neg hlt]

end ShrincsGolfCandidate.M167_2832.WotsCode
