import ShrincsGolfCandidate.Bgs4.Codebook

/-!
# Carry1 · dense ranking of the leader's accepted WOTS+C codewords

Derived from the unranking definitions of the earlier accepted contest entry (the organizer's repository,
Apache License 2.0: `submission/ShrincsGolfCandidate/Bgs4/Codebook.lean` of that entry, its
"Meet-in-the-Middle 64-bit WOTS+C Unranking" section and the count transfer it relies on),
re-instantiated for the 2,883-byte leader.

The definitions keep the earlier entry's names and recursion (`dp1H`, `unrankHalf0Find`, `unrankHalf0`,
`dp0Seg`, `rankHalf0`, `unrankHalf1`, `rankHalf1`, `mitmCnt0`, `mitmCnt1`, `mitmCnt`, `mitmPref`,
`mitmFindSA`, `unrankMitm`, `rankMitm`, `unrankWots`, `rankWots`), parameterized by `(w, b, H, V)` exactly as
there, and are instantiated with the leader's layer parameters `(htW l, htW l - 2, htL l / 2, htV l)`:
`(65, 63, 10, 521)` on layers 0 and 1, `(43, 41, 11, 402)` on layers 2 and 3. The counting table is the
leader's own `Codebook.dpCnt` (the same definition as the earlier entry's). The total of the
meet-in-the-middle counts is tied to the leader's constant `N_HTX l` through the leader's count lemma
`Codebook.card_validWotsX` and a structural transfer (`mitmPref_total`); no table is evaluated by the kernel.

The valid words are exactly the leader's (`Codebook.wotsValidX`): only the map from a rank to a word is new.
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook
open scoped BigOperators

/-! ### Half length of a layer -/

/-- Half the chain count of layer `l` (`10` on layers 0 and 1, `11` on layers 2 and 3). -/
def htHalfL (l : Nat) : Nat := htL l / 2

theorem htL_eq_two_mul_half (l : Nat) : htL l = 2 * htHalfL l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htL, htHalfL]

theorem htHalfL_pos (l : Nat) : 0 < htHalfL l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htHalfL, htL]

/-! ### Count transfer (the leader's own lemmas, private there) -/

private theorem wotsSum_eq_prefix (L : Nat) (hL : L ≤ 24) (v : WotsDigits)
    (hzero : ∀ i : Fin 24, L ≤ i.val → (v i).val = 0) :
    wotsSum v = ∑ i : Fin L, (v ⟨i.val, by omega⟩).val := by
  unfold wotsSum
  have h1 : (∑ i : Fin 24, (v i).val) = ∑ i ∈ Finset.range 24, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) 24]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, i.isLt]
  have h2 : (∑ i : Fin L, (v ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range L, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) L]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, show i.val < 24 by omega]
  rw [h1, h2]
  have h24 : 24 = L + (24 - L) := by omega
  conv_lhs => rw [h24, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (24 - L), wotsNat v (L + x)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx' : L + x < 24 := by have := Finset.mem_range.mp hx; omega
    simp only [wotsNat, hx', ↓reduceDIte]
    exact hzero ⟨L + x, hx'⟩ (Nat.le_add_right L x)
  omega

private theorem step1Count_eq_prefix (l : Nat) (v : WotsDigits) :
    wotsStep1Count l v = ∑ i : Fin (htL l),
      if (v ⟨i.val, lt_of_lt_of_le i.isLt (htL_le_24 l)⟩).val = htW l - 2 then 1 else 0 := by
  have hL := htL_le_24 l
  let g : Nat → Nat := fun i => if h : i < 24 then (if (v ⟨i, h⟩).val = htW l - 2 then 1 else 0) else 0
  have h1 : wotsStep1Count l v = ∑ i ∈ Finset.range 24, if i < htL l then g i else 0 := by
    unfold wotsStep1Count
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < htL l then g i else 0) 24]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i.val < htL l
    · simp [g, hi, i.isLt]
    · simp [g, hi]
  have h2 : (∑ i : Fin (htL l), if (v ⟨i.val, lt_of_lt_of_le i.isLt hL⟩).val = htW l - 2 then 1 else 0) =
      ∑ i ∈ Finset.range (htL l), g i := by
    rw [← Fin.sum_univ_eq_sum_range g (htL l)]
    apply Finset.sum_congr rfl; intro i _; simp [g, show i.val < 24 by omega]
  rw [h1, h2]
  have h24 : 24 = htL l + (24 - htL l) := by omega
  conv_lhs => rw [h24, Finset.sum_range_add]
  have hhead : (∑ x ∈ Finset.range (htL l), if x < htL l then g x else 0) =
      ∑ x ∈ Finset.range (htL l), g x := by
    apply Finset.sum_congr rfl; intro x hx; rw [if_pos (Finset.mem_range.mp hx)]
  have htail : (∑ x ∈ Finset.range (24 - htL l), if htL l + x < htL l then g (htL l + x) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _; rw [if_neg (by omega)]
  rw [hhead, htail, Nat.add_zero]

set_option maxRecDepth 2000 in
/-- Generic transfer from `Fin 24 → Fin 80` (zero tail `i ≥ L`) to `Fin L → Fin w` for any predicate. -/
private theorem card_valid_transfer (L w : Nat) (hL : L ≤ 24) (hw : 0 < w) (hw80 : w ≤ 80)
    (P : (Fin L → Fin w) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun v : WotsDigits =>
      (∀ i : Fin 24, (v i).val < w) ∧ (∀ i : Fin 24, L ≤ i.val → (v i).val = 0) ∧
        P (fun i : Fin L => ⟨(v ⟨i.val, by omega⟩).val % w, Nat.mod_lt _ hw⟩))).card =
      (Finset.univ.filter P).card := by
  apply Finset.card_bij
    (fun (v : WotsDigits) _ => fun i : Fin L =>
      (⟨(v ⟨i.val, by omega⟩).val % w, Nat.mod_lt _ hw⟩ : Fin w))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2.2
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    funext i
    by_cases hi : i.val < L
    · have hci := congrArg Fin.val (congrFun heq ⟨i.val, hi⟩)
      simp only at hci
      rw [Nat.mod_eq_of_lt (hv1.1 i), Nat.mod_eq_of_lt (hv2.1 i)] at hci
      exact Fin.ext hci
    · exact Fin.ext ((hv1.2.1 i (by omega)).trans (hv2.2.1 i (by omega)).symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let v : WotsDigits := fun i =>
      if h : i.val < L then ⟨(u ⟨i.val, h⟩).val, lt_of_lt_of_le (u ⟨i.val, h⟩).isLt hw80⟩
      else ⟨0, by decide⟩
    have hvzero : ∀ i : Fin 24, L ≤ i.val → (v i).val = 0 := by
      intro i hi; simp only [v, show ¬ (i.val < L) by omega, ↓reduceDIte]
    have hres : (fun i : Fin L => (⟨(v ⟨i.val, by omega⟩).val % w, Nat.mod_lt _ hw⟩ : Fin w)) = u := by
      funext j; apply Fin.ext; simp [v, j.isLt, Nat.mod_eq_of_lt (u j).isLt]
    refine ⟨v, ?_, hres⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => ?_, hvzero, by rw [hres]; exact hu⟩
    simp only [v]; split_ifs with h
    · exact (u ⟨i.val, h⟩).isLt
    · exact hw

private theorem card_sum_cnt_le_one (L w V b : Nat) :
    (Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u ≤ 1)).card =
      dpCnt w b L 0 V + dpCnt w b L 1 V := by
  rw [← card_fin_sum_cnt_eq w b L 0 V, ← card_fin_sum_cnt_eq w b L 1 V]
  have hsplit : Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u ≤ 1) =
      Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u = 0) ∪
        Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u = 1) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  rw [hsplit, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro u _ h1 h2; omega

private theorem card_validWotsX_gen (l : Nat) : (Finset.univ.filter (wotsValidX l)).card =
    dpCnt (htW l) (htW l - 2) (htL l) 0 (htV l) + dpCnt (htW l) (htW l - 2) (htL l) 1 (htV l) := by
  have hL := htL_le_24 l
  have hw := htW_pos l
  have hw80 := htW_le_80 l
  have htr := card_valid_transfer (htL l) (htW l) hL hw hw80
    (fun u => ∑ i : Fin (htL l), (u i).val = htV l ∧ cntEq (htW l - 2) u ≤ 1)
  rw [card_sum_cnt_le_one] at htr
  have hcongr : Finset.univ.filter (wotsValidX l) = Finset.univ.filter (fun v : WotsDigits =>
      (∀ i : Fin 24, (v i).val < htW l) ∧ (∀ i : Fin 24, htL l ≤ i.val → (v i).val = 0) ∧
        (fun u : Fin (htL l) → Fin (htW l) => ∑ i : Fin (htL l), (u i).val = htV l ∧
          cntEq (htW l - 2) u ≤ 1)
          (fun i : Fin (htL l) => ⟨(v ⟨i.val, by omega⟩).val % htW l, Nat.mod_lt _ hw⟩)) := by
    apply Finset.filter_congr
    intro v _
    simp only [wotsValidX, wotsValid]
    constructor
    · rintro ⟨⟨hlt, hz, hs⟩, hc⟩
      refine ⟨hlt, hz, ?_, ?_⟩
      · rw [← hs, wotsSum_eq_prefix (htL l) hL v hz]
        apply Finset.sum_congr rfl; intro i _
        exact Nat.mod_eq_of_lt (hlt _)
      · rw [step1Count_eq_prefix] at hc
        unfold cntEq
        refine le_trans (le_of_eq ?_) hc
        apply Finset.sum_congr rfl; intro i _
        simp only [Nat.mod_eq_of_lt (hlt _)]
    · rintro ⟨hlt, hz, hs, hc⟩
      refine ⟨⟨hlt, hz, ?_⟩, ?_⟩
      · rw [wotsSum_eq_prefix (htL l) hL v hz, ← hs]
        apply Finset.sum_congr rfl; intro i _
        exact (Nat.mod_eq_of_lt (hlt _)).symm
      · rw [step1Count_eq_prefix]
        unfold cntEq at hc
        refine le_trans (le_of_eq ?_) hc
        apply Finset.sum_congr rfl; intro i _
        simp only [Nat.mod_eq_of_lt (hlt _)]
  rw [hcongr, htr]

/-! ### Meet-in-the-Middle WOTS+C Unranking (`dp1[i][s] = i * dp0[i-1][s-b]`) -/

/-- Exact combinatorial identity: `dp1[k][s] = k * dp0[k-1][s-b]`. -/
def dp1H (w b H s : Nat) : Nat :=
  if 0 < H ∧ b ≤ s then H * dpCnt w b (H - 1) 0 (s - b) else 0

theorem dpCnt_one_eq (w b : Nat) (hb : b < w) : ∀ k s, dpCnt w b k 1 s = dp1H w b k s := by
  intro k
  induction k with
  | zero => intro s; simp [dpCnt, dp1H]
  | succ k ih =>
    intro s
    simp only [dpCnt, dp1H, Nat.succ_pos, true_and, Nat.add_sub_cancel]
    have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
    rw [← Finset.add_sum_erase _ _ hmem]
    have hbTerm : (if b ≤ s then (if b = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k (1 - 1) (s - b))
        else dpCnt w b k 1 (s - b)) else 0) = if b ≤ s then dpCnt w b k 0 (s - b) else 0 := by
      simp
    rw [hbTerm]
    have hrest : ∑ d ∈ (Finset.range w).erase b,
        (if d ≤ s then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k (1 - 1) (s - d))
          else dpCnt w b k 1 (s - d)) else 0) =
        if b ≤ s then k * dpCnt w b k 0 (s - b) else 0 := by
      by_cases hk : k = 0
      · subst hk
        simp only [zero_mul, ite_self]
        apply Finset.sum_eq_zero
        intro d hd
        have hne : d ≠ b := Finset.ne_of_mem_erase hd
        simp [hne, dpCnt]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        have hstep : ∀ d ∈ (Finset.range w).erase b,
            (if d ≤ s then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k (1 - 1) (s - d))
              else dpCnt w b k 1 (s - d)) else 0) =
            if b ≤ s then k * (if d ≤ s - b then (if d = b then 0 else dpCnt w b (k - 1) 0 (s - b - d)) else 0) else 0 := by
          intro d hd
          have hne : d ≠ b := Finset.ne_of_mem_erase hd
          rw [if_neg hne, ih (s - d), dp1H]
          by_cases hbs : b ≤ s
          · rw [if_pos hbs, if_neg hne]
            by_cases hdsb : d ≤ s - b
            · have hds : d ≤ s := by omega
              have hbsd : b ≤ s - d := by omega
              rw [if_pos hds, if_pos ⟨hkpos, hbsd⟩, if_pos hdsb, show s - d - b = s - b - d by omega]
            · rw [if_neg hdsb, mul_zero]
              by_cases hds : d ≤ s
              · rw [if_pos hds, if_neg (by omega)]
              · rw [if_neg hds]
          · rw [if_neg hbs]
            by_cases hds : d ≤ s
            · rw [if_pos hds, if_neg (by omega)]
            · rw [if_neg hds]
        rw [Finset.sum_congr rfl hstep]
        by_cases hbs : b ≤ s
        · simp only [hbs, ↓reduceIte, ← Finset.mul_sum]
          congr 1
          have hkm1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hkm1, dpCnt]
          rw [← Finset.add_sum_erase _ _ hmem]
          simp
        · simp [hbs]
    rw [hrest]
    by_cases hbs : b ≤ s
    · simp only [hbs, ↓reduceIte]; ring
    · simp [hbs]

/-- Scan `d = 0..w-1` skipping `b`, subtracting `dp0[k][s - d]` until `r < dp0[k][s - d]`. -/
def unrankHalf0Find (w b k s r d : Nat) : Nat × Nat :=
  if d < w then
    if d = b then unrankHalf0Find w b k s r (d + 1)
    else if d ≤ s then
      let c := dpCnt w b k 0 (s - d)
      if r < c then (d, r)
      else unrankHalf0Find w b k s (r - c) (d + 1)
    else (0, 0)
  else (0, 0)
termination_by w - d

/-- Lexicographic unranker for a half-tuple of length `k`, sum `s`, zero entries `= b`. -/
def unrankHalf0 (w b : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, s, r =>
      let res := unrankHalf0Find w b k s r 0
      res.1 :: unrankHalf0 w b k (s - res.1) res.2

/-- Partial sum of `dp0[k][s - d']` over `d' ∈ [lo, hi)` skipping `b`. -/
def dp0Seg (w b k s lo hi : Nat) : Nat :=
  ∑ d ∈ Finset.Ico lo hi, if d = b then 0 else if d ≤ s then dpCnt w b k 0 (s - d) else 0

private theorem dp0Seg_full (w b k s : Nat) : dp0Seg w b k s 0 w = dpCnt w b (k + 1) 0 s := by
  unfold dp0Seg
  rw [Nat.Ico_zero_eq_range, dpCnt]
  apply Finset.sum_congr rfl; intro d _
  by_cases hdb : d = b <;> by_cases hds : d ≤ s <;> simp [hdb, hds]

private theorem dp0Seg_succ (w b k s lo hi : Nat) (h : lo < hi) :
    dp0Seg w b k s lo hi =
      (if lo = b then 0 else if lo ≤ s then dpCnt w b k 0 (s - lo) else 0) +
        dp0Seg w b k s (lo + 1) hi := by
  unfold dp0Seg
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

private theorem dp0Seg_split (w b k s lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dp0Seg w b k s lo hi = dp0Seg w b k s lo mid + dp0Seg w b k s mid hi := by
  unfold dp0Seg
  exact (Finset.sum_Ico_consecutive _ h1 h2).symm

private theorem dp0Seg_zero_above (w b k s lo hi : Nat) (h : s < lo) :
    dp0Seg w b k s lo hi = 0 := by
  unfold dp0Seg
  apply Finset.sum_eq_zero; intro d hd
  have hlo : lo ≤ d := (Finset.mem_Ico.mp hd).1
  simp [show ¬ d ≤ s by omega]

private theorem unrankHalf0Find_spec (w b k s : Nat) :
    ∀ d r, d ≤ w → r < dp0Seg w b k s d w →
      let res := unrankHalf0Find w b k s r d
      d ≤ res.1 ∧ res.1 < w ∧ res.1 ≠ b ∧ res.1 ≤ s ∧
        res.2 < dpCnt w b k 0 (s - res.1) ∧
        dp0Seg w b k s d res.1 + res.2 = r := by
  intro d
  induction hrem : w - d generalizing d with
  | zero =>
    intro r hdw hr
    have hEq : d = w := by omega
    subst hEq; unfold dp0Seg at hr; simp at hr
  | succ m ih =>
    intro r hdw hr
    have hlt : d < w := by omega
    rw [unrankHalf0Find, if_pos hlt]
    rw [dp0Seg_succ w b k s d w hlt] at hr
    by_cases hdb : d = b
    · rw [if_pos hdb]
      rw [if_pos hdb, Nat.zero_add] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (d + 1) (by omega) r (by omega) hr
      refine ⟨by omega, h2, h3, h4, h5, ?_⟩
      rw [dp0Seg_succ w b k s d _ (by omega), if_pos hdb, Nat.zero_add, h6]
    · rw [if_neg hdb]
      rw [if_neg hdb] at hr
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        rw [if_pos hds] at hr
        by_cases hrc : r < dpCnt w b k 0 (s - d)
        · rw [if_pos hrc]
          refine ⟨le_rfl, hlt, hdb, hds, hrc, ?_⟩
          simp [dp0Seg]
        · rw [if_neg hrc]
          have hr' : r - dpCnt w b k 0 (s - d) < dp0Seg w b k s (d + 1) w := by omega
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (d + 1) (by omega) _ (by omega) hr'
          refine ⟨by omega, h2, h3, h4, h5, ?_⟩
          rw [dp0Seg_succ w b k s d _ (by omega), if_neg hdb, if_pos hds]
          omega
      · exfalso
        rw [if_neg hds, Nat.zero_add, dp0Seg_zero_above w b k s (d + 1) w (by omega)] at hr
        omega

/-- Lexicographic rank of a `b`-free half-tuple. -/
def rankHalf0 (w b : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => dp0Seg w b rest.length (d + rest.sum) 0 d + rankHalf0 w b rest

theorem unrankHalf0_spec (w b : Nat) : ∀ k s r, r < dpCnt w b k 0 s →
    let u := unrankHalf0 w b k s r
    u.length = k ∧ u.sum = s ∧ (∀ x ∈ u, x < w ∧ x ≠ b) ∧ rankHalf0 w b u = r := by
  intro k
  induction k with
  | zero =>
    intro s r hr
    unfold dpCnt at hr
    by_cases hs : s = 0
    · subst hs; simp only [and_self, ↓reduceIte] at hr
      simp [unrankHalf0, rankHalf0]; omega
    · simp [hs] at hr
  | succ k ih =>
    intro s r hr
    have hr' : r < dp0Seg w b k s 0 w := by rw [dp0Seg_full]; exact hr
    obtain ⟨_, hdw, hdb, hds, hr2, hseg⟩ := unrankHalf0Find_spec w b k s 0 r (Nat.zero_le _) hr'
    set res := unrankHalf0Find w b k s r 0
    obtain ⟨hlen, hsum, hmem, hrk⟩ := ih (s - res.1) res.2 hr2
    change (res.1 :: unrankHalf0 w b k (s - res.1) res.2).length = k + 1 ∧
      (res.1 :: unrankHalf0 w b k (s - res.1) res.2).sum = s ∧
      (∀ x ∈ res.1 :: unrankHalf0 w b k (s - res.1) res.2, x < w ∧ x ≠ b) ∧
      rankHalf0 w b (res.1 :: unrankHalf0 w b k (s - res.1) res.2) = r
    refine ⟨by simp [hlen], by simp [hsum]; omega, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hdw, hdb⟩
      · exact hmem x hx
    · simp only [rankHalf0, hlen, hsum, show res.1 + (s - res.1) = s by omega, hrk]
      exact hseg

/-- Unrank a half-tuple of length `H`, sum `s`, with exactly one entry `= b`:
    `pos = r / dp0[H-1][s-b]`, `r0 = r % dp0[H-1][s-b]`, insert `b` at index `pos`. -/
def unrankHalf1 (w b H s r : Nat) : List Nat :=
  let denom := dpCnt w b (H - 1) 0 (s - b)
  let pos := r / denom
  let r0 := r % denom
  let rest := unrankHalf0 w b (H - 1) (s - b) r0
  rest.take pos ++ b :: rest.drop pos

/-- First index of `b` in `u`. -/
def firstIdxOf (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = b then 0 else 1 + firstIdxOf b xs

private theorem firstIdxOf_insert {b : Nat} {pos : Nat} {rest : List Nat}
    (hpos : pos ≤ rest.length) (hno : ∀ x ∈ rest, x ≠ b) :
    firstIdxOf b (rest.take pos ++ b :: rest.drop pos) = pos := by
  induction rest generalizing pos with
  | nil =>
    simp at hpos; subst hpos; simp [firstIdxOf]
  | cons y ys ih =>
    cases pos with
    | zero => simp [firstIdxOf]
    | succ p =>
      have hy : y ≠ b := hno y (List.mem_cons_self ..)
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, firstIdxOf, if_neg hy]
      rw [ih (by simpa using hpos) (fun x hx => hno x (List.mem_cons_of_mem _ hx))]
      omega

private theorem count_eq_zero_of_ne {b : Nat} {xs : List Nat} (h : ∀ x ∈ xs, x ≠ b) :
    xs.count b = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.count_cons, beq_eq_false_iff_ne.mpr (h y (List.mem_cons_self ..)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem remove_insert_eq {b : Nat} {pos : Nat} {rest : List Nat} (hpos : pos ≤ rest.length) :
    let u := rest.take pos ++ b :: rest.drop pos
    u.take pos ++ u.drop (pos + 1) = rest := by
  have hl : (rest.take pos).length = pos := by simp [List.length_take]; omega
  dsimp only
  rw [List.take_left' hl, List.drop_append, hl, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show pos + 1 - pos = 1 by omega]
  exact List.take_append_drop pos rest

/-- Rank of a half-tuple with exactly one entry `= b`. -/
def rankHalf1 (w b : Nat) (u : List Nat) : Nat :=
  let pos := firstIdxOf b u
  let rest := u.take pos ++ u.drop (pos + 1)
  pos * dpCnt w b (u.length - 1) 0 (u.sum - b) + rankHalf0 w b rest

theorem unrankHalf1_spec (w b H s r : Nat) (hb : b < w) (hr : r < dp1H w b H s) :
    let u := unrankHalf1 w b H s r
    u.length = H ∧ u.sum = s ∧ (∀ x ∈ u, x < w) ∧ u.count b = 1 ∧ rankHalf1 w b u = r := by
  unfold dp1H at hr
  by_cases hHs : 0 < H ∧ b ≤ s
  · rw [if_pos hHs] at hr
    set denom := dpCnt w b (H - 1) 0 (s - b)
    have hdenom : 0 < denom := by
      by_contra h0; push Not at h0
      have : denom = 0 := by omega
      rw [this, mul_zero] at hr; omega
    have hpos_lt : r / denom < H := (Nat.div_lt_iff_lt_mul hdenom).mpr hr
    have hr0_lt : r % denom < denom := Nat.mod_lt r hdenom
    obtain ⟨hlen, hsum, hmem, hrk⟩ := unrankHalf0_spec w b (H - 1) (s - b) (r % denom) hr0_lt
    set rest := unrankHalf0 w b (H - 1) (s - b) (r % denom)
    set pos := r / denom
    have hpos_le : pos ≤ rest.length := by omega
    have hlenU : (rest.take pos ++ b :: rest.drop pos).length = H := by
      simp [List.length_take, List.length_drop]; omega
    have hsumU : (rest.take pos ++ b :: rest.drop pos).sum = s := by
      have hsp := congrArg List.sum (List.take_append_drop pos rest)
      rw [List.sum_append] at hsp
      simp only [List.sum_append, List.sum_cons]
      omega
    have hmemU : ∀ x ∈ rest.take pos ++ b :: rest.drop pos, x < w := by
      intro x hx
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact (hmem x (List.mem_of_mem_take hx)).1
      · exact hb
      · exact (hmem x (List.mem_of_mem_drop hx)).1
    have hcntU : (rest.take pos ++ b :: rest.drop pos).count b = 1 := by
      rw [List.count_append, List.count_cons, beq_self_eq_true,
        count_eq_zero_of_ne (fun x hx => (hmem x (List.mem_of_mem_take hx)).2),
        count_eq_zero_of_ne (fun x hx => (hmem x (List.mem_of_mem_drop hx)).2)]; decide
    have hfi : firstIdxOf b (rest.take pos ++ b :: rest.drop pos) = pos :=
      firstIdxOf_insert hpos_le (fun x hx => (hmem x hx).2)
    have hrm : (rest.take pos ++ b :: rest.drop pos).take pos ++
        (rest.take pos ++ b :: rest.drop pos).drop (pos + 1) = rest := remove_insert_eq hpos_le
    refine ⟨hlenU, hsumU, hmemU, hcntU, ?_⟩
    unfold unrankHalf1 rankHalf1
    dsimp only
    rw [hfi, hrm, hlenU, hsumU, hrk, Nat.mul_comm]
    exact Nat.div_add_mod r denom
  · rw [if_neg hHs] at hr; omega

/-- Meet-in-the-Middle split-sum counts (`sA + sB = V`, `(cA, cB) ∈ {(0,0), (0,1), (1,0)}`). -/
def mitmCnt0 (w b H V sA : Nat) : Nat :=
  let sB := V - sA
  dpCnt w b H 0 sA * (dpCnt w b H 0 sB + dp1H w b H sB)

def mitmCnt1 (w b H V sA : Nat) : Nat :=
  let sB := V - sA
  dp1H w b H sA * dpCnt w b H 0 sB

def mitmCnt (w b H V sA : Nat) : Nat :=
  mitmCnt0 w b H V sA + mitmCnt1 w b H V sA

def mitmPref (w b H V : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mitmPref w b H V n + mitmCnt w b H V n

private theorem mitmPref_eq_sum (w b H V : Nat) : ∀ n,
    mitmPref w b H V n = ∑ i ∈ Finset.range n, mitmCnt w b H V i := by
  intro n; induction n with
  | zero => simp [mitmPref]
  | succ n ih => rw [mitmPref, Finset.sum_range_succ, ih]

private theorem dpCnt_add_zero (w b k1 : Nat) : ∀ k2 s,
    dpCnt w b (k1 + k2) 0 s = ∑ sA ∈ Finset.range (s + 1), dpCnt w b k1 0 sA * dpCnt w b k2 0 (s - sA) := by
  intro k2
  induction k2 with
  | zero =>
    intro s
    rw [Nat.add_zero, Finset.sum_eq_single s]
    · simp [dpCnt]
    · intro x hx hne; simp [dpCnt, show s - x ≠ 0 by have := Finset.mem_range.mp hx; omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  | succ k2 ih =>
    intro s
    rw [← Nat.add_assoc, dpCnt]
    have h1 : ∀ d ∈ Finset.range w,
        (if d ≤ s then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b (k1 + k2) (0 - 1) (s - d))
          else dpCnt w b (k1 + k2) 0 (s - d)) else 0) =
        ∑ sA ∈ Finset.range (s + 1), dpCnt w b k1 0 sA *
          (if d ≤ s - sA then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b k2 (0 - 1) (s - sA - d))
            else dpCnt w b k2 0 (s - sA - d)) else 0) := by
      intro d _
      simp only [↓reduceIte]
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        by_cases hdb : d = b
        · simp [hdb]
        · rw [if_neg hdb, ih (s - d)]
          conv_rhs => rw [show s + 1 = (s - d + 1) + d by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range d, dpCnt w b k1 0 (s - d + 1 + x) *
              (if d ≤ s - (s - d + 1 + x) then (if d = b then 0 else dpCnt w b k2 0 (s - (s - d + 1 + x) - d)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hxd : x < d := Finset.mem_range.mp hx
            rw [if_neg (by omega), mul_zero]
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have hsAle : sA ≤ s - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), if_neg hdb, show s - sA - d = s - d - sA by omega]
      · rw [if_neg hds]
        symm; apply Finset.sum_eq_zero; intro sA _
        rw [if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sA _
    rw [← Finset.mul_sum]; rfl

private theorem dpCnt_add_one (w b k1 : Nat) : ∀ k2 s,
    dpCnt w b (k1 + k2) 1 s =
      ∑ sA ∈ Finset.range (s + 1),
        (dpCnt w b k1 0 sA * dpCnt w b k2 1 (s - sA) + dpCnt w b k1 1 sA * dpCnt w b k2 0 (s - sA)) := by
  intro k2
  induction k2 with
  | zero =>
    intro s
    rw [Nat.add_zero, Finset.sum_eq_single s]
    · simp [dpCnt]
    · intro x hx hne; simp [dpCnt, show s - x ≠ 0 by have := Finset.mem_range.mp hx; omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  | succ k2 ih =>
    intro s
    rw [← Nat.add_assoc, dpCnt]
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
      intro d _
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        by_cases hdb : d = b
        · simp only [hdb, ↓reduceIte, dpCnt_add_zero]
          conv_rhs => rw [show s + 1 = (s - b + 1) + b by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range b,
              (dpCnt w b k1 0 (s - b + 1 + x) * (if b ≤ s - (s - b + 1 + x) then dpCnt w b k2 0 (s - (s - b + 1 + x) - b) else 0) +
               dpCnt w b k1 1 (s - b + 1 + x) * (if b ≤ s - (s - b + 1 + x) then 0 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hxb : x < b := Finset.mem_range.mp hx
            rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have hsAle : sA ≤ s - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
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
            have hxd : x < d := Finset.mem_range.mp hx
            rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have hsAle : sA ≤ s - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), if_neg hdb, if_pos (by omega), if_neg hdb, show s - sA - d = s - d - sA by omega]
      · rw [if_neg hds]
        symm; apply Finset.sum_eq_zero; intro sA _
        rw [if_neg (by omega), if_neg (by omega)]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sA _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl

theorem mitmPref_eq_dpCnt (w b H V : Nat) (hb : b < w) :
    mitmPref w b H V (V + 1) = dpCnt w b (2 * H) 0 V + dpCnt w b (2 * H) 1 V := by
  rw [mitmPref_eq_sum, show 2 * H = H + H by omega, dpCnt_add_zero, dpCnt_add_one, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro sA _
  unfold mitmCnt mitmCnt0 mitmCnt1; dsimp only
  rw [← dpCnt_one_eq w b hb H sA, ← dpCnt_one_eq w b hb H (V - sA)]
  ring

theorem mitmPref_total (l : Nat) :
    mitmPref (htW l) (htW l - 2) (htHalfL l) (htV l) (htV l + 1) = N_HTX l := by
  rw [mitmPref_eq_dpCnt _ _ _ _ (by have := htW_ge_2 l; omega), ← htL_eq_two_mul_half,
    ← card_validWotsX_gen, card_validWotsX]

/-- Find unique `sA ≤ V` with `mitmPref sA ≤ r < mitmPref (sA + 1)`, returning `(sA, r - mitmPref sA)`. -/
def mitmFindSA (w b H V r sA : Nat) : Nat × Nat :=
  if sA ≤ V then
    let c := mitmCnt w b H V sA
    if r < c then (sA, r)
    else mitmFindSA w b H V (r - c) (sA + 1)
  else (0, 0)
termination_by V + 1 - sA

private theorem mitmFindSA_spec (w b H V : Nat) :
    ∀ sA r, sA ≤ V + 1 → mitmPref w b H V sA + r < mitmPref w b H V (V + 1) →
      let res := mitmFindSA w b H V r sA
      sA ≤ res.1 ∧ res.1 ≤ V ∧ res.2 < mitmCnt w b H V res.1 ∧
        mitmPref w b H V res.1 + res.2 = mitmPref w b H V sA + r := by
  intro sA
  induction hrem : V + 1 - sA generalizing sA with
  | zero =>
    intro r hsA hr; have : sA = V + 1 := by omega
    subst this; omega
  | succ m ih =>
    intro r hsA hr
    have hle : sA ≤ V := by omega
    rw [mitmFindSA, if_pos hle]
    by_cases hrc : r < mitmCnt w b H V sA
    · rw [if_pos hrc]; exact ⟨le_rfl, hle, hrc, rfl⟩
    · rw [if_neg hrc]
      have hpr : mitmPref w b H V (sA + 1) + (r - mitmCnt w b H V sA) = mitmPref w b H V sA + r := by
        rw [mitmPref]; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (sA + 1) (by omega) (r - mitmCnt w b H V sA) (by omega) (by omega)
      exact ⟨by omega, h2, h3, by omega⟩

/-- Meet-in-the-Middle WOTS+C unranker matching the RV64IM contract bit-for-bit. -/
def unrankMitm (w b H V r : Nat) : List Nat :=
  let (sA, rem) := mitmFindSA w b H V r 0
  let sB := V - sA
  let dA0 := dpCnt w b H 0 sA
  let dB0 := dpCnt w b H 0 sB
  let sumB := dB0 + dp1H w b H sB
  let cnt0 := dA0 * sumB
  if rem < cnt0 then
    let q := rem / sumB
    let rB := rem % sumB
    let uA := unrankHalf0 w b H sA q
    let uB := if rB < dB0 then unrankHalf0 w b H sB rB else unrankHalf1 w b H sB (rB - dB0)
    uA ++ uB
  else
    let rem1 := rem - cnt0
    let q := rem1 / dB0
    let rB := rem1 % dB0
    let uA := unrankHalf1 w b H sA q
    let uB := unrankHalf0 w b H sB rB
    uA ++ uB

/-- Inverse Meet-in-the-Middle ranker. -/
def rankMitm (w b H V : Nat) (u : List Nat) : Nat :=
  let uA := u.take H
  let uB := u.drop H
  let sA := uA.sum
  let sB := V - sA
  let dA0 := dpCnt w b H 0 sA
  let dB0 := dpCnt w b H 0 sB
  let sumB := dB0 + dp1H w b H sB
  if uA.count b = 0 then
    let rA := rankHalf0 w b uA
    let rB := if uB.count b = 0 then rankHalf0 w b uB else dB0 + rankHalf1 w b uB
    mitmPref w b H V sA + (rA * sumB + rB)
  else
    let rA := rankHalf1 w b uA
    let rB := rankHalf0 w b uB
    mitmPref w b H V sA + (dA0 * sumB + (rA * dB0 + rB))

theorem unrankMitm_spec (w b H V r : Nat) (hb : b < w) (hr : r < mitmPref w b H V (V + 1)) :
    let u := unrankMitm w b H V r
    u.length = 2 * H ∧ u.sum = V ∧ (∀ x ∈ u, x < w) ∧ u.count b ≤ 1 ∧ rankMitm w b H V u = r := by
  obtain ⟨_, hsAV, hrem, hpref⟩ := mitmFindSA_spec w b H V 0 r (Nat.zero_le _) (by simpa [mitmPref] using hr)
  set res := mitmFindSA w b H V r 0
  set sA := res.1; set rem := res.2; set sB := V - sA
  set dA0 := dpCnt w b H 0 sA; set dB0 := dpCnt w b H 0 sB
  set sumB := dB0 + dp1H w b H sB; set cnt0 := dA0 * sumB
  have hpref0 : mitmPref w b H V sA + rem = r := by simpa [mitmPref] using hpref
  unfold unrankMitm
  change let u := (if rem < cnt0 then
      unrankHalf0 w b H sA (rem / sumB) ++
        (if rem % sumB < dB0 then unrankHalf0 w b H sB (rem % sumB)
         else unrankHalf1 w b H sB (rem % sumB - dB0))
    else
      unrankHalf1 w b H sA ((rem - cnt0) / dB0) ++ unrankHalf0 w b H sB ((rem - cnt0) % dB0))
    u.length = 2 * H ∧ u.sum = V ∧ (∀ x ∈ u, x < w) ∧ u.count b ≤ 1 ∧ rankMitm w b H V u = r
  by_cases hlt0 : rem < cnt0
  · rw [if_pos hlt0]
    have hsumB_pos : 0 < sumB := by
      by_contra h0; push Not at h0
      have : sumB = 0 := by omega
      have : cnt0 = 0 := by simp [cnt0, this]
      omega
    have hq_lt : rem / sumB < dA0 := (Nat.div_lt_iff_lt_mul hsumB_pos).mpr hlt0
    have hrB_lt : rem % sumB < sumB := Nat.mod_lt rem hsumB_pos
    obtain ⟨hlA, hsA, hmA, hrkA⟩ := unrankHalf0_spec w b H sA (rem / sumB) hq_lt
    set uA := unrankHalf0 w b H sA (rem / sumB)
    have hcntA : uA.count b = 0 := count_eq_zero_of_ne (fun x hx => (hmA x hx).2)
    by_cases hrB0 : rem % sumB < dB0
    · rw [if_pos hrB0]
      obtain ⟨hlB, hsB, hmB, hrkB⟩ := unrankHalf0_spec w b H sB (rem % sumB) hrB0
      set uB := unrankHalf0 w b H sB (rem % sumB)
      have hcntB : uB.count b = 0 := count_eq_zero_of_ne (fun x hx => (hmB x hx).2)
      refine ⟨by simp [hlA, hlB]; omega, by simp [hsA, hsB]; omega, ?_, ?_, ?_⟩
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx; exact (hmA x hx).1; exact (hmB x hx).1
      · rw [List.count_append, hcntA, hcntB]; decide
      · unfold rankMitm; dsimp only
        rw [List.take_left' hlA, List.drop_left' hlA, hsA, hcntA, if_pos rfl, hcntB, if_pos rfl,
          hrkA, hrkB, Nat.mul_comm _ sumB, Nat.div_add_mod, hpref0]
    · rw [if_neg hrB0]
      have hrB1 : rem % sumB - dB0 < dp1H w b H sB := by omega
      obtain ⟨hlB, hsB, hmB, hcntB, hrkB⟩ := unrankHalf1_spec w b H sB (rem % sumB - dB0) hb hrB1
      set uB := unrankHalf1 w b H sB (rem % sumB - dB0)
      refine ⟨by simp [hlA, hlB]; omega, by simp [hsA, hsB]; omega, ?_, ?_, ?_⟩
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx; exact (hmA x hx).1; exact hmB x hx
      · rw [List.count_append, hcntA, hcntB]
      · unfold rankMitm; dsimp only
        rw [List.take_left' hlA, List.drop_left' hlA, hsA, hcntA, if_pos rfl, hcntB,
          if_neg (by decide : (1 : Nat) ≠ 0), hrkA, hrkB]
        have hdm : rem / sumB * sumB + (dB0 + (rem % sumB - dB0)) = rem := by
          have := Nat.div_add_mod rem sumB; rw [Nat.mul_comm] at this; omega
        rw [hdm, hpref0]
  · rw [if_neg hlt0]
    have hrem1 : rem - cnt0 < dp1H w b H sA * dB0 := by
      have hcEq : mitmCnt w b H V sA = cnt0 + dp1H w b H sA * dB0 := rfl
      omega
    have hdB0_pos : 0 < dB0 := by
      by_contra h0; push Not at h0
      have : dB0 = 0 := by omega
      rw [this, mul_zero] at hrem1; omega
    have hq_lt : (rem - cnt0) / dB0 < dp1H w b H sA := (Nat.div_lt_iff_lt_mul hdB0_pos).mpr hrem1
    have hrB_lt : (rem - cnt0) % dB0 < dB0 := Nat.mod_lt _ hdB0_pos
    obtain ⟨hlA, hsA, hmA, hcntA, hrkA⟩ := unrankHalf1_spec w b H sA ((rem - cnt0) / dB0) hb hq_lt
    obtain ⟨hlB, hsB, hmB, hrkB⟩ := unrankHalf0_spec w b H sB ((rem - cnt0) % dB0) hrB_lt
    set uA := unrankHalf1 w b H sA ((rem - cnt0) / dB0)
    set uB := unrankHalf0 w b H sB ((rem - cnt0) % dB0)
    have hcntB : uB.count b = 0 := count_eq_zero_of_ne (fun x hx => (hmB x hx).2)
    refine ⟨by simp [hlA, hlB]; omega, by simp [hsA, hsB]; omega, ?_, ?_, ?_⟩
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx; exact hmA x hx; exact (hmB x hx).1
    · rw [List.count_append, hcntA, hcntB]
    · unfold rankMitm; dsimp only
      rw [List.take_left' hlA, List.drop_left' hlA, hsA, hcntA, if_neg (by decide : (1 : Nat) ≠ 0),
        hrkA, hrkB]
      have hdm : (rem - cnt0) / dB0 * dB0 + (rem - cnt0) % dB0 = rem - cnt0 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [hdm]
      change mitmPref w b H V sA + (cnt0 + (rem - cnt0)) = r
      omega

/-- Convert a list of digits (`< 80`) into `WotsDigits` (zero-padded to length 24). -/
def listToWotsDigits (u : List Nat) : WotsDigits :=
  fun i =>
    let x := u.getD i.val 0
    if h : x < 80 then ⟨x, h⟩ else ⟨0, by decide⟩

/-- Convert `WotsDigits` back to its active length-`htL l` list of digits. -/
def wotsDigitsToList (l : Nat) (v : WotsDigits) : List Nat :=
  (List.range (htL l)).map (wotsNat v)

/-- Unranked WOTS+C codeword of layer `l` at rank `r < N_HTX l` (Meet-in-the-Middle `10+10` / `11+11`). -/
def unrankWots (l r : Nat) : WotsDigits :=
  listToWotsDigits (unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r)

/-- Inverse rank of a WOTS+C codeword of layer `l`. -/
def rankWots (l : Nat) (v : WotsDigits) : Nat :=
  rankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) (wotsDigitsToList l v)

private theorem list_sum_eq_fin_sum (u : List Nat) :
    u.sum = ∑ i : Fin u.length, u.getD i.val 0 := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    simp

private theorem list_count_eq_fin_sum (b : Nat) (u : List Nat) :
    u.count b = ∑ i : Fin u.length, if u.getD i.val 0 = b then 1 else 0 := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, List.length_cons, Fin.sum_univ_succ, ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    by_cases hxb : x = b
    · subst hxb; simp [Nat.add_comm]
    · simp [hxb]

private theorem wotsDigitsToList_listToWotsDigits (l : Nat) (u : List Nat)
    (hlen : u.length = htL l) (hlt : ∀ x ∈ u, x < 80) :
    wotsDigitsToList l (listToWotsDigits u) = u := by
  have hL24 := htL_le_24 l
  apply List.ext_getElem
  · simp [wotsDigitsToList, hlen]
  · intro i hi1 hi2
    simp only [wotsDigitsToList, List.getElem_map, List.getElem_range, wotsNat,
      show i < 24 by omega, ↓reduceDIte, listToWotsDigits]
    have hget : u.getD i 0 = u[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    have hx80 : u.getD i 0 < 80 := by rw [hget]; exact hlt u[i] (List.getElem_mem hi2)
    change (if h : u.getD i 0 < 80 then (⟨u.getD i 0, h⟩ : Fin 80) else ⟨0, by decide⟩).val = u[i]
    rw [dif_pos hx80]; exact hget

theorem unrankWots_validX {l r : Nat} (hr : r < N_HTX l) : wotsValidX l (unrankWots l r) := by
  have hr' : r < mitmPref (htW l) (htW l - 2) (htHalfL l) (htV l) (htV l + 1) := by
    rw [mitmPref_total]; exact hr
  have hb : htW l - 2 < htW l := by have := htW_ge_2 l; omega
  obtain ⟨hlen, hsum, hmem, hcnt, _⟩ := unrankMitm_spec (htW l) (htW l - 2) (htHalfL l) (htV l) r hb hr'
  have hlenL : (unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r).length = htL l := by
    rw [hlen, ← htL_eq_two_mul_half]
  set u := unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r
  have hw80 := htW_le_80 l
  have hL24 := htL_le_24 l
  have hval : ∀ i : Fin 24, (listToWotsDigits u i).val = u.getD i.val 0 := by
    intro i
    unfold listToWotsDigits; dsimp only
    by_cases hi : i.val < u.length
    · have hget : u.getD i.val 0 = u[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hx80 : u.getD i.val 0 < 80 := by
        rw [hget]; exact lt_of_lt_of_le (hmem u[i.val] (List.getElem_mem hi)) hw80
      rw [dif_pos hx80]
    · have hget : u.getD i.val 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      have hx80 : u.getD i.val 0 < 80 := by rw [hget]; decide
      rw [dif_pos hx80]
  have hzero : ∀ i : Fin 24, htL l ≤ i.val → (listToWotsDigits u i).val = 0 := by
    intro i hi
    rw [hval i, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  change wotsValidX l (listToWotsDigits u)
  refine ⟨⟨fun i => ?_, hzero, ?_⟩, ?_⟩
  · rw [hval i]
    by_cases hi : i.val < u.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hmem u[i.val] (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact htW_pos l
  · rw [wotsSum_eq_prefix (htL l) hL24 _ hzero]
    have hs1 : ∑ i : Fin (htL l), (listToWotsDigits u ⟨i.val, by omega⟩).val =
        ∑ i : Fin u.length, u.getD i.val 0 := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => hval _)
    rw [hs1, ← list_sum_eq_fin_sum, hsum]
  · rw [step1Count_eq_prefix]
    have hc1 : ∑ i : Fin (htL l), (if (listToWotsDigits u ⟨i.val, by omega⟩).val = htW l - 2 then 1 else 0) =
        ∑ i : Fin u.length, if u.getD i.val 0 = htW l - 2 then 1 else 0 := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by rw [hval])
    rw [hc1, ← list_count_eq_fin_sum]; exact hcnt

theorem rankWots_unrankWots {l r : Nat} (hr : r < N_HTX l) :
    rankWots l (unrankWots l r) = r := by
  have hr' : r < mitmPref (htW l) (htW l - 2) (htHalfL l) (htV l) (htV l + 1) := by
    rw [mitmPref_total]; exact hr
  have hb : htW l - 2 < htW l := by have := htW_ge_2 l; omega
  obtain ⟨hlen, _, hmem, _, hrk⟩ := unrankMitm_spec (htW l) (htW l - 2) (htHalfL l) (htV l) r hb hr'
  have hlenL : (unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r).length = htL l := by
    rw [hlen, ← htL_eq_two_mul_half]
  unfold rankWots unrankWots
  rw [wotsDigitsToList_listToWotsDigits l _ hlenL (fun x hx => lt_of_lt_of_le (hmem x hx) (htW_le_80 l))]
  exact hrk

theorem unrankWots_inj (l : Nat) {r1 r2 : Nat} (h1 : r1 < N_HTX l) (h2 : r2 < N_HTX l)
    (heq : unrankWots l r1 = unrankWots l r2) : r1 = r2 := by
  have := congrArg (rankWots l) heq
  rwa [rankWots_unrankWots h1, rankWots_unrankWots h2] at this

/-- Exact bijection `Fin (N_HTX l) ≃ {v : WotsDigits // wotsValidX l v}`. -/
noncomputable def unrankWotsEquiv (l : Nat) : Fin (N_HTX l) ≃ {v : WotsDigits // wotsValidX l v} :=
  Equiv.ofBijective
    (fun r => ⟨unrankWots l r.val, unrankWots_validX r.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => Fin.ext (unrankWots_inj l a.isLt b.isLt (congrArg Subtype.val h)),
       by rw [Fintype.card_fin, Fintype.card_subtype, card_validWotsX]⟩)

theorem rankWots_lt {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) : rankWots l v < N_HTX l := by
  let r := (unrankWotsEquiv l).symm ⟨v, hv⟩
  have hEq : unrankWots l r.val = v := congrArg Subtype.val ((unrankWotsEquiv l).apply_symm_apply ⟨v, hv⟩)
  rw [← hEq, rankWots_unrankWots r.isLt]
  exact r.isLt

theorem unrankWots_rankWots {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) :
    unrankWots l (rankWots l v) = v := by
  let r := (unrankWotsEquiv l).symm ⟨v, hv⟩
  have hEq : unrankWots l r.val = v := congrArg Subtype.val ((unrankWotsEquiv l).apply_symm_apply ⟨v, hv⟩)
  rw [← hEq, rankWots_unrankWots r.isLt]

/-! ### The two shapes of the leader -/

/-- Layers 0 and 1: `(w, b, H, V) = (65, 63, 10, 521)`. -/
theorem mitmPref_total_0 : mitmPref 65 63 10 521 522 = N_HTX_0 := mitmPref_total 0

/-- Layers 2 and 3: `(w, b, H, V) = (43, 41, 11, 402)`. -/
theorem mitmPref_total_2 : mitmPref 43 41 11 402 403 = N_HTX_2 := mitmPref_total 2

end ShrincsGolfCandidate.Carry1

#print axioms ShrincsGolfCandidate.Carry1.mitmPref_total
#print axioms ShrincsGolfCandidate.Carry1.unrankWots_validX
#print axioms ShrincsGolfCandidate.Carry1.rankWots_unrankWots
#print axioms ShrincsGolfCandidate.Carry1.rankWots_lt
#print axioms ShrincsGolfCandidate.Carry1.unrankWots_rankWots
#print axioms ShrincsGolfCandidate.Carry1.unrankWotsEquiv
