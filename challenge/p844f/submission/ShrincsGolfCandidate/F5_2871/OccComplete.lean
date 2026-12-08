import ShrincsGolfCandidate.F5_2871.OccCert
import ShrincsGolfCandidate.F5_2871.OccReplay
import ShrincsGolfCandidate.F5_2871.OccFirewall

/-!
# F5_2871 Complete 12-Round Guardless/1-Guard Occupancy & Firewall Coverage Bound

Combines:
1. Certified guarded (`shapeG`, `shapeL`) and guardless Model E (`shape0`, `shapeGL`)
   local inclusion-exclusion bounds (`OccCert.guardedLocalBound`, `OccCert.guardlessLocalBound`),
2. 4-term disjoint-variable firewall partition & bottom-up surjection bound (`OccFirewall`),
3. Kernel-verified 12-round, Lower-6 diagonal-max, and Upper-6 integer DP replay (`OccReplay`),
4. Exact `T = 2^37` binomial lifetime forecast with trivial `q ≥ 68` tail (`OccNumeric.tail68_bound`),

with **zero witness thinning**, proving the exact pure-additive Fermat-5 BGS coverage bound:
  `(HMSG_ACCEPT_COUNT / 2^256) * f5PhysicalCoverage pos ≤ (2 * 2^128 - 45) / (5 * 2^256)`.
-/

namespace ShrincsGolfCandidate.F5_2871.OccComplete

open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open ShrincsGolfCandidate.F5_2871.OccLocal
open ShrincsGolfCandidate.F5_2871.OccCert
open ShrincsGolfCandidate.F5_2871.OccDP
open ShrincsGolfCandidate.F5_2871.OccReplay
open ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
open Classical

set_option maxHeartbeats 2000000

private def funProdEquiv (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem umean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun a => umean B (fun b => f a b)) = umean B (fun b => umean A (fun a => f a b)) := by
  rw [← umean_prod (f := fun p : A × B => f p.1 p.2), ← umean_prod (f := fun p : B × A => f p.2 p.1),
    ← umean_equiv (Equiv.prodComm B A)]
  rfl

private theorem umean_fintype_congr {A : Type*} (i1 i2 : Fintype A) (f : A → ℚ) :
    @umean A i1 f = @umean A i2 f := by
  have : i1 = i2 := Subsingleton.elim i1 i2; subst this; rfl

private theorem umean_le_of_le {A : Type*} (i1 i2 : Fintype A) {f : A → ℚ} {c : ℚ}
    (h : @umean A i2 f ≤ c) : @umean A i1 f ≤ c :=
  (umean_fintype_congr i1 i2 f).trans_le h

private theorem umean_const_le {A B : Type*} (iA : Fintype A) (hA : Nonempty A) (iB1 iB2 : Fintype B)
    {f1 f2 : B → ℚ} (hf : ∀ b, f1 b = f2 b) {c : ℚ} (h : @umean B iB2 f2 ≤ c) :
    @umean A iA (fun _ => @umean B iB1 f1) ≤ c := by
  rw [@umean_const A iA hA _]
  exact ((umean_fintype_congr iB1 iB2 f1).trans (umean_congr hf)).trans_le h

private theorem umean2_le_of_le {A B : Type*} (iA1 iA2 : Fintype A) (iB1 iB2 : Fintype B)
    {f : A → B → ℚ} {c : ℚ}
    (h : @umean A iA2 (fun a => @umean B iB2 (fun b => f a b)) ≤ c) :
    @umean A iA1 (fun a => @umean B iB1 (fun b => f a b)) ≤ c :=
  ((umean_fintype_congr iA1 iA2 _).trans (umean_congr fun a => umean_fintype_congr iB1 iB2 _)).trans_le h

private theorem ite_and6 {p0 p1 p2 p3 p4 p5 : Prop}
    {d : Decidable (p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5)}
    [d0 : Decidable p0] [d1 : Decidable p1] [d2 : Decidable p2]
    [d3 : Decidable p3] [d4 : Decidable p4] [d5 : Decidable p5] :
    @ite ℚ (p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5) d 1 0 =
    @ite ℚ p0 d0 1 0 * @ite ℚ p1 d1 1 0 * @ite ℚ p2 d2 1 0 *
    @ite ℚ p3 d3 1 0 * @ite ℚ p4 d4 1 0 * @ite ℚ p5 d5 1 0 := by
  by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;>
    by_cases h3 : p3 <;> by_cases h4 : p4 <;> by_cases h5 : p5 <;>
    simp [h0, h1, h2, h3, h4, h5]

private theorem rgWordEquiv_apply_symm (w : Exponents shapeG) :
    rgWordEquiv (rgWordEquiv.symm w) = w :=
  Equiv.apply_symm_apply rgWordEquiv w

private theorem rlWordEquiv_apply_symm (w : Exponents shapeL) :
    rlWordEquiv (rlWordEquiv.symm w) = w :=
  Equiv.apply_symm_apply rlWordEquiv w

/-! ### Master Uniform-Expectation Splitting & Binomial-Fiber Lemmas -/

def funSplitEquiv {α A : Type*} [DecidableEq α] (S : Finset α) :
    (α → A) ≃ (S → A) × ({i : α // i ∉ S} → A) where
  toFun f := (fun i => f i.val, fun i => f i.val)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv f := by funext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩; simp [hi]
    · funext ⟨i, hi⟩; simp [hi]

theorem umean_split_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (S : Finset α) (f : (α → A) → ℚ) :
    umean (α → A) f =
      umean (S → A) fun g1 =>
        umean ({i : α // i ∉ S} → A) fun g2 =>
          f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) := by
  rw [← umean_equiv (funSplitEquiv S).symm, umean_prod]
  rfl

theorem umean_restrict_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A] [Nonempty A]
    (S : Finset α) (f : (S → A) → ℚ) :
    umean (α → A) (fun g => f (fun i => g i.val)) = umean (S → A) f := by
  rw [umean_split_finset S]
  apply umean_congr; intro g1
  have hconst : ∀ g2 : {i : α // i ∉ S} → A,
      f (fun i => if hi : i.val ∈ S then g1 ⟨i.val, hi⟩ else g2 ⟨i.val, hi⟩) = f g1 := by
    intro g2; congr 1; funext ⟨i, hi⟩; simp [hi]
  rw [umean_congr hconst, umean_const]

theorem umean_hit_fiber {α : Type*} [Fintype α] [DecidableEq α] {d : Nat} (hd : 2 ≤ d)
    (e : Fin d) (f : (α → Fin d) → ℚ) :
    umean (α → Fin d) f =
      ∑ H ∈ (Finset.univ : Finset α).powerset,
        ((1 : ℚ) / (d : ℚ)) ^ H.card * ((1 : ℚ) - 1 / (d : ℚ)) ^ (Fintype.card α - H.card) *
          umean ({i : α // i ∉ H} → {x : Fin d // x ≠ e}) fun g =>
            f (fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val) := by
  classical
  let hit (r : α → Fin d) : Finset α := Finset.univ.filter fun i => r i = e
  have hsum_part : (∑ r : α → Fin d, f r) =
      ∑ H ∈ (Finset.univ : Finset α).powerset,
        ∑ r ∈ Finset.univ.filter (fun r : α → Fin d => hit r = H), f r := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext r; simp [hit]
    · intro H₁ _ H₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro r h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  unfold umean
  rw [hsum_part, Finset.sum_div]
  apply Finset.sum_congr rfl; intro H _
  have hcard_other : Fintype.card {x : Fin d // x ≠ e} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_compl : Fintype.card {i : α // i ∉ H} = Fintype.card α - H.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hfib_sum : (∑ r ∈ Finset.univ.filter (fun r : α → Fin d => hit r = H), f r) =
      ∑ g : ({i : α // i ∉ H} → {x : Fin d // x ≠ e}),
        f (fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val) := by
    refine Finset.sum_bij (fun r hr => fun i : {i : α // i ∉ H} => ⟨r i.val, by
        intro heq
        have hm : i.val ∈ hit r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        exact i.property ((Finset.mem_filter.mp hr).2 ▸ hm)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ h1 r₂ h2 hfun
      funext i
      by_cases hi : i ∈ H
      · have h1m : i ∈ hit r₁ := (Finset.mem_filter.mp h1).2.symm ▸ hi
        have h2m : i ∈ hit r₂ := (Finset.mem_filter.mp h2).2.symm ▸ hi
        exact (Finset.mem_filter.mp h1m).2.trans (Finset.mem_filter.mp h2m).2.symm
      · exact congrArg Subtype.val (congrFun hfun ⟨i, hi⟩)
    · intro g _
      refine ⟨fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        ext i; simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (g ⟨i, hi⟩).property]
      · funext ⟨i, hi⟩; apply Subtype.ext; simp [hi]
    · intro r hr; congr 1; funext i
      by_cases hi : i ∈ H
      · simp only [hi, ↓reduceDIte]
        have hm : i ∈ hit r := (Finset.mem_filter.mp hr).2.symm ▸ hi
        exact (Finset.mem_filter.mp hm).2
      · simp [hi]
  rw [hfib_sum]
  have hd_pos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℚ) < (d - 1 : Nat) := by exact_mod_cast (by omega : 0 < d - 1)
  have hsub : (1 : ℚ) - 1 / (d : ℚ) = ((d - 1 : Nat) : ℚ) / (d : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; field_simp [hd_pos.ne']
  have hle : H.card ≤ Fintype.card α := Finset.card_le_univ H
  have hpow : (d : ℚ) ^ H.card * (d : ℚ) ^ (Fintype.card α - H.card) = (d : ℚ) ^ Fintype.card α := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  simp only [Fintype.card_fun, Fintype.card_fin, hcard_other, hcard_compl, Nat.cast_pow, hsub]
  rw [one_div_pow, div_pow]
  have hd1_pow_ne : ((d - 1 : Nat) : ℚ) ^ (Fintype.card α - H.card) ≠ 0 := pow_ne_zero _ hd1_pos.ne'
  have hd_pow_ne : (d : ℚ) ^ Fintype.card α ≠ 0 := pow_ne_zero _ hd_pos.ne'
  field_simp [hd1_pow_ne, hd_pow_ne, pow_ne_zero _ hd_pos.ne']
  rw [mul_assoc, hpow]

theorem umean_hit_count {α : Type*} [Fintype α] [DecidableEq α] {d : Nat} (hd : 2 ≤ d)
    (e : Fin d) (G : Nat → ℚ) :
    umean (α → Fin d) (fun r => G (Finset.univ.filter fun i => r i = e).card) =
      ∑ v ∈ Finset.range (Fintype.card α + 1), binomPmf (1 / (d : ℚ)) (Fintype.card α) v * G v := by
  have hne : Nonempty {x : Fin d // x ≠ e} := by
    refine ⟨⟨⟨if e.val = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_⟩⟩
    intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega
  rw [umean_hit_fiber hd e]
  have hterm (H : Finset α) :
      umean ({i : α // i ∉ H} → {x : Fin d // x ≠ e}) (fun g =>
        G (Finset.univ.filter fun i => (if hi : i ∈ H then e else (g ⟨i, hi⟩).val) = e).card) = G H.card := by
    have hconst : ∀ g : {i : α // i ∉ H} → {x : Fin d // x ≠ e},
        G (Finset.univ.filter fun i => (if hi : i ∈ H then e else (g ⟨i, hi⟩).val) = e).card = G H.card := by
      intro g; congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ H
      · simp [hi]
      · simp [hi, (g ⟨i, hi⟩).property]
    rw [umean_congr hconst, umean_const]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card α + 1))
    (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
  apply Finset.sum_congr rfl; intro v _
  have hconst : ∑ H ∈ (Finset.univ : Finset α).powerset.filter (fun H => H.card = v),
      ((1 : ℚ) / (d : ℚ)) ^ H.card * ((1 : ℚ) - 1 / (d : ℚ)) ^ (Fintype.card α - H.card) * G H.card =
      ((Finset.univ : Finset α).powersetCard v).card •
        (((1 : ℚ) / (d : ℚ)) ^ v * ((1 : ℚ) - 1 / (d : ℚ)) ^ (Fintype.card α - v) * G v) := by
    rw [Finset.powersetCard_eq_filter]
    rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2]), Finset.sum_const]
  rw [hconst, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, binomPmf]
  ring

/-! ### Exact Local Round Expectations (Guarded `shapeG`/`shapeL` & Guardless `shape0`/`shapeGL`) -/

/-- Exact guarded local expectation for fixed `(H, O, l)` bounded by `f5LocalGHi isL (|H|+|O|) |H|`. -/
theorem guarded_local_umean (isL : Bool)
    (l : Edge (if isL then shapeL else shapeG))
    (H O : Type*) [Fintype H] [Fintype O] :
    let s := if isL then shapeL else shapeG
    umean (Exponents s × (H → Exponents s) × (O → {x : Edge s // x ≠ l} × Exponents s)) (fun p =>
      if (∀ j : Coordinate s, (∃ h : H, hitMeetsG s p.1 (p.2.1 h) j) ∨
          (∃ o : O, otherMeetsG s l p.1 (p.2.2 o) j))
      then (1 : ℚ) else 0) ≤
    interp (f5LocalGHi isL (Fintype.card H + Fintype.card O) (Fintype.card H)) := by
  intro s
  have hcard_word : Fintype.card (Exponents s) = if isL then BGS_NL else BGS_NG := by
    cases isL
    · exact (Fintype.card_congr rgWordEquiv.symm).trans (Fintype.card_fin BGS_NG)
    · exact (Fintype.card_congr rlWordEquiv.symm).trans (Fintype.card_fin BGS_NL)
  have hcard_other : Fintype.card {x : Edge s // x ≠ l} = 2 ^ s.depth - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have heq : umean (Exponents s × (H → Exponents s) × (O → {x : Edge s // x ≠ l} × Exponents s)) (fun p =>
        if (∀ j : Coordinate s, (∃ h : H, hitMeetsG s p.1 (p.2.1 h) j) ∨
            (∃ o : O, otherMeetsG s l p.1 (p.2.2 o) j))
        then (1 : ℚ) else 0) =
      ((∑ w : Exponents s,
          (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
            (hitMeetsG s w) (otherMeetsG s l w)).card : ℚ) /
        (((if isL then BGS_NL else BGS_NG : Nat) : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          ((2 ^ s.depth - 1 : Nat) : ℚ) ^ Fintype.card O)) := by
    unfold umean
    rw [Fintype.sum_prod_type]
    have hnum : (∑ w : Exponents s, ∑ q : (H → Exponents s) × (O → {x : Edge s // x ≠ l} × Exponents s),
        if (∀ j : Coordinate s, (∃ h : H, hitMeetsG s w (q.1 h) j) ∨ (∃ o : O, otherMeetsG s l w (q.2 o) j))
        then (1 : ℚ) else 0) =
        ∑ w : Exponents s, ((jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
          (hitMeetsG s w) (otherMeetsG s l w)).card : ℚ) := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_boole]; congr 1; congr 1
      unfold jointGames; ext q; simp
    rw [hnum]
    congr 1
    simp only [Fintype.card_prod, Fintype.card_fun, hcard_word, hcard_other, Nat.cast_mul, Nat.cast_pow]
    rw [mul_pow]; ring
  rw [heq]
  exact guardedLocalBound isL l H O

/-- Exact guardless Model E local expectation for fixed `(H, O, U, l)` bounded by `f5LocalGLHi is0 |H| |O| |U|`. -/
theorem guardless_local_umean (is0 : Bool) (l : Fin 16)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    let caps := if is0 then r0Caps else rglCaps
    let weight := if is0 then 12 else 11
    umean (RankedWords.Word caps weight ×
      (((H → RankedWords.Word caps weight) ×
        (O → {x : Fin 16 // x ≠ l} × RankedWords.Word caps weight)) ×
       (U → {x : Fin 16 // x ≠ l}))) (fun p =>
      if (∀ d : Fin 4, (∃ h : H, hitMeetsGL caps weight p.1 (p.2.1.1 h) d) ∨
          (∃ o : O, otherMeetsGL caps weight l p.1 (p.2.1.2 o) d) ∨
          crossCoversBlock l p.2.2 d)
      then (1 : ℚ) else 0) ≤
    interp (f5LocalGLHi is0 (Fintype.card H) (Fintype.card O) (Fintype.card U)) := by
  intro caps weight
  let N := if is0 then BGS_N0 else BGS_NGL
  have hcard_word : Fintype.card (RankedWords.Word caps weight) = N := by
    cases is0
    · exact (Fintype.card_congr rglWordEquiv.symm).trans (Fintype.card_fin BGS_NGL)
    · exact (Fintype.card_congr r0WordEquiv.symm).trans (Fintype.card_fin BGS_N0)
  have hcard_other : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have heq : umean (RankedWords.Word caps weight ×
        (((H → RankedWords.Word caps weight) ×
          (O → {x : Fin 16 // x ≠ l} × RankedWords.Word caps weight)) ×
         (U → {x : Fin 16 // x ≠ l}))) (fun p =>
        if (∀ d : Fin 4, (∃ h : H, hitMeetsGL caps weight p.1 (p.2.1.1 h) d) ∨
            (∃ o : O, otherMeetsGL caps weight l p.1 (p.2.1.2 o) d) ∨
            crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0) =
      ((∑ w : RankedWords.Word caps weight,
          (jointGames3 H O U (RankedWords.Word caps weight)
            ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
            (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
            (crossCoversBlock l)).card : ℚ) /
        ((N : ℚ) ^ (Fintype.card H + Fintype.card O + 1) * (15 : ℚ) ^ (Fintype.card O + Fintype.card U))) := by
    unfold umean
    rw [Fintype.sum_prod_type]
    have hnum : (∑ w : RankedWords.Word caps weight,
        ∑ q : (((H → RankedWords.Word caps weight) ×
          (O → {x : Fin 16 // x ≠ l} × RankedWords.Word caps weight)) ×
          (U → {x : Fin 16 // x ≠ l})),
        if (∀ d : Fin 4, (∃ h : H, hitMeetsGL caps weight w (q.1.1 h) d) ∨
            (∃ o : O, otherMeetsGL caps weight l w (q.1.2 o) d) ∨
            crossCoversBlock l q.2 d)
        then (1 : ℚ) else 0) =
        ∑ w : RankedWords.Word caps weight,
          ((jointGames3 H O U (RankedWords.Word caps weight)
            ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
            (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
            (crossCoversBlock l)).card : ℚ) := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_boole]; congr 1; congr 1
      unfold jointGames3; ext q; simp
    rw [hnum]
    congr 1
    simp only [Fintype.card_prod, Fintype.card_fun, hcard_word, hcard_other, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_pow, pow_add]; ring
  rw [heq]
  exact guardlessLocalBound is0 l H O U

/-! ### Round Predicates & Single-Round DP Transition Bounds -/

/-- Guarded round coverage predicate for `(p, t, l, r, w, wi)` (matches `coveredGuardedG`/`coveredGuardedL`). -/
def covG {I : Type*} (s : GuardShape) (p : I → Owner) (t : Owner)
    (l : Edge s) (r : I → Edge s) (w : Exponents s) (wi : I → Exponents s) : Prop :=
  ∀ j : Coordinate s,
    ∃ i : I, p i = t ∧
      priorMeets (shape := s)
        ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, p i, r i, wi i⟩ j

/-- Guardless Model E direct round coverage predicate (matches `coveredGLDirect`). -/
def covGL {I : Type*} {caps : Fin 4 → Nat} {weight : Nat}
    (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble)
    (w : RankedWords.Word caps weight) (wi : I → RankedWords.Word caps weight) : Prop :=
  ∀ d : Fin 4,
    (∃ i : I, p i = t ∧ priorMeetsGL l w.val (r i) (wi i).val d) ∨
    (∀ x : Fin 16, inSibBlock d l x →
      ∃ i : I, (p i).recent = t.recent ∧ p i ≠ t ∧ r i = x)

/-- Guarded terminal round bound (`r = 11` with `shapeL` or `r = 5` with `shapeG`). -/
theorem termG_round_bound {I : Type*} [Fintype I] [DecidableEq I]
    (isL : Bool) (p : I → Owner) (t : Owner) :
    let s := if isL then shapeL else shapeG
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean (Edge s) (fun l => umean (I → Edge s) fun r =>
      umean (Exponents s) fun w => umean (I → Exponents s) fun wi =>
        if covG s p t l r w wi then (1 : ℚ) else 0) ≤
      interp (read (if isL then f5TermL q else f5TermG q) z m) := by
  intro s q z m
  haveI : Nonempty (Exponents s) := by
    cases isL
    · exact ⟨rgWordEquiv ⟨0, by decide⟩⟩
    · exact ⟨rlWordEquiv ⟨0, by decide⟩⟩
  haveI : Nonempty (Edge s) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let M := sameOwner p t
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  have hdm : 2 ≤ 2 ^ s.depth := by cases isL <;> decide
  have hstep : ∀ l : Edge s,
      umean (I → Edge s) (fun r => umean (Exponents s) fun w => umean (I → Exponents s) fun wi =>
        if covG s p t l r w wi then (1 : ℚ) else 0) ≤
      scoreTerm (2 ^ s.depth) (fun m' v => interp (f5LocalGHi isL m' v)) m := by
    intro l
    have hrest : ∀ r : I → Edge s,
        umean (Exponents s) (fun w => umean (I → Exponents s) fun wi =>
          if covG s p t l r w wi then (1 : ℚ) else 0) =
        umean (Exponents s) (fun w => umean (M → Exponents s) fun wi =>
          if (∀ j : Coordinate s, ∃ i : M, priorMeets (shape := s)
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i⟩ j)
          then (1 : ℚ) else 0) := by
      intro r; apply umean_congr; intro w
      rw [← umean_restrict_finset M]
      apply umean_congr; intro wi
      have hiff : covG s p t l r w wi ↔
          ∀ j : Coordinate s, ∃ i : M, priorMeets (shape := s)
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i.val⟩ j := by
        constructor
        · intro hc j; obtain ⟨i, hi, hm⟩ := hc j
          have hmem : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          exact ⟨⟨i, hmem⟩, by simpa [hi] using hm⟩
        · intro hc j; obtain ⟨⟨i, hi⟩, hm⟩ := hc j
          have hp : p i = t := (Finset.mem_filter.mp hi).2
          exact ⟨i, hp, by simpa [hp] using hm⟩
      simp only [hiff]
    simp_rw [hrest]
    rw [umean_restrict_finset M (f := fun rM : M → Edge s =>
      umean (Exponents s) fun w => umean (M → Exponents s) fun wi =>
        if (∀ j : Coordinate s, ∃ i : M, priorMeets (shape := s)
          ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, rM i, wi i⟩ j)
        then (1 : ℚ) else 0)]
    rw [umean_hit_fiber hdm l]
    have hfib_le (H : Finset M) :
        umean ({i : M // i ∉ H} → {x : Edge s // x ≠ l}) (fun g =>
          umean (Exponents s) fun w => umean (M → Exponents s) fun wi =>
            if (∀ j : Coordinate s, ∃ i : M, priorMeets (shape := s)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
            then (1 : ℚ) else 0) ≤
        interp (f5LocalGHi isL m H.card) := by
      let O := {i : M // i ∉ H}
      have hHO : Fintype.card H + Fintype.card O = m := by
        have hMc : M.card = m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hMc]
        exact Nat.add_sub_of_le (Finset.card_le_univ H |>.trans_eq hM_card)
      have hHcard : Fintype.card H = H.card := Fintype.card_coe H
      have hreord :
          umean (O → {x : Edge s // x ≠ l}) (fun g =>
            umean (Exponents s) fun w => umean (M → Exponents s) fun wi =>
              if (∀ j : Coordinate s, ∃ i : M, priorMeets (shape := s)
                ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
              then (1 : ℚ) else 0) =
          umean (Exponents s × (H → Exponents s) × (O → {x : Edge s // x ≠ l} × Exponents s)) (fun p =>
            if (∀ j : Coordinate s, (∃ h : H, hitMeetsG s p.1 (p.2.1 h) j) ∨
                (∃ o : O, otherMeetsG s l p.1 (p.2.2 o) j))
            then (1 : ℚ) else 0) := by
        let eO : (O → {x : Edge s // x ≠ l}) × (O → Exponents s) ≃ (O → {x : Edge s // x ≠ l} × Exponents s) :=
          (funProdEquiv O {x : Edge s // x ≠ l} (Exponents s)).symm
        let eAll : ((O → {x : Edge s // x ≠ l}) × Exponents s × (H → Exponents s) × (O → Exponents s)) ≃
            (Exponents s × (H → Exponents s) × (O → {x : Edge s // x ≠ l} × Exponents s)) :=
          { toFun := fun ⟨g, w, wH, wO⟩ => (w, wH, eO (g, wO))
            invFun := fun ⟨w, wH, go⟩ => ((eO.symm go).1, w, wH, (eO.symm go).2)
            left_inv := fun ⟨g, w, wH, wO⟩ => by simp [eO]
            right_inv := fun ⟨w, wH, go⟩ => by simp [eO] }
        rw [← umean_equiv eAll]
        simp_rw [umean_split_finset H (A := Exponents s), umean_prod]
        apply umean_congr; intro g; apply umean_congr; intro w
        apply umean_congr; intro wH; apply umean_congr; intro wO
        have hiff : (∀ j : Coordinate s, ∃ i : M, priorMeets (shape := s)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) ↔
            (∀ j : Coordinate s, (∃ h : H, hitMeetsG s w (wH h) j) ∨
              (∃ o : O, otherMeetsG s l w (g o, wO o) j)) := by
          apply forall_congr'; intro j
          constructor
          · rintro ⟨i, hi⟩
            by_cases hmem : i ∈ H
            · left; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets] at hi
              unfold hitMeetsG; split_ifs at hi
              · exact hi.2
              · rcases hi with hxor | ⟨_, hle⟩
                · exfalso; have h0 := congrArg (fun k => Nat.testBit k 0) hxor; simp at h0; omega
                · exact hle
            · right; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets] at hi
              unfold otherMeetsG; split_ifs at hi ⊢
              · exact (g ⟨i, hmem⟩).property hi.1
              · exact hi
          · rintro (⟨⟨i, hmem⟩, hh⟩ | ⟨⟨i, hmem⟩, ho⟩)
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets]
              unfold hitMeetsG at hh; split_ifs
              · exact ⟨by simp, hh⟩
              · exact Or.inr ⟨by simp, hh⟩
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets]
              unfold otherMeetsG at ho
              by_cases hjd : j.val = s.depth
              · rw [if_pos hjd] at ho ⊢; exact False.elim ho
              · rw [if_neg hjd] at ho ⊢; exact ho
        simp only [eAll, eO, funProdEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        change (if (∀ j : Coordinate s, ∃ i : M, priorMeets (shape := s)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) then (1 : ℚ) else 0) = _
        exact if_congr hiff rfl rfl
      rw [hreord]
      have hloc := guarded_local_umean isL l H O
      rw [hHO, hHcard] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
            ((1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ)) ^ H.card *
            ((1 : ℚ) - 1 / ((2 ^ s.depth : Nat) : ℚ)) ^ (Fintype.card M - H.card) *
            interp (f5LocalGHi isL m H.card) := by
          apply Finset.sum_le_sum; intro H _
          refine mul_le_mul_of_nonneg_left (hfib_le H) ?_
          have h1d : (1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 ^ s.depth))]
            exact_mod_cast (by omega : 1 ≤ 2 ^ s.depth)
          exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h1d) _)
      _ = scoreTerm (2 ^ s.depth) (fun m' v => interp (f5LocalGHi isL m' v)) m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
            (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
          unfold scoreTerm; rw [hM_card]
          apply Finset.sum_congr rfl; intro v _
          have hc : ∑ H ∈ (Finset.univ : Finset M).powerset.filter (fun H => H.card = v),
              ((1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ)) ^ H.card *
              ((1 : ℚ) - 1 / ((2 ^ s.depth : Nat) : ℚ)) ^ (m - H.card) *
              interp (f5LocalGHi isL m H.card) =
              ((Finset.univ : Finset M).powersetCard v).card •
                (((1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ)) ^ v *
                 ((1 : ℚ) - 1 / ((2 ^ s.depth : Nat) : ℚ)) ^ (m - v) * interp (f5LocalGHi isL m v)) := by
            rw [Finset.powersetCard_eq_filter]
            rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2]), Finset.sum_const]
          rw [hc, Finset.card_powersetCard, Finset.card_univ, hM_card, nsmul_eq_mul, binomPmf]
          ring
  have h1 := (umean_mono hstep).trans_eq (umean_const _ _)
  have hz : z ≤ q := Finset.card_le_univ _
  have hm : m ≤ z := Finset.card_le_card (sameOwner_subset p t)
  have hd : 2 ^ s.depth = if isL then 8 else 16 := by cases isL <;> decide
  exact h1.trans (scoreTerm_le isL (2 ^ s.depth) q z m hd hz hm
    (fun _ _ => interp_nonneg _) (fun _ _ => le_rfl))

/-- Guarded transition round bound (`r = 5`, `shapeG`, continuing to `oldMat`). -/
theorem stepG_round_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → Owner) (t : Owner) (oldMat : Mat)
    (F : (I → Owner) → Owner → ℚ)
    (hF0 : ∀ p' t', 0 ≤ F p' t')
    (hF : ∀ p' t', F p' t' ≤ interp (read oldMat (sameRecent p' t').card (sameOwner p' t').card)) :
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean Nibble (fun l => umean (I → Nibble) fun r =>
      umean (Exponents shapeG) fun w => umean (I → Exponents shapeG) fun wi =>
        (if covG shapeG p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      interp (read (step q (bins 16 q) (f5KernelG q) oldMat) z m) := by
  intro q z m
  haveI : Nonempty (Exponents shapeG) := ⟨rgWordEquiv ⟨0, by decide⟩⟩
  let M := sameOwner p t
  let Z := sameRecent p t
  let ZM := Z \ M
  let IZ := Finset.univ \ Z
  have hMsubZ : M ⊆ Z := sameOwner_subset p t
  have hZM_card : Fintype.card ZM = z - m := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hMsubZ]
  have hIZ_card : Fintype.card IZ = q - z := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  -- 3-way split of `I → Nibble` into `M`, `Z \ M`, `I \ Z`
  let eq3 : (I → Nibble) ≃ (M → Nibble) × (ZM → Nibble) × (IZ → Nibble) :=
    { toFun := fun r => (fun i => r i.val, fun i => r i.val, fun i => r i.val)
      invFun := fun ⟨rM, rZM, rIZ⟩ i =>
        if hM : i ∈ M then rM ⟨i, hM⟩
        else if hZ : i ∈ Z then rZM ⟨i, Finset.mem_sdiff.mpr ⟨hZ, hM⟩⟩
        else rIZ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hZ⟩⟩
      left_inv := fun r => by
        funext i; by_cases hM : i ∈ M
        · simp [hM]
        · by_cases hZ : i ∈ Z <;> simp [hM, hZ]
      right_inv := fun ⟨rM, rZM, rIZ⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩
          have h1 := Finset.mem_sdiff.mp hi; simp [h1.1, h1.2]
        · funext ⟨i, hi⟩
          have h1 := Finset.mem_sdiff.mp hi
          have hM : i ∉ M := fun hm => h1.2 (hMsubZ hm)
          simp [hM, h1.2] }
  have hstep : ∀ l : Nibble,
      umean (I → Nibble) (fun r => umean (Exponents shapeG) fun w => umean (I → Exponents shapeG) fun wi =>
        (if covG shapeG p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      scoreStepG (fun m' v => interp (f5LocalGHi false m' v))
        (fun z' m' => interp (read oldMat z' m')) q z m := by
    intro l
    have hF_bound (r : I → Nibble) :
        umean (Exponents shapeG) (fun w => umean (I → Exponents shapeG) fun wi =>
          (if covG shapeG p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
        umean (Exponents shapeG) (fun w => umean (M → Exponents shapeG) fun wi =>
          if (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i⟩ j)
          then (1 : ℚ) else 0) *
        interp (read oldMat
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
      simp_rw [umean_mul_right]
      have htrans := owner_transition p t r l
      have hF' : F (fun i => (p i).shift (r i)) (t.shift l) ≤
          interp (read oldMat
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
        have := hF (fun i => (p i).shift (r i)) (t.shift l)
        rwa [htrans.1, htrans.2] at this
      have hcov_eq : umean (Exponents shapeG) (fun w => umean (I → Exponents shapeG) fun wi =>
            if covG shapeG p t l r w wi then (1 : ℚ) else 0) =
          umean (Exponents shapeG) (fun w => umean (M → Exponents shapeG) fun wi =>
            if (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i⟩ j)
            then (1 : ℚ) else 0) := by
        apply umean_congr; intro w; rw [← umean_restrict_finset M]; apply umean_congr; intro wi
        have hiff : covG shapeG p t l r w wi ↔
            ∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i.val⟩ j := by
          constructor
          · intro hc j; obtain ⟨i, hi, hm⟩ := hc j
            exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, by simpa [hi] using hm⟩
          · intro hc j; obtain ⟨⟨i, hi⟩, hm⟩ := hc j
            have hp : p i = t := (Finset.mem_filter.mp hi).2
            exact ⟨i, hp, by simpa [hp] using hm⟩
        simp only [hiff]
      rw [hcov_eq]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)
    refine (umean_mono hF_bound).trans ?_
    rw [← umean_equiv eq3.symm, umean_prod]
    simp_rw [umean_prod]
    -- Helper: cardinality of `(S ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l)` equals `{i : S | rS i = l}.card`
    have hcM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (M ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : M => rM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, h1.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h
        have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]; exact h2
    have hcZM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (ZM ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : ZM => rZM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi
        have hsd := Finset.mem_sdiff.mp h1.1
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h
        have hsd := Finset.mem_sdiff.mp hi
        have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte]; exact h2
    have hcIZ (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (IZ ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : IZ => rIZ i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi
        have hsd := Finset.mem_sdiff.mp h1.1
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm)
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h
        have hsd := Finset.mem_sdiff.mp hi
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm)
        have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte]; exact h2
    have hinner (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (umean (Exponents shapeG) fun w => umean (M → Exponents shapeG) fun wi =>
          if (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, eq3.symm (rM, rZM, rIZ) i.val, wi i⟩ j)
          then (1 : ℚ) else 0) =
        (umean (Exponents shapeG) fun w => umean (M → Exponents shapeG) fun wi =>
          if (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, rM i, wi i⟩ j)
          then (1 : ℚ) else 0) := by
      apply umean_congr; intro w; apply umean_congr; intro wi
      have harg (i : M) : eq3.symm (rM, rZM, rIZ) i.val = rM i := by
        simp [eq3, i.property]
      simp_rw [harg]
    simp_rw [hcM, hcZM, hcIZ, hinner, umean_mul_left]
    -- Evaluate inner `umean` over `IZ` and `ZM` via `umean_hit_count`!
    have hIZ_ev (rM : M → Nibble) (rZM : ZM → Nibble) :
        umean (IZ → Nibble) (fun rIZ =>
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card +
             (Finset.univ.filter fun i : IZ => rIZ i = l).card)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card))) =
        ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card)) := by
      simpa only [hIZ_card, Nat.cast_ofNat] using umean_hit_count (α := IZ) (d := 16) (by decide) l
        (fun b => interp (read oldMat
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card)))
    have hZM_ev (rM : M → Nibble) :
        umean (ZM → Nibble) (fun rZM =>
          ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat
              ((Finset.univ.filter fun i : M => rM i = l).card +
               (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
              ((Finset.univ.filter fun i : M => rM i = l).card +
               (Finset.univ.filter fun i : ZM => rZM i = l).card))) =
        ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
          ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat
              ((Finset.univ.filter fun i : M => rM i = l).card + a + b)
              ((Finset.univ.filter fun i : M => rM i = l).card + a)) := by
      simpa only [hZM_card, Nat.cast_ofNat] using umean_hit_count (α := ZM) (d := 16) (by decide) l
        (fun a => ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card + a + b)
            ((Finset.univ.filter fun i : M => rM i = l).card + a)))
    simp_rw [hIZ_ev, hZM_ev]
    -- Evaluate outer `umean` over `M` via `umean_hit_fiber` + `guarded_local_umean`!
    rw [umean_hit_fiber (by decide : 2 ≤ 16) l]
    have hM_fib (H : Finset M) :
        umean ({i : M // i ∉ H} → {x : Nibble // x ≠ l}) (fun g =>
          (umean (Exponents shapeG) fun w => umean (M → Exponents shapeG) fun wi =>
            if (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
            then (1 : ℚ) else 0) *
          (∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
            ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
              interp (read oldMat
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (g ⟨i, hi⟩).val) = l).card + a + b)
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (g ⟨i, hi⟩).val) = l).card + a)))) ≤
        interp (f5LocalGHi false m H.card) *
          (∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
            ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
              interp (read oldMat (H.card + a + b) (H.card + a))) := by
      have hfilt (g : {i : M // i ∉ H} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (g ⟨i, hi⟩).val) = l) = H := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (g ⟨i, hi⟩).property]
      simp_rw [hfilt, umean_mul_right]
      have htail_nn : 0 ≤ ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
          ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat (H.card + a + b) (H.card + a)) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide))
          (Finset.sum_nonneg fun b _ => mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (interp_nonneg _))
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      let O := {i : M // i ∉ H}
      have hHO : Fintype.card H + Fintype.card O = m := by
        have hMc : M.card = m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hMc]
        exact Nat.add_sub_of_le (Finset.card_le_univ H |>.trans_eq hM_card)
      have hHcard : Fintype.card H = H.card := Fintype.card_coe H
      let eO : (O → {x : Nibble // x ≠ l}) × (O → Exponents shapeG) ≃
          (O → {x : Nibble // x ≠ l} × Exponents shapeG) :=
        (funProdEquiv O {x : Nibble // x ≠ l} (Exponents shapeG)).symm
      let eAll : ((O → {x : Nibble // x ≠ l}) × Exponents shapeG × (H → Exponents shapeG) × (O → Exponents shapeG)) ≃
          (Exponents shapeG × (H → Exponents shapeG) × (O → {x : Nibble // x ≠ l} × Exponents shapeG)) :=
        { toFun := fun ⟨g, w, wH, wO⟩ => (w, wH, eO (g, wO))
          invFun := fun ⟨w, wH, go⟩ => ((eO.symm go).1, w, wH, (eO.symm go).2)
          left_inv := fun ⟨g, w, wH, wO⟩ => by simp [eO]
          right_inv := fun ⟨w, wH, go⟩ => by simp [eO] }
      have hreord :
          umean (O → {x : Nibble // x ≠ l}) (fun g =>
            umean (Exponents shapeG) fun w => umean (M → Exponents shapeG) fun wi =>
              if (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
                ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
              then (1 : ℚ) else 0) =
          umean (Exponents shapeG × (H → Exponents shapeG) × (O → {x : Nibble // x ≠ l} × Exponents shapeG)) (fun p =>
            if (∀ j : Coordinate shapeG, (∃ h : H, hitMeetsG shapeG p.1 (p.2.1 h) j) ∨
                (∃ o : O, otherMeetsG shapeG l p.1 (p.2.2 o) j))
            then (1 : ℚ) else 0) := by
        rw [← umean_equiv eAll]
        simp_rw [umean_split_finset H (A := Exponents shapeG), umean_prod]
        apply umean_congr; intro g; apply umean_congr; intro w
        apply umean_congr; intro wH; apply umean_congr; intro wO
        have hiff : (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) ↔
            (∀ j : Coordinate shapeG, (∃ h : H, hitMeetsG shapeG w (wH h) j) ∨
              (∃ o : O, otherMeetsG shapeG l w (g o, wO o) j)) := by
          apply forall_congr'; intro j
          constructor
          · rintro ⟨i, hi⟩
            by_cases hmem : i ∈ H
            · left; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets] at hi
              unfold hitMeetsG; split_ifs at hi
              · exact hi.2
              · rcases hi with hxor | ⟨_, hle⟩
                · exfalso; have h0 := congrArg (fun k => Nat.testBit k 0) hxor; simp at h0; omega
                · exact hle
            · right; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets] at hi
              unfold otherMeetsG; split_ifs at hi ⊢
              · exact (g ⟨i, hmem⟩).property hi.1
              · exact hi
          · rintro (⟨⟨i, hmem⟩, hh⟩ | ⟨⟨i, hmem⟩, ho⟩)
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets]
              unfold hitMeetsG at hh; split_ifs
              · exact ⟨rfl, hh⟩
              · exact Or.inr ⟨trivial, hh⟩
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeets]
              unfold otherMeetsG at ho
              by_cases hjd : j.val = shapeG.depth
              · rw [if_pos hjd] at ho ⊢; exact False.elim ho
              · rw [if_neg hjd] at ho ⊢; exact ho
        simp only [eAll, eO, funProdEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        change (if (∀ j : Coordinate shapeG, ∃ i : M, priorMeets (shape := shapeG)
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) then (1 : ℚ) else 0) = _
        exact if_congr hiff rfl rfl
      rw [hreord]
      have hloc := guarded_local_umean false l H O
      rw [hHO, hHcard] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
            ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card M - H.card) *
            (interp (f5LocalGHi false m H.card) *
              ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
                ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                  interp (read oldMat (H.card + a + b) (H.card + a))) := by
          apply Finset.sum_le_sum; intro H _
          exact mul_le_mul_of_nonneg_left (hM_fib H) (by positivity)
      _ = scoreStepG (fun m' v => interp (f5LocalGHi false m' v))
            (fun z' m' => interp (read oldMat z' m')) q z m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
            (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
          unfold scoreStepG; rw [hM_card]
          apply Finset.sum_congr rfl; intro v _
          have hc : ∑ H ∈ (Finset.univ : Finset M).powerset.filter (fun H => H.card = v),
              ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (m - H.card) *
              (interp (f5LocalGHi false m H.card) *
                ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (H.card + a + b) (H.card + a))) =
              ((Finset.univ : Finset M).powersetCard v).card •
                (((1 : ℚ) / 16) ^ v * ((1 : ℚ) - 1 / 16) ^ (m - v) *
                 (interp (f5LocalGHi false m v) *
                  ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
                    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                      interp (read oldMat (v + a + b) (v + a)))) := by
            rw [Finset.powersetCard_eq_filter]
            rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2]), Finset.sum_const]
          rw [hc, Finset.card_powersetCard, Finset.card_univ, hM_card, nsmul_eq_mul, binomPmf]
          ring
  have h1 := (umean_mono hstep).trans_eq (umean_const _ _)
  have hz : z ≤ q := Finset.card_le_univ _
  have hm : m ≤ z := Finset.card_le_card hMsubZ
  exact h1.trans (scoreStepG_le q z m hz hm (fun _ _ => interp_nonneg _) (fun _ _ => le_rfl)
    (fun _ _ _ _ => interp_nonneg _) (fun _ _ _ _ => le_rfl))

/-- Guardless Model E transition round bound (`r = 0` with `is0 = true`, `r ∈ {1..4, 6..10}` with `is0 = false`). -/
theorem stepGL_round_bound {I : Type*} [Fintype I] [DecidableEq I]
    (is0 : Bool) (p : I → Owner) (t : Owner) (oldMat : Mat)
    (F : (I → Owner) → Owner → ℚ)
    (hF0 : ∀ p' t', 0 ≤ F p' t')
    (hF : ∀ p' t', F p' t' ≤ interp (read oldMat (sameRecent p' t').card (sameOwner p' t').card)) :
    let caps := if is0 then r0Caps else rglCaps
    let weight := if is0 then 12 else 11
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean Nibble (fun l => umean (I → Nibble) fun r =>
      umean (RankedWords.Word caps weight) fun w => umean (I → RankedWords.Word caps weight) fun wi =>
        (if covGL p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      interp (read (step q (bins 16 q) (f5KernelGL is0 q) oldMat) z m) := by
  intro caps weight q z m
  haveI : Nonempty (RankedWords.Word caps weight) := by
    cases is0
    · exact ⟨rglWordEquiv ⟨0, by decide⟩⟩
    · exact ⟨r0WordEquiv ⟨0, by decide⟩⟩
  let M := sameOwner p t
  let Z := sameRecent p t
  let ZM := Z \ M
  let IZ := Finset.univ \ Z
  have hMsubZ : M ⊆ Z := sameOwner_subset p t
  have hZM_card : Fintype.card ZM = z - m := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hMsubZ]
  have hIZ_card : Fintype.card IZ = q - z := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  let eq3 : (I → Nibble) ≃ (M → Nibble) × (ZM → Nibble) × (IZ → Nibble) :=
    { toFun := fun r => (fun i => r i.val, fun i => r i.val, fun i => r i.val)
      invFun := fun ⟨rM, rZM, rIZ⟩ i =>
        if hM : i ∈ M then rM ⟨i, hM⟩
        else if hZ : i ∈ Z then rZM ⟨i, Finset.mem_sdiff.mpr ⟨hZ, hM⟩⟩
        else rIZ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hZ⟩⟩
      left_inv := fun r => by
        funext i; by_cases hM : i ∈ M
        · simp [hM]
        · by_cases hZ : i ∈ Z <;> simp [hM, hZ]
      right_inv := fun ⟨rM, rZM, rIZ⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩; have h1 := Finset.mem_sdiff.mp hi; simp [h1.1, h1.2]
        · funext ⟨i, hi⟩; have h1 := Finset.mem_sdiff.mp hi
          have hM : i ∉ M := fun hm => h1.2 (hMsubZ hm); simp [hM, h1.2] }
  have hstep : ∀ l : Nibble,
      umean (I → Nibble) (fun r => umean (RankedWords.Word caps weight) fun w =>
        umean (I → RankedWords.Word caps weight) fun wi =>
          (if covGL p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      scoreStepGL (fun v o u => interp (f5LocalGLHi is0 v o u))
        (fun z' m' => interp (read oldMat z' m')) q z m := by
    intro l
    have hF_bound (r : I → Nibble) :
        umean (RankedWords.Word caps weight) (fun w => umean (I → RankedWords.Word caps weight) fun wi =>
          (if covGL p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
        umean (RankedWords.Word caps weight) (fun w => umean (M → RankedWords.Word caps weight) fun wi =>
          if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l w.val (r i.val) (wi i).val d) ∨
            (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, r i.val = x))
          then (1 : ℚ) else 0) *
        interp (read oldMat
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
      simp_rw [umean_mul_right]
      have htrans := owner_transition p t r l
      have hF' : F (fun i => (p i).shift (r i)) (t.shift l) ≤
          interp (read oldMat
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
        have := hF (fun i => (p i).shift (r i)) (t.shift l)
        rwa [htrans.1, htrans.2] at this
      have hcov_eq : umean (RankedWords.Word caps weight) (fun w => umean (I → RankedWords.Word caps weight) fun wi =>
            if covGL p t l r w wi then (1 : ℚ) else 0) =
          umean (RankedWords.Word caps weight) (fun w => umean (M → RankedWords.Word caps weight) fun wi =>
            if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l w.val (r i.val) (wi i).val d) ∨
              (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, r i.val = x))
            then (1 : ℚ) else 0) := by
        apply umean_congr; intro w; rw [← umean_restrict_finset M]; apply umean_congr; intro wi
        have hiff : covGL p t l r w wi ↔
            ∀ d : Fin 4, (∃ i : M, priorMeetsGL l w.val (r i.val) (wi i.val).val d) ∨
              (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, r i.val = x) := by
          apply forall_congr'; intro d; apply or_congr
          · constructor
            · rintro ⟨i, hi, hm⟩; exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hm⟩
            · rintro ⟨⟨i, hi⟩, hm⟩; exact ⟨i, (Finset.mem_filter.mp hi).2, hm⟩
          · apply forall_congr'; intro x; apply imp_congr_right; intro _
            constructor
            · rintro ⟨i, hrec, hne, hlf⟩
              refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrec⟩, ?_⟩⟩, hlf⟩
              intro hm; exact hne (Finset.mem_filter.mp hm).2
            · rintro ⟨⟨i, hi⟩, hlf⟩
              have hsd := Finset.mem_sdiff.mp hi
              refine ⟨i, (Finset.mem_filter.mp hsd.1).2, ?_, hlf⟩
              intro heq; exact hsd.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        simp only [hiff]
      rw [hcov_eq]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)
    refine (umean_mono hF_bound).trans ?_
    rw [← umean_equiv eq3.symm, umean_prod]
    simp_rw [umean_prod]
    have hcM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (M ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : M => rM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, h1.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]; exact h2
    have hcZM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (ZM ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : ZM => rZM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have hsd := Finset.mem_sdiff.mp h1.1
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have hsd := Finset.mem_sdiff.mp hi; have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte]; exact h2
    have hcIZ (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (IZ ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : IZ => rIZ i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have hsd := Finset.mem_sdiff.mp h1.1
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm)
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have hsd := Finset.mem_sdiff.mp hi
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm); have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte]; exact h2
    have hinner (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (umean (RankedWords.Word caps weight) fun w => umean (M → RankedWords.Word caps weight) fun wi =>
          if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l w.val (eq3.symm (rM, rZM, rIZ) i.val) (wi i).val d) ∨
            (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, eq3.symm (rM, rZM, rIZ) i.val = x))
          then (1 : ℚ) else 0) =
        (umean (RankedWords.Word caps weight) fun w => umean (M → RankedWords.Word caps weight) fun wi =>
          if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l w.val (rM i) (wi i).val d) ∨
            (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, rZM i = x))
          then (1 : ℚ) else 0) := by
      apply umean_congr; intro w; apply umean_congr; intro wi
      have hargM (i : M) : eq3.symm (rM, rZM, rIZ) i.val = rM i := by simp [eq3, i.property]
      have hargZM (i : ZM) : eq3.symm (rM, rZM, rIZ) i.val = rZM i := by
        have hsd := Finset.mem_sdiff.mp i.property; simp [eq3, hsd.1, hsd.2]
      simp_rw [hargM, hargZM]
    simp_rw [hcM, hcZM, hcIZ, hinner, umean_mul_left]
    -- Evaluate inner `umean` over `IZ` via `umean_hit_count`!
    have hIZ_ev (rM : M → Nibble) (rZM : ZM → Nibble) :
        umean (IZ → Nibble) (fun rIZ =>
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card +
             (Finset.univ.filter fun i : IZ => rIZ i = l).card)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card))) =
        ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card)) := by
      simpa only [hIZ_card, Nat.cast_ofNat] using umean_hit_count (α := IZ) (d := 16) (by decide) l
        (fun b => interp (read oldMat
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card)))
    simp_rw [hIZ_ev]
    -- Apply `umean_hit_fiber` on BOTH `M` (giving `H ⊆ M`, `gO : O → {x ≠ l}`) and `ZM` (giving `A ⊆ ZM`, `gU : U → {x ≠ l}`)!
    rw [umean_hit_fiber (by decide : 2 ≤ 16) l]
    simp_rw [umean_hit_fiber (α := ZM) (by decide : 2 ≤ 16) l]
    -- Swap `umean gO` inside `∑ A`!
    simp_rw [umean_sum, umean_mul_left]
    have hHA_le (H : Finset M) (A : Finset ZM) :
        umean ({i : M // i ∉ H} → {x : Nibble // x ≠ l}) (fun gO =>
          umean ({i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) fun gU =>
            (umean (RankedWords.Word caps weight) fun w => umean (M → RankedWords.Word caps weight) fun wi =>
              if (∀ d : Fin 4,
                (∃ i : M, priorMeetsGL l w.val (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) (wi i).val d) ∨
                (∀ x : Fin 16, inSibBlock d l x →
                  ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x))
              then (1 : ℚ) else 0) *
            (∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
              interp (read oldMat
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l).card +
                 (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l).card + b)
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l).card +
                 (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l).card)))) ≤
        interp (f5LocalGLHi is0 H.card (m - H.card) (z - m - A.card)) *
          (∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat (H.card + A.card + b) (H.card + A.card))) := by
      have hfH (gO : {i : M // i ∉ H} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l) = H := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (gO ⟨i, hi⟩).property]
      have hfA (gU : {i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l) = A := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi, (gU ⟨i, hi⟩).property]
      simp_rw [hfH, hfA, umean_mul_right]
      have htail_nn : 0 ≤ ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat (H.card + A.card + b) (H.card + A.card)) :=
        Finset.sum_nonneg fun b _ => mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (interp_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      let O := {i : M // i ∉ H}
      let U := {i : ZM // i ∉ A}
      have hHc : Fintype.card H = H.card := Fintype.card_coe H
      have hOc : Fintype.card O = m - H.card := by
        have hMc : M.card = m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hMc]
      have hUc : Fintype.card U = z - m - A.card := by
        have hZMc : ZM.card = z - m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hZMc]
      let W := RankedWords.Word caps weight
      let eO : (O → {x : Nibble // x ≠ l}) × (O → W) ≃ (O → {x : Nibble // x ≠ l} × W) :=
        (funProdEquiv O {x : Nibble // x ≠ l} W).symm
      let eAll : ((O → {x : Nibble // x ≠ l}) × (U → {x : Nibble // x ≠ l}) × W × (H → W) × (O → W)) ≃
          (W × (((H → W) × (O → {x : Nibble // x ≠ l} × W)) × (U → {x : Nibble // x ≠ l}))) :=
        { toFun := fun ⟨gO, gU, w, wH, wO⟩ => (w, ((wH, eO (gO, wO)), gU))
          invFun := fun ⟨w, ((wH, go), gU)⟩ => ((eO.symm go).1, gU, w, wH, (eO.symm go).2)
          left_inv := fun ⟨gO, gU, w, wH, wO⟩ => by simp [eO]
          right_inv := fun ⟨w, ((wH, go), gU)⟩ => by simp [eO] }
      have hreord :
          umean (O → {x : Nibble // x ≠ l}) (fun gO => umean (U → {x : Nibble // x ≠ l}) fun gU =>
            umean W fun w => umean (M → W) fun wi =>
              if (∀ d : Fin 4,
                (∃ i : M, priorMeetsGL l w.val (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) (wi i).val d) ∨
                (∀ x : Fin 16, inSibBlock d l x →
                  ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x))
              then (1 : ℚ) else 0) =
          umean (W × (((H → W) × (O → {x : Nibble // x ≠ l} × W)) × (U → {x : Nibble // x ≠ l}))) (fun p =>
            if (∀ d : Fin 4, (∃ h : H, hitMeetsGL caps weight p.1 (p.2.1.1 h) d) ∨
                (∃ o : O, otherMeetsGL caps weight l p.1 (p.2.1.2 o) d) ∨
                crossCoversBlock l p.2.2 d)
            then (1 : ℚ) else 0) := by
        rw [← umean_equiv eAll]
        simp_rw [umean_split_finset H (A := W)]
        rw [umean_prod]; apply umean_congr; intro gO
        rw [umean_prod]; apply umean_congr; intro gU
        rw [umean_prod]; apply umean_congr; intro w
        rw [umean_prod]; apply umean_congr; intro wH
        apply umean_congr; intro wO
        have hiff : (∀ d : Fin 4,
              (∃ i : M, priorMeetsGL l w.val (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val)
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩).val d) ∨
              (∀ x : Fin 16, inSibBlock d l x →
                ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x)) ↔
            (∀ d : Fin 4, (∃ h : H, hitMeetsGL caps weight w (wH h) d) ∨
              (∃ o : O, otherMeetsGL caps weight l w (gO o, wO o) d) ∨
              crossCoversBlock l gU d) := by
          apply forall_congr'; intro d
          constructor
          · rintro (⟨i, hi⟩ | hcr)
            · by_cases hmem : i ∈ H
              · left; refine ⟨⟨i, hmem⟩, ?_⟩
                simp only [hmem, ↓reduceDIte, priorMeetsGL] at hi
                rcases hi with hsib | ⟨_, hle⟩
                · exact False.elim (inSibBlock_ne l l d hsib rfl)
                · exact hle
              · right; left; refine ⟨⟨i, hmem⟩, ?_⟩
                simp only [hmem, ↓reduceDIte, priorMeetsGL] at hi
                exact hi
            · right; right; intro x hx
              obtain ⟨i, hi⟩ := hcr x hx
              by_cases hmem : i ∈ A
              · simp only [hmem, ↓reduceDIte] at hi
                exact False.elim (inSibBlock_ne l x d hx hi.symm)
              · simp only [hmem, ↓reduceDIte] at hi
                exact ⟨⟨i, hmem⟩, hi⟩
          · rintro (⟨⟨i, hmem⟩, hh⟩ | ⟨⟨i, hmem⟩, ho⟩ | hcr)
            · left; refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeetsGL]
              exact Or.inr ⟨rfl, hh⟩
            · left; refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeetsGL]
              exact ho
            · right; intro x hx
              obtain ⟨⟨i, hmem⟩, hi⟩ := hcr x hx
              exact ⟨i, by simp only [hmem, ↓reduceDIte]; exact hi⟩
        simp only [eAll, eO, funProdEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        exact if_congr hiff rfl rfl
      rw [hreord]
      have hloc := guardless_local_umean is0 l H O U
      rw [hHc, hOc, hUc] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
            ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card M - H.card) *
            ∑ A ∈ (Finset.univ : Finset ZM).powerset,
              ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card ZM - A.card) *
              (interp (f5LocalGLHi is0 H.card (m - H.card) (z - m - A.card)) *
                ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                  interp (read oldMat (H.card + A.card + b) (H.card + A.card))) := by
          apply Finset.sum_le_sum; intro H _
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          apply Finset.sum_le_sum; intro A _
          exact mul_le_mul_of_nonneg_left (hHA_le H A) (by positivity)
      _ = scoreStepGL (fun v o u => interp (f5LocalGLHi is0 v o u))
            (fun z' m' => interp (read oldMat z' m')) q z m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
            (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
          unfold scoreStepGL; rw [hM_card]
          apply Finset.sum_congr rfl; intro v _
          have hA_fib (H : Finset M) (hHv : H.card = v) :
              (∑ A ∈ (Finset.univ : Finset ZM).powerset,
                ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card ZM - A.card) *
                (interp (f5LocalGLHi is0 H.card (m - H.card) (z - m - A.card)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (H.card + A.card + b) (H.card + A.card)))) =
              ∑ a ∈ Finset.range (z - m + 1),
                binomPmf (1 / 16) (z - m) a * interp (f5LocalGLHi is0 v (m - v) (z - m - a)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (v + a + b) (v + a)) := by
            rw [hHv, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ZM + 1))
              (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A))), hZM_card]
            apply Finset.sum_congr rfl; intro a _
            have hc : ∑ A ∈ (Finset.univ : Finset ZM).powerset.filter (fun A => A.card = a),
                ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (z - m - A.card) *
                (interp (f5LocalGLHi is0 v (m - v) (z - m - A.card)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (v + A.card + b) (v + A.card))) =
                ((Finset.univ : Finset ZM).powersetCard a).card •
                  (((1 : ℚ) / 16) ^ a * ((1 : ℚ) - 1 / 16) ^ (z - m - a) *
                   (interp (f5LocalGLHi is0 v (m - v) (z - m - a)) *
                    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                      interp (read oldMat (v + a + b) (v + a)))) := by
              rw [Finset.powersetCard_eq_filter]
              rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2]), Finset.sum_const]
            rw [hc, Finset.card_powersetCard, Finset.card_univ, hZM_card, nsmul_eq_mul, binomPmf]
            ring
          have hcH : ∑ H ∈ (Finset.univ : Finset M).powerset.filter (fun H => H.card = v),
              ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (m - H.card) *
              (∑ A ∈ (Finset.univ : Finset ZM).powerset,
                ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card ZM - A.card) *
                (interp (f5LocalGLHi is0 H.card (m - H.card) (z - m - A.card)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (H.card + A.card + b) (H.card + A.card)))) =
              ((Finset.univ : Finset M).powersetCard v).card •
                (((1 : ℚ) / 16) ^ v * ((1 : ℚ) - 1 / 16) ^ (m - v) *
                 ∑ a ∈ Finset.range (z - m + 1),
                   binomPmf (1 / 16) (z - m) a * interp (f5LocalGLHi is0 v (m - v) (z - m - a)) *
                     ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                       interp (read oldMat (v + a + b) (v + a))) := by
            rw [Finset.powersetCard_eq_filter]
            rw [Finset.sum_congr rfl (fun H hH => by
              have hHv := (Finset.mem_filter.mp hH).2
              rw [hA_fib H hHv, hHv]), Finset.sum_const]
          rw [hcH, Finset.card_powersetCard, Finset.card_univ, hM_card, nsmul_eq_mul, binomPmf]
          ring
  have h1 := (umean_mono hstep).trans_eq (umean_const _ _)
  have hz : z ≤ q := Finset.card_le_univ _
  have hm : m ≤ z := Finset.card_le_card hMsubZ
  exact h1.trans (scoreStepGL_le is0 q z m hz hm (fun _ _ _ _ => interp_nonneg _) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => interp_nonneg _) (fun _ _ _ _ => le_rfl))

/-- Initial owner `(uInit : Fin 32 ≃ Fin 2 × Nibble)` transition bound. -/
theorem initial_owner_bound {I : Type*} [Fintype I] [DecidableEq I]
    (oldMat : Mat) (F : (I → Owner) → Owner → ℚ)
    (hF0 : ∀ p t, 0 ≤ F p t)
    (hF : ∀ p t, F p t ≤ interp (read oldMat (sameRecent p t).card (sameOwner p t).card)) :
    umean (Fin BGS_U) (fun ut => umean (I → Fin BGS_U) fun ui =>
      F (fun i => initOwner (ui i)) (initOwner ut)) ≤
      interp (initial (Fintype.card I) (bins 16 (Fintype.card I)) (bins 2 (Fintype.card I)) oldMat) := by
  classical
  let q := Fintype.card I
  let uEq : Fin BGS_U ≃ Fin 2 × Nibble :=
    { toFun := fun u => (⟨u.val / 16, by have := u.isLt; unfold BGS_U at this; omega⟩,
                         ⟨u.val % 16, Nat.mod_lt _ (by decide)⟩)
      invFun := fun p => ⟨p.1.val * 16 + p.2.val, by have := p.1.isLt; have := p.2.isLt; unfold BGS_U; omega⟩
      left_inv := fun u => Fin.ext (by dsimp; have := Nat.div_add_mod u.val 16; omega)
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt] }
  have hinit_eq (p : Fin 2 × Nibble) : initOwner (uEq.symm p) = Owner.initial p.1 p.2 := by
    rcases p with ⟨a, b⟩; unfold initOwner uEq Owner.initial
    simp only [Equiv.coe_fn_symm_mk]
    congr 1 <;> apply Fin.ext <;> dsimp
    · rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  let eFn : (I → Fin BGS_U) ≃ (I → Fin 2) × (I → Nibble) :=
    (Equiv.arrowCongr (Equiv.refl I) uEq).trans (funProdEquiv I (Fin 2) Nibble)
  have hstep : umean (Fin BGS_U) (fun ut => umean (I → Fin BGS_U) fun ui =>
      F (fun i => initOwner (ui i)) (initOwner ut)) ≤
      scoreInitial (fun z m => interp (read oldMat z m)) q := by
    rw [← umean_equiv uEq.symm, umean_prod]
    have hper : ∀ a_t : Fin 2, ∀ b_t : Nibble,
        umean (I → Fin BGS_U) (fun ui => F (fun i => initOwner (ui i)) (initOwner (uEq.symm (a_t, b_t)))) ≤
        scoreInitial (fun z m => interp (read oldMat z m)) q := by
      intro a_t b_t
      rw [← umean_equiv eFn.symm, umean_prod]
      have hswap : umean (I → Fin 2) (fun ai => umean (I → Nibble) fun bi =>
          F (fun i => initOwner (eFn.symm (ai, bi) i)) (initOwner (uEq.symm (a_t, b_t)))) =
        umean (I → Nibble) (fun bi => umean (I → Fin 2) fun ai =>
          F (fun i => Owner.initial (ai i) (bi i)) (Owner.initial a_t b_t)) := by
        rw [← umean_prod (f := fun p : (I → Fin 2) × (I → Nibble) =>
              F (fun i => initOwner (eFn.symm p i)) (initOwner (uEq.symm (a_t, b_t)))),
            ← umean_prod (f := fun p : (I → Nibble) × (I → Fin 2) =>
              F (fun i => Owner.initial (p.2 i) (p.1 i)) (Owner.initial a_t b_t))]
        rw [← umean_equiv (Equiv.prodComm (I → Nibble) (I → Fin 2))]
        apply umean_congr; rintro ⟨bi, ai⟩
        dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
        rw [hinit_eq]
        congr 1; funext i
        have hi : eFn.symm (ai, bi) i = uEq.symm (ai i, bi i) := rfl
        rw [hi, hinit_eq]
      rw [hswap]
      have hbi (bi : I → Nibble) :
          umean (I → Fin 2) (fun ai => F (fun i => Owner.initial (ai i) (bi i)) (Owner.initial a_t b_t)) ≤
          ∑ m ∈ Finset.range ((Finset.univ.filter fun i => bi i = b_t).card + 1),
            binomPmf (1 / 2) (Finset.univ.filter fun i => bi i = b_t).card m *
              interp (read oldMat (Finset.univ.filter fun i => bi i = b_t).card m) := by
        let Z := Finset.univ.filter fun i : I => bi i = b_t
        have hF' (ai : I → Fin 2) :
            F (fun i => Owner.initial (ai i) (bi i)) (Owner.initial a_t b_t) ≤
            interp (read oldMat Z.card (Finset.univ.filter fun i : Z => ai i.val = a_t).card) := by
          have hz_eq : sameRecent (fun i => Owner.initial (ai i) (bi i)) (Owner.initial a_t b_t) = Z := rfl
          have hm_eq : (sameOwner (fun i => Owner.initial (ai i) (bi i)) (Owner.initial a_t b_t)).card =
              (Finset.univ.filter fun i : Z => ai i.val = a_t).card := by
            refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩) ?_ ?_ ?_
            · exact congrArg Owner.recent (Finset.mem_filter.mp hi).2
            · intro i hi
              have ho := congrArg Owner.older (Finset.mem_filter.mp hi).2
              simp only [Owner.initial] at ho
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simpa using congrArg Fin.val ho)⟩
            · intro a _ b _ h; exact congrArg Subtype.val h
            · intro ⟨i, hi⟩ h
              have hbi_eq : bi i = b_t := (Finset.mem_filter.mp hi).2
              have hai_eq : ai i = a_t := (Finset.mem_filter.mp h).2
              refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              simp [hai_eq, hbi_eq]
          have := hF (fun i => Owner.initial (ai i) (bi i)) (Owner.initial a_t b_t)
          rwa [hz_eq, hm_eq] at this
        refine (umean_mono hF').trans ?_
        rw [umean_restrict_finset Z (f := fun aZ : Z → Fin 2 =>
          interp (read oldMat Z.card (Finset.univ.filter fun i : Z => aZ i = a_t).card))]
        simpa only [Fintype.card_coe, Nat.cast_ofNat] using
          le_of_eq (umean_hit_count (α := Z) (d := 2) (by decide) a_t (fun m => interp (read oldMat Z.card m)))
      refine (umean_mono hbi).trans ?_
      unfold scoreInitial
      simpa only [q, Nat.cast_ofNat] using le_of_eq (umean_hit_count (α := I) (d := 16) (by decide) b_t
        (fun z => ∑ m ∈ Finset.range (z + 1), binomPmf (1 / 2) z m * interp (read oldMat z m)))
    exact (umean_mono fun a_t => (umean_mono (hper a_t)).trans_eq (umean_const _ _)).trans_eq (umean_const _ _)
  exact hstep.trans (scoreInitial_le q (fun _ _ _ _ => interp_nonneg _) (fun _ _ _ _ => le_rfl))

/-! ### 12-Round Split Payload (`UpperPay × LowerPay`) & 4-Term Firewall Assembly -/

/-- Rounds `6..11` (`l_6..l_10, w_6..w_10, l_11, w_11`). -/
abbrev LoTape : Nat → Type
  | 0 => Fin 8 × Exponents shapeL
  | k + 1 => (Nibble × RankedWords.Word rglCaps 11) × LoTape k

noncomputable instance instFintypeLoTape : ∀ k, Fintype (LoTape k)
  | 0 => inferInstance
  | k + 1 => @instFintypeProd _ _ inferInstance (instFintypeLoTape k)

/-- Rounds `0..4` (`uInit, l_0..l_4, w_0..w_4`). -/
abbrev Pre5Pay : Type :=
  Fin BGS_U × (Nibble × RankedWords.Word r0Caps 12) ×
  (Nibble × RankedWords.Word rglCaps 11) ×
  (Nibble × RankedWords.Word rglCaps 11) ×
  (Nibble × RankedWords.Word rglCaps 11) ×
  (Nibble × RankedWords.Word rglCaps 11)

/-- Rounds `0..5` (`Pre5Pay` + round `5` guarded `(l_5, w_5)`), 100% disjoint from `LoTape 5`. -/
abbrev UpperPay : Type := Pre5Pay × (Nibble × Exponents shapeG)

/-- Non-position payload `BgsPay ≃ UpperPay × LoTape 5`. -/
abbrev BgsPay : Type := UpperPay × LoTape 5

noncomputable def mkDecFromPay (pos : Position) (x : BgsPay) : HMsgDecoded :=
  let (((u, (l0, w0), (l1, w1), (l2, w2), (l3, w3), (l4, w4)), (l5, w5)),
       ((l6, w6), ((l7, w7), ((l8, w8), ((l9, w9), ((l10, w10), (l11, w11))))))) := x
  { pos := pos
    uInit := u
    edges11 := fun k =>
      match k.val with
      | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5
      | 6 => l6 | 7 => l7 | 8 => l8 | 9 => l9 | _ => l10
    edge11 := l11
    rk0 := r0WordEquiv.symm w0
    rkGL := fun k =>
      match k.val with
      | 0 => rglWordEquiv.symm w1 | 1 => rglWordEquiv.symm w2
      | 2 => rglWordEquiv.symm w3 | 3 => rglWordEquiv.symm w4
      | 4 => rglWordEquiv.symm w6 | 5 => rglWordEquiv.symm w7
      | 6 => rglWordEquiv.symm w8 | 7 => rglWordEquiv.symm w9
      | _ => rglWordEquiv.symm w10
    rkG5 := rgWordEquiv.symm w5
    rkL := rlWordEquiv.symm w11 }

noncomputable def hmsgPayEquiv : HMsgDecoded ≃ Position × BgsPay where
  toFun d :=
    (d.pos,
     (((d.uInit,
        (d.edges11 ⟨0, by decide⟩, r0WordEquiv d.rk0),
        (d.edges11 ⟨1, by decide⟩, rglWordEquiv (d.rkGL ⟨0, by decide⟩)),
        (d.edges11 ⟨2, by decide⟩, rglWordEquiv (d.rkGL ⟨1, by decide⟩)),
        (d.edges11 ⟨3, by decide⟩, rglWordEquiv (d.rkGL ⟨2, by decide⟩)),
        (d.edges11 ⟨4, by decide⟩, rglWordEquiv (d.rkGL ⟨3, by decide⟩))),
       (d.edges11 ⟨5, by decide⟩, rgWordEquiv d.rkG5)),
      ((d.edges11 ⟨6, by decide⟩, rglWordEquiv (d.rkGL ⟨4, by decide⟩)),
       ((d.edges11 ⟨7, by decide⟩, rglWordEquiv (d.rkGL ⟨5, by decide⟩)),
        ((d.edges11 ⟨8, by decide⟩, rglWordEquiv (d.rkGL ⟨6, by decide⟩)),
         ((d.edges11 ⟨9, by decide⟩, rglWordEquiv (d.rkGL ⟨7, by decide⟩)),
          ((d.edges11 ⟨10, by decide⟩, rglWordEquiv (d.rkGL ⟨8, by decide⟩)),
           (d.edge11, rlWordEquiv d.rkL))))))))
  invFun p := mkDecFromPay p.1 p.2
  left_inv d := by
    cases d with
    | mk pos u e11 eL r0 rGL rG rL =>
      simp only [mkDecFromPay, Equiv.symm_apply_apply, HMsgDecoded.mk.injEq, true_and, and_true]
      constructor
      · funext k; fin_cases k <;> rfl
      · funext k; fin_cases k <;> simp
  right_inv p := by
    rcases p with ⟨pos, ⟨⟨⟨u, ⟨l0, w0⟩, ⟨l1, w1⟩, ⟨l2, w2⟩, ⟨l3, w3⟩, ⟨l4, w4⟩⟩, ⟨l5, w5⟩⟩,
      ⟨⟨l6, w6⟩, ⟨⟨l7, w7⟩, ⟨⟨l8, w8⟩, ⟨⟨l9, w9⟩, ⟨⟨l10, w10⟩, ⟨l11, w11⟩⟩⟩⟩⟩⟩⟩⟩
    simp only [mkDecFromPay, Equiv.apply_symm_apply, rgWordEquiv_apply_symm, rlWordEquiv_apply_symm]

/-- Lower-6 recursive direct coverage predicate on `LoTape k` (`k = 5` matches `ForgeLower6Direct`). -/
def passLo {I : Type*} : (k : Nat) → (I → Owner) → Owner → LoTape k → (I → LoTape k) → Prop
  | 0, p, t, x, h => covG shapeL p t x.1 (fun i => (h i).1) x.2 (fun i => (h i).2)
  | k + 1, p, t, x, h =>
    covGL p t x.1.1 (fun i => (h i).1.1) x.1.2 (fun i => (h i).1.2) ∧
      passLo k (fun i => (p i).shift (h i).1.1) (t.shift x.1.1) x.2 (fun i => (h i).2)

/-- Lower-6 DP bound: for every `k`, averaging `passLo k` over `LoTape k` is bounded by `iterate ... k (f5TermL q)`. -/
theorem passLo_bound {I : Type*} [Fintype I] [DecidableEq I] (k : Nat) (p : I → Owner) (t : Owner) :
    umean (LoTape k) (fun x => umean (I → LoTape k) fun h => if passLo k p t x h then (1 : ℚ) else 0) ≤
      interp (read (iterate (Fintype.card I) (bins 16 (Fintype.card I)) (f5KernelGL false (Fintype.card I)) k
        (f5TermL (Fintype.card I))) (sameRecent p t).card (sameOwner p t).card) := by
  induction k generalizing p t with
  | zero =>
    simp only [iterate, passLo]
    let eH : (I → LoTape 0) ≃ (I → Edge shapeL) × (I → Exponents shapeL) :=
      funProdEquiv I (Edge shapeL) (Exponents shapeL)
    rw [umean_prod]
    dsimp only
    have hsw : ∀ l : Edge shapeL,
        umean (Exponents shapeL) (fun w => umean (I → LoTape 0) fun h =>
          if covG shapeL p t l (fun i => (h i).1) w (fun i => (h i).2) then (1 : ℚ) else 0) =
        umean (I → Edge shapeL) (fun r => umean (Exponents shapeL) fun w => umean (I → Exponents shapeL) fun wi =>
          if covG shapeL p t l r w wi then (1 : ℚ) else 0) := by
      intro l
      simp_rw [← umean_equiv eH.symm, umean_prod]
      exact umean_comm _
    have hfin : (umean (Fin 8) fun l => umean (Exponents shapeL) fun w => umean (I → LoTape 0) fun h =>
          if covG shapeL p t l (fun i => (h i).1) w (fun i => (h i).2) then (1 : ℚ) else 0) =
        umean (Edge shapeL) fun l => umean (I → Edge shapeL) fun r =>
          umean (Exponents shapeL) fun w => umean (I → Exponents shapeL) fun wi =>
            if covG shapeL p t l r w wi then (1 : ℚ) else 0 :=
      umean_congr hsw
    exact (umean_fintype_congr _ _ _).trans_le (hfin.trans_le (termG_round_bound true p t))
  | succ k ih =>
    have hiter : iterate (Fintype.card I) (bins 16 (Fintype.card I)) (f5KernelGL false (Fintype.card I)) (k + 1)
        (f5TermL (Fintype.card I)) =
      step (Fintype.card I) (bins 16 (Fintype.card I)) (f5KernelGL false (Fintype.card I))
        (iterate (Fintype.card I) (bins 16 (Fintype.card I)) (f5KernelGL false (Fintype.card I)) k
          (f5TermL (Fintype.card I))) := by
      clear ih p t
      generalize f5TermL (Fintype.card I) = init
      induction k generalizing init with
      | zero => rfl
      | succ k ihk => exact ihk (step _ _ _ init)
    rw [hiter]
    let eH1 : (I → LoTape (k + 1)) ≃ (I → Nibble × RankedWords.Word rglCaps 11) × (I → LoTape k) :=
      funProdEquiv I (Nibble × RankedWords.Word rglCaps 11) (LoTape k)
    let eH0 : (I → Nibble × RankedWords.Word rglCaps 11) ≃ (I → Nibble) × (I → RankedWords.Word rglCaps 11) :=
      funProdEquiv I Nibble (RankedWords.Word rglCaps 11)
    have hrew : umean (LoTape (k + 1)) (fun x => umean (I → LoTape (k + 1)) fun h =>
          if passLo (k + 1) p t x h then (1 : ℚ) else 0) =
        umean Nibble (fun l => umean (I → Nibble) fun r =>
          umean (RankedWords.Word rglCaps 11) fun w => umean (I → RankedWords.Word rglCaps 11) fun wi =>
            (if covGL p t l r w wi then (1 : ℚ) else 0) *
            umean (LoTape k) (fun x' => umean (I → LoTape k) fun h' =>
              if passLo k (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
      rw [umean_prod, umean_prod]
      apply umean_congr; intro l
      have h1 : ∀ w : RankedWords.Word rglCaps 11,
          umean (LoTape k) (fun x' => umean (I → LoTape (k + 1)) fun h =>
            if passLo (k + 1) p t ((l, w), x') h then (1 : ℚ) else 0) =
          umean (I → Nibble) (fun r => umean (I → RankedWords.Word rglCaps 11) fun wi =>
            (if covGL p t l r w wi then (1 : ℚ) else 0) *
            umean (LoTape k) (fun x' => umean (I → LoTape k) fun h' =>
              if passLo k (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
        intro w
        simp_rw [← umean_equiv eH1.symm, umean_prod, ← umean_equiv eH0.symm, umean_prod]
        rw [umean_comm]
        apply umean_congr; intro r
        rw [umean_comm]
        apply umean_congr; intro wi
        rw [← umean_mul_left]
        apply umean_congr; intro x'
        rw [← umean_mul_left]
        apply umean_congr; intro h'
        by_cases hc : covGL p t l r w wi
        · simp only [passLo, eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, true_and, one_mul]
        · simp only [passLo, eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, false_and, zero_mul]
      simp_rw [h1]
      exact umean_comm _
    rw [hrew]
    exact stepGL_round_bound false p t _
      (fun p' t' => umean (LoTape k) fun x' => umean (I → LoTape k) fun h' =>
        if passLo k p' t' x' h' then (1 : ℚ) else 0)
      (fun _ _ => umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)
      (fun p' t' => ih p' t')

/-- Helper: extract `(l_0..l_4)` from `Pre5Pay` for `BU_Upper`. -/
def pre5Edges (x : Pre5Pay) : Fin 5 → Nibble
  | ⟨0, _⟩ => x.2.1.1
  | ⟨1, _⟩ => x.2.2.1.1
  | ⟨2, _⟩ => x.2.2.2.1.1
  | ⟨3, _⟩ => x.2.2.2.2.1.1
  | ⟨4, _⟩ => x.2.2.2.2.2.1

/-- Helper: extract `(l_6..l_10)` from `LoTape 5` for `BU_Lower`. -/
def lo5Edges (x : LoTape 5) : Fin 5 → Nibble
  | ⟨0, _⟩ => x.1.1
  | ⟨1, _⟩ => x.2.1.1
  | ⟨2, _⟩ => x.2.2.1.1
  | ⟨3, _⟩ => x.2.2.2.1.1
  | ⟨4, _⟩ => x.2.2.2.2.1.1

/-- Round-5 owner from `Pre5Pay`. -/
def pre5Owner5 (x : Pre5Pay) : Owner := ⟨x.2.2.2.2.1.1, x.2.2.2.2.2.1⟩

/-- Round-6 owner from `UpperPay`. -/
def upperOwner6 (x : UpperPay) : Owner := (pre5Owner5 x.1).shift x.2.1

/-- Direct upper-6 predicate on `UpperPay` (matches `ForgeUpper6Direct`). -/
def passUp6 {I : Type*} (t : UpperPay) (H : I → UpperPay) : Prop :=
  let o0t := initOwner t.1.1
  let o0i (i : I) := initOwner (H i).1.1
  let o1t := o0t.shift t.1.2.1.1
  let o1i (i : I) := (o0i i).shift (H i).1.2.1.1
  let o2t := o1t.shift t.1.2.2.1.1
  let o2i (i : I) := (o1i i).shift (H i).1.2.2.1.1
  let o3t := o2t.shift t.1.2.2.2.1.1
  let o3i (i : I) := (o2i i).shift (H i).1.2.2.2.1.1
  let o4t := o3t.shift t.1.2.2.2.2.1.1
  let o4i (i : I) := (o3i i).shift (H i).1.2.2.2.2.1.1
  let o5t := o4t.shift t.1.2.2.2.2.2.1
  let o5i (i : I) := (o4i i).shift (H i).1.2.2.2.2.2.1
  covGL o0i o0t t.1.2.1.1 (fun i => (H i).1.2.1.1) t.1.2.1.2 (fun i => (H i).1.2.1.2) ∧
  covGL o1i o1t t.1.2.2.1.1 (fun i => (H i).1.2.2.1.1) t.1.2.2.1.2 (fun i => (H i).1.2.2.1.2) ∧
  covGL o2i o2t t.1.2.2.2.1.1 (fun i => (H i).1.2.2.2.1.1) t.1.2.2.2.1.2 (fun i => (H i).1.2.2.2.1.2) ∧
  covGL o3i o3t t.1.2.2.2.2.1.1 (fun i => (H i).1.2.2.2.2.1.1) t.1.2.2.2.2.1.2 (fun i => (H i).1.2.2.2.2.1.2) ∧
  covGL o4i o4t t.1.2.2.2.2.2.1 (fun i => (H i).1.2.2.2.2.2.1) t.1.2.2.2.2.2.2 (fun i => (H i).1.2.2.2.2.2.2) ∧
  covG shapeG o5i o5t t.2.1 (fun i => (H i).2.1) t.2.2 (fun i => (H i).2.2)

/-- Generic upper-6 peel lemma: given any nonneg continuation `G : (I → Owner) → Owner → ℚ`
    bounded by `interp (read mat z m)` at round 6, averaging `(if passUp6 t H then 1 else 0) * G`
    over `UpperPay × (I → UpperPay)` is bounded by `initial q ... (step K0 (iter 4 KGL (step KG mat)))`. -/
private theorem passUp6_weighted_bound {I : Type*} [Fintype I] [DecidableEq I]
    (mat5 : Mat) (F5 : (I → Owner) → Owner → ℚ)
    (hF5_0 : ∀ p t, 0 ≤ F5 p t)
    (hF5 : ∀ p t, F5 p t ≤ interp (read mat5 (sameRecent p t).card (sameOwner p t).card)) :
    let q := Fintype.card I
    umean (Fin BGS_U) (fun ut => umean (I → Fin BGS_U) fun ui =>
      umean Nibble fun l0t => umean (I → Nibble) fun l0i =>
      umean (RankedWords.Word r0Caps 12) fun w0t => umean (I → RankedWords.Word r0Caps 12) fun w0i =>
      umean Nibble fun l1t => umean (I → Nibble) fun l1i =>
      umean (RankedWords.Word rglCaps 11) fun w1t => umean (I → RankedWords.Word rglCaps 11) fun w1i =>
      umean Nibble fun l2t => umean (I → Nibble) fun l2i =>
      umean (RankedWords.Word rglCaps 11) fun w2t => umean (I → RankedWords.Word rglCaps 11) fun w2i =>
      umean Nibble fun l3t => umean (I → Nibble) fun l3i =>
      umean (RankedWords.Word rglCaps 11) fun w3t => umean (I → RankedWords.Word rglCaps 11) fun w3i =>
      umean Nibble fun l4t => umean (I → Nibble) fun l4i =>
      umean (RankedWords.Word rglCaps 11) fun w4t => umean (I → RankedWords.Word rglCaps 11) fun w4i =>
        let o0t := initOwner ut; let o0i i := initOwner (ui i)
        let o1t := o0t.shift l0t; let o1i i := (o0i i).shift (l0i i)
        let o2t := o1t.shift l1t; let o2i i := (o1i i).shift (l1i i)
        let o3t := o2t.shift l2t; let o3i i := (o2i i).shift (l2i i)
        let o4t := o3t.shift l3t; let o4i i := (o3i i).shift (l3i i)
        let o5t := o4t.shift l4t; let o5i i := (o4i i).shift (l4i i)
        (if covGL o0i o0t l0t l0i w0t w0i then (1 : ℚ) else 0) *
        (if covGL o1i o1t l1t l1i w1t w1i then (1 : ℚ) else 0) *
        (if covGL o2i o2t l2t l2i w2t w2i then (1 : ℚ) else 0) *
        (if covGL o3i o3t l3t l3i w3t w3i then (1 : ℚ) else 0) *
        (if covGL o4i o4t l4t l4i w4t w4i then (1 : ℚ) else 0) *
        F5 o5i o5t) ≤
      interp (initial q (bins 16 q) (bins 2 q)
        (step q (bins 16 q) (f5KernelGL true q)
          (iterate q (bins 16 q) (f5KernelGL false q) 4 mat5))) := by
  intro q
  simp only [iterate]
  let peelGL (F : (I → Owner) → Owner → ℚ) (oi : I → Owner) (ot : Owner) : ℚ :=
    umean Nibble fun lt => umean (I → Nibble) fun li =>
      umean (RankedWords.Word rglCaps 11) fun wt => umean (I → RankedWords.Word rglCaps 11) fun wi =>
        (if covGL oi ot lt li wt wi then (1 : ℚ) else 0) * F (fun i => (oi i).shift (li i)) (ot.shift lt)
  let peel0 (F : (I → Owner) → Owner → ℚ) (oi : I → Owner) (ot : Owner) : ℚ :=
    umean Nibble fun lt => umean (I → Nibble) fun li =>
      umean (RankedWords.Word r0Caps 12) fun wt => umean (I → RankedWords.Word r0Caps 12) fun wi =>
        (if covGL oi ot lt li wt wi then (1 : ℚ) else 0) * F (fun i => (oi i).shift (li i)) (ot.shift lt)
  have hpeelGL_nn (F : (I → Owner) → Owner → ℚ) (hF0 : ∀ p t, 0 ≤ F p t) (p : I → Owner) (t : Owner) :
      0 ≤ peelGL F p t :=
    umean_nonneg fun lt => umean_nonneg fun li => umean_nonneg fun wt => umean_nonneg fun wi =>
      mul_nonneg (by by_cases h : covGL p t lt li wt wi <;> simp [h]) (hF0 _ _)
  have hpeel0_nn (F : (I → Owner) → Owner → ℚ) (hF0 : ∀ p t, 0 ≤ F p t) (p : I → Owner) (t : Owner) :
      0 ≤ peel0 F p t :=
    umean_nonneg fun lt => umean_nonneg fun li => umean_nonneg fun wt => umean_nonneg fun wi =>
      mul_nonneg (by by_cases h : covGL p t lt li wt wi <;> simp [h]) (hF0 _ _)
  let F4 := peelGL F5
  let F3 := peelGL F4
  let F2 := peelGL F3
  let F1 := peelGL F2
  let F0 := peel0 F1
  have h4_0 := hpeelGL_nn F5 hF5_0
  have h3_0 := hpeelGL_nn F4 h4_0
  have h2_0 := hpeelGL_nn F3 h3_0
  have h1_0 := hpeelGL_nn F2 h2_0
  have h0_0 := hpeel0_nn F1 h1_0
  have h4 (p : I → Owner) (t : Owner) := stepGL_round_bound false p t mat5 F5 hF5_0 hF5
  have h3 (p : I → Owner) (t : Owner) := stepGL_round_bound false p t _ F4 h4_0 h4
  have h2 (p : I → Owner) (t : Owner) := stepGL_round_bound false p t _ F3 h3_0 h3
  have h1 (p : I → Owner) (t : Owner) := stepGL_round_bound false p t _ F2 h2_0 h2
  have h0 (p : I → Owner) (t : Owner) := stepGL_round_bound true p t _ F1 h1_0 h1
  have hinit := initial_owner_bound _ F0 h0_0 h0
  refine le_trans (le_of_eq ?_) hinit
  apply umean_congr; intro ut; apply umean_congr; intro ui
  dsimp only [F0, F1, F2, F3, F4, peel0, peelGL]
  simp only [← umean_mul_left, ← mul_assoc]

/-- Pull out `Pre5Pay × (I → Pre5Pay)` into nested round expectations. -/
private theorem umean_pre5_nest {I : Type*} [Fintype I] [DecidableEq I] (f : Pre5Pay × (I → Pre5Pay) → ℚ) :
    umean (Pre5Pay × (I → Pre5Pay)) f =
      umean (Fin BGS_U) fun ut => umean (I → Fin BGS_U) fun ui =>
      umean Nibble fun l0t => umean (I → Nibble) fun l0i =>
      umean (RankedWords.Word r0Caps 12) fun w0t => umean (I → RankedWords.Word r0Caps 12) fun w0i =>
      umean Nibble fun l1t => umean (I → Nibble) fun l1i =>
      umean (RankedWords.Word rglCaps 11) fun w1t => umean (I → RankedWords.Word rglCaps 11) fun w1i =>
      umean Nibble fun l2t => umean (I → Nibble) fun l2i =>
      umean (RankedWords.Word rglCaps 11) fun w2t => umean (I → RankedWords.Word rglCaps 11) fun w2i =>
      umean Nibble fun l3t => umean (I → Nibble) fun l3i =>
      umean (RankedWords.Word rglCaps 11) fun w3t => umean (I → RankedWords.Word rglCaps 11) fun w3i =>
      umean Nibble fun l4t => umean (I → Nibble) fun l4i =>
      umean (RankedWords.Word rglCaps 11) fun w4t => umean (I → RankedWords.Word rglCaps 11) fun w4i =>
        f ((ut, (l0t, w0t), (l1t, w1t), (l2t, w2t), (l3t, w3t), (l4t, w4t)),
           fun i => (ui i, (l0i i, w0i i), (l1i i, w1i i), (l2i i, w2i i), (l3i i, w3i i), (l4i i, w4i i))) := by
  let e : (Pre5Pay × (I → Pre5Pay)) ≃
      ((Fin BGS_U × (I → Fin BGS_U)) ×
       ((Nibble × (I → Nibble)) × (RankedWords.Word r0Caps 12 × (I → RankedWords.Word r0Caps 12))) ×
       ((Nibble × (I → Nibble)) × (RankedWords.Word rglCaps 11 × (I → RankedWords.Word rglCaps 11))) ×
       ((Nibble × (I → Nibble)) × (RankedWords.Word rglCaps 11 × (I → RankedWords.Word rglCaps 11))) ×
       ((Nibble × (I → Nibble)) × (RankedWords.Word rglCaps 11 × (I → RankedWords.Word rglCaps 11))) ×
       ((Nibble × (I → Nibble)) × (RankedWords.Word rglCaps 11 × (I → RankedWords.Word rglCaps 11)))) :=
    { toFun := fun ⟨x, h⟩ =>
        ((x.1, fun i => (h i).1),
         ((x.2.1.1, fun i => (h i).2.1.1), (x.2.1.2, fun i => (h i).2.1.2)),
         ((x.2.2.1.1, fun i => (h i).2.2.1.1), (x.2.2.1.2, fun i => (h i).2.2.1.2)),
         ((x.2.2.2.1.1, fun i => (h i).2.2.2.1.1), (x.2.2.2.1.2, fun i => (h i).2.2.2.1.2)),
         ((x.2.2.2.2.1.1, fun i => (h i).2.2.2.2.1.1), (x.2.2.2.2.1.2, fun i => (h i).2.2.2.2.1.2)),
         ((x.2.2.2.2.2.1, fun i => (h i).2.2.2.2.2.1), (x.2.2.2.2.2.2, fun i => (h i).2.2.2.2.2.2)))
      invFun := fun ⟨⟨ut, ui⟩, ⟨⟨l0t, l0i⟩, ⟨w0t, w0i⟩⟩, ⟨⟨l1t, l1i⟩, ⟨w1t, w1i⟩⟩,
          ⟨⟨l2t, l2i⟩, ⟨w2t, w2i⟩⟩, ⟨⟨l3t, l3i⟩, ⟨w3t, w3i⟩⟩, ⟨⟨l4t, l4i⟩, ⟨w4t, w4i⟩⟩⟩ =>
        ((ut, (l0t, w0t), (l1t, w1t), (l2t, w2t), (l3t, w3t), (l4t, w4t)),
         fun i => (ui i, (l0i i, w0i i), (l1i i, w1i i), (l2i i, w2i i), (l3i i, w3i i), (l4i i, w4i i)))
      left_inv := fun ⟨x, h⟩ => rfl
      right_inv := fun ⟨⟨ut, ui⟩, ⟨⟨l0t, l0i⟩, ⟨w0t, w0i⟩⟩, ⟨⟨l1t, l1i⟩, ⟨w1t, w1i⟩⟩,
          ⟨⟨l2t, l2i⟩, ⟨w2t, w2i⟩⟩, ⟨⟨l3t, l3i⟩, ⟨w3t, w3i⟩⟩, ⟨⟨l4t, l4i⟩, ⟨w4t, w4i⟩⟩⟩ => rfl }
  rw [← umean_equiv e.symm]
  simp only [umean_prod]
  rfl

/-- `BU_Upper` expectation over `I → UpperPay` equals `umean_BU_coords_le` (`≤ interp (pBUHi |I|)`). -/
theorem umean_BU_upperPay_le {I : Type*} [Fintype I] [DecidableEq I] :
    umean (I → UpperPay) (fun H =>
      if BU_Upper_Coords (fun r i => pre5Edges (H i).1 r) then (1 : ℚ) else 0) ≤
    interp (pBUHi (Fintype.card I)) := by
  let Rest := Fin BGS_U × RankedWords.Word r0Caps 12 ×
    RankedWords.Word rglCaps 11 × RankedWords.Word rglCaps 11 ×
    RankedWords.Word rglCaps 11 × RankedWords.Word rglCaps 11 × (Nibble × Exponents shapeG)
  haveI : Nonempty Rest :=
    ⟨(⟨0, by decide⟩, r0WordEquiv ⟨0, by decide⟩, rglWordEquiv ⟨0, by decide⟩,
      rglWordEquiv ⟨0, by decide⟩, rglWordEquiv ⟨0, by decide⟩, rglWordEquiv ⟨0, by decide⟩,
      (0, rgWordEquiv ⟨0, by decide⟩))⟩
  let e : (I → UpperPay) ≃ (Fin 5 → I → Nibble) × (I → Rest) :=
    { toFun := fun H =>
        (fun r i => pre5Edges (H i).1 r,
         fun i => ((H i).1.1, (H i).1.2.1.2, (H i).1.2.2.1.2, (H i).1.2.2.2.1.2,
                   (H i).1.2.2.2.2.1.2, (H i).1.2.2.2.2.2.2, (H i).2))
      invFun := fun ⟨ed, rs⟩ i =>
        (((rs i).1,
          (ed ⟨0, by decide⟩ i, (rs i).2.1),
          (ed ⟨1, by decide⟩ i, (rs i).2.2.1),
          (ed ⟨2, by decide⟩ i, (rs i).2.2.2.1),
          (ed ⟨3, by decide⟩ i, (rs i).2.2.2.2.1),
          (ed ⟨4, by decide⟩ i, (rs i).2.2.2.2.2.1)),
         (rs i).2.2.2.2.2.2)
      left_inv := fun H => by funext i; rfl
      right_inv := fun ⟨ed, rs⟩ => by
        apply Prod.ext
        · funext r i; fin_cases r <;> rfl
        · funext i; rfl }
  rw [← umean_equiv e.symm, umean_prod]
  have hconst (ed : Fin 5 → I → Nibble) (rs : I → Rest) :
      (fun r i => pre5Edges (e.symm (ed, rs) i).1 r) = ed := by
    funext r i; fin_cases r <;> rfl
  simp_rw [hconst, umean_const]
  exact umean_BU_coords_le I

/-- `BU_Lower` expectation over `I → LoTape 5` equals `umean_BU_coords_le` (`≤ interp (pBUHi |I|)`). -/
theorem umean_BU_lowerPay_le {I : Type*} [Fintype I] [DecidableEq I] :
    umean (I → LoTape 5) (fun H =>
      if BU_Upper_Coords (fun r i => lo5Edges (H i) r) then (1 : ℚ) else 0) ≤
    interp (pBUHi (Fintype.card I)) := by
  let Rest := RankedWords.Word rglCaps 11 × RankedWords.Word rglCaps 11 ×
    RankedWords.Word rglCaps 11 × RankedWords.Word rglCaps 11 ×
    RankedWords.Word rglCaps 11 × (Fin 8 × Exponents shapeL)
  haveI : Nonempty Rest :=
    ⟨(rglWordEquiv ⟨0, by decide⟩, rglWordEquiv ⟨0, by decide⟩, rglWordEquiv ⟨0, by decide⟩,
      rglWordEquiv ⟨0, by decide⟩, rglWordEquiv ⟨0, by decide⟩, (0, rlWordEquiv ⟨0, by decide⟩))⟩
  let e : (I → LoTape 5) ≃ (Fin 5 → I → Nibble) × (I → Rest) :=
    { toFun := fun H =>
        (fun r i => lo5Edges (H i) r,
         fun i => ((H i).1.2, (H i).2.1.2, (H i).2.2.1.2, (H i).2.2.2.1.2,
                   (H i).2.2.2.2.1.2, (H i).2.2.2.2.2))
      invFun := fun ⟨ed, rs⟩ i =>
        ((ed ⟨0, by decide⟩ i, (rs i).1),
         ((ed ⟨1, by decide⟩ i, (rs i).2.1),
          ((ed ⟨2, by decide⟩ i, (rs i).2.2.1),
           ((ed ⟨3, by decide⟩ i, (rs i).2.2.2.1),
            ((ed ⟨4, by decide⟩ i, (rs i).2.2.2.2.1), (rs i).2.2.2.2.2)))))
      left_inv := fun H => by funext i; rfl
      right_inv := fun ⟨ed, rs⟩ => by
        apply Prod.ext
        · funext r i; fin_cases r <;> rfl
        · funext i; rfl }
  rw [← umean_equiv e.symm, umean_prod]
  have hconst (ed : Fin 5 → I → Nibble) (rs : I → Rest) :
      (fun r i => lo5Edges (e.symm (ed, rs) i) r) = ed := by
    funext r i; fin_cases r <;> rfl
  simp_rw [hconst, umean_const]
  exact umean_BU_coords_le I

/-- Bridge: `bgsCovered` on `mkDecFromPay` implies the 4-term partition on `UpperPay × LoTape 5`. -/
private theorem bgsCovered_pay_partition {I : Type*} (pos : Position) (t : BgsPay) (H : I → BgsPay) :
    bgsCovered (fun i => mkDecFromPay pos (H i)) (mkDecFromPay pos t) →
      (passUp6 t.1 (fun i => (H i).1) ∧ passLo 5 (fun i => upperOwner6 (H i).1) (upperOwner6 t.1) t.2 (fun i => (H i).2)) ∨
      (BU_Upper_Coords (fun r i => pre5Edges (H i).1.1 r) ∧
        passLo 5 (fun i => upperOwner6 (H i).1) (upperOwner6 t.1) t.2 (fun i => (H i).2)) ∨
      (BU_Upper_Coords (fun r i => lo5Edges (H i).2 r) ∧ passUp6 t.1 (fun i => (H i).1)) ∨
      (BU_Upper_Coords (fun r i => pre5Edges (H i).1.1 r) ∧ BU_Upper_Coords (fun r i => lo5Edges (H i).2 r)) := by
  intro hcov
  have hpart := bgsCovered_partition (fun i => mkDecFromPay pos (H i)) (mkDecFromPay pos t) hcov
  have hBU_U : BU_Upper (fun i => mkDecFromPay pos (H i)) ↔
      BU_Upper_Coords (fun r i => pre5Edges (H i).1.1 r) := by
    unfold BU_Upper BU_Upper_Coords
    apply exists_congr; intro r
    fin_cases r <;> rfl
  have hBU_L : BU_Lower (fun i => mkDecFromPay pos (H i)) ↔
      BU_Upper_Coords (fun r i => lo5Edges (H i).2 r) := by
    unfold BU_Lower BU_Upper_Coords
    apply exists_congr; intro r
    fin_cases r <;> rfl
  have hUp : ForgeUpper6Direct (fun i => mkDecFromPay pos (H i)) (mkDecFromPay pos t) →
      passUp6 t.1 (fun i => (H i).1) := by
    rintro ⟨hG, hGL⟩
    have h0 := hGL ⟨0, by decide⟩ (by decide) (by decide)
    have h1 := hGL ⟨1, by decide⟩ (by decide) (by decide)
    have h2 := hGL ⟨2, by decide⟩ (by decide) (by decide)
    have h3 := hGL ⟨3, by decide⟩ (by decide) (by decide)
    have h4 := hGL ⟨4, by decide⟩ (by decide) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [coveredGLDirect, bgsWordGL, mkDecFromPay, bgsOwner, bgsOwnerAux, covGL] using h0
    · simpa [coveredGLDirect, bgsWordGL, mkDecFromPay, bgsOwner, bgsOwnerAux, covGL] using h1
    · simpa [coveredGLDirect, bgsWordGL, mkDecFromPay, bgsOwner, bgsOwnerAux, covGL] using h2
    · simpa [coveredGLDirect, bgsWordGL, mkDecFromPay, bgsOwner, bgsOwnerAux, covGL] using h3
    · simpa [coveredGLDirect, bgsWordGL, mkDecFromPay, bgsOwner, bgsOwnerAux, covGL] using h4
    · intro j; obtain ⟨i, hi, hm⟩ := hG j
      refine ⟨i, ?_, ?_⟩
      · simpa [mkDecFromPay, bgsOwner, bgsOwnerAux] using hi
      · dsimp only [mkDecFromPay, priorMeets] at hm ⊢
        simpa only [rgWordEquiv_apply_symm] using hm
  have hLo : ForgeLower6Direct (fun i => mkDecFromPay pos (H i)) (mkDecFromPay pos t) →
      passLo 5 (fun i => upperOwner6 (H i).1) (upperOwner6 t.1) t.2 (fun i => (H i).2) := by
    rintro ⟨hL, hGL⟩
    have ho6 (x : BgsPay) : bgsOwner (mkDecFromPay pos x) ⟨6, by decide⟩ = upperOwner6 x.1 := by
      rcases x with ⟨⟨⟨u, ⟨l0, w0⟩, ⟨l1, w1⟩, ⟨l2, w2⟩, ⟨l3, w3⟩, ⟨l4, w4⟩⟩, ⟨l5, w5⟩⟩, _⟩
      rfl
    have ho7 (x : BgsPay) : bgsOwner (mkDecFromPay pos x) ⟨7, by decide⟩ = (upperOwner6 x.1).shift x.2.1.1 := by
      rcases x with ⟨⟨⟨u, ⟨l0, w0⟩, ⟨l1, w1⟩, ⟨l2, w2⟩, ⟨l3, w3⟩, ⟨l4, w4⟩⟩, ⟨l5, w5⟩⟩, ⟨⟨l6, w6⟩, _⟩⟩
      rfl
    have ho8 (x : BgsPay) : bgsOwner (mkDecFromPay pos x) ⟨8, by decide⟩ = ((upperOwner6 x.1).shift x.2.1.1).shift x.2.2.1.1 := by
      rcases x with ⟨⟨⟨u, ⟨l0, w0⟩, ⟨l1, w1⟩, ⟨l2, w2⟩, ⟨l3, w3⟩, ⟨l4, w4⟩⟩, ⟨l5, w5⟩⟩, ⟨⟨l6, w6⟩, ⟨⟨l7, w7⟩, _⟩⟩⟩
      rfl
    have ho9 (x : BgsPay) : bgsOwner (mkDecFromPay pos x) ⟨9, by decide⟩ =
        (((upperOwner6 x.1).shift x.2.1.1).shift x.2.2.1.1).shift x.2.2.2.1.1 := by
      rcases x with ⟨⟨⟨u, ⟨l0, w0⟩, ⟨l1, w1⟩, ⟨l2, w2⟩, ⟨l3, w3⟩, ⟨l4, w4⟩⟩, ⟨l5, w5⟩⟩, ⟨⟨l6, w6⟩, ⟨⟨l7, w7⟩, ⟨⟨l8, w8⟩, _⟩⟩⟩⟩
      rfl
    have ho10 (x : BgsPay) : bgsOwner (mkDecFromPay pos x) ⟨10, by decide⟩ =
        ((((upperOwner6 x.1).shift x.2.1.1).shift x.2.2.1.1).shift x.2.2.2.1.1).shift x.2.2.2.2.1.1 := by
      rcases x with ⟨⟨⟨u, ⟨l0, w0⟩, ⟨l1, w1⟩, ⟨l2, w2⟩, ⟨l3, w3⟩, ⟨l4, w4⟩⟩, ⟨l5, w5⟩⟩, ⟨⟨l6, w6⟩, ⟨⟨l7, w7⟩, ⟨⟨l8, w8⟩, ⟨⟨l9, w9⟩, _⟩⟩⟩⟩⟩
      rfl
    have ho11 (x : BgsPay) : bgsOwner (mkDecFromPay pos x) ⟨11, by decide⟩ =
        (((((upperOwner6 x.1).shift x.2.1.1).shift x.2.2.1.1).shift x.2.2.2.1.1).shift x.2.2.2.2.1.1).shift x.2.2.2.2.2.1.1 := by
      rcases x with ⟨⟨⟨u, ⟨l0, w0⟩, ⟨l1, w1⟩, ⟨l2, w2⟩, ⟨l3, w3⟩, ⟨l4, w4⟩⟩, ⟨l5, w5⟩⟩,
        ⟨⟨l6, w6⟩, ⟨⟨l7, w7⟩, ⟨⟨l8, w8⟩, ⟨⟨l9, w9⟩, ⟨⟨l10, w10⟩, _⟩⟩⟩⟩⟩⟩
      rfl
    have h6 := hGL ⟨6, by decide⟩ (by decide) (by decide)
    have h7 := hGL ⟨7, by decide⟩ (by decide) (by decide)
    have h8 := hGL ⟨8, by decide⟩ (by decide) (by decide)
    have h9 := hGL ⟨9, by decide⟩ (by decide) (by decide)
    have h10 := hGL ⟨10, by decide⟩ (by decide) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [coveredGLDirect, ho6] at h6
      simpa [bgsWordGL, mkDecFromPay, covGL, Equiv.apply_symm_apply] using h6
    · simp only [coveredGLDirect, ho7] at h7
      simpa [bgsWordGL, mkDecFromPay, covGL, Equiv.apply_symm_apply] using h7
    · simp only [coveredGLDirect, ho8] at h8
      simpa [bgsWordGL, mkDecFromPay, covGL, Equiv.apply_symm_apply] using h8
    · simp only [coveredGLDirect, ho9] at h9
      simpa [bgsWordGL, mkDecFromPay, covGL, Equiv.apply_symm_apply] using h9
    · simp only [coveredGLDirect, ho10] at h10
      simpa [bgsWordGL, mkDecFromPay, covGL, Equiv.apply_symm_apply] using h10
    · intro j; obtain ⟨i, hi, hm⟩ := hL j
      refine ⟨i, ?_, ?_⟩
      · simpa only [ho11] using hi
      · dsimp only [mkDecFromPay, priorMeets] at hm ⊢
        simpa only [rlWordEquiv_apply_symm] using hm
  rcases hpart with ⟨hU, hLo'⟩ | ⟨hBU, hLo'⟩ | ⟨hBL, hU⟩ | ⟨hBU, hBL⟩
  · exact Or.inl ⟨hUp hU, hLo hLo'⟩
  · exact Or.inr (Or.inl ⟨hBU_U.mp hBU, hLo hLo'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hBU_L.mp hBL, hUp hU⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hBU_U.mp hBU, hBU_L.mp hBL⟩))

/-- Main fixed-`q` physical coverage body for `|I| = q` prior queries at `pos`. -/
noncomputable def f5Body (I : Type*) [Fintype I] : ℚ :=
  umean (BgsPay × (I → BgsPay)) fun p =>
    if bgsCovered (fun i => mkDecFromPay ⟨0, by decide⟩ (p.2 i)) (mkDecFromPay ⟨0, by decide⟩ p.1)
    then (1 : ℚ) else 0

theorem f5Body_le_one (I : Type*) [Fintype I] : f5Body I ≤ 1 := by
  classical
  haveI : Nonempty BgsPay :=
    ⟨(((⟨0, by decide⟩, (0, r0WordEquiv ⟨0, by decide⟩),
        (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩),
        (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩)),
       (0, rgWordEquiv ⟨0, by decide⟩)),
      ((0, rglWordEquiv ⟨0, by decide⟩),
       ((0, rglWordEquiv ⟨0, by decide⟩),
        ((0, rglWordEquiv ⟨0, by decide⟩),
         ((0, rglWordEquiv ⟨0, by decide⟩),
          ((0, rglWordEquiv ⟨0, by decide⟩), (0, rlWordEquiv ⟨0, by decide⟩)))))))⟩
  exact umean_le_one_of_ind _

attribute [local irreducible] umean

/-- 4-term firewall bound for `q = |I| ≤ 67`. -/
theorem f5Body_le_four_terms {I : Type*} [Fintype I] [DecidableEq I]
    (hq : Fintype.card I ≤ Q_CUT) :
    let q := Fintype.card I
    f5Body I ≤
      interp (f5Predicted q) +
      interp (pBUHi q) * interp (f5PredLo6 q) +
      interp (pBUHi q) * interp (f5PredUp6 q) +
      interp (pBUHi q) * interp (pBUHi q) := by
  intro q
  have hNePre5 : Nonempty Pre5Pay :=
    ⟨(⟨0, by decide⟩, (0, r0WordEquiv ⟨0, by decide⟩),
      (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩),
      (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩))⟩
  have hNeUp : Nonempty UpperPay :=
    ⟨((⟨0, by decide⟩, (0, r0WordEquiv ⟨0, by decide⟩),
       (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩),
       (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩)),
      (0, rgWordEquiv ⟨0, by decide⟩))⟩
  have hNeLo5 : Nonempty (LoTape 5) :=
    ⟨((0, rglWordEquiv ⟨0, by decide⟩),
      ((0, rglWordEquiv ⟨0, by decide⟩),
       ((0, rglWordEquiv ⟨0, by decide⟩),
        ((0, rglWordEquiv ⟨0, by decide⟩),
         ((0, rglWordEquiv ⟨0, by decide⟩), (0, rlWordEquiv ⟨0, by decide⟩))))))⟩
  haveI : Nonempty (Exponents shapeG) := ⟨rgWordEquiv ⟨0, by decide⟩⟩
  let eSplit : (BgsPay × (I → BgsPay)) ≃
      ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) :=
    { toFun := fun ⟨⟨tu, tl⟩, H⟩ => ((tu, fun i => (H i).1), (tl, fun i => (H i).2))
      invFun := fun ⟨⟨tu, Hu⟩, ⟨tl, Hl⟩⟩ => ((tu, tl), fun i => (Hu i, Hl i))
      left_inv := fun ⟨⟨tu, tl⟩, H⟩ => rfl
      right_inv := fun ⟨⟨tu, Hu⟩, ⟨tl, Hl⟩⟩ => rfl }
  -- Bound `f5Body` by sum of 4 indicators via `bgsCovered_pay_partition`
  have h4ind : f5Body I ≤
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if passUp6 p.1.1 p.1.2 ∧ passLo 5 (fun i => upperOwner6 (p.1.2 i)) (upperOwner6 p.1.1) p.2.1 p.2.2
        then (1 : ℚ) else 0) +
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if BU_Upper_Coords (fun r i => pre5Edges (p.1.2 i).1 r) ∧
           passLo 5 (fun i => upperOwner6 (p.1.2 i)) (upperOwner6 p.1.1) p.2.1 p.2.2
        then (1 : ℚ) else 0) +
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) ∧ passUp6 p.1.1 p.1.2
        then (1 : ℚ) else 0) +
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if BU_Upper_Coords (fun r i => pre5Edges (p.1.2 i).1 r) ∧
           BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r)
        then (1 : ℚ) else 0) := by
    unfold f5Body
    rw [umean_fintype_congr _ _, ← umean_equiv eSplit.symm, ← umean_add, ← umean_add, ← umean_add]
    apply umean_mono; rintro ⟨⟨tu, Hu⟩, ⟨tl, Hl⟩⟩
    dsimp only [eSplit, Equiv.coe_fn_symm_mk]
    by_cases hc : bgsCovered (fun i => mkDecFromPay ⟨0, by decide⟩ (Hu i, Hl i))
        (mkDecFromPay ⟨0, by decide⟩ (tu, tl))
    · rw [if_pos hc]
      rcases bgsCovered_pay_partition ⟨0, by decide⟩ (tu, tl) (fun i => (Hu i, Hl i)) hc with
        h1 | h2 | h3 | h4
      · rw [if_pos h1]; split_ifs <;> linarith
      · rw [if_pos h2]; split_ifs <;> linarith
      · rw [if_pos h3]; split_ifs <;> linarith
      · rw [if_pos h4]; split_ifs <;> linarith
    · rw [if_neg hc]; split_ifs <;> linarith
  -- Term 1: Full 12-round DP (`≤ interp (f5Inside q) = interp (f5Predicted q)`)
  have hTerm1 :
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if passUp6 p.1.1 p.1.2 ∧ passLo 5 (fun i => upperOwner6 (p.1.2 i)) (upperOwner6 p.1.1) p.2.1 p.2.2
        then (1 : ℚ) else 0) ≤
      interp (f5Predicted q) := by
    rw [← f5_inside_eq hq]
    let eUp : (UpperPay × (I → UpperPay)) ≃
        ((Pre5Pay × (I → Pre5Pay)) × ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG)))) :=
      { toFun := fun ⟨⟨pt, l5t, w5t⟩, H⟩ => ((pt, fun i => (H i).1), ((l5t, fun i => (H i).2.1), (w5t, fun i => (H i).2.2)))
        invFun := fun ⟨⟨pt, Hp⟩, ⟨⟨l5t, l5i⟩, ⟨w5t, w5i⟩⟩⟩ => ((pt, l5t, w5t), fun i => (Hp i, l5i i, w5i i))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [umean_prod]
    have hlo_step (u : UpperPay × (I → UpperPay)) :
        umean (LoTape 5 × (I → LoTape 5)) (fun p2 =>
          if passUp6 u.1 u.2 ∧ passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2
          then (1 : ℚ) else 0) ≤
        (if passUp6 u.1 u.2 then (1 : ℚ) else 0) *
          interp (read (f5State5 q)
            (sameRecent (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1)).card
            (sameOwner (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1)).card) := by
      have hfac : ∀ p2 : LoTape 5 × (I → LoTape 5),
          (if passUp6 u.1 u.2 ∧ passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2
           then (1 : ℚ) else 0) =
          (if passUp6 u.1 u.2 then (1 : ℚ) else 0) *
          (if passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2 then (1 : ℚ) else 0) := by
        intro p2; by_cases h1 : passUp6 u.1 u.2 <;>
          by_cases h2 : passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2 <;> simp [h1, h2]
      rw [umean_congr hfac, umean_mul_left, umean_prod]
      dsimp only
      refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
      have hf5 : f5State5 q =
          iterate (Fintype.card I) (bins 16 (Fintype.card I)) (f5KernelGL false (Fintype.card I)) 5
            (f5TermL (Fintype.card I)) := rfl
      rw [hf5]
      exact umean2_le_of_le _ _ _ _ (passLo_bound 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1))
    refine (umean_mono hlo_step).trans ?_
    rw [← umean_equiv eUp.symm, umean_prod]
    rw [umean_pre5_nest (f := fun a =>
      umean ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG))) fun b =>
        (if passUp6 (eUp.symm (a, b)).1 (eUp.symm (a, b)).2 then (1 : ℚ) else 0) *
        interp (read (f5State5 q)
          (sameRecent (fun i => upperOwner6 ((eUp.symm (a, b)).2 i))
            (upperOwner6 (eUp.symm (a, b)).1)).card
          (sameOwner (fun i => upperOwner6 ((eUp.symm (a, b)).2 i))
            (upperOwner6 (eUp.symm (a, b)).1)).card))]
    have hR5 (o5i : I → Owner) (o5t : Owner) :
        umean ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG))) (fun p5 =>
          (if covG shapeG o5i o5t p5.1.1 p5.1.2 p5.2.1 p5.2.2 then (1 : ℚ) else 0) *
          interp (read (f5State5 q)
            (sameRecent (fun i => (o5i i).shift (p5.1.2 i)) (o5t.shift p5.1.1)).card
            (sameOwner (fun i => (o5i i).shift (p5.1.2 i)) (o5t.shift p5.1.1)).card)) ≤
        interp (read (step q (bins 16 q) (f5KernelG q) (f5State5 q))
          (sameRecent o5i o5t).card (sameOwner o5i o5t).card) := by
      simp only [umean_prod]
      exact stepG_round_bound o5i o5t (f5State5 q)
        (fun p' t' => interp (read (f5State5 q) (sameRecent p' t').card (sameOwner p' t').card))
        (fun _ _ => interp_nonneg _) (fun _ _ => le_rfl)
    refine le_trans (le_of_eq ?_) (passUp6_weighted_bound (step q (bins 16 q) (f5KernelG q) (f5State5 q)) _
      (fun _ _ => umean_nonneg fun _ => mul_nonneg (by split_ifs <;> norm_num) (interp_nonneg _)) hR5)
    apply umean_congr; intro ut; apply umean_congr; intro ui
    apply umean_congr; intro l0t; apply umean_congr; intro l0i
    apply umean_congr; intro w0t; apply umean_congr; intro w0i
    apply umean_congr; intro l1t; apply umean_congr; intro l1i
    apply umean_congr; intro w1t; apply umean_congr; intro w1i
    apply umean_congr; intro l2t; apply umean_congr; intro l2i
    apply umean_congr; intro w2t; apply umean_congr; intro w2i
    apply umean_congr; intro l3t; apply umean_congr; intro l3i
    apply umean_congr; intro w3t; apply umean_congr; intro w3i
    apply umean_congr; intro l4t; apply umean_congr; intro l4i
    apply umean_congr; intro w4t; apply umean_congr; intro w4i
    rw [← umean_mul_left]
    apply umean_congr; rintro ⟨⟨l5t, l5i⟩, ⟨w5t, w5i⟩⟩
    dsimp only [eUp, Equiv.coe_fn_symm_mk, passUp6, upperOwner6, pre5Owner5]
    have hsh : ∀ (o : Owner) (a b c d e : Nibble),
        (((((o.shift a).shift b).shift c).shift d).shift e) = { older := d, recent := e } :=
      fun _ _ _ _ _ _ => rfl
    refine (congrArg (· * _) ite_and6).trans ?_
    simp only [hsh, mul_assoc]
  -- Term 2: `BU_Upper ∧ ForgeLower6Direct` (`≤ interp (pBUHi q) * interp (f5PredLo6 q)`)
  have hTerm2 :
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if BU_Upper_Coords (fun r i => pre5Edges (p.1.2 i).1 r) ∧
           passLo 5 (fun i => upperOwner6 (p.1.2 i)) (upperOwner6 p.1.1) p.2.1 p.2.2
        then (1 : ℚ) else 0) ≤
      interp (pBUHi q) * interp (f5PredLo6 q) := by
    let pickMax (z : Nat) : Nat :=
      (Finset.exists_max_image (Finset.range (z + 1)) (fun m => read (f5State5 q) z m)
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero z))).choose
    have hpick_le (z : Nat) : pickMax z ≤ z := by
      have hm := (Finset.exists_max_image (Finset.range (z + 1)) (fun m => read (f5State5 q) z m)
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero z))).choose_spec.1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpick_max (z m : Nat) (hm : m ≤ z) : read (f5State5 q) z m ≤ read (f5State5 q) z (pickMax z) :=
      (Finset.exists_max_image (Finset.range (z + 1)) (fun m => read (f5State5 q) z m)
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero z))).choose_spec.2 m
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    let eUp : (UpperPay × (I → UpperPay)) ≃
        ((Pre5Pay × (I → Pre5Pay)) × ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG)))) :=
      { toFun := fun ⟨⟨pt, l5t, w5t⟩, H⟩ => ((pt, fun i => (H i).1), ((l5t, fun i => (H i).2.1), (w5t, fun i => (H i).2.2)))
        invFun := fun ⟨⟨pt, Hp⟩, ⟨⟨l5t, l5i⟩, ⟨w5t, w5i⟩⟩⟩ => ((pt, l5t, w5t), fun i => (Hp i, l5i i, w5i i))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [umean_prod]
    have hlo_step (u : UpperPay × (I → UpperPay)) :
        umean (LoTape 5 × (I → LoTape 5)) (fun p2 =>
          if BU_Upper_Coords (fun r i => pre5Edges (u.2 i).1 r) ∧
             passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2
          then (1 : ℚ) else 0) ≤
        (if BU_Upper_Coords (fun r i => pre5Edges (u.2 i).1 r) then (1 : ℚ) else 0) *
          interp (read (f5State5 q)
            (sameRecent (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1)).card
            (pickMax (sameRecent (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1)).card)) := by
      have hfac : ∀ p2 : LoTape 5 × (I → LoTape 5),
          (if BU_Upper_Coords (fun r i => pre5Edges (u.2 i).1 r) ∧
              passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2
           then (1 : ℚ) else 0) =
          (if BU_Upper_Coords (fun r i => pre5Edges (u.2 i).1 r) then (1 : ℚ) else 0) *
          (if passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2 then (1 : ℚ) else 0) := by
        intro p2; by_cases h1 : BU_Upper_Coords (fun r i => pre5Edges (u.2 i).1 r) <;>
          by_cases h2 : passLo 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1) p2.1 p2.2 <;> simp [h1, h2]
      rw [umean_congr hfac, umean_mul_left, umean_prod]
      dsimp only
      refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
      have hf5 : f5State5 q =
          iterate (Fintype.card I) (bins 16 (Fintype.card I)) (f5KernelGL false (Fintype.card I)) 5
            (f5TermL (Fintype.card I)) := rfl
      refine (umean2_le_of_le _ _ _ _ (passLo_bound 5 (fun i => upperOwner6 (u.2 i)) (upperOwner6 u.1))).trans ?_
      rw [← hf5]
      unfold interp
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast hpick_max _ _ (Finset.card_le_card (sameOwner_subset _ _)))
        unit_pos.le
    refine (umean_mono hlo_step).trans ?_
    rw [← umean_equiv eUp.symm, umean_prod]
    have hL5 (u0 : Pre5Pay × (I → Pre5Pay)) :
        umean ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG))) (fun p5 =>
          (if BU_Upper_Coords (fun r i => pre5Edges (u0.2 i) r) then (1 : ℚ) else 0) *
          interp (read (f5State5 q)
            (sameRecent (fun i => (pre5Owner5 (u0.2 i)).shift (p5.1.2 i)) ((pre5Owner5 u0.1).shift p5.1.1)).card
            (pickMax (sameRecent (fun i => (pre5Owner5 (u0.2 i)).shift (p5.1.2 i)) ((pre5Owner5 u0.1).shift p5.1.1)).card))) ≤
        (if BU_Upper_Coords (fun r i => pre5Edges (u0.2 i) r) then (1 : ℚ) else 0) * interp (f5PredLo6 q) := by
      simp_rw [umean_mul_left, umean_prod, umean_const]
      refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
      have hper (l5t : Nibble) :
          umean (I → Nibble) (fun l5i =>
            interp (read (f5State5 q)
              (sameRecent (fun i => (pre5Owner5 (u0.2 i)).shift (l5i i)) ((pre5Owner5 u0.1).shift l5t)).card
              (pickMax (sameRecent (fun i => (pre5Owner5 (u0.2 i)).shift (l5i i)) ((pre5Owner5 u0.1).shift l5t)).card))) ≤
          interp (f5PredLo6 q) := by
        simp only [recent_shift, hitSet]
        rw [umean_hit_count (α := I) (by decide : 2 ≤ 16) l5t
          (G := fun z => interp (read (f5State5 q) z (pickMax z)))]
        have hsr := sum_mul_round (n := q + 1)
          (f := fun z => binomPmf (1 / 16) q z)
          (g := fun z => interp (read (f5State5 q) z (pickMax z)))
          (x := fun z => read (bins 16 q) q z)
          (y := fun z => read (f5State5 q) z (pickMax z))
          (fun _ _ => binomPmf_inv_nonneg 16 _ _ (by decide))
          (fun _ _ => interp_nonneg _)
          (fun z hz => by rw [read_bins 16 q q z le_rfl (by omega)]; exact bin_spec 16 q z (by decide) (by omega))
          (fun _ _ => le_rfl)
        refine hsr.trans ?_
        unfold interp
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast f5_lower6_le hq pickMax (fun z _ => hpick_le z))
          unit_pos.le
      exact (umean_mono hper).trans_eq (umean_const _ _)
    refine (umean_mono hL5).trans ?_
    rw [umean_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (interp_nonneg _)
    -- `umean (Pre5Pay × (I → Pre5Pay))` of `BU_Upper` = `umean (I → UpperPay)` of `BU_Upper`!
    rw [umean_prod]
    have hpre_eq : umean (I → Pre5Pay) (fun Hp =>
        if BU_Upper_Coords (fun r i => pre5Edges (Hp i) r) then (1 : ℚ) else 0) =
        umean (I → UpperPay) (fun H =>
          if BU_Upper_Coords (fun r i => pre5Edges (H i).1 r) then (1 : ℚ) else 0) := by
      let eH : (I → UpperPay) ≃ (I → Pre5Pay) × (I → Nibble × Exponents shapeG) :=
        funProdEquiv I Pre5Pay (Nibble × Exponents shapeG)
      rw [← umean_equiv eH.symm, umean_prod]
      exact (umean_congr fun a => umean_const (I → Nibble × Exponents shapeG) _).symm
    dsimp only
    exact umean_const_le _ hNePre5 _ _ (fun _ => rfl) (hpre_eq.trans_le (umean_le_of_le _ _ umean_BU_upperPay_le))
  -- Term 3: `BU_Lower ∧ ForgeUpper6Direct` (exact product independence!)
  have hTerm3 :
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) ∧ passUp6 p.1.1 p.1.2
        then (1 : ℚ) else 0) ≤
      interp (pBUHi q) * interp (f5PredUp6 q) := by
    have hfac : ∀ p : (UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5)),
        (if BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) ∧ passUp6 p.1.1 p.1.2 then (1 : ℚ) else 0) =
        (if passUp6 p.1.1 p.1.2 then (1 : ℚ) else 0) *
        (if BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) then (1 : ℚ) else 0) := by
      intro p; by_cases h1 : BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) <;>
        by_cases h2 : passUp6 p.1.1 p.1.2 <;> simp [h1, h2]
    rw [umean_congr hfac, umean_prod_mul
      (f := fun p1 : UpperPay × (I → UpperPay) => if passUp6 p1.1 p1.2 then (1 : ℚ) else 0)
      (g := fun p2 : LoTape 5 × (I → LoTape 5) => if BU_Upper_Coords (fun r i => lo5Edges (p2.2 i) r) then (1 : ℚ) else 0)]
    rw [mul_comm]
    have hlo_bu : umean (LoTape 5 × (I → LoTape 5)) (fun p2 =>
        if BU_Upper_Coords (fun r i => lo5Edges (p2.2 i) r) then (1 : ℚ) else 0) ≤ interp (pBUHi q) := by
      rw [umean_prod]; dsimp only
      exact umean_const_le _ hNeLo5 _ _ (fun _ => rfl) umean_BU_lowerPay_le
    by_cases hq16 : q < 16
    · have hp0 : pBUHi q = 0 := by unfold pBUHi; rw [if_pos hq16]
      rw [hp0] at hlo_bu ⊢
      have h0 : umean (LoTape 5 × (I → LoTape 5)) (fun p2 =>
          if BU_Upper_Coords (fun r i => lo5Edges (p2.2 i) r) then (1 : ℚ) else 0) = 0 :=
        le_antisymm (by simpa [interp] using hlo_bu) (umean_nonneg fun _ => by split_ifs <;> norm_num)
      rw [h0, zero_mul]; exact mul_nonneg (interp_nonneg _) (interp_nonneg _)
    · have hup6 : umean (UpperPay × (I → UpperPay)) (fun p1 =>
          if passUp6 p1.1 p1.2 then (1 : ℚ) else 0) ≤ interp (f5PredUp6 q) := by
        rw [← f5_upper6_eq (by omega) hq]
        let eUp : (UpperPay × (I → UpperPay)) ≃
            ((Pre5Pay × (I → Pre5Pay)) × ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG)))) :=
          { toFun := fun ⟨⟨pt, l5t, w5t⟩, H⟩ => ((pt, fun i => (H i).1), ((l5t, fun i => (H i).2.1), (w5t, fun i => (H i).2.2)))
            invFun := fun ⟨⟨pt, Hp⟩, ⟨⟨l5t, l5i⟩, ⟨w5t, w5i⟩⟩⟩ => ((pt, l5t, w5t), fun i => (Hp i, l5i i, w5i i))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← umean_equiv eUp.symm, umean_prod]
        rw [umean_pre5_nest (f := fun a =>
          umean ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG))) fun b =>
            if passUp6 (eUp.symm (a, b)).1 (eUp.symm (a, b)).2 then (1 : ℚ) else 0)]
        have hR5 (o5i : I → Owner) (o5t : Owner) :
            umean ((Nibble × (I → Nibble)) × (Exponents shapeG × (I → Exponents shapeG))) (fun p5 =>
              if covG shapeG o5i o5t p5.1.1 p5.1.2 p5.2.1 p5.2.2 then (1 : ℚ) else 0) ≤
            interp (read (f5TermG q) (sameRecent o5i o5t).card (sameOwner o5i o5t).card) := by
          simp only [umean_prod]
          exact termG_round_bound false o5i o5t
        refine le_trans (le_of_eq ?_) (passUp6_weighted_bound (f5TermG q) _
          (fun _ _ => umean_nonneg fun _ => by split_ifs <;> norm_num) hR5)
        apply umean_congr; intro ut; apply umean_congr; intro ui
        apply umean_congr; intro l0t; apply umean_congr; intro l0i
        apply umean_congr; intro w0t; apply umean_congr; intro w0i
        apply umean_congr; intro l1t; apply umean_congr; intro l1i
        apply umean_congr; intro w1t; apply umean_congr; intro w1i
        apply umean_congr; intro l2t; apply umean_congr; intro l2i
        apply umean_congr; intro w2t; apply umean_congr; intro w2i
        apply umean_congr; intro l3t; apply umean_congr; intro l3i
        apply umean_congr; intro w3t; apply umean_congr; intro w3i
        apply umean_congr; intro l4t; apply umean_congr; intro l4i
        apply umean_congr; intro w4t; apply umean_congr; intro w4i
        rw [← umean_mul_left]
        apply umean_congr; rintro ⟨⟨l5t, l5i⟩, ⟨w5t, w5i⟩⟩
        dsimp only [eUp, Equiv.coe_fn_symm_mk, passUp6]
        exact ite_and6
      exact mul_le_mul hlo_bu hup6 (umean_nonneg fun _ => by split_ifs <;> norm_num) (interp_nonneg _)
  -- Term 4: `BU_Upper ∧ BU_Lower` (exact product independence!)
  have hTerm4 :
      umean ((UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5))) (fun p =>
        if BU_Upper_Coords (fun r i => pre5Edges (p.1.2 i).1 r) ∧
           BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r)
        then (1 : ℚ) else 0) ≤
      interp (pBUHi q) * interp (pBUHi q) := by
    have hfac : ∀ p : (UpperPay × (I → UpperPay)) × (LoTape 5 × (I → LoTape 5)),
        (if BU_Upper_Coords (fun r i => pre5Edges (p.1.2 i).1 r) ∧
            BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) then (1 : ℚ) else 0) =
        (if BU_Upper_Coords (fun r i => pre5Edges (p.1.2 i).1 r) then (1 : ℚ) else 0) *
        (if BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) then (1 : ℚ) else 0) := by
      intro p; by_cases h1 : BU_Upper_Coords (fun r i => pre5Edges (p.1.2 i).1 r) <;>
        by_cases h2 : BU_Upper_Coords (fun r i => lo5Edges (p.2.2 i) r) <;> simp [h1, h2]
    rw [umean_congr hfac, umean_prod_mul
      (f := fun p1 : UpperPay × (I → UpperPay) => if BU_Upper_Coords (fun r i => pre5Edges (p1.2 i).1 r) then (1 : ℚ) else 0)
      (g := fun p2 : LoTape 5 × (I → LoTape 5) => if BU_Upper_Coords (fun r i => lo5Edges (p2.2 i) r) then (1 : ℚ) else 0)]
    have h1 : umean (UpperPay × (I → UpperPay)) (fun p1 =>
        if BU_Upper_Coords (fun r i => pre5Edges (p1.2 i).1 r) then (1 : ℚ) else 0) ≤ interp (pBUHi q) := by
      rw [umean_prod]; dsimp only
      exact umean_const_le _ hNeUp _ _ (fun _ => rfl) umean_BU_upperPay_le
    have h2 : umean (LoTape 5 × (I → LoTape 5)) (fun p2 =>
        if BU_Upper_Coords (fun r i => lo5Edges (p2.2 i) r) then (1 : ℚ) else 0) ≤ interp (pBUHi q) := by
      rw [umean_prod]; dsimp only
      exact umean_const_le _ hNeLo5 _ _ (fun _ => rfl) umean_BU_lowerPay_le
    exact mul_le_mul h1 h2 (umean_nonneg fun _ => by split_ifs <;> norm_num) (interp_nonneg _)
  linarith

/-! ### Full Lifetime Coverage (`life = 2^40`, `T = 2^37`) & Pure-Additive Pricing Theorem -/

def f5MatchingAt (x : Fin life → Position) (pos : Position) : Finset (Fin life) :=
  Finset.univ.filter fun i => x i = pos

noncomputable def f5PhysicalCoverage (pos : Position) : ℚ :=
  umean (Fin life → Position) fun x => f5Body (f5MatchingAt x pos)

theorem f5Body_congr_card {I J : Type*} [Fintype I] [Fintype J]
    (h : Fintype.card I = Fintype.card J) : f5Body I = f5Body J := by
  classical
  let e : I ≃ J := Fintype.equivOfCardEq h
  let eAll : (BgsPay × (I → BgsPay)) ≃ (BgsPay × (J → BgsPay)) :=
    Equiv.prodCongr (Equiv.refl BgsPay) (Equiv.arrowCongr e (Equiv.refl BgsPay))
  unfold f5Body
  rw [← umean_equiv eAll]
  apply umean_congr; rintro ⟨t, H⟩
  have hiff : bgsCovered (fun i => mkDecFromPay ⟨0, by decide⟩ (H i)) (mkDecFromPay ⟨0, by decide⟩ t) ↔
      bgsCovered (fun j => mkDecFromPay ⟨0, by decide⟩ (H (e.symm j))) (mkDecFromPay ⟨0, by decide⟩ t) := by
    have hK (k : Nat) (ow : Owner) :
        KnownRev (fun i => mkDecFromPay ⟨0, by decide⟩ (H i)) k ow ↔
        KnownRev (fun j => mkDecFromPay ⟨0, by decide⟩ (H (e.symm j))) k ow := by
      induction k generalizing ow with
      | zero =>
        simp only [KnownRev]
        exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩⟩
      | succ k ih =>
        unfold KnownRev; split_ifs
        · exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩⟩
        · apply or_congr
          · exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩⟩
          · exact forall_congr' fun y => ih (ow.shift y)
        · exact Iff.rfl
    unfold bgsCovered coveredGuardedG coveredGuardedL coveredGLPhys Known
    refine and_congr ?_ (and_congr ?_ ?_)
    · exact forall_congr' fun j =>
        ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j', hj⟩ => ⟨e.symm j', hj⟩⟩
    · exact forall_congr' fun j =>
        ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j', hj⟩ => ⟨e.symm j', hj⟩⟩
    · exact forall_congr' fun r => forall_congr' fun hr5 => forall_congr' fun d =>
        or_congr
          ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j', hj⟩ => ⟨e.symm j', hj⟩⟩
          (forall_congr' fun x => imp_congr_right fun _ => hK _ _)
  exact if_congr hiff rfl rfl

theorem f5_physicalCoverage_le (pos : Position) :
    f5PhysicalCoverage pos ≤ interp grandUpper := by
  have heq : f5PhysicalCoverage pos =
      ∑ q ∈ Finset.range (life + 1), posPMF q * f5Body (Fin q) := by
    unfold f5PhysicalCoverage f5MatchingAt posPMF
    have hcongr : ∀ x : Fin life → Position,
        f5Body (Finset.univ.filter fun i => x i = pos) =
        f5Body (Fin (Finset.univ.filter fun i => x i = pos).card) := fun x =>
      f5Body_congr_card (by rw [Fintype.card_coe, Fintype.card_fin])
    rw [umean_congr hcongr]
    rw [show posSize = BGS_POS from rfl]
    simpa only [Fintype.card_fin] using
      umean_hit_count (α := Fin life) (d := BGS_POS) (by decide) pos (fun q => f5Body (Fin q))
  rw [heq]
  have hsplit : life + 1 = 68 + (life + 1 - 68) := by decide
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ i ∈ Finset.range (life + 1 - 68), posPMF (68 + i) * f5Body (Fin (68 + i))) ≤ interp tail68 :=
    tail68_bound (fun q => f5Body (Fin q)) (fun q => f5Body_le_one (Fin q))
  have hhead : (∑ q ∈ Finset.range 68, posPMF q * f5Body (Fin q)) ≤
      interp (sum (Q_CUT + 1) fun q => round (massT37 q * f5Predicted q)) +
      interp buUpperTerm + interp buLowerTerm + interp buBothTerm := by
    have h4 (q : Nat) (hq : q ∈ Finset.range 68) :
        posPMF q * f5Body (Fin q) ≤
          interp (round (massT37 q * f5Predicted q)) +
          (if q < 16 then 0 else interp (round2 (massT37 q * pBUArr.getD q 0 * f5PredLo6 q))) +
          (if q < 16 then 0 else interp (round2 (massT37 q * pBUArr.getD q 0 * f5PredUp6 q))) +
          (if q < 16 then 0 else interp (round2 (massT37 q * pBUArr.getD q 0 * pBUArr.getD q 0))) := by
      have hq' : q ≤ Q_CUT := by have := Finset.mem_range.mp hq; unfold Q_CUT; omega
      have hpm : posPMF q ≤ interp (massT37 q) := massT37_upper q (by unfold life Q_CUT at *; omega)
      have hb := f5Body_le_four_terms (I := Fin q) (by simpa using hq')
      simp only [Fintype.card_fin] at hb
      have hmul : posPMF q * f5Body (Fin q) ≤
          interp (massT37 q) * interp (f5Predicted q) +
          interp (massT37 q) * interp (pBUHi q) * interp (f5PredLo6 q) +
          interp (massT37 q) * interp (pBUHi q) * interp (f5PredUp6 q) +
          interp (massT37 q) * interp (pBUHi q) * interp (pBUHi q) := by
        calc posPMF q * f5Body (Fin q)
            ≤ posPMF q * (interp (f5Predicted q) + interp (pBUHi q) * interp (f5PredLo6 q) +
                interp (pBUHi q) * interp (f5PredUp6 q) + interp (pBUHi q) * interp (pBUHi q)) :=
              mul_le_mul_of_nonneg_left hb (posPMF_nonneg q)
          _ ≤ interp (massT37 q) * (interp (f5Predicted q) + interp (pBUHi q) * interp (f5PredLo6 q) +
                interp (pBUHi q) * interp (f5PredUp6 q) + interp (pBUHi q) * interp (pBUHi q)) :=
              mul_le_mul_of_nonneg_right hpm
                (add_nonneg (add_nonneg (add_nonneg (interp_nonneg _)
                  (mul_nonneg (interp_nonneg _) (interp_nonneg _)))
                  (mul_nonneg (interp_nonneg _) (interp_nonneg _)))
                  (mul_nonneg (interp_nonneg _) (interp_nonneg _)))
          _ = _ := by ring
      refine hmul.trans ?_
      have ht1 : interp (massT37 q) * interp (f5Predicted q) ≤ interp (round (massT37 q * f5Predicted q)) := by
        have := interp_round (massT37 q * f5Predicted q)
        refine le_trans (le_of_eq ?_) this
        unfold interp; push_cast; ring
      have htriple (a b c : Nat) : interp a * interp b * interp c ≤ interp (round2 (a * b * c)) := by
        have := interp_round2 (a * b * c)
        refine le_trans (le_of_eq ?_) this
        unfold interp; push_cast; ring
      by_cases h16 : q < 16
      · have hp0 : pBUHi q = 0 := by unfold pBUHi; rw [if_pos h16]
        simp only [h16, ↓reduceIte, hp0, interp, Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero]
        exact ht1
      · simp only [h16, ↓reduceIte, pBUArr_spec hq']
        have ht2 := htriple (massT37 q) (pBUHi q) (f5PredLo6 q)
        have ht3 := htriple (massT37 q) (pBUHi q) (f5PredUp6 q)
        have ht4 := htriple (massT37 q) (pBUHi q) (pBUHi q)
        linarith
    have hsum_le := Finset.sum_le_sum h4
    simp only [Finset.sum_add_distrib] at hsum_le
    refine hsum_le.trans (le_of_eq ?_)
    have hsum_interp (n : Nat) (f : Nat → Nat) :
        (∑ q ∈ Finset.range n, interp (f q)) = interp (sum n f) := by
      unfold interp; rw [sum_eq, Nat.cast_sum, Finset.sum_div]
    have htail16 (f : Nat → Nat) :
        (∑ q ∈ Finset.range 68, if q < 16 then (0 : ℚ) else interp (f q)) =
        interp (sum (Q_CUT + 1 - 16) fun d => f (16 + d)) := by
      rw [show (68 : Nat) = 16 + (Q_CUT + 1 - 16) by decide, Finset.sum_range_add]
      have hz : ∑ q ∈ Finset.range 16, (if q < 16 then (0 : ℚ) else interp (f q)) = 0 := by
        apply Finset.sum_eq_zero; intro q hq; rw [if_pos (Finset.mem_range.mp hq)]
      rw [hz, zero_add]
      have hpos : ∀ d ∈ Finset.range (Q_CUT + 1 - 16),
          (if 16 + d < 16 then (0 : ℚ) else interp (f (16 + d))) = interp (f (16 + d)) := by
        intro d _; rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hpos, hsum_interp]
    rw [hsum_interp 68, htail16, htail16, htail16]
    rfl
  calc _ ≤ (interp (sum (Q_CUT + 1) fun q => round (massT37 q * f5Predicted q)) +
              interp buUpperTerm + interp buLowerTerm + interp buBothTerm) + interp tail68 :=
        add_le_add hhead htail
    _ = interp grandUpper := by
        unfold grandUpper f5Upper interp; push_cast; ring

/-- Main `F5_2871` Pure-Additive Radix-35 BGS coverage budget:
    `(HMSG_ACCEPT_COUNT / 2^256) * f5PhysicalCoverage pos ≤ rLoWeight35 / 2^256`. -/
theorem f5_coverage_gate_le (pos : Position) :
    ((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) * f5PhysicalCoverage pos ≤
      ((rLoWeight35 : Nat) : ℚ) / (2 ^ 256 : ℚ) := by
  calc
    _ ≤ ((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) * interp grandUpper :=
      mul_le_mul_of_nonneg_left (f5_physicalCoverage_le pos) (by positivity)
    _ ≤ _ := by
      unfold interp
      have hp : ((HMSG_ACCEPT_COUNT * grandUpper : Nat) : ℚ) ≤
          ((rLoWeight35 * unit : Nat) : ℚ) := by
        exact_mod_cast f5_priced
      have hu : (0 : ℚ) < unit := unit_pos
      have h256 : (0 : ℚ) < 2 ^ 256 := by positivity
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h256 hu) h256]
      have hp' : (HMSG_ACCEPT_COUNT : ℚ) * (grandUpper : ℚ) ≤
          ((rLoWeight35 : Nat) : ℚ) * (unit : ℚ) := by
        simpa only [Nat.cast_mul] using hp
      nlinarith

end ShrincsGolfCandidate.F5_2871.OccComplete
