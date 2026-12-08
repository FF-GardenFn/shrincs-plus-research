import ShrincsGolfCandidate.F5_2871.OccOwner
import ShrincsGolfCandidate.F5_2871.BgsCode
import ShrincsGolfCandidate.F5_2871.OccNumeric
import ShrincsGolfCandidate.F5_2871.OccLocalTables
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# F5_2871 Exact Guarded (`shapeG`, `shapeL`) & Guardless Model E (`shape0`, `shapeGL`) Local IE

Proves:
1. Polynomial-coefficient cardinality (`Coeff.coeff_geom_prod`) for bounded fixed-sum codewords.
2. Exact surjection inclusion-exclusion `surjCard_eq_ie` (used for both `pCrossL4` and `OccFirewall`).
3. Exact 4-block non-surjection count `card_nonSurj_L4` matching `pCrossL4Arr`.
4. Exact 2-population (`jointGames_card`, guarded) and 3-population (`jointGames3_card`, guardless Model E)
   local inclusion-exclusion formulas, independent of target leaf.
5. `2^128`-radix (guarded, 36 cells) and `2^96`-radix (guardless per-mask, 28 cells) Horner packers
   reducing local table certification to fast `decide +kernel` batch equalities in `OccCert*.lean`.
-/

namespace ShrincsGolfCandidate.F5_2871.OccLocal

open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

attribute [local instance] Classical.decEq Classical.propDecidable

/-! ### Packed Generating-Polynomial Coefficient Counter (`Coeff`) -/

namespace Coeff

def base : Nat := 4294967296
def geom (d : Nat) : Nat := ((1 <<< (32 * d)) - 1) / (base - 1)
def coeff (v x : Nat) : Nat := (x >>> (32 * v)) % base

theorem geom_eq_sum (d : Nat) : geom d = ∑ i : Fin d, base ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range, Nat.geomSum_eq (by decide : 2 ≤ base)]
  simp only [geom, Nat.shiftLeft_eq, one_mul, pow_mul]; rfl

theorem coeff_eq (v x : Nat) : coeff v x = x / base ^ v % base := by
  rw [coeff, Nat.shiftRight_eq_div_pow, pow_mul]; rfl

theorem coeff_sum {α : Type*} (s : Finset α) (f : α → Nat) (v : Nat) (hs : s.card < base) :
    coeff v (∑ a ∈ s, base ^ (f a)) = (s.filter fun a => f a = v).card := by
  classical
  let lo := ∑ a ∈ s, if f a < v then base ^ (f a) else 0
  let mid := (s.filter fun a => f a = v).card
  let hi := ∑ a ∈ s, if v < f a then base ^ (f a - (v + 1)) else 0
  have hb : 0 < base := by decide
  have hpow : 0 < base ^ v := Nat.pow_pos hb
  have hlo : lo < base ^ v := by
    cases v with
    | zero => simp [lo]
    | succ v =>
      calc
        lo ≤ ∑ _a ∈ s, base ^ v := by
          apply Finset.sum_le_sum; intro a _
          split_ifs with ha
          · exact Nat.pow_le_pow_right hb (by omega)
          · exact Nat.zero_le _
        _ = s.card * base ^ v := by simp
        _ < base ^ (v + 1) := by
          rw [pow_succ, Nat.mul_comm (base ^ v)]
          exact Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos hb)
  have hx : (∑ a ∈ s, base ^ (f a)) = lo + (mid + hi * base) * base ^ v := by
    dsimp only [lo, mid, hi]
    rw [Finset.card_filter]
    simp only [Nat.add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rcases lt_trichotomy (f a) v with h | h | h
    · simp [h, Nat.ne_of_lt h, Nat.not_lt.mpr (Nat.le_of_lt h)]
    · simp [h]
    · have hx' : f a = f a - (v + 1) + (1 + v) := by omega
      conv_lhs => rw [hx', pow_add, pow_add, pow_one]
      simp [h, Nat.ne_of_gt h, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.mul_assoc]
  have hm : mid < base := lt_of_le_of_lt (Finset.card_filter_le _ _) hs
  rw [hx, coeff_eq, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

theorem coeff_geom_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cap : ι → Nat) (v : Nat) (hs : (∏ i, cap i) < base) :
    coeff v (∏ i, geom (cap i)) =
      (Finset.univ.filter (fun a : ∀ i, Fin (cap i) => ∑ i, (a i).val = v)).card := by
  have hx : (∏ i, geom (cap i)) = ∑ a : ∀ i, Fin (cap i), base ^ (∑ i, (a i).val) := by
    simp_rw [geom_eq_sum]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hx, coeff_sum]
  simpa using hs

end Coeff

/-! ### Bounded-Word Counting for Arbitrary Fixed-Sum Shapes -/

abbrev Box {n : Nat} (r : Fin n → Nat) (v : Nat) :=
  {a : (i : Fin n) → Fin (r i) // ∑ i, (a i).val = v}

def wordBoxEquiv {n : Nat} (caps : Fin n → Nat) (w : Nat) :
    RankedWords.Word caps w ≃ Box (fun i => caps i + 1) w where
  toFun e := ⟨fun i => ⟨e.val i, Nat.lt_succ_of_le (e.property.1 i)⟩, e.property.2⟩
  invFun e := ⟨fun i => (e.val i).val, fun i => Nat.le_of_lt_succ (e.val i).isLt, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeWord {n : Nat} (caps : Fin n → Nat) (w : Nat) :
    Fintype (RankedWords.Word caps w) :=
  Fintype.ofEquiv (Box (fun i => caps i + 1) w) (wordBoxEquiv caps w).symm

theorem box_card {n : Nat} (r : Fin n → Nat) (v : Nat) (hr : (∏ i, r i) < Coeff.base) :
    Fintype.card (Box r v) = Coeff.coeff v (∏ i, Coeff.geom (r i)) := by
  rw [Coeff.coeff_geom_prod r v hr, ← Fintype.card_subtype]

noncomputable def boundedWords {n : Nat} (caps : Fin n → Nat) (w : Nat) (r : Fin n → Nat) :
    Finset (RankedWords.Word caps w) :=
  Finset.univ.filter fun e => ∀ i, e.val i < r i

theorem card_boundedWords {n : Nat} (caps : Fin n → Nat) (w : Nat)
    (hsmall : (∏ i, (caps i + 1)) < Coeff.base)
    (r : Fin n → Nat) (hr : ∀ i, r i ≤ caps i + 1) :
    (boundedWords caps w r).card = Coeff.coeff w (∏ i, Coeff.geom (r i)) := by
  have small : (∏ i, r i) < Coeff.base :=
    lt_of_le_of_lt (Finset.prod_le_prod' fun i _ => hr i) hsmall
  rw [← box_card r w small, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact {
    toFun := fun e => ⟨fun i => ⟨e.val.val i, (Finset.mem_filter.mp e.property).2 i⟩, e.val.property.2⟩
    invFun := fun e => ⟨⟨fun i => (e.val i).val,
      fun i => Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (e.val i).isLt (hr i)), e.property⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (e.val i).isLt⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

/-! ### Exact Surjection Inclusion-Exclusion & `pCrossL4` Non-Surjection Counts -/

private theorem mem_inf_iff {α ι : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]
    (s : Finset ι) (f : ι → Finset α) (x : α) :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, ih]

/-- Number of surjective functions `Fin r → Fin k`. -/
noncomputable def surjCard (r k : Nat) : Nat :=
  (Finset.univ.filter (fun f : Fin r → Fin k => Function.Surjective f)).card

/-- Inclusion-exclusion signed formula for `surjCard r k`. -/
def surjIE (r k : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1), (-1 : Int) ^ j * (k.choose j : Int) * (((k - j) ^ r : Nat) : Int)

theorem surjCard_le_pow (r k : Nat) : surjCard r k ≤ k ^ r := by
  calc surjCard r k ≤ (Finset.univ : Finset (Fin r → Fin k)).card := Finset.card_filter_le _ _
    _ = k ^ r := by simp

theorem surjCard_eq_ie (r k : Nat) : (surjCard r k : Int) = surjIE r k := by
  let bad (y : Fin k) : Finset (Fin r → Fin k) := Finset.univ.filter fun f => ∀ i, f i ≠ y
  have hsurj : Finset.univ.filter (fun f : Fin r → Fin k => Function.Surjective f) =
      Finset.univ.inf (fun y : Fin k => (bad y)ᶜ) := by
    ext f
    rw [Finset.mem_filter, mem_inf_iff]
    simp [bad, Function.Surjective]
  unfold surjCard
  rw [hsurj, Finset.inclusion_exclusion_card_inf_compl]
  have hinf (S : Finset (Fin k)) : (S.inf bad).card = (k - S.card) ^ r := by
    have hmem : S.inf bad = Fintype.piFinset (fun _ : Fin r => (Finset.univ \ S)) := by
      ext f
      simp only [mem_inf_iff, bad, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_sdiff]
      constructor
      · intro h i hi; exact h (f i) hi i rfl
      · intro h y hy i hfi; exact h i (hfi ▸ hy)
    rw [hmem, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp_rw [hinf]
  have hpart : (Finset.univ : Finset (Fin k)).powerset =
      (Finset.range (k + 1)).biUnion (fun j => (Finset.univ : Finset (Fin k)).powersetCard j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · intro _; exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    · intro _; trivial
  rw [hpart, Finset.sum_biUnion]
  · unfold surjIE
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        (-1 : Int) ^ S.card * (((k - S.card) ^ r : Nat) : Int) =
          (-1 : Int) ^ j * (((k - j) ^ r : Nat) : Int) := by
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

/-- Computable exact non-surjection count `k^r - surjCard r k`. -/
def nonSurjCnt (r k : Nat) : Nat := k ^ r - (surjIE r k).toNat

theorem nonSurjCnt_eq (r k : Nat) : nonSurjCnt r k = k ^ r - surjCard r k := by
  unfold nonSurjCnt
  rw [← surjCard_eq_ie, Int.toNat_natCast]

theorem card_nonSurj_fin (r k : Nat) :
    (Finset.univ.filter (fun f : Fin r → Fin k => ¬ Function.Surjective f)).card = nonSurjCnt r k := by
  rw [nonSurjCnt_eq]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r → Fin k))) (p := fun f => Function.Surjective f)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
  change surjCard r k + _ = k ^ r at htot
  omega

/-- Exact 4-block non-surjection DP step for `pCrossL4` (`k ∈ {8, 4, 2, 1}`). -/
def pCrossStep (k : Nat) (req : Bool) (uMax : Nat) (dp : Array Nat) : Array Nat :=
  tab (uMax + 1) fun tot =>
    sum (tot + 1) fun r =>
      dp.getD (tot - r) 0 * chooseFast tot r * (if req then nonSurjCnt r k else k ^ r)

def pCrossL4DP (mask uMax : Nat) : Array Nat :=
  let dp0 := tab (uMax + 1) fun r => if r = 0 then 1 else 0
  let dp1 := pCrossStep 8 ((mask &&& 1) != 0) uMax dp0
  let dp2 := pCrossStep 4 ((mask &&& 2) != 0) uMax dp1
  let dp3 := pCrossStep 2 ((mask &&& 4) != 0) uMax dp2
  pCrossStep 1 ((mask &&& 8) != 0) uMax dp3

def maskOfFinset4 (S : Finset (Fin 4)) : Nat :=
  (if (⟨0, by decide⟩ : Fin 4) ∈ S then 1 else 0) +
  (if (⟨1, by decide⟩ : Fin 4) ∈ S then 2 else 0) +
  (if (⟨2, by decide⟩ : Fin 4) ∈ S then 4 else 0) +
  (if (⟨3, by decide⟩ : Fin 4) ∈ S then 8 else 0)

theorem maskOfFinset4_lt (S : Finset (Fin 4)) : maskOfFinset4 S < 16 := by
  unfold maskOfFinset4; split_ifs <;> omega

theorem maskOfFinset4_bit (S : Finset (Fin 4)) (d : Fin 4) :
    ((maskOfFinset4 S &&& (1 <<< d.val)) != 0) = decide (d ∈ S) := by
  unfold maskOfFinset4
  fin_cases d <;> split_ifs <;> simp_all

/-- Exact match between computable `pCrossL4DP` and precomputed table `pCrossL4Arr` for all `mask < 16, u ≤ 18`. -/
theorem pCrossL4DP_eq_arr :
    (List.range 16).all (fun m =>
      let dp := pCrossL4DP m 18
      (List.range 19).all (fun u => decide (dp.getD u 0 = pCrossL4Arr.getD (m * 19 + u) 0))) = true := by
  decide +kernel

theorem pCrossL4_table_eq (m u : Nat) (hm : m < 16) (hu : u ≤ 18) :
    (pCrossL4DP m 18).getD u 0 = pCrossL4Arr.getD (m * 19 + u) 0 := by
  have h1 := List.all_eq_true.mp pCrossL4DP_eq_arr m (List.mem_range.mpr hm)
  exact of_decide_eq_true (List.all_eq_true.mp h1 u (List.mem_range.mpr (by omega)))

/-! ### Exact Bijection `card_nonSurj_L4`: 4-Block Partition of `{x : Fin 16 // x ≠ l}` -/

def sibBlockFinset (l : Fin 16) (d : Fin 4) : Finset (Fin 16) :=
  Finset.univ.filter fun x => inSibBlock d l x

theorem sibBlock_card : ∀ (l : Fin 16) (d : Fin 4), (sibBlockFinset l d).card = 2 ^ (3 - d.val) := by
  decide

def divDepth4 (l x : Fin 16) : Fin 4 :=
  if inSibBlock ⟨0, by decide⟩ l x then ⟨0, by decide⟩
  else if inSibBlock ⟨1, by decide⟩ l x then ⟨1, by decide⟩
  else if inSibBlock ⟨2, by decide⟩ l x then ⟨2, by decide⟩
  else ⟨3, by decide⟩

theorem divDepth4_spec : ∀ (l x : Fin 16), x ≠ l → inSibBlock (divDepth4 l x) l x := by decide
theorem divDepth4_unique : ∀ (l x : Fin 16) (d : Fin 4), inSibBlock d l x → divDepth4 l x = d := by decide
theorem inSibBlock_ne : ∀ (l x : Fin 16) (d : Fin 4), inSibBlock d l x → x ≠ l := by decide

/-- Cross-owner block coverage event: `f : U → {x : Fin 16 // x ≠ l}` surjects onto `sibBlockFinset l d`. -/
def crossCoversBlock {U : Type*} (l : Fin 16) (f : U → {x : Fin 16 // x ≠ l}) (d : Fin 4) : Prop :=
  ∀ x : Fin 16, inSibBlock d l x → ∃ i : U, (f i).val = x

/-- Clean 2-block splitting lemma for surjective/unrestricted subset avoidance (`α ⊕ β`). -/
private theorem card_split_avoid {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (P : (ι → α ⊕ β) → Prop) (reqB : Bool)
    (hP_loc : ∀ f g : ι → α ⊕ β,
      (∀ i, (f i).isLeft = (g i).isLeft) →
      (∀ i a, f i = Sum.inl a ↔ g i = Sum.inl a) → (P f ↔ P g))
    (cP : Nat → Nat)
    (hP_card : ∀ (sA : Finset ι),
      (Finset.univ.filter (fun g : sA → α =>
        ∀ f : ι → α ⊕ β, (∀ i : sA, f i.val = Sum.inl (g i)) → (∀ i, i ∉ sA → (f i).isRight) → P f)).card = cP sA.card)
    (hB_nonempty : Nonempty β) :
    (Finset.univ.filter (fun f : ι → α ⊕ β =>
      P f ∧ (if reqB then ¬ ∀ b : β, ∃ i, f i = Sum.inr b else True))).card =
      ∑ r ∈ Finset.range (Fintype.card ι + 1),
        cP (Fintype.card ι - r) * (Fintype.card ι).choose r *
          (if reqB then nonSurjCnt r (Fintype.card β) else (Fintype.card β) ^ r) := by
  let pred (f : ι → α ⊕ β) : Prop :=
    P f ∧ (if reqB then ¬ ∀ b : β, ∃ i, f i = Sum.inr b else True)
  let part (f : ι → α ⊕ β) : Finset ι := Finset.univ.filter fun i => (f i).isRight
  have hfib := Finset.card_eq_sum_card_fiberwise (f := part)
    (s := Finset.univ.filter pred) (t := (Finset.univ : Finset (Finset ι)))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [hfib]
  obtain ⟨b0⟩ := hB_nonempty
  have hsingle (sB : Finset ι) :
      ((Finset.univ.filter pred).filter (fun f => part f = sB)).card =
        cP (Fintype.card ι - sB.card) *
          (if reqB then nonSurjCnt sB.card (Fintype.card β) else (Fintype.card β) ^ sB.card) := by
    let sA := Finset.univ \ sB
    have hsA_card : sA.card = Fintype.card ι - sB.card := by
      simp [sA, Finset.card_sdiff_of_subset (Finset.subset_univ sB)]
    let setA := Finset.univ.filter (fun g : sA → α =>
      ∀ f : ι → α ⊕ β, (∀ i : sA, f i.val = Sum.inl (g i)) → (∀ i, i ∉ sA → (f i).isRight) → P f)
    let setB := Finset.univ.filter (fun g : sB → β => if reqB then ¬ Function.Surjective g else True)
    have hcardB : setB.card =
        if reqB then nonSurjCnt sB.card (Fintype.card β) else (Fintype.card β) ^ sB.card := by
      have eI : sB ≃ Fin sB.card := Fintype.equivFinOfCardEq (Fintype.card_coe sB)
      have eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
      cases reqB
      · simp [setB]
      · simp only [setB, ↓reduceIte, ← card_nonSurj_fin sB.card (Fintype.card β)]
        refine Finset.card_bij (fun g _ => eB ∘ g ∘ eI.symm) ?_ ?_ ?_
        · intro g hg; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩
          apply (Finset.mem_filter.mp hg).2; intro y
          obtain ⟨j, hj⟩ := hs (eB y); exact ⟨eI.symm j, eB.injective hj⟩
        · intro g₁ _ g₂ _ heq; funext i
          exact eB.injective (by simpa using congrFun heq (eI i))
        · intro h hh; refine ⟨eB.symm ∘ h ∘ eI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩, ?_⟩
          · apply (Finset.mem_filter.mp hh).2; intro y
            obtain ⟨i, hi⟩ := hs (eB.symm y); exact ⟨eI i, by simpa using congrArg eB hi⟩
          · funext j; simp
    rw [← hsA_card, ← hP_card sA, ← hcardB, ← Finset.card_product]
    let merge (gA : sA → α) (gB : sB → β) : ι → α ⊕ β := fun i =>
      if h : i ∈ sB then Sum.inr (gB ⟨i, h⟩)
      else Sum.inl (gA ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
    refine Finset.card_bij
      (fun p _ => merge p.1 p.2) ?_ ?_ ?_ |>.symm
    · rintro ⟨gA, gB⟩ hmem
      have hgA := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      have hgB := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
      have hpart : part (merge gA gB) = sB := by
        ext i; simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, merge]
        by_cases h : i ∈ sB <;> simp [h]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, hpart⟩
      · exact hgA (merge gA gB)
          (fun i => by have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2; simp [merge, hi])
          (fun i hi => by
            have hib : i ∈ sB := by by_contra h; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            simp [merge, hib])
      · cases reqB
        · trivial
        · simp only [↓reduceIte] at hgB ⊢
          intro hcov; apply hgB; intro b
          obtain ⟨i, hi⟩ := hcov b
          by_cases hib : i ∈ sB
          · simp only [merge, dif_pos hib, Sum.inr.injEq] at hi; exact ⟨⟨i, hib⟩, hi⟩
          · simp only [merge, dif_neg hib] at hi; cases hi
    · rintro ⟨gA1, gB1⟩ _ ⟨gA2, gB2⟩ _ heq
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2
        have h := congrFun heq i.val
        simp only [merge, dif_neg hi, Sum.inl.injEq] at h; exact h
      · have h := congrFun heq i.val
        simp only [merge, dif_pos i.property, Sum.inr.injEq] at h; exact h
    · intro f hf
      have hpred := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hpart : part f = sB := (Finset.mem_filter.mp hf).2
      have hL (i : sA) : ∃ a, f i.val = Sum.inl a := by
        have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2
        cases hfi : f i.val with
        | inl a => exact ⟨a, rfl⟩
        | inr b =>
          exfalso; apply hi; rw [← hpart]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfi]⟩
      have hR (i : sB) : ∃ b, f i.val = Sum.inr b := by
        have hi_mem : i.val ∈ part f := by rw [hpart]; exact i.property
        have hi : (f i.val).isRight = true := (Finset.mem_filter.mp hi_mem).2
        cases hfi : f i.val with
        | inl a => simp [hfi] at hi
        | inr b => exact ⟨b, rfl⟩
      let gA : sA → α := fun i => Classical.choose (hL i)
      let gB : sB → β := fun i => Classical.choose (hR i)
      have hmerge : merge gA gB = f := by
        funext i
        by_cases hib : i ∈ sB
        · simp only [merge, dif_pos hib, gB]; exact (Classical.choose_spec (hR ⟨i, hib⟩)).symm
        · simp only [merge, dif_neg hib, gA]
          exact (Classical.choose_spec (hL ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩⟩)).symm
      refine ⟨(gA, gB), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hmerge⟩
      · intro f' hf'L hf'R
        rw [← hP_loc f f']
        · exact hpred.1
        · intro i
          by_cases hib : i ∈ sB
          · have hi_mem : i ∈ part f := by rw [hpart]; exact hib
            have hr1 : (f i).isRight = true := (Finset.mem_filter.mp hi_mem).2
            have hiA : i ∉ sA := by simp [sA, hib]
            have hr2 : (f' i).isRight = true := hf'R i hiA
            cases h1 : f i <;> cases h2 : f' i <;> simp_all
          · have hiA : i ∈ sA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩
            have h1 : f i = Sum.inl (gA ⟨i, hiA⟩) := Classical.choose_spec (hL ⟨i, hiA⟩)
            have h2 : f' i = Sum.inl (gA ⟨i, hiA⟩) := hf'L ⟨i, hiA⟩
            simp [h1, h2]
        · intro i a
          by_cases hib : i ∈ sB
          · have hi_mem : i ∈ part f := by rw [hpart]; exact hib
            have hr1 : (f i).isRight = true := (Finset.mem_filter.mp hi_mem).2
            have hr2 : (f' i).isRight = true := hf'R i (by simp [sA, hib])
            cases h1 : f i <;> cases h2 : f' i <;> simp_all
          · have hiA : i ∈ sA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩
            have h1 : f i = Sum.inl (gA ⟨i, hiA⟩) := Classical.choose_spec (hL ⟨i, hiA⟩)
            have h2 : f' i = Sum.inl (gA ⟨i, hiA⟩) := hf'L ⟨i, hiA⟩
            rw [h1, h2]
      · cases reqB
        · trivial
        · simp only [↓reduceIte] at hpred ⊢
          intro hsurj; apply hpred.2; intro b
          obtain ⟨i, hi⟩ := hsurj b
          exact ⟨i.val, by rw [← hmerge]; simp [merge, dif_pos i.property, hi]⟩
  simp_rw [hsingle]
  have hpartU : (Finset.univ : Finset (Finset ι)) =
      (Finset.range (Fintype.card ι + 1)).biUnion (fun r => (Finset.univ : Finset ι).powersetCard r) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
  rw [hpartU, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ s ∈ (Finset.univ : Finset ι).powersetCard r,
        cP (Fintype.card ι - s.card) * (if reqB then nonSurjCnt s.card (Fintype.card β) else (Fintype.card β) ^ s.card) =
          cP (Fintype.card ι - r) * (if reqB then nonSurjCnt r (Fintype.card β) else (Fintype.card β) ^ r) := by
      intro s hs; rw [(Finset.mem_powersetCard.mp hs).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
    ring
  · intro i _ j _ hij
    change Disjoint _ _; rw [Finset.disjoint_left]; intro s hsi hsj
    exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)

/-- Exact cardinality of cross-owner leaf tuples failing to surject on every `d ∈ S` equals `pCrossL4DP`. -/
theorem card_nonSurj_L4.{u} {U : Type u} [Fintype U] (l : Fin 16)
    (S : Finset (Fin 4)) (uMax : Nat) (hu : Fintype.card U ≤ uMax) :
    (Finset.univ.filter (fun f : U → {x : Fin 16 // x ≠ l} => ∀ d ∈ S, ¬ crossCoversBlock l f d)).card =
      (pCrossL4DP (maskOfFinset4 S) uMax).getD (Fintype.card U) 0 := by
  let r0 := ((maskOfFinset4 S &&& 1) != 0)
  let r1 := ((maskOfFinset4 S &&& 2) != 0)
  let r2 := ((maskOfFinset4 S &&& 4) != 0)
  let r3 := ((maskOfFinset4 S &&& 8) != 0)
  let dp0 := tab (uMax + 1) fun r => if r = 0 then 1 else 0
  let dp1 := pCrossStep 8 r0 uMax dp0
  let dp2 := pCrossStep 4 r1 uMax dp1
  let dp3 := pCrossStep 2 r2 uMax dp2
  let dp4 := pCrossStep 1 r3 uMax dp3
  have hstep_dp (k : Nat) (req : Bool) (dp : Array Nat) (n : Nat) (hn : n ≤ uMax) :
      (pCrossStep k req uMax dp).getD n 0 =
        ∑ r ∈ Finset.range (n + 1),
          dp.getD (n - r) 0 * n.choose r * (if req then nonSurjCnt r k else k ^ r) := by
    unfold pCrossStep
    rw [tab_get _ _ _ (Nat.lt_succ_of_le hn), sum_eq]
    refine Finset.sum_congr rfl fun r _ => by rw [chooseFast_eq]
  -- Stage 0..4 over `T0 = Empty`, `T1 = T0 ⊕ Fin 8`, `T2 = T1 ⊕ Fin 4`, `T3 = T2 ⊕ Fin 2`, `T4 = T3 ⊕ Fin 1`
  let P1 {ι : Type u} (f : ι → Empty ⊕ Fin 8) : Prop :=
    if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inr b else True
  let P2 {ι : Type u} (f : ι → (Empty ⊕ Fin 8) ⊕ Fin 4) : Prop :=
    (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inr b else True)
  let P3 {ι : Type u} (f : ι → ((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) : Prop :=
    (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
    (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r2 then ¬ ∀ b : Fin 2, ∃ i, f i = Sum.inr b else True)
  let P4 {ι : Type u} (f : ι → (((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) ⊕ Fin 1) : Prop :=
    (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) else True) ∧
    (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
    (if r2 then ¬ ∀ b : Fin 2, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r3 then ¬ ∀ b : Fin 1, ∃ i, f i = Sum.inr b else True)
  have h1 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P1 (ι := ι))).card = dp1.getD (Fintype.card ι) 0 := by
    rw [hstep_dp 8 r0 dp0 _ hn]
    have h := card_split_avoid (ι := ι) (α := Empty) (β := Fin 8) (fun _ => True) r0
      (fun _ _ _ _ => Iff.rfl) (fun n => dp0.getD n 0)
      (fun sA => by
        have hs : sA.card ≤ uMax := le_trans (Finset.card_le_univ sA) hn
        rw [show dp0.getD sA.card 0 = if sA.card = 0 then 1 else 0 from tab_get _ _ _ (Nat.lt_succ_of_le hs) 0]
        simp only [imp_true_iff, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_empty, Fintype.card_coe]
        cases sA.card <;> simp)
      ⟨0⟩
    simp only [Fintype.card_fin] at h
    rw [← h]; congr 1; ext f; simp [P1]
  have h2 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P2 (ι := ι))).card = dp2.getD (Fintype.card ι) 0 := by
    rw [hstep_dp 4 r1 dp1 _ hn]
    have h := card_split_avoid (ι := ι) (α := Empty ⊕ Fin 8) (β := Fin 4)
      (fun f => if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inr b) else True) r1
      (fun f g _ hinl => by
        cases hr0 : r0
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i (Sum.inr b)).mp hi⟩ | exact ⟨i, (hinl i (Sum.inr b)).mpr hi⟩)
      (fun n => dp1.getD n 0)
      (fun sA => by
        have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hn
        rw [← Fintype.card_coe sA, ← h1 hs]; congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1]
        constructor
        · intro hall; cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hall ⊢; intro hcov
            let f : ι → (Empty ⊕ Fin 8) ⊕ Fin 4 := fun i =>
              if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr 0
            apply hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
            intro b; obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · intro hg f hfL hfR; cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr)
      ⟨0⟩
    simpa [P2] using h
  have h3 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P3 (ι := ι))).card = dp3.getD (Fintype.card ι) 0 := by
    rw [hstep_dp 2 r2 dp2 _ hn]
    have h := card_split_avoid (ι := ι) (α := (Empty ⊕ Fin 8) ⊕ Fin 4) (β := Fin 2)
      (fun f => (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
                (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inr b) else True)) r2
      (fun f g _ hinl => by
        refine and_congr ?_ ?_
        · cases hr0 : r0
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
        · cases hr1 : r1
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩)
      (fun n => dp2.getD n 0)
      (fun sA => by
        have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hn
        rw [← Fintype.card_coe sA, ← h2 hs]; congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P2]
        constructor
        · intro hall
          let f : ι → ((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2 := fun i =>
            if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr 0
          have hf := hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
          refine ⟨?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hf ⊢; intro hcov; apply hf.1; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · intro hg f hfL hfR
          refine ⟨?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg.1; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr)
      ⟨0⟩
    simpa [P3, and_assoc] using h
  have h4 : (Finset.univ.filter (P4 (ι := U))).card = dp4.getD (Fintype.card U) 0 := by
    rw [hstep_dp 1 r3 dp3 _ hu]
    have h := card_split_avoid (ι := U) (α := ((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) (β := Fin 1)
      (fun f => (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) else True) ∧
                (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
                (if r2 then ¬ ∀ b : Fin 2, ∃ i, f i = Sum.inl (Sum.inr b) else True)) r3
      (fun f g _ hinl => by
        refine and_congr ?_ (and_congr ?_ ?_)
        · cases hr0 : r0
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
        · cases hr1 : r1
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
        · cases hr2 : r2
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩)
      (fun n => dp3.getD n 0)
      (fun sA => by
        have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hu
        rw [← Fintype.card_coe sA, ← h3 hs]; congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P3]
        constructor
        · intro hall
          let f : U → (((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) ⊕ Fin 1 := fun i =>
            if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr 0
          have hf := hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
          refine ⟨?_, ?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hf ⊢; intro hcov; apply hf.1; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2.1; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
          · cases hr2 : r2
            · trivial
            · simp only [hr2, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2.2; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · intro hg f hfL hfR
          refine ⟨?_, ?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg.1; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2.1; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr
          · cases hr2 : r2
            · trivial
            · simp only [hr2, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2.2; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr)
      ⟨0⟩
    simpa [P4, and_assoc] using h
  change _ = dp4.getD (Fintype.card U) 0
  rw [← h4]
  -- Biject `{x : Fin 16 // x ≠ l}` with `(((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) ⊕ Fin 1`
  let eq0 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨0, by decide⟩} ≃ Fin 8 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let eq1 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨1, by decide⟩} ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let eq2 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨2, by decide⟩} ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let eq3 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨3, by decide⟩} ≃ Fin 1 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let T := (((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) ⊕ Fin 1
  let toT (x : {x : Fin 16 // x ≠ l}) : T :=
    if h0 : inSibBlock ⟨0, by decide⟩ l x.val then
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (eq0 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩))))
    else if h1 : inSibBlock ⟨1, by decide⟩ l x.val then
      Sum.inl (Sum.inl (Sum.inr (eq1 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)))
    else if h2 : inSibBlock ⟨2, by decide⟩ l x.val then
      Sum.inl (Sum.inr (eq2 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩))
    else
      have h3 : inSibBlock ⟨3, by decide⟩ l x.val := by
        have hd := divDepth4_spec l x.val x.property
        unfold divDepth4 at hd; simp only [h0, h1, h2, ↓reduceIte] at hd; exact hd
      Sum.inr (eq3 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩)
  let ofT : T → {x : Fin 16 // x ≠ l}
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl e))) => Empty.elim e
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr a))) =>
        ⟨(eq0.symm a).val, inSibBlock_ne l _ ⟨0, by decide⟩ (Finset.mem_filter.mp (eq0.symm a).property).2⟩
    | Sum.inl (Sum.inl (Sum.inr a)) =>
        ⟨(eq1.symm a).val, inSibBlock_ne l _ ⟨1, by decide⟩ (Finset.mem_filter.mp (eq1.symm a).property).2⟩
    | Sum.inl (Sum.inr a) =>
        ⟨(eq2.symm a).val, inSibBlock_ne l _ ⟨2, by decide⟩ (Finset.mem_filter.mp (eq2.symm a).property).2⟩
    | Sum.inr a =>
        ⟨(eq3.symm a).val, inSibBlock_ne l _ ⟨3, by decide⟩ (Finset.mem_filter.mp (eq3.symm a).property).2⟩
  let hT_eq : Equiv {x : Fin 16 // x ≠ l} T :=
    { toFun := toT, invFun := ofT
      left_inv := fun ⟨x, hx⟩ => by
        dsimp only [toT]
        split_ifs <;> simp [ofT]
      right_inv := fun t => by
        rcases t with (((e | a) | a) | a) | a
        · exact Empty.elim e
        · dsimp only [ofT, toT]
          have h0 := (Finset.mem_filter.mp (eq0.symm a).property).2
          rw [dif_pos h0]
          have hsub : (⟨(eq0.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨0, by decide⟩}) = eq0.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h1 := (Finset.mem_filter.mp (eq1.symm a).property).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l (eq1.symm a).val := fun h0 => by
            have := (divDepth4_unique l _ _ h0).symm.trans (divDepth4_unique l _ _ h1); cases this
          rw [dif_neg hn0, dif_pos h1]
          have hsub : (⟨(eq1.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨1, by decide⟩}) = eq1.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h2 := (Finset.mem_filter.mp (eq2.symm a).property).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l (eq2.symm a).val := fun h0 => by
            have := (divDepth4_unique l _ _ h0).symm.trans (divDepth4_unique l _ _ h2); cases this
          have hn1 : ¬ inSibBlock ⟨1, by decide⟩ l (eq2.symm a).val := fun h1 => by
            have := (divDepth4_unique l _ _ h1).symm.trans (divDepth4_unique l _ _ h2); cases this
          rw [dif_neg hn0, dif_neg hn1, dif_pos h2]
          have hsub : (⟨(eq2.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨2, by decide⟩}) = eq2.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h3 := (Finset.mem_filter.mp (eq3.symm a).property).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l (eq3.symm a).val := fun h0 => by
            have := (divDepth4_unique l _ _ h0).symm.trans (divDepth4_unique l _ _ h3); cases this
          have hn1 : ¬ inSibBlock ⟨1, by decide⟩ l (eq3.symm a).val := fun h1 => by
            have := (divDepth4_unique l _ _ h1).symm.trans (divDepth4_unique l _ _ h3); cases this
          have hn2 : ¬ inSibBlock ⟨2, by decide⟩ l (eq3.symm a).val := fun h2 => by
            have := (divDepth4_unique l _ _ h2).symm.trans (divDepth4_unique l _ _ h3); cases this
          rw [dif_neg hn0, dif_neg hn1, dif_neg hn2]
          have hsub : (⟨(eq3.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨3, by decide⟩}) = eq3.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply] }
  have hr0 : r0 = decide ((⟨0, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨0, by decide⟩
  have hr1 : r1 = decide ((⟨1, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨1, by decide⟩
  have hr2 : r2 = decide ((⟨2, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨2, by decide⟩
  have hr3 : r3 = decide ((⟨3, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨3, by decide⟩
  have hiff (f : U → {x : Fin 16 // x ≠ l}) :
      (∀ d ∈ S, ¬ crossCoversBlock l f d) ↔ P4 (hT_eq ∘ f) := by
    have hcov0 : crossCoversBlock l f ⟨0, by decide⟩ ↔
        ∀ b : Fin 8, ∃ i, hT_eq (f i) = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq0.symm b).val (Finset.mem_filter.mp (eq0.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr b)))) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq0 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    have hcov1 : crossCoversBlock l f ⟨1, by decide⟩ ↔
        ∀ b : Fin 4, ∃ i, hT_eq (f i) = Sum.inl (Sum.inl (Sum.inr b)) := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq1.symm b).val (Finset.mem_filter.mp (eq1.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inl (Sum.inl (Sum.inr b))) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    have hcov2 : crossCoversBlock l f ⟨2, by decide⟩ ↔
        ∀ b : Fin 2, ∃ i, hT_eq (f i) = Sum.inl (Sum.inr b) := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq2.symm b).val (Finset.mem_filter.mp (eq2.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inl (Sum.inr b)) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    have hcov3 : crossCoversBlock l f ⟨3, by decide⟩ ↔
        ∀ b : Fin 1, ∃ i, hT_eq (f i) = Sum.inr b := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq3.symm b).val (Finset.mem_filter.mp (eq3.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inr b) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq3 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    simp only [P4, Function.comp, hr0, hr1, hr2, hr3, ← hcov0, ← hcov1, ← hcov2, ← hcov3,
      decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs with hs; exact h _ hs
      · split_ifs with hs; exact h _ hs
      · split_ifs with hs; exact h _ hs
      · split_ifs with hs; exact h _ hs
    · rintro ⟨h0, h1, h2, h3⟩ d hd
      fin_cases d
      · have hd' : (⟨0, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h0; exact h0
      · have hd' : (⟨1, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h1; exact h1
      · have hd' : (⟨2, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h2; exact h2
      · have hd' : (⟨3, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h3; exact h3
  refine Finset.card_bij (fun f _ => hT_eq ∘ f) ?_ ?_ ?_
  · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff f).mp (Finset.mem_filter.mp hf).2⟩
  · intro f₁ _ f₂ _ heq; funext i; exact hT_eq.injective (congrFun heq i)
  · intro g hg
    refine ⟨hT_eq.symm ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩, by funext i; simp⟩
    have hcomp : hT_eq ∘ (hT_eq.symm ∘ g) = g := by funext i; simp
    rw [hcomp]; exact (Finset.mem_filter.mp hg).2

/-! ### Exact 2-Population (Guarded) & 3-Population (Guardless Model E) Inclusion-Exclusion -/

section GenericIE
variable {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def allMiss {α : Type*} [Fintype α] (p : α → K → Prop) (S : Finset K) : Finset α :=
  Finset.univ.filter fun a => ∀ i ∈ S, ¬ p a i

noncomputable def jointGames (H O A D : Type*) [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    (a : A → K → Prop) (d : D → K → Prop) : Finset ((H → A) × (O → D)) :=
  Finset.univ.filter fun p => ∀ i : K, (∃ h, a (p.1 h) i) ∨ (∃ o, d (p.2 o) i)

theorem jointGames_card (H O A D : Type*) [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    (a : A → K → Prop) (d : D → K → Prop) :
    ((jointGames H O A D a d).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int) ^ S.card * (((allMiss a S).card : Int) ^ Fintype.card H * ((allMiss d S).card : Int) ^ Fintype.card O) := by
  let bad (i : K) : Finset ((H → A) × (O → D)) :=
    Finset.univ.filter fun x => (∀ h, ¬ a (x.1 h) i) ∧ (∀ o, ¬ d (x.2 o) i)
  have hgame : jointGames H O A D a d = Finset.univ.inf (fun i => (bad i)ᶜ) := by
    ext p
    simp only [jointGames, mem_inf_iff, Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, true_imp_iff]
    constructor <;> intro h i
    · intro hbad; rcases h i with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact hbad.1 x hx
      · exact hbad.2 y hy
    · by_cases hx : ∃ x, a (p.1 x) i
      · exact Or.inl hx
      · push Not at hx; exact Or.inr (by by_contra hy; push Not at hy; exact h i ⟨hx, hy⟩)
  rw [hgame, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl; intro S _
  have groups : S.inf bad = (Fintype.piFinset (fun _ : H => allMiss a S)) ×ˢ
      (Fintype.piFinset (fun _ : O => allMiss d S)) := by
    ext p
    simp only [mem_inf_iff, bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      allMiss, Fintype.mem_piFinset]
    constructor
    · intro h; exact ⟨fun j i hi => (h i hi).1 j, fun j i hi => (h i hi).2 j⟩
    · rintro ⟨x, y⟩ i hi; exact ⟨fun j => x j i hi, fun j => y j i hi⟩
  simp [groups, Finset.card_product, Fintype.card_piFinset]

noncomputable def jointGames3 (H O U A D C : Type*)
    [Fintype H] [Fintype O] [Fintype U] [Fintype A] [Fintype D] [Fintype C]
    (a : A → K → Prop) (d : D → K → Prop) (c : (U → C) → K → Prop) :
    Finset (((H → A) × (O → D)) × (U → C)) :=
  Finset.univ.filter fun p =>
    ∀ i : K, (∃ h, a (p.1.1 h) i) ∨ (∃ o, d (p.1.2 o) i) ∨ c p.2 i

theorem jointGames3_card (H O U A D C : Type*)
    [Fintype H] [Fintype O] [Fintype U] [Fintype A] [Fintype D] [Fintype C]
    (a : A → K → Prop) (d : D → K → Prop) (c : (U → C) → K → Prop) :
    ((jointGames3 H O U A D C a d c).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int) ^ S.card *
          (((allMiss a S).card : Int) ^ Fintype.card H *
           ((allMiss d S).card : Int) ^ Fintype.card O *
           ((Finset.univ.filter (fun f : U → C => ∀ i ∈ S, ¬ c f i)).card : Int)) := by
  let bad (i : K) : Finset (((H → A) × (O → D)) × (U → C)) :=
    Finset.univ.filter fun x => (∀ h, ¬ a (x.1.1 h) i) ∧ (∀ o, ¬ d (x.1.2 o) i) ∧ ¬ c x.2 i
  have hgame : jointGames3 H O U A D C a d c = Finset.univ.inf (fun i => (bad i)ᶜ) := by
    ext p
    simp only [jointGames3, mem_inf_iff, Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, true_imp_iff]
    constructor <;> intro h i
    · intro hbad; rcases h i with ⟨x, hx⟩ | ⟨y, hy⟩ | hz
      · exact hbad.1 x hx
      · exact hbad.2.1 y hy
      · exact hbad.2.2 hz
    · by_cases hx : ∃ x, a (p.1.1 x) i
      · exact Or.inl hx
      · push Not at hx
        by_cases hy : ∃ y, d (p.1.2 y) i
        · exact Or.inr (Or.inl hy)
        · push Not at hy; exact Or.inr (Or.inr (by by_contra hz; exact h i ⟨hx, hy, hz⟩))
  rw [hgame, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl; intro S _
  have groups : S.inf bad =
      ((Fintype.piFinset (fun _ : H => allMiss a S)) ×ˢ (Fintype.piFinset (fun _ : O => allMiss d S))) ×ˢ
      (Finset.univ.filter (fun f : U → C => ∀ i ∈ S, ¬ c f i)) := by
    ext p
    simp only [mem_inf_iff, bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      allMiss, Fintype.mem_piFinset]
    constructor
    · intro h; exact ⟨⟨fun j i hi => (h i hi).1 j, fun j i hi => (h i hi).2.1 j⟩, fun i hi => (h i hi).2.2⟩
    · rintro ⟨⟨x, y⟩, z⟩ i hi; exact ⟨fun j => x j i hi, fun j => y j i hi, z i hi⟩
  simp [groups, Finset.card_product, Fintype.card_piFinset]

end GenericIE

/-! ### Explicit `pairAD` & Horner Packers for Guarded (`shapeG`, `shapeL`) and Guardless (`shape0`, `shapeGL`) -/

def shapeMissG (s : GuardShape) (e : Coordinate s → Nat) (S : Finset (Coordinate s)) (dCut : Nat) : Nat :=
  if _h : ∃ j ∈ S, j.val = dCut then 0
  else Coeff.coeff s.weight (∏ i : Coordinate s, Coeff.geom (if i ∈ S ∧ i.val < dCut then e i else s.caps i + 1))

def pairAD_G (s : GuardShape) (e : Coordinate s → Nat) (S : Finset (Coordinate s)) : Nat × Nat :=
  (shapeMissG s e S (s.depth + 1),
   ∑ j : Fin s.depth, 2 ^ (s.depth - 1 - j.val) * shapeMissG s e S j.val)

def termIE_G (s : GuardShape) (e : Coordinate s → Nat) (m v : Nat) : Int :=
  ∑ S ∈ (Finset.univ : Finset (Coordinate s)).powerset,
    let ad := pairAD_G s e S
    (-1 : Int) ^ S.card * (ad.1 ^ v * ad.2 ^ (m - v) : Nat)

def directIE_G (s : GuardShape) (m v : Nat) : Int :=
  ((RankedWords.enumerate s.caps s.weight).map fun e => termIE_G s e m v).sum

/-- Compact `2^128`-radix Horner packer for the 36 guarded cells (`1 ≤ v ≤ m ≤ 8`). -/
def placeBaseG : Nat := 2 ^ 128
abbrev Cell := Nat × Nat

def gIndices (v start n : Nat) : List Cell := (List.range' start n).map fun j => (v + j, v)
def gBands (vs : List Nat) : List Cell := vs.flatMap fun v => gIndices v 0 (9 - v)
def schedG : List Cell := gBands [1, 2, 3, 4, 5, 6, 7, 8]

def placeG : List Cell → (Cell → Int) → Int
  | [], _ => 0
  | c :: cs, f => f c + (placeBaseG : Int) * placeG cs f

theorem placeG_cat (xs ys : List Cell) (f : Cell → Int) :
    placeG (xs ++ ys) f = placeG xs f + (placeBaseG : Int) ^ xs.length * placeG ys f := by
  induction xs with
  | nil => simp [placeG]
  | cons x xs ih => simp only [List.cons_append, placeG, List.length_cons, ih, pow_succ]; ring

theorem placeG_sum {α : Type*} (s : Finset α) (cs : List Cell) (f : α → Cell → Int) :
    placeG cs (fun c => ∑ a ∈ s, f a c) = ∑ a ∈ s, placeG cs (f a) := by
  induction cs with
  | nil => simp [placeG]
  | cons x xs ih => simp only [placeG, ih, Finset.mul_sum, Finset.sum_add_distrib]

theorem placeG_list_sum {α : Type*} (l : List α) (cs : List Cell) (f : α → Cell → Int) :
    placeG cs (fun c => (l.map (f · c)).sum) = (l.map (fun a => placeG cs (f a))).sum := by
  induction l with
  | nil =>
    induction cs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_nil, List.sum_nil] at ih ⊢; simp [placeG, ih]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]; clear ih
    induction cs with
    | nil => simp [placeG]
    | cons c cs ihc => simp only [placeG, ihc]; ring

theorem placeG_mul_const (k : Int) (cs : List Cell) (f : Cell → Int) :
    placeG cs (fun c => k * f c) = k * placeG cs f := by
  induction cs with
  | nil => simp [placeG]
  | cons c cs ih => simp only [placeG, ih]; ring

def f5Series (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + x * f5Series x n

def gMonomial (a d : Nat) (c : Cell) : Int := (a ^ c.2 * d ^ (c.1 - c.2) : Nat)

theorem gBlock_horner (a d v start n : Nat) :
    placeG (gIndices v start n) (gMonomial a d) =
    ((a ^ v * d ^ start * f5Series (placeBaseG * d) n : Nat) : Int) := by
  induction n generalizing start with
  | zero => simp [gIndices, List.range', placeG, f5Series]
  | succ n ih =>
    rw [show gIndices v start (n + 1) = (v + start, v) :: gIndices v (start + 1) n by
      simp [gIndices, List.range'_succ]]
    simp only [placeG, ih, gMonomial, Nat.add_sub_cancel_left, f5Series, pow_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

def gBandHorner (a d : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => a ^ v * f5Series (placeBaseG * d) (9 - v) + placeBaseG ^ (9 - v) * gBandHorner a d vs

theorem gBand_horner (a d : Nat) (vs : List Nat) :
    placeG (gBands vs) (gMonomial a d) = (gBandHorner a d vs : Int) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [gBands, List.flatMap_cons] at ih ⊢
    rw [placeG_cat, gBlock_horner, ih]
    simp only [gIndices, List.length_map, List.length_range', gBandHorner, pow_zero, mul_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

/-- Computable `pairAD` on raw digit lists (`List Nat`) for fast kernel batch certification. -/
def shapeMissList (caps : List Nat) (weight : Nat) (e : List Nat) (mask dCut : Nat) : Nat :=
  if dCut < caps.length && ((mask &&& (1 <<< dCut)) != 0) then 0
  else
    let prod := (List.range caps.length).foldl (fun acc i =>
      let b := if ((mask &&& (1 <<< i)) != 0) && i < dCut then e.getD i 0 else caps.getD i 0 + 1
      acc * Coeff.geom b) 1
    Coeff.coeff weight prod

def pairADListG (L : Nat) (caps : List Nat) (weight : Nat) (e : List Nat) (mask : Nat) : Nat × Nat :=
  (shapeMissList caps weight e mask (L + 1),
   (List.range L).foldl (fun acc j => acc + (1 <<< (L - 1 - j)) * shapeMissList caps weight e mask j) 0)

def fastTermListG (L : Nat) (caps : List Nat) (weight : Nat) (e : List Nat) : Int :=
  (List.range (1 <<< (L + 1))).foldl (fun acc mask =>
    let ad := pairADListG L caps weight e mask
    let pop := (List.range (L + 1)).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
    let sg : Int := if pop % 2 = 1 then -1 else 1
    acc + sg * (gBandHorner ad.1 ad.2 [1, 2, 3, 4, 5, 6, 7, 8] : Int)) 0

def rangeBatchG (L : Nat) (caps : List Nat) (weight : Nat) (digs : Nat → List Nat) (start len : Nat) : Int :=
  ((List.range' start len).map fun r => fastTermListG L caps weight (digs r)).sum

theorem rangeBatchG_add (L : Nat) (caps : List Nat) (weight : Nat) (digs : Nat → List Nat) (a b c : Nat) :
    rangeBatchG L caps weight digs a (b + c) =
      rangeBatchG L caps weight digs a b + rangeBatchG L caps weight digs (a + b) c := by
  unfold rangeBatchG
  rw [← List.range'_append_1, List.map_append, List.sum_append]

theorem placeG_injective {cs : List Cell} {f g : Cell → Int}
    (hf : ∀ c ∈ cs, 0 ≤ f c ∧ f c < placeBaseG)
    (hg : ∀ c ∈ cs, 0 ≤ g c ∧ g c < placeBaseG)
    (h : placeG cs f = placeG cs g) : ∀ c ∈ cs, f c = g c := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hf0 := hf x (List.mem_cons_self ..)
    have hg0 := hg x (List.mem_cons_self ..)
    change f x + (placeBaseG : Int) * placeG xs f = g x + (placeBaseG : Int) * placeG xs g at h
    have hm := congrArg (fun n : Int => n % placeBaseG) h
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hf0.1 hf0.2,
      Int.emod_eq_of_lt hg0.1 hg0.2] at hm
    have hn : (placeBaseG : Int) ≠ 0 := by decide
    rw [hm, add_right_inj, mul_right_inj' hn] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact hm
    · exact ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
        (fun a ha => hg a (List.mem_cons_of_mem x ha)) h c ht

/-! ### Guardless `2^96`-Radix Horner Packer (`shape0`, `shapeGL`, 28 cells per mask) -/

def placeBaseGL : Nat := 2 ^ 96

def glIndices (v start n : Nat) : List Cell := (List.range' start n).map fun o => (v, o)
def glBands (vs : List Nat) : List Cell := vs.flatMap fun v => glIndices v 0 (7 - v)
def schedGL : List Cell := glBands [0, 1, 2, 3, 4, 5, 6]

def placeGL : List Cell → (Cell → Nat) → Nat
  | [], _ => 0
  | c :: cs, f => f c + placeBaseGL * placeGL cs f

theorem placeGL_cat (xs ys : List Cell) (f : Cell → Nat) :
    placeGL (xs ++ ys) f = placeGL xs f + placeBaseGL ^ xs.length * placeGL ys f := by
  induction xs with
  | nil => simp [placeGL]
  | cons x xs ih => simp only [List.cons_append, placeGL, List.length_cons, ih, pow_succ]; ring

theorem placeGL_list_sum {α : Type*} (l : List α) (cs : List Cell) (f : α → Cell → Nat) :
    placeGL cs (fun c => (l.map (f · c)).sum) = (l.map (fun a => placeGL cs (f a))).sum := by
  induction l with
  | nil =>
    induction cs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_nil, List.sum_nil] at ih ⊢; simp [placeGL, ih]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]; clear ih
    induction cs with
    | nil => simp [placeGL]
    | cons c cs ihc => simp only [placeGL, ihc]; ring

def glMonomial (a d : Nat) (c : Cell) : Nat := a ^ c.1 * d ^ c.2

theorem glBlock_horner (a d v start n : Nat) :
    placeGL (glIndices v start n) (glMonomial a d) =
    a ^ v * d ^ start * f5Series (placeBaseGL * d) n := by
  induction n generalizing start with
  | zero => simp [glIndices, List.range', placeGL, f5Series]
  | succ n ih =>
    rw [show glIndices v start (n + 1) = (v, start) :: glIndices v (start + 1) n by
      simp [glIndices, List.range'_succ]]
    simp only [placeGL, ih, glMonomial, f5Series, pow_succ]
    ring

def glBandHorner (a d : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => a ^ v * f5Series (placeBaseGL * d) (7 - v) + placeBaseGL ^ (7 - v) * glBandHorner a d vs

theorem glBand_horner (a d : Nat) (vs : List Nat) :
    placeGL (glBands vs) (glMonomial a d) = glBandHorner a d vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [glBands, List.flatMap_cons] at ih ⊢
    rw [placeGL_cat, glBlock_horner, ih]
    simp only [glIndices, List.length_map, List.length_range', glBandHorner, pow_zero, mul_one]

def pairADListGL (caps : List Nat) (weight : Nat) (e : List Nat) (mask : Nat) : Nat × Nat :=
  (shapeMissList caps weight e mask 4,
   (List.range 4).foldl (fun acc j => acc + (1 <<< (3 - j)) * shapeMissList caps weight e mask j) 0)

def fastTermListGL (caps : List Nat) (weight : Nat) (mask : Nat) (e : List Nat) : Nat :=
  let ad := pairADListGL caps weight e mask
  glBandHorner ad.1 ad.2 [0, 1, 2, 3, 4, 5, 6]

def rangeBatchGL (caps : List Nat) (weight : Nat) (digs : Nat → List Nat) (mask start len : Nat) : Nat :=
  ((List.range' start len).map fun r => fastTermListGL caps weight mask (digs r)).sum

theorem rangeBatchGL_add (caps : List Nat) (weight : Nat) (digs : Nat → List Nat) (mask a b c : Nat) :
    rangeBatchGL caps weight digs mask a (b + c) =
      rangeBatchGL caps weight digs mask a b + rangeBatchGL caps weight digs mask (a + b) c := by
  unfold rangeBatchGL
  rw [← List.range'_append_1, List.map_append, List.sum_append]

theorem placeGL_injective {cs : List Cell} {f g : Cell → Nat}
    (hf : ∀ c ∈ cs, f c < placeBaseGL)
    (hg : ∀ c ∈ cs, g c < placeBaseGL)
    (h : placeGL cs f = placeGL cs g) : ∀ c ∈ cs, f c = g c := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hf0 := hf x (List.mem_cons_self ..)
    have hg0 := hg x (List.mem_cons_self ..)
    change f x + placeBaseGL * placeGL xs f = g x + placeBaseGL * placeGL xs g at h
    have hm := congrArg (fun n : Nat => n % placeBaseGL) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hm
    have hn : 0 < placeBaseGL := by decide
    have htl : placeGL xs f = placeGL xs g :=
      Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel (by rw [hm] at h; exact h))
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact hm
    · exact ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
        (fun a ha => hg a (List.mem_cons_of_mem x ha)) htl c ht

/-! ### Exact Model E Combined Inequality (`locGLHi` ≥ exact alternating sum) -/

/-- Exact signed Model E numerator for `(is0, v, o, u)` using `sVoTable` and `pCrossL4Arr`. -/
def locGLNum (is0 : Bool) (v o u : Nat) : Int :=
  ∑ mask ∈ Finset.range 16,
    let pop := (List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
    let sg : Int := if pop % 2 = 1 then -1 else 1
    sg * ((pCrossL4Arr.getD (mask * 19 + u) 0 : Int) * (sVoTable is0 mask v o : Int))

def locGLDen (is0 : Bool) (v o u : Nat) : Nat :=
  (if is0 then BGS_N0 else BGS_NGL) ^ (v + o + 1) * 15 ^ (o + u)

/-- Checked by `decide +kernel`: every cell `(v, o, u)` (`v + o ≤ 6, u ≤ 18`) satisfies
    `locGLNum / locGLDen ≤ f5LocalGLHi / unit`. -/
theorem locGLHi_cert_all :
    ([true, false] : List Bool).all (fun is0 =>
      schedGL.all (fun (v, o) =>
        (List.range 19).all (fun u =>
          decide (locGLNum is0 v o u * (unit : Int) ≤
            (f5LocalGLHi is0 v o u : Int) * (locGLDen is0 v o u : Int))))) = true := by
  decide +kernel

theorem locGLHi_spec (is0 : Bool) {v o u : Nat} (hm : v + o ≤ 6) (hu : u ≤ 18) :
    (locGLNum is0 v o u : ℚ) / (locGLDen is0 v o u : ℚ) ≤ interp (f5LocalGLHi is0 v o u) := by
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  have hmem : (v, o) ∈ schedGL := by
    interval_cases v <;> interval_cases o <;> first | omega | decide
  have h1 := List.all_eq_true.mp locGLHi_cert_all is0 (by cases is0 <;> simp)
  have h2 := List.all_eq_true.mp h1 (v, o) hmem
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  have hden : (0 : ℚ) < (locGLDen is0 v o u : ℚ) := by
    unfold locGLDen; cases is0 <;> positivity
  unfold interp
  rw [div_le_div_iff₀ hden unit_pos]
  exact_mod_cast h3

end ShrincsGolfCandidate.F5_2871.OccLocal
