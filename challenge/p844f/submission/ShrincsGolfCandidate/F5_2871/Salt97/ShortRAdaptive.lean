import ShrincsGolfCandidate.F5_2871.Salt97.ShortR
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
-- Ported verbatim (namespace only) from 0dd17b80 `Bgs4/Security/WaveD/ShortRAdaptive.lean` for SALT97.

/-!
# Wave D: the ADAPTIVE counter-mode hit bound (`ShortRAdaptive.lean`)

`ShortR.adaptive_counterexample` shows that the per-query `1/|G|` bound of `ShortR.iid_hit_prob_le`
fails for adversaries that choose their next `H_msg(·, msg)` query after seeing earlier answers on the
same message. This file proves the matching adaptive UPPER bound, for any finite additive group `G`,
any step `d` (`R_i = R₀ + i•d`, counter mode is `d = 1` in `ZMod |G|`) and any trial cap `T`:

* the adversary is an arbitrary adaptive decision tree `t : DTree G` over the acceptance bits
  `A : G → Bool` (`A x` = "`H_msg(x, msg)` decodes to a good digest"), with `A` IID `Bernoulli(p)`;
* `qset t A` is the set of DISTINCT points it queries (repeats are free);
* `R₀` is uniform on `G`, independent of `A` and of the tree.

**`adaptive_hit_le_expected`**: `E_A[#{R₀ : firstAccepted A R₀ ∈ qset t A}] ≤ (2 − p)·E_A[|qset t A|]`.

**`adaptive_hit_prob_le`**: `Pr_{A,R₀}[firstAccepted A R₀ ∈ qset t A] ≤ 2·Q/|G|` when every path
queries at most `Q` distinct points.

Proof (no conditioning machinery; everything is a finite sum over `A : G → Bool`):

1. `hits_le_pointwise` (deterministic): an `R₀` whose output `r` lies in the queried set `S` is either
   in `S` itself (at most `|S|` of them) or is `r − j•d` for an accepted `r ∈ S` and a `j ≥ 1` such that
   `r − j•d ∉ S` and `r − d, …, r − j•d` are all rejected (`Uset`).
2. `leaf_bound` (fixed `S`, product weight `w` that is `Bernoulli(p)` off `S`, ARBITRARY on `S`):
   `E_w[hits_S] ≤ E_w[|S| + (1−p)/p·|S ∩ A|]`. Each `j ∈ Uset` costs `(1−p)^{|W_j \ S|}`
   (`sum_mu_window_le`, a product-weight computation) and `j ↦ |W_j \ S|` is strictly increasing on the
   relevant `j` (`card_window_strictMonoOn`), so the sum is at most `Σ_{m≥1} (1−p)^m = (1−p)/p`.
3. `tree_bound` (induction on the tree, the optional-stopping step): querying a FRESH point `x` splits
   the weight into `w|x=true + w|x=false` (`mu_split`) and raises the potential
   `|S| + (1−p)/p·|S ∩ A|` by `1 + (1−p)/p·[A x]`, whose `w`-mean is exactly `(2 − p)` times the mass
   (`sum_mu_ind`, because `w x` is still `Bernoulli(p)`). A repeated query changes nothing.

The adversary sees the whole 256-bit `H_msg` answer, not only `A x`: the remaining answer bits are
independent of `A` off `x` and of `R₀`, so such an adversary is a mixture of `DTree`s and the bound
holds by linearity. Interleaved queries to other messages / oracles are likewise independent mixtures.
-/

namespace ShrincsGolfCandidate.F5_2871.Salt97.ShortRAdaptive

set_option linter.unusedSectionVars false

open Finset
open ShrincsGolfCandidate.F5_2871.Salt97.ShortR (firstAccepted bern bern_nonneg bern_sum)

/-! ## Adaptive decision trees -/

/-- An adaptive adversary on one message: query a point, branch on its acceptance bit. -/
inductive DTree (G : Type*) where
  | leaf : DTree G
  | query (x : G) (k : Bool → DTree G) : DTree G

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The set of distinct points queried on the path that pattern `A` follows. -/
def qset : DTree G → (G → Bool) → Finset G
  | .leaf, _ => ∅
  | .query x k, A => insert x (qset (k (A x)) A)

/-! ## Product weights -/

/-- Product weight `∏ₓ w x (A x)`. -/
def mu (w : G → Bool → ℝ) (A : G → Bool) : ℝ := ∏ x, w x (A x)

/-- `Bernoulli(p)` weight of one bit. -/
def bw (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

/-- Restrict the weight at `x` to the bit `b`. -/
def restrictW (w : G → Bool → ℝ) (x : G) (b : Bool) : G → Bool → ℝ :=
  fun y c => if y = x then (if c = b then w y c else 0) else w y c

omit [AddCommGroup G] in
theorem bern_eq_mu (p : ℝ) (A : G → Bool) : bern p A = mu (fun _ => bw p) A := rfl

omit [AddCommGroup G] in
theorem mu_nonneg {w : G → Bool → ℝ} (hw : ∀ y b, 0 ≤ w y b) (A : G → Bool) : 0 ≤ mu w A :=
  prod_nonneg fun y _ => hw y (A y)

omit [AddCommGroup G] in
theorem restrictW_nonneg {w : G → Bool → ℝ} (hw : ∀ y b, 0 ≤ w y b) (x : G) (b : Bool) :
    ∀ y c, 0 ≤ restrictW w x b y c := by
  intro y c; unfold restrictW; split_ifs <;> first | exact hw y c | exact le_rfl

omit [AddCommGroup G] in
theorem mu_restrict_self (w : G → Bool → ℝ) {x : G} {A : G → Bool} {b : Bool} (h : A x = b) :
    mu (restrictW w x b) A = mu w A := by
  unfold mu
  refine prod_congr rfl fun y _ => ?_
  unfold restrictW
  by_cases hy : y = x
  · subst hy; simp [h]
  · simp [hy]

omit [AddCommGroup G] in
theorem mu_restrict_ne (w : G → Bool → ℝ) {x : G} {A : G → Bool} {b : Bool} (h : A x ≠ b) :
    mu (restrictW w x b) A = 0 :=
  prod_eq_zero (mem_univ x) (by simp [restrictW, h])

omit [AddCommGroup G] in
/-- Splitting the weight on the bit at `x`. -/
theorem mu_split (w : G → Bool → ℝ) (x : G) (A : G → Bool) :
    mu w A = mu (restrictW w x true) A + mu (restrictW w x false) A := by
  cases h : A x
  · rw [mu_restrict_ne w (by rw [h]; decide), mu_restrict_self w h, zero_add]
  · rw [mu_restrict_self w h, mu_restrict_ne w (by rw [h]; decide), add_zero]

omit [AddCommGroup G] in
/-- On the support of `w|x=b`, a function may be evaluated at `A x = b`. -/
theorem sum_restrict_congr (w : G → Bool → ℝ) (x : G) (b : Bool) {f g : (G → Bool) → ℝ}
    (hfg : ∀ A, A x = b → f A = g A) :
    ∑ A, mu (restrictW w x b) A * f A = ∑ A, mu (restrictW w x b) A * g A := by
  refine sum_congr rfl fun A _ => ?_
  by_cases h : A x = b
  · rw [hfg A h]
  · rw [mu_restrict_ne w h, zero_mul, zero_mul]

omit [AddCommGroup G] in
/-- Sum over patterns of a product weight times a product multiplier. -/
theorem sum_mu_mul (w c : G → Bool → ℝ) :
    ∑ A, mu w A * ∏ x, c x (A x) = ∏ x, ∑ b, w x b * c x b := by
  unfold mu
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun x b => w x b * c x b)).symm

omit [AddCommGroup G] in
theorem prod_ind_eq (A : G → Bool) (r : G) :
    ∏ x, (if x = r then (if A x then (1 : ℝ) else 0) else 1) = if A r then 1 else 0 := by
  rw [prod_ite_eq' univ r (fun x => if A x then (1 : ℝ) else 0), if_pos (mem_univ r)]

omit [AddCommGroup G] in
/-- `E_w[[A x]] = p·E_w[1]` when the bit at `x` is still `Bernoulli(p)`. -/
theorem sum_mu_ind {p : ℝ} {w : G → Bool → ℝ} {x : G} (hx : w x = bw p) :
    ∑ A, mu w A * (if A x then (1 : ℝ) else 0) = p * ∑ A, mu w A := by
  have h1 : ∑ A, mu w A * (if A x then (1 : ℝ) else 0) =
      ∏ y, ∑ b, w y b * (if y = x then (if b then (1 : ℝ) else 0) else 1) := by
    rw [← sum_mu_mul]; exact sum_congr rfl fun A _ => by rw [prod_ind_eq]
  have h2 : ∑ A, mu w A = ∏ y, ∑ b, w y b * (1 : ℝ) := by
    rw [← sum_mu_mul]; simp
  rw [h1, h2, ← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ _ (mem_univ x)]
  have hrest : ∏ y ∈ univ.erase x, ∑ b, w y b * (if y = x then (if b then (1 : ℝ) else 0) else 1) =
      ∏ y ∈ univ.erase x, ∑ b, w y b * (1 : ℝ) :=
    prod_congr rfl fun y hy => by simp only [if_neg (ne_of_mem_erase hy)]
  rw [hrest]
  simp only [hx, bw, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  ring

/-! ## Hits of the counter-mode signer -/

variable (d : G) (T : ℕ)

/-- The counter-mode offsets `i ↦ i • d`. -/
def off : ℕ → G := fun i => i • d

/-- Does `R₀` produce an honest output inside `S`? -/
def hitB (S : Finset G) (A : G → Bool) (R₀ : G) : Bool :=
  match firstAccepted (off d) T A R₀ with
  | some r => decide (r ∈ S)
  | none => false

/-- `#{R₀ : firstAccepted A R₀ ∈ S}`. -/
def hits (S : Finset G) (A : G → Bool) : ℕ := (univ.filter fun R₀ => hitB d T S A R₀ = true).card

/-- Backward window `{r − d, …, r − j•d}`. -/
def window (r : G) (j : ℕ) : Finset G := (Icc 1 j).image fun i => r - i • d

open Classical in
/-- Unqueried backward steps of an accepted `r` that still land on `r` (all rejected in between). -/
noncomputable def Uset (S : Finset G) (A : G → Bool) (r : G) : Finset ℕ :=
  (Ico 1 T).filter fun j => r - j • d ∉ S ∧ ∀ i ∈ Icc 1 j, A (r - i • d) = false

omit [Fintype G] [DecidableEq G] in
theorem firstAccepted_spec {A : G → Bool} {R₀ r : G}
    (h : firstAccepted (off d) T A R₀ = some r) :
    ∃ i, i < T ∧ A (R₀ + i • d) = true ∧ (∀ j < i, A (R₀ + j • d) = false) ∧ r = R₀ + i • d := by
  unfold firstAccepted at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.find?_range_eq_some] at hi
  obtain ⟨hA, hmem, hlt⟩ := hi
  refine ⟨i, List.mem_range.mp hmem, hA, fun j hj => ?_, rfl⟩
  have := hlt j hj
  simpa [off] using this

/-- **Pointwise decomposition**: `hits_S ≤ |S| + Σ_{r ∈ S, A r} |Uset r|`. -/
theorem hits_le_pointwise (S : Finset G) (A : G → Bool) :
    (hits d T S A : ℝ) ≤ S.card + ∑ r ∈ S, (if A r then ((Uset d T S A r).card : ℝ) else 0) := by
  have hsub : univ.filter (fun R₀ => hitB d T S A R₀ = true) ⊆
      S ∪ (S.filter fun r => A r = true).biUnion fun r => (Uset d T S A r).image fun j => r - j • d := by
    intro R₀ hR
    simp only [mem_filter, mem_univ, true_and] at hR
    by_cases hS : R₀ ∈ S
    · exact mem_union_left _ hS
    refine mem_union_right _ ?_
    unfold hitB at hR
    split at hR
    next r hfa =>
      have hrS : r ∈ S := of_decide_eq_true hR
      obtain ⟨i, hiT, hAi, hprev, rfl⟩ := firstAccepted_spec d T hfa
      have hi0 : i ≠ 0 := by rintro rfl; simp at hrS; exact hS hrS
      rw [mem_biUnion]
      refine ⟨R₀ + i • d, mem_filter.mpr ⟨hrS, hAi⟩, mem_image.mpr ⟨i, ?_, add_sub_cancel_right _ _⟩⟩
      simp only [Uset, mem_filter, mem_Ico]
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hi0, hiT⟩, by rw [add_sub_cancel_right]; exact hS, ?_⟩
      intro i' hi'
      rw [mem_Icc] at hi'
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi'.2
      have : R₀ + (i' + k) • d - i' • d = R₀ + k • d := by rw [add_nsmul]; abel
      rw [this]
      exact hprev k (by omega)
    next => exact absurd hR (by decide)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hb := card_biUnion_le (s := S.filter fun r => A r = true)
    (t := fun r => (Uset d T S A r).image fun j => r - j • d)
  have hsum : ∑ r ∈ S.filter (fun r => A r = true), ((Uset d T S A r).image fun j => r - j • d).card ≤
      ∑ r ∈ S.filter (fun r => A r = true), (Uset d T S A r).card :=
    sum_le_sum fun r _ => card_image_le
  have hnat : hits d T S A ≤ S.card + ∑ r ∈ S.filter (fun r => A r = true), (Uset d T S A r).card := by
    unfold hits; omega
  rw [sum_filter] at hnat
  have := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at this
  refine this.trans (le_of_eq ?_)
  congr 1

/-! ## The geometric window bound -/

omit [Fintype G] in
theorem window_mono (r : G) {j j' : ℕ} (h : j ≤ j') : window d r j ⊆ window d r j' :=
  image_subset_image (Icc_subset_Icc le_rfl h)

/-- `j ↦ |window j \ S|` is strictly increasing on the steps that are unqueried and do not wrap. -/
theorem card_window_strictMonoOn (S : Finset G) (r : G) :
    StrictMonoOn (fun j => (window d r j \ S).card)
      ↑((Ico 1 T).filter fun j => r - j • d ∉ S ∧ r ∉ window d r j) := by
  intro j hj j' hj' hlt
  simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hj hj'
  apply card_lt_card
  rw [ssubset_iff_of_subset (sdiff_subset_sdiff (window_mono d r hlt.le) le_rfl)]
  refine ⟨r - j' • d, mem_sdiff.mpr ⟨mem_image.mpr ⟨j', mem_Icc.mpr ⟨hj'.1.1, le_rfl⟩, rfl⟩, hj'.2.1⟩, ?_⟩
  intro hmem
  obtain ⟨i, hi, hieq⟩ := mem_image.mp (mem_sdiff.mp hmem).1
  rw [mem_Icc] at hi
  apply hj'.2.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_lt hi.2 hlt)
  refine mem_image.mpr ⟨k + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h1 : j' • d = i • d + (k + 1) • d := by rw [← add_nsmul, hk]; congr 1
  have h2 : i • d = j' • d := sub_right_injective hieq
  rw [h2] at h1
  have h3 : (k + 1) • d = 0 := by
    have := congrArg (fun z => z - j' • d) h1
    simp only [sub_self, add_sub_cancel_left] at this
    exact this.symm
  rw [h3, sub_zero]

/-- The per-step weight: `E_w[[A r]·[W_j all rejected]] ≤ [r ∉ W_j]·(1−p)^{|W_j \ S|}·E_w[[A r]]`. -/
theorem sum_mu_window_le {p : ℝ} {S : Finset G} {w : G → Bool → ℝ}
    (hw : ∀ y b, 0 ≤ w y b) (hbern : ∀ y ∉ S, w y = bw p) (r : G) (W : Finset G) :
    ∑ A, mu w A * ((if A r then (1 : ℝ) else 0) * (if ∀ y ∈ W, A y = false then 1 else 0)) ≤
      (if r ∈ W then 0 else (1 - p) ^ (W \ S).card) * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) := by
  set c : G → Bool → ℝ := fun x b =>
    (if x = r then (if b then 1 else 0) else 1) * (if x ∈ W then (if b then 0 else 1) else 1) with hc
  set e : G → Bool → ℝ := fun x b => if x = r then (if b then 1 else 0) else 1 with he
  have hL : ∑ A, mu w A * ((if A r then (1 : ℝ) else 0) * (if ∀ y ∈ W, A y = false then 1 else 0)) =
      ∏ x, ∑ b, w x b * c x b := by
    rw [← sum_mu_mul]
    refine sum_congr rfl fun A _ => ?_
    congr 1
    simp only [hc, prod_mul_distrib]
    rw [prod_ind_eq, prod_ite_mem univ W (fun x => if A x then (0 : ℝ) else 1), univ_inter]
    congr 1
    rw [show (∏ i ∈ W, if A i = true then (0 : ℝ) else 1) = ∏ i ∈ W, if A i = false then (1 : ℝ) else 0
      from prod_congr rfl fun y _ => by cases A y <;> simp, prod_boole]
    by_cases h : (∀ y ∈ W, A y = false) <;> simp [h]
  have hR : ∑ A, mu w A * (if A r then (1 : ℝ) else 0) = ∏ x, ∑ b, w x b * e x b := by
    rw [← sum_mu_mul]
    exact sum_congr rfl fun A _ => by rw [he, prod_ind_eq]
  rw [hL, hR]
  by_cases hrW : r ∈ W
  · rw [if_pos hrW, zero_mul]
    refine le_of_eq (prod_eq_zero (mem_univ r) ?_)
    simp [hc, hrW]
  rw [if_neg hrW]
  have hq : ((1 - p) ^ (W \ S).card : ℝ) = ∏ x, (if x ∈ W \ S then (1 - p) else 1) := by
    rw [prod_ite_mem univ (W \ S), univ_inter, prod_const]
  rw [hq, mul_comm, ← prod_mul_distrib]
  refine prod_le_prod (fun x _ => ?_) (fun x _ => ?_)
  · simp only [hc, Fintype.sum_bool]
    have := hw x true; have := hw x false
    split_ifs <;> simp <;> positivity
  · have ht := hw x true; have hf := hw x false
    simp only [hc, he, Fintype.sum_bool]
    by_cases hxr : x = r
    · subst hxr; simp [hrW]
    by_cases hxW : x ∈ W
    · by_cases hxS : x ∈ S
      · simp [hxr, hxW, hxS]; linarith
      · have hb := hbern x hxS
        simp [hxr, hxW, hxS, hb, bw]
    · simp [hxr, hxW]

/-- Geometric bound: `Σ_j [r−j•d ∉ S]·[r ∉ W_j]·(1−p)^{|W_j \ S|} ≤ (1−p)/p`. -/
theorem sum_window_geom_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (S : Finset G) (r : G) :
    ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
        (if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card) ≤ (1 - p) / p := by
  set J := (Ico 1 T).filter fun j => r - j • d ∉ S ∧ r ∉ window d r j
  set m : ℕ → ℕ := fun j => (window d r j \ S).card
  have hrw : ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
      (if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card) = ∑ j ∈ J, (1 - p) ^ m j := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : r - j • d ∈ S <;> by_cases h2 : r ∈ window d r j <;> simp [h1, h2, m]
  rw [hrw]
  have hinj : Set.InjOn m ↑J := (card_window_strictMonoOn d T S r).injOn
  rw [← sum_image (f := fun k => (1 - p) ^ k) (fun a ha b hb h => hinj ha hb h)]
  have hsub : J.image m ⊆ Ico 1 (Fintype.card G + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    simp only [J, mem_filter, mem_Ico] at hj
    rw [mem_Ico]
    refine ⟨card_pos.mpr ⟨r - j • d, mem_sdiff.mpr ⟨mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj.1.1, le_rfl⟩, rfl⟩,
      hj.2.1⟩⟩, Nat.lt_succ_of_le (card_le_univ _)⟩
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  calc ∑ k ∈ J.image m, (1 - p) ^ k ≤ ∑ k ∈ Ico 1 (Fintype.card G + 1), (1 - p) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hq0 k
    _ ≤ (1 - p) ^ 1 / (1 - (1 - p)) := geom_sum_Ico_le_of_lt_one hq0 hq1
    _ = (1 - p) / p := by rw [pow_one, sub_sub_cancel]

/-! ## Fixed queried set: the leaf bound -/

/-- Potential `|S| + (1−p)/p·|S ∩ A|`. -/
noncomputable def pot (p : ℝ) (S : Finset G) (A : G → Bool) : ℝ :=
  S.card + (1 - p) / p * ((S.filter fun x => A x = true).card : ℝ)

/-- **Leaf bound**: for a FIXED set `S` and a product weight that is `Bernoulli(p)` off `S`
    (arbitrary on `S`), `E_w[hits_S] ≤ E_w[|S| + (1−p)/p·|S ∩ A|]`. -/
theorem leaf_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (S : Finset G) (w : G → Bool → ℝ)
    (hw : ∀ y b, 0 ≤ w y b) (hbern : ∀ y ∉ S, w y = bw p) :
    ∑ A, mu w A * (hits d T S A : ℝ) ≤ ∑ A, mu w A * pot p S A := by
  set κ := (1 - p) / p
  -- per accepted queried point, the expected unqueried run is at most `κ`
  have hU : ∀ r, ∑ A, mu w A * (if A r then ((Uset d T S A r).card : ℝ) else 0) ≤
      κ * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) := by
    intro r
    have hexp : ∀ A, mu w A * (if A r then ((Uset d T S A r).card : ℝ) else 0) =
        ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          (mu w A * ((if A r then (1 : ℝ) else 0) *
            (if ∀ y ∈ window d r j, A y = false then 1 else 0))) := by
      intro A
      rw [Uset, card_filter]
      push_cast
      rw [mul_ite, mul_zero, mul_sum]
      split_ifs with hAr
      · refine sum_congr rfl fun j _ => ?_
        have hiff : (∀ y ∈ window d r j, A y = false) ↔ ∀ i ∈ Icc 1 j, A (r - i • d) = false := by
          unfold window
          constructor
          · intro h i hi; exact h _ (mem_image.mpr ⟨i, hi, rfl⟩)
          · intro h y hy; obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact h i hi
        by_cases h1 : r - j • d ∈ S <;> by_cases h2 : ∀ i ∈ Icc 1 j, A (r - i • d) = false <;>
          simp [h1, hiff]
      · simp
    simp_rw [hexp]
    rw [sum_comm]
    calc ∑ j ∈ Ico 1 T, ∑ A, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          (mu w A * ((if A r then (1 : ℝ) else 0) * (if ∀ y ∈ window d r j, A y = false then 1 else 0)))
        = ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          ∑ A, mu w A * ((if A r then (1 : ℝ) else 0) *
            (if ∀ y ∈ window d r j, A y = false then 1 else 0)) := by
          simp_rw [← mul_sum]
      _ ≤ ∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          ((if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card) *
            ∑ A, mu w A * (if A r then (1 : ℝ) else 0)) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (sum_mu_window_le hw hbern r _) (by split_ifs <;> norm_num)
      _ = (∑ j ∈ Ico 1 T, (if r - j • d ∉ S then (1 : ℝ) else 0) *
          (if r ∈ window d r j then 0 else (1 - p) ^ (window d r j \ S).card)) *
            ∑ A, mu w A * (if A r then (1 : ℝ) else 0) := by
          rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      _ ≤ κ * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_right (sum_window_geom_le d T hp0 hp1 S r)
            (sum_nonneg fun A _ => mul_nonneg (mu_nonneg hw A) (by split_ifs <;> norm_num))
  calc ∑ A, mu w A * (hits d T S A : ℝ)
      ≤ ∑ A, mu w A * (S.card + ∑ r ∈ S, (if A r then ((Uset d T S A r).card : ℝ) else 0)) :=
        sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hits_le_pointwise d T S A) (mu_nonneg hw A)
    _ = ∑ A, mu w A * S.card + ∑ r ∈ S, ∑ A, mu w A * (if A r then ((Uset d T S A r).card : ℝ) else 0) := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]; rw [sum_comm (s := univ)]
    _ ≤ ∑ A, mu w A * S.card + ∑ r ∈ S, κ * ∑ A, mu w A * (if A r then (1 : ℝ) else 0) :=
        add_le_add le_rfl (sum_le_sum fun r _ => hU r)
    _ = ∑ A, mu w A * pot p S A := by
        have hA : ∀ A, mu w A * pot p S A =
            mu w A * S.card + κ * ∑ r ∈ S, mu w A * (if A r then (1 : ℝ) else 0) := by
          intro A
          unfold pot
          rw [card_filter]
          push_cast
          rw [← mul_sum]
          ring
        rw [sum_congr rfl fun A _ => hA A, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (s := S)]

/-! ## Adaptive trees: optional stopping by induction -/

omit [AddCommGroup G] in
theorem qset_query_union (S₀ : Finset G) (x : G) (k : Bool → DTree G) (A : G → Bool) :
    S₀ ∪ qset (.query x k) A = insert x S₀ ∪ qset (k (A x)) A := by
  simp only [qset, union_insert, insert_union]

/-- **Tree bound** (generalized over the already-queried set `S₀` and a weight that is
    `Bernoulli(p)` off `S₀`): `E_w[hits] ≤ E_w[pot S₀ + (2 − p)·(#new distinct queries)]`. -/
theorem tree_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : DTree G) :
    ∀ (S₀ : Finset G) (w : G → Bool → ℝ), (∀ y b, 0 ≤ w y b) → (∀ y ∉ S₀, w y = bw p) →
      ∑ A, mu w A * (hits d T (S₀ ∪ qset t A) A : ℝ) ≤
        ∑ A, mu w A * (pot p S₀ A + (2 - p) * (((S₀ ∪ qset t A).card : ℝ) - S₀.card)) := by
  induction t with
  | leaf =>
    intro S₀ w hw hbern
    simp only [qset, union_empty, sub_self, mul_zero, add_zero]
    exact leaf_bound d T hp0 hp1 S₀ w hw hbern
  | query x k ih =>
    intro S₀ w hw hbern
    set S₁ := insert x S₀
    have hb : ∀ b : Bool, ∀ y ∉ S₁, restrictW w x b y = bw p := by
      intro b y hy
      have hyx : y ≠ x := fun h => hy (h ▸ mem_insert_self x S₀)
      have hyS : y ∉ S₀ := fun h => hy (mem_insert_of_mem h)
      funext c; simp [restrictW, hyx, hbern y hyS]
    have hIH : ∀ b : Bool,
        ∑ A, mu (restrictW w x b) A * (hits d T (S₀ ∪ qset (.query x k) A) A : ℝ) ≤
          ∑ A, mu (restrictW w x b) A * (pot p S₁ A + (2 - p) *
            (((S₀ ∪ qset (.query x k) A).card : ℝ) - S₁.card)) := by
      intro b
      have e1 := sum_restrict_congr w x b
        (f := fun A => (hits d T (S₀ ∪ qset (.query x k) A) A : ℝ))
        (g := fun A => (hits d T (S₁ ∪ qset (k b) A) A : ℝ))
        (fun A hA => by simp only [qset_query_union, hA, S₁])
      have e2 := sum_restrict_congr w x b
        (f := fun A => pot p S₁ A + (2 - p) * (((S₀ ∪ qset (.query x k) A).card : ℝ) - S₁.card))
        (g := fun A => pot p S₁ A + (2 - p) * (((S₁ ∪ qset (k b) A).card : ℝ) - S₁.card))
        (fun A hA => by simp only [qset_query_union, hA, S₁])
      rw [e1, e2]
      exact ih b S₁ (restrictW w x b) (restrictW_nonneg hw x b) (hb b)
    have hsplit : ∀ f : (G → Bool) → ℝ, ∑ A, mu w A * f A =
        ∑ A, mu (restrictW w x true) A * f A + ∑ A, mu (restrictW w x false) A * f A := by
      intro f; rw [← sum_add_distrib]; exact sum_congr rfl fun A _ => by rw [mu_split w x A, add_mul]
    -- the potential step: `E_w[pot S₁ − pot S₀] ≤ (2 − p)·E_w[|S₁| − |S₀|]`
    have hstep : ∑ A, mu w A * (pot p S₁ A - pot p S₀ A) ≤
        ∑ A, mu w A * ((2 - p) * ((S₁.card : ℝ) - S₀.card)) := by
      by_cases hx : x ∈ S₀
      · have : S₁ = S₀ := insert_eq_of_mem hx
        simp [this]
      · have hcard : (S₁.card : ℝ) - S₀.card = 1 := by
          rw [card_insert_of_notMem hx]; push_cast; ring
        have hpot : ∀ A, pot p S₁ A - pot p S₀ A = 1 + (1 - p) / p * (if A x then 1 else 0) := by
          intro A
          unfold pot
          rw [filter_insert, card_insert_of_notMem hx]
          by_cases hAx : A x = true
          · rw [if_pos hAx, card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
            simp [hAx]; ring
          · rw [if_neg hAx]; simp [hAx]
        simp_rw [hpot, hcard, mul_add, sum_add_distrib, mul_left_comm _ ((1 - p) / p), ← mul_sum,
          sum_mu_ind (hbern x hx)]
        apply le_of_eq
        have e3 : (1 - p) / p * (p * ∑ A, mu w A) = (1 - p) * ∑ A, mu w A := by
          rw [← mul_assoc, div_mul_cancel₀ _ hp0.ne']
        simp only [mul_one]
        rw [e3, ← sum_mul]
        ring
    calc ∑ A, mu w A * (hits d T (S₀ ∪ qset (.query x k) A) A : ℝ)
        = ∑ b : Bool, ∑ A, mu (restrictW w x b) A * (hits d T (S₀ ∪ qset (.query x k) A) A : ℝ) := by
          rw [hsplit, Fintype.sum_bool]
      _ ≤ ∑ b : Bool, ∑ A, mu (restrictW w x b) A * (pot p S₁ A + (2 - p) *
            (((S₀ ∪ qset (.query x k) A).card : ℝ) - S₁.card)) := sum_le_sum fun b _ => hIH b
      _ = ∑ A, mu w A * (pot p S₁ A + (2 - p) * (((S₀ ∪ qset (.query x k) A).card : ℝ) - S₁.card)) := by
          rw [hsplit, Fintype.sum_bool]
      _ = ∑ A, mu w A * (pot p S₀ A + (2 - p) * (((S₀ ∪ qset (.query x k) A).card : ℝ) - S₀.card)) +
            (∑ A, mu w A * (pot p S₁ A - pot p S₀ A) -
              ∑ A, mu w A * ((2 - p) * ((S₁.card : ℝ) - S₀.card))) := by
          rw [← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun A _ => by ring
      _ ≤ _ := by linarith

/-! ## Main theorems -/

/-- **Adaptive expected-hit bound**: `E_A[#{R₀ : out ∈ qset t A}] ≤ (2 − p)·E_A[|qset t A|]`. -/
theorem adaptive_hit_le_expected {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : DTree G) :
    ∑ A, bern p A * (hits d T (qset t A) A : ℝ) ≤ (2 - p) * ∑ A, bern p A * ((qset t A).card : ℝ) := by
  have h := tree_bound d T hp0 hp1 t ∅ (fun _ => bw p)
    (fun _ b => by cases b <;> simp [bw] <;> linarith) (fun _ _ => rfl)
  simp only [empty_union, pot, card_empty, filter_empty, Nat.cast_zero, mul_zero, add_zero, sub_zero,
    zero_add] at h
  simp_rw [bern_eq_mu]
  rw [mul_sum]
  refine h.trans (le_of_eq (sum_congr rfl fun A _ => by ring))

/-- **Adaptive hit probability**: if every path queries at most `Q` distinct points,
    `Pr_{A, R₀}[firstAccepted A R₀ ∈ qset t A] ≤ 2·Q/|G|`. -/
theorem adaptive_hit_prob_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : DTree G) (Q : ℕ)
    (hQ : ∀ A, (qset t A).card ≤ Q) :
    ∑ A, bern p A * ((hits d T (qset t A) A : ℝ) / Fintype.card G) ≤ 2 * Q / Fintype.card G := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hE : ∑ A, bern p A * ((qset t A).card : ℝ) ≤ Q := by
    calc ∑ A, bern p A * ((qset t A).card : ℝ) ≤ ∑ A, bern p A * (Q : ℝ) :=
          sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hQ A)
            (bern_nonneg hp0.le hp1 A)
      _ = Q := by rw [← sum_mul, bern_sum, one_mul]
  have hmain := adaptive_hit_le_expected d T hp0 hp1 t
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hle : ∑ A, bern p A * (hits d T (qset t A) A : ℝ) ≤ 2 * Q := by
    calc _ ≤ (2 - p) * ∑ A, bern p A * ((qset t A).card : ℝ) := hmain
      _ ≤ (2 - p) * Q := mul_le_mul_of_nonneg_left hE (by linarith)
      _ ≤ 2 * Q := by nlinarith
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hG.le)

/-- **Non-uniform `R₀`** (e.g. `R₀` reduced from a hash with a `w2 % 151` FRAC digit): if the law `ν`
    of `R₀` has point mass at most `m` everywhere, `Pr[hit] ≤ m·(2 − p)·E|qset| ≤ 2·m·Q`. -/
theorem adaptive_hit_prob_le_mass {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : DTree G) (Q : ℕ)
    (hQ : ∀ A, (qset t A).card ≤ Q) (ν : G → ℝ) {m : ℝ} (hν0 : ∀ R₀, 0 ≤ ν R₀) (hνm : ∀ R₀, ν R₀ ≤ m) :
    ∑ A, bern p A * ∑ R₀, ν R₀ * (if hitB d T (qset t A) A R₀ = true then 1 else 0) ≤ 2 * m * Q := by
  have hm : 0 ≤ m := (hν0 0).trans (hνm 0)
  have hpt : ∀ A, ∑ R₀, ν R₀ * (if hitB d T (qset t A) A R₀ = true then (1 : ℝ) else 0) ≤
      m * (hits d T (qset t A) A : ℝ) := by
    intro A
    unfold hits
    rw [card_filter]; push_cast
    rw [mul_sum]
    exact sum_le_sum fun R₀ _ => mul_le_mul_of_nonneg_right (hνm R₀) (by split_ifs <;> norm_num)
  have hE : ∑ A, bern p A * ((qset t A).card : ℝ) ≤ Q := by
    calc ∑ A, bern p A * ((qset t A).card : ℝ) ≤ ∑ A, bern p A * (Q : ℝ) :=
          sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hQ A)
            (bern_nonneg hp0.le hp1 A)
      _ = Q := by rw [← sum_mul, bern_sum, one_mul]
  have hmain := adaptive_hit_le_expected d T hp0 hp1 t
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  calc ∑ A, bern p A * ∑ R₀, ν R₀ * (if hitB d T (qset t A) A R₀ = true then 1 else 0)
      ≤ ∑ A, bern p A * (m * (hits d T (qset t A) A : ℝ)) :=
        sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hpt A) (bern_nonneg hp0.le hp1 A)
    _ = m * ∑ A, bern p A * (hits d T (qset t A) A : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun A _ => by ring
    _ ≤ m * ((2 - p) * Q) :=
        mul_le_mul_of_nonneg_left (hmain.trans (mul_le_mul_of_nonneg_left hE (by linarith))) hm
    _ ≤ 2 * m * Q := by nlinarith [mul_nonneg hm hQ0]

end ShrincsGolfCandidate.F5_2871.Salt97.ShortRAdaptive
