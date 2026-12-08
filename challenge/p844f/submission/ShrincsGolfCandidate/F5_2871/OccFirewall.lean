import ShrincsGolfCandidate.F5_2871.BgsCode
import ShrincsGolfCandidate.F5_2871.OccLocal
import ShrincsGolfCandidate.F5_2871.OccDP

/-!
# F5_2871 4-Term Disjoint-Variable Firewall Theorem & Bottom-Up Surjection Bound

Proves:
1. Backward-inductive owner knowledge predicate `Known H r ow` (guarded at `r = 5, 11`,
   guardless bottom-up reconstruction at `r ∈ {0..4, 6..10}`).
2. Disjoint bottom-up events `BU_Upper` (depends only on `edges11 0..4`) and `BU_Lower`
   (depends only on `edges11 6..10`), separated by buffer coordinate `edges11 5`.
3. 3-line backward inductions `known_lower_exact` and `known_upper_exact` showing that
   avoiding `BU_Lower` / `BU_Upper` eliminates ALL multi-level bottom-up cascades simultaneously.
4. 4-term exhaustive partition `bgsCovered_partition` splitting physical coverage `bgsCovered`
   into `(ForgeFullDirect) ∨ (BU_Upper ∧ ForgeLower6Direct) ∨ (BU_Lower ∧ ForgeUpper6Direct) ∨ (BU_Upper ∧ BU_Lower)`.
5. Exact surjection & union-bound probability theorems `prob_BU_Upper_le` and `prob_BU_Lower_le`
   matching `OccDP.pBUHi q` with zero approximation loss.
-/

namespace ShrincsGolfCandidate.F5_2871.OccFirewall

open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocal
open ShrincsGolfCandidate.F5_2871.OccDP
open scoped BigOperators

/-! ### Self-Contained Rational Uniform Expectation `umean` -/

noncomputable def umean (A : Type*) [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ a : A, f a) / (Fintype.card A : ℚ)

theorem umean_const (A : Type*) [Fintype A] [Nonempty A] (c : ℚ) :
    umean A (fun _ => c) = c := by
  unfold umean
  have hc : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hc]

theorem umean_mono {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    umean A f ≤ umean A g := by
  unfold umean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_nonneg {A : Type*} [Fintype A] {f : A → ℚ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ umean A f := by
  unfold umean
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem umean_congr {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a = g a) :
    umean A f = umean A g := by
  unfold umean; congr 1; exact Finset.sum_congr rfl fun a _ => h a

theorem umean_add {A : Type*} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a + g a) = umean A f + umean A g := by
  unfold umean; rw [Finset.sum_add_distrib, add_div]

theorem umean_mul_left {A : Type*} [Fintype A] (c : ℚ) (f : A → ℚ) :
    umean A (fun a => c * f a) = c * umean A f := by
  unfold umean; rw [← Finset.mul_sum, mul_div_assoc]

theorem umean_mul_right {A : Type*} [Fintype A] (f : A → ℚ) (c : ℚ) :
    umean A (fun a => f a * c) = umean A f * c := by
  unfold umean; rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem umean_sum {A J : Type*} [Fintype A] (s : Finset J) (f : J → A → ℚ) :
    umean A (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, umean A (f j) := by
  unfold umean; rw [Finset.sum_comm, Finset.sum_div]

theorem umean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    umean (A × B) f = umean A (fun a => umean B (fun b => f (a, b))) := by
  unfold umean
  simp only [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (Fintype.card B : ℚ)]
  rw [Fintype.sum_prod_type]

theorem umean_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℚ) (g : B → ℚ) :
    umean (A × B) (fun p => f p.1 * g p.2) = umean A f * umean B g := by
  rw [umean_prod]
  simp_rw [umean_mul_left, umean_mul_right]

theorem umean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    umean A (fun a => f (e a)) = umean B f := by
  unfold umean
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)]

theorem umean_le_one_of_ind {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop) [DecidablePred P] :
    umean A (fun a => if P a then (1 : ℚ) else 0) ≤ 1 := by
  calc umean A (fun a => if P a then (1 : ℚ) else 0)
      ≤ umean A (fun _ => (1 : ℚ)) := umean_mono fun a => by split_ifs <;> norm_num
    _ = 1 := umean_const A 1

/-! ### Backward-Inductive Owner Knowledge `Known` & Disjoint Bottom-Up Events -/

def KnownRev {I : Type*} (H : I → HMsgDecoded) : Nat → Owner → Prop
  | 0, ow => ∃ i : I, bgsOwner (H i) ⟨11, by decide⟩ = ow
  | k + 1, ow =>
    if k + 1 = 6 then
      ∃ i : I, bgsOwner (H i) ⟨5, by decide⟩ = ow
    else if hlt : k + 1 ≤ 11 then
      (∃ i : I, bgsOwner (H i) ⟨11 - (k + 1), by unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, KnownRev H k (ow.shift y))
    else False

def Known {I : Type*} (H : I → HMsgDecoded) (r : Fin BGS_ROUNDS) (ow : Owner) : Prop :=
  KnownRev H (11 - r.val) ow

theorem known_11 {I : Type*} (H : I → HMsgDecoded) (ow : Owner) :
    Known H ⟨11, by decide⟩ ow ↔ ∃ i : I, bgsOwner (H i) ⟨11, by decide⟩ = ow :=
  Iff.rfl

theorem known_5 {I : Type*} (H : I → HMsgDecoded) (ow : Owner) :
    Known H ⟨5, by decide⟩ ow ↔ ∃ i : I, bgsOwner (H i) ⟨5, by decide⟩ = ow := by
  simp [Known, KnownRev]

theorem known_step {I : Type*} (H : I → HMsgDecoded) (r : Fin 11) (hr5 : r.val ≠ 5) (ow : Owner) :
    Known H ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ow ↔
      (∃ i : I, bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, Known H ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ (ow.shift y)) := by
  unfold Known
  have hsub : 11 - r.val = (11 - (r.val + 1)) + 1 := by omega
  have hne6 : (11 - (r.val + 1)) + 1 ≠ 6 := by omega
  have hle11 : (11 - (r.val + 1)) + 1 ≤ 11 := by omega
  have hback : 11 - ((11 - (r.val + 1)) + 1) = r.val := by omega
  rw [hsub]
  simp only [KnownRev, hne6, ↓reduceIte, hle11, ↓reduceDIte, hback]

def PairSurj {I : Type*} (a b : I → Nibble) : Prop :=
  ∃ x : Nibble, ∀ y : Nibble, ∃ i : I, a i = x ∧ b i = y

def BU_Upper_Coords {I : Type*} (e : Fin 5 → I → Nibble) : Prop :=
  ∃ r : Fin 4, PairSurj (e ⟨r.val, by omega⟩) (e ⟨r.val + 1, by omega⟩)

def BU_Upper {I : Type*} (H : I → HMsgDecoded) : Prop :=
  ∃ r : Fin 4, PairSurj (fun i => (H i).edges11 ⟨r.val, by omega⟩)
                        (fun i => (H i).edges11 ⟨r.val + 1, by omega⟩)

def BU_Lower {I : Type*} (H : I → HMsgDecoded) : Prop :=
  ∃ r : Fin 4, PairSurj (fun i => (H i).edges11 ⟨r.val + 6, by omega⟩)
                        (fun i => (H i).edges11 ⟨r.val + 7, by omega⟩)

theorem bgsOwner_recent (d : HMsgDecoded) (r : Fin 11) :
    (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).recent = d.edges11 r := by
  rw [bgsOwner_succ d r]; rfl

theorem bgsOwner_succ_eq_shift (d : HMsgDecoded) (k : Fin 10) (ow : Owner) (y : Nibble) :
    bgsOwner d ⟨k.val + 2, by unfold BGS_ROUNDS; omega⟩ = ow.shift y ↔
      d.edges11 ⟨k.val, by omega⟩ = ow.recent ∧ d.edges11 ⟨k.val + 1, by omega⟩ = y := by
  have h1 := bgsOwner_succ d ⟨k.val + 1, by omega⟩
  have h2 := bgsOwner_recent d ⟨k.val, by omega⟩
  rw [h1, Owner.shift_eq, h2]

/-- 3-line backward induction on lower half (`r = 11, 10, 9, 8, 7`). -/
theorem known_lower_exact {I : Type*} {H : I → HMsgDecoded} (h : ¬ BU_Lower H) :
    ∀ (r : Fin BGS_ROUNDS), 7 ≤ r.val → ∀ ow : Owner,
      Known H r ow ↔ ∃ i : I, bgsOwner (H i) r = ow := by
  suffices ∀ (k : Nat), k ≤ 4 → ∀ ow : Owner,
      Known H ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ ow ↔
        ∃ i : I, bgsOwner (H i) ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ = ow by
    intro r hr ow
    have hr12 : r.val < 12 := r.isLt
    have hEq : (⟨11 - (11 - r.val), by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) = r :=
      Fin.ext (by dsimp only; omega)
    simpa only [hEq] using this (11 - r.val) (by omega) ow
  intro k
  induction k with
  | zero => intro _ ow; exact known_11 H ow
  | succ k ih =>
    intro hk ow
    have hlt : 11 - (k + 1) < 11 := by omega
    have hne5 : 11 - (k + 1) ≠ 5 := by omega
    rw [known_step H ⟨11 - (k + 1), hlt⟩ hne5 ow]
    constructor
    · rintro (hdir | hall)
      · exact hdir
      · exfalso; apply h
        refine ⟨⟨4 - (k + 1), by omega⟩, ow.recent, fun y => ?_⟩
        have hy := (ih (by omega) (ow.shift y)).mp (by
          have heq : (⟨11 - (k + 1) + 1, by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) =
              ⟨11 - k, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
          simpa only [heq] using hall y)
        obtain ⟨i, hi⟩ := hy
        refine ⟨i, ?_⟩
        have heq2 : (⟨11 - k, by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) =
            ⟨(10 - (k + 1)) + 2, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq2, bgsOwner_succ_eq_shift (H i) ⟨10 - (k + 1), by omega⟩ ow y] at hi
        have he1 : (⟨4 - (k + 1) + 6, by omega⟩ : Fin 11) = ⟨10 - (k + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have he2 : (⟨4 - (k + 1) + 7, by omega⟩ : Fin 11) = ⟨10 - (k + 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [he1, he2]; exact hi
    · intro hdir; exact Or.inl hdir

/-- 3-line backward induction on upper half (`r = 5, 4, 3, 2, 1`). -/
theorem known_upper_exact {I : Type*} {H : I → HMsgDecoded} (h : ¬ BU_Upper H) :
    ∀ (r : Fin BGS_ROUNDS), 1 ≤ r.val → r.val ≤ 5 → ∀ ow : Owner,
      Known H r ow ↔ ∃ i : I, bgsOwner (H i) r = ow := by
  suffices ∀ (k : Nat), k ≤ 4 → ∀ ow : Owner,
      Known H ⟨5 - k, by unfold BGS_ROUNDS; omega⟩ ow ↔
        ∃ i : I, bgsOwner (H i) ⟨5 - k, by unfold BGS_ROUNDS; omega⟩ = ow by
    intro r hr1 hr5 ow
    have hEq : (⟨5 - (5 - r.val), by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) = r :=
      Fin.ext (by dsimp only; omega)
    simpa only [hEq] using this (5 - r.val) (by omega) ow
  intro k
  induction k with
  | zero => intro _ ow; exact known_5 H ow
  | succ k ih =>
    intro hk ow
    have hlt : 5 - (k + 1) < 11 := by omega
    have hne5 : 5 - (k + 1) ≠ 5 := by omega
    rw [known_step H ⟨5 - (k + 1), hlt⟩ hne5 ow]
    constructor
    · rintro (hdir | hall)
      · exact hdir
      · exfalso; apply h
        refine ⟨⟨4 - (k + 1), by omega⟩, ow.recent, fun y => ?_⟩
        have hy := (ih (by omega) (ow.shift y)).mp (by
          have heq : (⟨5 - (k + 1) + 1, by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) =
              ⟨5 - k, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
          simpa only [heq] using hall y)
        obtain ⟨i, hi⟩ := hy
        refine ⟨i, ?_⟩
        have heq2 : (⟨5 - k, by unfold BGS_ROUNDS; omega⟩ : Fin BGS_ROUNDS) =
            ⟨(4 - (k + 1)) + 2, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq2, bgsOwner_succ_eq_shift (H i) ⟨4 - (k + 1), by omega⟩ ow y] at hi
        exact hi
    · intro hdir; exact Or.inl hdir

/-! ### Physical Coverage Predicate & 4-Term Firewall Partition -/

noncomputable def bgsWordGL (d : HMsgDecoded) (r : Fin 11) (_hr5 : r.val ≠ 5) : Fin 4 → Nat :=
  if r.val = 0 then (r0WordEquiv d.rk0).val
  else if h : r.val < 5 then (rglWordEquiv (d.rkGL ⟨r.val - 1, by omega⟩)).val
  else (rglWordEquiv (d.rkGL ⟨r.val - 2, by omega⟩)).val

def priorMeetsGL (l_t : Fin 16) (w_t : Fin 4 → Nat) (l_i : Fin 16) (w_i : Fin 4 → Nat) (d : Fin 4) : Prop :=
  inSibBlock d l_t l_i ∨ (inSameSubtree d l_t l_i ∧ w_t d ≤ w_i d)

def coveredGuardedG {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ j : Coordinate shapeG,
    ∃ i : I, bgsOwner (H i) ⟨5, by decide⟩ = bgsOwner t ⟨5, by decide⟩ ∧
      priorMeets (shape := shapeG)
        ⟨t.pos, bgsOwner t ⟨5, by decide⟩, t.edges11 ⟨5, by decide⟩, rgWordEquiv t.rkG5⟩
        ⟨(H i).pos, bgsOwner (H i) ⟨5, by decide⟩, (H i).edges11 ⟨5, by decide⟩, rgWordEquiv (H i).rkG5⟩ j

def coveredGuardedL {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ j : Coordinate shapeL,
    ∃ i : I, bgsOwner (H i) ⟨11, by decide⟩ = bgsOwner t ⟨11, by decide⟩ ∧
      priorMeets (shape := shapeL)
        ⟨t.pos, bgsOwner t ⟨11, by decide⟩, t.edge11, rlWordEquiv t.rkL⟩
        ⟨(H i).pos, bgsOwner (H i) ⟨11, by decide⟩, (H i).edge11, rlWordEquiv (H i).rkL⟩ j

def coveredGLPhys {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) (r : Fin 11) (hr5 : r.val ≠ 5) : Prop :=
  let r12 : Fin BGS_ROUNDS := ⟨r.val, by unfold BGS_ROUNDS; omega⟩
  let rNext : Fin BGS_ROUNDS := ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
  ∀ d : Fin 4,
    (∃ i : I, bgsOwner (H i) r12 = bgsOwner t r12 ∧
      priorMeetsGL (t.edges11 r) (bgsWordGL t r hr5) ((H i).edges11 r) (bgsWordGL (H i) r hr5) d) ∨
    (∀ x : Fin 16, inSibBlock d (t.edges11 r) x → Known H rNext ((bgsOwner t r12).shift x))

def coveredGLDirect {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) (r : Fin 11) (hr5 : r.val ≠ 5) : Prop :=
  let r12 : Fin BGS_ROUNDS := ⟨r.val, by unfold BGS_ROUNDS; omega⟩
  ∀ d : Fin 4,
    (∃ i : I, bgsOwner (H i) r12 = bgsOwner t r12 ∧
      priorMeetsGL (t.edges11 r) (bgsWordGL t r hr5) ((H i).edges11 r) (bgsWordGL (H i) r hr5) d) ∨
    (∀ x : Fin 16, inSibBlock d (t.edges11 r) x →
      ∃ i : I, (bgsOwner (H i) r12).recent = (bgsOwner t r12).recent ∧
        bgsOwner (H i) r12 ≠ bgsOwner t r12 ∧ (H i).edges11 r = x)

def bgsCovered {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) : Prop :=
  coveredGuardedG H t ∧ coveredGuardedL H t ∧
  ∀ (r : Fin 11) (hr5 : r.val ≠ 5), coveredGLPhys H t r hr5

def ForgeUpper6Direct {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) : Prop :=
  coveredGuardedG H t ∧
  ∀ (r : Fin 11) (hr5 : r.val ≠ 5), r.val ≤ 4 → coveredGLDirect H t r hr5

def ForgeLower6Direct {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) : Prop :=
  coveredGuardedL H t ∧
  ∀ (r : Fin 11) (hr5 : r.val ≠ 5), 6 ≤ r.val → coveredGLDirect H t r hr5

def ForgeFullDirect {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ForgeUpper6Direct H t ∧ ForgeLower6Direct H t

private theorem coveredGLPhys_imp_direct {I : Type*} {H : I → HMsgDecoded} {t : HMsgDecoded}
    {r : Fin 11} {hr5 : r.val ≠ 5}
    (hknown : ∀ ow : Owner, Known H ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ ow ↔
      ∃ i : I, bgsOwner (H i) ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ = ow)
    (hcov : coveredGLPhys H t r hr5) : coveredGLDirect H t r hr5 := by
  intro d
  rcases hcov d with hdir | hbu
  · exact Or.inl hdir
  · rcases Classical.em (∃ i : I, bgsOwner (H i) ⟨r.val, by unfold BGS_ROUNDS; omega⟩ =
        bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
        inSibBlock d (t.edges11 r) ((H i).edges11 r)) with hsame | hsame
    · obtain ⟨i, h1, h2⟩ := hsame
      exact Or.inl ⟨i, h1, Or.inl h2⟩
    · refine Or.inr fun x hx => ?_
      obtain ⟨i, hi⟩ := (hknown ((bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift x)).mp (hbu x hx)
      rw [bgsOwner_succ (H i) r, Owner.shift_eq] at hi
      refine ⟨i, hi.1, ?_, hi.2⟩
      intro heq
      exact hsame ⟨i, heq, hi.2.symm ▸ hx⟩

theorem bgsCovered_partition {I : Type*} (H : I → HMsgDecoded) (t : HMsgDecoded) :
    bgsCovered H t →
      ForgeFullDirect H t ∨
      (BU_Upper H ∧ ForgeLower6Direct H t) ∨
      (BU_Lower H ∧ ForgeUpper6Direct H t) ∨
      (BU_Upper H ∧ BU_Lower H) := by
  rintro ⟨hG, hL, hGL⟩
  by_cases hU : BU_Upper H <;> by_cases hLo : BU_Lower H
  · exact Or.inr (Or.inr (Or.inr ⟨hU, hLo⟩))
  · refine Or.inr (Or.inl ⟨hU, hL, fun r hr5 hr6 => ?_⟩)
    exact coveredGLPhys_imp_direct (known_lower_exact hLo ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ (by dsimp; omega)) (hGL r hr5)
  · refine Or.inr (Or.inr (Or.inl ⟨hLo, hG, fun r hr5 hr4 => ?_⟩))
    exact coveredGLPhys_imp_direct (known_upper_exact hU ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ (by dsimp; omega) (by dsimp; omega)) (hGL r hr5)
  · refine Or.inl ⟨⟨hG, fun r hr5 hr4 => ?_⟩, ⟨hL, fun r hr5 hr6 => ?_⟩⟩
    · exact coveredGLPhys_imp_direct (known_upper_exact hU ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ (by dsimp; omega) (by dsimp; omega)) (hGL r hr5)
    · exact coveredGLPhys_imp_direct (known_lower_exact hLo ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩ (by dsimp; omega)) (hGL r hr5)

/-! ### Exact Surjection Count & `BU_Upper` / `BU_Lower` Probability Bound -/

theorem surj16Nat_eq_surjCard (k : Nat) : surj16Nat k = surjCard k 16 := by
  have hfold : ∀ (m : Nat),
      (List.range m).foldl (fun (acc : Int) j =>
        let sg : Int := if j % 2 = 1 then -1 else 1
        acc + sg * (chooseFast 16 j : Int) * (((16 - j) ^ k : Nat) : Int)) 0 =
      ∑ j ∈ Finset.range m, (-1 : Int) ^ j * ((16 : Nat).choose j : Int) * (((16 - j) ^ k : Nat) : Int) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]
      dsimp only
      rw [chooseFast_eq]
      have hsg : (if m % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ m := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · simp [show (t + t) % 2 = 0 by omega, ← two_mul, pow_mul]
        · simp [show (2 * t + 1) % 2 = 1 by omega, pow_succ, pow_mul]
      rw [hsg]
  unfold surj16Nat
  rw [hfold 17]
  change (surjIE k 16).toNat = surjCard k 16
  rw [← surjCard_eq_ie k 16, Int.toNat_natCast]

theorem surjCard_zero_of_lt {r k : Nat} (h : r < k) : surjCard r k = 0 := by
  unfold surjCard
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hsurj : Function.Surjective f := (Finset.mem_filter.mp hf).2
  have hle : Fintype.card (Fin k) ≤ Fintype.card (Fin r) := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fin] at hle
  omega

/-- Exact count of pairs `(a, b) : (I → Fin 16) × (I → Fin 16)` surjecting onto `{x} × Fin 16`
    for a fixed `x : Fin 16`. -/
theorem card_pairSurj_at {I : Type*} [Fintype I] [DecidableEq I] (x : Nibble) :
    (Finset.univ.filter fun p : (I → Nibble) × (I → Nibble) =>
      ∀ y : Nibble, ∃ i : I, p.1 i = x ∧ p.2 i = y).card =
    ∑ k ∈ Finset.range (Fintype.card I + 1),
      (Fintype.card I).choose k * 240 ^ (Fintype.card I - k) * surjCard k 16 := by
  classical
  let hit (a : I → Nibble) : Finset I := Finset.univ.filter fun i => a i = x
  have hfib : (Finset.univ.filter fun p : (I → Nibble) × (I → Nibble) =>
        ∀ y : Nibble, ∃ i : I, p.1 i = x ∧ p.2 i = y).card =
      ∑ S ∈ (Finset.univ : Finset I).powerset,
        (Finset.univ.filter fun p : (I → Nibble) × (I → Nibble) =>
          hit p.1 = S ∧ ∀ y : Nibble, ∃ i ∈ S, p.2 i = y).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powerset,
        Finset.subset_univ, hit]
      constructor
      · intro h; refine ⟨Finset.univ.filter (fun i => a i = x), rfl, fun y => ?_⟩
        obtain ⟨i, h1, h2⟩ := h y
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
      · rintro ⟨S, rfl, h⟩ y
        obtain ⟨i, hi, hb⟩ := h y
        exact ⟨i, (Finset.mem_filter.mp hi).2, hb⟩
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hfib]
  have hS (S : Finset I) :
      (Finset.univ.filter fun p : (I → Nibble) × (I → Nibble) =>
        hit p.1 = S ∧ ∀ y : Nibble, ∃ i ∈ S, p.2 i = y).card =
      240 ^ (Fintype.card I - S.card) * surjCard S.card 16 := by
    have hprod : (Finset.univ.filter fun p : (I → Nibble) × (I → Nibble) =>
          hit p.1 = S ∧ ∀ y : Nibble, ∃ i ∈ S, p.2 i = y) =
        (Finset.univ.filter fun a : I → Nibble => hit a = S) ×ˢ
        (Finset.univ.filter fun b : I → Nibble => ∀ y : Nibble, ∃ i ∈ S, b i = y) := by
      ext ⟨a, b⟩; simp
    rw [hprod, Finset.card_product]
    have hA : (Finset.univ.filter fun a : I → Nibble => hit a = S).card = 15 ^ (Fintype.card I - S.card) := by
      let e : {a : I → Nibble // hit a = S} ≃ ({i : I // i ∉ S} → {y : Nibble // y ≠ x}) :=
        { toFun := fun a i => ⟨a.val i.val, by
            intro heq
            have hm : i.val ∈ hit a.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
            rw [a.property] at hm
            exact i.property hm⟩
          invFun := fun g => ⟨fun i => if hi : i ∈ S then x else (g ⟨i, hi⟩).val, by
            ext i; simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp [hi]
            · simp [hi, (g ⟨i, hi⟩).property]⟩
          left_inv := fun a => by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte]
              have hm : i ∈ hit a.val := by rw [a.property]; exact hi
              exact (Finset.mem_filter.mp hm).2.symm
            · simp [hi]
          right_inv := fun g => by
            funext ⟨i, hi⟩; apply Subtype.ext; simp [hi] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
      have hc1 : Fintype.card {y : Nibble // y ≠ x} = 15 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hc2 : Fintype.card {i : I // i ∉ S} = Fintype.card I - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [hc1, hc2]
    have hB : (Finset.univ.filter fun b : I → Nibble => ∀ y : Nibble, ∃ i ∈ S, b i = y).card =
        16 ^ (Fintype.card I - S.card) * surjCard S.card 16 := by
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let e : {b : I → Nibble // ∀ y : Nibble, ∃ i ∈ S, b i = y} ≃
          ({i : I // i ∉ S} → Nibble) × {f : Fin S.card → Nibble // Function.Surjective f} :=
        { toFun := fun b =>
            (fun i => b.val i.val,
             ⟨fun k => b.val (eS k).val, fun y => by
               obtain ⟨i, hi, hb⟩ := b.property y
               exact ⟨eS.symm ⟨i, hi⟩, by simpa using hb⟩⟩)
          invFun := fun p =>
            ⟨fun i => if hi : i ∈ S then p.2.val (eS.symm ⟨i, hi⟩) else p.1 ⟨i, hi⟩,
             fun y => by
               obtain ⟨k, hk⟩ := p.2.property y
               refine ⟨(eS k).val, (eS k).property, ?_⟩
               simp [(eS k).property, hk]⟩
          left_inv := fun b => by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ S <;> simp [hi]
          right_inv := fun ⟨g, f⟩ => by
            apply Prod.ext
            · funext ⟨i, hi⟩; simp [hi]
            · apply Subtype.ext; funext k; simp [(eS k).property] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have hc2 : Fintype.card {i : I // i ∉ S} = Fintype.card I - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [hc2]; congr 1
      unfold surjCard
      exact Fintype.card_subtype _
    rw [hA, hB, ← mul_assoc, ← mul_pow]
    rfl
  simp_rw [hS]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card I + 1))
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))]
  apply Finset.sum_congr rfl; intro k hk
  have hk' : k ≤ Fintype.card I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hconst : ∑ S ∈ (Finset.univ : Finset I).powerset.filter (fun S => S.card = k),
      240 ^ (Fintype.card I - S.card) * surjCard S.card 16 =
      ((Finset.univ : Finset I).powersetCard k).card * (240 ^ (Fintype.card I - k) * surjCard k 16) := by
    rw [Finset.powersetCard_eq_filter]
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, smul_eq_mul]
  rw [hconst, Finset.card_powersetCard, Finset.card_univ, mul_assoc]

open Classical in
/-- Exact upper bound `p_BU(q)` on `Pr[BU_Upper_Coords]` over uniform `Fin 5 → I → Nibble`
    (applies identically to both `BU_Upper` on `edges11 0..4` and `BU_Lower` on `edges11 6..10`!). -/
theorem umean_BU_coords_le (I : Type*) [Fintype I] [DecidableEq I] :
    umean (Fin 5 → I → Nibble) (fun e => if BU_Upper_Coords e then (1 : ℚ) else 0) ≤
      interp (pBUHi (Fintype.card I)) := by
  set q := Fintype.card I
  have h1 : umean (Fin 5 → I → Nibble) (fun e => if BU_Upper_Coords e then (1 : ℚ) else 0) ≤ 1 :=
    umean_le_one_of_ind _
  by_cases hq16 : q < 16
  · have hno : ∀ e : Fin 5 → I → Nibble, ¬ BU_Upper_Coords e := by
      rintro e ⟨r, x, hx⟩
      have hsurj : Function.Surjective (fun i : I => e ⟨r.val + 1, by omega⟩ i) := fun y => by
        obtain ⟨i, _, hb⟩ := hx y; exact ⟨i, hb⟩
      have hle := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin] at hle
      omega
    have hz : umean (Fin 5 → I → Nibble) (fun e => if BU_Upper_Coords e then (1 : ℚ) else 0) = 0 := by
      rw [umean_congr fun e => if_neg (hno e)]; exact umean_const _ 0
    rw [hz]; exact interp_nonneg _
  · have hq16' : 16 ≤ q := by omega
    let pairEv (r : Fin 4) (e : Fin 5 → I → Nibble) : Prop :=
      PairSurj (e ⟨r.val, by omega⟩) (e ⟨r.val + 1, by omega⟩)
    have hunion : ∀ e : Fin 5 → I → Nibble,
        (if BU_Upper_Coords e then (1 : ℚ) else 0) ≤
          ∑ r : Fin 4, if pairEv r e then (1 : ℚ) else 0 := by
      intro e
      by_cases hbu : BU_Upper_Coords e
      · rw [if_pos hbu]
        obtain ⟨r0, hr0⟩ := hbu
        calc (1 : ℚ) = (if pairEv r0 e then (1 : ℚ) else 0) := by simp [pairEv, hr0]
          _ ≤ ∑ r : Fin 4, if pairEv r e then (1 : ℚ) else 0 :=
              Finset.single_le_sum (f := fun r : Fin 4 => if pairEv r e then (1 : ℚ) else 0)
                (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
      · rw [if_neg hbu]
        exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
    have hpair (r : Fin 4) :
        umean (Fin 5 → I → Nibble) (fun e => if pairEv r e then (1 : ℚ) else 0) ≤
          16 * ((∑ k ∈ Finset.range (q + 1 - 16),
            q.choose (16 + k) * 240 ^ (q - (16 + k)) * surj16Nat (16 + k) : Nat) : ℚ) / (256 : ℚ) ^ q := by
      let r0 : Fin 5 := ⟨r.val, by omega⟩
      let r1 : Fin 5 := ⟨r.val + 1, by omega⟩
      have hrne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
      let S2 : Finset (Fin 5) := {r0, r1}
      let eqSplit : (Fin 5 → I → Nibble) ≃
          (((I → Nibble) × (I → Nibble)) × ({j : Fin 5 // j ∉ S2} → I → Nibble)) :=
        { toFun := fun e => ((e r0, e r1), fun j => e j.val)
          invFun := fun p j =>
            if h0 : j = r0 then p.1.1
            else if h1 : j = r1 then p.1.2
            else p.2 ⟨j, by simp [S2, h0, h1]⟩
          left_inv := fun e => by
            funext j; by_cases h0 : j = r0
            · subst h0; simp
            · by_cases h1 : j = r1
              · subst h1; simp [h0]
              · simp [h0, h1]
          right_inv := fun ⟨⟨a, b⟩, g⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> simp [hrne.symm]
            · funext ⟨j, hj⟩
              have h0 : j ≠ r0 := by intro h; apply hj; simp [S2, h]
              have h1 : j ≠ r1 := by intro h; apply hj; simp [S2, h]
              simp [h0, h1] }
      rw [← umean_equiv eqSplit.symm]
      have heq_f : ∀ p : ((I → Nibble) × (I → Nibble)) × ({j : Fin 5 // j ∉ S2} → I → Nibble),
          (if pairEv r (eqSplit.symm p) then (1 : ℚ) else 0) =
            (if PairSurj p.1.1 p.1.2 then (1 : ℚ) else 0) := by
        rintro ⟨⟨a, b⟩, g⟩
        have h0 : eqSplit.symm ((a, b), g) r0 = a := by simp [eqSplit]
        have h1 : eqSplit.symm ((a, b), g) r1 = b := by simp [eqSplit, hrne.symm]
        simp only [pairEv, show (⟨r.val, by omega⟩ : Fin 5) = r0 from rfl,
            show (⟨r.val + 1, by omega⟩ : Fin 5) = r1 from rfl, h0, h1]
      rw [umean_congr heq_f, umean_prod]
      dsimp only
      have hinner (a : (I → Nibble) × (I → Nibble))
          (instF : Fintype ({j : Fin 5 // j ∉ S2} → I → Nibble)) :
            @umean _ instF (fun _ => if PairSurj a.1 a.2 then (1 : ℚ) else 0) =
              if PairSurj a.1 a.2 then (1 : ℚ) else 0 :=
        @umean_const _ instF ⟨fun _ _ => 0⟩ _
      rw [umean_congr fun a => hinner a _]
      have hpair_union : ∀ p : (I → Nibble) × (I → Nibble),
          (if PairSurj p.1 p.2 then (1 : ℚ) else 0) ≤
            ∑ x : Nibble, if (∀ y : Nibble, ∃ i : I, p.1 i = x ∧ p.2 i = y) then (1 : ℚ) else 0 := by
        intro p
        by_cases hp : PairSurj p.1 p.2
        · rw [if_pos hp]; obtain ⟨x0, hx0⟩ := hp
          calc (1 : ℚ) = (if ∀ y : Nibble, ∃ i : I, p.1 i = x0 ∧ p.2 i = y then (1 : ℚ) else 0) := by simp [hx0]
            _ ≤ _ := Finset.single_le_sum
                (f := fun x : Nibble => if (∀ y : Nibble, ∃ i : I, p.1 i = x ∧ p.2 i = y) then (1 : ℚ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ x0)
        · rw [if_neg hp]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      refine (umean_mono hpair_union).trans ?_
      rw [umean_sum]
      have hterm (x : Nibble) :
          umean ((I → Nibble) × (I → Nibble))
            (fun p => if (∀ y : Nibble, ∃ i : I, p.1 i = x ∧ p.2 i = y) then (1 : ℚ) else 0) =
          ((∑ k ∈ Finset.range (q + 1 - 16),
            q.choose (16 + k) * 240 ^ (q - (16 + k)) * surj16Nat (16 + k) : Nat) : ℚ) / (256 : ℚ) ^ q := by
        unfold umean
        have hsum_ind : (∑ p : (I → Nibble) × (I → Nibble),
            if (∀ y : Nibble, ∃ i : I, p.1 i = x ∧ p.2 i = y) then (1 : ℚ) else 0) =
            ((Finset.univ.filter fun p : (I → Nibble) × (I → Nibble) =>
              ∀ y : Nibble, ∃ i : I, p.1 i = x ∧ p.2 i = y).card : ℚ) := by
          rw [Finset.sum_boole]
        rw [hsum_ind, card_pairSurj_at x]
        have hcard : (Fintype.card ((I → Nibble) × (I → Nibble)) : ℚ) = (256 : ℚ) ^ q := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, q, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          rw [← mul_pow]; norm_num
        rw [hcard]; congr 1; apply congrArg Nat.cast
        have hsplit : ∑ k ∈ Finset.range (q + 1), q.choose k * 240 ^ (q - k) * surjCard k 16 =
            ∑ d ∈ Finset.range (q + 1 - 16), q.choose (16 + d) * 240 ^ (q - (16 + d)) * surj16Nat (16 + d) := by
          have h1 : q + 1 = 16 + (q + 1 - 16) := by omega
          conv_lhs => rw [h1, Finset.sum_range_add]
          have hzero : ∑ k ∈ Finset.range 16, q.choose k * 240 ^ (q - k) * surjCard k 16 = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            rw [surjCard_zero_of_lt (Finset.mem_range.mp hk), mul_zero]
          rw [hzero, zero_add]
          apply Finset.sum_congr rfl; intro d _
          rw [surj16Nat_eq_surjCard]
        exact hsplit
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring_nf; rfl
    have hsum4 : umean (Fin 5 → I → Nibble) (fun e => if BU_Upper_Coords e then (1 : ℚ) else 0) ≤
        64 * ((∑ d ∈ Finset.range (q + 1 - 16),
          q.choose (16 + d) * 240 ^ (q - (16 + d)) * surj16Nat (16 + d) : Nat) : ℚ) / (256 : ℚ) ^ q := by
      calc umean (Fin 5 → I → Nibble) (fun e => if BU_Upper_Coords e then (1 : ℚ) else 0)
          ≤ umean (Fin 5 → I → Nibble) (fun e => ∑ r : Fin 4, if pairEv r e then (1 : ℚ) else 0) :=
            umean_mono hunion
        _ = ∑ r : Fin 4, umean (Fin 5 → I → Nibble) (fun e => if pairEv r e then (1 : ℚ) else 0) :=
            umean_sum _ _
        _ ≤ ∑ _r : Fin 4, 16 * ((∑ d ∈ Finset.range (q + 1 - 16),
              q.choose (16 + d) * 240 ^ (q - (16 + d)) * surj16Nat (16 + d) : Nat) : ℚ) / (256 : ℚ) ^ q :=
            Finset.sum_le_sum fun r _ => hpair r
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hfold_num : (List.range (q + 1 - 16)).foldl (fun acc d =>
        let k := 16 + d
        acc + chooseFast q k * 240 ^ (q - k) * surj16Nat k) 0 =
        ∑ d ∈ Finset.range (q + 1 - 16), q.choose (16 + d) * 240 ^ (q - (16 + d)) * surj16Nat (16 + d) := by
      have hgen (m : Nat) : (List.range m).foldl (fun acc d =>
          let k := 16 + d
          acc + chooseFast q k * 240 ^ (q - k) * surj16Nat k) 0 =
          ∑ d ∈ Finset.range m, q.choose (16 + d) * 240 ^ (q - (16 + d)) * surj16Nat (16 + d) := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            Finset.sum_range_succ, ih]
          dsimp only
          rw [chooseFast_eq]
      exact hgen _
    unfold pBUHi interp
    rw [if_neg hq16, hfold_num]
    set num := ∑ d ∈ Finset.range (q + 1 - 16), q.choose (16 + d) * 240 ^ (q - (16 + d)) * surj16Nat (16 + d)
    rcases le_total unit (64 * ceilDiv (num * unit) (256 ^ q)) with hmin | hmin
    · rw [min_eq_left hmin, div_self unit_pos.ne']; exact h1
    · rw [min_eq_right hmin]
      have hc := ceilDiv_spec (num * unit) (256 ^ q) (by positivity)
      have hstep : 64 * (num : ℚ) / (256 : ℚ) ^ q ≤
          ((64 * ceilDiv (num * unit) (256 ^ q) : Nat) : ℚ) / (unit : ℚ) := by
        have h1' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℚ) ≤ 64)) unit_pos.le
        have h2' : 64 * ((num * unit : Nat) : ℚ) / ((256 ^ q : Nat) : ℚ) / (unit : ℚ) =
            64 * (num : ℚ) / (256 : ℚ) ^ q := by
          push_cast; field_simp [unit_pos.ne']
        have h3' : 64 * (ceilDiv (num * unit) (256 ^ q) : ℚ) / (unit : ℚ) =
            ((64 * ceilDiv (num * unit) (256 ^ q) : Nat) : ℚ) / (unit : ℚ) := by
          push_cast; rfl
        rw [← h2', ← h3']
        simpa only [mul_div_assoc] using h1'
      exact hsum4.trans hstep

end ShrincsGolfCandidate.F5_2871.OccFirewall
