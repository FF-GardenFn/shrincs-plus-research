import ShrincsGolfCandidate.F5_2871.OccLocal
import ShrincsGolfCandidate.F5_2871.OccCertL
import ShrincsGolfCandidate.F5_2871.OccCertG
import ShrincsGolfCandidate.F5_2871.OccCert0
import ShrincsGolfCandidate.F5_2871.OccCertGL

/-!
# F5_2871 Certified Local Coverage Bounds (Guarded `shapeG`/`shapeL` & Guardless Model E `shape0`/`shapeGL`)

Connects the kernel-checked Horner totals in `OccCertL`, `OccCertG`, `OccCert0`, `OccCertGL`
to exact rational upper bounds on `jointGames` (guarded) and `jointGames3` (guardless Model E),
matching `f5LocalGHi` and `f5LocalGLHi` in `OccLocalTables`.
-/

namespace ShrincsGolfCandidate.F5_2871.OccCert

open scoped BigOperators
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open ShrincsGolfCandidate.F5_2871.OccLocal
open ShrincsGolfCandidate.F5_2871.BgsCode

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-! ### Computable Finite Lemmas (Before `Classical.propDecidable`) -/

def finsetOfMask {n : Nat} (mask : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i => ((mask &&& (1 <<< i.val)) != 0)

def maskOfFinset {n : Nat} (S : Finset (Fin n)) : Nat :=
  ∑ i ∈ S, 1 <<< i.val

theorem mem_finsetOfMask {n : Nat} (mask : Nat) (i : Fin n) :
    i ∈ finsetOfMask (n := n) mask ↔ ((mask &&& (1 <<< i.val)) != 0) = true := by
  simp [finsetOfMask]

private theorem maskOfFinset_finsetOfMask_4 :
    ∀ m : Fin 16, maskOfFinset (finsetOfMask (n := 4) m.val) = m.val := by decide +kernel

private theorem maskOfFinset_finsetOfMask_5 :
    ∀ m : Fin 32, maskOfFinset (finsetOfMask (n := 5) m.val) = m.val := by decide +kernel

private theorem finsetOfMask_card_eq_pop_4 :
    ∀ m : Fin 16, (finsetOfMask (n := 4) m.val).card =
      (List.range 4).foldl (fun c i => c + ((m.val >>> i) &&& 1)) 0 := by decide +kernel

private theorem finsetOfMask_card_eq_pop_5 :
    ∀ m : Fin 32, (finsetOfMask (n := 5) m.val).card =
      (List.range 5).foldl (fun c i => c + ((m.val >>> i) &&& 1)) 0 := by decide +kernel

private theorem maskOfFinset_lt_4 (S : Finset (Fin 4)) : maskOfFinset S < 16 := by
  unfold maskOfFinset
  calc ∑ i ∈ S, (1 <<< i.val)
      ≤ ∑ i : Fin 4, (1 <<< i.val) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
    _ < 16 := by decide

private theorem maskOfFinset_lt_5 (S : Finset (Fin 5)) : maskOfFinset S < 32 := by
  unfold maskOfFinset
  calc ∑ i ∈ S, (1 <<< i.val)
      ≤ ∑ i : Fin 5, (1 <<< i.val) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
    _ < 32 := by decide

private theorem finsetOfMask_maskOfFinset_4 (S : Finset (Fin 4)) :
    finsetOfMask (n := 4) (maskOfFinset S) = S := by
  have hinj : Function.Injective (fun m : Fin 16 => finsetOfMask (n := 4) m.val) := by
    intro a b h
    have hm := congrArg maskOfFinset h
    rw [maskOfFinset_finsetOfMask_4 a, maskOfFinset_finsetOfMask_4 b] at hm
    exact Fin.ext hm
  have hsurj : Function.Surjective (fun m : Fin 16 => finsetOfMask (n := 4) m.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩ |>.2
  obtain ⟨m, hm⟩ := hsurj S
  rw [← hm, maskOfFinset_finsetOfMask_4 m]

private theorem finsetOfMask_maskOfFinset_5 (S : Finset (Fin 5)) :
    finsetOfMask (n := 5) (maskOfFinset S) = S := by
  have hinj : Function.Injective (fun m : Fin 32 => finsetOfMask (n := 5) m.val) := by
    intro a b h
    have hm := congrArg maskOfFinset h
    rw [maskOfFinset_finsetOfMask_5 a, maskOfFinset_finsetOfMask_5 b] at hm
    exact Fin.ext hm
  have hsurj : Function.Surjective (fun m : Fin 32 => finsetOfMask (n := 5) m.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩ |>.2
  obtain ⟨m, hm⟩ := hsurj S
  rw [← hm, maskOfFinset_finsetOfMask_5 m]

theorem maskOfFinset4_eq (S : Finset (Fin 4)) : maskOfFinset4 S = maskOfFinset S := by
  unfold maskOfFinset4 maskOfFinset
  have h1 : (∑ i ∈ S, (1 <<< i.val)) = ∑ i : Fin 4, if i ∈ S then (1 <<< i.val) else 0 := by
    rw [← Finset.sum_filter (p := (· ∈ S)) (s := Finset.univ)]
    congr 1; ext x; simp
  rw [h1, Fin.sum_univ_four]
  rfl

theorem sum_powerset_eq_range_mask {α : Type*} [AddCommMonoid α] (n : Nat) (hn : n = 4 ∨ n = 5)
    (f : Finset (Fin n) → α) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S) =
      ∑ mask ∈ Finset.range (1 <<< n), f (finsetOfMask (n := n) mask) := by
  rcases hn with rfl | rfl
  · refine Finset.sum_bij (fun S _ => maskOfFinset S) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_range.mpr (maskOfFinset_lt_4 S)
    · intro S₁ _ S₂ _ h
      rw [← finsetOfMask_maskOfFinset_4 S₁, ← finsetOfMask_maskOfFinset_4 S₂, h]
    · intro m hm
      have hm' : m < 16 := Finset.mem_range.mp hm
      exact ⟨finsetOfMask m, Finset.mem_powerset.mpr (Finset.subset_univ _),
        maskOfFinset_finsetOfMask_4 ⟨m, hm'⟩⟩
    · intro S _; rw [finsetOfMask_maskOfFinset_4 S]
  · refine Finset.sum_bij (fun S _ => maskOfFinset S) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_range.mpr (maskOfFinset_lt_5 S)
    · intro S₁ _ S₂ _ h
      rw [← finsetOfMask_maskOfFinset_5 S₁, ← finsetOfMask_maskOfFinset_5 S₂, h]
    · intro m hm
      have hm' : m < 32 := Finset.mem_range.mp hm
      exact ⟨finsetOfMask m, Finset.mem_powerset.mpr (Finset.subset_univ _),
        maskOfFinset_finsetOfMask_5 ⟨m, hm'⟩⟩
    · intro S _; rw [finsetOfMask_maskOfFinset_5 S]

theorem finsetOfMask_card_eq_pop (n : Nat) (hn : n = 4 ∨ n = 5) (mask : Nat) (hm : mask < 1 <<< n) :
    (finsetOfMask (n := n) mask).card =
      (List.range n).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0 := by
  rcases hn with rfl | rfl
  · exact finsetOfMask_card_eq_pop_4 ⟨mask, hm⟩
  · exact finsetOfMask_card_eq_pop_5 ⟨mask, hm⟩

private theorem divDepth_exists_3 : ∀ l x : Fin 8, x ≠ l →
    ∃ d : Fin 3,
      x.val / 2 ^ (3 - 1 - d.val) = (l.val / 2 ^ (3 - 1 - d.val)) ^^^ 1 ∧
      ∀ j : Fin 3, j.val < d.val → x.val / 2 ^ (3 - 1 - j.val) = l.val / 2 ^ (3 - 1 - j.val) := by
  decide +kernel

private theorem divDepth_exists_4 : ∀ l x : Fin 16, x ≠ l →
    ∃ d : Fin 4,
      x.val / 2 ^ (4 - 1 - d.val) = (l.val / 2 ^ (4 - 1 - d.val)) ^^^ 1 ∧
      ∀ j : Fin 4, j.val < d.val → x.val / 2 ^ (4 - 1 - j.val) = l.val / 2 ^ (4 - 1 - j.val) := by
  decide +kernel

private theorem divDepth_after_3 : ∀ l x : Fin 8, ∀ d j : Fin 3,
    x.val / 2 ^ (3 - 1 - d.val) = (l.val / 2 ^ (3 - 1 - d.val)) ^^^ 1 → d.val < j.val →
    x.val / 2 ^ (3 - 1 - j.val) ≠ l.val / 2 ^ (3 - 1 - j.val) ∧
    x.val / 2 ^ (3 - 1 - j.val) ≠ (l.val / 2 ^ (3 - 1 - j.val)) ^^^ 1 := by
  decide +kernel

private theorem divDepth_after_4 : ∀ l x : Fin 16, ∀ d j : Fin 4,
    x.val / 2 ^ (4 - 1 - d.val) = (l.val / 2 ^ (4 - 1 - d.val)) ^^^ 1 → d.val < j.val →
    x.val / 2 ^ (4 - 1 - j.val) ≠ l.val / 2 ^ (4 - 1 - j.val) ∧
    x.val / 2 ^ (4 - 1 - j.val) ≠ (l.val / 2 ^ (4 - 1 - j.val)) ^^^ 1 := by
  decide +kernel

private theorem divDepth_card_3 : ∀ l : Fin 8, ∀ d : Fin 3,
    (Finset.univ.filter fun x : Fin 8 =>
      x.val / 2 ^ (3 - 1 - d.val) = (l.val / 2 ^ (3 - 1 - d.val)) ^^^ 1).card = 2 ^ (3 - 1 - d.val) := by
  decide +kernel

private theorem divDepth_card_4 : ∀ l : Fin 16, ∀ d : Fin 4,
    (Finset.univ.filter fun x : Fin 16 =>
      x.val / 2 ^ (4 - 1 - d.val) = (l.val / 2 ^ (4 - 1 - d.val)) ^^^ 1).card = 2 ^ (4 - 1 - d.val) := by
  decide +kernel

private theorem divDepth_before_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → j.val < d.val → inSameSubtree j l x := by decide +kernel

private theorem divDepth_after_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → d.val < j.val → ¬ inSibBlock j l x ∧ ¬ inSameSubtree j l x := by decide +kernel

private theorem divDepth_not_both_gl : ∀ (l x : Fin 16) (j : Fin 4),
    inSameSubtree j l x → ¬ inSibBlock j l x := by decide +kernel

private theorem schedG_bounds :
    schedG.all (fun c => decide (1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ 8)) = true := by decide +kernel

private theorem schedG_lt_base (isL : Bool) :
    schedG.all (fun c => decide (((if isL then localFractionL c.1 c.2 else localFractionG c.1 c.2).1 : Nat) < placeBaseG)) = true := by
  cases isL <;> decide +kernel

private theorem localFraction_den_eq (isL : Bool) :
    schedG.all (fun c => decide (
      (if isL then localFractionL c.1 c.2 else localFractionG c.1 c.2).2 =
        (if isL then BGS_NL else BGS_NG) ^ (c.1 + 1) * (if isL then 7 else 15) ^ (c.1 - c.2))) = true := by
  cases isL <;> decide +kernel

private theorem schedGL_bounds :
    schedGL.all (fun c => decide (c.1 + c.2 ≤ 6)) = true := by decide +kernel

private theorem svo_lt_base (is0 : Bool) :
    (List.range 16).all (fun m => schedGL.all (fun c => decide (sVoTable is0 m c.1 c.2 < placeBaseGL))) = true := by
  cases is0 <;> decide +kernel

private theorem mem_schedG_of {m v : Nat} (hv1 : 1 ≤ v) (hvm : v ≤ m) (hm8 : m ≤ 8) :
    (m, v) ∈ schedG := by
  have hv : v ≤ 8 := by omega
  interval_cases v <;> interval_cases m <;> first | omega | decide

private theorem mem_schedGL_of {v o : Nat} (hvo : v + o ≤ 6) : (v, o) ∈ schedGL := by
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> interval_cases o <;> first | omega | decide

/-! ### Exact `shapeMissList` ↔ `shapeMissG` / `shapeMissGL` Bridges -/

theorem foldl_mul_eq_prod {n : Nat} (g : Fin n → Nat) :
    (List.range n).foldl (fun acc i => acc * (if h : i < n then g ⟨i, h⟩ else 1)) 1 = ∏ i : Fin n, g i := by
  have hgen : ∀ (m : Nat) (_hm : m ≤ n) (init : Nat),
      (List.range m).foldl (fun acc i => acc * (if h : i < n then g ⟨i, h⟩ else 1)) init =
        init * ∏ i ∈ Finset.range m, (if h : i < n then g ⟨i, h⟩ else 1) := by
    intro m; induction m with
    | zero => intro _ init; simp
    | succ m ih =>
      intro hm init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), Finset.prod_range_succ, mul_assoc]
  rw [hgen n le_rfl 1, one_mul, ← Fin.prod_univ_eq_prod_range _ n]
  apply Finset.prod_congr rfl; intro i _; simp [i.isLt]

private theorem mem_allMiss {α K : Type*} [Fintype α] [Fintype K] [DecidableEq K]
    {p : α → K → Prop} {S : Finset K} {a : α} :
    a ∈ allMiss p S ↔ ∀ i ∈ S, ¬ p a i := by
  unfold allMiss; simp

private theorem mem_jointGames {H O A D K : Type*} [Fintype H] [Fintype O] [Fintype A] [Fintype D] [Fintype K] [DecidableEq K]
    {a : A → K → Prop} {d : D → K → Prop} {p : (H → A) × (O → D)} :
    p ∈ jointGames H O A D a d ↔ ∀ i : K, (∃ h, a (p.1 h) i) ∨ (∃ o, d (p.2 o) i) := by
  unfold jointGames; simp

private theorem map_comp_eq {α β γ : Type*} (f : β → γ) (g : α → β) (l : List α) :
    l.map (fun x => f (g x)) = (l.map g).map f := by
  rw [List.map_map]; rfl

private theorem localFraction_of_gt8 (m v : Nat) (hm : 8 < m) (hv : v ≠ 0) :
    localFractionG m v = (1, 1) ∧ localFractionL m v = (1, 1) := by
  constructor
  · unfold localFractionG; split <;> first | rfl | omega
  · unfold localFractionL; split <;> first | rfl | omega

theorem shapeMissList_eq_G (s : GuardShape) (capsL : List Nat)
    (hlen : capsL.length = s.depth + 1)
    (hcaps : ∀ i : Coordinate s, capsL.getD i.val 0 = s.caps i)
    (e : Coordinate s → Nat) (mask dCut : Nat) :
    shapeMissList capsL s.weight (List.ofFn e) mask dCut =
      shapeMissG s e (finsetOfMask mask) dCut := by
  classical
  unfold shapeMissList shapeMissG
  have hcond : (dCut < capsL.length && ((mask &&& (1 <<< dCut)) != 0)) = true ↔
      ∃ j ∈ finsetOfMask (n := s.depth + 1) mask, j.val = dCut := by
    rw [hlen, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, hbit⟩; exact ⟨⟨dCut, hlt⟩, (mem_finsetOfMask mask _).mpr hbit, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, (mem_finsetOfMask mask j).mp hj⟩
  by_cases hc : ∃ j ∈ finsetOfMask (n := s.depth + 1) mask, j.val = dCut
  · rw [if_pos (hcond.mpr hc), dif_pos hc]
  · rw [if_neg (mt hcond.mp hc), dif_neg hc]
    congr 1; rw [hlen]
    have hcongr : ∀ (l : List Nat) (init : Nat), (∀ i ∈ l, i < s.depth + 1) →
        l.foldl (fun acc i =>
          let b := if ((mask &&& (1 <<< i)) != 0) && i < dCut then (List.ofFn e).getD i 0 else capsL.getD i 0 + 1
          acc * Coeff.geom b) init =
        l.foldl (fun acc i =>
          acc * (if h : i < s.depth + 1 then
            Coeff.geom (if (⟨i, h⟩ : Coordinate s) ∈ finsetOfMask mask ∧ i < dCut then e ⟨i, h⟩ else s.caps ⟨i, h⟩ + 1)
          else 1)) init := by
      intro l; induction l with
      | nil => intros; rfl
      | cons x xs ih =>
        intro init hall
        have hx : x < s.depth + 1 := hall x (List.mem_cons_self ..)
        simp only [List.foldl_cons, dif_pos hx]
        have hof : (List.ofFn e).getD x 0 = e ⟨x, hx⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hx]; rfl
        have hcp : capsL.getD x 0 = s.caps ⟨x, hx⟩ := hcaps ⟨x, hx⟩
        have heq_b : (if ((mask &&& (1 <<< x)) != 0) && x < dCut then (List.ofFn e).getD x 0 else capsL.getD x 0 + 1) =
            (if (⟨x, hx⟩ : Coordinate s) ∈ finsetOfMask mask ∧ x < dCut then e ⟨x, hx⟩ else s.caps ⟨x, hx⟩ + 1) := by
          by_cases h1 : ((mask &&& (1 <<< x)) != 0) = true <;> by_cases h2 : x < dCut <;>
            simp only [h1, h2, mem_finsetOfMask, hof, hcp, decide_true, decide_false,
              Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
              and_self, and_false, false_and, ↓reduceIte]
        rw [heq_b]
        exact ih _ (fun y hy => hall y (List.mem_cons_of_mem x hy))
    dsimp only
    congr 1
    rw [hcongr _ 1 (fun i hi => List.mem_range.mp hi)]
    exact foldl_mul_eq_prod (fun i : Coordinate s =>
      Coeff.geom (if i ∈ finsetOfMask mask ∧ i.val < dCut then e i else s.caps i + 1))

theorem pairADListG_eq (s : GuardShape) (capsL : List Nat)
    (hlen : capsL.length = s.depth + 1)
    (hcaps : ∀ i : Coordinate s, capsL.getD i.val 0 = s.caps i)
    (e : Coordinate s → Nat) (mask : Nat) :
    pairADListG s.depth capsL s.weight (List.ofFn e) mask =
      pairAD_G s e (finsetOfMask mask) := by
  unfold pairADListG pairAD_G
  refine Prod.ext (shapeMissList_eq_G s capsL hlen hcaps e mask (s.depth + 1)) ?_
  dsimp only
  have hfold : ∀ (m : Nat),
      (List.range m).foldl (fun acc j => acc + (1 <<< (s.depth - 1 - j)) * shapeMissList capsL s.weight (List.ofFn e) mask j) 0 =
        ∑ j ∈ Finset.range m, 2 ^ (s.depth - 1 - j) * shapeMissList capsL s.weight (List.ofFn e) mask j := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ (n := m), List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih, Nat.shiftLeft_eq, one_mul]
  rw [hfold, ← Fin.sum_univ_eq_sum_range _ s.depth]
  apply Finset.sum_congr rfl; intro j _
  rw [shapeMissList_eq_G s capsL hlen hcaps e mask j.val]

theorem fastTermListG_eq_placeG (s : GuardShape) (hL : s.depth = 3 ∨ s.depth = 4) (capsL : List Nat)
    (hlen : capsL.length = s.depth + 1)
    (hcaps : ∀ i : Coordinate s, capsL.getD i.val 0 = s.caps i)
    (e : Coordinate s → Nat) :
    fastTermListG s.depth capsL s.weight (List.ofFn e) =
      placeG schedG (fun c => termIE_G s e c.1 c.2) := by
  unfold fastTermListG
  have hfold : ∀ (m : Nat),
      (List.range m).foldl (fun acc mask =>
        let ad := pairADListG s.depth capsL s.weight (List.ofFn e) mask
        let pop := (List.range (s.depth + 1)).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
        let sg : Int := if pop % 2 = 1 then -1 else 1
        acc + sg * (gBandHorner ad.1 ad.2 [1, 2, 3, 4, 5, 6, 7, 8] : Int)) 0 =
      ∑ mask ∈ Finset.range m,
        let ad := pairADListG s.depth capsL s.weight (List.ofFn e) mask
        let pop := (List.range (s.depth + 1)).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
        let sg : Int := if pop % 2 = 1 then -1 else 1
        sg * (gBandHorner ad.1 ad.2 [1, 2, 3, 4, 5, 6, 7, 8] : Int) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ (n := m), List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, ih]
  rw [hfold]
  have hplace : placeG schedG (fun c => termIE_G s e c.1 c.2) =
      ∑ S ∈ (Finset.univ : Finset (Coordinate s)).powerset,
        (-1 : Int) ^ S.card * (gBandHorner (pairAD_G s e S).1 (pairAD_G s e S).2 [1, 2, 3, 4, 5, 6, 7, 8] : Int) := by
    have hsg : schedG = gBands [1, 2, 3, 4, 5, 6, 7, 8] := rfl
    rw [hsg]
    unfold termIE_G
    rw [placeG_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [placeG_mul_const]
    exact congrArg ((-1 : Int) ^ S.card * ·)
      (gBand_horner (pairAD_G s e S).1 (pairAD_G s e S).2 [1, 2, 3, 4, 5, 6, 7, 8])
  have hL1 : s.depth + 1 = 4 ∨ s.depth + 1 = 5 := by omega
  rw [hplace, sum_powerset_eq_range_mask (s.depth + 1) hL1]
  apply Finset.sum_congr rfl; intro mask hmask
  have h1 := pairADListG_eq s capsL hlen hcaps e mask
  have h2 := finsetOfMask_card_eq_pop (s.depth + 1) hL1 mask (Finset.mem_range.mp hmask)
  dsimp only
  rw [h1, h2]
  set p := (List.range (s.depth + 1)).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
  have hsg : (if p % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ p := by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; simp [show (k + k) % 2 = 0 by omega, ← two_mul, pow_mul]
    · rw [hk]; simp [show (2 * k + 1) % 2 = 1 by omega, pow_succ, pow_mul]
  rw [hsg]

/-! ### Guarded Coverage Counting (`hitMeetsG`, `otherMeetsG`, `guardedLocalBound`) -/

def hitMeetsG (s : GuardShape) (w : Exponents s) (a : Exponents s) (j : Coordinate s) : Prop :=
  w.val j ≤ a.val j

def otherMeetsG (s : GuardShape) (l : Edge s) (w : Exponents s)
    (o : {x : Edge s // x ≠ l} × Exponents s) (j : Coordinate s) : Prop :=
  if j.val = s.depth then False
  else pathChild j o.1.val = (pathChild j l ^^^ 1) ∨
       (pathChild j o.1.val = pathChild j l ∧ w.val j ≤ o.2.val j)

theorem card_allMiss_hitMeetsG (s : GuardShape)
    (hsmall : (∏ i, (s.caps i + 1)) < Coeff.base) (w : Exponents s) (S : Finset (Coordinate s)) :
    (allMiss (hitMeetsG s w) S).card = (pairAD_G s w.val S).1 := by
  classical
  unfold pairAD_G shapeMissG
  dsimp only
  have hno : ¬ ∃ j ∈ S, j.val = s.depth + 1 := by rintro ⟨j, _, hj⟩; have := j.isLt; omega
  rw [dif_neg hno]
  have heq : allMiss (hitMeetsG s w) S =
      boundedWords s.caps s.weight (fun j => if j ∈ S ∧ j.val < s.depth + 1 then w.val j else s.caps j + 1) := by
    ext a
    rw [mem_allMiss (a := a)]
    simp only [boundedWords, hitMeetsG, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j; by_cases hj : j ∈ S
      · simp [hj, j.isLt]; have := h j hj; omega
      · simp [hj]; have := a.property.1 j; omega
    · intro h j hj; have := h j; simp [hj, j.isLt] at this; omega
  rw [heq]
  refine card_boundedWords s.caps s.weight hsmall _ (fun j => ?_)
  split_ifs
  · exact Nat.le_succ_of_le (w.property.1 j)
  · exact le_rfl

private theorem nat_xor_one_ne (n : Nat) : n ^^^ 1 ≠ n := by
  intro h
  have h0 := congrArg (fun k => Nat.testBit k 0) h
  simp at h0
  omega

private theorem divDepth_card_G (L : Nat) (hL : L = 3 ∨ L = 4) (l : Fin (2 ^ L)) (d : Fin L) :
    (Finset.univ.filter fun x : {x : Fin (2 ^ L) // x ≠ l} =>
      x.val.val / 2 ^ (L - 1 - d.val) = (l.val / 2 ^ (L - 1 - d.val)) ^^^ 1).card =
      2 ^ (L - 1 - d.val) := by
  have hfull : (Finset.univ.filter fun x : Fin (2 ^ L) =>
      x.val / 2 ^ (L - 1 - d.val) = (l.val / 2 ^ (L - 1 - d.val)) ^^^ 1).card = 2 ^ (L - 1 - d.val) := by
    rcases hL with rfl | rfl
    · exact divDepth_card_3 l d
    · exact divDepth_card_4 l d
  conv_rhs => rw [← hfull]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro x hx
    have hdiv := (Finset.mem_filter.mp hx).2
    have hne : x ≠ l := by
      intro h; subst h
      exact nat_xor_one_ne (x.val / 2 ^ (L - 1 - d.val)) hdiv.symm
    exact ⟨⟨x, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv⟩, rfl⟩

theorem card_allMiss_otherMeetsG (s : GuardShape) (hL : s.depth = 3 ∨ s.depth = 4)
    (hsmall : (∏ i, (s.caps i + 1)) < Coeff.base)
    (l : Edge s) (w : Exponents s) (S : Finset (Coordinate s)) :
    (allMiss (otherMeetsG s l w) S).card = (pairAD_G s w.val S).2 := by
  classical
  have hex (x : {x : Edge s // x ≠ l}) : ∃ d : Fin s.depth,
      x.val.val / 2 ^ (s.depth - 1 - d.val) = (l.val / 2 ^ (s.depth - 1 - d.val)) ^^^ 1 ∧
      ∀ j : Fin s.depth, j.val < d.val →
        x.val.val / 2 ^ (s.depth - 1 - j.val) = l.val / 2 ^ (s.depth - 1 - j.val) := by
    rcases s with ⟨L, caps, weight⟩; dsimp only at hL l x ⊢
    rcases hL with rfl | rfl
    · exact divDepth_exists_3 l x.val x.property
    · exact divDepth_exists_4 l x.val x.property
  have hafter (x : {x : Edge s // x ≠ l}) (d j : Fin s.depth)
      (hd : x.val.val / 2 ^ (s.depth - 1 - d.val) = (l.val / 2 ^ (s.depth - 1 - d.val)) ^^^ 1)
      (hgt : d.val < j.val) :
      x.val.val / 2 ^ (s.depth - 1 - j.val) ≠ l.val / 2 ^ (s.depth - 1 - j.val) ∧
      x.val.val / 2 ^ (s.depth - 1 - j.val) ≠ (l.val / 2 ^ (s.depth - 1 - j.val)) ^^^ 1 := by
    rcases s with ⟨L, caps, weight⟩; dsimp only at hL l x d j hd ⊢
    rcases hL with rfl | rfl
    · exact divDepth_after_3 l x.val d j hd hgt
    · exact divDepth_after_4 l x.val d j hd hgt
  let divD (x : {x : Edge s // x ≠ l}) : Fin s.depth := Classical.choose (hex x)
  have hdivD (x : {x : Edge s // x ≠ l}) := Classical.choose_spec (hex x)
  have hdivD_uniq (x : {x : Edge s // x ≠ l}) (d : Fin s.depth)
      (hd : x.val.val / 2 ^ (s.depth - 1 - d.val) = (l.val / 2 ^ (s.depth - 1 - d.val)) ^^^ 1) :
      divD x = d := by
    have hgt : ¬ (divD x).val < d.val := fun hlt => (hafter x (divD x) d (hdivD x).1 hlt).2 hd
    have hlt : ¬ d.val < (divD x).val := fun hlt => (hafter x d (divD x) hd hlt).2 (hdivD x).1
    exact Fin.ext (by omega)
  have hpart : allMiss (otherMeetsG s l w) S =
      Finset.univ.biUnion (fun d : Fin s.depth =>
        (Finset.univ.filter fun x : {x : Edge s // x ≠ l} => divD x = d) ×ˢ
        (Finset.univ.filter fun a : Exponents s =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧
          ∀ j : Coordinate s, a.val j < (if j ∈ S ∧ j.val < d.val then w.val j else s.caps j + 1))) := by
    ext ⟨x, a⟩
    rw [mem_allMiss (a := (x, a))]
    simp only [otherMeetsG, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_product]
    constructor
    · intro h
      refine ⟨divD x, rfl, ?_, ?_⟩
      · rintro ⟨j, hj, hjd⟩
        have hlt : j.val ≠ s.depth := by have := (divD x).isLt; omega
        have hj' := h j hj
        rw [if_neg hlt] at hj'
        apply hj'; left; unfold pathChild; rw [hjd]; exact (hdivD x).1
      · intro j
        by_cases hc : j ∈ S ∧ j.val < (divD x).val
        · rw [if_pos hc]
          have hlt : j.val ≠ s.depth := by have := (divD x).isLt; omega
          have hj' := h j hc.1
          rw [if_neg hlt] at hj'
          have hsame : pathChild j x.val = pathChild j l := (hdivD x).2 ⟨j.val, by omega⟩ hc.2
          by_contra hge; apply hj'; right; exact ⟨hsame, by omega⟩
        · rw [if_neg hc]; exact Nat.lt_succ_of_le (a.property.1 j)
    · rintro ⟨d, hdx, hno, ha⟩ j hj
      by_cases htop : j.val = s.depth
      · rw [if_pos htop]; exact id
      · rw [if_neg htop]
        have hjL : j.val < s.depth := by have := j.isLt; omega
        rcases lt_trichotomy j.val d.val with hlt | heq | hgt
        · have hsame : pathChild j x.val = pathChild j l := by
            rw [← hdx] at hlt; exact (hdivD x).2 ⟨j.val, hjL⟩ hlt
          have hxor : pathChild j x.val ≠ (pathChild j l ^^^ 1) := by
            rw [hsame]; exact (nat_xor_one_ne _).symm
          have hw := ha j; rw [if_pos ⟨hj, hlt⟩] at hw
          rintro (h1 | ⟨_, h2⟩)
          · exact hxor h1
          · omega
        · exact absurd ⟨j, hj, heq⟩ hno
        · have hne := hafter x d ⟨j.val, hjL⟩ (hdx ▸ (hdivD x).1) hgt
          rintro (h1 | ⟨h2, _⟩)
          · exact hne.2 h1
          · exact hne.1 h2
  rw [hpart, Finset.card_biUnion]
  · unfold pairAD_G; dsimp only
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.card_product]
    have hcardX : (Finset.univ.filter fun x : {x : Edge s // x ≠ l} => divD x = d).card =
        2 ^ (s.depth - 1 - d.val) := by
      rw [← divDepth_card_G s.depth hL l d]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h ▸ (hdivD x).1, fun h => hdivD_uniq x d h⟩
    rw [hcardX]; congr 1
    unfold shapeMissG
    by_cases hno : ∃ j ∈ S, j.val = d.val
    · rw [dif_pos hno]; simp [hno]
    · rw [dif_neg hno]
      have hf : (Finset.univ.filter fun a : Exponents s =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧
          ∀ j : Coordinate s, a.val j < (if j ∈ S ∧ j.val < d.val then w.val j else s.caps j + 1)) =
        boundedWords s.caps s.weight (fun j => if j ∈ S ∧ j.val < d.val then w.val j else s.caps j + 1) := by
        unfold boundedWords; ext a; simp [hno]
      rw [hf]
      refine card_boundedWords s.caps s.weight hsmall _ (fun j => ?_)
      split_ifs
      · exact Nat.le_succ_of_le (w.property.1 j)
      · exact le_rfl
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2)

theorem sum_jointGames_eq_directIE_G (s : GuardShape) (hL : s.depth = 3 ∨ s.depth = 4)
    (hsmall : (∏ i, (s.caps i + 1)) < Coeff.base)
    (l : Edge s) (H O : Type*) [Fintype H] [Fintype O] :
    ((∑ w : Exponents s,
        (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
          (hitMeetsG s w) (otherMeetsG s l w)).card : Nat) : Int) =
      directIE_G s (Fintype.card H + Fintype.card O) (Fintype.card H) := by
  classical
  rw [Nat.cast_sum]
  have hterm (w : Exponents s) :
      ((jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
          (hitMeetsG s w) (otherMeetsG s l w)).card : Int) =
        termIE_G s w.val (Fintype.card H + Fintype.card O) (Fintype.card H) := by
    rw [jointGames_card]
    unfold termIE_G
    apply Finset.sum_congr rfl; intro S _
    rw [card_allMiss_hitMeetsG s hsmall, card_allMiss_otherMeetsG s hL hsmall l w S, Nat.add_sub_cancel_left]
    push_cast; rfl
  simp_rw [hterm]
  unfold directIE_G
  have heq_sum : (∑ w : Exponents s, termIE_G s w.val (Fintype.card H + Fintype.card O) (Fintype.card H)) =
      ∑ e ∈ (RankedWords.enumerate s.caps s.weight).toFinset,
        termIE_G s e (Fintype.card H + Fintype.card O) (Fintype.card H) := by
    refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
    · intro w _; rw [List.mem_toFinset, RankedWords.valid]; exact w.property
    · intro a _ b _ h; exact Subtype.ext h
    · intro e he; rw [List.mem_toFinset, RankedWords.valid] at he; exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [heq_sum]
  have hnodup : (RankedWords.enumerate s.caps s.weight).Nodup :=
    (List.Nat.nodup_antidiagonalTuple _ _).filter _
  exact List.sum_toFinset _ hnodup

private theorem small_shapeG : (∏ i : Coordinate shapeG, (shapeG.caps i + 1)) < Coeff.base := by decide +kernel
private theorem small_shapeL : (∏ i : Coordinate shapeL, (shapeL.caps i + 1)) < Coeff.base := by decide +kernel
private theorem small_shape0 : (∏ i : Fin 4, (r0Caps i + 1)) < Coeff.base := by decide +kernel
private theorem small_shapeGL : (∏ i : Fin 4, (rglCaps i + 1)) < Coeff.base := by decide +kernel

theorem directIE_G_eq_localFraction (isL : Bool) :
    ∀ c ∈ schedG,
      directIE_G (if isL then shapeL else shapeG) c.1 c.2 =
        ((if isL then localFractionL c.1 c.2 else localFractionG c.1 c.2).1 : Int) := by
  have hplace_total :
      placeG schedG (fun c => directIE_G (if isL then shapeL else shapeG) c.1 c.2) =
        placeG schedG (fun c => ((if isL then localFractionL c.1 c.2 else localFractionG c.1 c.2).1 : Int)) := by
    cases isL
    · change placeG schedG (fun c => directIE_G shapeG c.1 c.2) =
          placeG schedG (fun c => ((localFractionG c.1 c.2).1 : Int))
      have h1 : placeG schedG (fun c => directIE_G shapeG c.1 c.2) =
          rangeBatchG 4 [5, 6, 7, 6, 7] 12 rgDigits 0 BGS_NG := by
        unfold directIE_G rangeBatchG
        rw [placeG_list_sum, show List.range' 0 BGS_NG 1 = List.range BGS_NG from by simp [List.range_eq_range'],
          map_comp_eq (fastTermListG 4 [5, 6, 7, 6, 7] 12) rgDigits, ← rg_enum_eq, ← map_comp_eq]
        apply congrArg List.sum; apply List.map_congr_left; intro e _
        exact (fastTermListG_eq_placeG shapeG (Or.inr rfl) [5, 6, 7, 6, 7] rfl (fun i => by fin_cases i <;> rfl) e).symm
      rw [h1, OccCertG.total]; decide +kernel
    · change placeG schedG (fun c => directIE_G shapeL c.1 c.2) =
          placeG schedG (fun c => ((localFractionL c.1 c.2).1 : Int))
      have h1 : placeG schedG (fun c => directIE_G shapeL c.1 c.2) =
          rangeBatchG 3 [5, 7, 11, 14] 17 rlDigits 0 BGS_NL := by
        unfold directIE_G rangeBatchG
        rw [placeG_list_sum, show List.range' 0 BGS_NL 1 = List.range BGS_NL from by simp [List.range_eq_range'],
          map_comp_eq (fastTermListG 3 [5, 7, 11, 14] 17) rlDigits, ← rl_enum_eq, ← map_comp_eq]
        apply congrArg List.sum; apply List.map_congr_left; intro e _
        exact (fastTermListG_eq_placeG shapeL (Or.inl rfl) [5, 7, 11, 14] rfl (fun i => by fin_cases i <;> rfl) e).symm
      rw [h1, OccCertL.total]; decide +kernel
  apply placeG_injective _ _ hplace_total
  · intro c hc
    have hcm : 1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ 8 :=
      of_decide_eq_true (List.all_eq_true.mp schedG_bounds c hc)
    let s := if isL then shapeL else shapeG
    have hL : s.depth = 3 ∨ s.depth = 4 := by cases isL <;> simp [s, shapeL, shapeG]
    have hsm : (∏ i, (s.caps i + 1)) < Coeff.base := by
      cases isL
      · exact small_shapeG
      · exact small_shapeL
    let l0 : Edge s := ⟨0, Nat.two_pow_pos _⟩
    have hsum := sum_jointGames_eq_directIE_G s hL hsm l0 (Fin c.2) (Fin (c.1 - c.2))
    simp only [Fintype.card_fin, Nat.add_sub_of_le hcm.2.1] at hsum
    rw [← hsum]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hcard_word : Fintype.card (Exponents s) = if isL then BGS_NL else BGS_NG := by
      cases isL
      · exact (Fintype.card_congr rgWordEquiv.symm).trans (Fintype.card_fin BGS_NG)
      · exact (Fintype.card_congr rlWordEquiv.symm).trans (Fintype.card_fin BGS_NL)
    have hcard_other : Fintype.card ({x : Edge s // x ≠ l0}) = 2 ^ s.depth - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hle : (∑ w : Exponents s,
        (jointGames (Fin c.2) (Fin (c.1 - c.2)) (Exponents s) ({x : Edge s // x ≠ l0} × Exponents s)
          (hitMeetsG s w) (otherMeetsG s l0 w)).card) ≤
        (if isL then BGS_NL else BGS_NG) ^ (c.1 + 1) * (2 ^ s.depth - 1) ^ (c.1 - c.2) := by
      calc _ ≤ ∑ _w : Exponents s,
              Fintype.card ((Fin c.2 → Exponents s) × (Fin (c.1 - c.2) → {x : Edge s // x ≠ l0} × Exponents s)) := by
            apply Finset.sum_le_sum; intro w _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
        _ = (if isL then BGS_NL else BGS_NG) ^ (c.1 + 1) * (2 ^ s.depth - 1) ^ (c.1 - c.2) := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
              Fintype.card_fun, Fintype.card_fin, hcard_word, hcard_other]
            rw [mul_pow]
            have hpow : (if isL then BGS_NL else BGS_NG) * (if isL then BGS_NL else BGS_NG) ^ c.2 *
                (if isL then BGS_NL else BGS_NG) ^ (c.1 - c.2) =
                (if isL then BGS_NL else BGS_NG) ^ (c.1 + 1) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            calc (if isL then BGS_NL else BGS_NG) * ((if isL then BGS_NL else BGS_NG) ^ c.2 *
                  ((2 ^ s.depth - 1) ^ (c.1 - c.2) * (if isL then BGS_NL else BGS_NG) ^ (c.1 - c.2)))
                = ((if isL then BGS_NL else BGS_NG) * (if isL then BGS_NL else BGS_NG) ^ c.2 *
                  (if isL then BGS_NL else BGS_NG) ^ (c.1 - c.2)) * (2 ^ s.depth - 1) ^ (c.1 - c.2) := by ring
              _ = _ := by rw [hpow]
    have hlt : (if isL then BGS_NL else BGS_NG) ^ (c.1 + 1) * (2 ^ s.depth - 1) ^ (c.1 - c.2) < placeBaseG := by
      have h1 : (if isL then BGS_NL else BGS_NG) ≤ 1218 := by cases isL <;> decide
      have h2 : 2 ^ s.depth - 1 ≤ 15 := by cases isL <;> decide
      calc _ ≤ 1218 ^ 9 * 15 ^ 8 := Nat.mul_le_mul
              ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
              ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
        _ < placeBaseG := by decide
    exact_mod_cast Nat.lt_of_le_of_lt hle hlt
  · intro c hc
    have hlt := of_decide_eq_true (List.all_eq_true.mp (schedG_lt_base isL) c hc)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hlt⟩

/-- Main guarded local coverage upper bound (for both `shapeG` and `shapeL`). -/
theorem guardedLocalBound (isL : Bool)
    (l : Edge (if isL then shapeL else shapeG))
    (H O : Type*) [Fintype H] [Fintype O] :
    let s := if isL then shapeL else shapeG
    let N := if isL then BGS_NL else BGS_NG
    let v := Fintype.card H
    let o := Fintype.card O
    ((∑ w : Exponents s,
        (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
          (hitMeetsG s w) (otherMeetsG s l w)).card : ℚ) /
      ((N : ℚ) ^ (v + o + 1) * ((2 ^ s.depth - 1 : Nat) : ℚ) ^ o)) ≤
      interp (f5LocalGHi isL (v + o) v) := by
  classical
  intro s N v o
  have hden_pos : (0 : ℚ) < (N : ℚ) ^ (v + o + 1) * ((2 ^ s.depth - 1 : Nat) : ℚ) ^ o := by
    cases isL <;> simp only [s, N, shapeL, shapeG, BGS_NL, BGS_NG] <;> norm_num <;> positivity
  have hcard_word : Fintype.card (Exponents s) = N := by
    cases isL
    · exact (Fintype.card_congr rgWordEquiv.symm).trans (Fintype.card_fin BGS_NG)
    · exact (Fintype.card_congr rlWordEquiv.symm).trans (Fintype.card_fin BGS_NL)
  have hcard_other : Fintype.card ({x : Edge s // x ≠ l}) = 2 ^ s.depth - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hnat_bound : (∑ w : Exponents s,
      (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
        (hitMeetsG s w) (otherMeetsG s l w)).card) ≤ N ^ (v + o + 1) * (2 ^ s.depth - 1) ^ o := by
    calc _ ≤ ∑ _w : Exponents s,
          Fintype.card ((H → Exponents s) × (O → {x : Edge s // x ≠ l} × Exponents s)) := by
            apply Finset.sum_le_sum; intro w _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
      _ = N ^ (v + o + 1) * (2 ^ s.depth - 1) ^ o := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
              Fintype.card_fun, hcard_word, hcard_other]
            rw [mul_pow]; ring
  by_cases hv : v = 0
  · have hEmpty : IsEmpty H := Fintype.card_eq_zero_iff.mp hv
    have hzero : ∀ w : Exponents s,
        (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
          (hitMeetsG s w) (otherMeetsG s l w)).card = 0 := by
      intro w; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hcov := mem_jointGames.mp hp ⟨s.depth, Nat.lt_succ_self _⟩
      rcases hcov with ⟨h, _⟩ | ⟨o', ho'⟩
      · exact hEmpty.elim h
      · simp [otherMeetsG] at ho'
    simp [hzero, interp_nonneg]
  · by_cases hm : v + o ≤ 8
    · have hmem : (v + o, v) ∈ schedG := mem_schedG_of (by omega) (by omega) hm
      have hL : s.depth = 3 ∨ s.depth = 4 := by cases isL <;> simp [s, shapeL, shapeG]
      have hsm : (∏ i, (s.caps i + 1)) < Coeff.base := by
        cases isL
        · exact small_shapeG
        · exact small_shapeL
      have hnum : ((∑ w : Exponents s,
          (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
            (hitMeetsG s w) (otherMeetsG s l w)).card : Nat) : Int) =
          ((if isL then localFractionL (v + o) v else localFractionG (v + o) v).1 : Int) := by
        rw [sum_jointGames_eq_directIE_G s hL hsm l H O]
        exact directIE_G_eq_localFraction isL (v + o, v) hmem
      have hnumQ : (∑ w : Exponents s,
          (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
            (hitMeetsG s w) (otherMeetsG s l w)).card : ℚ) =
          ((if isL then localFractionL (v + o) v else localFractionG (v + o) v).1 : ℚ) := by
        have hnat : (∑ w : Exponents s,
            (jointGames H O (Exponents s) ({x : Edge s // x ≠ l} × Exponents s)
              (hitMeetsG s w) (otherMeetsG s l w)).card) =
            (if isL then localFractionL (v + o) v else localFractionG (v + o) v).1 := by
          exact_mod_cast hnum
        exact_mod_cast hnat
      have hdenN : (if isL then localFractionL (v + o) v else localFractionG (v + o) v).2 =
          N ^ (v + o + 1) * (2 ^ s.depth - 1) ^ o := by
        have hd := of_decide_eq_true (List.all_eq_true.mp (localFraction_den_eq isL) (v + o, v) hmem)
        simp only [Nat.add_sub_cancel_left] at hd
        cases isL <;> exact hd
      have hdenQ : ((if isL then localFractionL (v + o) v else localFractionG (v + o) v).2 : ℚ) =
          (N : ℚ) ^ (v + o + 1) * ((2 ^ s.depth - 1 : Nat) : ℚ) ^ o := by
        exact_mod_cast hdenN
      rw [hnumQ, ← hdenQ]
      have hr2_pos : 0 < (if isL then localFractionL (v + o) v else localFractionG (v + o) v).2 := by
        rw [hdenN]; cases isL <;> simp only [s, N, shapeL, shapeG, BGS_NL, BGS_NG] <;> norm_num <;> positivity
      unfold f5LocalGHi interp
      have hle1 : ((if isL then localFractionL (v + o) v else localFractionG (v + o) v).1 : ℚ) /
          ((if isL then localFractionL (v + o) v else localFractionG (v + o) v).2 : ℚ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hr2_pos), ← hnumQ, hdenQ]
        exact_mod_cast hnat_bound
      rcases le_total unit (ceilDiv (unit * (if isL then localFractionL (v + o) v else localFractionG (v + o) v).1)
          (if isL then localFractionL (v + o) v else localFractionG (v + o) v).2) with hmin | hmin
      · rw [min_eq_left hmin, div_self unit_pos.ne']; exact hle1
      · rw [min_eq_right hmin]
        have hc := ceilDiv_spec (unit * (if isL then localFractionL (v + o) v else localFractionG (v + o) v).1)
          (if isL then localFractionL (v + o) v else localFractionG (v + o) v).2 hr2_pos
        have h1 := div_le_div_of_nonneg_right hc unit_pos.le
        refine le_trans (le_of_eq ?_) h1
        push_cast; field_simp [unit_pos.ne']
    · have hhi : f5LocalGHi isL (v + o) v = unit := by
        have hm9 : 8 < v + o := by omega
        have hfrac : (if isL then localFractionL (v + o) v else localFractionG (v + o) v) = (1, 1) := by
          have ⟨hg, hl⟩ := localFraction_of_gt8 (v + o) v hm9 hv
          cases isL
          · simpa using hg
          · simpa using hl
        unfold f5LocalGHi; rw [hfrac]; decide
      rw [hhi, interp, div_self unit_pos.ne', div_le_one hden_pos]
      exact_mod_cast hnat_bound

/-! ### Guardless Model E Coverage Counting (`hitMeetsGL`, `otherMeetsGL`, `guardlessLocalBound`) -/

def shapeMissGL (s : GuardlessShape) (e : GLCoordinate s → Nat) (S : Finset (GLCoordinate s)) (dCut : Nat) : Nat :=
  if _h : ∃ j ∈ S, j.val = dCut then 0
  else Coeff.coeff s.weight (∏ i : GLCoordinate s, Coeff.geom (if i ∈ S ∧ i.val < dCut then e i else s.caps i + 1))

def pairAD_GL (s : GuardlessShape) (e : GLCoordinate s → Nat) (S : Finset (GLCoordinate s)) : Nat × Nat :=
  (shapeMissGL s e S 4,
   ∑ j : Fin 4, 2 ^ (3 - j.val) * shapeMissGL s e S j.val)

theorem shapeMissList_eq_GL (caps : Fin 4 → Nat) (weight : Nat) (capsL : List Nat)
    (hlen : capsL.length = 4) (hcaps : ∀ i : Fin 4, capsL.getD i.val 0 = caps i)
    (e : Fin 4 → Nat) (mask dCut : Nat) :
    shapeMissList capsL weight (List.ofFn e) mask dCut =
      shapeMissGL ⟨4, caps, weight⟩ e (finsetOfMask mask) dCut := by
  classical
  unfold shapeMissList shapeMissGL
  have hcond : (dCut < capsL.length && ((mask &&& (1 <<< dCut)) != 0)) = true ↔
      ∃ j ∈ finsetOfMask (n := 4) mask, j.val = dCut := by
    rw [hlen, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, hbit⟩; exact ⟨⟨dCut, hlt⟩, (mem_finsetOfMask mask _).mpr hbit, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, (mem_finsetOfMask mask j).mp hj⟩
  by_cases hc : ∃ j ∈ finsetOfMask (n := 4) mask, j.val = dCut
  · rw [if_pos (hcond.mpr hc), dif_pos hc]
  · rw [if_neg (mt hcond.mp hc), dif_neg hc]
    congr 1; rw [hlen]
    have hcongr : ∀ (l : List Nat) (init : Nat), (∀ i ∈ l, i < 4) →
        l.foldl (fun acc i =>
          let b := if ((mask &&& (1 <<< i)) != 0) && i < dCut then (List.ofFn e).getD i 0 else capsL.getD i 0 + 1
          acc * Coeff.geom b) init =
        l.foldl (fun acc i =>
          acc * (if h : i < 4 then
            Coeff.geom (if (⟨i, h⟩ : Fin 4) ∈ finsetOfMask mask ∧ i < dCut then e ⟨i, h⟩ else caps ⟨i, h⟩ + 1)
          else 1)) init := by
      intro l; induction l with
      | nil => intros; rfl
      | cons x xs ih =>
        intro init hall
        have hx : x < 4 := hall x (List.mem_cons_self ..)
        simp only [List.foldl_cons, dif_pos hx]
        have hof : (List.ofFn e).getD x 0 = e ⟨x, hx⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hx]; rfl
        have hcp : capsL.getD x 0 = caps ⟨x, hx⟩ := hcaps ⟨x, hx⟩
        have heq_b : (if ((mask &&& (1 <<< x)) != 0) && x < dCut then (List.ofFn e).getD x 0 else capsL.getD x 0 + 1) =
            (if (⟨x, hx⟩ : Fin 4) ∈ finsetOfMask mask ∧ x < dCut then e ⟨x, hx⟩ else caps ⟨x, hx⟩ + 1) := by
          by_cases h1 : ((mask &&& (1 <<< x)) != 0) = true <;> by_cases h2 : x < dCut <;>
            simp only [h1, h2, mem_finsetOfMask, hof, hcp, decide_true, decide_false,
              Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
              and_self, and_false, false_and, ↓reduceIte]
        rw [heq_b]
        exact ih _ (fun y hy => hall y (List.mem_cons_of_mem x hy))
    dsimp only
    congr 1
    rw [hcongr _ 1 (fun i hi => List.mem_range.mp hi)]
    exact foldl_mul_eq_prod (fun i : Fin 4 =>
      Coeff.geom (if i ∈ finsetOfMask mask ∧ i.val < dCut then e i else caps i + 1))

theorem pairADListGL_eq (caps : Fin 4 → Nat) (weight : Nat) (capsL : List Nat)
    (hlen : capsL.length = 4) (hcaps : ∀ i : Fin 4, capsL.getD i.val 0 = caps i)
    (e : Fin 4 → Nat) (mask : Nat) :
    pairADListGL capsL weight (List.ofFn e) mask =
      pairAD_GL ⟨4, caps, weight⟩ e (finsetOfMask mask) := by
  unfold pairADListGL pairAD_GL
  refine Prod.ext (shapeMissList_eq_GL caps weight capsL hlen hcaps e mask 4) ?_
  dsimp only
  have hfold : ∀ (m : Nat),
      (List.range m).foldl (fun acc j => acc + (1 <<< (3 - j)) * shapeMissList capsL weight (List.ofFn e) mask j) 0 =
        ∑ j ∈ Finset.range m, 2 ^ (3 - j) * shapeMissList capsL weight (List.ofFn e) mask j := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ (n := m), List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih, Nat.shiftLeft_eq, one_mul]
  rw [hfold, ← Fin.sum_univ_eq_sum_range _ 4]
  apply Finset.sum_congr rfl; intro j _
  rw [shapeMissList_eq_GL caps weight capsL hlen hcaps e mask j.val]

def hitMeetsGL (caps : Fin 4 → Nat) (weight : Nat)
    (w : RankedWords.Word caps weight) (a : RankedWords.Word caps weight) (d : Fin 4) : Prop :=
  w.val d ≤ a.val d

def otherMeetsGL (caps : Fin 4 → Nat) (weight : Nat) (l : Fin 16)
    (w : RankedWords.Word caps weight)
    (o : {x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) (d : Fin 4) : Prop :=
  inSibBlock d l o.1.val ∨ (inSameSubtree d l o.1.val ∧ w.val d ≤ o.2.val d)

theorem card_allMiss_hitMeetsGL (caps : Fin 4 → Nat) (weight : Nat)
    (hsmall : (∏ i, (caps i + 1)) < Coeff.base)
    (w : RankedWords.Word caps weight) (S : Finset (Fin 4)) :
    (allMiss (hitMeetsGL caps weight w) S).card = (pairAD_GL ⟨4, caps, weight⟩ w.val S).1 := by
  classical
  unfold pairAD_GL shapeMissGL
  dsimp only
  have hno : ¬ ∃ j ∈ S, j.val = 4 := by rintro ⟨j, _, hj⟩; have := j.isLt; omega
  rw [dif_neg hno]
  have heq : allMiss (hitMeetsGL caps weight w) S =
      boundedWords caps weight (fun j => if j ∈ S ∧ j.val < 4 then w.val j else caps j + 1) := by
    ext a
    rw [mem_allMiss (a := a)]
    simp only [boundedWords, hitMeetsGL, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j; by_cases hj : j ∈ S
      · simp [hj, j.isLt]; have := h j hj; omega
      · simp [hj]; have := a.property.1 j; omega
    · intro h j hj; have := h j; simp [hj, j.isLt] at this; omega
  rw [heq]
  refine card_boundedWords caps weight hsmall _ (fun j => ?_)
  split_ifs
  · exact Nat.le_succ_of_le (w.property.1 j)
  · exact le_rfl

theorem card_allMiss_otherMeetsGL (caps : Fin 4 → Nat) (weight : Nat)
    (hsmall : (∏ i, (caps i + 1)) < Coeff.base)
    (l : Fin 16) (w : RankedWords.Word caps weight) (S : Finset (Fin 4)) :
    (allMiss (otherMeetsGL caps weight l w) S).card = (pairAD_GL ⟨4, caps, weight⟩ w.val S).2 := by
  classical
  have hpart : allMiss (otherMeetsGL caps weight l w) S =
      Finset.univ.biUnion (fun d : Fin 4 =>
        (Finset.univ.filter fun x : {x : Fin 16 // x ≠ l} => inSibBlock d l x.val) ×ˢ
        (Finset.univ.filter fun a : RankedWords.Word caps weight =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧
          ∀ j : Fin 4, a.val j < (if j ∈ S ∧ j.val < d.val then w.val j else caps j + 1))) := by
    ext ⟨x, a⟩
    rw [mem_allMiss (a := (x, a))]
    simp only [otherMeetsGL, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_product]
    constructor
    · intro h
      let d := divDepth4 l x.val
      have hd : inSibBlock d l x.val := divDepth4_spec l x.val x.property
      refine ⟨d, hd, ?_, ?_⟩
      · rintro ⟨j, hj, hjd⟩
        apply h j hj; left; exact Fin.ext hjd ▸ hd
      · intro j
        by_cases hc : j ∈ S ∧ j.val < d.val
        · rw [if_pos hc]
          have hsame := divDepth_before_gl l x.val d j hd hc.2
          by_contra hge; apply h j hc.1; right; exact ⟨hsame, by omega⟩
        · rw [if_neg hc]; exact Nat.lt_succ_of_le (a.property.1 j)
    · rintro ⟨d, hd, hno, ha⟩ j hj
      rcases lt_trichotomy j.val d.val with hlt | heq | hgt
      · have hsame := divDepth_before_gl l x.val d j hd hlt
        have hnsib := divDepth_not_both_gl l x.val j hsame
        have hw := ha j; rw [if_pos ⟨hj, hlt⟩] at hw
        rintro (h1 | ⟨_, h2⟩)
        · exact hnsib h1
        · omega
      · exact absurd ⟨j, hj, heq⟩ hno
      · have hne := divDepth_after_gl l x.val d j hd hgt
        rintro (h1 | ⟨h2, _⟩)
        · exact hne.1 h1
        · exact hne.2 h2
  rw [hpart, Finset.card_biUnion]
  · unfold pairAD_GL; dsimp only
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.card_product]
    have hcardX : (Finset.univ.filter fun x : {x : Fin 16 // x ≠ l} => inSibBlock d l x.val).card =
        2 ^ (3 - d.val) := by
      conv_rhs => rw [← sibBlock_card l d]
      unfold sibBlockFinset
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro x hx
        have hs := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x, inSibBlock_ne l x d hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
    rw [hcardX]; congr 1
    unfold shapeMissGL
    by_cases hno : ∃ j ∈ S, j.val = d.val
    · rw [dif_pos hno]; simp [hno]
    · rw [dif_neg hno]
      have hf : (Finset.univ.filter fun a : RankedWords.Word caps weight =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧
          ∀ j : Fin 4, a.val j < (if j ∈ S ∧ j.val < d.val then w.val j else caps j + 1)) =
        boundedWords caps weight (fun j => if j ∈ S ∧ j.val < d.val then w.val j else caps j + 1) := by
        unfold boundedWords; ext a; simp [hno]
      rw [hf]
      refine card_boundedWords caps weight hsmall _ (fun j => ?_)
      split_ifs
      · exact Nat.le_succ_of_le (w.property.1 j)
      · exact le_rfl
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    exact hne ((divDepth4_unique l p.1.val d₁ h1).symm.trans (divDepth4_unique l p.1.val d₂ h2))

private theorem sum_svo_core (caps : Fin 4 → Nat) (weight N : Nat) (capsL : List Nat)
    (digs : Nat → List Nat) (hlen : capsL.length = 4)
    (hcaps : ∀ i : Fin 4, capsL.getD i.val 0 = caps i)
    (henum : (RankedWords.enumerate caps weight).map List.ofFn = (List.range N).map digs)
    (hcard : Fintype.card (RankedWords.Word caps weight) = N)
    (hsmall : (∏ i, (caps i + 1)) < Coeff.base)
    (hNle : N ≤ 375) (is0 : Bool) (mask : Nat) (hmask : mask < 16)
    (htot : rangeBatchGL capsL weight digs mask 0 N = placeGL schedGL (fun c => sVoTable is0 mask c.1 c.2)) :
    ∀ c ∈ schedGL,
      (∑ w : RankedWords.Word caps weight,
        (pairAD_GL ⟨4, caps, weight⟩ w.val (finsetOfMask mask)).1 ^ c.1 *
        (pairAD_GL ⟨4, caps, weight⟩ w.val (finsetOfMask mask)).2 ^ c.2) =
      sVoTable is0 mask c.1 c.2 := by
  classical
  let s : GuardlessShape := ⟨4, caps, weight⟩
  let S : Finset (Fin 4) := finsetOfMask mask
  have hsum_enum (c : Cell) :
      (∑ w : RankedWords.Word caps weight, (pairAD_GL s w.val S).1 ^ c.1 * (pairAD_GL s w.val S).2 ^ c.2) =
        ((RankedWords.enumerate caps weight).map fun e =>
          (pairAD_GL s e S).1 ^ c.1 * (pairAD_GL s e S).2 ^ c.2).sum := by
    have heq_sum : (∑ w : RankedWords.Word caps weight, (pairAD_GL s w.val S).1 ^ c.1 * (pairAD_GL s w.val S).2 ^ c.2) =
        ∑ e ∈ (RankedWords.enumerate caps weight).toFinset,
          (pairAD_GL s e S).1 ^ c.1 * (pairAD_GL s e S).2 ^ c.2 := by
      refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
      · intro w _; rw [List.mem_toFinset, RankedWords.valid]; exact w.property
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he; rw [List.mem_toFinset, RankedWords.valid] at he; exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [heq_sum]
    have hnodup : (RankedWords.enumerate caps weight).Nodup := (List.Nat.nodup_antidiagonalTuple _ _).filter _
    exact List.sum_toFinset _ hnodup
  have hplace_eq :
      placeGL schedGL (fun c => ∑ w : RankedWords.Word caps weight, (pairAD_GL s w.val S).1 ^ c.1 * (pairAD_GL s w.val S).2 ^ c.2) =
        placeGL schedGL (fun c => sVoTable is0 mask c.1 c.2) := by
    have h1 : placeGL schedGL (fun c => ∑ w : RankedWords.Word caps weight, (pairAD_GL s w.val S).1 ^ c.1 * (pairAD_GL s w.val S).2 ^ c.2) =
        ((RankedWords.enumerate caps weight).map fun e =>
          glBandHorner (pairAD_GL s e S).1 (pairAD_GL s e S).2 [0, 1, 2, 3, 4, 5, 6]).sum := by
      have hf : (fun c => ∑ w : RankedWords.Word caps weight, (pairAD_GL s w.val S).1 ^ c.1 * (pairAD_GL s w.val S).2 ^ c.2) =
          (fun c => ((RankedWords.enumerate caps weight).map fun e =>
            glMonomial (pairAD_GL s e S).1 (pairAD_GL s e S).2 c).sum) := by
        funext c; exact hsum_enum c
      rw [hf, placeGL_list_sum]
      apply congrArg List.sum; apply List.map_congr_left; intro e _
      have hsgl : schedGL = glBands [0, 1, 2, 3, 4, 5, 6] := rfl
      rw [hsgl]
      exact glBand_horner _ _ [0, 1, 2, 3, 4, 5, 6]
    have hrb : ((RankedWords.enumerate caps weight).map fun e =>
          glBandHorner (pairAD_GL s e S).1 (pairAD_GL s e S).2 [0, 1, 2, 3, 4, 5, 6]).sum =
        rangeBatchGL capsL weight digs mask 0 N := by
      unfold rangeBatchGL
      rw [show List.range' 0 N 1 = List.range N from by simp [List.range_eq_range'],
        map_comp_eq, ← henum, ← map_comp_eq]
      apply congrArg List.sum; apply List.map_congr_left; intro e _
      dsimp only [fastTermListGL]
      rw [pairADListGL_eq caps weight capsL hlen hcaps e mask]
    rw [h1, hrb, htot]
  apply placeGL_injective _ _ hplace_eq
  · intro c hc
    have hcm : c.1 + c.2 ≤ 6 := of_decide_eq_true (List.all_eq_true.mp schedGL_bounds c hc)
    have hle : (∑ w : RankedWords.Word caps weight, (pairAD_GL s w.val S).1 ^ c.1 * (pairAD_GL s w.val S).2 ^ c.2) ≤
        N ^ (c.1 + c.2 + 1) * 15 ^ c.2 := by
      have ha (w : RankedWords.Word caps weight) : (pairAD_GL s w.val S).1 ≤ N := by
        rw [← card_allMiss_hitMeetsGL caps weight hsmall w S]
        exact (Finset.card_le_univ _).trans_eq (Finset.card_univ.trans hcard)
      have hd (w : RankedWords.Word caps weight) : (pairAD_GL s w.val S).2 ≤ 15 * N := by
        let l0 : Fin 16 := 0
        rw [← card_allMiss_otherMeetsGL caps weight hsmall l0 w S]
        have hcard_other : Fintype.card ({x : Fin 16 // x ≠ l0}) = 15 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        exact (Finset.card_le_univ _).trans_eq (by
          rw [Fintype.card_prod, hcard_other, hcard])
      calc _ ≤ ∑ _w : RankedWords.Word caps weight, N ^ c.1 * (15 * N) ^ c.2 := by
            apply Finset.sum_le_sum; intro w _
            exact Nat.mul_le_mul (Nat.pow_le_pow_left (ha w) _) (Nat.pow_le_pow_left (hd w) _)
        _ = N ^ (c.1 + c.2 + 1) * 15 ^ c.2 := by
            rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_pow]; ring
    have hlt : N ^ (c.1 + c.2 + 1) * 15 ^ c.2 < placeBaseGL := by
      calc _ ≤ 375 ^ 7 * 15 ^ 6 := Nat.mul_le_mul
              ((Nat.pow_le_pow_left hNle _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
              (Nat.pow_le_pow_right (by decide) (by omega))
        _ < placeBaseGL := by decide
    exact Nat.lt_of_le_of_lt hle hlt
  · intro c hc
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (svo_lt_base is0) mask (List.mem_range.mpr hmask)) c hc)

theorem sum_svo_eq_0 (mask : Nat) (hmask : mask < 16) :
    ∀ c ∈ schedGL,
      (∑ w : RankedWords.Word r0Caps 12,
        (pairAD_GL shape0 w.val (finsetOfMask mask)).1 ^ c.1 *
        (pairAD_GL shape0 w.val (finsetOfMask mask)).2 ^ c.2) =
      sVoTable true mask c.1 c.2 := by
  refine sum_svo_core r0Caps 12 BGS_N0 [6, 9, 10, 9] r0Digits rfl (fun i => by fin_cases i <;> rfl)
    r0_enum_eq ((Fintype.card_congr r0WordEquiv.symm).trans (Fintype.card_fin BGS_N0))
    small_shape0 (by decide) true mask hmask ?_
  interval_cases mask
  · rw [OccCert0.total_0]; decide +kernel
  · rw [OccCert0.total_1]; decide +kernel
  · rw [OccCert0.total_2]; decide +kernel
  · rw [OccCert0.total_3]; decide +kernel
  · rw [OccCert0.total_4]; decide +kernel
  · rw [OccCert0.total_5]; decide +kernel
  · rw [OccCert0.total_6]; decide +kernel
  · rw [OccCert0.total_7]; decide +kernel
  · rw [OccCert0.total_8]; decide +kernel
  · rw [OccCert0.total_9]; decide +kernel
  · rw [OccCert0.total_10]; decide +kernel
  · rw [OccCert0.total_11]; decide +kernel
  · rw [OccCert0.total_12]; decide +kernel
  · rw [OccCert0.total_13]; decide +kernel
  · rw [OccCert0.total_14]; decide +kernel
  · rw [OccCert0.total_15]; decide +kernel

theorem sum_svo_eq_GL (mask : Nat) (hmask : mask < 16) :
    ∀ c ∈ schedGL,
      (∑ w : RankedWords.Word rglCaps 11,
        (pairAD_GL shapeGL w.val (finsetOfMask mask)).1 ^ c.1 *
        (pairAD_GL shapeGL w.val (finsetOfMask mask)).2 ^ c.2) =
      sVoTable false mask c.1 c.2 := by
  refine sum_svo_core rglCaps 11 BGS_NGL [7, 8, 8, 4] rglDigits rfl (fun i => by fin_cases i <;> rfl)
    rgl_enum_eq ((Fintype.card_congr rglWordEquiv.symm).trans (Fintype.card_fin BGS_NGL))
    small_shapeGL (by decide) false mask hmask ?_
  interval_cases mask
  · rw [OccCertGL.total_0]; decide +kernel
  · rw [OccCertGL.total_1]; decide +kernel
  · rw [OccCertGL.total_2]; decide +kernel
  · rw [OccCertGL.total_3]; decide +kernel
  · rw [OccCertGL.total_4]; decide +kernel
  · rw [OccCertGL.total_5]; decide +kernel
  · rw [OccCertGL.total_6]; decide +kernel
  · rw [OccCertGL.total_7]; decide +kernel
  · rw [OccCertGL.total_8]; decide +kernel
  · rw [OccCertGL.total_9]; decide +kernel
  · rw [OccCertGL.total_10]; decide +kernel
  · rw [OccCertGL.total_11]; decide +kernel
  · rw [OccCertGL.total_12]; decide +kernel
  · rw [OccCertGL.total_13]; decide +kernel
  · rw [OccCertGL.total_14]; decide +kernel
  · rw [OccCertGL.total_15]; decide +kernel

/-- Main guardless Model E local coverage upper bound (for both `shape0` and `shapeGL`). -/
theorem guardlessLocalBound (is0 : Bool) (l : Fin 16)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    let caps := if is0 then r0Caps else rglCaps
    let weight := if is0 then 12 else 11
    let N := if is0 then BGS_N0 else BGS_NGL
    let v := Fintype.card H
    let o := Fintype.card O
    let u := Fintype.card U
    ((∑ w : RankedWords.Word caps weight,
        (jointGames3 H O U (RankedWords.Word caps weight)
          ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
          (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
          (crossCoversBlock l)).card : ℚ) /
      ((N : ℚ) ^ (v + o + 1) * (15 : ℚ) ^ (o + u))) ≤
      interp (f5LocalGLHi is0 v o u) := by
  classical
  intro caps weight N v o u
  have hden_pos : (0 : ℚ) < (N : ℚ) ^ (v + o + 1) * (15 : ℚ) ^ (o + u) := by
    cases is0 <;> simp only [N, BGS_N0, BGS_NGL] <;> positivity
  have hsm : (∏ i, (caps i + 1)) < Coeff.base := by
    cases is0
    · exact small_shapeGL
    · exact small_shape0
  have hcard_word : Fintype.card (RankedWords.Word caps weight) = N := by
    cases is0
    · exact (Fintype.card_congr rglWordEquiv.symm).trans (Fintype.card_fin BGS_NGL)
    · exact (Fintype.card_congr r0WordEquiv.symm).trans (Fintype.card_fin BGS_N0)
  have hcard_other : Fintype.card ({x : Fin 16 // x ≠ l}) = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  by_cases hcut : v + o ≤ 6 ∧ u ≤ 18
  · have hmem : (v, o) ∈ schedGL := mem_schedGL_of hcut.1
    have hnum_eq : ((∑ w : RankedWords.Word caps weight,
        (jointGames3 H O U (RankedWords.Word caps weight)
          ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
          (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
          (crossCoversBlock l)).card : Nat) : Int) = locGLNum is0 v o u := by
      rw [Nat.cast_sum]
      have hper (w : RankedWords.Word caps weight) :
          ((jointGames3 H O U (RankedWords.Word caps weight)
            ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
            (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
            (crossCoversBlock l)).card : Int) =
          ∑ mask ∈ Finset.range 16,
            let pop := (List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
            let sg : Int := if pop % 2 = 1 then -1 else 1
            sg * ((pCrossL4Arr.getD (mask * 19 + u) 0 : Int) *
              (((pairAD_GL ⟨4, caps, weight⟩ w.val (finsetOfMask mask)).1 ^ v *
                (pairAD_GL ⟨4, caps, weight⟩ w.val (finsetOfMask mask)).2 ^ o : Nat) : Int)) := by
        rw [jointGames3_card, sum_powerset_eq_range_mask 4 (Or.inl rfl)]
        apply Finset.sum_congr rfl; intro mask hmask
        have hm16 : mask < 16 := Finset.mem_range.mp hmask
        have hcross (instF : Fintype (U → {x : Fin 16 // x ≠ l}))
            (instD : DecidablePred fun f : U → {x : Fin 16 // x ≠ l} =>
              ∀ i ∈ finsetOfMask (n := 4) mask, ¬ crossCoversBlock l f i) :
            (@Finset.filter _ _ instD (@Finset.univ _ instF)).card =
            (pCrossL4DP (maskOfFinset4 (finsetOfMask mask)) 18).getD u 0 := by
          convert card_nonSurj_L4 (U := U) l (finsetOfMask mask) 18 hcut.2
        have harr : (pCrossL4DP mask 18).getD u 0 = pCrossL4Arr.getD (mask * 19 + u) 0 := by
          have h1 := List.all_eq_true.mp pCrossL4DP_eq_arr mask (List.mem_range.mpr hm16)
          have h2 := List.all_eq_true.mp h1 u (List.mem_range.mpr (by omega))
          exact of_decide_eq_true h2
        rw [card_allMiss_hitMeetsGL caps weight hsm, card_allMiss_otherMeetsGL caps weight hsm,
          hcross _ _, maskOfFinset4_eq,
          maskOfFinset_finsetOfMask_4 ⟨mask, hm16⟩, harr,
          finsetOfMask_card_eq_pop_4 ⟨mask, hm16⟩]
        set p := (List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
        have hsg : (-1 : Int) ^ p = if p % 2 = 1 then -1 else 1 := by
          rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk]; simp [show (k + k) % 2 = 0 by omega, ← two_mul, pow_mul]
          · rw [hk]; simp [show (2 * k + 1) % 2 = 1 by omega, pow_succ, pow_mul]
        rw [hsg]; push_cast; ring
      simp_rw [hper]
      rw [Finset.sum_comm]
      unfold locGLNum
      apply Finset.sum_congr rfl; intro mask hmask
      have hm16 : mask < 16 := Finset.mem_range.mp hmask
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2; rw [← Nat.cast_sum]
      cases is0
      · exact congrArg Nat.cast (sum_svo_eq_GL mask hm16 (v, o) hmem)
      · exact congrArg Nat.cast (sum_svo_eq_0 mask hm16 (v, o) hmem)
    have hnumQ : (∑ w : RankedWords.Word caps weight,
        (jointGames3 H O U (RankedWords.Word caps weight)
          ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
          (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
          (crossCoversBlock l)).card : ℚ) = (locGLNum is0 v o u : ℚ) := by
      have hcast : ((∑ w : RankedWords.Word caps weight,
          (jointGames3 H O U (RankedWords.Word caps weight)
            ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
            (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
            (crossCoversBlock l)).card : Nat) : ℚ) = (locGLNum is0 v o u : ℚ) := by
        exact_mod_cast hnum_eq
      simpa [Nat.cast_sum] using hcast
    rw [hnumQ]
    have hden_eq : (locGLDen is0 v o u : ℚ) = (N : ℚ) ^ (v + o + 1) * (15 : ℚ) ^ (o + u) := by
      unfold locGLDen; cases is0 <;> push_cast <;> rfl
    rw [← hden_eq]
    exact locGLHi_spec is0 hcut.1 hcut.2
  · have hhi : f5LocalGLHi is0 v o u = unit := by
      unfold f5LocalGLHi; rw [if_neg hcut]
    rw [hhi, interp, div_self unit_pos.ne', div_le_one hden_pos]
    have hnat : (∑ w : RankedWords.Word caps weight,
        (jointGames3 H O U (RankedWords.Word caps weight)
          ({x : Fin 16 // x ≠ l} × RankedWords.Word caps weight) {x : Fin 16 // x ≠ l}
          (hitMeetsGL caps weight w) (otherMeetsGL caps weight l w)
          (crossCoversBlock l)).card) ≤ N ^ (v + o + 1) * 15 ^ (o + u) := by
      calc _ ≤ ∑ _w : RankedWords.Word caps weight,
            Fintype.card (((H → RankedWords.Word caps weight) ×
              (O → {x : Fin 16 // x ≠ l} × RankedWords.Word caps weight)) × (U → {x : Fin 16 // x ≠ l})) := by
              apply Finset.sum_le_sum; intro w _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
        _ = N ^ (v + o + 1) * 15 ^ (o + u) := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
                Fintype.card_fun, hcard_word, hcard_other]
              rw [mul_pow, pow_add]; ring
    exact_mod_cast hnat

end ShrincsGolfCandidate.F5_2871.OccCert
