import ShrincsGolfCandidate.F5_2871.OccComplete
import ShrincsGolfCandidate.F5_2871.Rates

/-!
# F5_2871 List-History BGS Coverage and Exact `rLo` Probability Bridge

Defines `bgsCoveredList (hist : List HMsgDecoded) (t : HMsgDecoded)` matching `OccFirewall.bgsCovered`
restricted to history entries with `d.pos = t.pos`, proves subset monotonicity, and bridges
`OccComplete.f5_coverage_gate_le` + `BgsCode.card_hmsgAccept_fiber` to:
```
∀ n ≤ 2^40,
  Pr[hmsgAccept x = true ∧ bgsCoveredList hist (decodeHMsg x) |
    hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded)); x ← $ᵗ BitVec 256] ≤ Rates.rLo.
```
-/

namespace ShrincsGolfCandidate.F5_2871.BgsCover

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccFirewall OccComplete Rates
open scoped ENNReal BigOperators
open Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! ### List-history BGS coverage predicate (restricted to `d.pos = t.pos`) -/

def KnownRevList (hist : List HMsgDecoded) (pos : Position) : Nat → Owner → Prop
  | 0, ow => ∃ d ∈ hist, d.pos = pos ∧ bgsOwner d ⟨11, by decide⟩ = ow
  | k + 1, ow =>
    if k + 1 = 6 then
      ∃ d ∈ hist, d.pos = pos ∧ bgsOwner d ⟨5, by decide⟩ = ow
    else if hlt : k + 1 ≤ 11 then
      (∃ d ∈ hist, d.pos = pos ∧ bgsOwner d ⟨11 - (k + 1), by unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, KnownRevList hist pos k (ow.shift y))
    else False

def KnownList (hist : List HMsgDecoded) (pos : Position) (r : Fin BGS_ROUNDS) (ow : Owner) : Prop :=
  KnownRevList hist pos (11 - r.val) ow

def coveredGuardedGList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ j : Coordinate shapeG,
    ∃ d ∈ hist, d.pos = t.pos ∧
      bgsOwner d ⟨5, by decide⟩ = bgsOwner t ⟨5, by decide⟩ ∧
      priorMeets (shape := shapeG)
        ⟨⟨0, by decide⟩, bgsOwner t ⟨5, by decide⟩, t.edges11 ⟨5, by decide⟩, rgWordEquiv t.rkG5⟩
        ⟨⟨0, by decide⟩, bgsOwner d ⟨5, by decide⟩, d.edges11 ⟨5, by decide⟩, rgWordEquiv d.rkG5⟩ j

def coveredGuardedLList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ j : Coordinate shapeL,
    ∃ d ∈ hist, d.pos = t.pos ∧
      bgsOwner d ⟨11, by decide⟩ = bgsOwner t ⟨11, by decide⟩ ∧
      priorMeets (shape := shapeL)
        ⟨⟨0, by decide⟩, bgsOwner t ⟨11, by decide⟩, t.edge11, rlWordEquiv t.rkL⟩
        ⟨⟨0, by decide⟩, bgsOwner d ⟨11, by decide⟩, d.edge11, rlWordEquiv d.rkL⟩ j

def coveredGLPhysList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  ∀ (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4),
    (∃ h ∈ hist, h.pos = t.pos ∧
      bgsOwner h ⟨r.val, by unfold BGS_ROUNDS; omega⟩ = bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
      priorMeetsGL (t.edges11 r) (bgsWordGL t r hr5) (h.edges11 r) (bgsWordGL h r hr5) d) ∨
    (∀ x : Nibble, inSibBlock d (t.edges11 r) x →
      KnownList hist t.pos ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
        ((bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift x))

def bgsCoveredList (hist : List HMsgDecoded) (t : HMsgDecoded) : Prop :=
  coveredGuardedGList hist t ∧ coveredGuardedLList hist t ∧ coveredGLPhysList hist t

/-! ### Subset monotonicity -/

theorem knownRevList_mono {a b : List HMsgDecoded} (sub : a ⊆ b) {pos : Position} :
    ∀ k ow, KnownRevList a pos k ow → KnownRevList b pos k ow
  | 0, _, ⟨d, hd, hpos, ho⟩ => ⟨d, sub hd, hpos, ho⟩
  | k + 1, ow, h => by
    unfold KnownRevList at h ⊢
    split_ifs at h ⊢
    · obtain ⟨d, hd, hpos, ho⟩ := h; exact ⟨d, sub hd, hpos, ho⟩
    · rcases h with ⟨d, hd, hpos, ho⟩ | hall
      · exact Or.inl ⟨d, sub hd, hpos, ho⟩
      · exact Or.inr fun y => knownRevList_mono sub k _ (hall y)

theorem knownList_mono {a b : List HMsgDecoded} (sub : a ⊆ b) {pos : Position}
    {r : Fin BGS_ROUNDS} {ow : Owner} (h : KnownList a pos r ow) : KnownList b pos r ow :=
  knownRevList_mono sub _ ow h

theorem bgsCoveredList_mono {a b : List HMsgDecoded} (sub : a ⊆ b) {t : HMsgDecoded}
    (h : bgsCoveredList a t) : bgsCoveredList b t := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; obtain ⟨d, hd, hrest⟩ := h.1 j; exact ⟨d, sub hd, hrest⟩
  · intro j; obtain ⟨d, hd, hrest⟩ := h.2.1 j; exact ⟨d, sub hd, hrest⟩
  · intro r hr5 d
    rcases h.2.2 r hr5 d with ⟨x, hx, hrest⟩ | hall
    · exact Or.inl ⟨x, sub hx, hrest⟩
    · exact Or.inr fun y hy => knownList_mono sub (hall y hy)

/-! ### Equivalence with `OccFirewall.bgsCovered` on matching-position slice -/

theorem knownRevList_ofFn_iff {n : Nat} (f : Fin n → HMsgDecoded) (pos : Position) :
    ∀ k ow, KnownRevList (List.ofFn f) pos k ow ↔
      KnownRev (fun i : {j : Fin n // (f j).pos = pos} => f i.val) k ow
  | 0, ow => by
    simp only [KnownRevList, KnownRev, List.mem_ofFn, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hpos, ho⟩; exact ⟨⟨i, hpos⟩, ho⟩
    · rintro ⟨⟨i, hpos⟩, ho⟩; exact ⟨f i, ⟨i, rfl⟩, hpos, ho⟩
  | k + 1, ow => by
    unfold KnownRevList KnownRev
    split_ifs
    · simp only [List.mem_ofFn, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hpos, ho⟩; exact ⟨⟨i, hpos⟩, ho⟩
      · rintro ⟨⟨i, hpos⟩, ho⟩; exact ⟨f i, ⟨i, rfl⟩, hpos, ho⟩
    · apply or_congr
      · simp only [List.mem_ofFn, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, hpos, ho⟩; exact ⟨⟨i, hpos⟩, ho⟩
        · rintro ⟨⟨i, hpos⟩, ho⟩; exact ⟨f i, ⟨i, rfl⟩, hpos, ho⟩
      · exact forall_congr' fun y => knownRevList_ofFn_iff f pos k (ow.shift y)
    · exact Iff.rfl

theorem bgsCoveredList_ofFn_iff {n : Nat} (f : Fin n → HMsgDecoded) (t : HMsgDecoded) :
    bgsCoveredList (List.ofFn f) t ↔
      OccFirewall.bgsCovered (fun i : {j : Fin n // (f j).pos = t.pos} => f i.val) t := by
  unfold bgsCoveredList coveredGuardedGList coveredGuardedLList coveredGLPhysList
    OccFirewall.bgsCovered coveredGuardedG coveredGuardedL coveredGLPhys
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply forall_congr'; intro j
    simp only [List.mem_ofFn, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hpos, ho, hm⟩; exact ⟨⟨i, hpos⟩, ho, hm⟩
    · rintro ⟨⟨i, hpos⟩, ho, hm⟩; exact ⟨f i, ⟨i, rfl⟩, hpos, ho, hm⟩
  · apply forall_congr'; intro j
    simp only [List.mem_ofFn, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hpos, ho, hm⟩; exact ⟨⟨i, hpos⟩, ho, hm⟩
    · rintro ⟨⟨i, hpos⟩, ho, hm⟩; exact ⟨f i, ⟨i, rfl⟩, hpos, ho, hm⟩
  · apply forall_congr'; intro r; apply forall_congr'; intro hr5; apply forall_congr'; intro d
    apply or_congr
    · simp only [List.mem_ofFn, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hpos, ho, hm⟩; exact ⟨⟨i, hpos⟩, ho, hm⟩
      · rintro ⟨⟨i, hpos⟩, ho, hm⟩; exact ⟨f i, ⟨i, rfl⟩, hpos, ho, hm⟩
    · apply forall_congr'; intro x; apply imp_congr_right; intro _
      exact knownRevList_ofFn_iff f t.pos _ _

/-! ### Exact `rLo` Coverage Bound for `n ≤ LIFETIME = 2^40` -/

private theorem card_bv256 : Fintype.card (BitVec 256) = 2 ^ 256 := by
  let e : BitVec 256 ≃ Fin (2 ^ 256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem umean_def_eq {A : Type*} [Fintype A] (f : A → ℚ) :
    umean A f = (∑ a : A, f a) / (Fintype.card A : ℚ) := rfl

/-- Constant-fiber reduction: for any predicate `P : HMsgDecoded → Prop`,
    `Pr[hmsgAccept x = true ∧ P (decodeHMsg x) | $ᵗ BitVec 256] =
      (HMSG_ACCEPT_COUNT / 2^256) * umean HMsgDecoded (if P d then 1 else 0)`. -/
theorem prob_hmsgAccept_pred (P : HMsgDecoded → Prop) :
    Pr[fun x : BitVec 256 => hmsgAccept x = true ∧ P (decodeHMsg x) | ($ᵗ BitVec 256)] =
      ENNReal.ofReal ((((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
        umean HMsgDecoded (fun d => if P d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
  rw [probEvent_uniformSample, card_bv256]
  have hcard :
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true ∧ P (decodeHMsg x))).card =
      HMSG_FIBER_SIZE * (Finset.univ.filter P).card := by
    have hunion :
        Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true ∧ P (decodeHMsg x)) =
        (Finset.univ.filter P).biUnion (fun d =>
          Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true ∧ decodeHMsg x = d)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨ha, hP⟩; exact ⟨decodeHMsg x, hP, ha, rfl⟩
      · rintro ⟨d, hP, ha, rfl⟩; exact ⟨ha, hP⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter P : Set HMsgDecoded)
        (fun d => Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true ∧ decodeHMsg x = d)) := by
      intro d1 _ d2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2)
    rw [hunion, Finset.card_biUnion hdisj]
    have hterm : ∀ d ∈ Finset.univ.filter P,
        (Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true ∧ decodeHMsg x = d)).card =
        HMSG_FIBER_SIZE := by
      intro d _
      exact card_hmsgAccept_fiber d
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcard]
  have hq :
      (((HMSG_FIBER_SIZE * (Finset.univ.filter P).card : Nat) : ℚ) / (2 ^ 256 : ℚ)) =
      ((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
        umean HMsgDecoded (fun d => if P d then (1 : ℚ) else 0) := by
    unfold umean
    rw [Finset.sum_boole, card_HMsgDecoded, hmsg_accept_eq_mul]
    have hsp : (HMSG_SPACE_SIZE : ℚ) ≠ 0 := by decide
    have hfc : ((Finset.univ.filter P).card : ℚ) = ((Finset.univ.filter P).card : ℚ) := rfl
    rw [div_mul_div_comm, Nat.cast_mul (m := HMSG_FIBER_SIZE) (n := HMSG_SPACE_SIZE),
      Nat.cast_mul (m := HMSG_FIBER_SIZE)]
    rw [show (HMSG_FIBER_SIZE : ℚ) * (HMSG_SPACE_SIZE : ℚ) * ((Finset.univ.filter P).card : ℚ) =
        ((HMSG_FIBER_SIZE : ℚ) * ((Finset.univ.filter P).card : ℚ)) * (HMSG_SPACE_SIZE : ℚ) by ring,
      mul_div_mul_right _ _ hsp]
  rw [← hq, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [Nat.cast_pow, Nat.cast_ofNat]

attribute [local irreducible] umean

/-- Averaging `bgsCoveredList (List.ofFn f) d` over uniform `f : Fin life → HMsgDecoded` and
    `d : HMsgDecoded` equals the uniform average of `f5PhysicalCoverage pos` over `pos : Position`. -/
theorem umean_life_covered_eq :
    umean (Fin life → HMsgDecoded) (fun f =>
      umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) =
    umean Position f5PhysicalCoverage := by
  classical
  let eF : (Fin life → HMsgDecoded) ≃ (Fin life → Position) × (Fin life → BgsPay) :=
    (Equiv.arrowCongr (Equiv.refl (Fin life)) hmsgPayEquiv).trans
      ⟨fun g => (fun i => (g i).1, fun i => (g i).2),
       fun p i => (p.1 i, p.2 i), fun _ => rfl, fun _ => rfl⟩
  rw [← umean_equiv eF.symm, umean_prod]
  have hinner (x : Fin life → Position) (H : Fin life → BgsPay) :
      umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn (eF.symm (x, H))) d then (1 : ℚ) else 0) =
      umean Position (fun pos => umean BgsPay (fun t =>
        if OccFirewall.bgsCovered (fun i : f5MatchingAt x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0)) := by
    rw [← umean_equiv hmsgPayEquiv.symm, umean_prod]
    apply umean_congr; intro pos; apply umean_congr; intro t
    have hpos_ind : bgsCoveredList (List.ofFn (eF.symm (x, H))) (mkDecFromPay pos t) ↔
        OccFirewall.bgsCovered (fun i : f5MatchingAt x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val))
          (mkDecFromPay ⟨0, by decide⟩ t) := by
      rw [bgsCoveredList_ofFn_iff]
      have heq_pos (j : Fin life) : (eF.symm (x, H) j).pos = x j := rfl
      have hsub : ∀ i : {j : Fin life // (eF.symm (x, H) j).pos = (mkDecFromPay pos t).pos},
          i.val ∈ f5MatchingAt x pos := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
      have hsub' : ∀ i : f5MatchingAt x pos, (eF.symm (x, H) i.val).pos = (mkDecFromPay pos t).pos :=
        fun i => (Finset.mem_filter.mp i.property).2
      have hK (k : Nat) (ow : Owner) :
          KnownRev (fun i : {j : Fin life // (eF.symm (x, H) j).pos = (mkDecFromPay pos t).pos} => eF.symm (x, H) i.val) k ow ↔
          KnownRev (fun i : f5MatchingAt x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val)) k ow := by
        induction k generalizing ow with
        | zero =>
          simp only [KnownRev]
          constructor
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
        | succ k ih =>
          unfold KnownRev; split_ifs
          · constructor
            · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
            · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
          · apply or_congr
            · constructor
              · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
              · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
            · exact forall_congr' fun y => ih (ow.shift y)
          · exact Iff.rfl
      unfold OccFirewall.bgsCovered coveredGuardedG coveredGuardedL coveredGLPhys Known
      refine and_congr ?_ (and_congr ?_ ?_)
      · apply forall_congr'; intro j
        constructor
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
      · apply forall_congr'; intro j
        constructor
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
      · apply forall_congr'; intro r; apply forall_congr'; intro hr5; apply forall_congr'; intro d
        apply or_congr
        · constructor
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub i⟩, hi⟩
          · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hsub' i⟩, hi⟩
        · apply forall_congr'; intro y; apply imp_congr_right; intro _
          exact hK _ _
    exact if_congr hpos_ind rfl rfl
  simp_rw [hinner]
  have hcomm1 : ∀ x : Fin life → Position,
      umean (Fin life → BgsPay) (fun H => umean Position fun pos => umean BgsPay fun t =>
        if OccFirewall.bgsCovered (fun i : f5MatchingAt x pos => mkDecFromPay ⟨0, by decide⟩ (H i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0) =
      umean Position (fun pos => f5Body (f5MatchingAt x pos)) := by
    intro x
    rw [← umean_prod (f := fun p : (Fin life → BgsPay) × Position => umean BgsPay fun t =>
          if OccFirewall.bgsCovered (fun i : f5MatchingAt x p.2 => mkDecFromPay ⟨0, by decide⟩ (p.1 i.val))
              (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0),
        ← umean_equiv (Equiv.prodComm Position (Fin life → BgsPay)), umean_prod]
    apply umean_congr; intro pos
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
    have hclean :
        (umean (Fin life → BgsPay) fun b => umean BgsPay fun t =>
          if OccFirewall.bgsCovered (fun i : f5MatchingAt x ((Equiv.prodComm Position (Fin life → BgsPay)) (pos, b)).2 =>
            mkDecFromPay ⟨0, by decide⟩ (((Equiv.prodComm Position (Fin life → BgsPay)) (pos, b)).1 i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0) =
        umean (Fin life → BgsPay) fun b => umean BgsPay fun t =>
          if OccFirewall.bgsCovered (fun i : f5MatchingAt x pos => mkDecFromPay ⟨0, by decide⟩ (b i.val))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0 :=
      umean_congr fun b => umean_congr fun t => if_congr Iff.rfl rfl rfl
    rw [hclean, umean_restrict_finset (f5MatchingAt x pos) (f := fun g : f5MatchingAt x pos → BgsPay =>
      umean BgsPay fun t =>
        if OccFirewall.bgsCovered (fun i : f5MatchingAt x pos => mkDecFromPay ⟨0, by decide⟩ (g i))
            (mkDecFromPay ⟨0, by decide⟩ t) then (1 : ℚ) else 0)]
    unfold f5Body
    have hcomm_ab : ∀ {A B : Type} (iA : Fintype A) (iB : Fintype B) (iBA : Fintype (B × A))
        (f1 : A → B → ℚ) (f2 : B × A → ℚ), (∀ a b, f1 a b = f2 (b, a)) →
        @umean A iA (fun a => @umean B iB (fun b => f1 a b)) = @umean (B × A) iBA f2 := by
      intro A B iA iB iBA f1 f2 hf
      have hsub : iBA = @instFintypeProd B A iB iA := Subsingleton.elim _ _
      subst hsub
      rw [@umean_prod B A iB iA, ← @umean_prod A B iA iB (fun p : A × B => f1 p.1 p.2),
        ← @umean_prod B A iB iA f2]
      refine (@umean_equiv (B × A) (A × B) (@instFintypeProd B A iB iA) (@instFintypeProd A B iA iB)
        (Equiv.prodComm B A) (fun p : A × B => f1 p.1 p.2)).symm.trans ?_
      exact umean_congr fun ⟨b, a⟩ => hf a b
    apply hcomm_ab
    intro a b
    exact if_congr Iff.rfl rfl rfl
  simp_rw [hcomm1]
  rw [← umean_prod (f := fun p : (Fin life → Position) × Position => f5Body (f5MatchingAt p.1 p.2)),
      ← umean_equiv (Equiv.prodComm Position (Fin life → Position)), umean_prod]
  rfl

/-- Exact `rLo` equality in `ENNReal`. -/
private theorem ofReal_rLo_rat :
    ENNReal.ofReal ((((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ) : ℚ) : ℝ) = Rates.rLo := by
  unfold Rates.rLo Rates.baseUnit
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, div_eq_mul_inv]

noncomputable instance : Inhabited HMsgDecoded :=
  ⟨mkDecFromPay ⟨0, by decide⟩
    (((⟨0, by decide⟩, (0, r0WordEquiv ⟨0, by decide⟩),
       (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩),
       (0, rglWordEquiv ⟨0, by decide⟩), (0, rglWordEquiv ⟨0, by decide⟩)),
      (0, rgWordEquiv ⟨0, by decide⟩)),
     ((0, rglWordEquiv ⟨0, by decide⟩),
      ((0, rglWordEquiv ⟨0, by decide⟩),
       ((0, rglWordEquiv ⟨0, by decide⟩),
        ((0, rglWordEquiv ⟨0, by decide⟩),
         ((0, rglWordEquiv ⟨0, by decide⟩), (0, rlWordEquiv ⟨0, by decide⟩)))))))⟩

noncomputable instance : SampleableType HMsgDecoded :=
  SampleableType.ofFintype HMsgDecoded

/-- **Main `F5_2871` Pure-Additive Occupancy Certificate (`≤ Rates.rLo` for all `n ≤ 2^40`).** -/
theorem f5_coverageBound (n : Nat) (hn : n ≤ LIFETIME) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ Rates.rLo := by
  have hstep1 :
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
        do
          let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
          let x ← $ᵗ BitVec 256
          pure (hist, x)] ≤
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
        do
          let hist ← List.ofFn <$> ($ᵗ (Fin life → HMsgDecoded))
          let x ← $ᵗ BitVec 256
          pure (hist, x)] := by
    have hlife : n ≤ life := hn
    let eSplit : (Fin life → HMsgDecoded) ≃ (Fin n → HMsgDecoded) × (Fin (life - n) → HMsgDecoded) :=
      { toFun := fun f => (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩,
                           fun j => f ⟨n + j.val, by omega⟩)
        invFun := fun p i => if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
        left_inv := fun f => by
          funext i; by_cases h : i.val < n <;> simp [h]
          congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun p => by
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext j
            have hnot : ¬ (n + j.val < n) := by omega
            simp only [hnot, ↓reduceDIte]
            apply congrArg p.2; apply Fin.ext; dsimp; omega }
    have hlaw :
        𝒮[(fun f : Fin life → HMsgDecoded => fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩) <$>
            ($ᵗ (Fin life → HMsgDecoded))] =
        𝒮[$ᵗ (Fin n → HMsgDecoded)] := by
      have he := evalSPMF_map_bijective_uniform_cross (Fin life → HMsgDecoded) eSplit eSplit.bijective
      have hp := congrArg (fun d => Prod.fst <$> d) he
      calc
        _ = 𝒮[Prod.fst <$> (eSplit <$> ($ᵗ (Fin life → HMsgDecoded)))] := by
          simp only [Functor.map_map, eSplit, Equiv.coe_fn_mk]
        _ = 𝒮[Prod.fst <$> ($ᵗ ((Fin n → HMsgDecoded) × (Fin (life - n) → HMsgDecoded)))] := by
          simpa only [evalSPMF_map] using hp
        _ = _ := evalSPMF_map_fst_uniformSample_prod
    have hbind :
        (do let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
        (($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    have hbindL :
        (do let hist ← List.ofFn <$> ($ᵗ (Fin life → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
        (($ᵗ (Fin life → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    have hlaw_bind :
        𝒮[(($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256))] =
        𝒮[(($ᵗ (Fin life → HMsgDecoded)) >>= fun f =>
          (fun x => (List.ofFn (fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩), x)) <$> ($ᵗ BitVec 256))] := by
      rw [evalSPMF_bind, ← hlaw, ← evalSPMF_bind, bind_map_left]
    rw [hbind, hbindL]
    have hpeq :
        Pr[fun p : List HMsgDecoded × BitVec 256 => hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          ($ᵗ (Fin n → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
        Pr[fun p : List HMsgDecoded × BitVec 256 => hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          ($ᵗ (Fin life → HMsgDecoded)) >>= fun f =>
            (fun x => (List.ofFn (fun i : Fin n => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩), x)) <$> ($ᵗ BitVec 256)] := by
      simp only [probEvent_def, hlaw_bind]
    rw [hpeq, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
    apply expectedValue_mono; intro f
    rw [probEvent_map, probEvent_map]
    apply probEvent_mono; intro x _ ⟨ha, hc⟩
    refine ⟨ha, bgsCoveredList_mono ?_ hc⟩
    intro d hd
    rw [List.mem_ofFn] at hd ⊢
    obtain ⟨i, rfl⟩ := hd
    exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hlife⟩, rfl⟩
  refine hstep1.trans ?_
  have hbindL :
      (do let hist ← List.ofFn <$> ($ᵗ (Fin life → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
      (($ᵗ (Fin life → HMsgDecoded)) >>= fun f => (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  rw [hbindL, probEvent_bind_eq_expectedValue]
  have hper (f : Fin life → HMsgDecoded) :
      Pr[fun p : List HMsgDecoded × BitVec 256 => hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
          (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
      ENNReal.ofReal ((((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
        umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
    rw [probEvent_map]
    dsimp only [Function.comp_def]
    exact prob_hmsgAccept_pred (fun d => bgsCoveredList (List.ofFn f) d)
  have havg :
      expectedValue ($ᵗ (Fin life → HMsgDecoded)) (fun f =>
        Pr[fun p : List HMsgDecoded × BitVec 256 => hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
            (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)]) =
      ENNReal.ofReal ((((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
        umean (Fin life → HMsgDecoded) (fun f =>
          umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) : ℚ) : ℝ) := by
    rw [expectedValue, tsum_fintype]
    have hterm : ∀ f : Fin life → HMsgDecoded,
        Pr[= f | ($ᵗ (Fin life → HMsgDecoded))] *
          Pr[fun p : List HMsgDecoded × BitVec 256 => hmsgAccept p.2 = true ∧ bgsCoveredList p.1 (decodeHMsg p.2) |
            (fun x => (List.ofFn f, x)) <$> ($ᵗ BitVec 256)] =
        (Fintype.card (Fin life → HMsgDecoded) : ENNReal)⁻¹ *
          ENNReal.ofReal ((((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
            umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      intro f; rw [probOutput_uniformSample, hper f]
    rw [Finset.sum_congr rfl (fun f _ => hterm f), ← Finset.mul_sum]
    have hnn (f : Fin life → HMsgDecoded) :
        0 ≤ ((((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
          umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      exact_mod_cast mul_nonneg (by positivity)
        (umean_nonneg fun d => by split_ifs <;> norm_num)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => hnn f)]
    have hcard_pos : 0 < Fintype.card (Fin life → HMsgDecoded) := Fintype.card_pos
    rw [show ((Fintype.card (Fin life → HMsgDecoded) : ENNReal)⁻¹) =
        ENNReal.ofReal ((Fintype.card (Fin life → HMsgDecoded) : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hcard_pos), ENNReal.ofReal_natCast]]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply congrArg ENNReal.ofReal
    have hrat :
        ((Fintype.card (Fin life → HMsgDecoded) : ℚ)⁻¹ *
          ∑ f : Fin life → HMsgDecoded,
            ((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
              umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) =
        ((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) *
          umean (Fin life → HMsgDecoded) (fun f =>
            umean HMsgDecoded (fun d => if bgsCoveredList (List.ofFn f) d then (1 : ℚ) else 0)) := by
      rw [← Finset.mul_sum, umean_def_eq]
      ring
    have hratR := congrArg (fun q : ℚ => (q : ℝ)) hrat
    simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum] using hratR
  rw [havg, umean_life_covered_eq, ← ofReal_rLo_rat]
  apply ENNReal.ofReal_le_ofReal
  have hgate :
      ((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) * umean Position f5PhysicalCoverage ≤
      ((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ) := by
    rw [← umean_mul_left]
    calc umean Position (fun pos => ((HMSG_ACCEPT_COUNT : ℚ) / (2 ^ 256 : ℚ)) * f5PhysicalCoverage pos)
        ≤ umean Position (fun _ => ((OccDP.rLoWeight35 : Nat) : ℚ) / (2 ^ 256 : ℚ)) :=
          umean_mono f5_coverage_gate_le
      _ = ((Rates.rLoWeight : Nat) : ℚ) / (2 ^ 256 : ℚ) := umean_const Position _
  exact_mod_cast hgate

end ShrincsGolfCandidate.F5_2871.BgsCover
