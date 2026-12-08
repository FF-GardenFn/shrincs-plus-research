import ShrincsGolfCandidate.F5_2871.Salt97.Laws
import ShrincsGolfCandidate.F5_2871.Salt97.P3N2Model
import VCVio.EvalDist.Expectation

/-!
# SALT97 P3: the early-hit count of the pending game has binomial factorial moments

`flags_FMHyp_E`: for every adversary `p` with at most `N` raw tag-3 queries on every path, the flag count of the pending
game (`programmed97` from `init97 [] []`) satisfies `EarlyTail.FMHyp … N (qHit tgt)`.

Proof: induction on `p` against product posterior weights on the hidden per-message data (walk entry, flag), with the
`AdaptivePoissonDom` potential `W/2^97` carried per message (`facOf`); the per-message step and leaf inequalities are
moved to `AdaptivePoissonDom.potHyp_L` through the eager answer function (`eagerAns`, law `L1`).
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open scoped ENNReal

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

noncomputable section

/-! ## L1: `eagerAt`, `eagerAns`, `walkIdx_walk`, `eagerAns_uniform` -/

/-- The eager answer at one salt, from its walk index `o` and the honest index `k` (variable discriminants). -/
noncomputable def eagerAt (u : SecAdvance.Row) (a fx : BitVec 256) (o : Option SecAdvance.Counter)
    (k : Option ℕ) : BitVec 256 :=
  match o with
  | none => fx
  | some c =>
    match k with
    | none => u.2 c
    | some k => if c.val < k then u.2 c else if c.val = k then a else fx

/-- Eager answer function of a touched message with hidden pair `(u, a)`: walk cells before the honest index (every walk
cell when `stop u = none`) answer from `u`, the honest cell answers the pending value `a`, every other salt answers `f`. -/
noncomputable def eagerAns (tgt : Nat → Nat) (u : SecAdvance.Row) (a : BitVec 256) (f : Salt → BitVec 256) :
    Salt → BitVec 256 := fun x => eagerAt u a (f x) (walkIdx u.1 x) (SecAdvance.stop tgt u)

/-- Sub-lemma (export it; I reuse it): the walk index of the `c`-th salt of the walk. -/
theorem walkIdx_walk (x : BitVec 256) (c : SecAdvance.Counter) :
    walkIdx x (saltOf x + BitVec.ofNat 97 c.val) = some c := by
  unfold walkIdx
  have h : ∃ c' : SecAdvance.Counter, foldSalt (saltOf x) c'.val = saltOf x + BitVec.ofNat 97 c.val := ⟨c, rfl⟩
  rw [dif_pos h]
  exact congrArg some (Fin.ext (SecAdvance.foldSalt_injective _ ((Classical.choose h).isLt.trans (by decide))
    (c.isLt.trans (by decide)) (Classical.choose_spec h)))

/-! ### Helpers for `eagerAns_uniform` (namespace `EagerL1`)

Coupling: `(u₂, g, f) ↦ (eagerAns, leftover)` is a bijection
`Row × Good × Table ≃ Table × (Row × Good)`, the composite of the first-accept swap `Selective.swapRow` (the pending
value `g` enters the row at the honest index) and the exchange of the row and the table on the walk cells that the
eager table does not show (`eTab` / `lRow`, inverse `fInv` / `vInv`). -/

namespace EagerL1

variable {tgt : Nat → Nat}

theorem walkIdx_some {x : BitVec 256} {s : Salt} {c : SecAdvance.Counter} (h : walkIdx x s = some c) :
    s = saltOf x + BitVec.ofNat 97 c.val := by
  unfold walkIdx at h
  by_cases hex : ∃ c' : SecAdvance.Counter, foldSalt (saltOf x) c'.val = s
  · rw [dif_pos hex] at h
    rw [← Option.some.inj h]
    exact (Classical.choose_spec hex).symm
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

/-- `findCtrAux` only reads its predicate up to the index it returns. -/
theorem findCtrAux_congr_some (p q : Nat → Bool) :
    ∀ (n s k : Nat), Spec.findCtrAux p n s = some k → (∀ y, s ≤ y → y ≤ k → p y = q y) →
      Spec.findCtrAux q n s = some k := by
  intro n
  induction n with
  | zero => intro s k h _; simp [Spec.findCtrAux] at h
  | succ n ih =>
    intro s k h hpq
    have hsk : s ≤ k := (Spec.findCtrAux_spec p (n + 1) s k h).1
    have hs : p s = q s := hpq s le_rfl hsk
    simp only [Spec.findCtrAux] at h ⊢
    rw [← hs]
    split_ifs at h ⊢ with hp
    · exact h
    · exact ih (s + 1) k h (fun y hy hyk => hpq y (by omega) hyk)

/-- The honest index of an answer row (`SecAdvance.stop` reads only the answers). -/
def stp (tgt : Nat → Nat) (v : SecAdvance.Counter → BitVec 256) : Option Nat := SecAdvance.stop tgt (0, v)

theorem stop_eq (u : SecAdvance.Row) : SecAdvance.stop tgt u = stp tgt u.2 := rfl

theorem first_eq (v : SecAdvance.Counter → BitVec 256) :
    Selective.first tgt v = (stp tgt v).map (Fin.ofNat _) := rfl

theorem stp_some {v : SecAdvance.Counter → BitVec 256} {k : Nat} (h : stp tgt v = some k) : k < 2 ^ 25 := by
  have h' : Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (v (Fin.ofNat (2 ^ 25) ctr))) (2 ^ 25) 0 = some k := h
  have := (Spec.findCtrAux_spec _ _ _ _ h').2.1
  omega

theorem stp_congr_accept {v v' : SecAdvance.Counter → BitVec 256}
    (h : ∀ c, hmsgAcceptT tgt (v c) = hmsgAcceptT tgt (v' c)) : stp tgt v = stp tgt v' := by
  have hp : (fun ctr => hmsgAcceptT tgt (v (Fin.ofNat (2 ^ 25) ctr))) =
      (fun ctr => hmsgAcceptT tgt (v' (Fin.ofNat (2 ^ 25) ctr))) := funext fun ctr => h _
  show Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (v (Fin.ofNat (2 ^ 25) ctr))) (2 ^ 25) 0 =
    Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (v' (Fin.ofNat (2 ^ 25) ctr))) (2 ^ 25) 0
  rw [hp]

theorem stp_congr_prefix {v v' : SecAdvance.Counter → BitVec 256} {k : Nat} (hk : stp tgt v = some k)
    (h : ∀ c : SecAdvance.Counter, c.val ≤ k → v' c = v c) : stp tgt v' = some k := by
  have hv : Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (v (Fin.ofNat (2 ^ 25) ctr))) (2 ^ 25) 0 = some k := hk
  show Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (v' (Fin.ofNat (2 ^ 25) ctr))) (2 ^ 25) 0 = some k
  refine findCtrAux_congr_some _ _ _ _ _ hv (fun y _ hyk => ?_)
  have hy : (Fin.ofNat (2 ^ 25) y : SecAdvance.Counter).val ≤ k := by
    rw [Fin.val_ofNat]
    exact (Nat.mod_le _ _).trans hyk
  simp only [h _ hy]

/-- Cell `c` is opened: it is at or before the honest index `o` (every cell when `o = none`). -/
def opened (o : Option Nat) (c : SecAdvance.Counter) : Bool := o.all fun k => decide (c.val ≤ k)

theorem stp_congr_opened {v v' : SecAdvance.Counter → BitVec 256}
    (h : ∀ c, opened (stp tgt v) c = true → v' c = v c) : stp tgt v' = stp tgt v := by
  cases hv : stp tgt v with
  | none =>
    have hvv : v' = v := funext fun c => h c (by rw [hv]; rfl)
    rw [hvv, hv]
  | some k =>
    exact stp_congr_prefix hv (fun c hc => h c (by rw [hv]; simp [opened, hc]))

/-! `walkIdx` decides `∃ c : Counter, _` by enumerating `Fin (2 ^ 25)`, so a term `match walkIdx x s with ...` must
never be reduced (the kernel would unfold the enumeration). The helpers below use `Option.elim` and rewrite
`walkIdx x s` to a constructor before any reduction. -/

/-- The eager table of a row `v` whose honest cell is already in place: opened walk cells read `v`, every other salt
reads `f`. -/
noncomputable def eTab (tgt : Nat → Nat) (x : BitVec 256) (v : SecAdvance.Counter → BitVec 256)
    (f : Salt → BitVec 256) (s : Salt) : BitVec 256 :=
  (walkIdx x s).elim (f s) (fun c => if opened (stp tgt v) c then v c else f s)

/-- The leftover row: the table's opened walk cells and the row's unopened cells. -/
def lRow (tgt : Nat → Nat) (x : BitVec 256) (v : SecAdvance.Counter → BitVec 256) (f : Salt → BitVec 256)
    (c : SecAdvance.Counter) : BitVec 256 :=
  if opened (stp tgt v) c then f (saltOf x + BitVec.ofNat 97 c.val) else v c

/-- The walk row of a table. -/
def walkRow (x : BitVec 256) (e : Salt → BitVec 256) (c : SecAdvance.Counter) : BitVec 256 :=
  e (saltOf x + BitVec.ofNat 97 c.val)

/-- Inverse, row part. -/
def vInv (tgt : Nat → Nat) (x : BitVec 256) (e : Salt → BitVec 256) (w : SecAdvance.Counter → BitVec 256)
    (c : SecAdvance.Counter) : BitVec 256 :=
  if opened (stp tgt (walkRow x e)) c then e (saltOf x + BitVec.ofNat 97 c.val) else w c

/-- Inverse, table part. -/
noncomputable def fInv (tgt : Nat → Nat) (x : BitVec 256) (e : Salt → BitVec 256)
    (w : SecAdvance.Counter → BitVec 256) (s : Salt) : BitVec 256 :=
  (walkIdx x s).elim (e s) (fun c => if opened (stp tgt (walkRow x e)) c then w c else e s)

theorem eTab_none {x : BitVec 256} {s : Salt} (hw : walkIdx x s = none) (v : SecAdvance.Counter → BitVec 256)
    (f : Salt → BitVec 256) : eTab tgt x v f s = f s := by
  rw [eTab, hw, Option.elim_none]

theorem eTab_some {x : BitVec 256} {s : Salt} {c : SecAdvance.Counter} (hw : walkIdx x s = some c)
    (v : SecAdvance.Counter → BitVec 256) (f : Salt → BitVec 256) :
    eTab tgt x v f s = if opened (stp tgt v) c then v c else f s := by
  rw [eTab, hw, Option.elim_some]

theorem fInv_none {x : BitVec 256} {s : Salt} (hw : walkIdx x s = none) (e : Salt → BitVec 256)
    (w : SecAdvance.Counter → BitVec 256) : fInv tgt x e w s = e s := by
  rw [fInv, hw, Option.elim_none]

theorem fInv_some {x : BitVec 256} {s : Salt} {c : SecAdvance.Counter} (hw : walkIdx x s = some c)
    (e : Salt → BitVec 256) (w : SecAdvance.Counter → BitVec 256) :
    fInv tgt x e w s = if opened (stp tgt (walkRow x e)) c then w c else e s := by
  rw [fInv, hw, Option.elim_some]

theorem stp_walkRow_eTab (x : BitVec 256) (v : SecAdvance.Counter → BitVec 256) (f : Salt → BitVec 256) :
    stp tgt (walkRow x (eTab tgt x v f)) = stp tgt v :=
  stp_congr_opened (fun c hc => by rw [walkRow, eTab_some (walkIdx_walk x c), if_pos hc])

theorem stp_vInv (x : BitVec 256) (e : Salt → BitVec 256) (w : SecAdvance.Counter → BitVec 256) :
    stp tgt (vInv tgt x e w) = stp tgt (walkRow x e) :=
  stp_congr_opened (fun c hc => by rw [vInv, if_pos hc, walkRow])

theorem vInv_eTab (x : BitVec 256) (v : SecAdvance.Counter → BitVec 256) (f : Salt → BitVec 256) :
    vInv tgt x (eTab tgt x v f) (lRow tgt x v f) = v := by
  funext c
  rw [vInv, stp_walkRow_eTab, eTab_some (walkIdx_walk x c), lRow]
  by_cases h : opened (stp tgt v) c = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem fInv_eTab (x : BitVec 256) (v : SecAdvance.Counter → BitVec 256) (f : Salt → BitVec 256) :
    fInv tgt x (eTab tgt x v f) (lRow tgt x v f) = f := by
  funext s
  rcases hw : walkIdx x s with _ | c
  · rw [fInv_none hw, eTab_none hw]
  · have hs := walkIdx_some hw
    rw [fInv_some hw, stp_walkRow_eTab, eTab_some hw, lRow]
    by_cases h : opened (stp tgt v) c = true
    · rw [if_pos h, if_pos h, ← hs]
    · rw [if_neg h, if_neg h]

theorem eTab_inv (x : BitVec 256) (e : Salt → BitVec 256) (w : SecAdvance.Counter → BitVec 256) :
    eTab tgt x (vInv tgt x e w) (fInv tgt x e w) = e := by
  funext s
  rcases hw : walkIdx x s with _ | c
  · rw [eTab_none hw, fInv_none hw]
  · have hs := walkIdx_some hw
    rw [eTab_some hw, stp_vInv, vInv, fInv_some hw]
    by_cases h : opened (stp tgt (walkRow x e)) c = true
    · rw [if_pos h, if_pos h, ← hs]
    · rw [if_neg h, if_neg h]

theorem lRow_inv (x : BitVec 256) (e : Salt → BitVec 256) (w : SecAdvance.Counter → BitVec 256) :
    lRow tgt x (vInv tgt x e w) (fInv tgt x e w) = w := by
  funext c
  rw [lRow, stp_vInv, fInv_some (walkIdx_walk x c), vInv]
  by_cases h : opened (stp tgt (walkRow x e)) c = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem eagerAt_none (u : SecAdvance.Row) (a fx : BitVec 256) (k : Option ℕ) : eagerAt u a fx none k = fx := rfl

theorem eagerAt_pair_some_none (x : BitVec 256) (u2 : SecAdvance.Counter → BitVec 256) (a fx : BitVec 256)
    (c : SecAdvance.Counter) : eagerAt (x, u2) a fx (some c) none = u2 c := rfl

theorem eagerAt_pair_some_some (x : BitVec 256) (u2 : SecAdvance.Counter → BitVec 256) (a fx : BitVec 256)
    (c : SecAdvance.Counter) (k : ℕ) :
    eagerAt (x, u2) a fx (some c) (some k) = if c.val < k then u2 c else if c.val = k then a else fx := rfl

/-- `eagerAns` is the eager table of the swapped row (the pending value at the honest index). -/
theorem eagerAns_eq (x : BitVec 256) (u2 : SecAdvance.Counter → BitVec 256) (g : Selective.Good tgt)
    (f : Salt → BitVec 256) :
    eagerAns tgt (x, u2) g.val f = eTab tgt x (Selective.swapRow tgt u2 g).1 f := by
  have hst : stp tgt (Selective.swapRow tgt u2 g).1 = stp tgt u2 :=
    stp_congr_accept (fun c => Selective.swapRow_accept u2 g c)
  funext s
  show eagerAt (x, u2) g.val (f s) (walkIdx x s) (stp tgt u2) = eTab tgt x (Selective.swapRow tgt u2 g).1 f s
  rcases hw : walkIdx x s with _ | c
  · rw [eTab_none hw, eagerAt_none]
  · rw [eTab_some hw, hst]
    rcases hk : stp tgt u2 with _ | k
    · have hf : Selective.first tgt u2 = none := by rw [first_eq, hk]; rfl
      have hv : (Selective.swapRow tgt u2 g).1 = u2 := by rw [Selective.swap_none g hf]
      rw [eagerAt_pair_some_none, hv, if_pos (show opened none c = true from rfl)]
    · have hf : Selective.first tgt u2 = some (Fin.ofNat _ k) := by rw [first_eq, hk]; rfl
      have hk25 : k < 2 ^ 25 := stp_some hk
      have hv : (Selective.swapRow tgt u2 g).1 = Function.update u2 (Fin.ofNat (2 ^ 25) k) g.val := by
        rw [Selective.swap_some g hf]
      have hop : opened (some k) c = decide (c.val ≤ k) := rfl
      rw [eagerAt_pair_some_some, hv, hop]
      by_cases h1 : c.val < k
      · have hne : c ≠ Fin.ofNat (2 ^ 25) k := by
          intro hc
          rw [hc, Fin.val_ofNat, Nat.mod_eq_of_lt hk25] at h1
          exact lt_irrefl _ h1
        rw [if_pos h1, if_pos (decide_eq_true (le_of_lt h1)), Function.update_of_ne hne]
      · by_cases h2 : c.val = k
        · have hc : c = Fin.ofNat (2 ^ 25) k := Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hk25]; exact h2)
          rw [if_neg h1, if_pos h2, if_pos (decide_eq_true (le_of_eq h2)), hc, Function.update_self]
        · have h3 : ¬ (decide (c.val ≤ k) = true) := by
            rw [decide_eq_true_iff]
            omega
          rw [if_neg h1, if_neg h2, if_neg h3]

/-- The coupling map. -/
noncomputable def psi (tgt : Nat → Nat) (x : BitVec 256)
    (q : (SecAdvance.Counter → BitVec 256) × (Selective.Good tgt × (Salt → BitVec 256))) :
    (Salt → BitVec 256) × ((SecAdvance.Counter → BitVec 256) × Selective.Good tgt) :=
  (eTab tgt x (Selective.swapRow tgt q.1 q.2.1).1 q.2.2,
    (lRow tgt x (Selective.swapRow tgt q.1 q.2.1).1 q.2.2, (Selective.swapRow tgt q.1 q.2.1).2))

/-- Its inverse. -/
noncomputable def psiInv (tgt : Nat → Nat) (x : BitVec 256)
    (t : (Salt → BitVec 256) × ((SecAdvance.Counter → BitVec 256) × Selective.Good tgt)) :
    (SecAdvance.Counter → BitVec 256) × (Selective.Good tgt × (Salt → BitVec 256)) :=
  ((Selective.swapRow tgt (vInv tgt x t.1 t.2.1) t.2.2).1,
    ((Selective.swapRow tgt (vInv tgt x t.1 t.2.1) t.2.2).2, fInv tgt x t.1 t.2.1))

theorem psi_fst (x : BitVec 256)
    (q : (SecAdvance.Counter → BitVec 256) × (Selective.Good tgt × (Salt → BitVec 256))) :
    (psi tgt x q).1 = eTab tgt x (Selective.swapRow tgt q.1 q.2.1).1 q.2.2 := by
  rw [psi]

theorem psi_bijective (x : BitVec 256) : Function.Bijective (psi tgt x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨psiInv tgt x, fun q => ?_, fun t => ?_⟩
  · obtain ⟨u2, g, f⟩ := q
    have hinv : Selective.swapRow tgt (Selective.swapRow tgt u2 g).1 (Selective.swapRow tgt u2 g).2 = (u2, g) :=
      Selective.swapRow_involutive (tgt := tgt) (u2, g)
    simp only [psi, psiInv, vInv_eTab, fInv_eTab, hinv]
  · obtain ⟨e, w, g'⟩ := t
    have hinv : Selective.swapRow tgt (Selective.swapRow tgt (vInv tgt x e w) g').1
        (Selective.swapRow tgt (vInv tgt x e w) g').2 = (vInv tgt x e w, g') :=
      Selective.swapRow_involutive (tgt := tgt) (vInv tgt x e w, g')
    simp only [psi, psiInv, hinv, eTab_inv, lRow_inv]

/-- Product form of a uniform pair (copy of `SecPlanting.Circuit.uniform_product`). -/
theorem uniform_prod (A B : Type) [Fintype A] [Fintype B] [SampleableType A] [SampleableType B] :
    𝒮[($ᵗ (A × B))] = 𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (a, b) : ProbComp (A × B))] := by
  classical
  apply evalSPMF_ext_iff.mpr
  rintro ⟨a, b⟩
  have inv (n m : Nat) : ((n : ENNReal) * (m : ENNReal))⁻¹ =
      (n : ENNReal)⁻¹ * (m : ENNReal)⁻¹ :=
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top m)) (Or.inl (ENNReal.natCast_ne_top n))
  rw [probOutput_uniformSample, Fintype.card_prod, Nat.cast_mul, inv,
    probOutput_bind_eq_tsum, tsum_eq_single a]
  · rw [probOutput_bind_eq_tsum, tsum_eq_single b]
    · simp [probOutput_uniformSample, probOutput_pure]
    · intro b' h
      simp [probOutput_pure, h.symm]
  · intro a' h
    rw [probOutput_bind_eq_tsum]
    simp [probOutput_pure, h.symm]

theorem uniform_prod3 (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    [SampleableType A] [SampleableType B] [SampleableType C] :
    𝒮[($ᵗ (A × (B × C)))] =
      𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; let c ← $ᵗ C; pure (a, (b, c)) : ProbComp (A × (B × C)))] := by
  rw [uniform_prod A (B × C)]
  apply evalSPMF_bind_congr'
  intro a
  rw [evalSPMF_bind, uniform_prod B C, ← evalSPMF_bind]
  simp only [bind_assoc, pure_bind]

/-- For a fixed PRF reply, the eager table of a fresh row, a fresh accepted value and a fresh table is uniform. -/
theorem eager_row_uniform (tgt : Nat → Nat) [SampleableType (Selective.Good tgt)] (x : BitVec 256) :
    𝒮[do
        let u2 ← $ᵗ (SecAdvance.Counter → BitVec 256)
        let g ← $ᵗ (Selective.Good tgt)
        let f ← $ᵗ (Salt → BitVec 256)
        pure (eagerAns tgt (x, u2) g.val f)] = 𝒮[$ᵗ (Salt → BitVec 256)] := by
  have hfun : (fun q : (SecAdvance.Counter → BitVec 256) × (Selective.Good tgt × (Salt → BitVec 256)) =>
      eagerAns tgt (x, q.1) q.2.1.val q.2.2) = fun q => (psi tgt x q).1 := by
    funext q
    rw [psi_fst, eagerAns_eq]
  calc _ = 𝒮[(fun q : (SecAdvance.Counter → BitVec 256) × (Selective.Good tgt × (Salt → BitVec 256)) =>
          eagerAns tgt (x, q.1) q.2.1.val q.2.2) <$>
          ($ᵗ ((SecAdvance.Counter → BitVec 256) × (Selective.Good tgt × (Salt → BitVec 256))))] := by
        rw [evalSPMF_map, uniform_prod3, ← evalSPMF_map]
        simp only [map_bind, map_pure]
    _ = 𝒮[Prod.fst <$> (psi tgt x <$>
          ($ᵗ ((SecAdvance.Counter → BitVec 256) × (Selective.Good tgt × (Salt → BitVec 256)))))] := by
        rw [hfun, Functor.map_map]
    _ = 𝒮[Prod.fst <$>
          ($ᵗ ((Salt → BitVec 256) × ((SecAdvance.Counter → BitVec 256) × Selective.Good tgt)))] := by
        rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ (psi tgt x) (psi_bijective x), ← evalSPMF_map]
    _ = _ := evalSPMF_map_fst_uniformSample_prod

/-- `uniformOf` of a nonempty finset is the uniform draw of the subtype it describes. -/
theorem uniformOf_law {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (dflt : α) (p : α → Prop)
    (hS : ∀ a, a ∈ S ↔ p a) [Nonempty {a // p a}] [SampleableType {a // p a}] :
    𝒮[uniformOf S dflt] = 𝒮[(fun z : {a // p a} => z.val) <$> ($ᵗ {a // p a})] := by
  have hne : S.Nonempty := by
    obtain ⟨g⟩ := ‹Nonempty {a // p a}›
    exact ⟨g.val, (hS _).mpr g.property⟩
  have : Nonempty S := hne.to_subtype
  let _ : SampleableType S := SampleableType.ofFintype _
  have hdraw : uniformOf S dflt = (fun z : S => z.1) <$> ($ᵗ S) := by
    unfold uniformOf
    rw [dif_pos hne]
  rw [hdraw]
  let e : S ≃ {a // p a} := Equiv.subtypeEquivRight hS
  have hu : 𝒮[e <$> ($ᵗ S)] = 𝒮[$ᵗ {a // p a}] :=
    evalSPMF_map_bijective_uniform_cross _ e e.bijective
  have hf : (fun z : S => z.1) = (fun g : {a // p a} => g.val) ∘ e := by
    funext z; rfl
  rw [hf]
  rw [show ((fun g : {a // p a} => g.val) ∘ e) <$> ($ᵗ S) =
      (fun g : {a // p a} => g.val) <$> (e <$> ($ᵗ S)) by rw [Functor.map_map]; rfl]
  rw [evalSPMF_map, hu, ← evalSPMF_map]

theorem drawAcc_eq (tgt : Nat → Nat) [Nonempty (Selective.Good tgt)] [SampleableType (Selective.Good tgt)] :
    𝒮[drawAcc tgt] = 𝒮[(fun g : Selective.Good tgt => g.val) <$> ($ᵗ (Selective.Good tgt))] :=
  uniformOf_law _ _ (fun a => hmsgAcceptT tgt a = true) (fun a => by simp)

theorem saltOf_uniform : 𝒮[saltOf <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ Salt] :=
  BlindCore.uniform_split_low 97 159

end EagerL1

/-- **L1.** With an accepting answer available, the salt start and the eager answer function of a fresh hidden pair are
uniform and independent. -/
theorem eagerAns_uniform (tgt : Nat → Nat) (hacc : ∃ y : BitVec 256, hmsgAcceptT tgt y = true) :
    𝒮[do
        let u ← SecAdvance.draw
        let a ← drawAcc tgt
        let f ← $ᵗ (Salt → BitVec 256)
        pure (saltOf u.1, eagerAns tgt u a f)] =
    𝒮[do
        let r ← $ᵗ Salt
        let e ← $ᵗ (Salt → BitVec 256)
        pure (r, e)] := by
  obtain ⟨y, hy⟩ := hacc
  have : Nonempty (Selective.Good tgt) := ⟨⟨y, hy⟩⟩
  let _ : SampleableType (Selective.Good tgt) := SampleableType.ofFintype _
  have hd : 𝒮[drawAcc tgt] = 𝒮[(fun g : Selective.Good tgt => g.val) <$> ($ᵗ (Selective.Good tgt))] :=
    EagerL1.drawAcc_eq tgt
  calc _ = 𝒮[do
        let u ← SecAdvance.draw
        let g ← $ᵗ (Selective.Good tgt)
        let f ← $ᵗ (Salt → BitVec 256)
        pure (saltOf u.1, eagerAns tgt u g.val f)] := by
        apply evalSPMF_bind_congr'
        intro u
        rw [evalSPMF_bind, hd, ← evalSPMF_bind, bind_map_left]
    _ = 𝒮[do
        let x ← $ᵗ BitVec 256
        let e ← $ᵗ (Salt → BitVec 256)
        pure (saltOf x, e)] := by
        simp only [SecAdvance.draw, bind_assoc, pure_bind]
        apply evalSPMF_bind_congr'
        intro x
        have h := evalSPMF_map_eq_of_evalSPMF_eq (EagerL1.eager_row_uniform tgt x) (fun e => (saltOf x, e))
        simp only [map_bind, map_pure] at h
        rw [h, map_eq_bind_pure_comp]
        rfl
    _ = 𝒮[(saltOf <$> ($ᵗ BitVec 256)) >>= fun r => do
        let e ← $ᵗ (Salt → BitVec 256)
        pure (r, e)] := by
        rw [bind_map_left]
    _ = _ := by
        rw [evalSPMF_bind, EagerL1.saltOf_uniform, ← evalSPMF_bind]


open Polynomial


/-! ## A. The coefficientwise order on `ℝ≥0∞[X]` -/

/-- Coefficientwise `≤` on `ℝ≥0∞[X]`. -/
def ELe (P Q : ℝ≥0∞[X]) : Prop := ∀ k, P.coeff k ≤ Q.coeff k

theorem ELe.refl (P : ℝ≥0∞[X]) : ELe P P := fun _ => le_rfl

theorem ELe.of_eq {P Q : ℝ≥0∞[X]} (h : P = Q) : ELe P Q := h ▸ ELe.refl P

theorem ELe.trans {P Q R : ℝ≥0∞[X]} (h1 : ELe P Q) (h2 : ELe Q R) : ELe P R :=
  fun k => (h1 k).trans (h2 k)

theorem ELe.add {P Q R S : ℝ≥0∞[X]} (h1 : ELe P Q) (h2 : ELe R S) : ELe (P + R) (Q + S) := fun k => by
  simp only [coeff_add]; exact add_le_add (h1 k) (h2 k)

theorem ELe.sum {ι : Type*} (s : Finset ι) {f g : ι → ℝ≥0∞[X]} (h : ∀ i ∈ s, ELe (f i) (g i)) :
    ELe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun k => by
  simp only [finsetSum_coeff]; exact Finset.sum_le_sum fun i hi => h i hi k

theorem ELe.mul {P Q R S : ℝ≥0∞[X]} (h1 : ELe P Q) (h2 : ELe R S) : ELe (P * R) (Q * S) := fun k => by
  simp only [coeff_mul]; exact Finset.sum_le_sum fun x _ => mul_le_mul' (h1 x.1) (h2 x.2)

theorem ELe.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ≥0∞[X]}
    (h : ∀ i ∈ s, ELe (f i) (g i)) : ELe (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact ELe.refl _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ELe.self_add (P Q : ℝ≥0∞[X]) : ELe P (P + Q) := fun k => by
  simp only [coeff_add]; exact le_self_add

theorem one_ele_pow (c : ℝ≥0∞) (j : ℕ) : ELe 1 ((1 + C c * X) ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact ELe.refl 1
  | succ j ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.trans (ELe.self_add _ _)

theorem ele_pow_mono (c : ℝ≥0∞) {i j : ℕ} (hij : i ≤ j) :
    ELe ((1 + C c * X) ^ i) ((1 + C c * X) ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  have := (ELe.refl ((1 + C c * X) ^ i)).mul (one_ele_pow c k)
  rwa [mul_one] at this

theorem coeff_lin_pow (c : ℝ≥0∞) (Q j : ℕ) :
    ((1 + C c * X) ^ Q).coeff j = (Q.choose j : ℝ≥0∞) * c ^ j := by
  induction Q generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ Q ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add, ← mul_assoc, mul_comm _ (C c), mul_assoc, coeff_C_mul]
    cases j with
    | zero => simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

/-- A linear polynomial below `(1 + cX)·(b₀ + b₁X)`. -/
theorem ele_lin_mul (c a0 a1 b0 b1 : ℝ≥0∞) (h0 : a0 ≤ b0) (h1 : a1 ≤ b1 + c * b0) :
    ELe (C a0 + C a1 * X) ((1 + C c * X) * (C b0 + C b1 * X)) := by
  have e : (1 + C c * X) * (C b0 + C b1 * X) = C b0 + C (b1 + c * b0) * X + C (c * b1) * X ^ 2 := by
    simp only [map_add, map_mul]; ring
  rw [e]
  intro k
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  rcases k with _ | _ | _ | k <;> simp [h0, h1]

/-- A linear polynomial below another one. -/
theorem ele_lin (a0 a1 b0 b1 : ℝ≥0∞) (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) :
    ELe (C a0 + C a1 * X) (C b0 + C b1 * X) := by
  intro k
  simp only [coeff_add, coeff_C, coeff_C_mul_X]
  rcases k with _ | _ | k <;> simp [h0, h1]

/-! ## B. Hidden per-message data, the game state, kernels -/

/-- A message's hidden pair: the eager row `u` and the pending honest value `a`. -/
abbrev Pair := SecAdvance.Row × BitVec 256

/-- Hidden per-message data: the walk entry and the flag. -/
abbrev Hid := Option Pair × Option (Salt × BitVec 256)

/-- The number of flagged messages (`Nat.card`: kernel-opaque, never evaluated). -/
noncomputable def cnt (η : Message → Hid) : ℕ := Nat.card {m : Message // (η m).2.isSome = true}

/-- The pending-game state with base `b` and hidden data `η` (both tapes empty). -/
noncomputable def mkS (b : SecAdvance.State) (η : Message → Hid) : State97 Salt :=
  ⟨b, fun m => (η m).1, [], fun m => (η m).2, cnt η, [], []⟩

theorem cnt_eq_sum (η : Message → Hid) : cnt η = ∑ m, (if (η m).2.isSome = true then 1 else 0) := by
  unfold cnt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem cnt_none : cnt (fun _ => ((none, none) : Hid)) = 0 := by
  rw [cnt_eq_sum]; simp

theorem mkS_init : mkS SecAdvance.initial (fun _ => (none, none)) = init97 [] [] := by
  unfold mkS init97
  rw [cnt_none]

theorem cnt_update_same (η : Message → Hid) (m : Message) (h : Option Pair) :
    cnt (Function.update η m (h, (η m).2)) = cnt η := by
  rw [cnt_eq_sum, cnt_eq_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  by_cases hm : m' = m
  · subst hm; simp
  · simp [Function.update_of_ne hm]

theorem cnt_update_flag (η : Message → Hid) (m : Message) (h : Option Pair) (fl : Salt × BitVec 256)
    (hnone : (η m).2 = none) : cnt (Function.update η m (h, some fl)) = cnt η + 1 := by
  rw [cnt_eq_sum, cnt_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hrest : ∑ m' ∈ Finset.univ.erase m,
      (if (Function.update η m (h, some fl) m').2.isSome = true then 1 else 0) =
      ∑ m' ∈ Finset.univ.erase m, (if (η m').2.isSome = true then 1 else 0) :=
    Finset.sum_congr rfl fun m' hm' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  rw [hrest]
  simp only [Function.update_self, Option.isSome_some, ↓reduceIte, hnone, Option.isSome_none,
    Bool.false_eq_true]
  omega

/-- The salts of `m` whose `H_MSG` cell is cached in `b` (noncomputable finset: never evaluated). -/
noncomputable def Sof (b : SecAdvance.State) (m : Message) : Finset Salt :=
  (Set.toFinite {x : Salt | (b.cache (cell97 m x)).isSome = true}).toFinset

theorem mem_Sof {b : SecAdvance.State} {m : Message} {x : Salt} :
    x ∈ Sof b m ↔ (b.cache (cell97 m x)).isSome = true := by
  unfold Sof; rw [Set.Finite.mem_toFinset]; rfl

/-- The cached answers of `m`'s cells. -/
noncomputable def yOf (b : SecAdvance.State) (m : Message) (x : Salt) : BitVec 256 :=
  ((b.cache (cell97 m x) : Option (BitVec 256))).getD 0

/-- The base after caching a fresh raw answer. -/
def cacheB (b : SecAdvance.State) (q : Query) (y : BitVec 256) : SecAdvance.State :=
  { b with cache := b.cache.cacheQuery q y }

variable (tgt : Nat → Nat)

/-- Answer law of a fresh cell of an UNSIGNED message, from the walk index and the honest index. -/
noncomputable def ansUo (ua : Pair) (o : Option SecAdvance.Counter) (k : Option ℕ) : ProbComp (BitVec 256) :=
  match o with
  | none => $ᵗ BitVec 256
  | some c =>
    match k with
    | none => pure (ua.1.2 c)
    | some k => if c.val < k then pure (ua.1.2 c) else if c.val = k then pure ua.2 else $ᵗ BitVec 256

/-- Answer law of a fresh cell of a SIGNED message. -/
noncomputable def ansSo (ua : Pair) (o : Option SecAdvance.Counter) (k : Option ℕ) : ProbComp (BitVec 256) :=
  match o with
  | none => $ᵗ BitVec 256
  | some c =>
    match k with
    | none => pure (ua.1.2 c)
    | some k => if c.val < k then pure (ua.1.2 c) else $ᵗ BitVec 256

/-- The early-hit bit from the walk index and the honest index. -/
noncomputable def hitBo (o : Option SecAdvance.Counter) (k : Option ℕ) : Bool :=
  match o with
  | none => false
  | some c =>
    match k with
    | none => false
    | some k => decide (c.val = k)

noncomputable def ansU (ua : Pair) (x : Salt) : ProbComp (BitVec 256) :=
  ansUo ua (walkIdx ua.1.1 x) (SecAdvance.stop tgt ua.1)

noncomputable def ansS (ua : Pair) (x : Salt) : ProbComp (BitVec 256) :=
  ansSo ua (walkIdx ua.1.1 x) (SecAdvance.stop tgt ua.1)

noncomputable def hitB (ua : Pair) (x : Salt) : Bool :=
  hitBo (walkIdx ua.1.1 x) (SecAdvance.stop tgt ua.1)

/-- A fresh hidden pair. -/
noncomputable def drawPair : ProbComp Pair := do
  let u ← SecAdvance.draw
  let a ← drawAcc tgt
  pure (u, a)

/-- The hidden pair at a touch. -/
noncomputable def touchD : Option Pair → ProbComp Pair
  | some ua => pure ua
  | none => drawPair tgt

/-- One fresh raw cell `x` of an unsigned message: touch, answer, flag on an early hit. -/
noncomputable def kernU (x : Salt) (z : Hid) : ProbComp (BitVec 256 × Hid) := do
  let ua ← touchD tgt z.1
  let y ← ansU tgt ua x
  pure (y, (some ua, if hitB tgt ua x then some (x, ua.2) else z.2))

/-- One fresh raw cell `x` of a signed message. -/
noncomputable def kernS (x : Salt) (z : Hid) : ProbComp (BitVec 256 × Hid) := do
  let ua ← touchD tgt z.1
  let y ← ansS tgt ua x
  pure (y, (some ua, z.2))

/-- The row installed at the first signing, from the honest index. -/
noncomputable def rowOfo (ua : Pair) (fl : Option (Salt × BitVec 256)) (k : Option ℕ) : SecAdvance.Row :=
  match k with
  | none => ua.1
  | some _ =>
    match fl with
    | some xe => fillRow tgt ua.1 xe.2
    | none => fillRow tgt ua.1 ua.2

noncomputable def rowOf (ua : Pair) (fl : Option (Salt × BitVec 256)) : SecAdvance.Row :=
  rowOfo tgt ua fl (SecAdvance.stop tgt ua.1)

/-- The first signing of a message. -/
noncomputable def kernSign (z : Hid) : ProbComp (SecAdvance.Row × Hid) := do
  let ua ← touchD tgt z.1
  pure (rowOf tgt ua z.2, (some ua, z.2))

/-! ### State equations -/

theorem cacheIt_mkS (b : SecAdvance.State) (η : Message → Hid) (q : Query) (y : BitVec 256) :
    cacheIt (mkS b η) q y = mkS (cacheB b q y) η := rfl

theorem installIt_mkS (b : SecAdvance.State) (η : Message → Hid) (m : Message) (r : SecAdvance.Row) :
    installIt tgt (mkS b η) m r = mkS (SecAdvance.install tgt b m r) η := rfl

theorem touchIt_mkS (b : SecAdvance.State) (η : Message → Hid) (m : Message) (u : SecAdvance.Row)
    (a : BitVec 256) : touchIt (mkS b η) m u a = mkS b (Function.update η m (some (u, a), (η m).2)) := by
  unfold touchIt mkS
  rw [cnt_update_same]
  simp only [State97.mk.injEq]
  refine ⟨trivial, ?_, trivial, ?_, trivial, trivial, trivial⟩
  · funext m'
    by_cases hm : m' = m
    · subst hm; simp
    · simp [Function.update_of_ne hm]
  · funext m'
    by_cases hm : m' = m
    · subst hm; simp
    · simp [Function.update_of_ne hm]

theorem flagIt_mkS (b : SecAdvance.State) (η : Message → Hid) (q : Query) (m : Message) (x : Salt)
    (ua : Pair) (hz : (η m).1 = some ua) (hnone : (η m).2 = none) :
    flagIt (mkS b η) q m x ua.2 [] = mkS (cacheB b q ua.2) (Function.update η m (some ua, some (x, ua.2))) := by
  unfold flagIt mkS cacheB
  rw [cnt_update_flag η m (some ua) (x, ua.2) hnone]
  simp only [State97.mk.injEq]
  refine ⟨trivial, ?_, trivial, ?_, trivial, trivial, trivial⟩
  · funext m'
    by_cases hm : m' = m
    · subst hm; simp [hz]
    · simp [Function.update_of_ne hm]
  · funext m'
    by_cases hm : m' = m
    · subst hm; simp
    · simp [Function.update_of_ne hm]

theorem update_self_pair (η : Message → Hid) (m : Message) (ua : Pair) (hz : (η m).1 = some ua) :
    Function.update η m (some ua, (η m).2) = η := by
  have : (some ua, (η m).2) = η m := by rw [← hz]
  rw [this, Function.update_eq_self]

theorem touch_mkS (b : SecAdvance.State) (η : Message → Hid) (m : Message) :
    touch (mkS b η) m tgt =
      (fun ua => (ua, mkS b (Function.update η m (some ua, (η m).2)))) <$> touchD tgt (η m).1 := by
  rcases hz : (η m).1 with _ | ua
  · have hw : (mkS b η).walk m = none := hz
    unfold touch
    rw [hw]
    simp only [touchD, drawPair, map_bind, map_pure, touchIt_mkS]
  · have hw : (mkS b η).walk m = some ua := hz
    unfold touch
    rw [hw]
    simp only [touchD, map_pure, update_self_pair η m ua hz]

/-! ### Branch lemmas -/

section Branch
variable {ua : Pair} {x : Salt}

theorem ansU_none (hw : walkIdx ua.1.1 x = none) : ansU tgt ua x = $ᵗ BitVec 256 := by
  unfold ansU; rw [hw]; rfl
theorem ansS_none (hw : walkIdx ua.1.1 x = none) : ansS tgt ua x = $ᵗ BitVec 256 := by
  unfold ansS; rw [hw]; rfl
theorem hitB_none (hw : walkIdx ua.1.1 x = none) : hitB tgt ua x = false := by
  unfold hitB; rw [hw]; rfl
theorem ansU_snone {c} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = none) :
    ansU tgt ua x = pure (ua.1.2 c) := by
  unfold ansU; rw [hw, hk]; rfl
theorem ansS_snone {c} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = none) :
    ansS tgt ua x = pure (ua.1.2 c) := by
  unfold ansS; rw [hw, hk]; rfl
theorem hitB_snone {c} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = none) :
    hitB tgt ua x = false := by
  unfold hitB; rw [hw, hk]; rfl
theorem ansU_lt {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h1 : c.val < k) : ansU tgt ua x = pure (ua.1.2 c) := by
  unfold ansU; rw [hw, hk]; exact if_pos h1
theorem ansS_lt {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h1 : c.val < k) : ansS tgt ua x = pure (ua.1.2 c) := by
  unfold ansS; rw [hw, hk]; exact if_pos h1
theorem hitB_lt {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h1 : c.val < k) : hitB tgt ua x = false := by
  unfold hitB; rw [hw, hk]; exact decide_eq_false (by omega)
theorem ansU_eq {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h2 : c.val = k) : ansU tgt ua x = pure ua.2 := by
  unfold ansU; rw [hw, hk]
  show (if c.val < k then _ else if c.val = k then _ else _) = _
  rw [if_neg (by omega), if_pos h2]
theorem ansS_ge {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h1 : ¬ c.val < k) : ansS tgt ua x = $ᵗ BitVec 256 := by
  unfold ansS; rw [hw, hk]; exact if_neg h1
theorem hitB_eq {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h2 : c.val = k) : hitB tgt ua x = true := by
  unfold hitB; rw [hw, hk]; exact decide_eq_true h2
theorem ansU_gt {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h1 : ¬ c.val < k) (h2 : ¬ c.val = k) : ansU tgt ua x = $ᵗ BitVec 256 := by
  unfold ansU; rw [hw, hk]
  show (if c.val < k then _ else if c.val = k then _ else _) = _
  rw [if_neg h1, if_neg h2]
theorem hitB_gt {c k} (hw : walkIdx ua.1.1 x = some c) (hk : SecAdvance.stop tgt ua.1 = some k)
    (h2 : ¬ c.val = k) : hitB tgt ua x = false := by
  unfold hitB; rw [hw, hk]; exact decide_eq_false h2

end Branch

/-! ### Step equations -/

theorem raw97_hit (b : SecAdvance.State) (η : Message → Hid) (q : Query) (y : BitVec 256)
    (hc : b.cache q = some y) : raw97 tgt q (mkS b η) = pure (y, mkS b η) := by
  have hc' : (mkS b η).base.cache q = some y := hc
  unfold raw97; rw [hc']

theorem raw97_nocell (b : SecAdvance.State) (η : Message → Hid) (q : Query)
    (hc : b.cache q = none) (hq : cellOf q = none) :
    raw97 tgt q (mkS b η) = (fun y => (y, mkS (cacheB b q y) η)) <$> ($ᵗ BitVec 256) := by
  have hc' : (mkS b η).base.cache q = none := hc
  unfold raw97; rw [hc']; dsimp only; rw [hq]; rfl

theorem raw97_cell (b : SecAdvance.State) (η : Message → Hid) (q : Query) (m : Message) (x : Salt)
    (hc : b.cache q = none) (hq : cellOf q = some (m, x)) :
    raw97 tgt q (mkS b η) = touchD tgt (η m).1 >>= fun ua =>
      cellStep97 tgt q m x ua (mkS b (Function.update η m (some ua, (η m).2))) := by
  have hc' : (mkS b η).base.cache q = none := hc
  unfold raw97; rw [hc']; dsimp only; rw [hq]; dsimp only
  rw [touch_mkS, bind_map_left]

/-- The post-touch step of an unsigned message whose hidden pair is `ua`. -/
theorem cellStep_U (b : SecAdvance.State) (η : Message → Hid) (q : Query) (m : Message) (x : Salt)
    (hs : b.signed m = none) (ua : Pair) (hz : (η m).1 = some ua) (hfl : hitB tgt ua x = true → (η m).2 = none) :
    cellStep97 tgt q m x ua (mkS b η) =
      (fun y => (y, mkS (cacheB b q y)
        (Function.update η m (some ua, if hitB tgt ua x then some (x, ua.2) else (η m).2)))) <$>
        ansU tgt ua x := by
  have he := update_self_pair η m ua hz
  rcases hw : walkIdx ua.1.1 x with _ | c
  · rw [ansU_none tgt hw, hitB_none tgt hw]
    unfold cellStep97; rw [hw]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, he, cacheIt_mkS]
  · rcases hk : SecAdvance.stop tgt ua.1 with _ | k
    · rw [ansU_snone tgt hw hk, hitB_snone tgt hw hk]
      unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, he, cacheIt_mkS, map_pure]
    · by_cases h1 : c.val < k
      · rw [ansU_lt tgt hw hk h1, hitB_lt tgt hw hk h1]
        unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only; rw [if_pos h1]
        simp only [Bool.false_eq_true, ↓reduceIte, he, cacheIt_mkS, map_pure]
      · by_cases h2 : c.val = k
        · have hnone := hfl (hitB_eq tgt hw hk h2)
          have hs' : (mkS b η).base.signed m = none := hs
          rw [ansU_eq tgt hw hk h2, hitB_eq tgt hw hk h2]
          unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only; rw [if_neg h1, if_pos h2, hs']
          dsimp only
          rw [show (mkS b η).early = [] from rfl]
          dsimp only
          simp only [↓reduceIte, map_pure, flagIt_mkS b η q m x ua hz hnone]
        · rw [ansU_gt tgt hw hk h1 h2, hitB_gt tgt hw hk h2]
          unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only; rw [if_neg h1, if_neg h2]
          simp only [Bool.false_eq_true, ↓reduceIte, he, cacheIt_mkS]

theorem cellStep_S (b : SecAdvance.State) (η : Message → Hid) (q : Query) (m : Message) (x : Salt)
    (r0 : SecAdvance.Row) (hs : b.signed m = some r0) (ua : Pair) (hz : (η m).1 = some ua) :
    cellStep97 tgt q m x ua (mkS b η) =
      (fun y => (y, mkS (cacheB b q y) (Function.update η m (some ua, (η m).2)))) <$> ansS tgt ua x := by
  have he := update_self_pair η m ua hz
  rw [he]
  rcases hw : walkIdx ua.1.1 x with _ | c
  · rw [ansS_none tgt hw]
    unfold cellStep97; rw [hw]; rfl
  · rcases hk : SecAdvance.stop tgt ua.1 with _ | k
    · rw [ansS_snone tgt hw hk]
      unfold cellStep97; rw [hw]; dsimp only; rw [hk]; rfl
    · by_cases h1 : c.val < k
      · rw [ansS_lt tgt hw hk h1]
        unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only; rw [if_pos h1]; rfl
      · rw [ansS_ge tgt hw hk h1]
        have hs' : (mkS b η).base.signed m = some r0 := hs
        unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only; rw [if_neg h1]
        by_cases h2 : c.val = k
        · rw [if_pos h2, hs']; rfl
        · rw [if_neg h2]; rfl

theorem raw97_mkS_U (b : SecAdvance.State) (η : Message → Hid) (q : Query) (m : Message) (x : Salt)
    (hc : b.cache q = none) (hq : cellOf q = some (m, x)) (hs : b.signed m = none)
    (h1 : (η m).1 = none → (η m).2 = none)
    (h2 : ∀ ua, (η m).1 = some ua → hitB tgt ua x = true → (η m).2 = none) :
    raw97 tgt q (mkS b η) =
      (fun w => (w.1, mkS (cacheB b q w.1) (Function.update η m w.2))) <$> kernU tgt x (η m) := by
  rw [raw97_cell tgt b η q m x hc hq]
  unfold kernU
  rw [map_bind]
  rcases hz : (η m).1 with _ | ua0
  · refine bind_congr fun ua => ?_
    rw [cellStep_U tgt b _ q m x hs ua (by simp) (by simp [h1 hz])]
    simp only [Function.update_idem, Function.update_self, map_bind, map_pure, bind_pure_comp,
      Functor.map_map, Function.comp_def]
  · simp only [touchD, pure_bind]
    rw [cellStep_U tgt b _ q m x hs ua0 (by simp) (by simpa using h2 ua0 hz)]
    simp only [Function.update_idem, Function.update_self, map_bind, map_pure, bind_pure_comp,
      Functor.map_map, Function.comp_def]

theorem raw97_mkS_S (b : SecAdvance.State) (η : Message → Hid) (q : Query) (m : Message) (x : Salt)
    (hc : b.cache q = none) (hq : cellOf q = some (m, x)) (r0 : SecAdvance.Row) (hs : b.signed m = some r0) :
    raw97 tgt q (mkS b η) =
      (fun w => (w.1, mkS (cacheB b q w.1) (Function.update η m w.2))) <$> kernS tgt x (η m) := by
  rw [raw97_cell tgt b η q m x hc hq]
  unfold kernS
  rw [map_bind]
  refine bind_congr fun ua => ?_
  rw [cellStep_S tgt b _ q m x r0 hs ua (by simp)]
  simp only [Function.update_idem, Function.update_self, map_bind, map_pure, bind_pure_comp,
    Functor.map_map, Function.comp_def]

theorem sign97_mkS (b : SecAdvance.State) (η : Message → Hid) (m : Message) (hs : b.signed m = none) :
    (fun z => (z.1, z.2.1)) <$> sign97 tgt (mkS b η) m [] =
      (fun w => (w.1, mkS (SecAdvance.install tgt b m w.1) (Function.update η m w.2))) <$>
        kernSign tgt (η m) := by
  have hs' : (mkS b η).base.signed m = none := hs
  unfold sign97; rw [hs']; dsimp only
  rw [touch_mkS, bind_map_left]
  unfold kernSign
  rw [map_bind, map_bind]
  refine bind_congr fun ua => ?_
  have hf : (mkS b (Function.update η m (some ua, (η m).2))).flags m = (η m).2 := by simp [mkS]
  unfold rowOf rowOfo signStep97
  rcases hk : SecAdvance.stop tgt ua.1 with _ | k
  · dsimp only; rw [map_pure, map_pure, installIt_mkS]
  · dsimp only
    rw [hf]
    rcases hfl : (η m).2 with _ | xe
    · dsimp only; rw [map_pure, map_pure, installIt_mkS]
    · dsimp only; rw [map_pure, map_pure, installIt_mkS]

theorem sign97_mkS_signed (b : SecAdvance.State) (η : Message → Hid) (m : Message) (r : SecAdvance.Row)
    (hs : b.signed m = some r) :
    (fun z => (z.1, z.2.1)) <$> sign97 tgt (mkS b η) m [] = pure (r, mkS b η) := by
  have hs' : (mkS b η).base.signed m = some r := hs
  unfold sign97; rw [hs']; rfl

theorem prog_coin (b : SecAdvance.State) (η : Message → Hid) (n : ℕ) :
    (programmed97 tgt (.inl (.inl n))).run (mkS b η) =
      (fun x => (x, mkS b η)) <$> (query (spec := unifSpec) n : ProbComp _) := rfl

theorem prog_hash_ne (b : SecAdvance.State) (η : Message → Hid) (q : Query) (h : tagOf q ≠ 3) :
    (programmed97 tgt (.inl (.inr q))).run (mkS b η) = (fun z => (z.1, mkS z.2 η)) <$> SecAdvance.raw q b := by
  show (if tagOf q = 3 then raw97 tgt q (mkS b η)
    else (fun z => (z.1, { mkS b η with base := z.2 })) <$> SecAdvance.raw q (mkS b η).base) = _
  rw [if_neg h]
  rfl

theorem prog_hash_3 (b : SecAdvance.State) (η : Message → Hid) (q : Query) (h : tagOf q = 3) :
    (programmed97 tgt (.inl (.inr q))).run (mkS b η) = raw97 tgt q (mkS b η) := by
  show (if tagOf q = 3 then raw97 tgt q (mkS b η)
    else (fun z => (z.1, { mkS b η with base := z.2 })) <$> SecAdvance.raw q (mkS b η).base) = _
  rw [if_pos h]

theorem prog_sign (b : SecAdvance.State) (η : Message → Hid) (m : Message) :
    (programmed97 tgt (.inr m)).run (mkS b η) = (fun z => (z.1, z.2.1)) <$> sign97 tgt (mkS b η) m [] := rfl

end

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3


namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open scoped ENNReal
open Polynomial

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

noncomputable section

variable (tgt : Nat → Nat)

/-- Classical equality on the big hidden types (never let instance search build `Fin (2^25) → BitVec 256`
decisions). -/
noncomputable instance (priority := high) instDecEqPair : DecidableEq Pair := Classical.decEq _
noncomputable instance (priority := high) instDecEqHid : DecidableEq Hid := Classical.decEq _

/-! ## C. Posterior weights, the potential, the per-message configuration -/

/-! `Ef`, `agree`, `bitsOf`, `Wt` and `n2_model` live in `Salt97/P3N2Model.lean`. -/

/-- Posterior weight of a hidden pair, given the observed answers `y` on `S`. -/
noncomputable def post (S : Finset Salt) (y : Salt → BitVec 256) (ua : Pair) : ℝ≥0∞ :=
  Pr[= ua | drawPair tgt] * Ef (fun f => agree (eagerAns tgt ua.1 ua.2 f) S y)

/-- Potential mass of a hidden pair (`W(SW)/2^97` against the posterior on `S`). -/
noncomputable def psi (SW S : Finset Salt) (y : Salt → BitVec 256) (ua : Pair) : ℝ≥0∞ :=
  Pr[= ua | drawPair tgt] *
    Ef (fun f => agree (eagerAns tgt ua.1 ua.2 f) S y * ((Wt tgt SW (eagerAns tgt ua.1 ua.2 f) : ℝ≥0∞) / 2 ^ 97))

noncomputable def postT (S : Finset Salt) (y : Salt → BitVec 256) : ℝ≥0∞ := ∑ ua : Pair, post tgt S y ua

noncomputable def psiT (SW S : Finset Salt) (y : Salt → BitVec 256) : ℝ≥0∞ := ∑ ua : Pair, psi tgt SW S y ua

/-- The flag of `ua` once the salts `S` were queried while unsigned, from the honest index. -/
noncomputable def flagOfo (ua : Pair) (S : Finset Salt) (k : Option ℕ) : Option (Salt × BitVec 256) :=
  match k with
  | some k => if foldSalt (saltOf ua.1.1) k ∈ S then some (foldSalt (saltOf ua.1.1) k, ua.2) else none
  | none => none

noncomputable def flagOf (ua : Pair) (S : Finset Salt) : Option (Salt × BitVec 256) :=
  flagOfo ua S (SecAdvance.stop tgt ua.1)

/-- Per-message configuration: `(C, D)` for an unsigned message (posterior mass `C` on touched pairs, mass `D` on
"untouched"), `W` the weight of a signed message. -/
structure MCfg where
  C : ℝ≥0∞
  D : ℝ≥0∞
  W : Hid → ℝ≥0∞

/-- Generic unsigned weight: mass `D` on the untouched entry, `C·π` on touched pairs carrying their flag. -/
noncomputable def wU {P FL : Type} [DecidableEq FL] (D C : ℝ≥0∞) (π : P → ℝ≥0∞) (φ : P → FL) (fl0 : FL)
    (z : Option P × FL) : ℝ≥0∞ :=
  match z.1 with
  | none => if z.2 = fl0 then D else 0
  | some ua => if z.2 = φ ua then C * π ua else 0

/-- Per-message weight. -/
noncomputable def wOf (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) (z : Hid) : ℝ≥0∞ :=
  match b.signed m with
  | some _ => (cfg m).W z
  | none => wU (cfg m).D (cfg m).C (post tgt (Sof b m) (yOf b m)) (fun ua => flagOf tgt ua (Sof b m)) none z

/-- Per-message factor of the bound. -/
noncomputable def facOf (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) : ℝ≥0∞[X] :=
  match b.signed m with
  | some _ => C (∑ z, (cfg m).W z) + C (∑ z, (cfg m).W z * (if z.2.isSome = true then 1 else 0)) * X
  | none => C ((cfg m).D + (cfg m).C * postT tgt (Sof b m) (yOf b m)) +
      C ((cfg m).C * psiT tgt (Sof b m) (Sof b m) (yOf b m)) * X

/-- Admissibility: an unsigned message with "untouched" mass has no observed salt. -/
def Adm (b : SecAdvance.State) (cfg : Message → MCfg) : Prop :=
  ∀ m, b.signed m = none → (cfg m).D ≠ 0 → Sof b m = ∅

/-! ### Generic algebra over abstract finite types

Every big-sum identity is stated over abstract `Fintype`s: a rewrite on a concrete type built from `BitVec` would let
`kabstract` delta-unfold `Finset.sum` and enumerate `Finset.univ`. -/

/-- The product-weighted sum over hidden data. -/
noncomputable def ExW {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (ω : ι → κ → ℝ≥0∞)
    (F : (ι → κ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ η : ι → κ, (∏ m, ω m (η m)) * F η

section Gen
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem exW_mono {ω ω' : ι → κ → ℝ≥0∞} (h : ∀ m z, ω m z ≤ ω' m z) (F : (ι → κ) → ℝ≥0∞) :
    ExW ω F ≤ ExW ω' F :=
  Finset.sum_le_sum fun η _ => mul_le_mul' (Finset.prod_le_prod' fun m _ => h m (η m)) le_rfl

theorem exW_congr {ω : ι → κ → ℝ≥0∞} {F G : (ι → κ) → ℝ≥0∞}
    (h : ∀ η, (∀ m, ω m (η m) ≠ 0) → F η = G η) : ExW ω F = ExW ω G := by
  refine Finset.sum_congr rfl fun η _ => ?_
  rcases Classical.em (∀ m, ω m (η m) ≠ 0) with hη | hη
  · rw [h η hη]
  · push_neg at hη
    obtain ⟨m, hm⟩ := hη
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul, zero_mul]

theorem exW_ev (ω : ι → κ → ℝ≥0∞) {Y : Type} (mx : ProbComp Y) (G : Y → (ι → κ) → ℝ≥0∞) :
    ExW ω (fun η => expectedValue mx (fun y => G y η)) = expectedValue mx (fun y => ExW ω (G y)) := by
  unfold ExW
  rw [expectedValue_finsetSum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Salt97.EarlyTail.ev_const_mul]

/-- **The exchange lemma**: one step of a per-message kernel at message `m`, summed against product weights, is the
sum over answers of the product weights with `m`'s factor updated. -/
theorem exW_kernel {Y : Type} [Fintype Y] (ω : ι → κ → ℝ≥0∞) (m : ι)
    (K : κ → Y × κ → ℝ≥0∞) (G : Y → (ι → κ) → ℝ≥0∞) :
    ExW ω (fun η => ∑ w : Y × κ, K (η m) w * G w.1 (Function.update η m w.2)) =
      ∑ y : Y, ExW (Function.update ω m (fun z' => ∑ z, ω m z * K z (y, z'))) (G y) := by
  unfold ExW
  have hsplit : ∀ (ω' : ι → κ → ℝ≥0∞) (η : ι → κ),
      ∏ m', ω' m' (η m') = ω' m (η m) * ∏ m' ∈ Finset.univ.erase m, ω' m' (η m') := fun ω' η =>
    (Finset.mul_prod_erase Finset.univ (fun m' => ω' m' (η m')) (Finset.mem_univ m)).symm
  have hupd : ∀ (W : κ → ℝ≥0∞) (η : ι → κ),
      ∏ m' ∈ Finset.univ.erase m, Function.update ω m W m' (η m') =
        ∏ m' ∈ Finset.univ.erase m, ω m' (η m') := fun W η =>
    Finset.prod_congr rfl fun m' hm' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  have hrest : ∀ (η : ι → κ) (z' : κ),
      ∏ m' ∈ Finset.univ.erase m, ω m' (Function.update η m z' m') =
        ∏ m' ∈ Finset.univ.erase m, ω m' (η m') := fun η z' =>
    Finset.prod_congr rfl fun m' hm' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  let e : (ι → κ) × κ ≃ (ι → κ) × κ :=
    { toFun := fun p => (Function.update p.1 m p.2, p.1 m)
      invFun := fun p => (Function.update p.1 m p.2, p.1 m)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  calc ∑ η, (∏ m', ω m' (η m')) * ∑ w : Y × κ, K (η m) w * G w.1 (Function.update η m w.2)
      = ∑ y : Y, ∑ p : (ι → κ) × κ,
          (∏ m', ω m' (p.1 m')) * (K (p.1 m) (y, p.2) * G y (Function.update p.1 m p.2)) := by
        simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
    _ = ∑ y : Y, ∑ p : (ι → κ) × κ,
          (∏ m' ∈ Finset.univ.erase m, ω m' (p.1 m')) * (ω m p.2 * K p.2 (y, p.1 m)) * G y p.1 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Fintype.sum_equiv e _ _ fun p => ?_
        simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_idem, Function.update_eq_self]
        rw [hsplit ω p.1, hrest p.1 p.2]
        ring
    _ = ∑ y : Y, ∑ η, (∏ m', Function.update ω m (fun z' => ∑ z, ω m z * K z (y, z')) m' (η m')) * G y η := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [hsplit (Function.update ω m _) η, hupd, Function.update_self, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring

/-- `Σ_z w z·(1 + X)^{[p z]}` as a linear polynomial. -/
theorem sum_lin_gen (w : κ → ℝ≥0∞) (p : κ → Bool) :
    ∑ z, C (w z) * (1 + X : ℝ≥0∞[X]) ^ (if p z = true then 1 else 0) =
      C (∑ z, w z) + C (∑ z, w z * (if p z = true then 1 else 0)) * X := by
  have h : ∀ z, C (w z) * (1 + X : ℝ≥0∞[X]) ^ (if p z = true then 1 else 0) =
      C (w z) + C (w z * (if p z = true then 1 else 0)) * X := by
    intro z
    by_cases hz : p z = true
    · rw [if_pos hz, if_pos hz, pow_one, mul_one, mul_add, mul_one]
    · rw [if_neg hz, if_neg hz, pow_zero, mul_one, mul_zero, map_zero, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_add_distrib, map_sum, map_sum, Finset.sum_mul]

/-- The generating polynomial of a count `K η = #{m | p (η m)}` under product weights. -/
theorem leaf_poly_gen (ω : ι → κ → ℝ≥0∞) (p : κ → Bool) (K : (ι → κ) → ℕ)
    (hK : ∀ η, K η = ∑ m, if p (η m) = true then 1 else 0) (j : ℕ) :
    ExW ω (fun η => ((K η).choose j : ℝ≥0∞)) =
      (∏ m, ∑ z, C (ω m z) * (1 + X : ℝ≥0∞[X]) ^ (if p z = true then 1 else 0)).coeff j := by
  unfold ExW
  rw [Fintype.prod_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, Finset.prod_pow_eq_pow_sum, ← hK, coeff_one_add_X_pow]

end Gen

/-- A sum of linear polynomials. -/
theorem sum_lin_poly {Y : Type} [Fintype Y] (a b : Y → ℝ≥0∞) :
    ∑ y, (C (a y) + C (b y) * X : ℝ≥0∞[X]) = C (∑ y, a y) + C (∑ y, b y) * X := by
  rw [Finset.sum_add_distrib, map_sum, map_sum, Finset.sum_mul]

/-! ## D. Views: what the per-message weights read from the base -/

/-- Two bases agree on signing status and on every `H_MSG` cell. -/
def SameView (b b' : SecAdvance.State) : Prop :=
  (∀ m, b'.signed m = b.signed m) ∧ ∀ m x, b'.cache (cell97 m x) = b.cache (cell97 m x)

theorem SameView.refl (b : SecAdvance.State) : SameView b b := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem SameView.sof {b b' : SecAdvance.State} (h : SameView b b') (m : Message) : Sof b' m = Sof b m := by
  ext x; rw [mem_Sof, mem_Sof, h.2 m x]

theorem SameView.yof {b b' : SecAdvance.State} (h : SameView b b') (m : Message) : yOf b' m = yOf b m := by
  funext x; unfold yOf; rw [h.2 m x]

theorem SameView.wof {b b' : SecAdvance.State} (h : SameView b b') (cfg : Message → MCfg) :
    wOf tgt b' cfg = wOf tgt b cfg := by
  funext m z; unfold wOf; rw [h.1 m, h.sof m, h.yof m]

theorem SameView.facof {b b' : SecAdvance.State} (h : SameView b b') (cfg : Message → MCfg) :
    facOf tgt b' cfg = facOf tgt b cfg := by
  funext m; unfold facOf; rw [h.1 m, h.sof m, h.yof m]

theorem SameView.adm {b b' : SecAdvance.State} (h : SameView b b') {cfg : Message → MCfg}
    (ha : Adm b cfg) : Adm b' cfg := fun m hs hd => by
  rw [h.sof m]; exact ha m (by rw [← h.1 m]; exact hs) hd

theorem tagOf_cell97 (m : Message) (x : Salt) : tagOf (cell97 m x) = 3 := tagOf_reqHMsgFolded x m

theorem cell97_inj {m m' : Message} {x x' : Salt} (h : cell97 m x = cell97 m' x') : m = m' ∧ x = x' := by
  have := SecCodec.hMsg_input_injective h
  exact ⟨this.2, this.1⟩

theorem cellOf_spec {q : Query} {m : Message} {x : Salt} (h : cellOf q = some (m, x)) : cell97 m x = q := by
  unfold cellOf at h
  by_cases hex : ∃ p : Message × Salt, cell97 p.1 p.2 = q
  · rw [dif_pos hex] at h
    have hc := Classical.choose_spec hex
    rw [Option.some.inj h] at hc
    exact hc
  · rw [dif_neg hex] at h
    cases h

theorem cellOf_none {q : Query} (h : cellOf q = none) (m : Message) (x : Salt) : cell97 m x ≠ q := by
  unfold cellOf at h
  by_cases hex : ∃ p : Message × Salt, cell97 p.1 p.2 = q
  · rw [dif_pos hex] at h
    cases h
  · exact fun e => hex ⟨(m, x), e⟩

theorem sameView_cacheB {b : SecAdvance.State} {q : Query} (y : BitVec 256) (hq : ∀ m x, cell97 m x ≠ q) :
    SameView b (cacheB b q y) :=
  ⟨fun _ => rfl, fun m x => QueryCache.cacheQuery_of_ne _ _ (hq m x)⟩

theorem sameView_raw {b : SecAdvance.State} {q : Query} (htag : tagOf q ≠ 3)
    (z : BitVec 256 × SecAdvance.State) (hz : z ∈ support (SecAdvance.raw q b)) : SameView b z.2 := by
  have hq : ∀ m x, cell97 m x ≠ q := fun m x e => htag (e ▸ tagOf_cell97 m x)
  rw [SecAdvance.raw, support_map] at hz
  obtain ⟨⟨v, c⟩, h, rfl⟩ := hz
  rw [randomOracle.run_eq] at h
  cases hc : b.cache q with
  | some prev =>
    rw [hc] at h
    simp only [mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact SameView.refl b
  | none =>
    rw [hc] at h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h
    exact ⟨fun _ => rfl, fun m x => QueryCache.cacheQuery_of_ne _ _ (hq m x)⟩

theorem cacheB_other {b : SecAdvance.State} {m : Message} {x : Salt} {q : Query} (hq : cell97 m x = q)
    (y : BitVec 256) {m' : Message} (hm : m' ≠ m) (x' : Salt) :
    (cacheB b q y).cache (cell97 m' x') = b.cache (cell97 m' x') :=
  QueryCache.cacheQuery_of_ne _ _ (fun e => hm (cell97_inj (e.trans hq.symm)).1)

theorem sof_cacheB_self {b : SecAdvance.State} {m : Message} {x : Salt} {q : Query} (hq : cell97 m x = q)
    (y : BitVec 256) : Sof (cacheB b q y) m = insert x (Sof b m) := by
  subst hq
  ext x'
  rw [mem_Sof, Finset.mem_insert, mem_Sof]
  by_cases hx : x' = x
  · subst hx
    show (b.cache.cacheQuery (cell97 m x') y (cell97 m x')).isSome = true ↔ _
    rw [QueryCache.cacheQuery_self]
    simp only [Option.isSome_some, true_or]
  · have hne : cell97 m x' ≠ cell97 m x := fun e => hx (cell97_inj e).2
    show (b.cache.cacheQuery (cell97 m x) y (cell97 m x')).isSome = true ↔ _
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    simp only [hx, false_or]

theorem yof_cacheB_self {b : SecAdvance.State} {m : Message} {x : Salt} {q : Query} (hq : cell97 m x = q)
    (y : BitVec 256) : yOf (cacheB b q y) m = Function.update (yOf b m) x y := by
  subst hq
  funext x'
  unfold yOf
  by_cases hx : x' = x
  · subst hx
    show ((b.cache.cacheQuery (cell97 m x') y (cell97 m x') : Option (BitVec 256))).getD 0 = _
    rw [QueryCache.cacheQuery_self, Function.update_self]
    rfl
  · have hne : cell97 m x' ≠ cell97 m x := fun e => hx (cell97_inj e).2
    show ((b.cache.cacheQuery (cell97 m x) y (cell97 m x') : Option (BitVec 256))).getD 0 = _
    rw [QueryCache.cacheQuery_of_ne _ _ hne, Function.update_of_ne hx]

theorem install_other (b : SecAdvance.State) (m : Message) (r : SecAdvance.Row) {m' : Message} (hm : m' ≠ m)
    (x' : Salt) : (SecAdvance.install tgt b m r).cache (cell97 m' x') = b.cache (cell97 m' x') := by
  rw [SecAdvance.install_cache]
  cases hp : SecAdvance.programmedAnswer tgt m r (cell97 m' x') with
  | none => rfl
  | some v =>
    exfalso
    have h1 := SecAdvance.matches_addresses (SecAdvance.programmedAnswer_address hp)
    have h2 : SecAdvance.Addresses m' (cell97 m' x') := ⟨x', rfl⟩
    exact hm (SecAdvance.addresses_message h1 h2).symm

/-- Weights and factors only read the signing status and the cells of a message. -/
theorem wOf_facOf_congr {b b' : SecAdvance.State} {cfg cfg' : Message → MCfg} {m : Message}
    (hs : b'.signed m = b.signed m) (hc : ∀ x, b'.cache (cell97 m x) = b.cache (cell97 m x))
    (hcfg : cfg' m = cfg m) : wOf tgt b' cfg' m = wOf tgt b cfg m ∧ facOf tgt b' cfg' m = facOf tgt b cfg m := by
  have hS : Sof b' m = Sof b m := by
    ext x; rw [mem_Sof, mem_Sof, hc x]
  have hy : yOf b' m = yOf b m := by funext x; unfold yOf; rw [hc x]
  refine ⟨?_, ?_⟩
  · funext z; unfold wOf; rw [hs, hS, hy, hcfg]
  · unfold facOf; rw [hs, hS, hy, hcfg]

/-! ## E. Walk facts -/

theorem walkIdx_spec {x : BitVec 256} {s : Salt} {c : SecAdvance.Counter} (h : walkIdx x s = some c) :
    foldSalt (saltOf x) c.val = s :=
  (EagerL1.walkIdx_some h).symm

theorem walkIdx_fold (x : BitVec 256) (c : SecAdvance.Counter) :
    walkIdx x (foldSalt (saltOf x) c.val) = some c :=
  walkIdx_walk x c

theorem stop_lt {u : SecAdvance.Row} {k : ℕ} (h : SecAdvance.stop tgt u = some k) : k < 2 ^ 25 :=
  EagerL1.stp_some (by rw [← EagerL1.stop_eq]; exact h)

/-- If the walk index of `s` is not `k`, then `s` is not the `k`-th salt of the walk. -/
theorem fold_ne_of_idx {x : BitVec 256} {s : Salt} {k : ℕ} (hk : k < 2 ^ 25)
    (h : ∀ c, walkIdx x s = some c → c.val ≠ k) : foldSalt (saltOf x) k ≠ s := by
  intro e
  have := walkIdx_fold x ⟨k, hk⟩
  rw [show foldSalt (saltOf x) (⟨k, hk⟩ : SecAdvance.Counter).val = s from e] at this
  exact h _ this rfl

theorem flagOfo_some (ua : Pair) (S : Finset Salt) (k : ℕ) :
    flagOfo ua S (some k) =
      if foldSalt (saltOf ua.1.1) k ∈ S then some (foldSalt (saltOf ua.1.1) k, ua.2) else none := rfl

theorem flagOfo_none (ua : Pair) (S : Finset Salt) : flagOfo ua S none = none := rfl

theorem hitBo_none (k : Option ℕ) : hitBo none k = false := rfl

theorem hitBo_some_none (c : SecAdvance.Counter) : hitBo (some c) none = false := rfl

theorem hitBo_some_some (c : SecAdvance.Counter) (k : ℕ) : hitBo (some c) (some k) = decide (c.val = k) := rfl

theorem flagOf_insert (ua : Pair) {S : Finset Salt} {x : Salt} (hx : x ∉ S) :
    (if hitB tgt ua x = true then some (x, ua.2) else flagOf tgt ua S) = flagOf tgt ua (insert x S) := by
  unfold hitB flagOf
  rcases hk : SecAdvance.stop tgt ua.1 with _ | k
  · rw [flagOfo_none, flagOfo_none]
    rcases walkIdx ua.1.1 x with _ | c
    · rw [hitBo_none]; rfl
    · rw [hitBo_some_none]; rfl
  · have hkT := stop_lt tgt hk
    rw [flagOfo_some, flagOfo_some]
    rcases hw : walkIdx ua.1.1 x with _ | c
    · have hne : foldSalt (saltOf ua.1.1) k ≠ x := fold_ne_of_idx hkT (by intro c hc; rw [hw] at hc; cases hc)
      rw [hitBo_none, if_neg (by simp)]
      have hmem : (foldSalt (saltOf ua.1.1) k ∈ insert x S) ↔ (foldSalt (saltOf ua.1.1) k ∈ S) := by
        rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left hne, Or.inr⟩
      by_cases h : foldSalt (saltOf ua.1.1) k ∈ S
      · rw [if_pos h, if_pos (hmem.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (hmem.mp h'))]
    · have hxs := walkIdx_spec hw
      rw [hitBo_some_some]
      by_cases hck : c.val = k
      · subst hck
        rw [if_pos (decide_eq_true rfl), hxs, if_pos (Finset.mem_insert_self x S)]
      · have hne : foldSalt (saltOf ua.1.1) k ≠ x := fold_ne_of_idx hkT (by
          intro c' hc'; rw [hw] at hc'; cases hc'; exact hck)
        rw [if_neg (by simp [hck])]
        have hmem : (foldSalt (saltOf ua.1.1) k ∈ insert x S) ↔ (foldSalt (saltOf ua.1.1) k ∈ S) := by
          rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left hne, Or.inr⟩
        by_cases h : foldSalt (saltOf ua.1.1) k ∈ S
        · rw [if_pos h, if_pos (hmem.mpr h)]
        · rw [if_neg h, if_neg (fun h' => h (hmem.mp h'))]

theorem flagOf_none_of_hit (ua : Pair) {S : Finset Salt} {x : Salt} (hx : x ∉ S)
    (hh : hitB tgt ua x = true) : flagOf tgt ua S = none := by
  unfold hitB at hh
  unfold flagOf
  rcases hw : walkIdx ua.1.1 x with _ | c
  · rw [hw, hitBo_none] at hh; cases hh
  · rcases hk : SecAdvance.stop tgt ua.1 with _ | k
    · rfl
    · rw [hw, hk, hitBo_some_some] at hh
      have hck : c.val = k := of_decide_eq_true hh
      have hxs := walkIdx_spec hw
      rw [flagOfo_some, ← hck, hxs, if_neg hx]

theorem flagOf_empty (ua : Pair) : flagOf tgt ua ∅ = none := by
  unfold flagOf
  rcases SecAdvance.stop tgt ua.1 with _ | k
  · rfl
  · rw [flagOfo_some, if_neg (Finset.notMem_empty _)]

/-! ## F. Per-message probability lemmas -/

theorem agree_insert (e : Salt → BitVec 256) {S : Finset Salt} {x : Salt} (hx : x ∉ S)
    (y : Salt → BitVec 256) (v : BitVec 256) :
    agree e (insert x S) (Function.update y x v) = (if e x = v then 1 else 0) * agree e S y := by
  unfold agree
  rw [Finset.prod_insert hx, Function.update_self]
  refine congrArg ((if e x = v then (1 : ℝ≥0∞) else 0) * ·) (Finset.prod_congr rfl fun z hz => ?_)
  have : z ≠ x := fun h => hx (by rw [← h]; exact hz)
  rw [Function.update_of_ne this]

theorem eagerAns_update_ne (u : SecAdvance.Row) (a : BitVec 256) (f : Salt → BitVec 256) {x z : Salt}
    (hzx : z ≠ x) (w : BitVec 256) : eagerAns tgt u a (Function.update f x w) z = eagerAns tgt u a f z := by
  unfold eagerAns
  rw [Function.update_of_ne hzx]

theorem agree_update (u : SecAdvance.Row) (a : BitVec 256) (f : Salt → BitVec 256) {S : Finset Salt} {x : Salt}
    (hx : x ∉ S) (y : Salt → BitVec 256) (w : BitVec 256) :
    agree (eagerAns tgt u a (Function.update f x w)) S y = agree (eagerAns tgt u a f) S y := by
  unfold agree
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [eagerAns_update_ne tgt u a f (fun h => hx (by rw [← h]; exact hz)) w]

section EvGen
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R] [SampleableType R]
  [SampleableType (D → R)]

/-- Resampling one coordinate of a uniform table (generic: abstract types). -/
theorem ev_update_gen (x : D) (G : (D → R) → ℝ≥0∞) :
    expectedValue ($ᵗ (D → R)) G =
      expectedValue ($ᵗ R) (fun u => expectedValue ($ᵗ (D → R)) (fun g => G (Function.update g x u))) := by
  have h := evalSPMF_uniformSample_bind_update (D := D) (R := R) x
  rw [← expectedValue_congr (mx := ($ᵗ R >>= fun u => $ᵗ (D → R) >>= fun g =>
      (pure (Function.update g x u) : ProbComp (D → R))))
    (fun y => by rw [probOutput_def, probOutput_def, h]) G]
  simp only [expectedValue_bind, expectedValue_pure]

/-- A fresh coordinate of a uniform table is independent of the rest (generic). -/
theorem ev_coord_gen (x : D) (v : R) (A : (D → R) → ℝ≥0∞) (hA : ∀ f w, A (Function.update f x w) = A f) :
    expectedValue ($ᵗ (D → R)) (fun f => (if f x = v then 1 else 0) * A f) =
      expectedValue ($ᵗ (D → R)) A * Pr[= v | $ᵗ R] := by
  rw [ev_update_gen x]
  simp only [Function.update_self, hA]
  simp_rw [show ∀ u : R, expectedValue ($ᵗ (D → R)) (fun g => (if u = v then (1 : ℝ≥0∞) else 0) * A g) =
      (if u = v then 1 else 0) * expectedValue ($ᵗ (D → R)) A from fun u => Salt97.EarlyTail.ev_const_mul _ _ _]
  rw [expectedValue_mul_const, expectedValue_ite_one, mul_comm, probEvent_eq_eq_probOutput]

end EvGen

/-- Resampling one coordinate of the uniform table. -/
theorem Ef_update (x : Salt) (G : (Salt → BitVec 256) → ℝ≥0∞) :
    Ef G = expectedValue ($ᵗ BitVec 256) (fun u => Ef (fun g => G (Function.update g x u))) :=
  ev_update_gen x G

/-- A fresh coordinate of the uniform table is independent of the rest. -/
theorem Ef_coord (x : Salt) (v : BitVec 256) (A : (Salt → BitVec 256) → ℝ≥0∞)
    (hA : ∀ f w, A (Function.update f x w) = A f) :
    Ef (fun f => (if f x = v then 1 else 0) * A f) = Ef A * Pr[= v | $ᵗ BitVec 256] :=
  ev_coord_gen x v A hA

theorem Ef_const_mul (c : ℝ≥0∞) (A : (Salt → BitVec 256) → ℝ≥0∞) :
    Ef (fun f => c * A f) = c * Ef A := by
  unfold Ef; rw [Salt97.EarlyTail.ev_const_mul]

/-- **Factorization**: one more observed cell multiplies the posterior by the answer likelihood. -/
theorem post_insert (ua : Pair) {S : Finset Salt} {x : Salt} (hx : x ∉ S) (y : Salt → BitVec 256)
    (v : BitVec 256) :
    post tgt (insert x S) (Function.update y x v) ua = post tgt S y ua * Pr[= v | ansU tgt ua x] := by
  unfold post
  simp_rw [agree_insert _ hx]
  rw [mul_assoc]
  refine congrArg (Pr[= ua | drawPair tgt] * ·) ?_
  have hA : ∀ f w, agree (eagerAns tgt ua.1 ua.2 (Function.update f x w)) S y =
      agree (eagerAns tgt ua.1 ua.2 f) S y := fun f w => agree_update tgt ua.1 ua.2 f hx y w
  -- the answer at `x` is fresh (`f x`) or determined (independent of `f`)
  have fresh : (∀ f, eagerAns tgt ua.1 ua.2 f x = f x) → ansU tgt ua x = $ᵗ BitVec 256 →
      Ef (fun f => (if eagerAns tgt ua.1 ua.2 f x = v then 1 else 0) * agree (eagerAns tgt ua.1 ua.2 f) S y) =
        Ef (fun f => agree (eagerAns tgt ua.1 ua.2 f) S y) * Pr[= v | ansU tgt ua x] := by
    intro he ha
    simp_rw [he]
    rw [ha]
    exact Ef_coord x v _ hA
  have det : ∀ d, (∀ f, eagerAns tgt ua.1 ua.2 f x = d) → ansU tgt ua x = pure d →
      Ef (fun f => (if eagerAns tgt ua.1 ua.2 f x = v then 1 else 0) * agree (eagerAns tgt ua.1 ua.2 f) S y) =
        Ef (fun f => agree (eagerAns tgt ua.1 ua.2 f) S y) * Pr[= v | ansU tgt ua x] := by
    intro d he ha
    simp_rw [he]
    rw [ha, Ef_const_mul, probOutput_pure, mul_comm]
    by_cases hdv : d = v
    · subst hdv; simp
    · simp [hdv, Ne.symm hdv]
  have ea : ∀ f, eagerAns tgt ua.1 ua.2 f x =
      eagerAt ua.1 ua.2 (f x) (walkIdx ua.1.1 x) (SecAdvance.stop tgt ua.1) := fun f => rfl
  rcases hw : walkIdx ua.1.1 x with _ | c
  · exact fresh (fun f => by rw [ea, hw]; rfl) (ansU_none tgt hw)
  · rcases hk : SecAdvance.stop tgt ua.1 with _ | k
    · exact det _ (fun f => by rw [ea, hw, hk]; rfl) (ansU_snone tgt hw hk)
    · by_cases h1 : c.val < k
      · exact det _ (fun f => by rw [ea, hw, hk]; exact if_pos h1) (ansU_lt tgt hw hk h1)
      · by_cases h2 : c.val = k
        · exact det _ (fun f => by
            rw [ea, hw, hk]
            show (if c.val < k then _ else if c.val = k then _ else _) = _
            rw [if_neg h1, if_pos h2]) (ansU_eq tgt hw hk h2)
        · exact fresh (fun f => by
            rw [ea, hw, hk]
            show (if c.val < k then _ else if c.val = k then _ else _) = _
            rw [if_neg h1, if_neg h2]) (ansU_gt tgt hw hk h1 h2)

theorem sum_post_insert (ua : Pair) {S : Finset Salt} {x : Salt} (hx : x ∉ S) (y : Salt → BitVec 256) :
    ∑ v : BitVec 256, post tgt (insert x S) (Function.update y x v) ua = post tgt S y ua := by
  unfold post
  simp_rw [agree_insert _ hx]
  rw [← Finset.mul_sum]
  refine congrArg (Pr[= ua | drawPair tgt] * ·) ?_
  unfold Ef
  rw [← expectedValue_finsetSum]
  have hfun : (fun f => ∑ v : BitVec 256, (if eagerAns tgt ua.1 ua.2 f x = v then (1 : ℝ≥0∞) else 0) *
      agree (eagerAns tgt ua.1 ua.2 f) S y) = (fun f => agree (eagerAns tgt ua.1 ua.2 f) S y) := by
    funext f
    rw [← Finset.sum_mul, Finset.sum_ite_eq Finset.univ (eagerAns tgt ua.1 ua.2 f x) (fun _ => (1 : ℝ≥0∞)),
      if_pos (Finset.mem_univ _), one_mul]
  rw [hfun]

theorem sum_psi_insert (SW : Finset Salt) (ua : Pair) {S : Finset Salt} {x : Salt} (hx : x ∉ S)
    (y : Salt → BitVec 256) :
    ∑ v : BitVec 256, psi tgt SW (insert x S) (Function.update y x v) ua = psi tgt SW S y ua := by
  unfold psi
  simp_rw [agree_insert _ hx]
  rw [← Finset.mul_sum]
  refine congrArg (Pr[= ua | drawPair tgt] * ·) ?_
  unfold Ef
  rw [← expectedValue_finsetSum]
  have hfun : (fun f => ∑ v : BitVec 256, (if eagerAns tgt ua.1 ua.2 f x = v then (1 : ℝ≥0∞) else 0) *
      agree (eagerAns tgt ua.1 ua.2 f) S y * ((Wt tgt SW (eagerAns tgt ua.1 ua.2 f) : ℝ≥0∞) / 2 ^ 97)) =
      (fun f => agree (eagerAns tgt ua.1 ua.2 f) S y * ((Wt tgt SW (eagerAns tgt ua.1 ua.2 f) : ℝ≥0∞) / 2 ^ 97)) := by
    funext f
    simp_rw [mul_assoc]
    rw [← Finset.sum_mul, Finset.sum_ite_eq Finset.univ (eagerAns tgt ua.1 ua.2 f x) (fun _ => (1 : ℝ≥0∞)),
      if_pos (Finset.mem_univ _), one_mul]
  rw [hfun]

theorem Ef_one : Ef (fun _ => (1 : ℝ≥0∞)) = 1 := by
  unfold Ef
  exact expectedValue_const probFailure_eq_zero 1

theorem sum_probOutput_drawPair : ∑ ua : Pair, Pr[= ua | drawPair tgt] = 1 := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact tsum_probOutput_eq_one' probFailure_eq_zero

theorem post_empty (y : Salt → BitVec 256) (ua : Pair) : post tgt ∅ y ua = Pr[= ua | drawPair tgt] := by
  unfold post agree; simp only [Finset.prod_empty, Ef_one, mul_one]

theorem postT_empty (y : Salt → BitVec 256) : postT tgt ∅ y = 1 := by
  unfold postT
  simp only [post_empty]
  exact sum_probOutput_drawPair tgt

theorem Ef_zero : Ef (fun _ => (0 : ℝ≥0∞)) = 0 := by
  unfold Ef; rw [expectedValue_def]; simp only [mul_zero, tsum_zero]

theorem psiT_empty (y : Salt → BitVec 256) : psiT tgt ∅ ∅ y = 0 := by
  unfold psiT psi Wt
  simp only [Salt97.AdaptivePoissonDom.Wc_empty, Nat.cast_zero, ENNReal.zero_div, mul_zero, Ef_zero,
    Finset.sum_const_zero]

/-! ## G. The model inequalities (N2: potential step, N3: leaf) -/

/-! ## G. The model inequalities (N2: potential step, N3: leaf)

All sum/expectation algebra is done over abstract types and abstract expectation operators; the concrete instances pass
only constants and partial applications, so the kernel checks every instance syntactically (a beta-redex under `≤` or
`*` on `ℝ≥0∞` makes the kernel unfold the order/multiplication and evaluate sums over `BitVec 256`). -/

section GenG
variable {P U A T R E Sx Yx Fl : Type}

theorem ev_fintype_gen {α : Type} [Fintype α] (mx : ProbComp α) (g : α → ℝ≥0∞) :
    expectedValue mx g = ∑ x, Pr[= x | mx] * g x := by
  rw [expectedValue_def, tsum_fintype]

/-- Mixing a pre-sampled pair through a keyed map with a product law (abstract expectation operators). -/
theorem mix_gen [Fintype P] (pre : ProbComp P) (p1 : P → U) (p2 : P → A) (kr : U → R) (ev : U → A → T → E)
    (tab : ProbComp T) (sr : ProbComp R) (te : ProbComp E)
    (EV : (T → ℝ≥0∞) → ℝ≥0∞) (hEV : ∀ g, EV g = expectedValue tab g)
    (EVr : (R → ℝ≥0∞) → ℝ≥0∞) (hEVr : ∀ g, EVr g = expectedValue sr g)
    (EVe : (E → ℝ≥0∞) → ℝ≥0∞) (hEVe : ∀ g, EVe g = expectedValue te g)
    (hL : 𝒮[pre >>= fun ua => tab >>= fun f => (pure (kr (p1 ua), ev (p1 ua) (p2 ua) f) : ProbComp (R × E))] =
      𝒮[sr >>= fun r => te >>= fun e => (pure (r, e) : ProbComp (R × E))])
    (h : R → E → ℝ≥0∞) :
    ∑ ua, Pr[= ua | pre] * EV (fun f => h (kr (p1 ua)) (ev (p1 ua) (p2 ua) f)) =
      EVr (fun r => EVe (fun e => h r e)) := by
  simp only [hEV, hEVr, hEVe]
  have h1 := expectedValue_congr
    (mx := pre >>= fun ua => tab >>= fun f => (pure (kr (p1 ua), ev (p1 ua) (p2 ua) f) : ProbComp (R × E)))
    (my := sr >>= fun r => te >>= fun e => (pure (r, e) : ProbComp (R × E)))
    (fun p => by rw [probOutput_def, probOutput_def, hL]) (fun p => h p.1 p.2)
  simp only [expectedValue_bind, expectedValue_pure] at h1
  rw [ev_fintype_gen] at h1
  exact h1

/-- The second-component marginal of `mix_gen`. -/
theorem mixE_gen [Fintype P] (pre : ProbComp P) (p1 : P → U) (p2 : P → A) (kr : U → R) (ev : U → A → T → E)
    (tab : ProbComp T) (sr : ProbComp R) (te : ProbComp E)
    (EV : (T → ℝ≥0∞) → ℝ≥0∞) (hEV : ∀ g, EV g = expectedValue tab g)
    (EVe : (E → ℝ≥0∞) → ℝ≥0∞) (hEVe : ∀ g, EVe g = expectedValue te g)
    (hL : 𝒮[pre >>= fun ua => tab >>= fun f => (pure (kr (p1 ua), ev (p1 ua) (p2 ua) f) : ProbComp (R × E))] =
      𝒮[sr >>= fun r => te >>= fun e => (pure (r, e) : ProbComp (R × E))])
    (hsr : Pr[⊥ | sr] = 0) (g : E → ℝ≥0∞) :
    ∑ ua, Pr[= ua | pre] * EV (fun f => g (ev (p1 ua) (p2 ua) f)) = EVe g := by
  have h := mix_gen pre p1 p2 kr ev tab sr te EV hEV (expectedValue sr) (fun _ => rfl) EVe hEVe hL
    (fun _ e => g e)
  exact h.trans (expectedValue_const hsr _)

theorem swap_gen [Fintype R] [Fintype E] (sr : ProbComp R) (te : ProbComp E)
    (EVr : (R → ℝ≥0∞) → ℝ≥0∞) (hEVr : ∀ g, EVr g = expectedValue sr g)
    (EVe : (E → ℝ≥0∞) → ℝ≥0∞) (hEVe : ∀ g, EVe g = expectedValue te g) (h : R → E → ℝ≥0∞) :
    EVr (fun r => EVe (fun e => h r e)) = EVe (fun e => EVr (fun r => h r e)) := by
  simp only [hEVr, hEVe, ev_fintype_gen, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_
  ring

theorem ind_gen [Fintype R] [DecidableEq R] (sr : ProbComp R) (κ : ℝ≥0∞) (hsr : ∀ r, Pr[= r | sr] = κ⁻¹)
    (B : Finset R) :
    expectedValue sr (fun r => if r ∈ B then (1 : ℝ≥0∞) else 0) = (B.card : ℝ≥0∞) * κ⁻¹ := by
  rw [ev_fintype_gen]
  simp only [hsr, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **N3, generic**: the flagged posterior mass is at most the potential (pathwise count `≤ W`). -/
theorem leaf_gen [Fintype P] [DecidableEq R] (pre : ProbComp P) (p1 : P → U) (p2 : P → A)
    (EV : (T → ℝ≥0∞) → ℝ≥0∞) (EVr : (R → ℝ≥0∞) → ℝ≥0∞) (EVe : (E → ℝ≥0∞) → ℝ≥0∞)
    (ev : U → A → T → E) (kr : U → R) (ag : E → Sx → Yx → ℝ≥0∞) (W : Sx → E → ℕ) (κ : ℝ≥0∞)
    (S : Sx) (y : Yx) (fl : P → Sx → Option Fl) (bad : Sx → E → Finset R)
    (po ps : P → ℝ≥0∞) (psT : ℝ≥0∞)
    (hpo : ∀ ua, po ua = Pr[= ua | pre] * EV (fun f => ag (ev (p1 ua) (p2 ua) f) S y))
    (hps : ∀ ua, ps ua = Pr[= ua | pre] * EV (fun f => ag (ev (p1 ua) (p2 ua) f) S y *
      ((W S (ev (p1 ua) (p2 ua) f) : ℝ≥0∞) / κ)))
    (hpsT : psT = ∑ ua, ps ua)
    (hmixRE : ∀ h : R → E → ℝ≥0∞, ∑ ua, Pr[= ua | pre] * EV (fun f => h (kr (p1 ua)) (ev (p1 ua) (p2 ua) f)) =
      EVr (fun r => EVe (fun e => h r e)))
    (hmixE : ∀ g : E → ℝ≥0∞, ∑ ua, Pr[= ua | pre] * EV (fun f => g (ev (p1 ua) (p2 ua) f)) = EVe g)
    (hswap : ∀ h : R → E → ℝ≥0∞, EVr (fun r => EVe (fun e => h r e)) = EVe (fun e => EVr (fun r => h r e)))
    (hcm : ∀ (c : ℝ≥0∞) (g : R → ℝ≥0∞), EVr (fun r => c * g r) = c * EVr g)
    (hind : ∀ B : Finset R, EVr (fun r => if r ∈ B then (1 : ℝ≥0∞) else 0) = (B.card : ℝ≥0∞) * κ⁻¹)
    (hmono : ∀ g1 g2 : E → ℝ≥0∞, (∀ e, g1 e ≤ g2 e) → EVe g1 ≤ EVe g2)
    (hEVc : ∀ (c : ℝ≥0∞) (g : T → ℝ≥0∞), EV (fun f => g f * c) = EV g * c)
    (hbridge : ∀ ua, Pr[= ua | pre] ≠ 0 → ∀ f,
      (if kr (p1 ua) ∈ bad S (ev (p1 ua) (p2 ua) f) then (1 : ℝ≥0∞) else 0) =
        (if (fl ua S).isSome = true then 1 else 0))
    (hbW : ∀ e, (bad S e).card ≤ W S e) :
    ∑ ua, po ua * (if (fl ua S).isSome = true then 1 else 0) ≤ psT := by
  have hterm : ∀ ua, po ua * (if (fl ua S).isSome = true then 1 else 0) =
      Pr[= ua | pre] * EV (fun f => ag (ev (p1 ua) (p2 ua) f) S y *
        (if kr (p1 ua) ∈ bad S (ev (p1 ua) (p2 ua) f) then (1 : ℝ≥0∞) else 0)) := by
    intro ua
    rw [hpo]
    rcases eq_or_ne (Pr[= ua | pre]) 0 with h0 | h0
    · simp only [h0, zero_mul]
    · have hfun : (fun f => ag (ev (p1 ua) (p2 ua) f) S y *
          (if kr (p1 ua) ∈ bad S (ev (p1 ua) (p2 ua) f) then (1 : ℝ≥0∞) else 0)) =
          (fun f => ag (ev (p1 ua) (p2 ua) f) S y * (if (fl ua S).isSome = true then 1 else 0)) :=
        funext fun f => by rw [hbridge ua h0 f]
      rw [hfun, hEVc, mul_assoc]
  rw [Finset.sum_congr rfl fun ua _ => hterm ua,
    hmixRE (fun r e => ag e S y * (if r ∈ bad S e then (1 : ℝ≥0∞) else 0)), hswap]
  have hin : ∀ e, EVr (fun r => ag e S y * (if r ∈ bad S e then (1 : ℝ≥0∞) else 0)) =
      ag e S y * ((bad S e).card * κ⁻¹) := fun e => by rw [hcm, hind]
  simp only [hin]
  rw [hpsT, Finset.sum_congr rfl fun ua _ => hps ua, hmixE (fun e => ag e S y * ((W S e : ℝ≥0∞) / κ))]
  refine hmono _ _ fun e => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbW e)) zero_le

/-- **N2, generic**: the potential step from the model inequality on the uniform table. -/
theorem step_gen [Fintype P] (pre : ProbComp P) (p1 : P → U) (p2 : P → A)
    (EV : (T → ℝ≥0∞) → ℝ≥0∞) (EVe : (E → ℝ≥0∞) → ℝ≥0∞)
    (ev : U → A → T → E) (ag : E → Sx → Yx → ℝ≥0∞) (W : Sx → E → ℕ) (κ q : ℝ≥0∞) (S S' : Sx) (y : Yx)
    (ps ps' po : P → ℝ≥0∞) (psT psT' poT : ℝ≥0∞)
    (hps : ∀ ua, ps ua = Pr[= ua | pre] * EV (fun f => ag (ev (p1 ua) (p2 ua) f) S y *
      ((W S' (ev (p1 ua) (p2 ua) f) : ℝ≥0∞) / κ)))
    (hps' : ∀ ua, ps' ua = Pr[= ua | pre] * EV (fun f => ag (ev (p1 ua) (p2 ua) f) S y *
      ((W S (ev (p1 ua) (p2 ua) f) : ℝ≥0∞) / κ)))
    (hpo : ∀ ua, po ua = Pr[= ua | pre] * EV (fun f => ag (ev (p1 ua) (p2 ua) f) S y))
    (hpsT : psT = ∑ ua, ps ua) (hpsT' : psT' = ∑ ua, ps' ua) (hpoT : poT = ∑ ua, po ua)
    (hmixE : ∀ g : E → ℝ≥0∞, ∑ ua, Pr[= ua | pre] * EV (fun f => g (ev (p1 ua) (p2 ua) f)) = EVe g)
    (hmodel : EVe (fun e => ag e S y * ((W S' e : ℝ≥0∞) / κ)) ≤
      EVe (fun e => ag e S y * ((W S e : ℝ≥0∞) / κ)) + q * EVe (fun e => ag e S y)) :
    psT ≤ psT' + q * poT := by
  rw [hpsT, hpsT', hpoT, Finset.sum_congr rfl fun ua _ => hps ua, Finset.sum_congr rfl fun ua _ => hps' ua,
    Finset.sum_congr rfl fun ua _ => hpo ua, hmixE (fun e => ag e S y * ((W S' e : ℝ≥0∞) / κ)),
    hmixE (fun e => ag e S y * ((W S e : ℝ≥0∞) / κ)), hmixE (fun e => ag e S y)]
  exact hmodel

end GenG

/-! ### Walk bridge: the honest output read on the eager answers -/

/-- `List.find?` over `range' s n` is `findCtrAux`. -/
theorem find_range'_eq (p : ℕ → Bool) : ∀ (n s : ℕ), (List.range' s n).find? p = Spec.findCtrAux p n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have e1 : Spec.findCtrAux p (n + 1) s = if p s then some s else Spec.findCtrAux p n (s + 1) := rfl
    rw [e1, List.range'_succ, ← ih (s + 1)]
    cases h : p s <;> simp [List.find?, h]

theorem findCtrAux_congr (p q : ℕ → Bool) : ∀ (n s : ℕ), (∀ i, s ≤ i → i < s + n → p i = q i) →
    Spec.findCtrAux p n s = Spec.findCtrAux q n s := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    have e1 : Spec.findCtrAux p (n + 1) s = if p s then some s else Spec.findCtrAux p n (s + 1) := rfl
    have e2 : Spec.findCtrAux q (n + 1) s = if q s then some s else Spec.findCtrAux q n (s + 1) := rfl
    rw [e1, e2, h s le_rfl (by omega), ih (s + 1) fun i h1 h2 => h i (by omega) (by omega)]

/-- The counter-mode signer as `findCtrAux` (generic carrier). -/
theorem fA_eq_findCtr {G Ω : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Ω] [DecidableEq Ω]
    (acc : Ω → Bool) (d : G) (T : ℕ) (a : G → Ω) (R₀ : G) :
    Salt97.AdaptivePoissonDom.fA acc d T a R₀ =
      (Spec.findCtrAux (fun i => acc (a (R₀ + i • d))) T 0).map (fun i => R₀ + i • d) := by
  show ((List.range T).find? (fun i => acc (a (R₀ + i • d)))).map (fun i => R₀ + i • d) = _
  rw [List.range_eq_range', find_range'_eq]

theorem fA_some_acc {G Ω : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Ω] [DecidableEq Ω]
    (acc : Ω → Bool) (d : G) (T : ℕ) (a : G → Ω) (R₀ r : G)
    (h : Salt97.AdaptivePoissonDom.fA acc d T a R₀ = some r) : acc (a r) = true := by
  rw [fA_eq_findCtr] at h
  rcases hf : Spec.findCtrAux (fun i => acc (a (R₀ + i • d))) T 0 with _ | i
  · rw [hf] at h; simp at h
  · rw [hf] at h
    simp at h
    have hi := (Spec.findCtrAux_spec _ _ _ _ hf).2.2.1
    rw [← h]; exact hi

theorem fin_ofNat_eq {i : ℕ} (hi : i < 2 ^ 25) : (Fin.ofNat _ i : SecAdvance.Counter) = ⟨i, hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

theorem add_nsmul_one (s : Salt) (i : ℕ) : s + i • (1 : Salt) = foldSalt s i := by
  rw [nsmul_eq_mul, mul_one]; rfl

theorem eagerAns_fold (u : SecAdvance.Row) (a : BitVec 256) (f : Salt → BitVec 256) {i : ℕ} (hi : i < 2 ^ 25) :
    eagerAns tgt u a f (foldSalt (saltOf u.1) i) =
      eagerAt u a (f (foldSalt (saltOf u.1) i)) (some ⟨i, hi⟩) (SecAdvance.stop tgt u) := by
  have hw : walkIdx u.1 (foldSalt (saltOf u.1) i) = some ⟨i, hi⟩ := walkIdx_fold u.1 ⟨i, hi⟩
  show eagerAt u a (f (foldSalt (saltOf u.1) i)) (walkIdx u.1 (foldSalt (saltOf u.1) i))
    (SecAdvance.stop tgt u) = _
  rw [hw]

theorem eager_pred (u : SecAdvance.Row) (a : BitVec 256) (f : Salt → BitVec 256) {i : ℕ} (hi : i < 2 ^ 25) :
    Salt97.AdaptivePoissonDom.accA (bitsOf tgt (eagerAns tgt u a f (saltOf u.1 + i • (1 : Salt)))) =
      hmsgAcceptT tgt (eagerAt u a (f (foldSalt (saltOf u.1) i)) (some ⟨i, hi⟩) (SecAdvance.stop tgt u)) := by
  rw [add_nsmul_one, eagerAns_fold tgt u a f hi]
  rfl

/-- **Walk bridge**: with an accepted pending answer, the signer's first accepted salt read on the eager answers is the
honest index (`none` when the row has no accepted cell). -/
theorem fA_eager_eq (u : SecAdvance.Row) (a : BitVec 256) (f : Salt → BitVec 256) (ha : hmsgAcceptT tgt a = true) :
    Salt97.AdaptivePoissonDom.fA Salt97.AdaptivePoissonDom.accA (1 : Salt) Salt97.WALK
      (fun z => bitsOf tgt (eagerAns tgt u a f z)) (saltOf u.1) =
      (SecAdvance.stop tgt u).map (foldSalt (saltOf u.1)) := by
  rw [fA_eq_findCtr]
  have hp : SecAdvance.stop tgt u =
      Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 := rfl
  rcases hk : SecAdvance.stop tgt u with _ | k
  · have hq : Spec.findCtrAux (fun i => Salt97.AdaptivePoissonDom.accA
          (bitsOf tgt (eagerAns tgt u a f (saltOf u.1 + i • (1 : Salt))))) (2 ^ 25) 0 =
        Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 := by
      refine findCtrAux_congr _ _ (2 ^ 25) 0 fun i _ h2 => ?_
      have hi : i < 2 ^ 25 := by omega
      rw [eager_pred tgt u a f hi, hk, fin_ofNat_eq hi]
      rfl
    show Option.map _ (Spec.findCtrAux _ (2 ^ 25) 0) = Option.map _ none
    rw [hq, ← hp, hk]
    rfl
  · have hk' : Spec.findCtrAux (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = some k :=
      hp.symm.trans hk
    have hspec := Spec.findCtrAux_spec _ _ _ _ hk'
    have hklt : k < 2 ^ 25 := by have := hspec.2.1; omega
    have hq : Spec.findCtrAux (fun i => Salt97.AdaptivePoissonDom.accA
          (bitsOf tgt (eagerAns tgt u a f (saltOf u.1 + i • (1 : Salt))))) (2 ^ 25) 0 = some k := by
      refine EagerL1.findCtrAux_congr_some _ _ (2 ^ 25) 0 k hk' fun i _ hik => ?_
      have hi : i < 2 ^ 25 := lt_of_le_of_lt hik hklt
      rw [eager_pred tgt u a f hi, hk]
      rcases Nat.lt_or_ge i k with hlt | hge
      · rw [fin_ofNat_eq hi]
        show hmsgAcceptT tgt (u.2 ⟨i, hi⟩) = hmsgAcceptT tgt
          (if i < k then u.2 ⟨i, hi⟩ else if i = k then a else f (foldSalt (saltOf u.1) i))
        rw [if_pos hlt]
      · have hik' : i = k := le_antisymm hik hge
        show hmsgAcceptT tgt (u.2 (Fin.ofNat _ i)) = hmsgAcceptT tgt
          (if i < k then u.2 ⟨i, hi⟩ else if i = k then a else f (foldSalt (saltOf u.1) i))
        rw [if_neg (show ¬ i < k by omega), if_pos hik', ha]
        subst hik'
        exact hspec.2.2.1
    show Option.map _ (Spec.findCtrAux _ (2 ^ 25) 0) = Option.map (foldSalt (saltOf u.1)) (some k)
    rw [hq]
    show some (saltOf u.1 + k • (1 : Salt)) = some (foldSalt (saltOf u.1) k)
    rw [add_nsmul_one]

/-! ### Concrete ingredients -/

/-- The salt start of a row's walk. -/
noncomputable def rowSalt (u : SecAdvance.Row) : Salt := saltOf u.1

/-- Start salts whose honest output (first accepted salt of the walk on the answers `e`) lies in `S`. -/
noncomputable def badSet (S : Finset Salt) (e : Salt → BitVec 256) : Finset Salt :=
  @Finset.filter Salt (fun r => ∃ r', Salt97.AdaptivePoissonDom.fA Salt97.AdaptivePoissonDom.accA (1 : Salt)
    Salt97.WALK (fun z => bitsOf tgt (e z)) r = some r' ∧ r' ∈ S) (fun _ => Classical.propDecidable _) Finset.univ

/-! Filters over `univ` with the decidability instance taken by unification (never re-synthesized: a synthesized
constructive instance would be compared with the stored one by evaluating it over `BitVec 97`). -/
theorem mem_filter_univ_gen {α : Type} {fα : Fintype α} (p : α → Prop) {ip : DecidablePred p} (a : α) :
    a ∈ @Finset.filter α p ip (@Finset.univ α fα) ↔ p a := by
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem card_filter_univ_le_gen {α : Type} {fα : Fintype α} (p q : α → Prop) {ip : DecidablePred p}
    {iq : DecidablePred q} (h : ∀ a, p a → q a) :
    (@Finset.filter α p ip (@Finset.univ α fα)).card ≤ (@Finset.filter α q iq (@Finset.univ α fα)).card :=
  Finset.card_le_card fun a ha => (mem_filter_univ_gen q a).2 (h a ((mem_filter_univ_gen p a).1 ha))

theorem card_filter_univ_eq_zero_gen {α : Type} {fα : Fintype α} (p : α → Prop) {ip : DecidablePred p}
    (h : ∀ a, ¬ p a) : (@Finset.filter α p ip (@Finset.univ α fα)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun a _ => h a

theorem badSet_card_le (S : Finset Salt) (e : Salt → BitVec 256) : (badSet tgt S e).card ≤ Wt tgt S e := by
  unfold badSet Wt Salt97.AdaptivePoissonDom.Wc
  refine card_filter_univ_le_gen _ _ fun r hr => ?_
  obtain ⟨r', h1, h2⟩ := hr
  exact ⟨r', h1, Finset.mem_univ _, Or.inr h2⟩

theorem Wt_noacc (hacc : ¬ ∃ v : BitVec 256, hmsgAcceptT tgt v = true) (SW : Finset Salt)
    (e : Salt → BitVec 256) : Wt tgt SW e = 0 := by
  unfold Wt Salt97.AdaptivePoissonDom.Wc
  refine card_filter_univ_eq_zero_gen _ fun r hr => ?_
  obtain ⟨r', h1, -⟩ := hr
  exact hacc ⟨_, fA_some_acc _ _ _ _ _ _ h1⟩

theorem flagOf_noacc (hacc : ¬ ∃ v : BitVec 256, hmsgAcceptT tgt v = true) (ua : Pair) (S : Finset Salt) :
    flagOf tgt ua S = none := by
  unfold flagOf
  rcases hk : SecAdvance.stop tgt ua.1 with _ | k
  · rfl
  · exact (hacc ⟨_, (Spec.findCtrAux_spec _ _ _ _ hk).2.2.1⟩).elim

theorem drawPair_acc (hacc : ∃ v : BitVec 256, hmsgAcceptT tgt v = true) (ua : Pair)
    (h : Pr[= ua | drawPair tgt] ≠ 0) : hmsgAcceptT tgt ua.2 = true := by
  obtain ⟨v, hv⟩ := hacc
  have : Nonempty (Selective.Good tgt) := ⟨⟨v, hv⟩⟩
  let _ : SampleableType (Selective.Good tgt) := SampleableType.ofFintype _
  rw [← _root_.mem_support_iff] at h
  unfold drawPair at h
  simp only [mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨u, -, a, ha, rfl⟩ := h
  have ha' : Pr[= a | drawAcc tgt] ≠ 0 := (_root_.mem_support_iff _ _).1 ha
  have e : Pr[= a | drawAcc tgt] = Pr[= a | (fun g : Selective.Good tgt => g.val) <$> ($ᵗ (Selective.Good tgt))] := by
    rw [probOutput_def, probOutput_def, EagerL1.drawAcc_eq tgt]
  rw [e] at ha'
  have ha'' := (_root_.mem_support_iff _ _).2 ha'
  rw [_root_.support_map] at ha''
  obtain ⟨g, -, rfl⟩ := ha''
  exact g.2

theorem L1_pair (hacc : ∃ v : BitVec 256, hmsgAcceptT tgt v = true) :
    𝒮[drawPair tgt >>= fun ua => $ᵗ (Salt → BitVec 256) >>= fun f =>
        (pure (rowSalt ua.1, eagerAns tgt ua.1 ua.2 f) : ProbComp (Salt × (Salt → BitVec 256)))] =
      𝒮[$ᵗ Salt >>= fun r => $ᵗ (Salt → BitVec 256) >>= fun e =>
        (pure (r, e) : ProbComp (Salt × (Salt → BitVec 256)))] := by
  have e : (drawPair tgt >>= fun ua => $ᵗ (Salt → BitVec 256) >>= fun f =>
        (pure (rowSalt ua.1, eagerAns tgt ua.1 ua.2 f) : ProbComp (Salt × (Salt → BitVec 256)))) =
      (do let u ← SecAdvance.draw; let a ← drawAcc tgt; let f ← $ᵗ (Salt → BitVec 256)
          pure (saltOf u.1, eagerAns tgt u a f)) := by
    simp only [drawPair, rowSalt, bind_assoc, pure_bind]
  rw [e]
  exact eagerAns_uniform tgt hacc

theorem mixRE_conc (hacc : ∃ v : BitVec 256, hmsgAcceptT tgt v = true)
    (h : Salt → (Salt → BitVec 256) → ℝ≥0∞) :
    ∑ ua : Pair, Pr[= ua | drawPair tgt] * Ef (fun f => h (rowSalt ua.1) (eagerAns tgt ua.1 ua.2 f)) =
      expectedValue ($ᵗ Salt) (fun r => Ef (fun e => h r e)) :=
  mix_gen (drawPair tgt) Prod.fst Prod.snd rowSalt (eagerAns tgt) ($ᵗ (Salt → BitVec 256)) ($ᵗ Salt)
    ($ᵗ (Salt → BitVec 256)) Ef (fun _ => rfl) (expectedValue ($ᵗ Salt)) (fun _ => rfl) Ef (fun _ => rfl)
    (L1_pair tgt hacc) h

theorem mixE_conc (hacc : ∃ v : BitVec 256, hmsgAcceptT tgt v = true) (g : (Salt → BitVec 256) → ℝ≥0∞) :
    ∑ ua : Pair, Pr[= ua | drawPair tgt] * Ef (fun f => g (eagerAns tgt ua.1 ua.2 f)) = Ef g :=
  mixE_gen (drawPair tgt) Prod.fst Prod.snd rowSalt (eagerAns tgt) ($ᵗ (Salt → BitVec 256)) ($ᵗ Salt)
    ($ᵗ (Salt → BitVec 256)) Ef (fun _ => rfl) Ef (fun _ => rfl) (L1_pair tgt hacc) probFailure_eq_zero g

theorem swap_conc (h : Salt → (Salt → BitVec 256) → ℝ≥0∞) :
    expectedValue ($ᵗ Salt) (fun r => Ef (fun e => h r e)) =
      Ef (fun e => expectedValue ($ᵗ Salt) (fun r => h r e)) :=
  swap_gen ($ᵗ Salt) ($ᵗ (Salt → BitVec 256)) (expectedValue ($ᵗ Salt)) (fun _ => rfl) Ef (fun _ => rfl) h

theorem cm_conc (c : ℝ≥0∞) (g : Salt → ℝ≥0∞) :
    expectedValue ($ᵗ Salt) (fun r => c * g r) = c * expectedValue ($ᵗ Salt) g :=
  Salt97.EarlyTail.ev_const_mul _ c g

theorem salt_probOutput (r : Salt) : Pr[= r | $ᵗ Salt] = ((2 : ℝ≥0∞) ^ 97)⁻¹ := by
  rw [probOutput_uniformSample, Fintype.card_bitVec]
  norm_num

theorem ind_conc (B : Finset Salt) :
    expectedValue ($ᵗ Salt) (fun r => if r ∈ B then (1 : ℝ≥0∞) else 0) = (B.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 97)⁻¹ :=
  ind_gen ($ᵗ Salt) _ salt_probOutput B

theorem Ef_mono_all (g1 g2 : (Salt → BitVec 256) → ℝ≥0∞) (h : ∀ e, g1 e ≤ g2 e) : Ef g1 ≤ Ef g2 := by
  unfold Ef
  exact expectedValue_mono _ h

theorem Ef_mul_const_all (c : ℝ≥0∞) (g : (Salt → BitVec 256) → ℝ≥0∞) : Ef (fun f => g f * c) = Ef g * c := by
  unfold Ef
  exact expectedValue_mul_const _ _ _

theorem bridge_conc (hacc : ∃ v : BitVec 256, hmsgAcceptT tgt v = true) (S : Finset Salt) (ua : Pair)
    (h0 : Pr[= ua | drawPair tgt] ≠ 0) (f : Salt → BitVec 256) :
    (if rowSalt ua.1 ∈ badSet tgt S (eagerAns tgt ua.1 ua.2 f) then (1 : ℝ≥0∞) else 0) =
      (if (flagOf tgt ua S).isSome = true then 1 else 0) := by
  have ha := drawPair_acc tgt hacc ua h0
  have hfA := fA_eager_eq tgt ua.1 ua.2 f ha
  have hiff : rowSalt ua.1 ∈ badSet tgt S (eagerAns tgt ua.1 ua.2 f) ↔ (flagOf tgt ua S).isSome = true := by
    unfold rowSalt badSet flagOf
    rw [mem_filter_univ_gen, hfA]
    rcases hk : SecAdvance.stop tgt ua.1 with _ | k
    · rw [flagOfo_none]
      constructor
      · rintro ⟨r', h1, -⟩
        exact absurd h1 (by simp)
      · intro h
        exact absurd h Bool.false_ne_true
    · rw [flagOfo_some]
      constructor
      · rintro ⟨r', h1, h2⟩
        have e : foldSalt (saltOf ua.1.1) k = r' := Option.some.inj h1
        have hm : foldSalt (saltOf ua.1.1) k ∈ S := by rw [e]; exact h2
        rw [if_pos hm]
        rfl
      · intro h
        by_cases hm : foldSalt (saltOf ua.1.1) k ∈ S
        · exact ⟨_, rfl, hm⟩
        · rw [if_neg hm] at h
          exact absurd h Bool.false_ne_true
  by_cases hc : (flagOf tgt ua S).isSome = true
  · rw [if_pos (hiff.2 hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]

theorem psiT_noacc (hacc : ¬ ∃ v : BitVec 256, hmsgAcceptT tgt v = true) (SW S : Finset Salt)
    (y : Salt → BitVec 256) : psiT tgt SW S y = 0 := by
  unfold psiT
  refine Finset.sum_eq_zero fun ua _ => ?_
  unfold psi
  simp only [Wt_noacc tgt hacc, Nat.cast_zero, ENNReal.zero_div, mul_zero, Ef_zero]

theorem flag_zero (hacc : ¬ ∃ v : BitVec 256, hmsgAcceptT tgt v = true) (S : Finset Salt)
    (y : Salt → BitVec 256) (ua : Pair) :
    post tgt S y ua * (if (flagOf tgt ua S).isSome = true then 1 else 0) = 0 := by
  rw [flagOf_noacc tgt hacc ua S]
  exact mul_eq_zero_of_right _ (if_neg Bool.false_ne_true)

/-- **N2** (potential step): from `n2_model` through L1. -/
theorem psiT_step {S : Finset Salt} {x : Salt} (hx : x ∉ S) (y : Salt → BitVec 256) :
    psiT tgt (insert x S) S y ≤ psiT tgt S S y + Salt97Laws.qHit tgt * postT tgt S y := by
  rcases Classical.em (∃ v : BitVec 256, hmsgAcceptT tgt v = true) with hacc | hacc
  · exact step_gen (drawPair tgt) Prod.fst Prod.snd Ef Ef (eagerAns tgt) agree (Wt tgt) ((2 : ℝ≥0∞) ^ 97)
      (Salt97Laws.qHit tgt) S (insert x S) y (psi tgt (insert x S) S y) (psi tgt S S y) (post tgt S y)
      (psiT tgt (insert x S) S y) (psiT tgt S S y) (postT tgt S y) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      rfl rfl rfl (mixE_conc tgt hacc) (n2_model tgt hx y)
  · rw [psiT_noacc tgt hacc, psiT_noacc tgt hacc, zero_add]
    exact zero_le

/-- **N3** (leaf): the flagged posterior mass is at most the potential. -/
theorem flagged_le_psiT (S : Finset Salt) (y : Salt → BitVec 256) :
    ∑ ua : Pair, post tgt S y ua * (if (flagOf tgt ua S).isSome = true then 1 else 0) ≤ psiT tgt S S y := by
  rcases Classical.em (∃ v : BitVec 256, hmsgAcceptT tgt v = true) with hacc | hacc
  · exact leaf_gen (drawPair tgt) Prod.fst Prod.snd Ef (expectedValue ($ᵗ Salt)) Ef (eagerAns tgt) rowSalt agree
      (Wt tgt) ((2 : ℝ≥0∞) ^ 97) S y (flagOf tgt) (badSet tgt) (post tgt S y) (psi tgt S S y) (psiT tgt S S y)
      (fun _ => rfl) (fun _ => rfl) rfl (mixRE_conc tgt hacc) (mixE_conc tgt hacc) swap_conc cm_conc ind_conc
      Ef_mono_all Ef_mul_const_all (fun ua h0 f => bridge_conc tgt hacc S ua h0 f) (badSet_card_le tgt S)
  · rw [Finset.sum_eq_zero fun ua _ => flag_zero tgt hacc S y ua]
    exact zero_le

/-! ## H. Sums of per-message weights and the leaf bound -/

section GenW
variable {P α : Type} [Fintype P] [Fintype α] [DecidableEq α]

theorem sum_wU_mul (D C : ℝ≥0∞) (π : P → ℝ≥0∞) (φ : P → Option α) (G : Option P × Option α → ℝ≥0∞) :
    ∑ z : Option P × Option α, wU D C π φ none z * G z = D * G (none, none) + ∑ ua, C * π ua * G (some ua, φ ua) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have h0 : ∑ fl : Option α, wU D C π φ none (none, fl) * G (none, fl) = D * G (none, none) := by
    rw [Finset.sum_eq_single none]
    · simp only [wU, if_true]
    · intro fl _ h; simp only [wU, if_neg h, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ∀ ua, ∑ fl : Option α, wU D C π φ none (some ua, fl) * G (some ua, fl) =
      C * π ua * G (some ua, φ ua) := by
    intro ua
    rw [Finset.sum_eq_single (φ ua)]
    · simp only [wU, if_true]
    · intro fl _ h; simp only [wU, if_neg h, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, Finset.sum_congr rfl fun ua _ => h1 ua]

theorem sum_wU (D C : ℝ≥0∞) (π : P → ℝ≥0∞) (φ : P → Option α) :
    ∑ z : Option P × Option α, wU D C π φ none z = D + C * ∑ ua, π ua := by
  have h := sum_wU_mul D C π φ (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one] at h
  rw [h, Finset.mul_sum]

theorem sum_wU_flag (D C : ℝ≥0∞) (π : P → ℝ≥0∞) (φ : P → Option α) :
    ∑ z : Option P × Option α, wU D C π φ none z * (if z.2.isSome = true then 1 else 0) =
      C * ∑ ua, π ua * (if (φ ua).isSome = true then 1 else 0) := by
  rw [sum_wU_mul]
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, mul_zero, zero_add]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ua _ => by rw [mul_assoc]

end GenW

theorem wOf_unsigned (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) (hs : b.signed m = none) :
    wOf tgt b cfg m = wU (cfg m).D (cfg m).C (post tgt (Sof b m) (yOf b m)) (fun ua => flagOf tgt ua (Sof b m)) none := by
  funext z; unfold wOf; rw [hs]

theorem sum_wOf_unsigned (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) (hs : b.signed m = none) :
    ∑ z, wOf tgt b cfg m z = (cfg m).D + (cfg m).C * postT tgt (Sof b m) (yOf b m) := by
  rw [wOf_unsigned tgt b cfg m hs, sum_wU]
  rfl

theorem sum_wOf_flag_unsigned (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message)
    (hs : b.signed m = none) :
    ∑ z, wOf tgt b cfg m z * (if z.2.isSome = true then 1 else 0) =
      (cfg m).C * ∑ ua : Pair, post tgt (Sof b m) (yOf b m) ua *
        (if (flagOf tgt ua (Sof b m)).isSome = true then 1 else 0) := by
  rw [wOf_unsigned tgt b cfg m hs, sum_wU_flag]

/-- The flagged-mass polynomial of one message lies below its factor (`N3` for an unsigned message). -/
theorem facOf_lower (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) :
    ELe (C (∑ z, wOf tgt b cfg m z) + C (∑ z, wOf tgt b cfg m z * (if z.2.isSome = true then 1 else 0)) * X)
      (facOf tgt b cfg m) := by
  rcases hs : b.signed m with _ | r
  · rw [sum_wOf_unsigned tgt b cfg m hs, sum_wOf_flag_unsigned tgt b cfg m hs]
    have hf : facOf tgt b cfg m = C ((cfg m).D + (cfg m).C * postT tgt (Sof b m) (yOf b m)) +
        C ((cfg m).C * psiT tgt (Sof b m) (Sof b m) (yOf b m)) * X := by unfold facOf; rw [hs]
    rw [hf]
    exact ele_lin _ _ _ _ le_rfl (mul_le_mul' le_rfl (flagged_le_psiT tgt _ _))
  · have hw : ∀ z, wOf tgt b cfg m z = (cfg m).W z := fun z => by unfold wOf; rw [hs]
    have hf : facOf tgt b cfg m = C (∑ z, (cfg m).W z) +
        C (∑ z, (cfg m).W z * (if z.2.isSome = true then 1 else 0)) * X := by unfold facOf; rw [hs]
    simp only [hw, hf]
    exact ELe.refl _

theorem leaf_bound (n : ℕ) (b : SecAdvance.State) (cfg : Message → MCfg) (j : ℕ) :
    ExW (wOf tgt b cfg) (fun η => ((cnt η).choose j : ℝ≥0∞)) ≤
      ((1 + C (Salt97Laws.qHit tgt) * X) ^ n * ∏ m, facOf tgt b cfg m).coeff j := by
  rw [leaf_poly_gen (wOf tgt b cfg) (fun z : Hid => z.2.isSome) cnt cnt_eq_sum j]
  have h1 : ELe (∏ m, ∑ z : Hid, C (wOf tgt b cfg m z) * (1 + X : ℝ≥0∞[X]) ^
      (if (fun z : Hid => z.2.isSome) z = true then 1 else 0)) (∏ m, facOf tgt b cfg m) :=
    ELe.prod _ fun m _ => by
      rw [sum_lin_gen (wOf tgt b cfg m) (fun z : Hid => z.2.isSome)]
      exact facOf_lower tgt b cfg m
  have h2 := (one_ele_pow (Salt97Laws.qHit tgt) n).mul h1
  rw [one_mul] at h2
  exact h2 j

end

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3


namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3

open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open scoped ENNReal
open Polynomial

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

noncomputable section

variable (tgt : Nat → Nat)
/-! ## I. One-step bounds -/


theorem probOutput_sum_le {Y : Type} [Fintype Y] (mx : ProbComp Y) : ∑ y, Pr[= y | mx] ≤ 1 := by
  rw [← tsum_fintype (L := .unconditional _)]; exact tsum_probOutput_le_one

/-- `≤` on `ℝ≥0∞` behind a regular head: the kernel compares the arguments of `Le` first, whereas a mismatch under a
bare `≤` makes it unfold the order and evaluate the operands (sums over `BitVec 256`). -/
def Le (a b : ℝ≥0∞) : Prop := a ≤ b

theorem Le.of_le {a b : ℝ≥0∞} (h : a ≤ b) : Le a b := h

theorem Le.le {a b : ℝ≥0∞} (h : Le a b) : a ≤ b := h

theorem Le.trans {a b c : ℝ≥0∞} (h1 : Le a b) (h2 : Le b c) : Le a c := le_trans h1 h2

theorem Le.sum {ι : Type} [Fintype ι] (f g : ι → ℝ≥0∞) (h : ∀ i, Le (f i) (g i)) : Le (∑ i, f i) (∑ i, g i) :=
  Finset.sum_le_sum fun i _ => h i

theorem exW_mono_Le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {ω ω' : ι → κ → ℝ≥0∞}
    (h : ∀ m z, Le (ω m z) (ω' m z)) (F : (ι → κ) → ℝ≥0∞) : Le (ExW ω F) (ExW ω' F) :=
  exW_mono h F

/-- A step that only changes the view (coins, non-tag-3 hashes, cache hits, non-cell tag-3 queries). -/
theorem step_view {Y : Type} (stepV : ProbComp (Y × SecAdvance.State)) (b : SecAdvance.State)
    (cfg : Message → MCfg) (hadm : Adm b cfg) (n n' j : ℕ) (hnn : n' ≤ n)
    (hview : ∀ z ∈ support stepV, SameView b z.2)
    (step : (Message → Hid) → ProbComp (Y × State97 Salt))
    (hstep : ∀ η, step η = (fun z => (z.1, mkS z.2 η)) <$> stepV)
    (F : Y × State97 Salt → ℝ≥0∞)
    (hF : ∀ y b' cfg', Adm b' cfg' → ExW (wOf tgt b' cfg') (fun η => F (y, mkS b' η)) ≤ ((1 + C (Salt97Laws.qHit tgt) * X) ^ n' * ∏ m, facOf tgt b' cfg' m).coeff j) :
    ExW (wOf tgt b cfg) (fun η => expectedValue (step η) F) ≤ ((1 + C (Salt97Laws.qHit tgt) * X) ^ n * ∏ m, facOf tgt b cfg m).coeff j := by
  simp only [hstep, expectedValue_map]
  rw [exW_ev (wOf tgt b cfg) stepV (fun z η => F (z.1, mkS z.2 η))]
  refine expectedValue_le_of_support fun z hz => ?_
  have hv := hview z hz
  have h1 := hF z.1 z.2 cfg (hv.adm hadm)
  rw [hv.wof tgt cfg, hv.facof tgt cfg] at h1
  exact h1.trans (((ele_pow_mono _ hnn).mul (ELe.refl (∏ m, facOf tgt b cfg m))) j)

/-- A step through a per-message kernel at message `m`. -/
theorem step_kernel {Y : Type} [Fintype Y] (m : Message) (kern : Hid → ProbComp (Y × Hid))
    (bu : Y → SecAdvance.State) (b : SecAdvance.State) (cfg : Message → MCfg)
    (step : (Message → Hid) → ProbComp (Y × State97 Salt))
    (hstep : ∀ η, (∀ m', wOf tgt b cfg m' (η m') ≠ 0) →
      step η = (fun w => (w.1, mkS (bu w.1) (Function.update η m w.2))) <$> kern (η m))
    (F : Y × State97 Salt → ℝ≥0∞) :
    ExW (wOf tgt b cfg) (fun η => expectedValue (step η) F) =
      ∑ y : Y, ExW (Function.update (wOf tgt b cfg) m (fun z' => ∑ z, wOf tgt b cfg m z * Pr[= (y, z') | kern z]))
        (fun η' => F (y, mkS (bu y) η')) := by
  rw [exW_congr (G := fun η => ∑ w : Y × Hid, Pr[= w | kern (η m)] * F (w.1, mkS (bu w.1) (Function.update η m w.2)))]
  · exact exW_kernel (wOf tgt b cfg) m (fun z w => Pr[= w | kern z]) (fun y η' => F (y, mkS (bu y) η'))
  · intro η hη
    rw [hstep η hη, expectedValue_map, expectedValue_def, tsum_fintype]

/-- Summing bound polynomials of a kernel step, generically (abstract message type). The per-message factor is
`Φ (bu y) (cfgu y)`, so that instantiating `Φ := facOf tgt` is kernel-syntactic (no beta-redex under `≤`). -/
theorem sum_RB_le_gen {ι Y β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] (m : ι)
    (Φ : β → γ → ι → ℝ≥0∞[X]) (bu : Y → β) (cfgu : Y → γ) (b : β) (cfg : γ)
    (c : ℝ≥0∞) (n' n : ℕ) (P : ℝ≥0∞[X])
    (hP : ELe ((1 + C c * X) ^ n' * P) ((1 + C c * X) ^ n))
    (hother : ∀ y m', m' ≠ m → Φ (bu y) (cfgu y) m' = Φ b cfg m')
    (hm : ELe (∑ y, Φ (bu y) (cfgu y) m) (P * Φ b cfg m)) (j : ℕ) :
    ∑ y, ((1 + C c * X) ^ n' * ∏ m', Φ (bu y) (cfgu y) m').coeff j ≤
      ((1 + C c * X) ^ n * ∏ m', Φ b cfg m').coeff j := by
  rw [← finsetSum_coeff]
  have hsplit : ∀ y, (1 + C c * X) ^ n' * ∏ m', Φ (bu y) (cfgu y) m' =
      (1 + C c * X) ^ n' * (Φ (bu y) (cfgu y) m * ∏ m' ∈ Finset.univ.erase m, Φ b cfg m') := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (Φ (bu y) (cfgu y)) (Finset.mem_univ m),
      Finset.prod_congr rfl fun m' hm' => hother y m' (Finset.ne_of_mem_erase hm')]
  rw [Finset.sum_congr rfl fun y _ => hsplit y, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_prod_erase Finset.univ (Φ b cfg) (Finset.mem_univ m)]
  have h1 := (ELe.refl ((1 + C c * X) ^ n')).mul (hm.mul (ELe.refl (∏ m' ∈ Finset.univ.erase m, Φ b cfg m')))
  have h2 := hP.mul (ELe.refl (Φ b cfg m * ∏ m' ∈ Finset.univ.erase m, Φ b cfg m'))
  have e : (1 + C c * X) ^ n' * (P * Φ b cfg m * ∏ m' ∈ Finset.univ.erase m, Φ b cfg m') =
      (1 + C c * X) ^ n' * P * (Φ b cfg m * ∏ m' ∈ Finset.univ.erase m, Φ b cfg m') := by ring
  rw [e] at h1
  exact (h1.trans h2) j

/-- Summing the bound polynomials of a kernel step. -/
theorem sum_RB_le {Y : Type} [Fintype Y] (m : Message) (bu : Y → SecAdvance.State) (cfgu : Y → Message → MCfg)
    (b : SecAdvance.State) (cfg : Message → MCfg) (n' n : ℕ) (P : ℝ≥0∞[X]) (hP : ELe ((1 + C (Salt97Laws.qHit tgt) * X) ^ n' * P)
      ((1 + C (Salt97Laws.qHit tgt) * X) ^ n))
    (hother : ∀ y m', m' ≠ m → facOf tgt (bu y) (cfgu y) m' = facOf tgt b cfg m')
    (hm : ELe (∑ y, facOf tgt (bu y) (cfgu y) m) (P * facOf tgt b cfg m)) (j : ℕ) :
    ∑ y, ((1 + C (Salt97Laws.qHit tgt) * X) ^ n' * ∏ m', facOf tgt (bu y) (cfgu y) m').coeff j ≤
      ((1 + C (Salt97Laws.qHit tgt) * X) ^ n * ∏ m', facOf tgt b cfg m').coeff j :=
  sum_RB_le_gen m (facOf tgt) bu cfgu b cfg (Salt97Laws.qHit tgt) n' n P hP hother hm j

/-- `sum_RB_le_gen` with a configuration that does not depend on the answer. -/
theorem sum_RB_le_gen_c {ι Y β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] (m : ι)
    (Φ : β → γ → ι → ℝ≥0∞[X]) (bu : Y → β) (cfg' : γ) (b : β) (cfg : γ)
    (c : ℝ≥0∞) (n' n : ℕ) (P : ℝ≥0∞[X])
    (hP : ELe ((1 + C c * X) ^ n' * P) ((1 + C c * X) ^ n))
    (hother : ∀ y m', m' ≠ m → Φ (bu y) cfg' m' = Φ b cfg m')
    (hm : ELe (∑ y, Φ (bu y) cfg' m) (P * Φ b cfg m)) (j : ℕ) :
    ∑ y, ((1 + C c * X) ^ n' * ∏ m', Φ (bu y) cfg' m').coeff j ≤
      ((1 + C c * X) ^ n * ∏ m', Φ b cfg m').coeff j :=
  sum_RB_le_gen m Φ bu (fun _ => cfg') b cfg c n' n P hP hother hm j

theorem sum_RB_le_c {Y : Type} [Fintype Y] (m : Message) (bu : Y → SecAdvance.State) (cfg' : Message → MCfg)
    (b : SecAdvance.State) (cfg : Message → MCfg) (n' n : ℕ) (P : ℝ≥0∞[X]) (hP : ELe ((1 + C (Salt97Laws.qHit tgt) * X) ^ n' * P)
      ((1 + C (Salt97Laws.qHit tgt) * X) ^ n))
    (hother : ∀ y m', m' ≠ m → facOf tgt (bu y) cfg' m' = facOf tgt b cfg m')
    (hm : ELe (∑ y, facOf tgt (bu y) cfg' m) (P * facOf tgt b cfg m)) (j : ℕ) :
    ∑ y, ((1 + C (Salt97Laws.qHit tgt) * X) ^ n' * ∏ m', facOf tgt (bu y) cfg' m').coeff j ≤
      ((1 + C (Salt97Laws.qHit tgt) * X) ^ n * ∏ m', facOf tgt b cfg m').coeff j :=
  sum_RB_le_gen_c m (facOf tgt) bu cfg' b cfg (Salt97Laws.qHit tgt) n' n P hP hother hm j

theorem ele_one_add_mul (P : ℝ≥0∞[X]) : ELe P ((1 + C (Salt97Laws.qHit tgt) * X) * P) := by
  rw [add_mul, one_mul]; exact ELe.self_add _ _

/-! ### Per-message kernels -/

theorem probOutput_kern_pure {P Y H : Type} [Fintype P] [DecidableEq Y] [DecidableEq H] (pre : ProbComp P)
    (ans : P → ProbComp Y) (out : P → Y → H) (y : Y) (z' : H) :
    Pr[= (y, z') | pre >>= fun ua => ans ua >>= fun y' => pure (y', out ua y')] =
      ∑ ua : P, Pr[= ua | pre] * (Pr[= y | ans ua] * (if z' = out ua y then 1 else 0)) := by
  rw [probOutput_bind_eq_sum_fintype]
  refine Finset.sum_congr rfl fun ua _ => congrArg (Pr[= ua | pre] * ·) ?_
  rw [probOutput_bind_eq_tsum, tsum_eq_single y]
  · rw [probOutput_pure]
    refine congrArg (Pr[= y | ans ua] * ·) ?_
    by_cases h : z' = out ua y
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun e => h (Prod.mk.inj e).2)]
  · intro y' hy'
    rw [probOutput_pure, if_neg (fun e => hy' (Prod.mk.inj e).1.symm), mul_zero]

theorem wOf_signed (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) (r : SecAdvance.Row)
    (hs : b.signed m = some r) : wOf tgt b cfg m = (cfg m).W := by
  funext z; unfold wOf; rw [hs]

theorem facOf_signed (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) (r : SecAdvance.Row)
    (hs : b.signed m = some r) : facOf tgt b cfg m = C (∑ z, (cfg m).W z) +
      C (∑ z, (cfg m).W z * (if z.2.isSome = true then 1 else 0)) * X := by
  unfold facOf; rw [hs]

theorem facOf_unsigned (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) (hs : b.signed m = none) :
    facOf tgt b cfg m = C ((cfg m).D + (cfg m).C * postT tgt (Sof b m) (yOf b m)) +
      C ((cfg m).C * psiT tgt (Sof b m) (Sof b m) (yOf b m)) * X := by
  unfold facOf; rw [hs]

/-- The touch law, generically. -/
noncomputable def touchP {P : Type} [DecidableEq P] (prior : P → ℝ≥0∞) (h : Option P) (ua : P) : ℝ≥0∞ :=
  match h with
  | none => prior ua
  | some ua1 => if ua = ua1 then 1 else 0

theorem touchD_probOutput (h : Option Pair) (ua : Pair) :
    Pr[= ua | touchD tgt h] = touchP (fun ua => Pr[= ua | drawPair tgt]) h ua := by
  cases h with
  | none => rfl
  | some ua1 => show Pr[= ua | (pure ua1 : ProbComp Pair)] = if ua = ua1 then 1 else 0; rw [probOutput_pure]

section KW
variable {P α : Type} [Fintype P] [Fintype α] [DecidableEq P] [DecidableEq α] [DecidableEq (Option P × Option α)]

theorem sum_touchP_some (prior : P → ℝ≥0∞) (ua1 : P) (F : P → ℝ≥0∞) :
    ∑ ua, touchP prior (some ua1) ua * F ua = F ua1 := by
  rw [Finset.sum_eq_single ua1]
  · simp only [touchP, if_true, one_mul]
  · intro ua _ h; simp only [touchP, if_neg h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_pick_gen (ua0 : P) (fl' : Option α) (Pw G : P → ℝ≥0∞) (H : P → Option α) :
    ∑ ua : P, Pw ua * (G ua * (if ((some ua0, fl') : Option P × Option α) = (some ua, H ua) then (1 : ℝ≥0∞)
      else 0)) = Pw ua0 * (G ua0 * (if fl' = H ua0 then 1 else 0)) := by
  rw [Finset.sum_eq_single ua0]
  · by_cases h : fl' = H ua0
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun e => h (Prod.mk.inj e).2), if_neg h]
  · intro ua _ hne
    rw [if_neg (fun e => hne (Option.some.inj (Prod.mk.inj e).1).symm), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ua0) h

theorem kern_weight_gen (D C : ℝ≥0∞) (π prior : P → ℝ≥0∞) (φ : P → Option α) (A : P → ℝ≥0∞)
    (N : P → Option α → Option α) (ua0 : P) (fl' : Option α) :
    ∑ z : Option P × Option α, wU D C π φ none z * ∑ ua : P, touchP prior z.1 ua *
      (A ua * (if ((some ua0, fl') : Option P × Option α) = (some ua, N ua z.2) then 1 else 0)) =
    D * (prior ua0 * (A ua0 * (if fl' = N ua0 none then 1 else 0))) +
      C * π ua0 * (A ua0 * (if fl' = N ua0 (φ ua0) then 1 else 0)) := by
  rw [sum_wU_mul]
  dsimp only
  rw [sum_pick_gen ua0 fl' (touchP prior none) A (fun ua => N ua none)]
  rw [Finset.sum_congr rfl fun ua1 _ => congrArg (C * π ua1 * ·)
    (sum_touchP_some prior ua1 (fun ua => A ua * (if ((some ua0, fl') : Option P × Option α) =
      (some ua, N ua (φ ua1)) then 1 else 0)))]
  rw [sum_pick_gen ua0 fl' (fun ua1 => C * π ua1) A (fun ua1 => N ua1 (φ ua1))]
  rfl

theorem kern_weight_gen_none (D C : ℝ≥0∞) (π prior : P → ℝ≥0∞) (φ : P → Option α) (A : P → ℝ≥0∞)
    (N : P → Option α → Option α) (fl' : Option α) :
    ∑ z : Option P × Option α, wU D C π φ none z * ∑ ua : P, touchP prior z.1 ua *
      (A ua * (if ((none, fl') : Option P × Option α) = (some ua, N ua z.2) then 1 else 0)) = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Finset.sum_eq_zero fun ua _ => by rw [if_neg (fun e => by cases (Prod.mk.inj e).1), mul_zero, mul_zero],
    mul_zero]

end KW

section Unsigned

variable (b : SecAdvance.State) (cfg : Message → MCfg) (m : Message) (x : Salt) (q : Query)

/-- The configuration after a fresh raw cell of an unsigned message: all mass is touched. -/
def cfgU : Message → MCfg := Function.update cfg m ⟨(cfg m).C + (cfg m).D, 0, (cfg m).W⟩

theorem weight_U (hadm : Adm b cfg) (hs : b.signed m = none) (hq : cell97 m x = q) (hx : x ∉ Sof b m)
    (y : BitVec 256) (z' : Hid) :
    ∑ z, wOf tgt b cfg m z * Pr[= (y, z') | kernU tgt x z] ≤ wOf tgt (cacheB b q y) (cfgU cfg m) m z' := by
  have hk : ∀ z : Hid, Pr[= (y, z') | kernU tgt x z] = ∑ ua : Pair,
      touchP (fun ua => Pr[= ua | drawPair tgt]) z.1 ua * (Pr[= y | ansU tgt ua x] *
        (if z' = (some ua, (if hitB tgt ua x = true then some (x, ua.2) else z.2)) then 1 else 0)) := by
    intro z
    unfold kernU
    rw [probOutput_kern_pure]
    exact Finset.sum_congr rfl fun ua _ => by rw [touchD_probOutput]
  have hsum : ∑ z, wOf tgt b cfg m z * Pr[= (y, z') | kernU tgt x z] =
      ∑ z : Hid, wU (cfg m).D (cfg m).C (post tgt (Sof b m) (yOf b m)) (fun ua => flagOf tgt ua (Sof b m)) none z *
        ∑ ua : Pair, touchP (fun ua => Pr[= ua | drawPair tgt]) z.1 ua * (Pr[= y | ansU tgt ua x] *
          (if z' = (some ua, (if hitB tgt ua x = true then some (x, ua.2) else z.2)) then 1 else 0)) :=
    Finset.sum_congr rfl fun z _ => by rw [wOf_unsigned tgt b cfg m hs]; exact congrArg _ (hk z)
  have hS' : Sof (cacheB b q y) m = insert x (Sof b m) := sof_cacheB_self hq y
  have hy' : yOf (cacheB b q y) m = Function.update (yOf b m) x y := yof_cacheB_self hq y
  have hrhs : wOf tgt (cacheB b q y) (cfgU cfg m) m = wU 0 ((cfg m).C + (cfg m).D)
      (post tgt (insert x (Sof b m)) (Function.update (yOf b m) x y))
      (fun ua => flagOf tgt ua (insert x (Sof b m))) none := by
    rw [wOf_unsigned tgt (cacheB b q y) (cfgU cfg m) m hs, hS', hy']
    have hc : cfgU cfg m m = ⟨(cfg m).C + (cfg m).D, 0, (cfg m).W⟩ := Function.update_self _ _ _
    rw [hc]
  rw [hsum, hrhs]
  rcases z' with ⟨_ | ua0, fl'⟩
  · rw [kern_weight_gen_none]; exact zero_le
  · rw [kern_weight_gen]
    show _ ≤ (if fl' = flagOf tgt ua0 (insert x (Sof b m)) then
          ((cfg m).C + (cfg m).D) * post tgt (insert x (Sof b m)) (Function.update (yOf b m) x y) ua0 else 0)
    have hins : (if hitB tgt ua0 x = true then some (x, ua0.2) else flagOf tgt ua0 (Sof b m)) =
        flagOf tgt ua0 (insert x (Sof b m)) := flagOf_insert tgt ua0 hx
    rw [hins, post_insert tgt ua0 hx]
    rcases eq_or_ne (cfg m).D 0 with hD | hD
    · rw [hD, zero_mul, zero_add, add_zero]
      by_cases hfl : fl' = flagOf tgt ua0 (insert x (Sof b m))
      · rw [if_pos hfl, if_pos hfl, mul_one, mul_assoc]
      · rw [if_neg hfl, if_neg hfl, mul_zero, mul_zero]
    · have hS : Sof b m = ∅ := hadm m hs hD
      have hfe : (if hitB tgt ua0 x = true then some (x, ua0.2) else (none : Option (Salt × BitVec 256))) =
          flagOf tgt ua0 (insert x (Sof b m)) := by
        rw [← hins, hS, flagOf_empty]
      have hp : Pr[= ua0 | drawPair tgt] = post tgt (Sof b m) (yOf b m) ua0 := by rw [hS, post_empty]
      rw [hfe, hp]
      by_cases hfl : fl' = flagOf tgt ua0 (insert x (Sof b m))
      · simp only [if_pos hfl, mul_one]
        apply le_of_eq
        ring
      · simp only [if_neg hfl, mul_zero, add_zero, le_refl]

theorem fac_U (hadm : Adm b cfg) (hs : b.signed m = none) (hq : cell97 m x = q) (hx : x ∉ Sof b m) :
    ELe (∑ y : BitVec 256, facOf tgt (cacheB b q y) (cfgU cfg m) m)
      ((1 + C (Salt97Laws.qHit tgt) * X) * facOf tgt b cfg m) := by
  have hf : ∀ y, facOf tgt (cacheB b q y) (cfgU cfg m) m =
      C (((cfg m).C + (cfg m).D) * postT tgt (insert x (Sof b m)) (Function.update (yOf b m) x y)) +
        C (((cfg m).C + (cfg m).D) * psiT tgt (insert x (Sof b m)) (insert x (Sof b m))
          (Function.update (yOf b m) x y)) * X := by
    intro y
    have hs' : (cacheB b q y).signed m = none := hs
    have hc : cfgU cfg m m = ⟨(cfg m).C + (cfg m).D, 0, (cfg m).W⟩ := Function.update_self _ _ _
    rw [facOf_unsigned tgt _ _ m hs', sof_cacheB_self hq y, yof_cacheB_self hq y, hc, zero_add]
  rw [Finset.sum_congr rfl fun y _ => hf y, sum_lin_poly, facOf_unsigned tgt b cfg m hs]
  have e1 : ∑ y : BitVec 256, ((cfg m).C + (cfg m).D) *
      postT tgt (insert x (Sof b m)) (Function.update (yOf b m) x y) =
      ((cfg m).C + (cfg m).D) * postT tgt (Sof b m) (yOf b m) := by
    rw [← Finset.mul_sum]
    refine congrArg (((cfg m).C + (cfg m).D) * ·) ?_
    unfold postT
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun ua _ => sum_post_insert tgt ua hx _)
  have e2 : ∑ y : BitVec 256, ((cfg m).C + (cfg m).D) *
      psiT tgt (insert x (Sof b m)) (insert x (Sof b m)) (Function.update (yOf b m) x y) =
      ((cfg m).C + (cfg m).D) * psiT tgt (insert x (Sof b m)) (Sof b m) (yOf b m) := by
    rw [← Finset.mul_sum]
    refine congrArg (((cfg m).C + (cfg m).D) * ·) ?_
    unfold psiT
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun ua _ => sum_psi_insert tgt _ ua hx _)
  have hN2 := psiT_step tgt hx (yOf b m)
  refine ele_lin_mul _ _ _ _ _ ?_ ?_
  · rw [e1]
    rcases eq_or_ne (cfg m).D 0 with hD | hD
    · rw [hD, add_zero, zero_add]
    · rw [hadm m hs hD, postT_empty, mul_one, mul_one, add_comm]
  · rw [e2]
    rcases eq_or_ne (cfg m).D 0 with hD | hD
    · rw [hD, add_zero, zero_add]
      calc (cfg m).C * psiT tgt (insert x (Sof b m)) (Sof b m) (yOf b m)
          ≤ (cfg m).C * (psiT tgt (Sof b m) (Sof b m) (yOf b m) +
              Salt97Laws.qHit tgt * postT tgt (Sof b m) (yOf b m)) := mul_le_mul' le_rfl hN2
        _ = _ := by ring
    · have hS : Sof b m = ∅ := hadm m hs hD
      rw [hS] at hN2 ⊢
      rw [postT_empty, psiT_empty] at hN2 ⊢
      calc ((cfg m).C + (cfg m).D) * psiT tgt (insert x ∅) ∅ (yOf b m)
          ≤ ((cfg m).C + (cfg m).D) * (0 + Salt97Laws.qHit tgt * 1) := mul_le_mul' le_rfl hN2
        _ = (cfg m).C * 0 + Salt97Laws.qHit tgt * ((cfg m).D + (cfg m).C * 1) := by ring

end Unsigned

/-- A kernel that keeps the flag: the flagged-mass polynomial summed over answers does not grow (generic). -/
theorem fac_keep_gen {Y κ : Type} [Fintype Y] [Fintype κ] (kern : κ → ProbComp (Y × κ)) (fl : κ → Bool)
    (hk : ∀ z w, w ∈ support (kern z) → fl w.2 = fl z) (W : κ → ℝ≥0∞) :
    ELe (∑ y : Y, (C (∑ z', ∑ z, W z * Pr[= (y, z') | kern z]) +
        C (∑ z', (∑ z, W z * Pr[= (y, z') | kern z]) * (if fl z' = true then 1 else 0)) * X))
      (C (∑ z, W z) + C (∑ z, W z * (if fl z = true then 1 else 0)) * X) := by
  rw [sum_lin_poly]
  refine ele_lin _ _ _ _ ?_ ?_
  · calc ∑ y, ∑ z', ∑ z, W z * Pr[= (y, z') | kern z]
        = ∑ y, ∑ z, ∑ z', W z * Pr[= (y, z') | kern z] := Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ z, ∑ y, ∑ z', W z * Pr[= (y, z') | kern z] := Finset.sum_comm
      _ = ∑ z, W z * ∑ w : Y × κ, Pr[= w | kern z] := Finset.sum_congr rfl fun z _ => by
          rw [Finset.mul_sum, Fintype.sum_prod_type]
      _ ≤ ∑ z, W z * 1 := Finset.sum_le_sum fun z _ => mul_le_mul' le_rfl (probOutput_sum_le _)
      _ = ∑ z, W z := Finset.sum_congr rfl fun z _ => mul_one _
  · calc ∑ y, ∑ z', (∑ z, W z * Pr[= (y, z') | kern z]) * (if fl z' = true then 1 else 0)
        = ∑ y, ∑ z', ∑ z, W z * (Pr[= (y, z') | kern z] * (if fl z' = true then 1 else 0)) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z' _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
      _ = ∑ y, ∑ z, ∑ z', W z * (Pr[= (y, z') | kern z] * (if fl z' = true then 1 else 0)) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ z, ∑ y, ∑ z', W z * (Pr[= (y, z') | kern z] * (if fl z' = true then 1 else 0)) := Finset.sum_comm
      _ = ∑ z, W z * ∑ w : Y × κ, Pr[= w | kern z] * (if fl w.2 = true then 1 else 0) :=
          Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum, Fintype.sum_prod_type]
      _ ≤ ∑ z, W z * (if fl z = true then 1 else 0) := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul' le_rfl ?_
          calc ∑ w : Y × κ, Pr[= w | kern z] * (if fl w.2 = true then 1 else 0)
              = ∑ w : Y × κ, Pr[= w | kern z] * (if fl z = true then 1 else 0) := by
                refine Finset.sum_congr rfl fun w _ => ?_
                by_cases hw : w ∈ support (kern z)
                · rw [hk z w hw]
                · rw [probOutput_eq_zero_of_not_mem_support hw, zero_mul, zero_mul]
            _ = (∑ w : Y × κ, Pr[= w | kern z]) * (if fl z = true then 1 else 0) := by
                rw [Finset.sum_mul]
            _ ≤ 1 * (if fl z = true then 1 else 0) := mul_le_mul' (probOutput_sum_le _) le_rfl
            _ = _ := one_mul _

theorem kernS_flag (x : Salt) (z : Hid) (w : BitVec 256 × Hid) (hw : w ∈ support (kernS tgt x z)) :
    w.2.2 = z.2 := by
  simp only [kernS, mem_support_bind_iff, mem_support_pure_iff] at hw
  obtain ⟨ua, _, y, _, rfl⟩ := hw
  rfl

theorem kernSign_flag (z : Hid) (w : SecAdvance.Row × Hid) (hw : w ∈ support (kernSign tgt z)) :
    w.2.2 = z.2 := by
  simp only [kernSign, mem_support_bind_iff, mem_support_pure_iff] at hw
  obtain ⟨ua, _, rfl⟩ := hw
  rfl

/-! ## J. The main induction -/

/-- The induction claim for a program. -/
def Claim {α : Type} (p : OracleComp SecAdvance.TapeSpec α) : Prop :=
  ∀ (n : ℕ), Salt97Laws.Tag3Bound p n → ∀ (b : SecAdvance.State) (cfg : Message → MCfg), Adm b cfg →
    ∀ j : ℕ, ExW (wOf tgt b cfg) (fun η => expectedValue ((simulateQ (programmed97 tgt) p).run (mkS b η))
        (fun z => ((z.2.count).choose j : ℝ≥0∞))) ≤ ((1 + C (Salt97Laws.qHit tgt) * X) ^ n * ∏ m, facOf tgt b cfg m).coeff j

theorem mkS_count (b : SecAdvance.State) (η : Message → Hid) : (mkS b η).count = cnt η := rfl

theorem claim_pure {α : Type} (a : α) : Claim tgt (pure a : OracleComp SecAdvance.TapeSpec α) := by
  intro n _ b cfg _ j
  simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure, mkS_count]
  exact leaf_bound tgt n b cfg j

theorem claim_query_bind {α : Type} (t : SecAdvance.TapeSpec.Domain)
    (k : SecAdvance.TapeSpec.Range t → OracleComp SecAdvance.TapeSpec α) (ih : ∀ u, Claim tgt (k u)) :
    Claim tgt ((liftM (SecAdvance.TapeSpec.query t) : OracleComp SecAdvance.TapeSpec _) >>= k) := by
  intro n hn b cfg hadm j
  simp only [run_simulateQ_query_bind, expectedValue_bind]
  set F : SecAdvance.TapeSpec.Range t × State97 Salt → ℝ≥0∞ := fun us =>
    expectedValue ((simulateQ (programmed97 tgt) (k us.1)).run us.2) (fun z => ((z.2.count).choose j : ℝ≥0∞))
    with hFdef
  show ExW (wOf tgt b cfg) (fun η => expectedValue ((programmed97 tgt t).run (mkS b η)) F) ≤ ((1 + C (Salt97Laws.qHit tgt) * X) ^ n * ∏ m, facOf tgt b cfg m).coeff j
  rcases t with (t | m)
  · rcases t with nc | q
    · -- coin
      have hk : ∀ u, Salt97Laws.Tag3Bound (k u) n := hn
      exact step_view tgt ((fun x => (x, b)) <$> (query (spec := unifSpec) nc : ProbComp _)) b cfg hadm n n j le_rfl
        (fun z hz => by
          rw [support_map] at hz
          obtain ⟨x, _, rfl⟩ := hz
          exact SameView.refl b)
        _ (fun η => by rw [prog_coin, Functor.map_map]) F
        (fun y b' cfg' ha => ih y n (hk y) b' cfg' ha j)
    · by_cases htag : tagOf q = 3
      · have hn' : 0 < n ∧ ∀ u, Salt97Laws.Tag3Bound (k u) (n - 1) := by
          have h0 : (if tagOf q = 3 then 0 < n ∧ ∀ u, Salt97Laws.Tag3Bound (k u) (n - 1)
              else ∀ u, Salt97Laws.Tag3Bound (k u) n) := hn
          rwa [if_pos htag] at h0
        obtain ⟨hpos, hk⟩ := hn'
        have hIH : ∀ y b' cfg', Adm b' cfg' →
            ExW (wOf tgt b' cfg') (fun η => F (y, mkS b' η)) ≤ ((1 + C (Salt97Laws.qHit tgt) * X) ^ (n - 1) * ∏ m, facOf tgt b' cfg' m).coeff j :=
          fun y b' cfg' ha => ih y (n - 1) (hk y) b' cfg' ha j
        have hle : n - 1 ≤ n := Nat.sub_le n 1
        rcases hc : b.cache q with _ | y0
        · rcases hq : cellOf q with _ | ⟨m, x⟩
          · -- a tag-3 query that is no cell
            exact step_view tgt ((fun y => (y, cacheB b q y)) <$> ($ᵗ BitVec 256)) b cfg hadm n (n - 1) j hle
              (fun z hz => by
                rw [support_map] at hz
                obtain ⟨y, _, rfl⟩ := hz
                exact sameView_cacheB y (cellOf_none hq))
              _ (fun η => by rw [prog_hash_3 tgt b η q htag, raw97_nocell tgt b η q hc hq, Functor.map_map]) F hIH
          · have hqx : cell97 m x = q := cellOf_spec hq
            have hx : x ∉ Sof b m := by
              rw [mem_Sof, hqx, hc]; simp
            rcases hs : b.signed m with _ | r0
            · -- an unsigned message: the potential step
              rw [step_kernel tgt m (kernU tgt x) (cacheB b q) b cfg _ (fun η hη => by
                    rw [prog_hash_3 tgt b η q htag]
                    have hm := hη m
                    refine raw97_mkS_U tgt b η q m x hc hq hs (fun h1 => ?_) (fun ua h1 hh => ?_)
                    · have : wOf tgt b cfg m (η m) = (if (η m).2 = none then (cfg m).D else 0) := by
                        rw [wOf_unsigned tgt b cfg m hs]; unfold wU; rw [h1]
                      rw [this] at hm
                      by_contra hne
                      exact hm (if_neg hne)
                    · have : wOf tgt b cfg m (η m) = (if (η m).2 = flagOf tgt ua (Sof b m) then
                          (cfg m).C * post tgt (Sof b m) (yOf b m) ua else 0) := by
                        rw [wOf_unsigned tgt b cfg m hs]; unfold wU; rw [h1]
                      rw [this] at hm
                      have he : (η m).2 = flagOf tgt ua (Sof b m) := by
                        by_contra hne; exact hm (if_neg hne)
                      rw [he]
                      exact flagOf_none_of_hit tgt ua hx hh) F]
              refine Le.le ?_
              refine Le.trans (b := ∑ y : BitVec 256, ExW (wOf tgt (cacheB b q y) (cfgU cfg m))
                (fun η' => F (y, mkS (cacheB b q y) η'))) ?_ ?_
              · refine Le.sum _ _ fun y => exW_mono_Le (fun m' z' => ?_) _
                rcases eq_or_ne m' m with hm' | hm'
                · rw [hm', Function.update_self]
                  have h := Le.of_le (weight_U tgt b cfg m x q hadm hs hqx hx y z')
                  exact h
                · rw [Function.update_of_ne hm']
                  have h := Le.of_le (le_of_eq (congrFun (wOf_facOf_congr tgt (b := b) (b' := cacheB b q y)
                    (cfg := cfg) (cfg' := cfgU cfg m) (m := m') rfl (fun x' => cacheB_other hqx y hm' x')
                    (by simp only [cfgU, Function.update_of_ne hm'])).1.symm z'))
                  exact h
              refine Le.trans (b := ∑ y : BitVec 256, ((1 + C (Salt97Laws.qHit tgt) * X) ^ (n - 1) *
                ∏ m', facOf tgt (cacheB b q y) (cfgU cfg m) m').coeff j) ?_ ?_
              · refine Le.sum _ _ fun y => ?_
                have hA : Adm (cacheB b q y) (cfgU cfg m) := by
                  intro m' hs' hD
                  rcases eq_or_ne m' m with hm' | hm'
                  · rw [hm'] at hD
                    simp only [cfgU, Function.update_self] at hD
                    exact absurd rfl hD
                  · have hcfg : cfgU cfg m m' = cfg m' := by simp only [cfgU, Function.update_of_ne hm']
                    rw [hcfg] at hD
                    have hSo : Sof (cacheB b q y) m' = Sof b m' := by
                      ext x'; rw [mem_Sof, mem_Sof, cacheB_other hqx y hm' x']
                    rw [hSo]
                    exact hadm m' hs' hD
                have h := Le.of_le (hIH y (cacheB b q y) (cfgU cfg m) hA)
                exact h
              · have h := Le.of_le (sum_RB_le_c tgt m (cacheB b q) (cfgU cfg m) b cfg (n - 1) n
                  (1 + C (Salt97Laws.qHit tgt) * X) (by rw [← pow_succ, Nat.sub_add_cancel hpos]; exact ELe.refl _)
                  (fun y m' hm' => (wOf_facOf_congr tgt (b := b) (b' := cacheB b q y) (cfg := cfg)
                    (cfg' := cfgU cfg m) (m := m') rfl (fun x' => cacheB_other hqx y hm' x')
                    (by simp only [cfgU, Function.update_of_ne hm'])).2)
                  (fac_U tgt b cfg m x q hadm hs hqx hx) j)
                exact h
            · -- a signed message: weights pushed, the flagged mass does not grow
              set cfgS : BitVec 256 → Message → MCfg := fun y => Function.update cfg m
                ⟨(cfg m).C, (cfg m).D, fun z' => ∑ z, (cfg m).W z * Pr[= (y, z') | kernS tgt x z]⟩ with hcfgS
              rw [step_kernel tgt m (kernS tgt x) (cacheB b q) b cfg _ (fun η _ => by
                    rw [prog_hash_3 tgt b η q htag, raw97_mkS_S tgt b η q m x hc hq r0 hs]) F]
              refine Le.le ?_
              refine Le.trans (b := ∑ y : BitVec 256, ExW (wOf tgt (cacheB b q y) (cfgS y))
                (fun η' => F (y, mkS (cacheB b q y) η'))) ?_ ?_
              · refine Le.sum _ _ fun y => exW_mono_Le (fun m' z' => Le.of_le (le_of_eq ?_)) _
                rcases eq_or_ne m' m with hm' | hm'
                · rw [hm', Function.update_self, wOf_signed tgt b cfg m r0 hs,
                    wOf_signed tgt (cacheB b q y) (cfgS y) m r0 hs]
                  simp only [hcfgS, Function.update_self]
                · rw [Function.update_of_ne hm']
                  exact congrFun (wOf_facOf_congr tgt (b := b) (b' := cacheB b q y) (cfg := cfg) (cfg' := cfgS y)
                    (m := m') rfl (fun x' => cacheB_other hqx y hm' x')
                    (by simp only [hcfgS, Function.update_of_ne hm'])).1.symm z'
              refine Le.trans (b := ∑ y : BitVec 256, ((1 + C (Salt97Laws.qHit tgt) * X) ^ (n - 1) *
                ∏ m', facOf tgt (cacheB b q y) (cfgS y) m').coeff j) ?_ ?_
              · refine Le.sum _ _ fun y => ?_
                have hA : Adm (cacheB b q y) (cfgS y) := by
                  intro m' hs' hD
                  have hm' : m' ≠ m := by
                    rintro rfl; rw [show (cacheB b q y).signed m' = b.signed m' from rfl, hs] at hs'; cases hs'
                  have hcfg : cfgS y m' = cfg m' := by simp only [hcfgS, Function.update_of_ne hm']
                  rw [hcfg] at hD
                  have hSo : Sof (cacheB b q y) m' = Sof b m' := by
                    ext x'; rw [mem_Sof, mem_Sof, cacheB_other hqx y hm' x']
                  rw [hSo]
                  exact hadm m' hs' hD
                have h := Le.of_le (hIH y (cacheB b q y) (cfgS y) hA)
                exact h
              · have hm : ELe (∑ y : BitVec 256, facOf tgt (cacheB b q y) (cfgS y) m)
                    ((1 + C (Salt97Laws.qHit tgt) * X) * facOf tgt b cfg m) := by
                  have hfy : ∀ y, facOf tgt (cacheB b q y) (cfgS y) m =
                      C (∑ z', ∑ z, (cfg m).W z * Pr[= (y, z') | kernS tgt x z]) +
                      C (∑ z', (∑ z, (cfg m).W z * Pr[= (y, z') | kernS tgt x z]) *
                        (if z'.2.isSome = true then 1 else 0)) * X := by
                    intro y
                    rw [facOf_signed tgt (cacheB b q y) (cfgS y) m r0 hs]
                    simp only [hcfgS, Function.update_self]
                  have hf0 := facOf_signed tgt b cfg m r0 hs
                  simp only [hfy]
                  rw [hf0]
                  exact (fac_keep_gen (kernS tgt x) (fun z : Hid => z.2.isSome)
                    (fun z w hw => by rw [kernS_flag tgt x z w hw]) (cfg m).W).trans (ele_one_add_mul tgt _)
                have h := Le.of_le (sum_RB_le tgt m (cacheB b q) cfgS b cfg (n - 1) n
                  (1 + C (Salt97Laws.qHit tgt) * X) (by rw [← pow_succ, Nat.sub_add_cancel hpos]; exact ELe.refl _)
                  (fun y m' hm' => (wOf_facOf_congr tgt (b := b) (b' := cacheB b q y) (cfg := cfg) (cfg' := cfgS y)
                    (m := m') rfl (fun x' => cacheB_other hqx y hm' x')
                    (by simp only [hcfgS, Function.update_of_ne hm'])).2) hm j)
                exact h
        · -- cache hit
          exact step_view tgt (pure (y0, b)) b cfg hadm n (n - 1) j hle
            (fun z hz => by
              rw [support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact SameView.refl b)
            _ (fun η => by rw [prog_hash_3 tgt b η q htag, raw97_hit tgt b η q y0 hc, map_pure]) F hIH
      · -- non-tag-3 hash
        have hk : ∀ u, Salt97Laws.Tag3Bound (k u) n := by
          have h0 : (if tagOf q = 3 then 0 < n ∧ ∀ u, Salt97Laws.Tag3Bound (k u) (n - 1)
              else ∀ u, Salt97Laws.Tag3Bound (k u) n) := hn
          rwa [if_neg htag] at h0
        exact step_view tgt (SecAdvance.raw q b) b cfg hadm n n j le_rfl (sameView_raw htag)
          _ (fun η => prog_hash_ne tgt b η q htag) F (fun y b' cfg' ha => ih y n (hk y) b' cfg' ha j)
  · -- signing
    have hk : ∀ u, Salt97Laws.Tag3Bound (k u) n := hn
    have hIH : ∀ y b' cfg', Adm b' cfg' →
        ExW (wOf tgt b' cfg') (fun η => F (y, mkS b' η)) ≤ ((1 + C (Salt97Laws.qHit tgt) * X) ^ n * ∏ m, facOf tgt b' cfg' m).coeff j :=
      fun y b' cfg' ha => ih y n (hk y) b' cfg' ha j
    rcases hs : b.signed m with _ | r
    · set cfgG : SecAdvance.Row → Message → MCfg := fun r => Function.update cfg m
        ⟨(cfg m).C, (cfg m).D, fun z' => ∑ z, wOf tgt b cfg m z * Pr[= (r, z') | kernSign tgt z]⟩ with hcfgG
      rw [step_kernel tgt m (kernSign tgt) (SecAdvance.install tgt b m) b cfg _ (fun η _ => by
            rw [prog_sign, sign97_mkS tgt b η m hs]) F]
      have hsign : ∀ r, (SecAdvance.install tgt b m r).signed m = some r := fun r =>
        show Function.update b.signed m (some r) m = some r from Function.update_self _ _ _
      have hsign' : ∀ r m', m' ≠ m → (SecAdvance.install tgt b m r).signed m' = b.signed m' := fun r m' hm' =>
        show Function.update b.signed m (some r) m' = b.signed m' from Function.update_of_ne hm' _ _
      refine Le.le ?_
      refine Le.trans (b := ∑ r : SecAdvance.Row, ExW (wOf tgt (SecAdvance.install tgt b m r) (cfgG r))
        (fun η' => F (r, mkS (SecAdvance.install tgt b m r) η'))) ?_ ?_
      · refine Le.sum _ _ fun r => exW_mono_Le (fun m' z' => Le.of_le (le_of_eq ?_)) _
        rcases eq_or_ne m' m with hm' | hm'
        · rw [hm', Function.update_self, wOf_signed tgt (SecAdvance.install tgt b m r) (cfgG r) m r (hsign r)]
          simp only [hcfgG, Function.update_self]
        · rw [Function.update_of_ne hm']
          exact congrFun (wOf_facOf_congr tgt (b := b) (b' := SecAdvance.install tgt b m r) (cfg := cfg)
            (cfg' := cfgG r) (m := m') (hsign' r m' hm') (fun x' => install_other tgt b m r hm' x')
            (by simp only [hcfgG, Function.update_of_ne hm'])).1.symm z'
      refine Le.trans (b := ∑ r : SecAdvance.Row, ((1 + C (Salt97Laws.qHit tgt) * X) ^ n *
        ∏ m', facOf tgt (SecAdvance.install tgt b m r) (cfgG r) m').coeff j) ?_ ?_
      · refine Le.sum _ _ fun r => ?_
        have hA : Adm (SecAdvance.install tgt b m r) (cfgG r) := by
          intro m' hs' hD
          have hm' : m' ≠ m := by rintro rfl; rw [hsign r] at hs'; cases hs'
          have hcfg : cfgG r m' = cfg m' := by simp only [hcfgG, Function.update_of_ne hm']
          rw [hcfg] at hD
          have hSo : Sof (SecAdvance.install tgt b m r) m' = Sof b m' := by
            ext x'; rw [mem_Sof, mem_Sof, install_other tgt b m r hm' x']
          rw [hSo]
          exact hadm m' (by rw [← hsign' r m' hm']; exact hs') hD
        have h := Le.of_le (hIH r (SecAdvance.install tgt b m r) (cfgG r) hA)
        exact h
      · have hm : ELe (∑ r : SecAdvance.Row, facOf tgt (SecAdvance.install tgt b m r) (cfgG r) m)
            (1 * facOf tgt b cfg m) := by
          have hfr : ∀ r, facOf tgt (SecAdvance.install tgt b m r) (cfgG r) m =
              C (∑ z', ∑ z, wOf tgt b cfg m z * Pr[= (r, z') | kernSign tgt z]) +
              C (∑ z', (∑ z, wOf tgt b cfg m z * Pr[= (r, z') | kernSign tgt z]) *
                (if z'.2.isSome = true then 1 else 0)) * X := by
            intro r
            rw [facOf_signed tgt (SecAdvance.install tgt b m r) (cfgG r) m r (hsign r)]
            simp only [hcfgG, Function.update_self]
          simp only [hfr, one_mul]
          exact (fac_keep_gen (kernSign tgt) (fun z : Hid => z.2.isSome)
            (fun z w hw => by rw [kernSign_flag tgt z w hw]) (wOf tgt b cfg m)).trans (facOf_lower tgt b cfg m)
        have h := Le.of_le (sum_RB_le tgt m (SecAdvance.install tgt b m) cfgG b cfg n n 1
          (by rw [mul_one]; exact ELe.refl _)
          (fun r m' hm' => (wOf_facOf_congr tgt (b := b) (b' := SecAdvance.install tgt b m r) (cfg := cfg)
            (cfg' := cfgG r) (m := m') (hsign' r m' hm') (fun x' => install_other tgt b m r hm' x')
            (by simp only [hcfgG, Function.update_of_ne hm'])).2) hm j)
        exact h
    · exact step_view tgt (pure (r, b)) b cfg hadm n n j le_rfl
        (fun z hz => by
          rw [support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact SameView.refl b)
        _ (fun η => by rw [prog_sign, sign97_mkS_signed tgt b η m r hs, map_pure]) F hIH

theorem main_ih {α : Type} (p : OracleComp SecAdvance.TapeSpec α) : Claim tgt p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact claim_pure tgt a
  | query_bind t k ih => exact claim_query_bind tgt t k ih

end

/-! ## K. P3 -/

/-- **P3.** The flag count of the pending game is binomially dominated: for every adversary with at most `N` raw tag-3
queries on every path, `E[C(count, j)] ≤ C(N, j)·qHit^j` for every `j`. -/
theorem flags_FMHyp_E {α : Type} (tgt : Nat → Nat) (p : OracleComp SecAdvance.TapeSpec α) (N : Nat)
    (hp : Salt97Laws.Tag3Bound p N) :
    Salt97.EarlyTail.FMHyp ((simulateQ (Salt97.Program97.programmed97 tgt) p).run (Salt97.Program97.init97 [] []))
      (fun z => z.2.count) N (Salt97Laws.qHit tgt) := by
  intro j
  have hadm : Adm SecAdvance.initial (fun _ => (⟨0, 1, fun _ => 0⟩ : MCfg)) := by
    intro m _ _
    ext x
    rw [mem_Sof]
    simp [SecAdvance.initial]
  have h := main_ih tgt p N hp SecAdvance.initial (fun _ => ⟨0, 1, fun _ => 0⟩) hadm j
  have hw : ∀ m z, wOf tgt SecAdvance.initial (fun _ => (⟨0, 1, fun _ => 0⟩ : MCfg)) m z =
      if z = (none, none) then 1 else 0 := by
    intro m z
    have hs : SecAdvance.initial.signed m = none := rfl
    rw [wOf_unsigned tgt _ _ m hs]
    rcases z with ⟨_ | ua, _ | fl⟩
    · rw [if_pos rfl]; rfl
    · rw [if_neg (fun h => by cases (Prod.mk.inj h).2)]
      show (if (some fl : Option (Salt × BitVec 256)) = none then (1 : ℝ≥0∞) else 0) = 0
      rw [if_neg (fun h => by cases h)]
    · rw [if_neg (fun h => by cases (Prod.mk.inj h).1)]
      show (if (none : Option (Salt × BitVec 256)) = flagOf tgt ua (Sof SecAdvance.initial m) then
        (0 : ℝ≥0∞) * post tgt (Sof SecAdvance.initial m) (yOf SecAdvance.initial m) ua else 0) = 0
      split_ifs <;> simp only [zero_mul]
    · rw [if_neg (fun h => by cases (Prod.mk.inj h).1)]
      show (if (some fl : Option (Salt × BitVec 256)) = flagOf tgt ua (Sof SecAdvance.initial m) then
        (0 : ℝ≥0∞) * post tgt (Sof SecAdvance.initial m) (yOf SecAdvance.initial m) ua else 0) = 0
      split_ifs <;> simp only [zero_mul]
  have hLHS : ExW (wOf tgt SecAdvance.initial (fun _ => (⟨0, 1, fun _ => 0⟩ : MCfg)))
      (fun η => expectedValue ((simulateQ (programmed97 tgt) p).run (mkS SecAdvance.initial η))
        (fun z => ((z.2.count).choose j : ℝ≥0∞))) =
      expectedValue ((simulateQ (programmed97 tgt) p).run (init97 [] [])) (fun z => ((z.2.count).choose j : ℝ≥0∞)) := by
    unfold ExW
    rw [Finset.sum_eq_single (fun _ => ((none, none) : Hid))]
    · simp only [hw, eq_self_iff_true, if_true, Finset.prod_const_one, one_mul, mkS_init]
    · intro η _ hη
      have : ∃ m, η m ≠ (none, none) := by
        by_contra hall
        push_neg at hall
        exact hη (funext hall)
      obtain ⟨m, hm⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hw, if_neg hm]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfac : ∀ m, facOf tgt SecAdvance.initial (fun _ => (⟨0, 1, fun _ => 0⟩ : MCfg)) m = 1 := by
    intro m
    have hs : SecAdvance.initial.signed m = none := rfl
    have hS : Sof SecAdvance.initial m = ∅ := by
      ext x; rw [mem_Sof]; simp [SecAdvance.initial]
    rw [facOf_unsigned tgt _ _ m hs, hS, postT_empty, psiT_empty]
    simp
  rw [hLHS] at h
  simp only [hfac, Finset.prod_const_one, mul_one, coeff_lin_pow] at h
  exact h

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97P3
