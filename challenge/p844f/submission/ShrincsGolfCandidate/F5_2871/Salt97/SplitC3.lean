import ShrincsGolfCandidate.F5_2871.Salt97.Laws
import ShrincsGolfCandidate.F5_2871.SecGame97Budget

/-! SALT97 split.

Proof of `flaggedCover97` (C3, budget form). Helpers live in the namespace `C3` (unique names for the merge).
* (F) `observe97_tapes`: the run keeps the presampled tapes, `digest0 = d` and `early0 = e`.
* Union bound over the early index `i`: `coverF ⊆ ⋃ᵢ {i < count} ∩ Cov_i(d, e)`.
* (A) `count_swap`: `Pr[i < count]` does not depend on the early cell `e[i]` (it is read only at the `(i+1)`-th
  early hit, after `i < count` is decided).
* (C) `sampleEarly_resample` + `drawAcc_covered`: resampling `e[i]` of the i.i.d. tape, the cell is covered by the
  rest of the cap set with probability `density(rest) · 2^256 / |Acc|`.
* (B) `count_mean`: `E[count | d, e] ≤ Q · 2^-70` for every pair of tapes.
* Arithmetic `rate_le`: `2^-70 · 2^256 / |Acc| ≤ 2^-50`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec SecCodec BgsCode BgsCover
open SecPlantedTransfer
open SecPlanting (Words structuredQueries)
open SecObserve97 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

variable {tgt : Nat → Nat}

namespace C3

/-- The weight `2^256 / |Acc|`: the covered probability of one accepted draw is `density · accW`. -/
noncomputable def accW : ℝ≥0∞ := (2 ^ 256 : ℝ≥0∞) / (HMSG_ACCEPT_COUNT : ℝ≥0∞)

/-- The early cell `i` of the tape `e` is covered by the rest of the cap set `d ++ e.eraseIdx i`. -/
def covIdx (d e : List (BitVec 256)) (i : Nat) : Prop :=
  ∃ x, e[i]? = some x ∧ bgsCoveredList (earlyHistory d ++ earlyHistory (e.eraseIdx i)) (decodeHMsg x)

theorem covIdx_lt {d e : List (BitVec 256)} {i : Nat} (h : covIdx d e i) : i < e.length := by
  obtain ⟨x, hx, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hx).1

theorem covIdx_set (d e : List (BitVec 256)) (i : Nat) (x : BitVec 256) (hi : i < e.length) :
    covIdx d (e.set i x) i ↔ bgsCoveredList (earlyHistory d ++ earlyHistory (e.eraseIdx i)) (decodeHMsg x) := by
  unfold covIdx
  rw [List.getElem?_set_self hi, List.eraseIdx_set_eq]
  constructor
  · rintro ⟨y, hy, hc⟩
    cases hy
    exact hc
  · intro hc
    exact ⟨x, rfl, hc⟩

theorem rest_subset (d e : List (BitVec 256)) (i : Nat) :
    earlyHistory d ++ earlyHistory (e.eraseIdx i) ⊆ capHistory d e := by
  unfold capHistory earlyHistory
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact List.mem_append_left _ hy
  · exact List.mem_append_right _ (List.map_subset _ List.eraseIdx_subset hy)

/-! ### (C) arithmetic, uniform sampling, the i.i.d. tape -/


theorem accept_count_ge : 2 ^ 236 ≤ HMSG_ACCEPT_COUNT := by decide

theorem accW_le : accW ≤ (2 : ℝ≥0∞) ^ 20 := by
  unfold accW
  have h0 : (HMSG_ACCEPT_COUNT : ℝ≥0∞) ≠ 0 := by
    have : 0 < HMSG_ACCEPT_COUNT := lt_of_lt_of_le (by positivity) accept_count_ge
    exact_mod_cast this.ne'
  have ht : (HMSG_ACCEPT_COUNT : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_le_iff h0 ht]
  have hN : 2 ^ 256 ≤ 2 ^ 20 * HMSG_ACCEPT_COUNT :=
    calc 2 ^ 256 = 2 ^ 20 * 2 ^ 236 := by norm_num
      _ ≤ 2 ^ 20 * HMSG_ACCEPT_COUNT := Nat.mul_le_mul_left _ accept_count_ge
  exact_mod_cast hN

theorem rate_le : ((2 : ℝ≥0∞) ^ 70)⁻¹ * accW ≤ ((2 : ℝ≥0∞) ^ 50)⁻¹ := by
  calc ((2 : ℝ≥0∞) ^ 70)⁻¹ * accW ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ * 2 ^ 20 := by gcongr; exact accW_le
    _ = ((2 : ℝ≥0∞) ^ 50)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 70 = 2 ^ 50 * 2 ^ 20 by rw [← pow_add],
          ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
          mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
          mul_one]

theorem card_bv256 : Fintype.card (BitVec 256) = 2 ^ 256 := by
  let e : BitVec 256 ≃ Fin (2 ^ 256) := ⟨BitVec.toFin, BitVec.ofFin, by intro x; rfl, by intro x; rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Fubini for two `ProbComp`s. -/
theorem mean_comm {β γ : Type} (p : ProbComp β) (q : ProbComp γ) (F : β → γ → ℝ≥0∞) :
    expectedValue p (fun b => expectedValue q (fun c => F b c)) =
      expectedValue q (fun c => expectedValue p (fun b => F b c)) := by
  simp only [expectedValue, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => tsum_congr fun b => ?_
  ring

theorem sampleEarly_succ (n : Nat) (f : List (BitVec 256) → ℝ≥0∞) :
    expectedValue (sampleEarly tgt (n + 1)) f =
      expectedValue (drawAcc tgt) (fun e0 => expectedValue (sampleEarly tgt n) (fun es => f (e0 :: es))) := by
  simp only [sampleEarly, drawEarly, SecCoverage.mean_bind, SecCoverage.mean_pure]

theorem sampleEarly_resample (n i : Nat) (hi : i < n) (f : List (BitVec 256) → ℝ≥0∞) :
    expectedValue (sampleEarly tgt n) f =
      expectedValue (sampleEarly tgt n) (fun e => expectedValue (drawAcc tgt) (fun x => f (e.set i x))) := by
  induction n generalizing i f with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    rw [sampleEarly_succ, sampleEarly_succ]
    cases i with
    | zero =>
      simp only [List.set_cons_zero]
      rw [mean_comm (sampleEarly tgt n) (drawAcc tgt)]
      simp only [SecCoverage.mean_const]
    | succ j =>
      simp only [List.set_cons_succ]
      refine congrArg _ (funext fun e0 => ?_)
      exact ih j (Nat.lt_of_succ_lt_succ hi) (fun es => f (e0 :: es))

theorem acc_nonempty : (Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true).Nonempty := by
  rw [← Finset.card_pos, card_hmsgAcceptT_eq, card_hmsgAccept]
  exact lt_of_lt_of_le (by positivity) accept_count_ge

/-- Uniform sampling from a nonempty finset (generic: no enumeration of a concrete type). -/
theorem gen_uniformOf_prob {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) (hA : A.Nonempty) (dflt : α)
    (P : α → Prop) [DecidablePred P] :
    Pr[P | uniformOf A dflt] = ((A.filter P).card : ℝ≥0∞) / (A.card : ℝ≥0∞) := by
  unfold uniformOf
  rw [dif_pos hA]
  rw [probEvent_map, probEvent_uniformSample, Fintype.card_coe]
  congr 2
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    Function.comp_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨hx, hp⟩
    exact ⟨⟨x, hx⟩, hp, rfl⟩

theorem gen_filter_filter_card {α : Type} [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    ((Finset.univ.filter P).filter Q).card = (Finset.univ.filter fun x => P x ∧ Q x).card := by
  rw [Finset.filter_filter]

theorem gen_div_split (a b c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤) : a / b = a / c * (c / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hct,
    one_mul]

theorem drawAcc_covered (hist : List HMsgDecoded) :
    Pr[fun x => bgsCoveredList hist (decodeHMsg x) | drawAcc tgt] = SecCoverage.density tgt hist * accW := by
  classical
  have hne := acc_nonempty (tgt := tgt)
  have h1 : Pr[fun x => bgsCoveredList hist (decodeHMsg x) | drawAcc tgt] =
      ((((Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true).filter
          fun x => bgsCoveredList hist (decodeHMsg x)).card : ℕ) : ℝ≥0∞) /
        (((Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true).card : ℕ) : ℝ≥0∞) :=
    gen_uniformOf_prob _ hne 0 _
  have h2 : SecCoverage.density tgt hist =
      (((Finset.univ.filter fun x : BitVec 256 => hmsgAcceptT tgt x = true ∧
          bgsCoveredList hist (decodeHMsg x)).card : ℕ) : ℝ≥0∞) / ((Fintype.card (BitVec 256) : ℕ) : ℝ≥0∞) :=
    probEvent_uniformSample _ _
  have h3 := gen_filter_filter_card (fun a : BitVec 256 => hmsgAcceptT tgt a = true)
    (fun x => bgsCoveredList hist (decodeHMsg x))
  have h4 : (Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true).card = HMSG_ACCEPT_COUNT := by
    rw [card_hmsgAcceptT_eq, card_hmsgAccept]
  rw [h1, h2, h3, h4, card_bv256, accW]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact gen_div_split _ _ _ (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-! ### Normal forms and support of the flagged steps; (F) -/

/-! ### Normal forms of the flagged steps (v6 classical `dite`: rewrite the discriminants, never `split`) -/

theorem raw97_cached (q : Query) (s : State97 Salt) (y : BitVec 256) (hc : s.base.cache q = some y) :
    raw97 tgt q s = pure (y, s) := by
  unfold raw97; rw [hc]

theorem raw97_nocell (q : Query) (s : State97 Salt) (hc : s.base.cache q = none) (hq : cellOf q = none) :
    raw97 tgt q s = (fun y => (y, cacheIt s q y)) <$> ($ᵗ BitVec 256) := by
  unfold raw97; rw [hc]; dsimp only; rw [hq]

theorem raw97_touched (q : Query) (s : State97 Salt) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (hc : s.base.cache q = none) (hq : cellOf q = some (m, x)) (hw : s.walk m = some ua) :
    raw97 tgt q s = cellStep97 tgt q m x ua s := by
  unfold raw97; rw [hc]; dsimp only; rw [hq]; dsimp only; unfold touch; rw [hw]; exact pure_bind _ _

theorem raw97_first (q : Query) (s : State97 Salt) (m : Message) (x : Salt)
    (hc : s.base.cache q = none) (hq : cellOf q = some (m, x)) (hw : s.walk m = none) :
    raw97 tgt q s = SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a =>
      cellStep97 tgt q m x (u, a) (touchIt s m u a) := by
  unfold raw97; rw [hc]; dsimp only; rw [hq]; dsimp only; unfold touch; rw [hw]
  simp only [bind_assoc, pure_bind]

section cellStep

variable (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt)

theorem cs_off (hw : walkIdx ua.1.1 x = none) :
    cellStep97 tgt q m x ua s1 = (fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256) := by
  unfold cellStep97; rw [hw]

theorem cs_nostop (c : SecAdvance.Counter) (hw : walkIdx ua.1.1 x = some c)
    (hk : SecAdvance.stop tgt ua.1 = none) :
    cellStep97 tgt q m x ua s1 = pure (ua.1.2 c, cacheIt s1 q (ua.1.2 c)) := by
  unfold cellStep97; rw [hw]; dsimp only; rw [hk]

theorem cs_before (c : SecAdvance.Counter) (k : Nat) (hw : walkIdx ua.1.1 x = some c)
    (hk : SecAdvance.stop tgt ua.1 = some k) (hck : c.val < k) :
    cellStep97 tgt q m x ua s1 = pure (ua.1.2 c, cacheIt s1 q (ua.1.2 c)) := by
  unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only; rw [if_pos hck]

theorem cs_after (c : SecAdvance.Counter) (k : Nat) (hw : walkIdx ua.1.1 x = some c)
    (hk : SecAdvance.stop tgt ua.1 = some k) (hck : k < c.val) :
    cellStep97 tgt q m x ua s1 = (fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256) := by
  unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only
  rw [if_neg (by omega), if_neg (by omega)]

theorem cs_hit_signed (c : SecAdvance.Counter) (k : Nat) (hw : walkIdx ua.1.1 x = some c)
    (hk : SecAdvance.stop tgt ua.1 = some k) (hck : c.val = k) (r : SecAdvance.Row)
    (hs : s1.base.signed m = some r) :
    cellStep97 tgt q m x ua s1 = (fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256) := by
  unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only
  rw [if_neg (by omega), if_pos hck, hs]

theorem cs_hit_tape (c : SecAdvance.Counter) (k : Nat) (hw : walkIdx ua.1.1 x = some c)
    (hk : SecAdvance.stop tgt ua.1 = some k) (hck : c.val = k)
    (hs : s1.base.signed m = none) (e : BitVec 256) (es : List (BitVec 256)) (he : s1.early = e :: es) :
    cellStep97 tgt q m x ua s1 = pure (e, flagIt s1 q m x e es) := by
  unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only
  rw [if_neg (by omega), if_pos hck, hs]; dsimp only; rw [he]

theorem cs_hit_pend (c : SecAdvance.Counter) (k : Nat) (hw : walkIdx ua.1.1 x = some c)
    (hk : SecAdvance.stop tgt ua.1 = some k) (hck : c.val = k)
    (hs : s1.base.signed m = none) (he : s1.early = []) :
    cellStep97 tgt q m x ua s1 = pure (ua.2, flagIt s1 q m x ua.2 []) := by
  unfold cellStep97; rw [hw]; dsimp only; rw [hk]; dsimp only
  rw [if_neg (by omega), if_pos hck, hs]; dsimp only; rw [he]

end cellStep

theorem sign97_signed (s : State97 Salt) (m : Message) (t : List (BitVec 256)) (r : SecAdvance.Row)
    (hs : s.base.signed m = some r) : sign97 tgt s m t = pure (r, s, t) := by
  unfold sign97; rw [hs]

theorem sign97_touched (s : State97 Salt) (m : Message) (t : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256)
    (hs : s.base.signed m = none) (hw : s.walk m = some ua) : sign97 tgt s m t = signStep97 tgt m t ua s := by
  unfold sign97; rw [hs]; dsimp only; unfold touch; rw [hw]; exact pure_bind _ _

theorem sign97_first (s : State97 Salt) (m : Message) (t : List (BitVec 256))
    (hs : s.base.signed m = none) (hw : s.walk m = none) :
    sign97 tgt s m t = SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a =>
      signStep97 tgt m t (u, a) (touchIt s m u a) := by
  unfold sign97; rw [hs]; dsimp only; unfold touch; rw [hw]
  simp only [bind_assoc, pure_bind]

section signStep

variable (m : Message) (t : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt)

theorem ss_nostop (hk : SecAdvance.stop tgt ua.1 = none) :
    signStep97 tgt m t ua s1 = pure (ua.1, installIt tgt s1 m ua.1, t) := by
  unfold signStep97; rw [hk]

theorem ss_flagged (k : Nat) (hk : SecAdvance.stop tgt ua.1 = some k) (xe : Salt × BitVec 256)
    (hf : s1.flags m = some xe) :
    signStep97 tgt m t ua s1 =
      pure (fillRow tgt ua.1 xe.2, installIt tgt s1 m (fillRow tgt ua.1 xe.2), t) := by
  unfold signStep97; rw [hk]; dsimp only; rw [hf]

theorem ss_tape (k : Nat) (hk : SecAdvance.stop tgt ua.1 = some k) (hf : s1.flags m = none)
    (d : BitVec 256) (ds : List (BitVec 256)) (ht : t = d :: ds) :
    signStep97 tgt m t ua s1 = pure (fillRow tgt ua.1 d, installIt tgt s1 m (fillRow tgt ua.1 d), ds) := by
  unfold signStep97; rw [hk]; dsimp only; rw [hf]; dsimp only; rw [ht]

theorem ss_pend (k : Nat) (hk : SecAdvance.stop tgt ua.1 = some k) (hf : s1.flags m = none) (ht : t = []) :
    signStep97 tgt m t ua s1 = pure (fillRow tgt ua.1 ua.2, installIt tgt s1 m (fillRow tgt ua.1 ua.2), []) := by
  unfold signStep97; rw [hk]; dsimp only; rw [hf]; dsimp only; rw [ht]

end signStep

theorem step97_coin (n : ℕ) (s : TapeState97) :
    step97 tgt (.inl (.inl n)) s = (fun v => (v, s)) <$> (query (spec := unifSpec) n : ProbComp _) := by
  simp only [step97, programmed97, StateT.run, Functor.map_map]
  rfl

theorem step97_raw (q : Query) (s : TapeState97) (ht : tagOf q = 3) :
    step97 tgt (.inl (.inr q)) s = (fun z => (z.1, z.2, s.2)) <$> raw97 tgt q s.1 := by
  simp only [step97, programmed97, ht, if_true, StateT.run]
  rfl

theorem step97_hash (q : Query) (s : TapeState97) (ht : tagOf q ≠ 3) :
    step97 tgt (.inl (.inr q)) s =
      (fun z => (z.1, ({ s.1 with base := z.2 } : State97 Salt), s.2)) <$> SecAdvance.raw q s.1.base := by
  simp only [step97, programmed97, ht, if_false, StateT.run, Functor.map_map]

theorem step97_sign (m : Message) (s : TapeState97) : step97 tgt (.inr m) s = sign97 tgt s.1 m s.2 := rfl

/-! ### Support shape of the steps -/

/-- Every output of `cellStep97` caches the queried cell, or records an early hit there. -/
theorem cs_support (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt)
    (out : BitVec 256 × State97 Salt) (h : out ∈ support (cellStep97 tgt q m x ua s1)) :
    out.2 = cacheIt s1 q out.1 ∨ ∃ es, out.2 = flagIt s1 q m x out.1 es := by
  have fresh : out ∈ support ((fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)) →
      out.2 = cacheIt s1 q out.1 ∨ ∃ es, out.2 = flagIt s1 q m x out.1 es := by
    intro h'
    rw [support_map] at h'
    obtain ⟨y, _, rfl⟩ := h'
    exact Or.inl rfl
  cases hw : walkIdx ua.1.1 x with
  | none => exact fresh (cs_off q m x ua s1 hw ▸ h)
  | some c =>
    cases hk : SecAdvance.stop tgt ua.1 with
    | none =>
      rw [cs_nostop q m x ua s1 c hw hk, mem_support_pure_iff] at h
      subst h
      exact Or.inl rfl
    | some k =>
      rcases lt_trichotomy c.val k with hck | hck | hck
      · rw [cs_before q m x ua s1 c k hw hk hck, mem_support_pure_iff] at h
        subst h
        exact Or.inl rfl
      · cases hs : s1.base.signed m with
        | some r => exact fresh (cs_hit_signed q m x ua s1 c k hw hk hck r hs ▸ h)
        | none =>
          cases he : s1.early with
          | cons e es =>
            rw [cs_hit_tape q m x ua s1 c k hw hk hck hs e es he, mem_support_pure_iff] at h
            subst h
            exact Or.inr ⟨es, rfl⟩
          | nil =>
            rw [cs_hit_pend q m x ua s1 c k hw hk hck hs he, mem_support_pure_iff] at h
            subst h
            exact Or.inr ⟨[], rfl⟩
      · exact fresh (cs_after q m x ua s1 c k hw hk hck ▸ h)

/-- Every output state of `raw97` is the input state, or (after a possible first touch) the input with the queried cell
cached, or with an early hit recorded there. -/
theorem raw97_support (q : Query) (s : State97 Salt) (out : BitVec 256 × State97 Salt)
    (h : out ∈ support (raw97 tgt q s)) :
    out.2 = s ∨ ∃ s1 : State97 Salt, (s1 = s ∨ ∃ m u a, s1 = touchIt s m u a) ∧
      (out.2 = cacheIt s1 q out.1 ∨ ∃ m x es, out.2 = flagIt s1 q m x out.1 es) := by
  cases hc : s.base.cache q with
  | some y =>
    rw [raw97_cached q s y hc, mem_support_pure_iff] at h
    subst h
    exact Or.inl rfl
  | none =>
    cases hq : cellOf q with
    | none =>
      rw [raw97_nocell q s hc hq, support_map] at h
      obtain ⟨y, _, rfl⟩ := h
      exact Or.inr ⟨s, Or.inl rfl, Or.inl rfl⟩
    | some mx =>
      obtain ⟨m, x⟩ := mx
      cases hw : s.walk m with
      | some ua =>
        rw [raw97_touched q s m x ua hc hq hw] at h
        rcases cs_support q m x ua s out h with h1 | ⟨es, h1⟩
        · exact Or.inr ⟨s, Or.inl rfl, Or.inl h1⟩
        · exact Or.inr ⟨s, Or.inl rfl, Or.inr ⟨m, x, es, h1⟩⟩
      | none =>
        rw [raw97_first q s m x hc hq hw, mem_support_bind_iff] at h
        obtain ⟨u, _, h⟩ := h
        rw [mem_support_bind_iff] at h
        obtain ⟨a, _, h⟩ := h
        rcases cs_support q m x (u, a) (touchIt s m u a) out h with h1 | ⟨es, h1⟩
        · exact Or.inr ⟨touchIt s m u a, Or.inr ⟨m, u, a, rfl⟩, Or.inl h1⟩
        · exact Or.inr ⟨touchIt s m u a, Or.inr ⟨m, u, a, rfl⟩, Or.inr ⟨m, x, es, h1⟩⟩

/-- Every output state of `signStep97` installs a row (fields other than `base` kept). -/
theorem ss_support (m : Message) (t : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (h : out ∈ support (signStep97 tgt m t ua s1)) :
    out.2.1 = installIt tgt s1 m out.1 := by
  cases hk : SecAdvance.stop tgt ua.1 with
  | none =>
    rw [ss_nostop m t ua s1 hk, mem_support_pure_iff] at h
    subst h; rfl
  | some k =>
    cases hf : s1.flags m with
    | some xe =>
      rw [ss_flagged m t ua s1 k hk xe hf, mem_support_pure_iff] at h
      subst h; rfl
    | none =>
      cases t with
      | cons d ds =>
        rw [ss_tape m (d :: ds) ua s1 k hk hf d ds rfl, mem_support_pure_iff] at h
        subst h; rfl
      | nil =>
        rw [ss_pend m [] ua s1 k hk hf rfl, mem_support_pure_iff] at h
        subst h; rfl

theorem sign97_support (s : State97 Salt) (m : Message) (t : List (BitVec 256))
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (h : out ∈ support (sign97 tgt s m t)) :
    out.2.1 = s ∨ ∃ s1 : State97 Salt, (s1 = s ∨ ∃ u a, s1 = touchIt s m u a) ∧ out.2.1 = installIt tgt s1 m out.1 := by
  cases hs : s.base.signed m with
  | some r =>
    rw [sign97_signed s m t r hs, mem_support_pure_iff] at h
    subst h
    exact Or.inl rfl
  | none =>
    cases hw : s.walk m with
    | some ua =>
      rw [sign97_touched s m t ua hs hw] at h
      exact Or.inr ⟨s, Or.inl rfl, ss_support m t ua s out h⟩
    | none =>
      rw [sign97_first s m t hs hw, mem_support_bind_iff] at h
      obtain ⟨u, _, h⟩ := h
      rw [mem_support_bind_iff] at h
      obtain ⟨a, _, h⟩ := h
      exact Or.inr ⟨touchIt s m u a, Or.inr ⟨u, a, rfl⟩, ss_support m t (u, a) (touchIt s m u a) out h⟩

/-! ### Field lemmas (`cases s; rfl`: never let a defeq check compare an installed state with another state) -/

section fields

variable (s : State97 Salt)

theorem installIt_d0 (m : Message) (r : SecAdvance.Row) : (installIt tgt s m r).digest0 = s.digest0 := by
  cases s; rfl
theorem installIt_e0 (m : Message) (r : SecAdvance.Row) : (installIt tgt s m r).early0 = s.early0 := by
  cases s; rfl
theorem installIt_count (m : Message) (r : SecAdvance.Row) : (installIt tgt s m r).count = s.count := by
  cases s; rfl
theorem installIt_early (m : Message) (r : SecAdvance.Row) : (installIt tgt s m r).early = s.early := by
  cases s; rfl
theorem installIt_flags (m : Message) (r : SecAdvance.Row) : (installIt tgt s m r).flags = s.flags := by
  cases s; rfl
theorem installIt_walk (m : Message) (r : SecAdvance.Row) : (installIt tgt s m r).walk = s.walk := by
  cases s; rfl
theorem installIt_base (m : Message) (r : SecAdvance.Row) :
    (installIt tgt s m r).base = SecAdvance.install tgt s.base m r := by
  cases s; rfl

theorem cacheIt_d0 (q : Query) (y : BitVec 256) : (cacheIt s q y).digest0 = s.digest0 := by cases s; rfl
theorem cacheIt_e0 (q : Query) (y : BitVec 256) : (cacheIt s q y).early0 = s.early0 := by cases s; rfl
theorem cacheIt_count (q : Query) (y : BitVec 256) : (cacheIt s q y).count = s.count := by cases s; rfl
theorem cacheIt_early (q : Query) (y : BitVec 256) : (cacheIt s q y).early = s.early := by cases s; rfl
theorem cacheIt_flags (q : Query) (y : BitVec 256) : (cacheIt s q y).flags = s.flags := by cases s; rfl
theorem cacheIt_walk (q : Query) (y : BitVec 256) : (cacheIt s q y).walk = s.walk := by cases s; rfl

theorem flagIt_d0 (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (es : List (BitVec 256)) :
    (flagIt s q m x e es).digest0 = s.digest0 := by cases s; rfl
theorem flagIt_e0 (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (es : List (BitVec 256)) :
    (flagIt s q m x e es).early0 = s.early0 := by cases s; rfl
theorem flagIt_count (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (es : List (BitVec 256)) :
    (flagIt s q m x e es).count = s.count + 1 := by cases s; rfl
theorem flagIt_walk (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (es : List (BitVec 256)) :
    (flagIt s q m x e es).walk = s.walk := by cases s; rfl

theorem touchIt_d0 (m : Message) (u : SecAdvance.Row) (a : BitVec 256) : (touchIt s m u a).digest0 = s.digest0 := by
  cases s; rfl
theorem touchIt_e0 (m : Message) (u : SecAdvance.Row) (a : BitVec 256) : (touchIt s m u a).early0 = s.early0 := by
  cases s; rfl
theorem touchIt_count (m : Message) (u : SecAdvance.Row) (a : BitVec 256) : (touchIt s m u a).count = s.count := by
  cases s; rfl
theorem touchIt_early (m : Message) (u : SecAdvance.Row) (a : BitVec 256) : (touchIt s m u a).early = s.early := by
  cases s; rfl
theorem touchIt_base (m : Message) (u : SecAdvance.Row) (a : BitVec 256) : (touchIt s m u a).base = s.base := by
  cases s; rfl

end fields

/-! ### (F) the tapes are kept -/

theorem step97_tapes (q : SecAdvance.TapeSpec.Domain) (s : TapeState97)
    (x : SecAdvance.TapeSpec.Range q × TapeState97) (h : x ∈ support (step97 tgt q s)) :
    x.2.1.digest0 = s.1.digest0 ∧ x.2.1.early0 = s.1.early0 := by
  rcases q with (⟨n | q⟩ | m)
  · rw [step97_coin, support_map] at h
    obtain ⟨v, _, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · by_cases ht : tagOf q = 3
    · rw [step97_raw q s ht, support_map] at h
      obtain ⟨out, hout, rfl⟩ := h
      change out.2.digest0 = s.1.digest0 ∧ out.2.early0 = s.1.early0
      rcases raw97_support q s.1 out hout with h1 | ⟨s1, hs1, h2⟩
      · rw [h1]; exact ⟨rfl, rfl⟩
      · have hs1' : s1.digest0 = s.1.digest0 ∧ s1.early0 = s.1.early0 := by
          rcases hs1 with rfl | ⟨m, u, a, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨touchIt_d0 _ _ _ _, touchIt_e0 _ _ _ _⟩
        rcases h2 with h2 | ⟨m, x, es, h2⟩
        · rw [h2, cacheIt_d0, cacheIt_e0]; exact hs1'
        · rw [h2, flagIt_d0, flagIt_e0]; exact hs1'
    · rw [step97_hash q s ht, support_map] at h
      obtain ⟨out, _, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  · rw [step97_sign] at h
    change x ∈ support (sign97 tgt s.1 m s.2) at h
    rcases sign97_support s.1 m s.2 x h with h1 | ⟨s1, hs1, h2⟩
    · rw [h1]; exact ⟨rfl, rfl⟩
    · rw [h2, installIt_d0, installIt_e0]
      rcases hs1 with rfl | ⟨u, a, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨touchIt_d0 _ _ _ _, touchIt_e0 _ _ _ _⟩

theorem observe97_tapes {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState97) (z : Observed97 α) (hz : z ∈ support ((observe97 tgt) h p s)) :
    z.state.1.digest0 = s.1.digest0 ∧ z.state.1.early0 = s.1.early0 := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure a =>
    rw [observe97_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨rfl, rfl⟩
  | query_bind q k ih =>
    rw [observe97_query_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨h1, h2⟩ := ih x.1 x.2 z' hz'
    obtain ⟨h3, h4⟩ := step97_tapes q s x hx
    exact ⟨h1.trans h3, h2.trans h4⟩

/-! ### (A) the count event does not read the early cell `i` -/

/-- Expectation through a map. -/
theorem mean_map {β γ : Type} (mx : ProbComp β) (f : β → γ) (G : γ → ℝ≥0∞) :
    expectedValue (f <$> mx) G = expectedValue mx (fun b => G (f b)) := by
  rw [map_eq_bind_pure_comp, SecCoverage.mean_bind]
  simp only [Function.comp_apply, SecCoverage.mean_pure]

theorem mem_support_fresh (s1 : State97 Salt) (q : Query) (y : BitVec 256) :
    (y, cacheIt s1 q y) ∈ support ((fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)) := by
  rw [support_map]
  exact ⟨y, mem_support_uniformSample _, rfl⟩

section swap

variable (i : Nat) (x0 : BitVec 256)

/-- The early-cell swap at absolute index `i`: `early0[i] := x0`, the unread tape follows `early0` through `count`. -/
def swS (s : State97 Salt) : State97 Salt :=
  { s with early0 := s.early0.set i x0, early := (s.early0.set i x0).drop s.count }

/-- Aligned (unread tape = `early0` after `count`), not past `i`, and `i` a tape index. -/
def Gd (s : State97 Salt) : Prop := s.early = s.early0.drop s.count ∧ s.count ≤ i ∧ i < s.early0.length

theorem swS_base (s : State97 Salt) : (swS i x0 s).base = s.base := by cases s; rfl
theorem swS_walk (s : State97 Salt) : (swS i x0 s).walk = s.walk := by cases s; rfl
theorem swS_flags (s : State97 Salt) : (swS i x0 s).flags = s.flags := by cases s; rfl
theorem swS_count (s : State97 Salt) : (swS i x0 s).count = s.count := by cases s; rfl
theorem swS_early (s : State97 Salt) : (swS i x0 s).early = (s.early0.set i x0).drop s.count := by cases s; rfl

theorem swS_cacheIt (s : State97 Salt) (q : Query) (y : BitVec 256) :
    swS i x0 (cacheIt s q y) = cacheIt (swS i x0 s) q y := by cases s; rfl
theorem swS_touchIt (s : State97 Salt) (m : Message) (u : SecAdvance.Row) (a : BitVec 256) :
    swS i x0 (touchIt s m u a) = touchIt (swS i x0 s) m u a := by cases s; rfl
theorem swS_installIt (s : State97 Salt) (m : Message) (r : SecAdvance.Row) :
    swS i x0 (installIt tgt s m r) = installIt tgt (swS i x0 s) m r := by cases s; rfl
theorem swS_withBase (s : State97 Salt) (b : SecAdvance.State) :
    swS i x0 ({ s with base := b } : State97 Salt) = ({ swS i x0 s with base := b } : State97 Salt) := by
  cases s; rfl

theorem gd_cacheIt {s : State97 Salt} (h : Gd i s) (q : Query) (y : BitVec 256) : Gd i (cacheIt s q y) := by
  unfold Gd; rw [cacheIt_early, cacheIt_e0, cacheIt_count]; exact h
theorem gd_touchIt {s : State97 Salt} (h : Gd i s) (m : Message) (u : SecAdvance.Row) (a : BitVec 256) :
    Gd i (touchIt s m u a) := by
  unfold Gd; rw [touchIt_early, touchIt_e0, touchIt_count]; exact h
theorem gd_installIt {s : State97 Salt} (h : Gd i s) (m : Message) (r : SecAdvance.Row) :
    Gd i (installIt tgt s m r) := by
  unfold Gd; rw [installIt_early, installIt_e0, installIt_count]; exact h
theorem gd_withBase {s : State97 Salt} (h : Gd i s) (b : SecAdvance.State) :
    Gd i ({ s with base := b } : State97 Salt) := by
  cases s; exact h

theorem gd_ne_nil {s : State97 Salt} (h : Gd i s) : s.early ≠ [] := by
  obtain ⟨hal, hc, hlen⟩ := h
  rw [hal]
  intro hnil
  rw [List.drop_eq_nil_iff] at hnil
  omega

theorem swS_early_cons {s : State97 Salt} (hg : Gd i s) (hlt : s.count < i) (e : BitVec 256)
    (es : List (BitVec 256)) (he : s.early = e :: es) :
    (swS i x0 s).early = e :: es.set (i - s.count - 1) x0 := by
  obtain ⟨hal, -, -⟩ := hg
  rw [swS_early, List.drop_set, if_neg (by omega), ← hal, he,
    show i - s.count = (i - s.count - 1) + 1 by omega, List.set_cons_succ, Nat.add_sub_cancel]

theorem swS_early_at {s : State97 Salt} (hg : Gd i s) (hc : s.count = i) (e : BitVec 256)
    (es : List (BitVec 256)) (he : s.early = e :: es) : (swS i x0 s).early = x0 :: es := by
  obtain ⟨hal, -, -⟩ := hg
  rw [swS_early, List.drop_set, if_neg (by omega), ← hal, he, hc, Nat.sub_self, List.set_cons_zero]

theorem swS_flagIt {s : State97 Salt} (hg : Gd i s) (hlt : s.count < i) (q : Query) (m : Message) (x : Salt)
    (e : BitVec 256) (es : List (BitVec 256)) (he : s.early = e :: es) :
    swS i x0 (flagIt s q m x e es) = flagIt (swS i x0 s) q m x e (es.set (i - s.count - 1) x0) := by
  obtain ⟨hal, -, -⟩ := hg
  have hes : s.early0.drop (s.count + 1) = es := by
    rw [← List.drop_drop, ← hal, he]
    rfl
  have key : (s.early0.set i x0).drop (s.count + 1) = es.set (i - s.count - 1) x0 := by
    rw [List.drop_set, if_neg (by omega), hes, show i - (s.count + 1) = i - s.count - 1 by omega]
  cases s
  simp only [swS, flagIt, State97.mk.injEq, true_and, and_true]
  exact key

theorem gd_flagIt {s : State97 Salt} (hg : Gd i s) (hlt : s.count < i) (q : Query) (m : Message) (x : Salt)
    (e : BitVec 256) (es : List (BitVec 256)) (he : s.early = e :: es) : Gd i (flagIt s q m x e es) := by
  obtain ⟨hal, -, hlen⟩ := hg
  have hes : s.early0.drop (s.count + 1) = es := by
    rw [← List.drop_drop, ← hal, he]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [flagIt_count, flagIt_e0, ← hes]; rfl
  · rw [flagIt_count]; omega
  · rw [flagIt_e0]; exact hlen

/-- One `cellStep97`, in expectation: the swapped run equals the plain run for every functional `G` that is `1` past
index `i` and is swap-invariant on good outputs. -/
theorem cs_swap (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt)
    (hg : Gd i s1) (G : BitVec 256 × State97 Salt → ℝ≥0∞) (h1 : ∀ o : BitVec 256 × State97 Salt, i < o.2.count → G o = 1)
    (h2 : ∀ o ∈ support (cellStep97 tgt q m x ua s1), Gd i o.2 → G (o.1, swS i x0 o.2) = G o) :
    expectedValue (cellStep97 tgt q m x ua (swS i x0 s1)) G = expectedValue (cellStep97 tgt q m x ua s1) G := by
  have fresh : ∀ (P : ProbComp (BitVec 256 × State97 Salt)),
      P = (fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256) →
      cellStep97 tgt q m x ua s1 = P →
      cellStep97 tgt q m x ua (swS i x0 s1) = (fun y => (y, cacheIt (swS i x0 s1) q y)) <$> ($ᵗ BitVec 256) →
      expectedValue (cellStep97 tgt q m x ua (swS i x0 s1)) G = expectedValue (cellStep97 tgt q m x ua s1) G := by
    intro P hP hs hs'
    rw [hs', hs, hP, mean_map, mean_map]
    refine expectedValue_congr_of_support fun y _ => ?_
    rw [← swS_cacheIt]
    refine h2 (y, cacheIt s1 q y) ?_ (gd_cacheIt i hg q y)
    rw [hs, hP]
    exact mem_support_fresh s1 q y
  have pinned : ∀ y : BitVec 256, cellStep97 tgt q m x ua s1 = pure (y, cacheIt s1 q y) →
      cellStep97 tgt q m x ua (swS i x0 s1) = pure (y, cacheIt (swS i x0 s1) q y) →
      expectedValue (cellStep97 tgt q m x ua (swS i x0 s1)) G = expectedValue (cellStep97 tgt q m x ua s1) G := by
    intro y hs hs'
    rw [hs', hs, SecCoverage.mean_pure, SecCoverage.mean_pure, ← swS_cacheIt]
    refine h2 (y, cacheIt s1 q y) ?_ (gd_cacheIt i hg q y)
    rw [hs]
    exact (mem_support_pure_iff _ _).mpr rfl
  cases hw : walkIdx ua.1.1 x with
  | none => exact fresh _ rfl (cs_off q m x ua s1 hw) (cs_off q m x ua _ hw)
  | some c =>
    cases hk : SecAdvance.stop tgt ua.1 with
    | none => exact pinned _ (cs_nostop q m x ua s1 c hw hk) (cs_nostop q m x ua _ c hw hk)
    | some k =>
      rcases lt_trichotomy c.val k with hck | hck | hck
      · exact pinned _ (cs_before q m x ua s1 c k hw hk hck) (cs_before q m x ua _ c k hw hk hck)
      · cases hs : s1.base.signed m with
        | some r =>
          have hs' : (swS i x0 s1).base.signed m = some r := by rw [swS_base]; exact hs
          exact fresh _ rfl (cs_hit_signed q m x ua s1 c k hw hk hck r hs)
            (cs_hit_signed q m x ua _ c k hw hk hck r hs')
        | none =>
          have hs' : (swS i x0 s1).base.signed m = none := by rw [swS_base]; exact hs
          cases he : s1.early with
          | nil => exact absurd he (gd_ne_nil i hg)
          | cons e es =>
            rw [cs_hit_tape q m x ua s1 c k hw hk hck hs e es he, SecCoverage.mean_pure]
            rcases Nat.lt_or_ge s1.count i with hlt | hge
            · rw [cs_hit_tape q m x ua _ c k hw hk hck hs' e _ (swS_early_cons i x0 hg hlt e es he),
                SecCoverage.mean_pure, ← swS_flagIt i x0 hg hlt q m x e es he]
              refine h2 (e, flagIt s1 q m x e es) ?_ (gd_flagIt i hg hlt q m x e es he)
              rw [cs_hit_tape q m x ua s1 c k hw hk hck hs e es he]
              exact (mem_support_pure_iff _ _).mpr rfl
            · have hci : s1.count = i := le_antisymm hg.2.1 hge
              rw [cs_hit_tape q m x ua _ c k hw hk hck hs' x0 es (swS_early_at i x0 hg hci e es he),
                SecCoverage.mean_pure, h1 _ (by rw [flagIt_count, swS_count]; omega),
                h1 _ (by rw [flagIt_count]; omega)]
      · exact fresh _ rfl (cs_after q m x ua s1 c k hw hk hck) (cs_after q m x ua _ c k hw hk hck)

theorem raw97_swap (q : Query) (s : State97 Salt) (hg : Gd i s) (G : BitVec 256 × State97 Salt → ℝ≥0∞)
    (h1 : ∀ o : BitVec 256 × State97 Salt, i < o.2.count → G o = 1)
    (h2 : ∀ o ∈ support (raw97 tgt q s), Gd i o.2 → G (o.1, swS i x0 o.2) = G o) :
    expectedValue (raw97 tgt q (swS i x0 s)) G = expectedValue (raw97 tgt q s) G := by
  have hcache : (swS i x0 s).base.cache q = s.base.cache q := by rw [swS_base]
  cases hc : s.base.cache q with
  | some y =>
    rw [raw97_cached q _ y (hcache.trans hc), raw97_cached q s y hc, SecCoverage.mean_pure, SecCoverage.mean_pure]
    refine h2 (y, s) ?_ hg
    rw [raw97_cached q s y hc]
    exact (mem_support_pure_iff _ _).mpr rfl
  | none =>
    cases hq : cellOf q with
    | none =>
      rw [raw97_nocell q _ (hcache.trans hc) hq, raw97_nocell q s hc hq, mean_map, mean_map]
      refine expectedValue_congr_of_support fun y _ => ?_
      rw [← swS_cacheIt]
      refine h2 (y, cacheIt s q y) ?_ (gd_cacheIt i hg q y)
      rw [raw97_nocell q s hc hq]
      exact mem_support_fresh s q y
    | some mx =>
      obtain ⟨m, x⟩ := mx
      have hw' : (swS i x0 s).walk m = s.walk m := by rw [swS_walk]
      cases hw : s.walk m with
      | some ua =>
        rw [raw97_touched q _ m x ua (hcache.trans hc) hq (hw'.trans hw), raw97_touched q s m x ua hc hq hw]
        refine cs_swap i x0 q m x ua s hg G h1 fun o ho hgo => h2 o ?_ hgo
        rw [raw97_touched q s m x ua hc hq hw]
        exact ho
      | none =>
        rw [raw97_first q _ m x (hcache.trans hc) hq (hw'.trans hw), raw97_first q s m x hc hq hw,
          SecCoverage.mean_bind, SecCoverage.mean_bind]
        refine expectedValue_congr_of_support fun u hu => ?_
        rw [SecCoverage.mean_bind, SecCoverage.mean_bind]
        refine expectedValue_congr_of_support fun a ha => ?_
        rw [← swS_touchIt]
        refine cs_swap i x0 q m x (u, a) (touchIt s m u a) (gd_touchIt i hg m u a) G h1 fun o ho hgo => h2 o ?_ hgo
        rw [raw97_first q s m x hc hq hw, mem_support_bind_iff]
        exact ⟨u, hu, by rw [mem_support_bind_iff]; exact ⟨a, ha, ho⟩⟩

theorem ss_swap (m : Message) (t : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt) :
    signStep97 tgt m t ua (swS i x0 s1) =
      (fun z => (z.1, swS i x0 z.2.1, z.2.2)) <$> signStep97 tgt m t ua s1 := by
  have hf : (swS i x0 s1).flags m = s1.flags m := by rw [swS_flags]
  cases hk : SecAdvance.stop tgt ua.1 with
  | none =>
    rw [ss_nostop m t ua _ hk, ss_nostop m t ua s1 hk]
    simp only [map_pure, swS_installIt]
  | some k =>
    cases hfl : s1.flags m with
    | some xe =>
      rw [ss_flagged m t ua _ k hk xe (hf.trans hfl), ss_flagged m t ua s1 k hk xe hfl]
      simp only [map_pure, swS_installIt]
    | none =>
      cases t with
      | cons d ds =>
        rw [ss_tape m _ ua _ k hk (hf.trans hfl) d ds rfl, ss_tape m _ ua s1 k hk hfl d ds rfl]
        simp only [map_pure, swS_installIt]
      | nil =>
        rw [ss_pend m _ ua _ k hk (hf.trans hfl) rfl, ss_pend m _ ua s1 k hk hfl rfl]
        simp only [map_pure, swS_installIt]

theorem sign97_swap (s : State97 Salt) (m : Message) (t : List (BitVec 256)) :
    sign97 tgt (swS i x0 s) m t = (fun z => (z.1, swS i x0 z.2.1, z.2.2)) <$> sign97 tgt s m t := by
  have hs' : (swS i x0 s).base.signed m = s.base.signed m := by rw [swS_base]
  have hw' : (swS i x0 s).walk m = s.walk m := by rw [swS_walk]
  cases hs : s.base.signed m with
  | some r =>
    rw [sign97_signed _ m t r (hs'.trans hs), sign97_signed s m t r hs]
    simp only [map_pure]
  | none =>
    cases hw : s.walk m with
    | some ua =>
      rw [sign97_touched _ m t ua (hs'.trans hs) (hw'.trans hw), sign97_touched s m t ua hs hw]
      exact ss_swap i x0 m t ua s
    | none =>
      rw [sign97_first _ m t (hs'.trans hs) (hw'.trans hw), sign97_first s m t hs hw]
      simp only [map_bind]
      refine bind_congr fun u => bind_congr fun a => ?_
      rw [← swS_touchIt]
      exact ss_swap i x0 m t (u, a) (touchIt s m u a)

theorem step97_swap (q : SecAdvance.TapeSpec.Domain) (s : TapeState97) (hg : Gd i s.1)
    (G : SecAdvance.TapeSpec.Range q × TapeState97 → ℝ≥0∞)
    (h1 : ∀ y : SecAdvance.TapeSpec.Range q × TapeState97, i < y.2.1.count → G y = 1)
    (h2 : ∀ y ∈ support (step97 tgt q s), Gd i y.2.1 → G (y.1, (swS i x0 y.2.1, y.2.2)) = G y) :
    expectedValue (step97 tgt q (swS i x0 s.1, s.2)) G = expectedValue (step97 tgt q s) G := by
  rcases q with (⟨n | q⟩ | m)
  · rw [step97_coin, step97_coin, mean_map, mean_map]
    refine expectedValue_congr_of_support fun v hv => ?_
    exact h2 (v, s) (by rw [step97_coin, support_map]; exact ⟨v, hv, rfl⟩) hg
  · by_cases ht : tagOf q = 3
    · rw [step97_raw q _ ht, step97_raw q s ht, mean_map, mean_map]
      exact raw97_swap i x0 q s.1 hg (fun o => G (o.1, o.2, s.2)) (fun o ho => h1 _ ho)
        (fun o ho hgo => h2 (o.1, o.2, s.2)
          (by rw [step97_raw q s ht, support_map]; exact ⟨o, ho, rfl⟩) hgo)
    · rw [step97_hash q _ ht, step97_hash q s ht, mean_map, mean_map, swS_base]
      refine expectedValue_congr_of_support fun z hz => ?_
      rw [← swS_withBase]
      exact h2 (z.1, ({ s.1 with base := z.2 } : State97 Salt), s.2)
        (by rw [step97_hash q s ht, support_map]; exact ⟨z, hz, rfl⟩) (gd_withBase i hg z.2)
  · rw [step97_sign, step97_sign]
    change expectedValue (sign97 tgt (swS i x0 s.1) m s.2) G = expectedValue (sign97 tgt s.1 m s.2) G
    rw [sign97_swap i x0 s.1 m s.2, mean_map]
    refine expectedValue_congr_of_support fun z hz => ?_
    refine h2 z hz ?_
    rcases sign97_support s.1 m s.2 z hz with h | ⟨s1, hs1, h⟩
    · rw [h]; exact hg
    · rw [h]
      rcases hs1 with rfl | ⟨u, a, rfl⟩
      · exact gd_installIt i hg m z.1
      · exact gd_installIt i (gd_touchIt i hg m u a) m z.1

end swap

/-! ### State-only runs -/

theorem record97_state {α : Type} (h : List HMsgDecoded) (s s' : TapeState97) (q : SecAdvance.TapeSpec.Domain)
    (v : SecAdvance.TapeSpec.Range q) (z : Observed97 α) : ((record97 tgt) h s s' q v z).state = z.state := by
  unfold record97; rfl

/-- The state-only run (the coverage history does not influence the state). -/
noncomputable def sRun {α : Type} (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97) : ProbComp TapeState97 :=
  (fun z : Observed97 α => z.state) <$> (observe97 tgt) [] p s

theorem observe97_state {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97) :
    (fun z : Observed97 α => z.state) <$> (observe97 tgt) h p s = sRun (tgt := tgt) p s := by
  unfold sRun
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp only [observe97_pure, map_pure]
  | query_bind q k ih =>
    rw [observe97_query_bind, observe97_query_bind, map_bind, map_bind]
    refine bind_congr fun x => ?_
    rw [Functor.map_map, Functor.map_map]
    simp only [record97_state]
    exact ih x.1 x.2

theorem sRun_pure {α : Type} (a : α) (s : TapeState97) : sRun (tgt := tgt) (pure a) s = pure s := by
  unfold sRun
  simp only [observe97_pure, map_pure]

theorem sRun_query_bind {α : Type} (q : SecAdvance.TapeSpec.Domain)
    (k : SecAdvance.TapeSpec.Range q → OracleComp SecAdvance.TapeSpec α) (s : TapeState97) :
    sRun (tgt := tgt) ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s =
      step97 tgt q s >>= fun x => sRun (tgt := tgt) (k x.1) x.2 := by
  unfold sRun
  rw [observe97_query_bind, map_bind]
  refine bind_congr fun x => ?_
  rw [Functor.map_map]
  simp only [record97_state]

theorem step97_count_mono (q : SecAdvance.TapeSpec.Domain) (s : TapeState97)
    (y : SecAdvance.TapeSpec.Range q × TapeState97) (hy : y ∈ support (step97 tgt q s)) :
    s.1.count ≤ y.2.1.count := by
  rcases q with (⟨n | q⟩ | m)
  · rw [step97_coin, support_map] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact le_rfl
  · by_cases ht : tagOf q = 3
    · rw [step97_raw q s ht, support_map] at hy
      obtain ⟨out, hout, rfl⟩ := hy
      change s.1.count ≤ out.2.count
      rcases raw97_support q s.1 out hout with h1 | ⟨s1, hs1, h2⟩
      · rw [h1]
      · have hs1' : s1.count = s.1.count := by
          rcases hs1 with rfl | ⟨m, u, a, rfl⟩
          · rfl
          · exact touchIt_count _ _ _ _
        rcases h2 with h2 | ⟨m, x, es, h2⟩
        · rw [h2, cacheIt_count, hs1']
        · rw [h2, flagIt_count, hs1']; omega
    · rw [step97_hash q s ht, support_map] at hy
      obtain ⟨out, _, rfl⟩ := hy
      exact le_rfl
  · rw [step97_sign] at hy
    change y ∈ support (sign97 tgt s.1 m s.2) at hy
    rcases sign97_support s.1 m s.2 y hy with h1 | ⟨s1, hs1, h2⟩
    · rw [h1]
    · rw [h2, installIt_count]
      rcases hs1 with rfl | ⟨u, a, rfl⟩
      · exact le_rfl
      · rw [touchIt_count]

theorem sRun_count_mono {α : Type} (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97) (st : TapeState97)
    (h : st ∈ support (sRun (tgt := tgt) p s)) : s.1.count ≤ st.1.count := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [sRun_pure, mem_support_pure_iff] at h
    rw [h]
  | query_bind q k ih =>
    rw [sRun_query_bind, mem_support_bind_iff] at h
    obtain ⟨y, hy, h⟩ := h
    exact (step97_count_mono q s y hy).trans (ih y.1 y.2 h)

theorem sRun_past {α : Type} (i : Nat) (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (hc : i < s.1.count) : Pr[fun st => i < st.1.count | sRun (tgt := tgt) p s] = 1 := by
  rw [probEvent_eq_one_iff]
  exact ⟨by simp, fun st hst => lt_of_lt_of_le hc (sRun_count_mono p s st hst)⟩

theorem sRun_swap {α : Type} (i : Nat) (x0 : BitVec 256) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState97) (hg : Gd i s.1) :
    Pr[fun st => i < st.1.count | sRun (tgt := tgt) p (swS i x0 s.1, s.2)] =
      Pr[fun st => i < st.1.count | sRun (tgt := tgt) p s] := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [sRun_pure, sRun_pure, probEvent_pure, probEvent_pure]
    simp only [swS_count]
  | query_bind q k ih =>
    rw [sRun_query_bind, sRun_query_bind, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
    refine step97_swap i x0 q s hg (fun y => Pr[fun st => i < st.1.count | sRun (tgt := tgt) (k y.1) y.2]) ?_ ?_
    · intro y hy
      exact sRun_past i (k y.1) y.2 hy
    · intro y _ hgy
      exact ih y.1 y.2 hgy


theorem count_swap {α : Type} (h h' : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α)
    (d e : List (BitVec 256)) (i : Nat) (x : BitVec 256) (hi : i < e.length) :
    Pr[fun z => i < z.state.1.count | (observe97 tgt) h p (init97 d (e.set i x), d)] =
      Pr[fun z => i < z.state.1.count | (observe97 tgt) h' p (init97 d e, d)] := by
  have hstate : ∀ (hh : List HMsgDecoded) (s0 : TapeState97),
      Pr[fun z => i < z.state.1.count | (observe97 tgt) hh p s0] =
        Pr[fun st => i < st.1.count | sRun (tgt := tgt) p s0] := by
    intro hh s0
    rw [← observe97_state hh p s0, probEvent_map]
    rfl
  rw [hstate h, hstate h']
  have hinit : ((init97 d (e.set i x), d) : TapeState97) = (swS i x (init97 d e), d) := by
    simp only [init97, swS, List.drop_zero]
  rw [hinit]
  refine sRun_swap i x p (init97 d e, d) ⟨?_, ?_, ?_⟩
  · simp only [init97, List.drop_zero]
  · simp only [init97, Nat.zero_le]
  · simpa only [init97] using hi

/-! ### (B) helpers: `count_mean` -/

/-! ### Calls of a run under a tag-3 budget -/

theorem cmB_record97_calls {α : Type} (h : List HMsgDecoded) (s s' : TapeState97) (q : SecAdvance.TapeSpec.Domain)
    (v : SecAdvance.TapeSpec.Range q) (z : Observed97 α) :
    ((record97 tgt) h s s' q v z).calls = SecCoverage.probes q ++ z.calls := by
  unfold record97; rfl

theorem cmB_tag3_step {α : Type} (q : SecAdvance.TapeSpec.Domain)
    (k : SecAdvance.TapeSpec.Range q → OracleComp SecAdvance.TapeSpec α) (n : Nat)
    (hb : Tag3Bound ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) n) :
    ∃ n', (∀ u, Tag3Bound (k u) n') ∧
      (SecCoverage.probes q).countP (fun q => decide (tagOf q = 3)) + n' ≤ n := by
  rcases q with ((c | q') | msg)
  · simp only [Tag3Bound, construct_query_bind] at hb
    exact ⟨n, hb, by simp [SecCoverage.probes]⟩
  · by_cases t : tagOf q' = 3
    · simp only [Tag3Bound, construct_query_bind, t, if_true] at hb
      refine ⟨n - 1, hb.2, ?_⟩
      have hpos := hb.1
      simp only [SecCoverage.probes, List.countP_cons, List.countP_nil, t, decide_true, if_true]
      omega
    · simp only [Tag3Bound, construct_query_bind, t, if_false] at hb
      refine ⟨n, hb, ?_⟩
      simp only [SecCoverage.probes, List.countP_cons, List.countP_nil, t, decide_false]
      simp
  · simp only [Tag3Bound, construct_query_bind] at hb
    exact ⟨n, hb, by simp [SecCoverage.probes]⟩

theorem cmB_calls_tag3 {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) :
    ∀ (n : Nat) (s : TapeState97), Tag3Bound p n → ∀ z ∈ support ((observe97 tgt) h p s),
      z.calls.countP (fun q => decide (tagOf q = 3)) ≤ n := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n s _ z hz
    rw [observe97_pure, mem_support_pure_iff] at hz
    subst hz
    simp
  | query_bind q k ih =>
    intro n s hb z hz
    obtain ⟨n', hk, hle⟩ := cmB_tag3_step q k n hb
    rw [observe97_query_bind, mem_support_bind_iff] at hz
    obtain ⟨x, _, hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    rw [cmB_record97_calls, List.countP_append]
    have := ih x.1 n' x.2 (hk x.1) z' hz'
    omega

/-! ### Sums over messages of per-message counts -/

theorem cmB_tsum_countP_le {β ι : Type} (P : ι → β → Bool) (T : β → Bool)
    (huniq : ∀ q i j, P i q = true → P j q = true → i = j) (hT : ∀ q i, P i q = true → T q = true) (l : List β) :
    ∑' i, ((l.countP (P i) : Nat) : ℝ≥0∞) ≤ ((l.countP T : Nat) : ℝ≥0∞) := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction l with
  | nil => simp
  | cons q l ih =>
    have hsplit : ∀ i, ((((q :: l).countP (P i)) : Nat) : ℝ≥0∞) =
        ((l.countP (P i) : Nat) : ℝ≥0∞) + (if P i q = true then 1 else 0) := by
      intro i
      rw [List.countP_cons]
      push_cast
      split_ifs <;> simp
    have hT' : ((((q :: l).countP T) : Nat) : ℝ≥0∞) =
        ((l.countP T : Nat) : ℝ≥0∞) + (if T q = true then 1 else 0) := by
      rw [List.countP_cons]
      push_cast
      split_ifs <;> simp
    simp only [hsplit, hT']
    rw [ENNReal.tsum_add]
    refine add_le_add ih ?_
    by_cases hq : ∃ i0, P i0 q = true
    · obtain ⟨i0, hi0⟩ := hq
      have hfun : (fun i => (if P i q = true then (1 : ℝ≥0∞) else 0)) = fun i => if i = i0 then 1 else 0 := by
        funext i
        by_cases hi : P i q = true
        · rw [if_pos hi, if_pos (huniq q i i0 hi hi0)]
        · rw [if_neg hi, if_neg (fun h : i = i0 => hi (by rw [h]; exact hi0))]
      rw [hfun, tsum_ite_eq, if_pos (hT q i0 hi0)]
    · have hfun : (fun i => (if P i q = true then (1 : ℝ≥0∞) else 0)) = fun _ => 0 := by
        funext i
        rw [if_neg (fun h => hq ⟨i, h⟩)]
      rw [hfun, tsum_zero]
      exact zero_le

theorem cmB_mean_tsum {β ι : Type} (mx : ProbComp β) (f : ι → β → ℝ≥0∞) :
    expectedValue mx (fun z => ∑' i, f i z) = ∑' i, expectedValue mx (f i) := by
  simp only [expectedValue, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

/-! ### The walk of a uniform PRF reply -/

theorem cmB_saltOf_uniform : 𝒮[saltOf <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ Salt] :=
  BlindCore.uniform_split_low 97 159

theorem cmB_card_salt : Fintype.card Salt = 2 ^ 97 := by
  let e : BitVec 97 ≃ Fin (2 ^ 97) := ⟨BitVec.toFin, BitVec.ofFin, by intro x; rfl, by intro x; rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Generic: the uniform probability of a finset. -/
theorem cmB_unif_mem {α : Type} [Fintype α] [SampleableType α] [DecidableEq α] (T : Finset α) :
    Pr[fun a => a ∈ T | ($ᵗ α)] = (T.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  rw [probEvent_uniformSample]
  congr 2
  congr 1
  ext a
  simp

theorem cmB_walkIdx_ne (r : BitVec 256) (x : Salt) (h : walkIdx r x ≠ none) :
    saltOf r ∈ (Finset.range (2 ^ 25)).image (fun n => x - BitVec.ofNat 97 n) := by
  unfold walkIdx at h
  by_cases hex : ∃ c : SecAdvance.Counter, foldSalt (saltOf r) c.val = x
  · obtain ⟨c, hc⟩ := hex
    refine Finset.mem_image.mpr ⟨c.val, Finset.mem_range.mpr c.isLt, ?_⟩
    rw [← hc]
    unfold foldSalt
    exact BitVec.add_sub_cancel _ _
  · rw [dif_neg hex] at h
    exact absurd rfl h

theorem cmB_arith72 (k : Nat) (hk : k ≤ 2 ^ 25) :
    (k : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ 72)⁻¹ := by
  rw [cmB_card_salt, Nat.cast_pow, Nat.cast_ofNat]
  refine ENNReal.div_le_of_le_mul ?_
  have h97 : (2 : ℝ≥0∞) ^ 97 = 2 ^ 72 * 2 ^ 25 := by rw [← pow_add]
  rw [h97, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]
  exact_mod_cast hk

theorem cmB_walk_prob (x : Salt) :
    Pr[fun r : BitVec 256 => walkIdx r x ≠ none | ($ᵗ BitVec 256)] ≤ ((2 : ℝ≥0∞) ^ 72)⁻¹ := by
  classical
  set T : Finset Salt := (Finset.range (2 ^ 25)).image (fun n => x - BitVec.ofNat 97 n) with hT
  have hcard : T.card ≤ 2 ^ 25 := Finset.card_image_le.trans (Finset.card_range _).le
  calc Pr[fun r : BitVec 256 => walkIdx r x ≠ none | ($ᵗ BitVec 256)]
      ≤ Pr[fun r : BitVec 256 => saltOf r ∈ T | ($ᵗ BitVec 256)] :=
        probEvent_mono fun r _ hr => cmB_walkIdx_ne r x hr
    _ = Pr[fun s : Salt => s ∈ T | saltOf <$> ($ᵗ BitVec 256)] := by
        rw [probEvent_map]; rfl
    _ = Pr[fun s : Salt => s ∈ T | ($ᵗ Salt)] := by
        simp only [probEvent_def, cmB_saltOf_uniform]
    _ = (T.card : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := cmB_unif_mem T
    _ ≤ ((2 : ℝ≥0∞) ^ 72)⁻¹ := cmB_arith72 _ hcard

/-! ### The consistent starts carry at least half the mass -/

/-- Generic union bound with a constant per-index bound. -/
theorem cmB_union_const {β ι : Type} (mx : ProbComp β) (s : Finset ι) (P : ι → β → Prop) (c : ℝ≥0∞)
    (hc : ∀ i ∈ s, Pr[P i | mx] ≤ c) : Pr[fun z => ∃ i ∈ s, P i z | mx] ≤ (s.card : ℝ≥0∞) * c := by
  classical
  rw [← SecCoverage.mean_indicator]
  calc expectedValue mx (fun z => if ∃ i ∈ s, P i z then 1 else 0)
      ≤ expectedValue mx (fun z => ∑ i ∈ s, if P i z then 1 else 0) := by
        refine expectedValue_mono _ fun z => ?_
        split_ifs with hz
        · obtain ⟨i, hi, hp⟩ := hz
          calc (1 : ℝ≥0∞) = if P i z then 1 else 0 := by rw [if_pos hp]
            _ ≤ ∑ j ∈ s, if P j z then 1 else 0 :=
                Finset.single_le_sum (f := fun j => if P j z then (1 : ℝ≥0∞) else 0)
                  (fun _ _ => zero_le) hi
        · exact zero_le
    _ = ∑ i ∈ s, Pr[P i | mx] := by
        rw [SecCoverage.mean_sum]
        exact Finset.sum_congr rfl fun i _ => SecCoverage.mean_indicator _ _
    _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum hc
    _ = (s.card : ℝ≥0∞) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Generic: an event whose complement has mass at most `1/2` has mass at least `1/2`. -/
theorem cmB_half_le {β : Type} (mx : ProbComp β) (A : β → Prop)
    (h : Pr[fun z => ¬ A z | mx] ≤ (2 : ℝ≥0∞)⁻¹) : (2 : ℝ≥0∞)⁻¹ ≤ Pr[A | mx] := by
  classical
  have htot : Pr[A | mx] + Pr[fun z => ¬ A z | mx] = 1 := by
    rw [← SecCoverage.mean_indicator, ← SecCoverage.mean_indicator, ← expectedValue_add]
    calc expectedValue mx (fun z => (if A z then (1 : ℝ≥0∞) else 0) + (if ¬ A z then 1 else 0))
        = expectedValue mx (fun _ => (1 : ℝ≥0∞)) := by
          refine congrArg _ (funext fun z => ?_)
          by_cases hz : A z
          · rw [if_pos hz, if_neg (not_not.mpr hz), add_zero]
          · rw [if_neg hz, if_pos hz, zero_add]
      _ = 1 := SecCoverage.mean_const _ _
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hle : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ Pr[A | mx] + (2 : ℝ≥0∞)⁻¹ := by
    rw [hhalf, ← htot]
    exact add_le_add le_rfl h
  exact (ENNReal.add_le_add_iff_right (ENNReal.inv_ne_top.mpr two_ne_zero)).mp hle

theorem cmB_arith71 (k : Nat) (hk : k ≤ 2 ^ 71) : (k : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 72)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
  have hk' : (k : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 71 := by exact_mod_cast hk
  calc (k : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 72)⁻¹ ≤ (2 : ℝ≥0∞) ^ 71 * ((2 : ℝ≥0∞) ^ 72)⁻¹ := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 72 = 2 ^ 71 * 2 by rw [pow_succ],
          ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
          ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
          one_mul]

theorem cmB_cons_prob (S : Finset Salt) (hS : S.card ≤ 2 ^ 71) :
    (2 : ℝ≥0∞)⁻¹ ≤ Pr[fun r : BitVec 256 => ∀ x ∈ S, walkIdx r x = none | ($ᵗ BitVec 256)] := by
  refine cmB_half_le _ _ ?_
  calc Pr[fun r : BitVec 256 => ¬ ∀ x ∈ S, walkIdx r x = none | ($ᵗ BitVec 256)]
      ≤ Pr[fun r : BitVec 256 => ∃ x ∈ S, walkIdx r x ≠ none | ($ᵗ BitVec 256)] := by
        refine probEvent_mono fun r _ hr => ?_
        by_contra hne
        exact hr fun x hx => by
          by_contra h'
          exact hne ⟨x, hx, h'⟩
    _ ≤ (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 72)⁻¹ :=
        cmB_union_const _ S (fun x r => walkIdx r x ≠ none) _ fun x _ => cmB_walk_prob x
    _ ≤ (2 : ℝ≥0∞)⁻¹ := cmB_arith71 _ hS


/-! ### Decoding the classical discriminants -/

theorem cmA_cellOf_some {q : Query} {m : Message} {x : Salt} (h : cellOf q = some (m, x)) : cell97 m x = q := by
  unfold cellOf at h
  by_cases hex : ∃ p : Message × Salt, cell97 p.1 p.2 = q
  · rw [dif_pos hex] at h
    have hspec := Classical.choose_spec hex
    rw [Option.some.inj h] at hspec
    exact hspec
  · rw [dif_neg hex] at h
    cases h

theorem cmA_walkIdx_some {r : BitVec 256} {x : Salt} {c : SecAdvance.Counter} (h : walkIdx r x = some c) :
    x = foldSalt (saltOf r) c.val := by
  unfold walkIdx at h
  by_cases hex : ∃ c' : SecAdvance.Counter, foldSalt (saltOf r) c'.val = x
  · rw [dif_pos hex] at h
    have hspec := Classical.choose_spec hex
    rw [Option.some.inj h] at hspec
    exact hspec.symm
  · rw [dif_neg hex] at h
    cases h

/-! ### Field lemmas -/

section cmAfields

variable (s : State97 Salt)

theorem cmA_flagIt_flags (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (es : List (BitVec 256)) :
    (flagIt s q m x e es).flags = Function.update s.flags m (some (x, e)) := by cases s; rfl

theorem cmA_touchIt_flags (m : Message) (u : SecAdvance.Row) (a : BitVec 256) :
    (touchIt s m u a).flags = s.flags := by cases s; rfl

theorem cmA_touchIt_walk (m : Message) (u : SecAdvance.Row) (a : BitVec 256) :
    (touchIt s m u a).walk = Function.update s.walk m (some (u, a)) := by cases s; rfl

theorem cmA_cacheIt_cache (q : Query) (y : BitVec 256) (q' : Query) (h : s.base.cache q' ≠ none) :
    (cacheIt s q y).base.cache q' ≠ none := by
  change (s.base.cache.cacheQuery q y) q' ≠ none
  by_cases hq : q' = q
  · subst hq
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none _
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    exact h

theorem cmA_flagIt_cache_mono (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (es : List (BitVec 256))
    (q' : Query) (h : s.base.cache q' ≠ none) : (flagIt s q m x e es).base.cache q' ≠ none := by
  change (s.base.cache.cacheQuery q e) q' ≠ none
  by_cases hq : q' = q
  · subst hq
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none _
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    exact h

theorem cmA_flagIt_cache_self (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (es : List (BitVec 256)) :
    (flagIt s q m x e es).base.cache q ≠ none := by
  change (s.base.cache.cacheQuery q e) q ≠ none
  rw [QueryCache.cacheQuery_self]
  exact Option.some_ne_none _

end cmAfields

/-! ### The invariant -/

variable (tgt) in
/-- Reachable-state invariant: a flagged message is touched, its flagged salt is its honest walk cell, that cell is
cached; and the early-hit count is at most the number of flagged messages. -/
def cmA_Inv (s : State97 Salt) : Prop :=
  (∀ m x e, s.flags m = some (x, e) → ∃ u a c, s.walk m = some (u, a) ∧ walkIdx u.1 x = some c ∧
      SecAdvance.stop tgt u = some c.val ∧ s.base.cache (cell97 m x) ≠ none) ∧
  ((s.count : ℝ≥0∞) ≤ ∑' m, (if (s.flags m).isSome then (1 : ℝ≥0∞) else 0))

theorem cmA_inv_mono {s s' : State97 Salt} (hs : cmA_Inv tgt s) (hf : s'.flags = s.flags)
    (hw : ∀ m ua, s.walk m = some ua → s'.walk m = some ua)
    (hc : ∀ q, s.base.cache q ≠ none → s'.base.cache q ≠ none) (hn : s'.count = s.count) : cmA_Inv tgt s' := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨fun m x e hfe => ?_, ?_⟩
  · rw [hf] at hfe
    obtain ⟨u, a, c, hwm, hidx, hst, hca⟩ := h1 m x e hfe
    exact ⟨u, a, c, hw m (u, a) hwm, hidx, hst, hc _ hca⟩
  · rw [hn, hf]
    exact h2

theorem cmA_inv_cacheIt {s : State97 Salt} (hs : cmA_Inv tgt s) (q : Query) (y : BitVec 256) :
    cmA_Inv tgt (cacheIt s q y) :=
  cmA_inv_mono hs (cacheIt_flags s q y) (fun m ua h => by rw [cacheIt_walk]; exact h)
    (fun q' hq' => cmA_cacheIt_cache s q y q' hq') (cacheIt_count s q y)

theorem cmA_inv_touchIt {s : State97 Salt} (hs : cmA_Inv tgt s) (m : Message) (u : SecAdvance.Row)
    (a : BitVec 256) (hw : s.walk m = none) : cmA_Inv tgt (touchIt s m u a) := by
  refine cmA_inv_mono hs (cmA_touchIt_flags s m u a) (fun m' ua h => ?_)
    (fun q hq => by rw [touchIt_base]; exact hq) (touchIt_count s m u a)
  have hne : m' ≠ m := by
    rintro rfl
    rw [hw] at h
    cases h
  rw [cmA_touchIt_walk, Function.update_of_ne hne]
  exact h

theorem cmA_inv_installIt {s : State97 Salt} (hs : cmA_Inv tgt s) (m : Message) (r : SecAdvance.Row) :
    cmA_Inv tgt (installIt tgt s m r) := by
  refine cmA_inv_mono hs (installIt_flags s m r) (fun m' ua h => by rw [installIt_walk]; exact h)
    (fun q hq => ?_) (installIt_count s m r)
  rw [installIt_base, SecAdvance.install_cache]
  rcases Option.eq_none_or_eq_some (SecAdvance.programmedAnswer tgt m r q) with hp | ⟨v, hp⟩
  · rw [hp, Option.none_or]
    exact hq
  · rw [hp, Option.some_or]
    exact Option.some_ne_none _

theorem cmA_inv_hash {s : State97 Salt} (hs : cmA_Inv tgt s) (q : Query) (z : BitVec 256 × SecAdvance.State)
    (hz : z ∈ support (SecAdvance.raw q s.base)) : cmA_Inv tgt ({ s with base := z.2 } : State97 Salt) := by
  have hext := (SecAdvance.raw_extends s.base q z hz).1
  refine cmA_inv_mono hs rfl (fun m ua h => h) (fun q' hq' => ?_) rfl
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hq'
  change z.2.cache q' ≠ none
  rw [hext q' y hy]
  exact Option.some_ne_none _

/-- `∑' update g m 1 = ∑' g + 1` when `g m = 0`. -/
theorem cmA_tsum_update_one (g : Message → ℝ≥0∞) (m : Message) (hm : g m = 0) :
    (∑' m', Function.update g m 1 m') = (∑' m', g m') + 1 := by
  rw [ENNReal.tsum_eq_add_tsum_ite m, ENNReal.tsum_eq_add_tsum_ite (f := g) m, Function.update_self, hm,
    zero_add, add_comm]
  refine congrArg (fun t => t + 1) (tsum_congr fun x => ?_)
  by_cases hx : x = m
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, if_neg hx, Function.update_of_ne hx]

theorem cmA_tsum_flags (fl : Message → Option (Salt × BitVec 256)) (m : Message) (v : Salt × BitVec 256)
    (hm : fl m = none) :
    (∑' m', if ((Function.update fl m (some v)) m').isSome then (1 : ℝ≥0∞) else 0) =
      (∑' m', if (fl m').isSome then (1 : ℝ≥0∞) else 0) + 1 := by
  have hfun : (fun m' => if ((Function.update fl m (some v)) m').isSome then (1 : ℝ≥0∞) else 0) =
      Function.update (fun m' => if (fl m').isSome then (1 : ℝ≥0∞) else 0) m 1 := by
    funext m'
    by_cases hx : m' = m
    · subst hx
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
  have hz : (fun m' => if (fl m').isSome then (1 : ℝ≥0∞) else 0) m = 0 := by
    show (if (fl m).isSome then (1 : ℝ≥0∞) else 0) = 0
    rw [hm]
    rfl
  rw [hfun]
  exact cmA_tsum_update_one _ m hz

theorem cmA_inv_flagIt {s1 : State97 Salt} (hs : cmA_Inv tgt s1) (q : Query) (m : Message) (x : Salt)
    (e : BitVec 256) (es : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256) (c : SecAdvance.Counter)
    (hq : cellOf q = some (m, x)) (hw : s1.walk m = some ua) (hwc : walkIdx ua.1.1 x = some c)
    (hk : SecAdvance.stop tgt ua.1 = some c.val) (hc : s1.base.cache q = none) :
    cmA_Inv tgt (flagIt s1 q m x e es) := by
  obtain ⟨h1, h2⟩ := hs
  have hcell : cell97 m x = q := cmA_cellOf_some hq
  have hfm : s1.flags m = none := by
    rcases Option.eq_none_or_eq_some (s1.flags m) with hf | ⟨⟨x', e'⟩, hf⟩
    · exact hf
    · exfalso
      obtain ⟨u', a', c', hw', hidx', hst', hca'⟩ := h1 m x' e' hf
      rw [hw] at hw'
      have hua : ua = (u', a') := Option.some.inj hw'
      subst hua
      have hcc : c = c' := Fin.ext (Option.some.inj (hk.symm.trans hst'))
      subst hcc
      have hx : x = x' := (cmA_walkIdx_some hwc).trans (cmA_walkIdx_some hidx').symm
      subst hx
      rw [hcell] at hca'
      exact hca' hc
  refine ⟨fun m' x'' e'' hf' => ?_, ?_⟩
  · by_cases hm : m' = m
    · subst hm
      rw [cmA_flagIt_flags, Function.update_self] at hf'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf')
      refine ⟨ua.1, ua.2, c, ?_, hwc, hk, ?_⟩
      · rw [flagIt_walk]
        exact hw
      · rw [hcell]
        exact cmA_flagIt_cache_self s1 q m' x e es
    · rw [cmA_flagIt_flags, Function.update_of_ne hm] at hf'
      obtain ⟨u, a, c', hw', hidx, hst, hca⟩ := h1 m' x'' e'' hf'
      refine ⟨u, a, c', ?_, hidx, hst, cmA_flagIt_cache_mono s1 q m x e es _ hca⟩
      rw [flagIt_walk]
      exact hw'
  · rw [flagIt_count, cmA_flagIt_flags, cmA_tsum_flags _ m (x, e) hfm]
    push_cast
    exact add_le_add h2 (le_refl 1)

/-! ### Refined support of the flagged steps -/

theorem cmA_cs_support (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt)
    (out : BitVec 256 × State97 Salt) (h : out ∈ support (cellStep97 tgt q m x ua s1)) :
    out.2 = cacheIt s1 q out.1 ∨ ∃ c es, walkIdx ua.1.1 x = some c ∧ SecAdvance.stop tgt ua.1 = some c.val ∧
      s1.base.signed m = none ∧ out.2 = flagIt s1 q m x out.1 es := by
  have fresh : out ∈ support ((fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)) →
      out.2 = cacheIt s1 q out.1 := by
    intro h'
    rw [support_map] at h'
    obtain ⟨y, _, rfl⟩ := h'
    rfl
  rcases Option.eq_none_or_eq_some (walkIdx ua.1.1 x) with hw | ⟨c, hw⟩
  · exact Or.inl (fresh (cs_off q m x ua s1 hw ▸ h))
  · rcases Option.eq_none_or_eq_some (SecAdvance.stop tgt ua.1) with hk | ⟨k, hk⟩
    · rw [cs_nostop q m x ua s1 c hw hk, mem_support_pure_iff] at h
      subst h
      exact Or.inl rfl
    · rcases lt_trichotomy c.val k with hck | hck | hck
      · rw [cs_before q m x ua s1 c k hw hk hck, mem_support_pure_iff] at h
        subst h
        exact Or.inl rfl
      · have hk' : SecAdvance.stop tgt ua.1 = some c.val := by rw [hck]; exact hk
        rcases Option.eq_none_or_eq_some (s1.base.signed m) with hs | ⟨r, hs⟩
        · rcases hel : s1.early with _ | ⟨e, es⟩
          · rw [cs_hit_pend q m x ua s1 c k hw hk hck hs hel, mem_support_pure_iff] at h
            subst h
            exact Or.inr ⟨c, [], hw, hk', hs, rfl⟩
          · rw [cs_hit_tape q m x ua s1 c k hw hk hck hs e es hel, mem_support_pure_iff] at h
            subst h
            exact Or.inr ⟨c, es, hw, hk', hs, rfl⟩
        · exact Or.inl (fresh (cs_hit_signed q m x ua s1 c k hw hk hck r hs ▸ h))
      · exact Or.inl (fresh (cs_after q m x ua s1 c k hw hk hck ▸ h))

theorem cmA_raw97_support (q : Query) (s : State97 Salt) (out : BitVec 256 × State97 Salt)
    (h : out ∈ support (raw97 tgt q s)) :
    out.2 = s ∨ (s.base.cache q = none ∧
      ((out.2 = cacheIt s q out.1) ∨
       ∃ m x ua s1, cellOf q = some (m, x) ∧ s1.walk m = some ua ∧ s1.base = s.base ∧
        (s1 = s ∨ (s.walk m = none ∧ ∃ u a, s1 = touchIt s m u a)) ∧
        (out.2 = cacheIt s1 q out.1 ∨ ∃ c es, walkIdx ua.1.1 x = some c ∧
          SecAdvance.stop tgt ua.1 = some c.val ∧ out.2 = flagIt s1 q m x out.1 es))) := by
  rcases Option.eq_none_or_eq_some (s.base.cache q) with hc | ⟨y, hc⟩
  · refine Or.inr ⟨hc, ?_⟩
    rcases Option.eq_none_or_eq_some (cellOf q) with hq | ⟨⟨m, x⟩, hq⟩
    · rw [raw97_nocell q s hc hq, support_map] at h
      obtain ⟨y, _, rfl⟩ := h
      exact Or.inl rfl
    · right
      rcases Option.eq_none_or_eq_some (s.walk m) with hw | ⟨ua, hw⟩
      · rw [raw97_first q s m x hc hq hw, mem_support_bind_iff] at h
        obtain ⟨u, _, h⟩ := h
        rw [mem_support_bind_iff] at h
        obtain ⟨a, _, h⟩ := h
        have hw1 : (touchIt s m u a).walk m = some (u, a) := by
          rw [cmA_touchIt_walk, Function.update_self]
        refine ⟨m, x, (u, a), touchIt s m u a, hq, hw1, touchIt_base s m u a, Or.inr ⟨hw, u, a, rfl⟩, ?_⟩
        rcases cmA_cs_support q m x (u, a) (touchIt s m u a) out h with h1 | ⟨c, es, hwc, hk, _, h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨c, es, hwc, hk, h1⟩
      · rw [raw97_touched q s m x ua hc hq hw] at h
        refine ⟨m, x, ua, s, hq, hw, rfl, Or.inl rfl, ?_⟩
        rcases cmA_cs_support q m x ua s out h with h1 | ⟨c, es, hwc, hk, _, h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨c, es, hwc, hk, h1⟩
  · rw [raw97_cached q s y hc, mem_support_pure_iff] at h
    subst h
    exact Or.inl rfl

theorem cmA_sign97_support (s : State97 Salt) (m : Message) (t : List (BitVec 256))
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (h : out ∈ support (sign97 tgt s m t)) :
    out.2.1 = s ∨ ∃ s1 : State97 Salt, (s1 = s ∨ (s.walk m = none ∧ ∃ u a, s1 = touchIt s m u a)) ∧
      out.2.1 = installIt tgt s1 m out.1 := by
  rcases Option.eq_none_or_eq_some (s.base.signed m) with hs | ⟨r, hs⟩
  · rcases Option.eq_none_or_eq_some (s.walk m) with hw | ⟨ua, hw⟩
    · rw [sign97_first s m t hs hw, mem_support_bind_iff] at h
      obtain ⟨u, _, h⟩ := h
      rw [mem_support_bind_iff] at h
      obtain ⟨a, _, h⟩ := h
      exact Or.inr ⟨touchIt s m u a, Or.inr ⟨hw, u, a, rfl⟩, ss_support m t (u, a) (touchIt s m u a) out h⟩
    · rw [sign97_touched s m t ua hs hw] at h
      exact Or.inr ⟨s, Or.inl rfl, ss_support m t ua s out h⟩
  · rw [sign97_signed s m t r hs, mem_support_pure_iff] at h
    subst h
    exact Or.inl rfl

/-! ### One step and the whole run keep the invariant -/

theorem cmA_raw97_inv (q : Query) (s : State97 Salt) (hs : cmA_Inv tgt s) (out : BitVec 256 × State97 Salt)
    (hout : out ∈ support (raw97 tgt q s)) : cmA_Inv tgt out.2 := by
  rcases cmA_raw97_support q s out hout with h1 | ⟨hc, h2 | ⟨m, x, ua, s1, hq, hw1, hb1, hs1, h3⟩⟩
  · rw [h1]
    exact hs
  · rw [h2]
    exact cmA_inv_cacheIt hs q out.1
  · have hI1 : cmA_Inv tgt s1 := by
      rcases hs1 with rfl | ⟨hw, u, a, rfl⟩
      · exact hs
      · exact cmA_inv_touchIt hs m u a hw
    rcases h3 with h3 | ⟨c, es, hwc, hk, h3⟩
    · rw [h3]
      exact cmA_inv_cacheIt hI1 q out.1
    · rw [h3]
      exact cmA_inv_flagIt hI1 q m x out.1 es ua c hq hw1 hwc hk (by rw [hb1]; exact hc)

theorem cmA_sign97_inv (s : State97 Salt) (m : Message) (t : List (BitVec 256)) (hs : cmA_Inv tgt s)
    (out : SecAdvance.Row × State97 Salt × List (BitVec 256)) (hout : out ∈ support (sign97 tgt s m t)) :
    cmA_Inv tgt out.2.1 := by
  rcases cmA_sign97_support s m t out hout with h1 | ⟨s1, hs1, h2⟩
  · rw [h1]
    exact hs
  · rw [h2]
    have hI1 : cmA_Inv tgt s1 := by
      rcases hs1 with rfl | ⟨hw, u, a, rfl⟩
      · exact hs
      · exact cmA_inv_touchIt hs m u a hw
    exact cmA_inv_installIt hI1 m out.1

theorem cmA_step97_inv (q : SecAdvance.TapeSpec.Domain) (s : TapeState97) (hs : cmA_Inv tgt s.1)
    (y : SecAdvance.TapeSpec.Range q × TapeState97) (hy : y ∈ support (step97 tgt q s)) : cmA_Inv tgt y.2.1 := by
  rcases q with (⟨n | q⟩ | m)
  · rw [step97_coin, support_map] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact hs
  · by_cases ht : tagOf q = 3
    · rw [step97_raw q s ht, support_map] at hy
      obtain ⟨out, hout, rfl⟩ := hy
      exact cmA_raw97_inv q s.1 hs out hout
    · rw [step97_hash q s ht, support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact cmA_inv_hash hs q z hz
  · rw [step97_sign] at hy
    change y ∈ support (sign97 tgt s.1 m s.2) at hy
    exact cmA_sign97_inv s.1 m s.2 hs y hy

theorem cmA_observe97_inv {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α)
    (s : TapeState97) (hs : cmA_Inv tgt s.1) (z : Observed97 α) (hz : z ∈ support ((observe97 tgt) h p s)) :
    cmA_Inv tgt z.state.1 := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure a =>
    rw [observe97_pure, mem_support_pure_iff] at hz
    subst hz
    exact hs
  | query_bind q k ih =>
    rw [observe97_query_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    rw [record97_state]
    exact ih x.1 x.2 (cmA_step97_inv q s hs x hx) z' hz'

theorem cmA_inv_init (d e : List (BitVec 256)) : cmA_Inv tgt (init97 d e) := by
  refine ⟨fun m x e' h => ?_, ?_⟩
  · have h0 : (init97 d e).flags m = none := rfl
    rw [h0] at h
    cases h
  · show ((0 : ℕ) : ℝ≥0∞) ≤ _
    rw [Nat.cast_zero]
    exact zero_le

/-- **Count ≤ flagged messages** on every reachable final state from presampled tapes. -/
theorem cmA_count_le {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α)
    (d e : List (BitVec 256)) (z : Observed97 α) (hz : z ∈ support ((observe97 tgt) h p (init97 d e, d))) :
    (z.state.1.count : ℝ≥0∞) ≤ ∑' m : Message, (if (z.state.1.flags m).isSome then (1 : ℝ≥0∞) else 0) :=
  (cmA_observe97_inv h p (init97 d e, d) (cmA_inv_init d e) z hz).2


/-! ### The walk-start swap `cm_sR` -/

section cmSetR

variable (mm : Message)

/-- Replace the walk start (PRF reply) of message `mm` by `r` (nothing changes when `mm` is untouched). -/
def cm_sR (s : State97 Salt) (r : BitVec 256) : State97 Salt :=
  { s with walk := Function.update s.walk mm ((s.walk mm).map fun ua => ((r, ua.1.2), ua.2)) }

theorem cm_sR_base (s : State97 Salt) (r : BitVec 256) : (cm_sR mm s r).base = s.base := by cases s; rfl
theorem cm_sR_flags (s : State97 Salt) (r : BitVec 256) : (cm_sR mm s r).flags = s.flags := by cases s; rfl
theorem cm_sR_early (s : State97 Salt) (r : BitVec 256) : (cm_sR mm s r).early = s.early := by cases s; rfl
theorem cm_sR_walk_ne (s : State97 Salt) (r : BitVec 256) (m : Message) (h : m ≠ mm) :
    (cm_sR mm s r).walk m = s.walk m := by
  cases s; exact Function.update_of_ne h _ _
theorem cm_sR_walk_self (s : State97 Salt) (r : BitVec 256) :
    (cm_sR mm s r).walk mm = (s.walk mm).map fun ua => ((r, ua.1.2), ua.2) := by
  cases s; exact Function.update_self _ _ _

theorem cm_sR_cacheIt (s : State97 Salt) (r : BitVec 256) (q : Query) (y : BitVec 256) :
    cm_sR mm (cacheIt s q y) r = cacheIt (cm_sR mm s r) q y := by cases s; rfl
theorem cm_sR_flagIt (s : State97 Salt) (r : BitVec 256) (q : Query) (m : Message) (x : Salt) (e : BitVec 256)
    (es : List (BitVec 256)) : cm_sR mm (flagIt s q m x e es) r = flagIt (cm_sR mm s r) q m x e es := by
  cases s; rfl
theorem cm_sR_installIt (s : State97 Salt) (r : BitVec 256) (m : Message) (row : SecAdvance.Row) :
    cm_sR mm (installIt tgt s m row) r = installIt tgt (cm_sR mm s r) m row := by cases s; rfl
theorem cm_sR_withBase (s : State97 Salt) (r : BitVec 256) (b : SecAdvance.State) :
    cm_sR mm ({ s with base := b } : State97 Salt) r = ({ cm_sR mm s r with base := b } : State97 Salt) := by
  cases s; rfl
theorem cm_sR_touchIt (s : State97 Salt) (r : BitVec 256) (m : Message) (u : SecAdvance.Row) (a : BitVec 256)
    (h : m ≠ mm) : cm_sR mm (touchIt s m u a) r = touchIt (cm_sR mm s r) m u a := by
  cases s
  simp only [cm_sR, touchIt, State97.mk.injEq, true_and, and_true]
  rw [Function.update_of_ne (Ne.symm h), Function.update_comm h]
theorem cm_sR_touch_self (s : State97 Salt) (r r0 : BitVec 256) (ds : SecAdvance.Counter → BitVec 256)
    (a : BitVec 256) : cm_sR mm (touchIt s mm (r0, ds) a) r = touchIt s mm (r, ds) a := by
  cases s
  simp only [cm_sR, touchIt, State97.mk.injEq, true_and, and_true]
  rw [Function.update_self, Function.update_idem]
  rfl

/-! ### The swap commutes with every step that does not read the walk of `mm` -/

theorem cm_fresh_sR (s1 : State97 Salt) (r : BitVec 256) (q : Query) :
    (fun y => (y, cacheIt (cm_sR mm s1 r) q y)) <$> ($ᵗ BitVec 256) =
      (fun o : BitVec 256 × State97 Salt => (o.1, cm_sR mm o.2 r)) <$>
        ((fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)) := by
  rw [Functor.map_map]
  congr 1

theorem cm_cs_sR (r : BitVec 256) (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) :
    cellStep97 tgt q m x ua (cm_sR mm s1 r) =
      (fun o : BitVec 256 × State97 Salt => (o.1, cm_sR mm o.2 r)) <$> cellStep97 tgt q m x ua s1 := by
  cases hw : walkIdx ua.1.1 x with
  | none => rw [cs_off q m x ua _ hw, cs_off q m x ua s1 hw]; exact cm_fresh_sR mm s1 r q
  | some c =>
    cases hk : SecAdvance.stop tgt ua.1 with
    | none =>
      rw [cs_nostop q m x ua _ c hw hk, cs_nostop q m x ua s1 c hw hk]
      simp only [map_pure, cm_sR_cacheIt]
    | some k =>
      rcases lt_trichotomy c.val k with hck | hck | hck
      · rw [cs_before q m x ua _ c k hw hk hck, cs_before q m x ua s1 c k hw hk hck]
        simp only [map_pure, cm_sR_cacheIt]
      · cases hs : s1.base.signed m with
        | some rr =>
          have hs' : (cm_sR mm s1 r).base.signed m = some rr := by rw [cm_sR_base]; exact hs
          rw [cs_hit_signed q m x ua _ c k hw hk hck rr hs', cs_hit_signed q m x ua s1 c k hw hk hck rr hs]
          exact cm_fresh_sR mm s1 r q
        | none =>
          have hs' : (cm_sR mm s1 r).base.signed m = none := by rw [cm_sR_base]; exact hs
          cases he : s1.early with
          | nil =>
            have he' : (cm_sR mm s1 r).early = [] := by rw [cm_sR_early]; exact he
            rw [cs_hit_pend q m x ua _ c k hw hk hck hs' he', cs_hit_pend q m x ua s1 c k hw hk hck hs he]
            simp only [map_pure, cm_sR_flagIt]
          | cons e es =>
            have he' : (cm_sR mm s1 r).early = e :: es := by rw [cm_sR_early]; exact he
            rw [cs_hit_tape q m x ua _ c k hw hk hck hs' e es he',
              cs_hit_tape q m x ua s1 c k hw hk hck hs e es he]
            simp only [map_pure, cm_sR_flagIt]
      · rw [cs_after q m x ua _ c k hw hk hck, cs_after q m x ua s1 c k hw hk hck]
        exact cm_fresh_sR mm s1 r q

theorem cm_raw97_sR (r : BitVec 256) (q : Query) (s : State97 Salt)
    (hq : ∀ x, s.base.cache q = none → cellOf q ≠ some (mm, x)) :
    raw97 tgt q (cm_sR mm s r) = (fun o : BitVec 256 × State97 Salt => (o.1, cm_sR mm o.2 r)) <$> raw97 tgt q s := by
  have hcache : (cm_sR mm s r).base.cache q = s.base.cache q := by rw [cm_sR_base]
  cases hc : s.base.cache q with
  | some y =>
    rw [raw97_cached q _ y (hcache.trans hc), raw97_cached q s y hc]
    simp only [map_pure]
  | none =>
    cases hcell : cellOf q with
    | none =>
      rw [raw97_nocell q _ (hcache.trans hc) hcell, raw97_nocell q s hc hcell]
      exact cm_fresh_sR mm s r q
    | some mx =>
      obtain ⟨m, x⟩ := mx
      have hm : m ≠ mm := by
        rintro rfl
        exact hq x hc hcell
      have hw' : (cm_sR mm s r).walk m = s.walk m := cm_sR_walk_ne mm s r m hm
      cases hw : s.walk m with
      | some ua =>
        rw [raw97_touched q _ m x ua (hcache.trans hc) hcell (hw'.trans hw), raw97_touched q s m x ua hc hcell hw]
        exact cm_cs_sR mm r q m x ua s
      | none =>
        rw [raw97_first q _ m x (hcache.trans hc) hcell (hw'.trans hw), raw97_first q s m x hc hcell hw]
        simp only [map_bind]
        refine bind_congr fun u => bind_congr fun a => ?_
        rw [← cm_sR_touchIt mm s r m u a hm]
        exact cm_cs_sR mm r q m x (u, a) (touchIt s m u a)

theorem cm_ss_sR (r : BitVec 256) (m : Message) (t : List (BitVec 256)) (ua : SecAdvance.Row × BitVec 256)
    (s1 : State97 Salt) :
    signStep97 tgt m t ua (cm_sR mm s1 r) =
      (fun z : SecAdvance.Row × State97 Salt × List (BitVec 256) => (z.1, cm_sR mm z.2.1 r, z.2.2)) <$>
        signStep97 tgt m t ua s1 := by
  have hf : (cm_sR mm s1 r).flags m = s1.flags m := by rw [cm_sR_flags]
  cases hk : SecAdvance.stop tgt ua.1 with
  | none =>
    rw [ss_nostop m t ua _ hk, ss_nostop m t ua s1 hk]
    simp only [map_pure, cm_sR_installIt]
  | some k =>
    cases hfl : s1.flags m with
    | some xe =>
      rw [ss_flagged m t ua _ k hk xe (hf.trans hfl), ss_flagged m t ua s1 k hk xe hfl]
      simp only [map_pure, cm_sR_installIt]
    | none =>
      cases t with
      | cons d ds =>
        rw [ss_tape m _ ua _ k hk (hf.trans hfl) d ds rfl, ss_tape m _ ua s1 k hk hfl d ds rfl]
        simp only [map_pure, cm_sR_installIt]
      | nil =>
        rw [ss_pend m _ ua _ k hk (hf.trans hfl) rfl, ss_pend m _ ua s1 k hk hfl rfl]
        simp only [map_pure, cm_sR_installIt]

theorem cm_sign97_sR (r : BitVec 256) (s : State97 Salt) (m : Message) (t : List (BitVec 256)) (hm : m ≠ mm) :
    sign97 tgt (cm_sR mm s r) m t =
      (fun z : SecAdvance.Row × State97 Salt × List (BitVec 256) => (z.1, cm_sR mm z.2.1 r, z.2.2)) <$>
        sign97 tgt s m t := by
  have hs' : (cm_sR mm s r).base.signed m = s.base.signed m := by rw [cm_sR_base]
  have hw' : (cm_sR mm s r).walk m = s.walk m := cm_sR_walk_ne mm s r m hm
  cases hs : s.base.signed m with
  | some rr =>
    rw [sign97_signed _ m t rr (hs'.trans hs), sign97_signed s m t rr hs]
    simp only [map_pure]
  | none =>
    cases hw : s.walk m with
    | some ua =>
      rw [sign97_touched _ m t ua (hs'.trans hs) (hw'.trans hw), sign97_touched s m t ua hs hw]
      exact cm_ss_sR mm r m t ua s
    | none =>
      rw [sign97_first _ m t (hs'.trans hs) (hw'.trans hw), sign97_first s m t hs hw]
      simp only [map_bind]
      refine bind_congr fun u => bind_congr fun a => ?_
      rw [← cm_sR_touchIt mm s r m u a hm]
      exact cm_ss_sR mm r m t (u, a) (touchIt s m u a)

/-- **The swap commutes with every step except a fresh tag-3 query on a cell of `mm` and the signing of `mm`.** -/
theorem cm_step97_sR (r : BitVec 256) (q : SecAdvance.TapeSpec.Domain) (s : TapeState97)
    (h1 : ∀ q' : Query, q = .inl (.inr q') → tagOf q' = 3 → s.1.base.cache q' = none → ∀ x, cellOf q' ≠ some (mm, x))
    (h2 : q ≠ .inr mm) (G : SecAdvance.TapeSpec.Range q × TapeState97 → ℝ≥0∞) :
    expectedValue (step97 tgt q (cm_sR mm s.1 r, s.2)) G =
      expectedValue (step97 tgt q s) (fun y => G (y.1, (cm_sR mm y.2.1 r, y.2.2))) := by
  rcases q with (⟨n | q⟩ | m)
  · rw [step97_coin, step97_coin, mean_map, mean_map]
  · by_cases ht : tagOf q = 3
    · rw [step97_raw q _ ht, step97_raw q s ht, mean_map, mean_map,
        cm_raw97_sR mm r q s.1 (fun x hc => h1 q rfl ht hc x), mean_map]
    · rw [step97_hash q _ ht, step97_hash q s ht, mean_map, mean_map, cm_sR_base]
      refine expectedValue_congr_of_support fun z _ => ?_
      simp only [cm_sR_withBase]
  · have hm : m ≠ mm := fun h => h2 (by rw [h])
    rw [step97_sign, step97_sign]
    change expectedValue (sign97 tgt (cm_sR mm s.1 r) m s.2) G = expectedValue (sign97 tgt s.1 m s.2) _
    rw [cm_sign97_sR mm r s.1 m s.2 hm, mean_map]
    rfl

end cmSetR


/-! ### The per-message quantities -/

section cmDefs

variable (mm : Message)

/-- `mm` is flagged in the final record. -/
noncomputable def cm_H {α : Type} (z : Observed97 α) : ℝ≥0∞ := if (z.state.1.flags mm).isSome then 1 else 0

open Classical in
/-- The number of tag-3 calls on cells of `mm`. -/
noncomputable def cm_N {α : Type} (z : Observed97 α) : ℝ≥0∞ :=
  ((z.calls.countP (fun q => decide (tagOf q = 3 ∧ ∃ x, cellOf q = some (mm, x))) : ℕ) : ℝ≥0∞)

/-- The walk starts `r` that put no salt of `S` on the walk. -/
def cm_cons (S : Finset Salt) (r : BitVec 256) : Prop := ∀ x ∈ S, walkIdx r x = none

open Classical in
noncomputable def cm_ind (S : Finset Salt) (r : BitVec 256) : ℝ≥0∞ := if cm_cons S r then 1 else 0

/-- The heavy credit `min(|S|, J+1)/(J+1)`, `J = 2^71`. -/
noncomputable def cm_cr (S : Finset Salt) : ℝ≥0∞ :=
  ((min S.card (2 ^ 71 + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 71 + 1 : ℕ) : ℝ≥0∞)

theorem cm_H_le_one {α : Type} (z : Observed97 α) : cm_H mm z ≤ 1 := by
  unfold cm_H; split_ifs <;> simp

theorem cm_H_record {α : Type} (h : List HMsgDecoded) (s s' : TapeState97) (q : SecAdvance.TapeSpec.Domain)
    (v : SecAdvance.TapeSpec.Range q) (z : Observed97 α) :
    cm_H mm ((record97 tgt) h s s' q v z) = cm_H mm z := by
  unfold cm_H; rw [record97_state]

theorem cm_N_record_ge {α : Type} (h : List HMsgDecoded) (s s' : TapeState97) (q : SecAdvance.TapeSpec.Domain)
    (v : SecAdvance.TapeSpec.Range q) (z : Observed97 α) :
    cm_N mm z ≤ cm_N mm ((record97 tgt) h s s' q v z) := by
  unfold cm_N
  rw [cmB_record97_calls, List.countP_append]
  exact_mod_cast Nat.le_add_left _ _

theorem cm_N_record_hit {α : Type} (h : List HMsgDecoded) (s s' : TapeState97) (q : Query)
    (v : SecAdvance.TapeSpec.Range (.inl (.inr q))) (z : Observed97 α) (ht : tagOf q = 3) (x : Salt)
    (hx : cellOf q = some (mm, x)) :
    cm_N mm ((record97 tgt) h s s' (.inl (.inr q)) v z) = cm_N mm z + 1 := by
  classical
  unfold cm_N
  rw [cmB_record97_calls, List.countP_append]
  have h1 : (SecCoverage.probes (.inl (.inr q) : SecAdvance.TapeSpec.Domain)).countP
      (fun q => decide (tagOf q = 3 ∧ ∃ x, cellOf q = some (mm, x))) = 1 := by
    simp only [SecCoverage.probes, List.countP_cons, List.countP_nil]
    have : decide (tagOf q = 3 ∧ ∃ x, cellOf q = some (mm, x)) = true := decide_eq_true ⟨ht, x, hx⟩
    rw [this]; rfl
  rw [h1, Nat.cast_add, Nat.cast_one, add_comm]

theorem cm_ind_le_one (S : Finset Salt) (r : BitVec 256) : cm_ind S r ≤ 1 := by
  unfold cm_ind; split_ifs <;> simp

theorem cm_mean_ind (S : Finset Salt) :
    expectedValue ($ᵗ BitVec 256) (cm_ind S) = Pr[cm_cons S | ($ᵗ BitVec 256)] := by
  classical
  unfold cm_ind
  exact SecCoverage.mean_indicator _ _

theorem cm_ind_insert (S : Finset Salt) (x : Salt) (r : BitVec 256) (hw : walkIdx r x = none) :
    cm_ind (insert x S) r = cm_ind S r := by
  classical
  unfold cm_ind cm_cons
  congr 1
  apply propext
  constructor
  · intro h y hy; exact h y (Finset.mem_insert_of_mem hy)
  · intro h y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hw
    · exact h y hy

theorem cm_ind_insert_some (S : Finset Salt) (x : Salt) (r : BitVec 256) (hw : walkIdx r x ≠ none) :
    cm_ind (insert x S) r = 0 := by
  classical
  unfold cm_ind cm_cons
  rw [if_neg]
  intro h
  exact hw (h x (Finset.mem_insert_self x S))

theorem cm_cons_prob_mono (S : Finset Salt) (x : Salt) :
    Pr[cm_cons (insert x S) | ($ᵗ BitVec 256)] ≤ Pr[cm_cons S | ($ᵗ BitVec 256)] :=
  probEvent_mono fun _ _ h y hy => h y (Finset.mem_insert_of_mem hy)

theorem cm_cr_heavy (S : Finset Salt) (h : 2 ^ 71 + 1 ≤ S.card) : cm_cr S = 1 := by
  unfold cm_cr
  rw [min_eq_right h]
  have h0 : ((2 ^ 71 + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero]; exact Nat.succ_ne_zero _
  exact ENNReal.div_self h0 (ENNReal.natCast_ne_top _)

theorem cm_inv71_le : ((2 ^ 71 + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ := by
  apply ENNReal.inv_le_inv.mpr
  have h1 : ((2 : ℝ≥0∞) ^ 71) = ((2 ^ 71 : ℕ) : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [h1]
  exact Nat.cast_le.mpr (Nat.le_succ _)

theorem cm_cr_insert (S : Finset Salt) (x : Salt) (h : S.card ≤ 2 ^ 71) :
    cm_cr (insert x S) ≤ cm_cr S + ((2 : ℝ≥0∞) ^ 71)⁻¹ := by
  classical
  unfold cm_cr
  have hc : (insert x S).card ≤ S.card + 1 := Finset.card_insert_le x S
  have h1 : min (insert x S).card (2 ^ 71 + 1) ≤ min S.card (2 ^ 71 + 1) + 1 := by
    rw [min_eq_left (by omega : S.card ≤ 2 ^ 71 + 1)]
    exact (min_le_left _ _).trans hc
  calc ((min (insert x S).card (2 ^ 71 + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 71 + 1 : ℕ) : ℝ≥0∞)
      ≤ ((min S.card (2 ^ 71 + 1) + 1 : ℕ) : ℝ≥0∞) / ((2 ^ 71 + 1 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = ((min S.card (2 ^ 71 + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 71 + 1 : ℕ) : ℝ≥0∞) +
          1 / ((2 ^ 71 + 1 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div]
    _ ≤ _ := by
        gcongr
        rw [one_div]
        exact cm_inv71_le

theorem cm_cr_single (x : Salt) : cm_cr {x} ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ := by
  have h := cm_cr_insert (∅ : Finset Salt) x (by simp)
  have h0 : cm_cr (∅ : Finset Salt) = 0 := by unfold cm_cr; simp
  rw [h0, zero_add] at h
  simpa using h

/-- `2^-72 + 2^-71 ≤ 2^-70` and `2·2^-71 = 2^-70`. -/
theorem cm_two_inv71 : ((2 : ℝ≥0∞) ^ 71)⁻¹ + ((2 : ℝ≥0∞) ^ 71)⁻¹ = ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
  rw [← two_mul, pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

theorem cm_inv72 : ((2 : ℝ≥0∞) ^ 72)⁻¹ = ((2 : ℝ≥0∞) ^ 71)⁻¹ * 2⁻¹ := by
  rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]

theorem cm_arith_T (P P' cr cr' w : ℝ≥0∞) (hP' : P' ≤ P) (hP : 2⁻¹ ≤ P) (hcr : cr' ≤ cr + ((2 : ℝ≥0∞) ^ 71)⁻¹)
    (hw : w ≤ ((2 : ℝ≥0∞) ^ 72)⁻¹) : w + P' * cr' ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ * P + P * cr := by
  have h1 : w ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ * P := hw.trans (by rw [cm_inv72]; gcongr)
  have h2 : P' * cr' ≤ P * cr + ((2 : ℝ≥0∞) ^ 71)⁻¹ * P := by
    calc P' * cr' ≤ P * (cr + ((2 : ℝ≥0∞) ^ 71)⁻¹) := by gcongr
      _ = P * cr + ((2 : ℝ≥0∞) ^ 71)⁻¹ * P := by rw [mul_add, mul_comm P (((2 : ℝ≥0∞) ^ 71)⁻¹)]
  calc w + P' * cr' ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ * P + (P * cr + ((2 : ℝ≥0∞) ^ 71)⁻¹ * P) := add_le_add h1 h2
    _ = (((2 : ℝ≥0∞) ^ 71)⁻¹ + ((2 : ℝ≥0∞) ^ 71)⁻¹) * P + P * cr := by ring
    _ = ((2 : ℝ≥0∞) ^ 70)⁻¹ * P + P * cr := by rw [cm_two_inv71]

theorem cm_arith_U (w c : ℝ≥0∞) (hw : w ≤ ((2 : ℝ≥0∞) ^ 72)⁻¹) (hc : c ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹) :
    w + c ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
  have h1 : w ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ := hw.trans (by
    rw [cm_inv72]
    calc ((2 : ℝ≥0∞) ^ 71)⁻¹ * 2⁻¹ ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ * 1 := by gcongr; exact ENNReal.inv_le_one.mpr one_le_two
      _ = _ := mul_one _)
  calc w + c ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ + ((2 : ℝ≥0∞) ^ 71)⁻¹ := add_le_add h1 hc
    _ = _ := cm_two_inv71

end cmDefs

/-! ### Expectation algebra -/

theorem cm_obs_bind {α : Type} (h : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain)
    (k : SecAdvance.TapeSpec.Range q → OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (F : Observed97 α → ℝ≥0∞) :
    expectedValue ((observe97 tgt) h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s) F =
      expectedValue (step97 tgt q s) (fun x => expectedValue ((observe97 tgt) h (k x.1) x.2)
        (fun z => F ((record97 tgt) h s x.2 q x.1 z))) := by
  rw [observe97_query_bind, SecCoverage.mean_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_map]

theorem cm_mean_le_one {β : Type} (mx : ProbComp β) (f : β → ℝ≥0∞) (hf : ∀ b, f b ≤ 1) :
    expectedValue mx f ≤ 1 := by
  calc expectedValue mx f ≤ expectedValue mx (fun _ => (1 : ℝ≥0∞)) := expectedValue_mono _ hf
    _ = 1 := SecCoverage.mean_const _ _

theorem cm_mul_mean {β : Type} (mx : ProbComp β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) :
    c * expectedValue mx f = expectedValue mx (fun b => c * f b) := by
  rw [mul_comm, ← expectedValue_mul_const]
  exact congrArg _ (funext fun b => mul_comm _ _)

/-- Generic swap: an `r`-weighted bound for every outcome of `μ` gives the bound after `μ`. -/
theorem cm_swap_le {β γ : Type} (U : ProbComp γ) (μ : ProbComp β) (ind : γ → ℝ≥0∞) (F G : β → γ → ℝ≥0∞)
    (c : ℝ≥0∞) (hFG : ∀ y ∈ support μ, expectedValue U (fun r => ind r * F y r) ≤
      expectedValue U (fun r => ind r * G y r) + c) :
    expectedValue U (fun r => ind r * expectedValue μ (fun y => F y r)) ≤
      expectedValue U (fun r => ind r * expectedValue μ (fun y => G y r)) + c := by
  have e1 : ∀ H : β → γ → ℝ≥0∞, expectedValue U (fun r => ind r * expectedValue μ (fun y => H y r)) =
      expectedValue μ (fun y => expectedValue U (fun r => ind r * H y r)) := by
    intro H
    rw [← mean_comm]
    exact congrArg _ (funext fun r => cm_mul_mean μ (ind r) _)
  rw [e1 F, e1 G]
  calc expectedValue μ (fun y => expectedValue U (fun r => ind r * F y r))
      ≤ expectedValue μ (fun y => expectedValue U (fun r => ind r * G y r) + c) :=
        expectedValue_mono_of_support hFG
    _ = expectedValue μ (fun y => expectedValue U (fun r => ind r * G y r)) + c := by
        rw [expectedValue_add, SecCoverage.mean_const]

/-! ### Refined support of the flagged steps -/

section cmSupp

theorem cm_cacheIt_signed (s : State97 Salt) (q : Query) (y : BitVec 256) :
    (cacheIt s q y).base.signed = s.base.signed := by cases s; rfl
theorem cm_flagIt_signed (s : State97 Salt) (q : Query) (m : Message) (x : Salt) (e : BitVec 256)
    (es : List (BitVec 256)) : (flagIt s q m x e es).base.signed = s.base.signed := by cases s; rfl
theorem cm_flagIt_flags (s : State97 Salt) (q : Query) (m : Message) (x : Salt) (e : BitVec 256)
    (es : List (BitVec 256)) : (flagIt s q m x e es).flags = Function.update s.flags m (some (x, e)) := by
  cases s; rfl
theorem cm_touchIt_walk (s : State97 Salt) (m : Message) (u : SecAdvance.Row) (a : BitVec 256) :
    (touchIt s m u a).walk = Function.update s.walk m (some (u, a)) := by cases s; rfl
theorem cm_touchIt_flags (s : State97 Salt) (m : Message) (u : SecAdvance.Row) (a : BitVec 256) :
    (touchIt s m u a).flags = s.flags := by cases s; rfl
theorem cm_installIt_signed (s : State97 Salt) (m : Message) (row : SecAdvance.Row) :
    (installIt tgt s m row).base.signed = Function.update s.base.signed m (some row) := by
  rw [installIt_base]; rfl
theorem cm_hash_signed (q : Query) (b : SecAdvance.State) (z : BitVec 256 × SecAdvance.State)
    (hz : z ∈ support (SecAdvance.raw q b)) : z.2.signed = b.signed := by
  rw [SecAdvance.raw, support_map] at hz
  obtain ⟨w, _, rfl⟩ := hz
  rfl

theorem cm_cs_supp (q : Query) (m : Message) (x : Salt) (ua : SecAdvance.Row × BitVec 256) (s1 : State97 Salt)
    (o : BitVec 256 × State97 Salt) (h : o ∈ support (cellStep97 tgt q m x ua s1)) :
    o.2 = cacheIt s1 q o.1 ∨ (s1.base.signed m = none ∧ ∃ es, o.2 = flagIt s1 q m x o.1 es) := by
  have fresh : o ∈ support ((fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)) → o.2 = cacheIt s1 q o.1 := by
    intro h'
    rw [support_map] at h'
    obtain ⟨y, _, rfl⟩ := h'
    rfl
  cases hw : walkIdx ua.1.1 x with
  | none =>
    rw [cs_off q m x ua s1 hw] at h
    exact Or.inl (fresh h)
  | some c =>
    cases hk : SecAdvance.stop tgt ua.1 with
    | none =>
      rw [cs_nostop q m x ua s1 c hw hk, mem_support_pure_iff] at h
      subst h
      exact Or.inl rfl
    | some k =>
      rcases lt_trichotomy c.val k with hck | hck | hck
      · rw [cs_before q m x ua s1 c k hw hk hck, mem_support_pure_iff] at h
        subst h
        exact Or.inl rfl
      · cases hs : s1.base.signed m with
        | some r =>
          rw [cs_hit_signed q m x ua s1 c k hw hk hck r hs] at h
          exact Or.inl (fresh h)
        | none =>
          cases he : s1.early with
          | cons e es =>
            rw [cs_hit_tape q m x ua s1 c k hw hk hck hs e es he, mem_support_pure_iff] at h
            subst h
            exact Or.inr ⟨rfl, es, rfl⟩
          | nil =>
            rw [cs_hit_pend q m x ua s1 c k hw hk hck hs he, mem_support_pure_iff] at h
            subst h
            exact Or.inr ⟨rfl, [], rfl⟩
      · rw [cs_after q m x ua s1 c k hw hk hck] at h
        exact Or.inl (fresh h)

theorem cm_raw97_supp (q : Query) (s : State97 Salt) (o : BitVec 256 × State97 Salt)
    (h : o ∈ support (raw97 tgt q s)) :
    o.2 = s ∨ (s.base.cache q = none ∧
      ((cellOf q = none ∧ o.2 = cacheIt s q o.1) ∨
       ∃ m x, cellOf q = some (m, x) ∧ ∃ s1 : State97 Salt, (s1 = s ∨ ∃ u a, s.walk m = none ∧ s1 = touchIt s m u a) ∧
         (o.2 = cacheIt s1 q o.1 ∨ ∃ es, s1.base.signed m = none ∧ o.2 = flagIt s1 q m x o.1 es))) := by
  cases hc : s.base.cache q with
  | some y =>
    rw [raw97_cached q s y hc, mem_support_pure_iff] at h
    subst h
    exact Or.inl rfl
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    cases hq : cellOf q with
    | none =>
      rw [raw97_nocell q s hc hq, support_map] at h
      obtain ⟨y, _, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl⟩
    | some mx =>
      obtain ⟨m, x⟩ := mx
      refine Or.inr ⟨m, x, rfl, ?_⟩
      cases hw : s.walk m with
      | some ua =>
        rw [raw97_touched q s m x ua hc hq hw] at h
        rcases cm_cs_supp q m x ua s o h with h1 | ⟨hs, es, h1⟩
        · exact ⟨s, Or.inl rfl, Or.inl h1⟩
        · exact ⟨s, Or.inl rfl, Or.inr ⟨es, hs, h1⟩⟩
      | none =>
        rw [raw97_first q s m x hc hq hw, mem_support_bind_iff] at h
        obtain ⟨u, _, h⟩ := h
        rw [mem_support_bind_iff] at h
        obtain ⟨a, _, h⟩ := h
        rcases cm_cs_supp q m x (u, a) (touchIt s m u a) o h with h1 | ⟨hs, es, h1⟩
        · exact ⟨touchIt s m u a, Or.inr ⟨u, a, rfl, rfl⟩, Or.inl h1⟩
        · exact ⟨touchIt s m u a, Or.inr ⟨u, a, rfl, rfl⟩, Or.inr ⟨es, hs, h1⟩⟩

theorem cm_sign97_supp (s : State97 Salt) (m : Message) (t : List (BitVec 256))
    (o : SecAdvance.Row × State97 Salt × List (BitVec 256)) (h : o ∈ support (sign97 tgt s m t)) :
    (s.base.signed m ≠ none ∧ o.2.1 = s) ∨
      ∃ s1 : State97 Salt, (s1 = s ∨ ∃ u a, s.walk m = none ∧ s1 = touchIt s m u a) ∧
        o.2.1 = installIt tgt s1 m o.1 := by
  cases hs : s.base.signed m with
  | some r =>
    rw [sign97_signed s m t r hs, mem_support_pure_iff] at h
    subst h
    exact Or.inl ⟨by simp, rfl⟩
  | none =>
    right
    cases hw : s.walk m with
    | some ua =>
      rw [sign97_touched s m t ua hs hw] at h
      exact ⟨s, Or.inl rfl, ss_support m t ua s o h⟩
    | none =>
      rw [sign97_first s m t hs hw, mem_support_bind_iff] at h
      obtain ⟨u, _, h⟩ := h
      rw [mem_support_bind_iff] at h
      obtain ⟨a, _, h⟩ := h
      exact ⟨touchIt s m u a, Or.inr ⟨u, a, rfl, rfl⟩, ss_support m t (u, a) (touchIt s m u a) o h⟩

end cmSupp

/-! ### Signed messages are never flagged -/

section cmNoFlag

variable (mm : Message)

theorem cm_step97_noflag (q : SecAdvance.TapeSpec.Domain) (s : TapeState97)
    (y : SecAdvance.TapeSpec.Range q × TapeState97) (hy : y ∈ support (step97 tgt q s))
    (hs : s.1.base.signed mm ≠ none) (hf : s.1.flags mm = none) :
    y.2.1.base.signed mm ≠ none ∧ y.2.1.flags mm = none := by
  rcases q with (⟨n | q⟩ | m)
  · rw [step97_coin, support_map] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact ⟨hs, hf⟩
  · by_cases ht : tagOf q = 3
    · rw [step97_raw q s ht, support_map] at hy
      obtain ⟨o, ho, rfl⟩ := hy
      change o.2.base.signed mm ≠ none ∧ o.2.flags mm = none
      rcases cm_raw97_supp q s.1 o ho with h1 | ⟨_, ⟨_, h1⟩ | ⟨m, x, _, s1, hs1, h2⟩⟩
      · rw [h1]; exact ⟨hs, hf⟩
      · rw [h1, cm_cacheIt_signed, cacheIt_flags]; exact ⟨hs, hf⟩
      · have hb : s1.base = s.1.base ∧ s1.flags = s.1.flags := by
          rcases hs1 with rfl | ⟨u, a, _, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨touchIt_base _ _ _ _, cm_touchIt_flags _ _ _ _⟩
        rcases h2 with h2 | ⟨es, hsm, h2⟩
        · rw [h2, cm_cacheIt_signed, cacheIt_flags, hb.1, hb.2]; exact ⟨hs, hf⟩
        · have hm : m ≠ mm := by
            rintro rfl
            rw [hb.1] at hsm
            exact hs hsm
          rw [h2, cm_flagIt_signed, cm_flagIt_flags, Function.update_of_ne (Ne.symm hm), hb.1, hb.2]
          exact ⟨hs, hf⟩
    · rw [step97_hash q s ht, support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      change z.2.signed mm ≠ none ∧ s.1.flags mm = none
      rw [cm_hash_signed q s.1.base z hz]
      exact ⟨hs, hf⟩
  · rw [step97_sign] at hy
    change y ∈ support (sign97 tgt s.1 m s.2) at hy
    rcases cm_sign97_supp s.1 m s.2 y hy with ⟨_, h1⟩ | ⟨s1, hs1, h2⟩
    · rw [h1]; exact ⟨hs, hf⟩
    · have hb : s1.base = s.1.base ∧ s1.flags = s.1.flags := by
        rcases hs1 with rfl | ⟨u, a, _, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨touchIt_base _ _ _ _, cm_touchIt_flags _ _ _ _⟩
      rw [h2, cm_installIt_signed, installIt_flags, hb.1, hb.2]
      refine ⟨?_, hf⟩
      by_cases hm : mm = m
      · subst hm; rw [Function.update_self]; simp
      · rw [Function.update_of_ne hm]; exact hs

theorem cm_noflag {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) :
    ∀ s : TapeState97, s.1.base.signed mm ≠ none → s.1.flags mm = none →
      ∀ z ∈ support ((observe97 tgt) h p s), z.state.1.flags mm = none := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro s _ hf z hz
    rw [observe97_pure, mem_support_pure_iff] at hz
    subst hz
    exact hf
  | query_bind q k ih =>
    intro s hs hf z hz
    rw [observe97_query_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨h1, h2⟩ := cm_step97_noflag mm q s x hx hs hf
    rw [record97_state]
    exact ih x.1 x.2 h1 h2 z' hz'

theorem cm_noflag_mean {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (hs : s.1.base.signed mm ≠ none) (hf : s.1.flags mm = none) :
    expectedValue ((observe97 tgt) h p s) (cm_H mm) = 0 := by
  rw [expectedValue_congr_of_support (h := fun _ => (0 : ℝ≥0∞)) (fun z hz => by
      unfold cm_H
      rw [cm_noflag mm h p s hs hf z hz]
      rfl)]
  exact SecCoverage.mean_const _ _

end cmNoFlag

/-! ### Mode 2: touched, unsigned, unexposed (the weighted claim over walk starts) -/

section cmClaimT

variable (mm : Message)

/-- The unexposed claim for `mm` at `(p, s)` with excluded salts `S`: weighted by the walk starts `r` that keep `S` off
the walk, the flag probability is at most the expected charge plus the heavy credit. -/
def cm_CT (tgt : Nat → Nat) (h : List HMsgDecoded) {α : Type} (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (S : Finset Salt) : Prop :=
  expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r *
      expectedValue ((observe97 tgt) h p (cm_sR mm s.1 r, s.2)) (cm_H mm)) ≤
    expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r *
      expectedValue ((observe97 tgt) h p (cm_sR mm s.1 r, s.2)) (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N mm z)) +
      Pr[cm_cons S | ($ᵗ BitVec 256)] * cm_cr S

theorem cm_T_pure {α : Type} (h : List HMsgDecoded) (x : α) (s : TapeState97) (S : Finset Salt)
    (hf : s.1.flags mm = none) : cm_CT mm tgt h (pure x : OracleComp SecAdvance.TapeSpec α) s S := by
  unfold cm_CT
  have e : (fun r => cm_ind S r * expectedValue ((observe97 tgt) h (pure x : OracleComp SecAdvance.TapeSpec α)
      (cm_sR mm s.1 r, s.2)) (cm_H mm)) = fun _ => 0 := by
    funext r
    rw [observe97_pure, SecCoverage.mean_pure]
    have h0 : cm_H mm (⟨x, (cm_sR mm s.1 r, s.2), [], false⟩ : Observed97 α) = 0 := by
      unfold cm_H
      rw [if_neg]
      change ¬ ((cm_sR mm s.1 r).flags mm).isSome = true
      rw [cm_sR_flags, hf]
      simp
    rw [h0, mul_zero]
  rw [e, SecCoverage.mean_const]
  exact zero_le

theorem cm_T_heavy {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (S : Finset Salt) (hJ : 2 ^ 71 + 1 ≤ S.card) : cm_CT mm tgt h p s S := by
  unfold cm_CT
  rw [cm_cr_heavy S hJ, mul_one]
  calc expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r *
        expectedValue ((observe97 tgt) h p (cm_sR mm s.1 r, s.2)) (cm_H mm))
      ≤ expectedValue ($ᵗ BitVec 256) (cm_ind S) := by
        refine expectedValue_mono _ fun r => ?_
        calc cm_ind S r * expectedValue ((observe97 tgt) h p (cm_sR mm s.1 r, s.2)) (cm_H mm)
            ≤ cm_ind S r * 1 := by
              gcongr
              exact cm_mean_le_one _ _ (cm_H_le_one mm)
          _ = cm_ind S r := mul_one _
    _ = Pr[cm_cons S | ($ᵗ BitVec 256)] := cm_mean_ind S
    _ ≤ _ := le_add_self

/-- The fields of `mm` survive every step that is neither a fresh tag-3 cell of `mm` nor the signing of `mm`. -/
theorem cm_inert_fields (q : SecAdvance.TapeSpec.Domain) (s : TapeState97)
    (y : SecAdvance.TapeSpec.Range q × TapeState97) (hy : y ∈ support (step97 tgt q s))
    (h1 : ∀ q' : Query, q = .inl (.inr q') → tagOf q' = 3 → s.1.base.cache q' = none → ∀ x, cellOf q' ≠ some (mm, x))
    (h2 : q ≠ .inr mm) :
    y.2.1.walk mm = s.1.walk mm ∧ y.2.1.base.signed mm = s.1.base.signed mm ∧ y.2.1.flags mm = s.1.flags mm := by
  rcases q with (⟨n | q⟩ | m)
  · rw [step97_coin, support_map] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact ⟨rfl, rfl, rfl⟩
  · by_cases ht : tagOf q = 3
    · rw [step97_raw q s ht, support_map] at hy
      obtain ⟨o, ho, rfl⟩ := hy
      change o.2.walk mm = s.1.walk mm ∧ o.2.base.signed mm = s.1.base.signed mm ∧ o.2.flags mm = s.1.flags mm
      rcases cm_raw97_supp q s.1 o ho with h0 | ⟨hc, ⟨_, h0⟩ | ⟨m, x, hcell, s1, hs1, h3⟩⟩
      · rw [h0]; exact ⟨rfl, rfl, rfl⟩
      · rw [h0, cacheIt_walk, cm_cacheIt_signed, cacheIt_flags]; exact ⟨rfl, rfl, rfl⟩
      · have hm : m ≠ mm := by
          rintro rfl
          exact h1 q rfl ht hc x hcell
        have hb : s1.walk mm = s.1.walk mm ∧ s1.base = s.1.base ∧ s1.flags = s.1.flags := by
          rcases hs1 with rfl | ⟨u, a, _, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩
          · exact ⟨by rw [cm_touchIt_walk, Function.update_of_ne (Ne.symm hm)], touchIt_base _ _ _ _,
              cm_touchIt_flags _ _ _ _⟩
        rcases h3 with h3 | ⟨es, _, h3⟩
        · rw [h3, cacheIt_walk, cm_cacheIt_signed, cacheIt_flags, hb.1, hb.2.1, hb.2.2]; exact ⟨rfl, rfl, rfl⟩
        · rw [h3, flagIt_walk, cm_flagIt_signed, cm_flagIt_flags, Function.update_of_ne (Ne.symm hm), hb.1, hb.2.1,
            hb.2.2]
          exact ⟨rfl, rfl, rfl⟩
    · rw [step97_hash q s ht, support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      change s.1.walk mm = s.1.walk mm ∧ z.2.signed mm = s.1.base.signed mm ∧ s.1.flags mm = s.1.flags mm
      rw [cm_hash_signed q s.1.base z hz]
      exact ⟨rfl, rfl, rfl⟩
  · have hm : m ≠ mm := fun h => h2 (by rw [h])
    rw [step97_sign] at hy
    change y ∈ support (sign97 tgt s.1 m s.2) at hy
    rcases cm_sign97_supp s.1 m s.2 y hy with ⟨_, h0⟩ | ⟨s1, hs1, h3⟩
    · rw [h0]; exact ⟨rfl, rfl, rfl⟩
    · have hb : s1.walk mm = s.1.walk mm ∧ s1.base = s.1.base ∧ s1.flags = s.1.flags := by
        rcases hs1 with rfl | ⟨u, a, _, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨by rw [cm_touchIt_walk, Function.update_of_ne (Ne.symm hm)], touchIt_base _ _ _ _,
            cm_touchIt_flags _ _ _ _⟩
      rw [h3, installIt_walk, cm_installIt_signed, installIt_flags, Function.update_of_ne (Ne.symm hm), hb.1, hb.2.1,
        hb.2.2]
      exact ⟨rfl, rfl, rfl⟩

theorem cm_T_inert {α : Type} (h : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain)
    (k : SecAdvance.TapeSpec.Range q → OracleComp SecAdvance.TapeSpec α) (s : TapeState97) (S : Finset Salt)
    (h1 : ∀ q' : Query, q = .inl (.inr q') → tagOf q' = 3 → s.1.base.cache q' = none → ∀ x, cellOf q' ≠ some (mm, x))
    (h2 : q ≠ .inr mm)
    (ih : ∀ y ∈ support (step97 tgt q s), cm_CT mm tgt h (k y.1) y.2 S) :
    cm_CT mm tgt h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s S := by
  unfold cm_CT
  have eL : ∀ r, expectedValue ((observe97 tgt) h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k)
      (cm_sR mm s.1 r, s.2)) (cm_H mm) = expectedValue (step97 tgt q s) (fun y =>
        expectedValue ((observe97 tgt) h (k y.1) (cm_sR mm y.2.1 r, y.2.2)) (cm_H mm)) := by
    intro r
    rw [cm_obs_bind]
    simp only [cm_H_record]
    exact cm_step97_sR mm r q s h1 h2 (fun x => expectedValue ((observe97 tgt) h (k x.1) x.2) (cm_H mm))
  have eR : ∀ r, expectedValue (step97 tgt q s) (fun y =>
        expectedValue ((observe97 tgt) h (k y.1) (cm_sR mm y.2.1 r, y.2.2))
          (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N mm z)) ≤
      expectedValue ((observe97 tgt) h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k)
        (cm_sR mm s.1 r, s.2)) (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N mm z) := by
    intro r
    rw [cm_obs_bind, cm_step97_sR mm r q s h1 h2]
    refine expectedValue_mono _ fun y => expectedValue_mono _ fun z => ?_
    exact mul_le_mul' le_rfl (cm_N_record_ge mm h _ _ q _ z)
  rw [show (fun r => cm_ind S r * expectedValue ((observe97 tgt) h
      ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) (cm_sR mm s.1 r, s.2)) (cm_H mm)) =
      (fun r => cm_ind S r * expectedValue (step97 tgt q s) (fun y =>
        expectedValue ((observe97 tgt) h (k y.1) (cm_sR mm y.2.1 r, y.2.2)) (cm_H mm))) from
      funext fun r => by rw [eL r]]
  calc _ ≤ expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r * expectedValue (step97 tgt q s) (fun y =>
          expectedValue ((observe97 tgt) h (k y.1) (cm_sR mm y.2.1 r, y.2.2))
            (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N mm z))) + Pr[cm_cons S | ($ᵗ BitVec 256)] * cm_cr S :=
        cm_swap_le _ _ _ _ _ _ (fun y hy => ih y hy)
    _ ≤ _ := by
        gcongr with r
        exact eR r

theorem cm_mean_add_const {β : Type} (mx : ProbComp β) (f : β → ℝ≥0∞) (c : ℝ≥0∞) :
    expectedValue mx (fun z => f z + c) = expectedValue mx f + c := by
  rw [expectedValue_add, SecCoverage.mean_const]

/-- One fresh cell of `mm`, for a walk start `r` that keeps the cell off its walk: a fresh uniform answer. -/
theorem cm_fresh_step_eq (q : Query) (x : Salt) (s : TapeState97) (r r0 : BitVec 256)
    (ds : SecAdvance.Counter → BitVec 256) (a : BitVec 256) (hw : s.1.walk mm = some ((r0, ds), a))
    (ht : tagOf q = 3) (hc : s.1.base.cache q = none) (hq : cellOf q = some (mm, x)) (hwr : walkIdx r x = none)
    (G : SecAdvance.TapeSpec.Range (.inl (.inr q)) × TapeState97 → ℝ≥0∞) :
    expectedValue (step97 tgt (.inl (.inr q)) (cm_sR mm s.1 r, s.2)) G =
      expectedValue ($ᵗ BitVec 256) (fun y => G (y, (cm_sR mm (cacheIt s.1 q y) r, s.2))) := by
  have hc' : (cm_sR mm s.1 r).base.cache q = none := by rw [cm_sR_base]; exact hc
  have hw' : (cm_sR mm s.1 r).walk mm = some ((r, ds), a) := by rw [cm_sR_walk_self, hw]; rfl
  rw [step97_raw q _ ht]
  change expectedValue ((fun z => (z.1, z.2, s.2)) <$> raw97 tgt q (cm_sR mm s.1 r)) G = _
  rw [raw97_touched q _ mm x ((r, ds), a) hc' hq hw', cs_off q mm x ((r, ds), a) _ hwr, mean_map, mean_map]
  refine congrArg _ (funext fun y => ?_)
  rw [cm_sR_cacheIt]

/-- **The fresh step** (unexposed mode): a fresh tag-3 cell of the touched unsigned `mm`. -/
theorem cm_T_fresh {α : Type} (h : List HMsgDecoded) (q : Query) (x : Salt)
    (k : SecAdvance.TapeSpec.Range (.inl (.inr q)) → OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (S : Finset Salt) (r0 : BitVec 256) (ds : SecAdvance.Counter → BitVec 256) (a : BitVec 256)
    (hw : s.1.walk mm = some ((r0, ds), a)) (ht : tagOf q = 3) (hc : s.1.base.cache q = none)
    (hq : cellOf q = some (mm, x)) (hS : S.card ≤ 2 ^ 71)
    (ih : ∀ y, cm_CT mm tgt h (k y) (cacheIt s.1 q y, s.2) (insert x S)) :
    cm_CT mm tgt h ((SecAdvance.TapeSpec.query (.inl (.inr q)) : OracleComp SecAdvance.TapeSpec _) >>= k) s S := by
  classical
  unfold cm_CT
  let β : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 70)⁻¹
  let L : BitVec 256 → ℝ≥0∞ := fun r => expectedValue ((observe97 tgt) h
    ((SecAdvance.TapeSpec.query (.inl (.inr q)) : OracleComp SecAdvance.TapeSpec _) >>= k) (cm_sR mm s.1 r, s.2))
      (cm_H mm)
  let R : BitVec 256 → ℝ≥0∞ := fun r => expectedValue ((observe97 tgt) h
    ((SecAdvance.TapeSpec.query (.inl (.inr q)) : OracleComp SecAdvance.TapeSpec _) >>= k) (cm_sR mm s.1 r, s.2))
      (fun z => β * cm_N mm z)
  let Lnl : BitVec 256 → ℝ≥0∞ := fun r => expectedValue ($ᵗ BitVec 256) (fun y =>
    expectedValue ((observe97 tgt) h (k y) (cm_sR mm (cacheIt s.1 q y) r, s.2)) (cm_H mm))
  let Rnl : BitVec 256 → ℝ≥0∞ := fun r => expectedValue ($ᵗ BitVec 256) (fun y =>
    expectedValue ((observe97 tgt) h (k y) (cm_sR mm (cacheIt s.1 q y) r, s.2)) (fun z => β * cm_N mm z))
  let w : BitVec 256 → ℝ≥0∞ := fun r => if walkIdx r x = none then 0 else 1
  have F1 : ∀ r, cm_ind S r * L r ≤ cm_ind (insert x S) r * Lnl r + w r := by
    intro r
    by_cases hwr : walkIdx r x = none
    · have hL : L r = Lnl r := by
        dsimp only [L, Lnl]
        rw [cm_obs_bind, cm_fresh_step_eq mm q x s r r0 ds a hw ht hc hq hwr]
        simp only [cm_H_record]
      have hw0 : w r = 0 := if_pos hwr
      rw [hL, cm_ind_insert S x r hwr, hw0, add_zero]
    · have hw1 : w r = 1 := if_neg hwr
      rw [hw1]
      calc cm_ind S r * L r ≤ 1 * 1 := mul_le_mul' (cm_ind_le_one S r) (cm_mean_le_one _ _ (cm_H_le_one mm))
        _ = 1 := one_mul 1
        _ ≤ cm_ind (insert x S) r * Lnl r + 1 := le_add_self
  have hR : ∀ r, β ≤ R r := by
    intro r
    dsimp only [R]
    rw [cm_obs_bind]
    refine le_trans (le_of_eq (SecCoverage.mean_const (step97 tgt (.inl (.inr q)) (cm_sR mm s.1 r, s.2)) β).symm)
      (expectedValue_mono _ fun y => ?_)
    refine le_trans (le_of_eq (SecCoverage.mean_const ((observe97 tgt) h (k y.1) y.2) β).symm)
      (expectedValue_mono _ fun z => ?_)
    rw [cm_N_record_hit mm h _ _ q _ z ht x hq]
    calc β = β * 1 := (mul_one β).symm
      _ ≤ β * (cm_N mm z + 1) := mul_le_mul' le_rfl le_add_self
  have F2 : ∀ r, cm_ind S r * β + cm_ind (insert x S) r * Rnl r ≤ cm_ind S r * R r := by
    intro r
    by_cases hwr : walkIdx r x = none
    · have hRr : R r = Rnl r + β := by
        dsimp only [R, Rnl]
        rw [cm_obs_bind, cm_fresh_step_eq mm q x s r r0 ds a hw ht hc hq hwr]
        simp only [cm_N_record_hit mm h _ _ q _ _ ht x hq, mul_add, mul_one, cm_mean_add_const]
      rw [hRr, cm_ind_insert S x r hwr]
      exact le_of_eq (by ring)
    · rw [cm_ind_insert_some S x r hwr, zero_mul, add_zero]
      exact mul_le_mul' le_rfl (hR r)
  have F3 : expectedValue ($ᵗ BitVec 256) w ≤ ((2 : ℝ≥0∞) ^ 72)⁻¹ := by
    have e : expectedValue ($ᵗ BitVec 256) w = Pr[fun r : BitVec 256 => walkIdx r x ≠ none | ($ᵗ BitVec 256)] := by
      rw [← SecCoverage.mean_indicator]
      refine congrArg _ (funext fun r => ?_)
      show (if walkIdx r x = none then (0 : ℝ≥0∞) else 1) = if walkIdx r x ≠ none then 1 else 0
      by_cases hwr : walkIdx r x = none
      · rw [if_pos hwr, if_neg (fun h' => h' hwr)]
      · rw [if_neg hwr, if_pos hwr]
    rw [e]
    exact cmB_walk_prob x
  have F4 : expectedValue ($ᵗ BitVec 256) (fun r => cm_ind (insert x S) r * Lnl r) ≤
      expectedValue ($ᵗ BitVec 256) (fun r => cm_ind (insert x S) r * Rnl r) +
        Pr[cm_cons (insert x S) | ($ᵗ BitVec 256)] * cm_cr (insert x S) :=
    cm_swap_le ($ᵗ BitVec 256) ($ᵗ BitVec 256) (cm_ind (insert x S))
      (fun y r => expectedValue ((observe97 tgt) h (k y) (cm_sR mm (cacheIt s.1 q y) r, s.2)) (cm_H mm))
      (fun y r => expectedValue ((observe97 tgt) h (k y) (cm_sR mm (cacheIt s.1 q y) r, s.2))
        (fun z => β * cm_N mm z)) _ (fun y _ => ih y)
  have key := cm_arith_T (Pr[cm_cons S | ($ᵗ BitVec 256)]) (Pr[cm_cons (insert x S) | ($ᵗ BitVec 256)])
    (cm_cr S) (cm_cr (insert x S)) (expectedValue ($ᵗ BitVec 256) w) (cm_cons_prob_mono S x) (cmB_cons_prob S hS)
    (cm_cr_insert S x hS) F3
  have Eb : expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r * β) = Pr[cm_cons S | ($ᵗ BitVec 256)] * β := by
    rw [expectedValue_mul_const, cm_mean_ind]
  calc expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r * L r)
      ≤ expectedValue ($ᵗ BitVec 256) (fun r => cm_ind (insert x S) r * Lnl r + w r) := expectedValue_mono _ F1
    _ = expectedValue ($ᵗ BitVec 256) (fun r => cm_ind (insert x S) r * Lnl r) + expectedValue ($ᵗ BitVec 256) w :=
        expectedValue_add _ _ _
    _ ≤ (expectedValue ($ᵗ BitVec 256) (fun r => cm_ind (insert x S) r * Rnl r) +
          Pr[cm_cons (insert x S) | ($ᵗ BitVec 256)] * cm_cr (insert x S)) + expectedValue ($ᵗ BitVec 256) w :=
        add_le_add F4 le_rfl
    _ = expectedValue ($ᵗ BitVec 256) (fun r => cm_ind (insert x S) r * Rnl r) +
          (expectedValue ($ᵗ BitVec 256) w + Pr[cm_cons (insert x S) | ($ᵗ BitVec 256)] * cm_cr (insert x S)) := by
        ring
    _ ≤ expectedValue ($ᵗ BitVec 256) (fun r => cm_ind (insert x S) r * Rnl r) +
          (β * Pr[cm_cons S | ($ᵗ BitVec 256)] + Pr[cm_cons S | ($ᵗ BitVec 256)] * cm_cr S) :=
        add_le_add le_rfl key
    _ = expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r * β + cm_ind (insert x S) r * Rnl r) +
          Pr[cm_cons S | ($ᵗ BitVec 256)] * cm_cr S := by
        rw [expectedValue_add, Eb]
        ring
    _ ≤ expectedValue ($ᵗ BitVec 256) (fun r => cm_ind S r * R r) + Pr[cm_cons S | ($ᵗ BitVec 256)] * cm_cr S :=
        add_le_add (expectedValue_mono _ F2) le_rfl

/-- **Signing `mm`** (unexposed mode): `mm` is then signed and unflagged, so it is never flagged. -/
theorem cm_T_signmm {α : Type} (h : List HMsgDecoded)
    (k : SecAdvance.TapeSpec.Range (.inr mm) → OracleComp SecAdvance.TapeSpec α) (s : TapeState97) (S : Finset Salt)
    (hs : s.1.base.signed mm = none) (hf : s.1.flags mm = none) :
    cm_CT mm tgt h ((SecAdvance.TapeSpec.query (.inr mm) : OracleComp SecAdvance.TapeSpec _) >>= k) s S := by
  unfold cm_CT
  have e : (fun r => cm_ind S r * expectedValue ((observe97 tgt) h
      ((SecAdvance.TapeSpec.query (.inr mm) : OracleComp SecAdvance.TapeSpec _) >>= k) (cm_sR mm s.1 r, s.2))
        (cm_H mm)) = fun _ => 0 := by
    funext r
    rw [cm_obs_bind]
    simp only [cm_H_record]
    have h0 : expectedValue (step97 tgt (.inr mm) (cm_sR mm s.1 r, s.2))
        (fun y => expectedValue ((observe97 tgt) h (k y.1) y.2) (cm_H mm)) = 0 := by
      rw [expectedValue_congr_of_support (h := fun _ => (0 : ℝ≥0∞)) (fun y hy => ?_)]
      · exact SecCoverage.mean_const _ _
      rw [step97_sign] at hy
      change y ∈ support (sign97 tgt (cm_sR mm s.1 r) mm s.2) at hy
      rcases cm_sign97_supp (cm_sR mm s.1 r) mm s.2 y hy with ⟨hsg, _⟩ | ⟨s1, hs1, h3⟩
      · exact absurd (by rw [cm_sR_base]; exact hs) hsg
      · have hb : s1.flags = (cm_sR mm s.1 r).flags := by
          rcases hs1 with rfl | ⟨u, a, _, rfl⟩
          · rfl
          · exact cm_touchIt_flags _ _ _ _
        refine cm_noflag_mean mm h (k y.1) y.2 ?_ ?_
        · rw [h3, cm_installIt_signed, Function.update_self]; simp
        · rw [h3, installIt_flags, hb, cm_sR_flags]; exact hf
    rw [h0, mul_zero]
  rw [e, SecCoverage.mean_const]
  exact zero_le

/-- **Mode 2 (unexposed)**, by induction on the program. -/
theorem cm_claimT {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) :
    ∀ (s : TapeState97) (S : Finset Salt), (s.1.walk mm).isSome = true → s.1.base.signed mm = none →
      s.1.flags mm = none → cm_CT mm tgt h p s S := by
  induction p using OracleComp.inductionOn with
  | pure a => intro s S _ _ hf; exact cm_T_pure mm h a s S hf
  | query_bind q k ih =>
    intro s S hw hs hf
    by_cases hJ : 2 ^ 71 + 1 ≤ S.card
    · exact cm_T_heavy mm h _ s S hJ
    have hS : S.card ≤ 2 ^ 71 := by omega
    have inert : (∀ q' : Query, q = .inl (.inr q') → tagOf q' = 3 → s.1.base.cache q' = none →
        ∀ x, cellOf q' ≠ some (mm, x)) → q ≠ .inr mm →
        cm_CT mm tgt h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s S :=
      fun h1 h2 => cm_T_inert mm h q k s S h1 h2 (fun y hy => by
        obtain ⟨hw', hs', hf'⟩ := cm_inert_fields mm q s y hy h1 h2
        exact ih y.1 y.2 S (hw'.symm ▸ hw) (hs'.symm ▸ hs) (hf'.symm ▸ hf))
    rcases q with (⟨n | q'⟩ | m)
    · exact inert (fun q' hq => by cases hq) (by intro h'; cases h')
    · by_cases ht : tagOf q' = 3
      · by_cases hc : s.1.base.cache q' = none
        · cases hcell : cellOf q' with
          | none =>
            exact inert (fun q'' hq _ _ x => by
              cases hq
              rw [hcell]
              exact fun h' => by cases h') (by intro h'; cases h')
          | some mx =>
            obtain ⟨m, x⟩ := mx
            by_cases hm : m = mm
            · subst hm
              obtain ⟨⟨⟨r0, ds⟩, a⟩, hua⟩ := Option.isSome_iff_exists.mp hw
              exact cm_T_fresh m h q' x k s S r0 ds a hua ht hc hcell hS (fun y =>
                ih y (cacheIt s.1 q' y, s.2) (insert x S)
                  (by change ((cacheIt s.1 q' y).walk m).isSome = true; rw [cacheIt_walk]; exact hw)
                  (by change (cacheIt s.1 q' y).base.signed m = none; rw [cm_cacheIt_signed]; exact hs)
                  (by change (cacheIt s.1 q' y).flags m = none; rw [cacheIt_flags]; exact hf))
            · exact inert (fun q'' hq _ _ x' => by
                cases hq
                rw [hcell]
                intro h'
                exact hm (Prod.mk.inj (Option.some.inj h')).1) (by intro h'; cases h')
        · exact inert (fun q'' hq _ hc' => by cases hq; exact absurd hc' hc) (by intro h'; cases h')
      · exact inert (fun q'' hq ht' => by cases hq; exact absurd ht' ht) (by intro h'; cases h')
    · by_cases hm : m = mm
      · subst hm
        exact cm_T_signmm m h k s S hs hf
      · exact inert (fun q' hq => by cases hq) (fun h' => hm (by cases h'; rfl))

end cmClaimT

/-! ### Mode 1: untouched -/

section cmClaimU

variable (mm : Message)

theorem cm_cr_empty : cm_cr (∅ : Finset Salt) = 0 := by unfold cm_cr; simp

theorem cm_ind_empty (r : BitVec 256) : cm_ind (∅ : Finset Salt) r = 1 := by
  classical
  unfold cm_ind
  rw [if_pos]
  intro x hx
  exact absurd hx (Finset.notMem_empty x)

/-- Fubini three ways, as an inequality between two integrands. -/
theorem cm_swap3_le {A B C : Type} (pa : ProbComp A) (pb : ProbComp B) (pc : ProbComp C)
    (f g : A → B → C → ℝ≥0∞)
    (hfg : ∀ b c, expectedValue pa (fun a => f a b c) ≤ expectedValue pa (fun a => g a b c)) :
    expectedValue pa (fun a => expectedValue pb (fun b => expectedValue pc (fun c => f a b c))) ≤
      expectedValue pa (fun a => expectedValue pb (fun b => expectedValue pc (fun c => g a b c))) := by
  rw [mean_comm pa pb, mean_comm pa pb]
  refine expectedValue_mono _ fun b => ?_
  rw [mean_comm pa pc, mean_comm pa pc]
  exact expectedValue_mono _ fun c => hfg b c

/-- The first touch of `mm` by a fresh tag-3 cell: drawing the row start `r` first is running the touched state
`touchIt s mm (0, ds) a` with its walk start swapped to `r`. -/
theorem cm_touch_step_eq (q : Query) (x : Salt) (s : TapeState97) (hw : s.1.walk mm = none) (ht : tagOf q = 3)
    (hc : s.1.base.cache q = none) (hq : cellOf q = some (mm, x))
    (G : SecAdvance.TapeSpec.Range (.inl (.inr q)) × TapeState97 → ℝ≥0∞) :
    expectedValue (step97 tgt (.inl (.inr q)) s) G =
      expectedValue ($ᵗ BitVec 256) (fun r => expectedValue ($ᵗ (SecAdvance.Counter → BitVec 256)) (fun ds =>
        expectedValue (drawAcc tgt) (fun a =>
          expectedValue (step97 tgt (.inl (.inr q)) (cm_sR mm (touchIt s.1 mm (0, ds) a) r, s.2)) G))) := by
  rw [step97_raw q s ht, mean_map, raw97_first q s.1 mm x hc hq hw, SecCoverage.mean_bind]
  unfold SecAdvance.draw
  rw [SecCoverage.mean_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [SecCoverage.mean_bind]
  refine congrArg _ (funext fun ds => ?_)
  rw [SecCoverage.mean_pure, SecCoverage.mean_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [cm_sR_touch_self, step97_raw q _ ht]
  change _ = expectedValue ((fun z => (z.1, z.2, s.2)) <$> raw97 tgt q (touchIt s.1 mm (r, ds) a)) G
  have hc' : (touchIt s.1 mm (r, ds) a).base.cache q = none := by rw [touchIt_base]; exact hc
  have hw' : (touchIt s.1 mm (r, ds) a).walk mm = some ((r, ds), a) := by
    rw [cm_touchIt_walk, Function.update_self]
  rw [raw97_touched q _ mm x ((r, ds), a) hc' hq hw', mean_map]

theorem cm_obs_touch_eq {α : Type} (h : List HMsgDecoded) (q : Query) (x : Salt)
    (k : SecAdvance.TapeSpec.Range (.inl (.inr q)) → OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (hw : s.1.walk mm = none) (ht : tagOf q = 3) (hc : s.1.base.cache q = none) (hq : cellOf q = some (mm, x))
    (F F' : Observed97 α → ℝ≥0∞)
    (hF : ∀ (s₁ s₂ : TapeState97) (v : SecAdvance.TapeSpec.Range (.inl (.inr q))) (z : Observed97 α),
      F ((record97 tgt) h s₁ s₂ (.inl (.inr q)) v z) = F' z) :
    expectedValue ((observe97 tgt) h
        ((SecAdvance.TapeSpec.query (.inl (.inr q)) : OracleComp SecAdvance.TapeSpec _) >>= k) s) F =
      expectedValue ($ᵗ BitVec 256) (fun r => expectedValue ($ᵗ (SecAdvance.Counter → BitVec 256)) (fun ds =>
        expectedValue (drawAcc tgt) (fun a =>
          expectedValue ((observe97 tgt) h
            ((SecAdvance.TapeSpec.query (.inl (.inr q)) : OracleComp SecAdvance.TapeSpec _) >>= k)
              (cm_sR mm (touchIt s.1 mm (0, ds) a) r, s.2)) F))) := by
  rw [cm_obs_bind]
  simp only [hF]
  rw [cm_touch_step_eq mm q x s hw ht hc hq]
  refine congrArg _ (funext fun r => congrArg _ (funext fun ds => congrArg _ (funext fun a => ?_)))
  rw [cm_obs_bind]
  simp only [hF]

/-- **Mode 1 (untouched)**: `Pr[flags mm] ≤ E[β · #tag-3 calls on mm]`. -/
theorem cm_claimU {α : Type} (h : List HMsgDecoded) (p : OracleComp SecAdvance.TapeSpec α) :
    ∀ s : TapeState97, s.1.walk mm = none → s.1.base.signed mm = none → s.1.flags mm = none →
      expectedValue ((observe97 tgt) h p s) (cm_H mm) ≤
        expectedValue ((observe97 tgt) h p s) (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N mm z) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro s _ _ hf
    rw [observe97_pure, SecCoverage.mean_pure]
    have h0 : cm_H mm (⟨a, s, [], false⟩ : Observed97 α) = 0 := by
      unfold cm_H
      rw [if_neg]
      change ¬ (s.1.flags mm).isSome = true
      rw [hf]
      simp
    rw [h0]
    exact zero_le
  | query_bind q k ih =>
    intro s hw hs hf
    have inert : (∀ q' : Query, q = .inl (.inr q') → tagOf q' = 3 → s.1.base.cache q' = none →
        ∀ x, cellOf q' ≠ some (mm, x)) → q ≠ .inr mm →
        expectedValue ((observe97 tgt) h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s)
            (cm_H mm) ≤
          expectedValue ((observe97 tgt) h ((SecAdvance.TapeSpec.query q : OracleComp SecAdvance.TapeSpec _) >>= k) s)
            (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N mm z) := fun h1 h2 => by
      rw [cm_obs_bind, cm_obs_bind]
      simp only [cm_H_record]
      refine expectedValue_mono_of_support fun y hy => ?_
      obtain ⟨hw', hs', hf'⟩ := cm_inert_fields mm q s y hy h1 h2
      calc expectedValue ((observe97 tgt) h (k y.1) y.2) (cm_H mm)
          ≤ expectedValue ((observe97 tgt) h (k y.1) y.2) (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N mm z) :=
            ih y.1 y.2 (hw'.trans hw) (hs'.trans hs) (hf'.trans hf)
        _ ≤ _ := expectedValue_mono _ fun z => mul_le_mul' le_rfl (cm_N_record_ge mm h _ _ q _ z)
    rcases q with (⟨n | q'⟩ | m)
    · exact inert (fun q' hq => by cases hq) (by intro h'; cases h')
    · by_cases ht : tagOf q' = 3
      · by_cases hc : s.1.base.cache q' = none
        · cases hcell : cellOf q' with
          | none =>
            exact inert (fun q'' hq _ _ x => by
              cases hq
              rw [hcell]
              exact fun h' => by cases h') (by intro h'; cases h')
          | some mx =>
            obtain ⟨m, x⟩ := mx
            by_cases hm : m = mm
            · subst hm
              rw [cm_obs_touch_eq m h q' x k s hw ht hc hcell (cm_H m) (cm_H m)
                  (fun _ _ _ z => cm_H_record m h _ _ _ _ z),
                cm_obs_touch_eq m h q' x k s hw ht hc hcell (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N m z)
                  (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * (cm_N m z + 1))
                  (fun _ _ v z => by rw [cm_N_record_hit m h _ _ q' v z ht x hcell])]
              refine cm_swap3_le _ _ _ _ _ fun ds a => ?_
              have hT := cm_claimT (tgt := tgt) m h ((SecAdvance.TapeSpec.query (.inl (.inr q')) :
                  OracleComp SecAdvance.TapeSpec _) >>= k) (touchIt s.1 m (0, ds) a, s.2) ∅
                (by change ((touchIt s.1 m (0, ds) a).walk m).isSome = true
                    rw [cm_touchIt_walk, Function.update_self]; rfl)
                (by change (touchIt s.1 m (0, ds) a).base.signed m = none
                    rw [touchIt_base]; exact hs)
                (by change (touchIt s.1 m (0, ds) a).flags m = none
                    rw [cm_touchIt_flags]; exact hf)
              unfold cm_CT at hT
              simp only [cm_ind_empty, one_mul, cm_cr_empty, mul_zero, add_zero] at hT
              exact hT
            · exact inert (fun q'' hq _ _ x' => by
                cases hq
                rw [hcell]
                intro h'
                exact hm (Prod.mk.inj (Option.some.inj h')).1) (by intro h'; cases h')
        · exact inert (fun q'' hq _ hc' => by cases hq; exact absurd hc' hc) (by intro h'; cases h')
      · exact inert (fun q'' hq ht' => by cases hq; exact absurd ht' ht) (by intro h'; cases h')
    · by_cases hm : m = mm
      · subst hm
        rw [cm_obs_bind]
        simp only [cm_H_record]
        have h0 : expectedValue (step97 tgt (.inr m) s)
            (fun y => expectedValue ((observe97 tgt) h (k y.1) y.2) (cm_H m)) = 0 := by
          rw [expectedValue_congr_of_support (h := fun _ => (0 : ℝ≥0∞)) (fun y hy => ?_)]
          · exact SecCoverage.mean_const _ _
          rw [step97_sign] at hy
          change y ∈ support (sign97 tgt s.1 m s.2) at hy
          rcases cm_sign97_supp s.1 m s.2 y hy with ⟨hsg, _⟩ | ⟨s1, hs1, h3⟩
          · exact absurd hs hsg
          · have hb : s1.flags = s.1.flags := by
              rcases hs1 with rfl | ⟨u, a, _, rfl⟩
              · rfl
              · exact cm_touchIt_flags _ _ _ _
            refine cm_noflag_mean m h (k y.1) y.2 ?_ ?_
            · rw [h3, cm_installIt_signed, Function.update_self]; simp
            · rw [h3, installIt_flags, hb]; exact hf
        rw [h0]
        exact zero_le
      · exact inert (fun q' hq => by cases hq) (fun h' => hm (by cases h'; rfl))

end cmClaimU

/-! ### Assembly -/

/-- **`count_mean`** (C3 (B)), same statement as `C3.count_mean`. -/
theorem cm_count_mean (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) (a : F5Adversary)
    (Q : Nat) (h : List HMsgDecoded) (d e : List (BitVec 256)) :
    expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d))
        (fun z => (z.state.1.count : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
  classical
  have hinit : ∀ m : Message, (init97 d e, d).1.walk m = none ∧ (init97 d e, d).1.base.signed m = none ∧
      (init97 d e, d).1.flags m = none := fun _ => ⟨rfl, rfl, rfl⟩
  calc expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d))
        (fun z => (z.state.1.count : ℝ≥0∞))
      ≤ expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d))
          (fun z => ∑' m : Message, cm_H m z) :=
        expectedValue_mono_of_support fun z hz => cmA_count_le h _ d e z hz
    _ = ∑' m : Message, expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d)) (cm_H m) :=
        cmB_mean_tsum _ (fun m z => cm_H m z)
    _ ≤ ∑' m : Message, expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d))
          (fun z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N m z) :=
        ENNReal.tsum_le_tsum fun m => cm_claimU m h _ _ (hinit m).1 (hinit m).2.1 (hinit m).2.2
    _ = expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d))
          (fun z => ∑' m : Message, ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N m z) :=
        (cmB_mean_tsum _ (fun m z => ((2 : ℝ≥0∞) ^ 70)⁻¹ * cm_N m z)).symm
    _ ≤ expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d))
          (fun _ => ((2 : ℝ≥0∞) ^ 70)⁻¹ * ((Q - KEYGEN_CALLS : ℕ) : ℝ≥0∞)) := by
        refine expectedValue_mono_of_support fun z hz => ?_
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul' le_rfl ?_
        have hsum : ∑' m : Message, cm_N m z ≤ ((z.calls.countP (fun q => decide (tagOf q = 3)) : ℕ) : ℝ≥0∞) := by
          refine cmB_tsum_countP_le (fun m q => decide (tagOf q = 3 ∧ ∃ x, cellOf q = some (m, x)))
            (fun q => decide (tagOf q = 3)) ?_ ?_ z.calls
          · intro q i j hi' hj'
            obtain ⟨-, x, hx⟩ := of_decide_eq_true hi'
            obtain ⟨-, x', hx'⟩ := of_decide_eq_true hj'
            rw [hx] at hx'
            exact (Prod.mk.inj (Option.some.inj hx')).1
          · intro q i hi'
            exact decide_eq_true (of_decide_eq_true hi').1
        refine hsum.trans ?_
        exact_mod_cast cmB_calls_tag3 h _ _ _ (tapeBlindGame_tag3 g hi a Q) z hz
    _ = ((2 : ℝ≥0∞) ^ 70)⁻¹ * ((Q - KEYGEN_CALLS : ℕ) : ℝ≥0∞) := SecCoverage.mean_const _ _
    _ ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
        rw [mul_comm]
        exact mul_le_mul' (Nat.cast_le.mpr (Nat.sub_le Q KEYGEN_CALLS)) le_rfl

/-! ### (B) the mean early-hit count, for every pair of tapes -/

theorem count_mean (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) (a : F5Adversary)
    (Q : Nat) (h : List HMsgDecoded) (d e : List (BitVec 256)) :
    expectedValue ((observe97 tgt) h (tapeBlindGame g hi a Q) (init97 d e, d))
        (fun z => (z.state.1.count : ℝ≥0∞)) ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ :=
  cm_count_mean g hi a Q h d e

/-! ### Assembly helpers -/

/-- Union bound over a finite index set, in expectation form. -/
theorem probEvent_exists_le_sum {β ι : Type} (mx : ProbComp β) (s : Finset ι) (P : ι → β → Prop) :
    Pr[fun z => ∃ i ∈ s, P i z | mx] ≤ ∑ i ∈ s, Pr[P i | mx] := by
  classical
  rw [← SecCoverage.mean_indicator]
  calc expectedValue mx (fun z => if ∃ i ∈ s, P i z then 1 else 0)
      ≤ expectedValue mx (fun z => ∑ i ∈ s, if P i z then 1 else 0) := by
        refine expectedValue_mono _ fun z => ?_
        split_ifs with hz
        · obtain ⟨i, hi, hp⟩ := hz
          calc (1 : ℝ≥0∞) = if P i z then 1 else 0 := by rw [if_pos hp]
            _ ≤ ∑ j ∈ s, if P j z then 1 else 0 :=
                Finset.single_le_sum (f := fun j => if P j z then (1 : ℝ≥0∞) else 0)
                  (fun _ _ => zero_le) hi
        · exact zero_le
    _ = ∑ i ∈ s, Pr[P i | mx] := by
        rw [SecCoverage.mean_sum]
        exact Finset.sum_congr rfl fun i _ => SecCoverage.mean_indicator _ _

/-- `∑_{i < n} Pr[i < K] ≤ E[K]`. -/
theorem sum_probEvent_lt_le {β : Type} (mx : ProbComp β) (K : β → Nat) (n : Nat) :
    ∑ i ∈ Finset.range n, Pr[fun z => i < K z | mx] ≤ expectedValue mx (fun z => (K z : ℝ≥0∞)) := by
  classical
  simp only [← SecCoverage.mean_indicator]
  rw [← SecCoverage.mean_sum]
  refine expectedValue_mono _ fun z => ?_
  calc ∑ i ∈ Finset.range n, (if i < K z then (1 : ℝ≥0∞) else 0)
      = (((Finset.range n).filter fun i => i < K z).card : ℝ≥0∞) := by
        rw [Finset.card_filter]
        push_cast
        rfl
    _ ≤ (K z : ℝ≥0∞) := by
        have hsub : (Finset.range n).filter (fun i => i < K z) ⊆ Finset.range (K z) := by
          intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le

end C3

open C3 in
/-- **C3 charge** (budget form, against the cap-set density). The light / heavy split (posterior flag bound
`≤ 2^25/(2^97 − 2^25·n_m)` per query, `≤ Q/2^71` heavy messages) gives a factor `≤ 2^-53.3 ≤ 2^-50` per query.
This is billed in the coverage term, which needs a `2^-50` margin in `Cover97`; GateA's slack at 1889 is
`0.0005` bit, about `2^-11.5`. -/
theorem flaggedCover97 (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address) (a : F5Adversary)
    (Q : Nat) (small : Q ≤ 2 ^ 127) :
    Pr[coverF | (sampleObservedGame97 tgt) g hi a Q] ≤
      (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ *
        expectedValue (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt Salt97.EARLY_CAP >>= fun e =>
          pure (capHistory d e)) (SecCoverage.density tgt) := by
  classical
  -- notation
  set K := Salt97.EARLY_CAP with hK
  set run : List (BitVec 256) → List (BitVec 256) → ProbComp ObservedGame97 :=
    fun d e => (observe97 tgt) (capHistory d e) (tapeBlindGame g hi a Q) (init97 d e, d) with hrun
  set Pc : Nat → List (BitVec 256) → List (BitVec 256) → ℝ≥0∞ :=
    fun i d e => Pr[fun z => i < z.state.1.count | run d e] with hPc
  set D : List (BitVec 256) → List (BitVec 256) → ℝ≥0∞ := fun d e => SecCoverage.density tgt (capHistory d e) with hD
  have hgame : (sampleObservedGame97 tgt) g hi a Q =
      sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt K >>= fun e => run d e := rfl
  -- (1) per pair of tapes: the union bound over the early index
  have step1 : ∀ d e, e ∈ support (sampleEarly tgt K) →
      Pr[coverF | run d e] ≤ ∑ i ∈ Finset.range K, (if covIdx d e i then Pc i d e else 0) := by
    intro d e he
    have hlen : e.length = K := sampleEarly_length tgt he
    calc Pr[coverF | run d e]
        ≤ Pr[fun z => ∃ i ∈ Finset.range K, covIdx d e i ∧ i < z.state.1.count | run d e] := by
          refine probEvent_mono fun z hz hc => ?_
          obtain ⟨hd0, he0⟩ := observe97_tapes _ _ _ z hz
          obtain ⟨i, x, hx, hlt, hcov⟩ := hc
          simp only [init97] at hd0 he0
          rw [he0] at hx hcov
          rw [hd0] at hcov
          have hi : i < e.length := (List.getElem?_eq_some_iff.mp hx).1
          exact ⟨i, Finset.mem_range.mpr (hlen ▸ hi), ⟨x, hx, hcov⟩, hlt⟩
      _ ≤ ∑ i ∈ Finset.range K, Pr[fun z => covIdx d e i ∧ i < z.state.1.count | run d e] :=
          probEvent_exists_le_sum _ _ _
      _ = ∑ i ∈ Finset.range K, (if covIdx d e i then Pc i d e else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hc : covIdx d e i
          · rw [if_pos hc]
            simp only [hc, true_and, hPc]
          · rw [if_neg hc]
            exact probEvent_eq_zero (fun z _ hz => hc hz.1)
  -- (2) per early index: resample the cell, it is covered by the rest with probability `density · accW`
  have step2 : ∀ d, ∀ i ∈ Finset.range K,
      expectedValue (sampleEarly tgt K) (fun e => if covIdx d e i then Pc i d e else 0) ≤
        expectedValue (sampleEarly tgt K) (fun e => Pc i d e * D d e) * accW := by
    intro d i hiR
    have hiK : i < K := Finset.mem_range.mp hiR
    rw [sampleEarly_resample K i hiK, ← expectedValue_mul_const]
    refine expectedValue_mono_of_support fun e he => ?_
    have hlen : e.length = K := sampleEarly_length tgt he
    have hie : i < e.length := hlen ▸ hiK
    have hswap : ∀ x, Pc i d (e.set i x) = Pc i d e := fun x =>
      count_swap (capHistory d (e.set i x)) (capHistory d e) (tapeBlindGame g hi a Q) d e i x hie
    calc expectedValue (drawAcc tgt) (fun x => if covIdx d (e.set i x) i then Pc i d (e.set i x) else 0)
        = expectedValue (drawAcc tgt) (fun x =>
            (if bgsCoveredList (earlyHistory d ++ earlyHistory (e.eraseIdx i)) (decodeHMsg x) then 1 else 0) *
              Pc i d e) := by
          refine expectedValue_congr_of_support fun x _ => ?_
          rw [hswap x]
          by_cases hc : bgsCoveredList (earlyHistory d ++ earlyHistory (e.eraseIdx i)) (decodeHMsg x)
          · rw [if_pos ((covIdx_set d e i x hie).mpr hc), if_pos hc, one_mul]
          · rw [if_neg (fun h' => hc ((covIdx_set d e i x hie).mp h')), if_neg hc, zero_mul]
      _ = Pr[fun x => bgsCoveredList (earlyHistory d ++ earlyHistory (e.eraseIdx i)) (decodeHMsg x) |
            drawAcc tgt] * Pc i d e := by
          rw [expectedValue_mul_const, SecCoverage.mean_indicator]
      _ = SecCoverage.density tgt (earlyHistory d ++ earlyHistory (e.eraseIdx i)) * accW * Pc i d e := by
          rw [drawAcc_covered]
      _ = Pc i d e * SecCoverage.density tgt (earlyHistory d ++ earlyHistory (e.eraseIdx i)) * accW := by ring
      _ ≤ Pc i d e * D d e * accW := by
          gcongr
          exact SecCoverage.density_mono (rest_subset d e i)
  -- (3) the mean count bound, per pair of tapes
  have step3 : ∀ d e, ∑ i ∈ Finset.range K, Pc i d e ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ := fun d e =>
    (sum_probEvent_lt_le (run d e) (fun z => z.state.1.count) K).trans (count_mean g hi a Q _ d e)
  -- assembly
  have hrhs : expectedValue (sampleEarly tgt LIFETIME >>= fun d => sampleEarly tgt K >>= fun e =>
      pure (capHistory d e)) (SecCoverage.density tgt) =
      expectedValue (sampleEarly tgt LIFETIME) (fun d => expectedValue (sampleEarly tgt K) (fun e => D d e)) := by
    rw [SecCoverage.mean_bind]
    refine congrArg _ (funext fun d => ?_)
    rw [SecCoverage.mean_bind]
    simp only [SecCoverage.mean_pure, hD]
  rw [hgame, hrhs, probEvent_bind_eq_expectedValue]
  calc expectedValue (sampleEarly tgt LIFETIME) (fun d => Pr[coverF | sampleEarly tgt K >>= fun e => run d e])
      ≤ expectedValue (sampleEarly tgt LIFETIME) (fun d => expectedValue (sampleEarly tgt K) (fun e =>
          ∑ i ∈ Finset.range K, (if covIdx d e i then Pc i d e else 0))) := by
        refine expectedValue_mono _ fun d => ?_
        rw [probEvent_bind_eq_expectedValue]
        exact expectedValue_mono_of_support fun e he => step1 d e he
    _ = expectedValue (sampleEarly tgt LIFETIME) (fun d => ∑ i ∈ Finset.range K,
          expectedValue (sampleEarly tgt K) (fun e => if covIdx d e i then Pc i d e else 0)) := by
        refine congrArg _ (funext fun d => ?_)
        rw [SecCoverage.mean_sum]
    _ ≤ expectedValue (sampleEarly tgt LIFETIME) (fun d => ∑ i ∈ Finset.range K,
          expectedValue (sampleEarly tgt K) (fun e => Pc i d e * D d e) * accW) := by
        refine expectedValue_mono _ fun d => Finset.sum_le_sum fun i hiR => step2 d i hiR
    _ = expectedValue (sampleEarly tgt LIFETIME) (fun d => expectedValue (sampleEarly tgt K)
          (fun e => (∑ i ∈ Finset.range K, Pc i d e) * D d e)) * accW := by
        rw [← expectedValue_mul_const]
        refine congrArg _ (funext fun d => ?_)
        rw [← Finset.sum_mul, ← SecCoverage.mean_sum]
        simp only [Finset.sum_mul]
    _ ≤ expectedValue (sampleEarly tgt LIFETIME) (fun d => expectedValue (sampleEarly tgt K)
          (fun e => (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ * D d e)) * accW := by
        gcongr with d e
        exact step3 d e
    _ = (Q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 70)⁻¹ * accW) *
          expectedValue (sampleEarly tgt LIFETIME) (fun d => expectedValue (sampleEarly tgt K) (fun e => D d e)) := by
        have hc : ∀ (c : ℝ≥0∞) (f : List (BitVec 256) → ℝ≥0∞) (mx : ProbComp (List (BitVec 256))),
            expectedValue mx (fun x => c * f x) = c * expectedValue mx f := by
          intro c f mx
          simp only [mul_comm c, expectedValue_mul_const]
        simp only [hc]
        ring
    _ ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ *
          expectedValue (sampleEarly tgt LIFETIME) (fun d => expectedValue (sampleEarly tgt K) (fun e => D d e)) := by
        gcongr
        exact rate_le

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
