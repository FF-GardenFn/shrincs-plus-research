-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecProjHClose
import ShrincsGolfCandidate.M167_2832.PRTail

/-!
# `M167_2832` `(H)` Family Bounds: `MaxFormHyp`, `Cov2Hyp`, `BadHalfCasc`, and `PRTail` (`SecProjHBound.lean`)

Zero dependency on `Bgs4.Scheme`. Proves on every good key (`M_PR ≤ (survivingPos E.e).card`):
1. `Pfam_accProb_le`: `(Pfam e).accProb ≤ ENNReal.ofReal aAccR`.
2. `r97Cost_Pfam_le_beta`: `r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2^40) ≤ betaM167 Q`.
3. `prob_badHalfCasc_detGame_le`:
   `Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2^40)] ≤ exp(-255) + 2^-136`.
4. `prob_bad_key_sampleEnv_le`:
   `Pr[fun E => (survivingPos E.e).card < M_PR | sampleEnv (allDomain Q adv) adv] ≤ epsPR = 2^-160`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.VarDecomp (digestD bodiesAt)
open ShrincsGolfCandidate.M167_2832.Budgets
  (M167Sizes tableDraw extend idealProgram nL bwL posPref repPos posPref_lt posPref_repPos card_posPref_le
   failMass failMass_eq_probEvent failMass_decodeHWotsTarget_zero_ofReal ht_range_fail)
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
  (mpr_loss_ok prTailRatio_0 prTailRatio_1 prTailNat_2 prTailNat_3)
open ShrincsGolfCandidate.M167_2832.PRTail (prT tail_stirling_ratio tail_num)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
  (Prm Core Adv detGame ind ind_of ind_of_not probEvent_eq_ev_ind probEvent_bind_eq_ev' ev_congr_S ev_const
   MaxFormHyp Cov2Hyp cov Ycov sampleList detGame_eq_blind run_inv inv_init sampleList_length_of_mem)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend unifFiber M_WOTS sampleVec firstSome gd0
  encodeGoodHMsgCarry decodeHMsgTarget

/-! ### 1. Surviving positions, `accF` / `distF` point masses, and `Pfam_accProb_le` -/

/-- Whether all four planted `H_wots` searches succeed at position `p`. -/
noncomputable def posOK (ω : Sec) (p : HTPos) : Bool := by
  classical
  exact decide (∀ l : Fin D_LAYERS, (plantedWots ω l (htPosToFin p)).isSome = true)

theorem accOK_eq_posOK (ω : Sec) (gd : GoodDigest) : accOK ω gd = posOK ω gd.htPos := rfl

/-- The set of surviving `HTPos` positions under planted secrets `ω`. -/
noncomputable def survivingPos (ω : Sec) : Finset HTPos :=
  Finset.univ.filter fun p : HTPos => posOK ω p = true

theorem card_accOK_eq (ω : Sec) :
    (Finset.univ.filter fun gd : GoodDigest => accOK ω gd = true).card =
      (survivingPos ω).card * Fintype.card BgsChoice := by
  rw [← Fintype.card_subtype,
    Fintype.card_congr (goodDigestEquiv.subtypeEquiv
      (p := fun gd => accOK ω gd = true)
      (q := fun x : HTPos × BgsChoice => posOK ω x.1 = true) fun _ => Iff.rfl),
    Fintype.card_subtype]
  have hp : (Finset.univ.filter fun x : HTPos × BgsChoice => posOK ω x.1 = true) =
      survivingPos ω ×ˢ (Finset.univ : Finset BgsChoice) := by
    ext x; simp [survivingPos]
  rw [hp, Finset.card_product, Finset.card_univ]

theorem card_decFam_fiber (ω : Sec) {gd : GoodDigest} (hok : accOK ω gd = true) :
    (Finset.univ.filter fun a : BitVec 256 => decFam ω a = some gd).card = HMSG_MULT := by
  have h1 := card_decodeHMsgTarget_fiber (l3CarryWith ω.v ω.spine) (fun _ _ => l3CarryWith_lt ω.v ω.spine _) gd
  rw [← Fintype.card_subtype] at h1 ⊢
  rw [← h1]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  unfold decFam
  cases h : decodeHMsgTarget (l3CarryWith ω.v ω.spine) a with
  | none => simp
  | some g =>
    by_cases hgg : g = gd
    · subst hgg; simp [hok]
    · simp [hgg]

theorem card_accF_true (ω : Sec) :
    (Finset.univ.filter fun a : BitVec 256 => accF ω a = true).card =
      HMSG_MULT * (Finset.univ.filter fun gd : GoodDigest => accOK ω gd = true).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let e0 := decodeHMsgTargetEquiv (l3CarryWith ω.v ω.spine) (fun _ _ => l3CarryWith_lt ω.v ω.spine _)
  have he0_symm : ∀ p : GoodDigest × HMsgFiber,
      decodeHMsgTarget (l3CarryWith ω.v ω.spine) (e0.symm p).1 = some p.1 := fun ⟨gd, fb⟩ =>
    (decodeHMsgTarget_some_iff _ _ _).mpr (decodeHMsgCarry_encodeGoodHMsgCarry gd (l3CarryWith_lt ω.v ω.spine _) fb)
  have hdec_of_acc : ∀ a : BitVec 256, accF ω a = true → (decodeHMsgTarget (l3CarryWith ω.v ω.spine) a).isSome = true := by
    intro a ha; unfold accF decFam at ha
    cases h : decodeHMsgTarget (l3CarryWith ω.v ω.spine) a with
    | none => rw [h] at ha; cases ha
    | some _ => rfl
  have hiff : ∀ x : {a : BitVec 256 // (decodeHMsgTarget (l3CarryWith ω.v ω.spine) a).isSome = true},
      accF ω x.1 = true ↔ accOK ω (e0 x).1 = true := by
    intro x
    have hdec := he0_symm (e0 x)
    rw [Equiv.symm_apply_apply] at hdec
    unfold accF decFam; rw [hdec]; dsimp only; split_ifs with h <;> simp [h]
  let e1 : {a : BitVec 256 // accF ω a = true} ≃
      {x : {a : BitVec 256 // (decodeHMsgTarget (l3CarryWith ω.v ω.spine) a).isSome = true} // accF ω x.1 = true} :=
    { toFun := fun ⟨a, ha⟩ => ⟨⟨a, hdec_of_acc a ha⟩, ha⟩
      invFun := fun ⟨⟨a, _⟩, ha⟩ => ⟨a, ha⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : {x : {a : BitVec 256 // (decodeHMsgTarget (l3CarryWith ω.v ω.spine) a).isSome = true} // accF ω x.1 = true} ≃
      {p : GoodDigest × HMsgFiber // accOK ω p.1 = true} :=
    e0.subtypeEquiv hiff
  let e3 : {p : GoodDigest × HMsgFiber // accOK ω p.1 = true} ≃
      {gd : GoodDigest // accOK ω gd = true} × HMsgFiber :=
    { toFun := fun ⟨⟨gd, fb⟩, h⟩ => (⟨gd, h⟩, fb)
      invFun := fun ⟨⟨gd, h⟩, fb⟩ => ⟨(gd, fb), h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let i1 : Fintype {gd : GoodDigest // accOK ω gd = true} := inferInstance
  let i2 : Fintype HMsgFiber := inferInstance
  let instP : Fintype ({gd : GoodDigest // accOK ω gd = true} × HMsgFiber) := @instFintypeProd _ _ i1 i2
  have hprod : @Fintype.card ({gd : GoodDigest // accOK ω gd = true} × HMsgFiber) instP =
      @Fintype.card {gd : GoodDigest // accOK ω gd = true} i1 * @Fintype.card HMsgFiber i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [@Fintype.card_congr _ _ _ instP ((e1.trans e2).trans e3), hprod, card_hMsgFiber, mul_comm]

theorem Pfam_accProb_le (ω : Sec) : (Pfam ω).accProb ≤ ENNReal.ofReal aAccR := by
  unfold Prm.accProb Pfam prmM167
  dsimp only
  rw [probOutput_map, probEvent_uniformSample]
  have hcard256 : Fintype.card (BitVec 256) = 2 ^ 256 := Fintype.card_bitVec 256
  have hf : (Finset.univ.filter fun a : BitVec 256 => accF ω a = true).card =
      HMSG_MULT * ((survivingPos ω).card * Fintype.card BgsChoice) := by
    rw [card_accF_true, card_accOK_eq]
  rw [hcard256, hf, card_bgsChoice]
  have hS : (survivingPos ω).card ≤ HT_INST := by
    have := Finset.card_le_univ (survivingPos ω)
    rwa [card_htPos] at this
  have hnum : HMSG_MULT * ((survivingPos ω).card * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL)) ≤
      HT_INST * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * HMSG_MULT := by
    rw [mul_comm HMSG_MULT]
    exact Nat.mul_le_mul_right HMSG_MULT (Nat.mul_le_mul_right _ hS)
  have h256 : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 256), ← ENNReal.ofReal_div_of_pos h256]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold aAccR
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 by norm_num]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

theorem probOutput_distF (ω : Sec) (hS : (survivingPos ω).Nonempty) (gd : GoodDigest) :
    Pr[= gd | distF ω] =
      if posOK ω gd.htPos = true then (((survivingPos ω).card * Fintype.card BgsChoice : Nat) : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨p0, hp0⟩ := hS
  have hok0 : posOK ω p0 = true := (Finset.mem_filter.mp hp0).2
  let b0 : BgsChoice := (goodDigestEquiv gd0).2
  let gd1 : GoodDigest := goodDigestEquiv.symm (p0, b0)
  have hok1 : accOK ω gd1 = true := hok0
  have hfib1 : 0 < (Finset.univ.filter fun a : BitVec 256 => decFam ω a = some gd1).card := by
    rw [card_decFam_fiber ω hok1]; unfold HMSG_MULT; positivity
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hfib1
  have ha0T : accF ω a0 = true := by
    unfold accF; rw [(Finset.mem_filter.mp ha0).2]; rfl
  have hex : ∃ a : BitVec 256, accF ω a = true := ⟨a0, ha0T⟩
  let N : Nat := HMSG_MULT * ((survivingPos ω).card * Fintype.card BgsChoice)
  have hN_card : Fintype.card {a' : BitVec 256 // accF ω a' = true} = N := by
    have h1 := card_accF_true ω
    rw [card_accOK_eq, ← Fintype.card_subtype] at h1
    exact h1
  unfold distF
  rw [probOutput_bind_eq_tsum]
  refine (tsum_congr (g := fun a : BitVec 256 => if decFam ω a = some gd then (N : ℝ≥0∞)⁻¹ else 0) fun a => ?_).trans ?_
  · by_cases ha : accF ω a = true
    · have hpu : Pr[= a | unifFiber (accF ω) true] = (N : ℝ≥0∞)⁻¹ := by
        have h0 := probOutput_unifFiber_self (accF ω) a
        rw [← Fintype.card_subtype] at h0
        have heqCard : Fintype.card {a' : BitVec 256 // accF ω a' = accF ω a} = N := by
          rw [← hN_card]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun a' => by rw [ha])
        rw [heqCard, ha] at h0
        exact h0
      rw [hpu]
      cases hg : decFam ω a with
      | none => exfalso; unfold accF at ha; rw [hg] at ha; cases ha
      | some g =>
        rw [probOutput_pure]
        by_cases hgg : g = gd
        · subst hgg; rw [if_pos rfl, if_pos rfl, mul_one]
        · rw [if_neg (Ne.symm hgg), if_neg (by intro h; exact hgg (Option.some.inj h)), mul_zero]
    · have hpu : Pr[= a | unifFiber (accF ω) true] = 0 := probOutput_unifFiber_ne (accF ω) hex ha
      have hne : decFam ω a ≠ some gd := by
        intro h; apply ha; unfold accF; rw [h]; rfl
      rw [hpu, zero_mul, if_neg hne]
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hok : posOK ω gd.htPos = true
  · have hfib : (Finset.univ.filter fun a : BitVec 256 => decFam ω a = some gd).card = HMSG_MULT := by
      have h1 := card_decFam_fiber ω hok
      rw [← Fintype.card_subtype] at h1 ⊢
      rw [← h1]
    rw [if_pos hok, hfib]
    dsimp only [N]
    have hM0 : (HMSG_MULT : ℝ≥0∞) ≠ 0 := by unfold HMSG_MULT; positivity
    have hC0 : (((survivingPos ω).card * Fintype.card BgsChoice : Nat) : ℝ≥0∞) ≠ 0 := by
      have hp1 : 0 < (survivingPos ω).card := Finset.card_pos.mpr ⟨p0, hp0⟩
      have hp2 : 0 < Fintype.card BgsChoice := by rw [card_bgsChoice]; unfold BGS_N0 BGS_NM BGS_NL; positivity
      exact_mod_cast (Nat.mul_pos hp1 hp2).ne'
    rw [Nat.cast_mul HMSG_MULT _, ENNReal.mul_inv (Or.inl hM0) (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, ENNReal.mul_inv_cancel hM0 (ENNReal.natCast_ne_top _), one_mul]
  · rw [if_neg hok]
    have hempty : (Finset.univ.filter fun a : BitVec 256 => decFam ω a = some gd) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; unfold decFam at h
      cases hd : decodeHMsgTarget (l3CarryWith ω.v ω.spine) a with
      | none => rw [hd] at h; cases h
      | some g =>
        rw [hd] at h; dsimp only at h
        split_ifs at h with hg
        · cases h; exact hok hg
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

/-! ### 2. Transport of `MaxFormHyp`, `Cov2Hyp`, and `r97Cost_le_r97` to `Pfam e` -/

theorem evalSPMF_sampleList_map {α β : Type} (d : ProbComp α) (f : α → β) :
    ∀ n : Nat, 𝒮[List.map f <$> sampleList d n] = 𝒮[sampleList (f <$> d) n]
  | 0 => by simp [sampleList]
  | n + 1 => by
    show 𝒮[List.map f <$> (d >>= fun x => sampleList d n >>= fun xs => pure (x :: xs))] =
         𝒮[(f <$> d) >>= fun y => sampleList (f <$> d) n >>= fun ys => pure (y :: ys)]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
    apply evalSPMF_bind_congr'; intro x
    have ih := evalSPMF_sampleList_map d f n
    simp only [map_eq_bind_pure_comp] at ih
    simpa only [bind_assoc, pure_bind, Function.comp_apply, List.map_cons] using
      R97ProbBase.evalSPMF_bind_left ih (fun ys => pure (f x :: ys))

theorem Pfam_maxForm_and_cov2 (ω : Sec) (hgood : M_PR ≤ (survivingPos ω).card)
    (hPair : PairLoHyp m2LoCapR) :
    MaxFormHyp (Pfam ω) covBgs (2 ^ 40) R97_EARLY_CAP cMax (ENNReal.ofReal B_m167R) ∧
    Cov2Hyp (Pfam ω) covBgs (2 ^ 40) R97_EARLY_CAP (ENNReal.ofReal m2R) := by
  classical
  have hSpos : 0 < (survivingPos ω).card := lt_of_lt_of_le (by unfold M_PR; positivity) hgood
  have hS : (survivingPos ω).Nonempty := Finset.card_pos.mp hSpos
  let Pos := { p : HTPos // posOK ω p = true }
  have hPosCard : Fintype.card Pos = (survivingPos ω).card := by
    rw [Fintype.card_subtype]; rfl
  have ⟨p0, hp0⟩ := hS
  haveI : Nonempty Pos := ⟨⟨p0, (Finset.mem_filter.mp hp0).2⟩⟩
  letI : SampleableType Pos := SampleableType.ofFintype Pos
  let posD : ProbComp Pos := $ᵗ Pos
  have hpos : ∀ p : Pos, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹ := fun p => probOutput_uniformSample Pos p
  have hN : M_PR ≤ Fintype.card Pos := by rwa [hPosCard]
  have hN_le : Fintype.card Pos ≤ HT_INST := by
    rw [hPosCard, ← card_htPos]; exact Finset.card_le_univ _
  let embed : Pos × BgsChoice → GoodDigest := fun x => goodDigestEquiv.symm (x.1.1, x.2)
  have hembed_inj : Function.Injective embed := by
    rintro ⟨⟨ap, ha⟩, ab⟩ ⟨⟨bp, hb⟩, bb⟩ hab
    have h1 := goodDigestEquiv.symm.injective hab
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rfl
  let Ppair : Prm G97 (Pos × BgsChoice) :=
    ⟨lineG, M_FTS, r0Dist, (Pfam ω).acc, digestD posD sampleBgsChoice, pure false⟩
  have hdist_eq : 𝒮[embed <$> Ppair.dist] = 𝒮[(Pfam ω).dist] := by
    apply evalSPMF_eq_of_probOutput_eq; intro gd
    change Pr[= gd | embed <$> digestD posD sampleBgsChoice] = Pr[= gd | distF ω]
    rw [probOutput_distF ω hS gd]
    by_cases hok : posOK ω gd.htPos = true
    · rw [if_pos hok]
      let x0 : Pos × BgsChoice := (⟨gd.htPos, hok⟩, gd.bgs)
      have hx0 : embed x0 = gd := rfl
      rw [← hx0, probOutput_map_injective _ hembed_inj x0]
      unfold digestD
      rw [probOutput_bind_eq_tsum, tsum_eq_single x0.1]
      · rw [probOutput_bind_eq_tsum, tsum_eq_single x0.2]
        · rw [probOutput_pure, if_pos rfl, mul_one, hpos x0.1, probOutput_sampleBgsChoice, hPosCard,
            Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast hSpos.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
        · intro b hb; rw [probOutput_pure, if_neg (fun h => hb (congrArg Prod.snd h).symm), mul_zero]
      · intro p hp
        have hz : Pr[= x0 | sampleBgsChoice >>= fun b => pure (p, b)] = 0 := by
          rw [probOutput_bind_eq_tsum]
          refine ENNReal.tsum_eq_zero.mpr fun b => ?_
          rw [probOutput_pure, if_neg (fun h => hp (congrArg Prod.fst h).symm), mul_zero]
        rw [hz, mul_zero]
    · rw [if_neg hok, probOutput_map_eq_tsum_ite]
      refine ENNReal.tsum_eq_zero.mpr fun x => ?_
      rw [if_neg]; intro h; apply hok
      have hpt : gd.htPos = x.1.1 := by rw [h]; rfl
      rw [hpt]; exact x.1.2
  have hcov_iff : ∀ (t : List (Pos × BgsChoice)) (x : Pos × BgsChoice),
      covBgs (t.map embed) (embed x) ↔ covPair t x := by
    intro t x
    unfold covBgs covPair
    have hhist : histAt (t.map embed) (embed x).posNat = bodiesAt x.1 t := by
      induction t with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.map_cons, histAt, List.filter_cons, bodiesAt]
        have hpos_eq : ((embed y).posNat = (embed x).posNat) ↔ y.1 = x.1 := by
          constructor
          · intro h; exact Subtype.ext (htPosToFin_inj (Fin.ext h))
          · intro h; change htPosToNat y.1.1 = htPosToNat x.1.1; rw [h]
        by_cases hy : y.1 = x.1
        · rw [if_pos hy, decide_eq_true (hpos_eq.mpr hy)]
          simp only [↓reduceIte, List.map_cons]
          exact congrArg (List.cons y.2) ih
        · rw [if_neg hy, decide_eq_false (fun h => hy (hpos_eq.mp h))]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
    rw [hhist]; rfl
  have hcov_eq : ∀ t : List (Pos × BgsChoice), cov (Pfam ω) covBgs (t.map embed) = cov Ppair covPair t := by
    intro t
    unfold cov
    rw [← ev_congr_S hdist_eq, map_eq_bind_pure_comp, ev_bind]
    simp only [expectedValue_pure, Function.comp]
    congr 1; funext x; exact congrArg ind (propext (hcov_iff t x))
  have hYcov_eq : ∀ t : List (Pos × BgsChoice), Ycov (Pfam ω) covBgs (t.map embed) = Ycov Ppair covPair t := by
    intro t
    rw [Ycov_eq_accProb_mul_cov, Ycov_eq_accProb_mul_cov, hcov_eq t]; rfl
  have hMFpair := maxFormHyp_m167 Ppair posD rfl hpos hN hN_le (Pfam_accProb_le ω) hPair
  have hC2pair := cov2Hyp_m167 Ppair posD rfl hpos hN
  refine ⟨?_, ?_⟩
  · unfold MaxFormHyp at hMFpair ⊢
    rw [← ev_congr_S (evalSPMF_sampleList_congr hdist_eq _),
      ← ev_congr_S (evalSPMF_sampleList_map Ppair.dist embed _),
      map_eq_bind_pure_comp, ev_bind]
    simp only [expectedValue_pure, Function.comp, hYcov_eq]
    exact hMFpair
  · unfold Cov2Hyp at hC2pair ⊢
    rw [← ev_congr_S (evalSPMF_sampleList_congr hdist_eq _),
      ← ev_congr_S (evalSPMF_sampleList_map Ppair.dist embed _),
      map_eq_bind_pure_comp, ev_bind]
    simp only [expectedValue_pure, Function.comp, hcov_eq]
    exact hC2pair

theorem r97Cost_Pfam_le_beta (E : Env) (adv : Adversary M167Sizes) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    (hgood : M_PR ≤ (survivingPos E.e).card) (hPair : PairLoHyp m2LoCapR) :
    r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) ≤ betaM167 Q := by
  obtain ⟨hMF, hC2⟩ := Pfam_maxForm_and_cov2 E.e hgood hPair
  have hline : ∀ r i, (Pfam E.e).line r i = r + (i : ZMod (2 ^ 96)) := fun _ _ => rfl
  have hr0 : ∀ r, Pr[= r | (Pfam E.e).r0Dist] = ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
    intro r
    change Pr[= r | r0Dist] = _
    rw [probOutput_r0Dist, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨hFM, hqt, hqle, hQq⟩ := detFMHyp_r97 (Pfam E.e) hline hr0 (Aof E adv Q) Q (2 ^ 40) hQ
  have hcost := r97Cost_le_r97 (Pfam E.e) covBgs covBgs_mono (Aof E adv Q) Q (2 ^ 40)
    hMF hFM hqt hQq hC2 (thetaM167 Q) (thetaM167_ne_zero Q) (thetaM167_ne_top Q)
  refine hcost.trans ?_
  unfold betaM167
  gcongr

/-! ### 3. `BadHalfCasc` tail on `detGame (Pfam E.e)` (`≤ exp(-255) + 2^-136`) -/

private theorem knownRevList_mono {H₁ H₂ : List BgsChoice} (hsub : ∀ b ∈ H₁, b ∈ H₂) :
    ∀ k ow, KnownRevList H₁ k ow → KnownRevList H₂ k ow
  | 0, _, ⟨b, hb, ho⟩ => ⟨b, hsub b hb, ho⟩
  | k + 1, ow, hk => by
    unfold KnownRevList at hk ⊢
    split_ifs at hk ⊢ with hle
    rcases hk with ⟨b, hb, ho⟩ | hall
    · exact Or.inl ⟨b, hsub b hb, ho⟩
    · exact Or.inr fun y => knownRevList_mono hsub k (ow.shift y) (hall y)

private theorem badHalfCasc_mono {sd₁ sd₂ : List GoodDigest} (hsub : ∀ gd ∈ sd₁, gd ∈ sd₂)
    (hhc : BadHalfCasc sd₁) : BadHalfCasc sd₂ := by
  obtain ⟨pos, hl | hr⟩ := hhc
  · exact ⟨pos, Or.inl fun x y => knownRevList_mono (histAt_mono hsub pos.val) _ _ (hl x y)⟩
  · exact ⟨pos, Or.inr fun x y => knownRevList_mono (histAt_mono hsub pos.val) _ _ (hr x y)⟩

private theorem ev_pow_filter_sampleList {D : Type} (d : ProbComp D) (P : D → Bool) (z : ℝ≥0∞) :
    ∀ n : Nat,
      expectedValue (sampleList d n) (fun t => (1 + z) ^ (t.filter P).length) =
        (1 + z * Pr[fun x => P x = true | d]) ^ n
  | 0 => by simp [sampleList]
  | n + 1 => by
    show expectedValue (d >>= fun x => sampleList d n >>= fun xs => pure (x :: xs)) _ = _
    rw [ev_bind]
    have hinner : ∀ x : D,
        expectedValue (sampleList d n >>= fun xs => pure (x :: xs)) (fun t => (1 + z) ^ (t.filter P).length) =
          (if P x = true then 1 + z else 1) * (1 + z * Pr[fun x => P x = true | d]) ^ n := by
      intro x
      rw [ev_bind]; simp only [expectedValue_pure, List.filter_cons]
      cases hx : P x
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        exact ev_pow_filter_sampleList d P z n
      · simp only [↓reduceIte, List.length_cons, pow_succ']
        rw [R97.ev_const_mul, ev_pow_filter_sampleList d P z n]
    simp_rw [hinner]
    rw [expectedValue_def, pow_succ']
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    congr 1
    calc ∑' x : D, Pr[= x | d] * (if P x = true then 1 + z else 1)
        = ∑' x : D, (Pr[= x | d] + z * (if P x = true then Pr[= x | d] else 0)) := by
            refine tsum_congr fun x => by split_ifs <;> ring
      _ = (∑' x : D, Pr[= x | d]) + z * (∑' x : D, if P x = true then Pr[= x | d] else 0) := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ = 1 + z * Pr[fun x => P x = true | d] := by
            have h1 : (∑' x : D, Pr[= x | d]) = 1 := by
              have h := ev_const d 1; simp only [expectedValue_def, mul_one] at h; exact h
            rw [h1, probEvent_eq_tsum_ite]

private theorem prob_filter_ge_72_sampleList {D : Type} (d : ProbComp D) (P : D → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : Pr[fun x => P x = true | d] ≤ ENNReal.ofReal p) (M : Nat) :
    Pr[fun t => 72 ≤ (t.filter P).length | sampleList d M] ≤
      ENNReal.ofReal (Real.exp (13 * (M : ℝ) * p) / (14 : ℝ) ^ 72) := by
  have hmarkov : ((14 : ℝ≥0∞) ^ 72) * Pr[fun t => 72 ≤ (t.filter P).length | sampleList d M] ≤
      expectedValue (sampleList d M) (fun t => (1 + 13 : ℝ≥0∞) ^ (t.filter P).length) := by
    rw [probEvent_eq_ev_ind, ← R97.ev_const_mul]
    refine expectedValue_mono _ fun t => ?_
    by_cases h : 72 ≤ (t.filter P).length
    · rw [ind_of h, mul_one, show (1 + 13 : ℝ≥0∞) = 14 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) h
    · rw [ind_of_not h, mul_zero]; exact bot_le
  rw [ev_pow_filter_sampleList] at hmarkov
  have h14_0 : ((14 : ℝ≥0∞) ^ 72) ≠ 0 := by positivity
  have h14_t : ((14 : ℝ≥0∞) ^ 72) ≠ ⊤ := by simp
  have hdiv : Pr[fun t => 72 ≤ (t.filter P).length | sampleList d M] ≤
      (1 + 13 * ENNReal.ofReal p) ^ M / ((14 : ℝ≥0∞) ^ 72) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl h14_0) (Or.inl h14_t), mul_comm]
    exact hmarkov.trans (pow_le_pow_left' (add_le_add le_rfl (mul_le_mul' le_rfl hp)) M)
  refine hdiv.trans ?_
  have hnum : (1 + 13 * ENNReal.ofReal p) ^ M = ENNReal.ofReal ((1 + 13 * p) ^ M) := by
    rw [← ENNReal.ofReal_ofNat 13, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
  have hden : ((14 : ℝ≥0∞) ^ 72) = ENNReal.ofReal ((14 : ℝ) ^ 72) := by
    rw [← ENNReal.ofReal_ofNat 14, ← ENNReal.ofReal_pow (by norm_num)]
  rw [hnum, hden, ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc (1 + 13 * p) ^ M
      ≤ (Real.exp (13 * p)) ^ M := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (13 * p)]) M
    _ = Real.exp ((M : ℝ) * (13 * p)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (13 * (M : ℝ) * p) := by ring_nf

private theorem prob_htPos_distF_le (ω : Sec) (hgood : M_PR ≤ (survivingPos ω).card) (pos : HTPos) :
    Pr[fun gd => decide (gd.htPos = pos) = true | distF ω] ≤ ENNReal.ofReal ((M_PR : ℝ)⁻¹) := by
  classical
  have hSpos : 0 < (survivingPos ω).card := lt_of_lt_of_le (by unfold M_PR; positivity) hgood
  have hS : (survivingPos ω).Nonempty := Finset.card_pos.mp hSpos
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  have hsum : ∑ gd : GoodDigest, (if decide (gd.htPos = pos) = true then Pr[= gd | distF ω] else 0) ≤
      ((survivingPos ω).card : ℝ≥0∞)⁻¹ := by
    rw [← Equiv.sum_comp goodDigestEquiv.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single pos]
    · calc ∑ b : BgsChoice,
              (if decide ((goodDigestEquiv.symm (pos, b)).htPos = pos) = true then
                Pr[= goodDigestEquiv.symm (pos, b) | distF ω] else 0)
          ≤ ∑ _b : BgsChoice, (((survivingPos ω).card * Fintype.card BgsChoice : Nat) : ℝ≥0∞)⁻¹ := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [probOutput_distF ω hS (goodDigestEquiv.symm (pos, b))]
            split_ifs <;> first | exact le_rfl | exact bot_le
        _ = (Fintype.card BgsChoice : ℝ≥0∞) *
              (((survivingPos ω).card * Fintype.card BgsChoice : Nat) : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((survivingPos ω).card : ℝ≥0∞)⁻¹ := by
            have hB0 : (Fintype.card BgsChoice : ℝ≥0∞) ≠ 0 := by
              rw [card_bgsChoice]; unfold BGS_N0 BGS_NM BGS_NL; positivity
            rw [Nat.cast_mul, mul_comm ((survivingPos ω).card : ℝ≥0∞),
              ENNReal.mul_inv (Or.inl hB0) (Or.inl (ENNReal.natCast_ne_top _)),
              ← mul_assoc, ENNReal.mul_inv_cancel hB0 (ENNReal.natCast_ne_top _), one_mul]
    · intro p _ hp
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : (goodDigestEquiv.symm (p, b)).htPos ≠ pos := hp
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ pos) h
  refine hsum.trans ?_
  rw [ENNReal.ofReal_inv_of_pos (by unfold M_PR; positivity), ENNReal.ofReal_natCast]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hgood)

private theorem badHalfCasc_numeric_bound :
    (HT_INST : ℝ) * (Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹) / (14 : ℝ) ^ 72) ≤ ((2 : ℝ) ^ 136)⁻¹ := by
  have h13 : 13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹ ≤ 69 := by
    unfold LOAD_R97 M_PR; push_cast; norm_num
  have hexp69 : Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹) ≤ ((272 : ℝ) / 100) ^ 69 := by
    calc Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹)
        ≤ Real.exp 69 := Real.exp_le_exp.mpr h13
      _ = (Real.exp 1) ^ 69 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ ((272 : ℝ) / 100) ^ 69 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) 69
  calc (HT_INST : ℝ) * (Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹) / (14 : ℝ) ^ 72)
      ≤ (HT_INST : ℝ) * (((272 : ℝ) / 100) ^ 69 / (14 : ℝ) ^ 72) := by gcongr
    _ ≤ ((2 : ℝ) ^ 136)⁻¹ := by unfold HT_INST; push_cast; norm_num

theorem prob_badHalfCasc_sampleList_le (ω : Sec) (hgood : M_PR ≤ (survivingPos ω).card) :
    Pr[BadHalfCasc | sampleList (distF ω) LOAD_R97] ≤ ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) := by
  classical
  have hsub : Pr[BadHalfCasc | sampleList (distF ω) LOAD_R97] ≤
      ∑ pos : HTPos, Pr[fun t => 72 ≤ (t.filter fun gd => decide (gd.htPos = pos)).length |
        sampleList (distF ω) LOAD_R97] := by
    rw [probEvent_eq_ev_ind]
    simp_rw [probEvent_eq_ev_ind]
    rw [← expectedValue_finsetSum]
    refine expectedValue_mono _ fun t => ?_
    by_cases hhc : BadHalfCasc t
    · obtain ⟨pos, hpos⟩ := (badHalfCasc_iff_htPos t).mp hhc
      have hlen : 72 ≤ (histAt t (htPosToNat pos)).length := by
        by_contra hlt
        exact not_halfCasc2_of_length_le_71 (by omega) hpos
      have hlenEq : (histAt t (htPosToNat pos)).length =
          (t.filter fun gd => decide (gd.htPos = pos)).length := by
        unfold histAt
        rw [List.length_map]
        congr 1; refine List.filter_congr fun gd _ => ?_
        have hiff : gd.posNat = htPosToNat pos ↔ gd.htPos = pos :=
          ⟨fun h => htPosToFin_inj (Fin.ext h), fun h => by change htPosToNat gd.htPos = htPosToNat pos; rw [h]⟩
        simp only [hiff]
      rw [hlenEq] at hlen
      rw [ind_of hhc]
      calc (1 : ℝ≥0∞) = ind (72 ≤ (t.filter fun gd => decide (gd.htPos = pos)).length) := (ind_of hlen).symm
        _ ≤ ∑ p : HTPos, ind (72 ≤ (t.filter fun gd => decide (gd.htPos = p)).length) :=
            Finset.single_le_sum (f := fun p : HTPos => ind (72 ≤ (t.filter fun gd => decide (gd.htPos = p)).length))
              (fun _ _ => bot_le) (Finset.mem_univ pos)
    · rw [ind_of_not hhc]; exact bot_le
  refine hsub.trans ?_
  calc ∑ pos : HTPos, Pr[fun t => 72 ≤ (t.filter fun gd => decide (gd.htPos = pos)).length |
          sampleList (distF ω) LOAD_R97]
      ≤ ∑ _pos : HTPos, ENNReal.ofReal (Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹) / (14 : ℝ) ^ 72) :=
        Finset.sum_le_sum fun pos _ =>
          prob_filter_ge_72_sampleList (distF ω) (fun gd => decide (gd.htPos = pos))
            (by unfold M_PR; positivity) (prob_htPos_distF_le ω hgood pos) LOAD_R97
    _ = (HT_INST : ℝ≥0∞) * ENNReal.ofReal (Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹) / (14 : ℝ) ^ 72) := by
        rw [Finset.sum_const, Finset.card_univ, card_htPos, nsmul_eq_mul]
    _ = ENNReal.ofReal ((HT_INST : ℝ) * (Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹) / (14 : ℝ) ^ 72)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) := ENNReal.ofReal_le_ofReal badHalfCasc_numeric_bound

theorem prob_badHalfCasc_detGame_le (E : Env) (adv : Adversary M167Sizes) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    (hgood : M_PR ≤ (survivingPos E.e).card) :
    Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤
      ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) := by
  classical
  have hline : ∀ r i, (Pfam E.e).line r i = r + (i : ZMod (2 ^ 96)) := fun _ _ => rfl
  have hr0 : ∀ r, Pr[= r | (Pfam E.e).r0Dist] = ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
    intro r; change Pr[= r | r0Dist] = _; rw [probOutput_r0Dist, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨hFM, hqt, _, hQq⟩ := detFMHyp_r97 (Pfam E.e) hline hr0 (Aof E adv Q) Q (2 ^ 40) hQ
  have htail := tail_cap_le_r97 hFM hqt hQq
  have hJ := detGame_eq_blind (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) R97_EARLY_CAP
  have hPr : ∀ q : Core G97 Message GoodDigest → Prop,
      Pr[q | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] =
        expectedValue (sampleList (Pfam E.e).dist (2 ^ 40)) (fun b =>
          expectedValue (sampleList (Pfam E.e).dist R97_EARLY_CAP) (fun e =>
            Pr[fun s => q s.core | R97.run (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) (R97.initSt b e)])) := by
    intro q
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, ev_bind]
    congr 1; funext b; rw [ev_bind]
    congr 1; funext e; rw [ev_bind, probEvent_eq_ev_ind]
    congr 1; funext s; rw [expectedValue_pure]
  have hper : ∀ b ∈ support (sampleList (Pfam E.e).dist (2 ^ 40)),
      ∀ e ∈ support (sampleList (Pfam E.e).dist R97_EARLY_CAP),
      Pr[fun s => BadHalfCasc s.core.sd | R97.run (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) (R97.initSt b e)] ≤
        Pr[fun s => R97_EARLY_CAP < s.core.early.length | R97.run (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) (R97.initSt b e)] +
          ind (BadHalfCasc (b ++ e)) := by
    intro b hb e he
    have hbl : b.length = 2 ^ 40 := sampleList_length_of_mem _ _ b hb
    have hel : e.length = R97_EARLY_CAP := sampleList_length_of_mem _ _ e he
    rw [probEvent_eq_ev_ind, probEvent_eq_ev_ind,
      ← ev_const (R97.run (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) (R97.initSt b e)) (ind (BadHalfCasc (b ++ e))),
      ← expectedValue_add]
    refine ev_le_support _ fun s hs => ?_
    by_cases hhc : BadHalfCasc s.core.sd
    · rw [ind_of hhc]
      by_cases hK : R97_EARLY_CAP < s.core.early.length
      · rw [ind_of hK]; exact le_self_add
      · obtain ⟨_, hI⟩ := run_inv (Pfam E.e) b e (Aof E adv Q) Q (2 ^ 40) (R97.initSt b e)
          (inv_init b e (2 ^ 40) (by omega)) s hs
        have hsd_sub : ∀ g ∈ s.core.sd, g ∈ b ++ e := by
          intro g hg
          rcases hI.core.hsd g hg with hbp | ⟨k, x, m, hek, _⟩
          · apply List.mem_append_left
            rw [← hI.hbase]
            exact List.mem_append_left _ (List.mem_reverse.mpr hbp)
          · apply List.mem_append_right
            have hk_lt : k < s.core.early.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hek; cases hek
            have heval := hI.hval k x m g hek (by omega)
            exact List.mem_of_getElem? heval
        rw [ind_of (badHalfCasc_mono hsd_sub hhc)]; exact le_add_self
    · rw [ind_of_not hhc]; exact bot_le
  have happ : 𝒮[sampleList (Pfam E.e).dist (2 ^ 40) >>= fun b =>
        sampleList (Pfam E.e).dist R97_EARLY_CAP >>= fun e => pure (b ++ e)] =
      𝒮[sampleList (distF E.e) LOAD_R97] := by
    have hadd : ∀ m n : Nat,
        𝒮[sampleList (distF E.e) m >>= fun b => sampleList (distF E.e) n >>= fun e => pure (b ++ e)] =
          𝒮[sampleList (distF E.e) (m + n)] := by
      intro m
      induction m with
      | zero => intro n; simp [sampleList]
      | succ m ih =>
        intro n
        rw [Nat.succ_add]
        show 𝒮[(distF E.e >>= fun x => sampleList (distF E.e) m >>= fun xs => pure (x :: xs)) >>= fun b =>
              sampleList (distF E.e) n >>= fun e => pure (b ++ e)] =
             𝒮[distF E.e >>= fun x => sampleList (distF E.e) (m + n) >>= fun xs => pure (x :: xs)]
        simp only [bind_assoc, pure_bind, List.cons_append]
        apply evalSPMF_bind_congr'; intro x
        have h1 := R97ProbBase.evalSPMF_bind_left (ih n) (fun ys => pure (x :: ys))
        simpa only [bind_assoc, pure_bind] using h1
    change 𝒮[sampleList (distF E.e) (2 ^ 40) >>= fun b =>
        sampleList (distF E.e) R97_EARLY_CAP >>= fun e => pure (b ++ e)] = _
    rw [← load_r97_eq]
    exact hadd (2 ^ 40) R97_EARLY_CAP
  calc Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]
      = expectedValue (sampleList (Pfam E.e).dist (2 ^ 40)) (fun b =>
          expectedValue (sampleList (Pfam E.e).dist R97_EARLY_CAP) (fun e =>
            Pr[fun s => BadHalfCasc s.core.sd | R97.run (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) (R97.initSt b e)])) := hPr _
    _ ≤ expectedValue (sampleList (Pfam E.e).dist (2 ^ 40)) (fun b =>
          expectedValue (sampleList (Pfam E.e).dist R97_EARLY_CAP) (fun e =>
            Pr[fun s => R97_EARLY_CAP < s.core.early.length | R97.run (Pfam E.e) (Aof E adv Q) Q (2 ^ 40) (R97.initSt b e)] +
              ind (BadHalfCasc (b ++ e)))) :=
        ev_le_support _ fun b hb => ev_le_support _ fun e he => hper b hb e he
    _ = Pr[fun c => R97_EARLY_CAP < c.early.length | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] +
          Pr[BadHalfCasc | sampleList (distF E.e) LOAD_R97] := by
        simp_rw [expectedValue_add]
        rw [hPr (fun c => R97_EARLY_CAP < c.early.length)]
        congr 1
        rw [probEvent_eq_ev_ind, ← ev_congr_S happ, ev_bind]
        congr 1; funext b; rw [ev_bind]; congr 1; funext e; rw [expectedValue_pure]
    _ ≤ ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) :=
        add_le_add htail (prob_badHalfCasc_sampleList_le E.e hgood)

/-! ### 4. Key-failure tail on `sampleEnv`: `Pr[|survivingPos| < M_PR] ≤ epsPR = 2^-160` -/

private theorem probEvent_true_pc {α : Type} (p : ProbComp α) : Pr[fun _ : α => True | p] = 1 := by
  rw [probEvent_eq_ev_ind]
  have h1 : (fun _ : α => ind True) = fun _ => (1 : ℝ≥0∞) := funext fun _ => ind_of trivial
  rw [h1, ev_const]

private theorem probEvent_false_pc {α : Type} (p : ProbComp α) : Pr[fun _ : α => False | p] = 0 := by
  rw [probEvent_eq_ev_ind]
  have h0 : (fun _ : α => ind False) = fun _ => (0 : ℝ≥0∞) := funext fun _ => ind_of_not not_false
  rw [h0, ev_const]

private theorem tsum_probOutput_pc {α : Type} (p : ProbComp α) : (∑' x : α, Pr[= x | p]) = 1 := by
  have h := ev_const p 1; simp only [expectedValue_def, mul_one] at h; exact h

private theorem probEvent_sampleVec_prefix (P : BitVec 256 → Prop) [DecidablePred P] :
    ∀ (R M : ℕ) (hR : R ≤ M),
      Pr[fun v : Fin M → BitVec 256 => ∀ i : Fin R, P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩) | sampleVec M] =
        (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) ^ R
  | 0, M, _ => by
    simp only [pow_zero]
    rw [show (fun _ : Fin M → BitVec 256 => ∀ i : Fin 0, P _) = fun _ => True by
      funext _; exact propext ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩]
    exact probEvent_true_pc _
  | R + 1, 0, hR => by omega
  | R + 1, M + 1, hR => by
    have hR' : R ≤ M := Nat.le_of_succ_le_succ hR
    have hsplit : ∀ (y : BitVec 256) (tail : Fin M → BitVec 256),
        (∀ i : Fin (R + 1), P (Fin.cons (α := fun _ => BitVec 256) y tail ⟨i.val, lt_of_lt_of_le i.isLt hR⟩)) ↔
          (P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) := by
      intro y tail; constructor
      · intro h
        refine ⟨by simpa using h 0, fun j => ?_⟩
        have hj := h j.succ
        have heq : (⟨j.succ.val, lt_of_lt_of_le j.succ.isLt hR⟩ : Fin (M + 1)) =
            (⟨j.val, lt_of_lt_of_le j.isLt hR'⟩ : Fin M).succ := rfl
        rw [heq, Fin.cons_succ] at hj; exact hj
      · rintro ⟨hy, ht⟩ i
        refine Fin.cases (by simpa using hy) (fun j => ?_) i
        have heq : (⟨j.succ.val, lt_of_lt_of_le j.succ.isLt hR⟩ : Fin (M + 1)) =
            (⟨j.val, lt_of_lt_of_le j.isLt hR'⟩ : Fin M).succ := rfl
        rw [heq, Fin.cons_succ]; exact ht j
    have hstep : sampleVec (M + 1) = (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)) := by
      conv_lhs => unfold sampleVec
    rw [hstep, probEvent_bind_eq_tsum]
    have hinner : ∀ y : BitVec 256,
        Pr[fun v : Fin (M + 1) → BitVec 256 => ∀ i : Fin (R + 1), P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩) |
          sampleVec M >>= fun tail => pure (Fin.cons (α := fun _ => BitVec 256) y tail)] =
        (if P y then (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) ^ R else 0) := by
      intro y
      rw [bind_pure_comp, probEvent_map]
      have heq : ((fun v : Fin (M + 1) → BitVec 256 =>
            ∀ i : Fin (R + 1), P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩)) ∘ Fin.cons (α := fun _ => BitVec 256) y) =
          (fun tail => P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) :=
        funext fun tail => propext (hsplit y tail)
      rw [heq]
      by_cases hy : P y
      · rw [if_pos hy]; simp only [hy, true_and]; exact probEvent_sampleVec_prefix P R M hR'
      · rw [if_neg hy]
        rw [show (fun tail : Fin M → BitVec 256 => P y ∧ ∀ j : Fin R, P (tail ⟨j.val, lt_of_lt_of_le j.isLt hR'⟩)) =
            fun _ => False from funext fun _ => propext (by simp [hy])]
        exact probEvent_false_pc _
    simp_rw [hinner]
    rw [pow_succ']
    calc ∑' y : BitVec 256, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
            (if P y then Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R else 0)
        = ∑' y : BitVec 256, (if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) *
            Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := tsum_congr fun y => by split_ifs <;> ring
      _ = (∑' y : BitVec 256, if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0) *
            Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := ENNReal.tsum_mul_right
      _ = Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
            Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ^ R := by rw [probEvent_eq_tsum_ite]

private theorem probEvent_sampleFn_forall {ι α : Type} [DecidableEq ι]
    (dflt : α) (dist : ProbComp α) (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    ∀ (xs : List ι), xs.Nodup →
      ∀ (T : Finset ι), (∀ w ∈ T, w ∈ xs) →
        Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) | sampleFn xs dflt dist] =
          ∏ w ∈ T, Pr[P w | dist]
  | [], _, T, hT => by
    have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by simpa using hT w hw
    subst hTe; simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    exact probEvent_true_pc _
  | x :: xs, hnd, T, hT => by
    rw [List.nodup_cons] at hnd; obtain ⟨_, hnd_xs⟩ := hnd
    have hstep : sampleFn (x :: xs) dflt dist =
        (dist >>= fun v => sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)) := rfl
    rw [hstep, probEvent_bind_eq_tsum]
    by_cases hxT : x ∈ T
    · set T' := T.erase x
      have hT' : ∀ w ∈ T', w ∈ xs := fun w hw => by
        have hne : w ≠ x := (Finset.mem_erase.mp hw).1
        rcases List.mem_cons.mp (hT w (Finset.mem_erase.mp hw).2) with rfl | hm
        · exact absurd rfl hne
        · exact hm
      have hinner : ∀ v : α,
          Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) |
            sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)] =
          if P x v then ∏ w ∈ T', Pr[P w | dist] else 0 := by
        intro v
        rw [bind_pure_comp, probEvent_map]
        have hiff : ∀ f : ι → α,
            (∀ w ∈ T, P w (Function.update f x v w)) ↔ (P x v ∧ ∀ w ∈ T', P w (f w)) := fun f => by
          constructor
          · intro h; refine ⟨by simpa using h x hxT, fun w hw => ?_⟩
            have hne : w ≠ x := (Finset.mem_erase.mp hw).1
            simpa [Function.update_of_ne hne] using h w (Finset.mem_erase.mp hw).2
          · rintro ⟨hx, ht⟩ w hw
            by_cases hwx : w = x
            · subst hwx; simpa using hx
            · simpa [Function.update_of_ne hwx] using ht w (Finset.mem_erase.mpr ⟨hwx, hw⟩)
        rw [show ((fun f : ι → α => ∀ w ∈ T, P w (f w)) ∘ fun f => Function.update f x v) =
            (fun f => P x v ∧ ∀ w ∈ T', P w (f w)) from funext fun f => propext (hiff f)]
        by_cases hv : P x v
        · rw [if_pos hv]; simp only [hv, true_and]; exact probEvent_sampleFn_forall dflt dist P xs hnd_xs T' hT'
        · rw [if_neg hv]
          rw [show (fun f : ι → α => P x v ∧ ∀ w ∈ T', P w (f w)) = fun _ => False from
            funext fun _ => propext (by simp [hv])]
          exact probEvent_false_pc _
      simp_rw [hinner]
      rw [← Finset.mul_prod_erase T (fun w => Pr[P w | dist]) hxT]
      calc ∑' v : α, Pr[= v | dist] * (if P x v then ∏ w ∈ T', Pr[P w | dist] else 0)
          = ∑' v : α, (if P x v then Pr[= v | dist] else 0) * ∏ w ∈ T', Pr[P w | dist] :=
              tsum_congr fun v => by split_ifs <;> ring
        _ = (∑' v : α, if P x v then Pr[= v | dist] else 0) * ∏ w ∈ T', Pr[P w | dist] := ENNReal.tsum_mul_right
        _ = Pr[P x | dist] * ∏ w ∈ T', Pr[P w | dist] := by rw [probEvent_eq_tsum_ite]
    · have hT' : ∀ w ∈ T, w ∈ xs := fun w hw => by
        have hne : w ≠ x := fun h => hxT (h ▸ hw)
        rcases List.mem_cons.mp (hT w hw) with rfl | hm
        · exact absurd rfl hne
        · exact hm
      have hinner : ∀ v : α,
          Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) |
            sampleFn xs dflt dist >>= fun f => pure (Function.update f x v)] =
          ∏ w ∈ T, Pr[P w | dist] := by
        intro v
        rw [bind_pure_comp, probEvent_map]
        have hiff : ∀ f : ι → α,
            (∀ w ∈ T, P w (Function.update f x v w)) ↔ (∀ w ∈ T, P w (f w)) := fun f =>
          forall₂_congr fun w hw => by
            have hne : w ≠ x := fun h => hxT (h ▸ hw)
            simp [Function.update_of_ne hne]
        rw [show ((fun f : ι → α => ∀ w ∈ T, P w (f w)) ∘ fun f => Function.update f x v) =
            (fun f => ∀ w ∈ T, P w (f w)) from funext fun f => propext (hiff f)]
        exact probEvent_sampleFn_forall dflt dist P xs hnd_xs T hT'
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_right, tsum_probOutput_pc dist, one_mul]

private theorem htSearchCap_eq_htMaxCtr (l : Fin 4) : htSearchCap M_WOTS l.val = htMaxCtr l.val := by
  unfold htSearchCap M_WOTS
  fin_cases l <;> decide

private def wLeafOf (l : Fin 4) (x : Nat) : WotsLeaf :=
  wotsLeafOfPos ⟨l.val, l.isLt⟩ (htPosToFin (repPos l.val x))

private theorem wotsLeafOfPos_eq_wLeafOf (l : Fin 4) (p : HTPos) :
    wotsLeafOfPos ⟨l.val, l.isLt⟩ (htPosToFin p) = wLeafOf l (posPref l.val p) := by
  rcases p with ⟨l0, l1, l2, l3⟩
  have h0 : l0.val < 992 := l0.isLt; have h1 : l1.val < 992 := l1.isLt
  have h2 : l2.val < 512 := l2.isLt; have h3 : l3.val < 416 := l3.isLt
  unfold wLeafOf wotsLeafOfPos htPosToFin
  congr 1
  · apply Fin.ext; dsimp only
    fin_cases l <;> simp only [htTree, htPosToNat, posPref, repPos, htBitOffset, htHeight] <;> omega
  · apply Fin.ext; dsimp only
    fin_cases l <;> simp only [htLeaf, htPosToNat, posPref, repPos, htBitOffset, htHeight] <;> omega

private theorem wLeafOf_inj (l : Fin 4) {x y : Nat} (hx : x < nL l.val) (hy : y < nL l.val)
    (heq : wLeafOf l x = wLeafOf l y) : x = y := by
  have ht : (wLeafOf l x).tree.val = (wLeafOf l y).tree.val := congrArg (fun w => w.tree.val) heq
  have hl : (wLeafOf l x).leaf.val = (wLeafOf l y).leaf.val := congrArg (fun w => w.leaf.val) heq
  fin_cases l <;>
    (simp only [wLeafOf, wotsLeafOfPos, htPosToFin, htTree, htLeaf, htPosToNat, repPos, htBitOffset, htHeight, nL, HT_INST]
       at hx hy ht hl; omega)

private def wotsFail (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (l : Fin 4) (x : Nat) : Bool :=
  (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
    (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (wotsRaw (wLeafOf l x)))).isNone

private def wotsFailCount (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (l : Fin 4) : Nat :=
  ((Finset.range (nL l.val)).filter fun x => wotsFail wotsRaw l x = true).card

private theorem lt_mpr_implies_wotsFailCount_ge (ω : Sec) (hlt : (survivingPos ω).card < M_PR) :
    ∃ l : Fin 4, prT l ≤ wotsFailCount ω.wotsRaw l := by
  classical
  have hpos_iff : ∀ p : HTPos, posOK ω p = true ↔ ∀ l : Fin 4, wotsFail ω.wotsRaw l (posPref l.val p) = false := by
    intro p; unfold posOK
    rw [decide_eq_true_eq]
    constructor
    · intro h l
      have hl := h ⟨l.val, l.isLt⟩
      unfold wotsFail; rw [← wotsLeafOfPos_eq_wLeafOf l p]
      unfold plantedWots at hl
      cases hfs : firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val) _ <;> simp [hfs] at hl ⊢
    · intro h l
      have hl := h ⟨l.val, l.isLt⟩
      unfold wotsFail at hl; rw [← wotsLeafOfPos_eq_wLeafOf ⟨l.val, l.isLt⟩ p] at hl
      unfold plantedWots
      cases hfs : firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val) _ <;> simp [hfs] at hl ⊢
  have hcard_layer : ∀ l : Fin 4,
      (Finset.univ.filter fun p : HTPos => wotsFail ω.wotsRaw l (posPref l.val p) = true).card ≤
        bwL l.val * wotsFailCount ω.wotsRaw l := fun l => by
    have hsub : (Finset.univ.filter fun p : HTPos => wotsFail ω.wotsRaw l (posPref l.val p) = true) ⊆
        ((Finset.range (nL l.val)).filter fun x => wotsFail ω.wotsRaw l x = true).biUnion
          (fun x => Finset.univ.filter fun p : HTPos => posPref l.val p = x) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_biUnion]
      exact ⟨posPref l.val p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (posPref_lt l.isLt p), hp.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
        (Finset.card_le_card fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact hp).trans
          (card_posPref_le l.val x l.isLt))
    unfold wotsFailCount; rw [Nat.mul_comm]; exact h1
  have hlost : HT_INST ≤ (survivingPos ω).card + ∑ l : Fin 4, bwL l.val * wotsFailCount ω.wotsRaw l := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset HTPos))
      (fun p : HTPos => posOK ω p = true)
    rw [Finset.card_univ, card_htPos] at hsplit
    have hsub : (Finset.univ.filter fun p : HTPos => ¬ posOK ω p = true) ⊆
        Finset.univ.biUnion fun l : Fin 4 =>
          Finset.univ.filter fun p : HTPos => wotsFail ω.wotsRaw l (posPref l.val p) = true := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      rw [hpos_iff] at hp; push Not at hp
      obtain ⟨l, hl⟩ := hp
      exact ⟨l, by cases hf : wotsFail ω.wotsRaw l (posPref l.val p) <;> simp [hf] at hl ⊢⟩
    have h2 : (Finset.univ.filter fun p : HTPos => ¬ posOK ω p = true).card ≤
        ∑ l : Fin 4, bwL l.val * wotsFailCount ω.wotsRaw l :=
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun l _ => hcard_layer l)
    change _ ≤ (Finset.univ.filter fun p : HTPos => posOK ω p = true).card + _
    omega
  by_contra hno; push Not at hno
  have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, bwL, prT] at hlost h0 h1 h2 h3
  have hok := mpr_loss_ok
  have hH : HT_INST = 209597759488 := rfl
  have hM : M_PR = 209076912225 := rfl
  omega

private def prExp' : Fin 4 → Nat
  | 0 => 164
  | 1 => 164
  | 2 => 164
  | 3 => 161

private theorem prob_wotsLeaf_fail (l : Fin 4) :
    Pr[fun v : Fin M_WOTS → BitVec 256 =>
        (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true |
        sampleVec M_WOTS] ≤ ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹) := by
  classical
  have hRM : htMaxCtr l.val ≤ M_WOTS := by
    rw [← htSearchCap_eq_htMaxCtr l]; exact htSearchCap_le M_WOTS l.val
  have hle : Pr[fun v : Fin M_WOTS → BitVec 256 =>
        (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true |
        sampleVec M_WOTS] ≤
      Pr[fun v : Fin M_WOTS → BitVec 256 =>
        ∀ i : Fin (htMaxCtr l.val), decodeHWots0 l.val (v ⟨i.val, lt_of_lt_of_le i.isLt hRM⟩) = none |
        sampleVec M_WOTS] := by
    refine probEvent_mono fun v _ hv i => ?_
    have hnone : firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v) = none :=
      Option.isNone_iff_eq_none.mp hv
    have hspec := (firstSome_none_spec (decodeHWots0 l.val) (htSearchCap M_WOTS l.val) _ hnone).1
    exact hspec i.val (by rw [htSearchCap_eq_htMaxCtr l]; exact i.isLt)
  refine hle.trans ?_
  rw [probEvent_sampleVec_prefix (fun a => decodeHWots0 l.val a = none) (htMaxCtr l.val) M_WOTS hRM]
  have hfm : Pr[fun a => decodeHWots0 l.val a = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      failMass (decodeHWotsTarget l.val 0) := (failMass_eq_probEvent (decodeHWotsTarget l.val 0)).symm
  rw [hfm, failMass_decodeHWotsTarget_zero_ofReal, ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := ht_range_fail l.val l.isLt
  rwa [one_div, inv_pow] at h

theorem prob_bad_key_sampleEnv_le (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnv (allDomain Q adv) adv] ≤
      ENNReal.ofReal PRTail.epsPR := by
  classical
  set D := allDomain Q adv
  have hstep1 : Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnv D adv] ≤
      ∑ l : Fin 4, Pr[fun E : Env => prT l ≤ wotsFailCount E.e.wotsRaw l | sampleEnv D adv] := by
    rw [probEvent_eq_ev_ind]
    simp_rw [probEvent_eq_ev_ind]
    rw [← expectedValue_finsetSum]
    refine expectedValue_mono _ fun E => ?_
    by_cases hlt : (survivingPos E.e).card < M_PR
    · obtain ⟨l, hl⟩ := lt_mpr_implies_wotsFailCount_ge E.e hlt
      rw [ind_of hlt]
      calc (1 : ℝ≥0∞) = ind (prT l ≤ wotsFailCount E.e.wotsRaw l) := (ind_of hl).symm
        _ ≤ ∑ l' : Fin 4, ind (prT l' ≤ wotsFailCount E.e.wotsRaw l') :=
            Finset.single_le_sum (f := fun l' : Fin 4 => ind (prT l' ≤ wotsFailCount E.e.wotsRaw l'))
              (fun _ _ => bot_le) (Finset.mem_univ l)
    · rw [ind_of_not hlt]; exact bot_le
  have hlayer : ∀ l : Fin 4,
      Pr[fun E : Env => prT l ≤ wotsFailCount E.e.wotsRaw l | sampleEnv D adv] ≤
        ENNReal.ofReal (((2 : ℝ) ^ prExp' l)⁻¹) := by
    intro l
    have hlaw : Pr[fun E : Env => prT l ≤ wotsFailCount E.e.wotsRaw l | sampleEnv D adv] =
        Pr[fun wotsRaw => prT l ≤ wotsFailCount wotsRaw l |
          sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := by
      have hcomp : Pr[fun E : Env => prT l ≤ wotsFailCount E.e.wotsRaw l | sampleEnv D adv] =
          Pr[fun wotsRaw => prT l ≤ wotsFailCount wotsRaw l | (fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] :=
        (probEvent_map (mx := sampleEnv D adv) (f := fun E : Env => E.e.wotsRaw)
          (q := fun wotsRaw => prT l ≤ wotsFailCount wotsRaw l)).symm
      rw [hcomp, probEvent_eq_ev_ind, probEvent_eq_ev_ind]
      exact ev_congr_S (sampleEnv_wotsRaw_law D adv) _
    rw [hlaw]
    set μ := sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
    have hunion : Pr[fun wotsRaw => prT l ≤ wotsFailCount wotsRaw l | μ] ≤
        ∑ S ∈ (Finset.range (nL l.val)).powersetCard (prT l),
          Pr[fun wotsRaw => ∀ x ∈ S, wotsFail wotsRaw l x = true | μ] := by
      rw [probEvent_eq_ev_ind]
      simp_rw [probEvent_eq_ev_ind]
      rw [← expectedValue_finsetSum]
      refine expectedValue_mono μ fun wotsRaw => ?_
      by_cases hk : prT l ≤ wotsFailCount wotsRaw l
      · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
        have hSm : S ∈ (Finset.range (nL l.val)).powersetCard (prT l) :=
          Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩
        have hS : ∀ x ∈ S, wotsFail wotsRaw l x = true := fun x hx => (Finset.mem_filter.mp (hSsub hx)).2
        rw [ind_of hk]
        calc (1 : ℝ≥0∞) = ind (∀ x ∈ S, wotsFail wotsRaw l x = true) := (ind_of hS).symm
          _ ≤ ∑ S' ∈ (Finset.range (nL l.val)).powersetCard (prT l),
                ind (∀ x ∈ S', wotsFail wotsRaw l x = true) :=
              Finset.single_le_sum (f := fun S' => ind (∀ x ∈ S', wotsFail wotsRaw l x = true))
                (fun _ _ => bot_le) hSm
      · rw [ind_of_not hk]; exact bot_le
    refine hunion.trans ?_
    have hSterm : ∀ S ∈ (Finset.range (nL l.val)).powersetCard (prT l),
        Pr[fun wotsRaw => ∀ x ∈ S, wotsFail wotsRaw l x = true | μ] ≤
          (ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹)) ^ (prT l) := by
      intro S hSm
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSm
      let T : Finset WotsLeaf := S.image (wLeafOf l)
      have hTcard : T.card = prT l := by
        rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
          wLeafOf_inj l (Finset.mem_range.mp (hSsub ha)) (Finset.mem_range.mp (hSsub hb)) hab), hScard]
      let Pfail : WotsLeaf → (Fin M_WOTS → BitVec 256) → Prop := fun _ v =>
        (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true
      have hev : (fun wotsRaw => ∀ x ∈ S, wotsFail wotsRaw l x = true) =
          (fun wotsRaw => ∀ w ∈ T, Pfail w (wotsRaw w)) := by
        funext wotsRaw; apply propext; constructor
        · intro h w hw
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
          exact h x hx
        · intro h x hx
          exact h (wLeafOf l x) (Finset.mem_image_of_mem _ hx)
      rw [hev, probEvent_sampleFn_forall (fun _ => 0) (sampleVec M_WOTS) Pfail (listWots D)
        (listWots_nodup D) T (fun w _ => mem_listWots_allDomain Q adv w)]
      calc ∏ w ∈ T, Pr[Pfail w | sampleVec M_WOTS]
          ≤ ∏ _w ∈ T, ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹) :=
            Finset.prod_le_prod' fun _ _ => prob_wotsLeaf_fail l
        _ = (ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹)) ^ prT l := by rw [Finset.prod_const, hTcard]
    refine (Finset.sum_le_sum hSterm).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    fin_cases l
    · change ((209597759488 : Nat).choose 80000 : ℝ) * (((2 : ℝ) ^ 23)⁻¹) ^ 80000 ≤ ((2 : ℝ) ^ 164)⁻¹
      exact tail_stirling_ratio (n := 209597759488) (k := 80000) (b := 23) (a := 15) (d := 16) (m := 11) (E := 164)
        (by decide) (by decide) (by decide) prTailRatio_0.1 prTailRatio_0.2.1 prTailRatio_0.2.2
    · change ((211288064 : Nat).choose 200 : ℝ) * (((2 : ℝ) ^ 23)⁻¹) ^ 200 ≤ ((2 : ℝ) ^ 164)⁻¹
      exact tail_stirling_ratio (n := 211288064) (k := 200) (b := 23) (a := 1) (d := 2) (m := 1) (E := 164)
        (by decide) (by decide) (by decide) prTailRatio_1.1 prTailRatio_1.2.1 prTailRatio_1.2.2
    · change ((212992 : Nat).choose 18 : ℝ) * (((2 : ℝ) ^ 30)⁻¹) ^ 18 ≤ ((2 : ℝ) ^ 164)⁻¹
      exact tail_num (n := 212992) (k := 18) (b := 30) (E := 164) prTailNat_2
    · change ((416 : Nat).choose 2 : ℝ) * (((2 : ℝ) ^ 92)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ 161)⁻¹
      exact tail_num (n := 416) (k := 2) (b := 92) (E := 161) prTailNat_3
  refine hstep1.trans ((Finset.sum_le_sum fun l _ => hlayer l).trans ?_)
  simp only [Fin.sum_univ_four, prExp']
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold PRTail.epsPR; norm_num

end ShrincsGolfCandidate.M167_2832.SecProjH
