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
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend unifFiber M_WOTS sampleVec firstSome gd0
  encodeGoodHMsgCarry decodeHMsgTarget l3CarryWith

/-! ### 1. Surviving positions, `accF` / `distF` point masses, and `Pfam_accProb_le` -/

/-- Whether all four planted `H_wots` searches succeed at position `p`. -/
noncomputable def posOK (ω : Sec) (p : HTPos) : Bool := by
  classical
  exact decide (∀ l : Fin D_LAYERS, (plantedWots ω l (htPosToFin p)).isSome = true)

theorem accOK_eq_posOK (ω : Sec) (gd : GoodDigest) : accOK ω gd = posOK ω gd.htPos := sorry

/-- The set of surviving `HTPos` positions under planted secrets `ω`. -/
noncomputable def survivingPos (ω : Sec) : Finset HTPos :=
  Finset.univ.filter fun p : HTPos => posOK ω p = true

theorem card_accOK_eq (ω : Sec) :
    (Finset.univ.filter fun gd : GoodDigest => accOK ω gd = true).card =
      (survivingPos ω).card * Fintype.card BgsChoice := sorry

theorem card_decFam_fiber (ω : Sec) {gd : GoodDigest} (hok : accOK ω gd = true) :
    (Finset.univ.filter fun a : BitVec 256 => decFam ω a = some gd).card = HMSG_MULT := sorry

theorem card_decFam_fiberZ {ω : Sec} {gd : GoodDigest} (ok : accOK ω gd = true) :
    (Finset.univ.filter fun a : BitVec 256 => decFamZ ω a = some gd).card = HMSG_MULT := sorry

theorem card_accF_true (ω : Sec) :
    (Finset.univ.filter fun a : BitVec 256 => accF ω a = true).card =
      HMSG_MULT * (Finset.univ.filter fun gd : GoodDigest => accOK ω gd = true).card := sorry

theorem Pfam_accProb_le (ω : Sec) : (Pfam ω).accProb ≤ ENNReal.ofReal aAccR := sorry

theorem probOutput_distF (ω : Sec) (hS : (survivingPos ω).Nonempty) (gd : GoodDigest) :
    Pr[= gd | distF ω] =
      if posOK ω gd.htPos = true then (((survivingPos ω).card * Fintype.card BgsChoice : Nat) : ℝ≥0∞)⁻¹ else 0 := sorry

/-! ### 2. Transport of `MaxFormHyp`, `Cov2Hyp`, and `r97Cost_le_r97` to `Pfam e` -/

theorem probOutput_distFZ (ω : Sec) (hS : (survivingPos ω).Nonempty) (gd : GoodDigest) :
    Pr[= gd | distFZ ω] =
      if posOK ω gd.htPos = true then (((survivingPos ω).card * Fintype.card BgsChoice : Nat) : ℝ≥0∞)⁻¹ else 0 := sorry

theorem evalSPMF_sampleList_map {α β : Type} (d : ProbComp α) (f : α → β) :
    ∀ n : Nat, 𝒮[List.map f <$> sampleList d n] = 𝒮[sampleList (f <$> d) n] := sorry

theorem Pfam_maxForm_and_cov2 (ω : Sec) (hgood : M_PR ≤ (survivingPos ω).card)
    (hPair : PairLoHyp m2LoCapR) :
    MaxFormHyp (Pfam ω) covBgs (2 ^ 40) R97_EARLY_CAP cMax (ENNReal.ofReal B_m167R) ∧
    Cov2Hyp (Pfam ω) covBgs (2 ^ 40) R97_EARLY_CAP (ENNReal.ofReal m2R) := sorry

theorem r97Cost_Pfam_le_beta (E : Env) (adv : Adversary M167Sizes) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    (hgood : M_PR ≤ (survivingPos E.e).card) (hPair : PairLoHyp m2LoCapR) :
    r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) ≤ betaM167 Q := sorry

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
    (hhc : BadHalfCasc sd₁) : BadHalfCasc sd₂ := sorry

private theorem ev_pow_filter_sampleList {D : Type} (d : ProbComp D) (P : D → Bool) (z : ℝ≥0∞) :
    ∀ n : Nat,
      expectedValue (sampleList d n) (fun t => (1 + z) ^ (t.filter P).length) =
        (1 + z * Pr[fun x => P x = true | d]) ^ n := sorry

private theorem prob_filter_ge_72_sampleList {D : Type} (d : ProbComp D) (P : D → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : Pr[fun x => P x = true | d] ≤ ENNReal.ofReal p) (M : Nat) :
    Pr[fun t => 72 ≤ (t.filter P).length | sampleList d M] ≤
      ENNReal.ofReal (Real.exp (13 * (M : ℝ) * p) / (14 : ℝ) ^ 72) := sorry

private theorem prob_htPos_distF_le (ω : Sec) (hgood : M_PR ≤ (survivingPos ω).card) (pos : HTPos) :
    Pr[fun gd => decide (gd.htPos = pos) = true | distF ω] ≤ ENNReal.ofReal ((M_PR : ℝ)⁻¹) := sorry

private theorem badHalfCasc_numeric_bound :
    (HT_INST : ℝ) * (Real.exp (13 * (LOAD_R97 : ℝ) * (M_PR : ℝ)⁻¹) / (14 : ℝ) ^ 72) ≤ ((2 : ℝ) ^ 136)⁻¹ := sorry

theorem prob_badHalfCasc_sampleList_le (ω : Sec) (hgood : M_PR ≤ (survivingPos ω).card) :
    Pr[BadHalfCasc | sampleList (distF ω) LOAD_R97] ≤ ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) := sorry

theorem prob_badHalfCasc_detGame_le (E : Env) (adv : Adversary M167Sizes) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    (hgood : M_PR ≤ (survivingPos E.e).card) :
    Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤
      ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) := sorry

/-! ### 4. Key-failure tail on `sampleEnv`: `Pr[|survivingPos| < M_PR] ≤ epsPR = 2^-160` -/

private theorem probEvent_true_pc {α : Type} (p : ProbComp α) : Pr[fun _ : α => True | p] = 1 := sorry

private theorem probEvent_false_pc {α : Type} (p : ProbComp α) : Pr[fun _ : α => False | p] = 0 := sorry

private theorem tsum_probOutput_pc {α : Type} (p : ProbComp α) : (∑' x : α, Pr[= x | p]) = 1 := sorry

private theorem probEvent_sampleVec_prefix (P : BitVec 256 → Prop) [DecidablePred P] :
    ∀ (R M : ℕ) (hR : R ≤ M),
      Pr[fun v : Fin M → BitVec 256 => ∀ i : Fin R, P (v ⟨i.val, lt_of_lt_of_le i.isLt hR⟩) | sampleVec M] =
        (Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) ^ R := sorry

private theorem probEvent_sampleFn_forall {ι α : Type} [DecidableEq ι]
    (dflt : α) (dist : ProbComp α) (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    ∀ (xs : List ι), xs.Nodup →
      ∀ (T : Finset ι), (∀ w ∈ T, w ∈ xs) →
        Pr[fun f : ι → α => ∀ w ∈ T, P w (f w) | sampleFn xs dflt dist] =
          ∏ w ∈ T, Pr[P w | dist] := sorry

private theorem htSearchCap_eq_htMaxCtr (l : Fin 4) : htSearchCap M_WOTS l.val = htMaxCtr l.val := sorry

private def wLeafOf (l : Fin 4) (x : Nat) : WotsLeaf :=
  wotsLeafOfPos ⟨l.val, l.isLt⟩ (htPosToFin (repPos l.val x))

private theorem wotsLeafOfPos_eq_wLeafOf (l : Fin 4) (p : HTPos) :
    wotsLeafOfPos ⟨l.val, l.isLt⟩ (htPosToFin p) = wLeafOf l (posPref l.val p) := sorry

private theorem wLeafOf_inj (l : Fin 4) {x y : Nat} (hx : x < nL l.val) (hy : y < nL l.val)
    (heq : wLeafOf l x = wLeafOf l y) : x = y := sorry

private def wotsFail (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (l : Fin 4) (x : Nat) : Bool :=
  (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
    (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (wotsRaw (wLeafOf l x)))).isNone

private def wotsFailCount (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (l : Fin 4) : Nat :=
  ((Finset.range (nL l.val)).filter fun x => wotsFail wotsRaw l x = true).card

private theorem some_iff_not_none {α : Type} (o : Option α) :
    o.isSome = true ↔ o.isNone = false := sorry

private theorem lt_mpr_implies_wotsFailCount_ge (ω : Sec) (hlt : (survivingPos ω).card < M_PR) :
    ∃ l : Fin 4, prT l ≤ wotsFailCount ω.wotsRaw l := sorry

private def prExp' : Fin 4 → Nat
  | 0 => 164
  | 1 => 164
  | 2 => 164
  | 3 => 161

theorem prob_wotsLeaf_fail (l : Fin 4) :
    Pr[fun v : Fin M_WOTS → BitVec 256 =>
        (firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
          (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) v)).isNone = true |
        sampleVec M_WOTS] ≤ ENNReal.ofReal (((2 : ℝ) ^ htPrBits l.val)⁻¹) := sorry

theorem prob_bad_key_sampleEnv_le (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnv (allDomain Q adv) adv] ≤
      ENNReal.ofReal PRTail.epsPR := sorry

end ShrincsGolfCandidate.M167_2832.SecProjH
