-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecProjO2Site

/-!
# `M167_2832` Lazy-Secret `revealStep` Tower Law & `H_msg`/`baseO` Factoring (`SecProjO2Factor.lean`)

Zero dependency on `Bgs4.Scheme`. Provides:
1. `vAgreeOn`, `l3CarryOf_congr_of_vAgreeOn`, `prSearch_congr`, `allowedAns_congr_disclosed`,
   and `canonicalParsedSig_congr_disclosed`.
2. `revealStep`, `initReveal`, `reveal_sampleRem_law`, `vAgreeOn_of_mem_support_sampleRem`,
   and `sampleFullSecrets_factor`.
3. `detachedFinalPure`, `tableDraw_split_H`, and `detachedWinSt_eq_factor` (factoring `H_msg`
   and lazy-reveal secrets out of `detachedWinSt Q adv`).
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract (queriedOn)
open ShrincsGolfCandidate.M167_2832.SecDetached
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] plantedSig canonicalParsedSig encodeCompactSig mkParsedSig fullOverlay
attribute [local irreducible] decodeHMsgTarget encodeGoodHMsgCarry decodeHWots0 decodeHWotsTarget decodeHWotsCarry
attribute [local irreducible] wireHMsg rAt rOfAns l3CarryOf l3CarryWith topTrialsM sampleTopRecord plantedWots

/-! ### 1. Disclosed-value agreement and congruence lemmas -/

/-- Agreement of two `CircuitVals` on every label satisfying predicate `P`. -/
def vAgreeOn (P : Label → Prop) (v₁ v₂ : CircuitVals) : Prop :=
  (∀ s, P (.inl s) → v₁.sv s = v₂.sv s) ∧ (∀ s, P (.inr s) → v₁.av s = v₂.av s)

theorem labelNode_congr_of_vAgreeOn {P : Label → Prop} {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn P v₁ v₂) {u : Label} (hu : P u) : labelNode v₁ u = labelNode v₂ u := by
  cases u with
  | inl s => exact congrArg seedNode (hv.1 s hu)
  | inr s => exact congrArg (siteRed s) (hv.2 s hu)

theorem l3CarryOf_congr_of_vAgreeOn {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v₁ v₂ : CircuitVals} (hv : vAgreeOn (Disclosed sd sw) v₁ v₂) :
    l3CarryOf v₁ = l3CarryOf v₂ := by
  funext lf3
  unfold l3CarryOf
  rw [labelNode_congr_of_vAgreeOn hv (disclosed_l3Top1Site sd sw),
      labelNode_congr_of_vAgreeOn hv (disclosed_l3Top0Site sd sw)]

theorem openingLabel_congr {P : Label → Prop} {v₁ v₂ : CircuitVals} (hv : vAgreeOn P v₁ v₂)
    (sp : Option L3Spine) {u : Label} (hu : P u) : openingLabel v₁ sp u = openingLabel v₂ sp u := by
  have same := labelNode_congr_of_vAgreeOn hv hu
  cases sp with
  | none => exact same
  | some w =>
    cases u with
    | inl s => exact same
    | inr s =>
      cases s with
      | htH l tr k j => simp only [openingLabel, same]
      | _ => exact same

theorem topInputs_of_disclosed {sd sw} {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn (Disclosed sd sw) v₁ v₂) : TopInputs.ofVals v₁ = TopInputs.ofVals v₂ := by
  unfold TopInputs.ofVals
  rw [labelNode_congr_of_vAgreeOn hv (show Disclosed sd sw (.inr l3IntervalSite) from Or.inl ⟨rfl, by decide⟩),
      labelNode_congr_of_vAgreeOn hv (show Disclosed sd sw (.inr l3Left6Site) from Or.inl ⟨rfl, by decide⟩),
      labelNode_congr_of_vAgreeOn hv (show Disclosed sd sw (.inr l3Left7Site) from Or.inl ⟨rfl, by decide⟩),
      labelNode_congr_of_vAgreeOn hv (disclosed_l3Top0Site sd sw)]

noncomputable def recordFrom (v : CircuitVals) := sampleTopRecord (.ofVals v) (initialTopRows v)

theorem recordFrom_congr {sd sw} {v₁ v₂ : CircuitVals}
    (hv : vAgreeOn (Disclosed sd sw) v₁ v₂) : recordFrom v₁ = recordFrom v₂ := by
  unfold recordFrom initialTopRows
  rw [topInputs_of_disclosed hv, hv.2 l3ParentSite (Or.inl ⟨rfl, by decide⟩),
    hv.2 l3Top1Site (disclosed_l3Top1Site sd sw)]

def recordSpine (r : TopRecord) (v : CircuitVals) : Option L3Spine :=
  match r.outcome with | .exhausted => none | .found a => some (a.spine (.ofVals v))

theorem recordSpine_congr {sd sw} {v₁ v₂ : CircuitVals} (r : TopRecord)
    (hv : vAgreeOn (Disclosed sd sw) v₁ v₂) : recordSpine r v₁ = recordSpine r v₂ := by
  simp only [recordSpine, topInputs_of_disclosed hv]

theorem spine_congr {m n : Nat} {ω₁ ω₂ : FullSecrets m n} {sd sw}
    (rec : ω₁.top = ω₂.top) (hv : vAgreeOn (Disclosed sd sw) ω₁.v ω₂.v) : ω₁.spine = ω₂.spine := by
  simp only [FullSecrets.spine, rec, topInputs_of_disclosed hv]

theorem topSibling_congr {sd sw} {v₁ v₂ : CircuitVals} (sp : Option L3Spine) (lf : Nat)
    (hv : vAgreeOn (Disclosed sd sw) v₁ v₂) : topSibling v₁ sp lf = topSibling v₂ sp lf := by
  unfold topSibling
  rw [openingLabel_congr hv sp (disclosed_l3Top0Site sd sw),
      openingLabel_congr hv sp (disclosed_l3Top1Site sd sw)]

theorem selectedCarry_congr {m n : Nat} {ω₁ ω₂ : FullSecrets m n} {sd sw}
    (rec : ω₁.top = ω₂.top) (hv : vAgreeOn (Disclosed sd sw) ω₁.v ω₂.v) :
    l3CarryWith ω₁.v ω₁.spine = l3CarryWith ω₂.v ω₂.spine := by
  funext lf
  rw [spine_congr rec hv]
  unfold l3CarryWith
  exact congrArg (fun u => (authTopStrip u).2) (topSibling_congr ω₂.spine lf hv)

theorem prSearch_congr {mFts mWots : Nat} {base₁ base₂ : Hash}
    {ω₁ ω₂ : FullSecrets mFts mWots}
    (hH : ∀ r m, base₁ (wireHMsg r m) = base₂ (wireHMsg r m))
    (hpm : ω₁.prfMsg = ω₂.prfMsg) (hw : ω₁.wotsRaw = ω₂.wotsRaw)
    (hc : l3CarryWith ω₁.v ω₁.spine = l3CarryWith ω₂.v ω₂.spine) (msg : Message) :
    ∀ n i,
      evalWithAnswerFn base₁ (prSearch ω₁ msg n i) = evalWithAnswerFn base₂ (prSearch ω₂ msg n i) ∧
      queriedOn base₁ (prSearch ω₁ msg n i) = queriedOn base₂ (prSearch ω₂ msg n i) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro i
    have hpsEq : ∀ gd, (plantedSig ω₁ msg i gd).isSome = (plantedSig ω₂ msg i gd).isSome := fun gd => by
      have hpw : ∀ l pos, plantedWots ω₁ l pos = plantedWots ω₂ l pos := fun l pos => by
        unfold plantedWots; rw [hw]
      have h1 := plantedSig_isSome_iff ω₁ msg i gd
      have h2 := plantedSig_isSome_iff ω₂ msg i gd
      simp_rw [hpw] at h1
      cases ha : (plantedSig ω₁ msg i gd).isSome <;> cases hb : (plantedSig ω₂ msg i gd).isSome
      · rfl
      · exact absurd (h1.mpr (h2.mp hb)) (by simp [ha])
      · exact absurd (h2.mpr (h1.mp ha)) (by simp [hb])
      · rfl
    have hq : wireHMsg (rAt (rOfAns (ω₁.prfMsg msg)) i) msg =
        wireHMsg (rAt (rOfAns (ω₂.prfMsg msg)) i) msg := by rw [hpm]
    have hans := (congrArg base₁ hq).trans (hH (rAt (rOfAns (ω₂.prfMsg msg)) i) msg)
    have hih := ih (i + 1)
    rw [prSearch_succ, prSearch_succ]
    change evalWithAnswerFn base₁
        (match decodeHMsgTarget (l3CarryWith ω₁.v ω₁.spine) (base₁ (wireHMsg (rAt (rOfAns (ω₁.prfMsg msg)) i) msg)) with
         | none => prSearch ω₁ msg n (i + 1)
         | some gd => if (plantedSig ω₁ msg i gd).isSome then pure (some (i, gd)) else prSearch ω₁ msg n (i + 1)) =
      evalWithAnswerFn base₂
        (match decodeHMsgTarget (l3CarryWith ω₂.v ω₂.spine) (base₂ (wireHMsg (rAt (rOfAns (ω₂.prfMsg msg)) i) msg)) with
         | none => prSearch ω₂ msg n (i + 1)
         | some gd => if (plantedSig ω₂ msg i gd).isSome then pure (some (i, gd)) else prSearch ω₂ msg n (i + 1)) ∧
      wireHMsg (rAt (rOfAns (ω₁.prfMsg msg)) i) msg :: queriedOn base₁
        (match decodeHMsgTarget (l3CarryWith ω₁.v ω₁.spine) (base₁ (wireHMsg (rAt (rOfAns (ω₁.prfMsg msg)) i) msg)) with
         | none => prSearch ω₁ msg n (i + 1)
         | some gd => if (plantedSig ω₁ msg i gd).isSome then pure (some (i, gd)) else prSearch ω₁ msg n (i + 1)) =
      wireHMsg (rAt (rOfAns (ω₂.prfMsg msg)) i) msg :: queriedOn base₂
        (match decodeHMsgTarget (l3CarryWith ω₂.v ω₂.spine) (base₂ (wireHMsg (rAt (rOfAns (ω₂.prfMsg msg)) i) msg)) with
         | none => prSearch ω₂ msg n (i + 1)
         | some gd => if (plantedSig ω₂ msg i gd).isSome then pure (some (i, gd)) else prSearch ω₂ msg n (i + 1))
    rw [hc, hans, hq]
    cases decodeHMsgTarget (l3CarryWith ω₂.v ω₂.spine) (base₂ (wireHMsg (rAt (rOfAns (ω₂.prfMsg msg)) i) msg)) with
    | none => exact ⟨hih.1, congrArg (List.cons _) hih.2⟩
    | some gd =>
      dsimp only
      rw [hpsEq gd]
      cases (plantedSig ω₂ msg i gd).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hih.1, congrArg (List.cons _) hih.2⟩
      · simp only [↓reduceIte]; exact ⟨rfl, rfl⟩

theorem signSearch_congr {m n : Nat} {base₁ base₂ : Hash} {ω₁ ω₂ : FullSecrets m n}
    (hH : ∀ r msg, base₁ (wireHMsg r msg) = base₂ (wireHMsg r msg))
    (salts : ω₁.prfMsg = ω₂.prfMsg) (ws : ω₁.wotsRaw = ω₂.wotsRaw) (rec : ω₁.top = ω₂.top)
    {sd sw} (hv : vAgreeOn (Disclosed sd sw) ω₁.v ω₂.v) (msg : Message) :
    evalWithAnswerFn base₁ (signSearch ω₁ msg) = evalWithAnswerFn base₂ (signSearch ω₂ msg) ∧
    queriedOn base₁ (signSearch ω₁ msg) = queriedOn base₂ (signSearch ω₂ msg) := by
  simp only [signSearch, rec]
  cases ho : ω₂.top.outcome with
  | exhausted => exact ⟨rfl,rfl⟩
  | found a => exact prSearch_congr hH salts ws (selectedCarry_congr rec hv) msg M_FTS 0

private theorem disclosed_honestMsgChild_of_signed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    {w : WotsLeaf} (hw : (sw w).isSome) (b : Fin 2) :
    Disclosed sd sw (.inr (honestMsgChild w b)) := by
  obtain ⟨gd, hgd, heq⟩ := hcons.toDigest w hw
  have hgd_hist : gd.bgs ∈ histAt sd (htPosToFin gd.htPos).val :=
    mem_histAt_iff.mpr ⟨gd, hgd, rfl, rfl⟩
  unfold honestMsgChild
  split_ifs with h0
  · left
    have hposLt : w.tree.val * 1024 + w.leaf.val < 2 ^ H_TOTAL := by
      have h1 := w.tree.isLt; have h2 := w.leaf.isLt
      simp only [htTreeBits, htHeight, h0, H_TOTAL] at h1 h2 ⊢; omega
    have hposEq : (⟨w.tree.val * 1024 + w.leaf.val, hposLt⟩ : Fin (2 ^ H_TOTAL)) = htPosToFin gd.htPos := by
      apply Fin.ext
      have htr : w.tree.val = htTree 0 (htPosToFin gd.htPos).val := by
        have := congrArg (fun x : WotsLeaf => x.tree.val) heq; simpa [wotsLeafOfPos, h0] using this
      have hlf : w.leaf.val = htLeaf 0 (htPosToFin gd.htPos).val := by
        have := congrArg (fun x : WotsLeaf => x.leaf.val) heq; simpa [wotsLeafOfPos, h0] using this
      dsimp only; rw [htr, hlf]
      simp only [htTree, htLeaf, htBitOffset, htHeight]; omega
    rw [hposEq]
    refine ⟨gd.bgs, hgd_hist, ?_⟩
    have hu : gd.bgs.uInit.val < 16 := gd.bgs.uInit.isLt
    have hb : b.val < 2 := b.isLt
    have hdiv : gd.bgs.uInit.val / 8 = 0 ∨ gd.bgs.uInit.val / 8 = 1 := by omega
    have hb0 : b.val = 0 ∨ b.val = 1 := by omega
    change gd.bgs.uInit.val / 8 = b.val ∨ siblingIdx (gd.bgs.uInit.val / 8) = b.val
    rcases hdiv with h | h <;> rcases hb0 with hb' | hb' <;> (rw [h, hb']; decide)
  · set prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    have hswPrev : (sw (wotsLeafOfPos prevL (htPosToFin gd.htPos))).isSome = true := hcons.ofDigest gd hgd prevL
    have hchild : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val =
        (wotsLeafOfPos prevL (htPosToFin gd.htPos)).tree.val := by
      have htr : w.tree.val = htTree w.l.val (htPosToFin gd.htPos).val := by
        have := congrArg (fun x : WotsLeaf => x.tree.val) heq; simpa [wotsLeafOfPos] using this
      have hlf : w.leaf.val = htLeaf w.l.val (htPosToFin gd.htPos).val := by
        have := congrArg (fun x : WotsLeaf => x.leaf.val) heq; simpa [wotsLeafOfPos] using this
      rw [htr, hlf]
      have hk3 : prevL.val < 3 := by dsimp [prevL]; have := w.l.isLt; unfold D_LAYERS at this; omega
      have hsucc : prevL.val + 1 = w.l.val := by dsimp [prevL]; omega
      rw [← hsucc]
      exact htTree_succ_mul_add_leaf hk3 (htPosToFin gd.htPos).val
    have hHgt : 1 < htHeight prevL.val := by
      have hk3 : prevL.val < 3 := by dsimp [prevL]; have := w.l.isLt; unfold D_LAYERS at this; omega
      rcases prevL with ⟨_ | _ | _ | n, _⟩ <;> simp [htHeight] at hk3 ⊢
    have hsub : htHeight prevL.val - 1 = (htHeight prevL.val - 2) + 1 := by omega
    -- `htTreeLabel prevL childTr (htHeight prevL - 1) b` is `.htH prevL childTr (htHeight prevL - 2) b`
    have hlEq : htTreeLabel prevL
          ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val,
            by rw [hchild]; exact (wotsLeafOfPos prevL (htPosToFin gd.htPos)).tree.isLt⟩
          (htHeight prevL.val - 1) b.val (Nat.sub_le _ _)
          (by rw [show htHeight prevL.val - (htHeight prevL.val - 1) = 1 by omega]; simpa using b.isLt) =
        .htH prevL (wotsLeafOfPos prevL (htPosToFin gd.htPos)).tree
          ⟨htHeight prevL.val - 2, by omega⟩
          ⟨b.val, by rw [show htHeight prevL.val - 1 - (htHeight prevL.val - 2) = 1 by omega]; simpa using b.isLt⟩ := by
      have hfn : ∀ (tr₁ tr₂ : Fin (2 ^ htTreeBits prevL.val)) (lvl : Nat) (hl : lvl ≤ htHeight prevL.val)
          (hi : b.val < 2 ^ (htHeight prevL.val - lvl)) (k : Nat) (hk : k < htHeight prevL.val),
          tr₁ = tr₂ → (hlvl : lvl = k + 1) →
          htTreeLabel prevL tr₁ lvl b.val hl hi =
            .htH prevL tr₂ ⟨k, hk⟩ ⟨b.val, by rw [show htHeight prevL.val - 1 - k = htHeight prevL.val - lvl by omega]; exact hi⟩ := by
        rintro tr₁ tr₂ lvl hl hi k hk rfl rfl; rfl
      exact hfn _ _ _ _ _ (htHeight prevL.val - 2) (by omega) (Fin.ext hchild) hsub
    rw [hlEq]
    right
    refine ⟨(wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf, hswPrev, ?_⟩
    have hlfLt : (wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.val < 2 ^ htHeight prevL.val :=
      (wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.isLt
    have hpow : 2 ^ htHeight prevL.val = 2 * 2 ^ (htHeight prevL.val - 2 + 1) := by
      rw [← pow_succ', show htHeight prevL.val - 2 + 1 + 1 = htHeight prevL.val by omega]
    have hdivLt : (wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.val / 2 ^ (htHeight prevL.val - 2 + 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    have hbLt : b.val < 2 := b.isLt
    by_cases he : (wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.val / 2 ^ (htHeight prevL.val - 2 + 1) = b.val
    · exact Or.inl he
    · right
      refine ⟨by dsimp only; omega, ?_⟩
      have hd01 : (wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.val / 2 ^ (htHeight prevL.val - 2 + 1) = 0 ∨
          (wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.val / 2 ^ (htHeight prevL.val - 2 + 1) = 1 := by
        generalize (wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.val / 2 ^ (htHeight prevL.val - 2 + 1) = q at hdivLt ⊢
        omega
      have hb01 : b.val = 0 ∨ b.val = 1 := by omega
      change siblingIdx ((wotsLeafOfPos prevL (htPosToFin gd.htPos)).leaf.val / 2 ^ (htHeight prevL.val - 2 + 1)) = b.val
      rcases hd01 with hd | hd <;> rcases hb01 with hb | hb <;>
        (rw [hd, hb] at he ⊢; first | exact absurd rfl he | decide)

private theorem disclosed_auth0Site_of_signed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {w : WotsLeaf} (hw : (sw w).isSome) :
    Disclosed sd sw (.inr (auth0Site w)) := by
  unfold auth0Site
  exact ⟨w.leaf, hw, Or.inr rfl⟩

theorem allowedAns_congr_disclosed {mFts mWots : Nat}
    {ω₁ ω₂ : FullSecrets mFts mWots} {st : DetState}
    (hcons : SignedConsistent st.sd st.sw) (hw : ω₁.wotsRaw = ω₂.wotsRaw)
    (rec : ω₁.top = ω₂.top) (hv : vAgreeOn (Disclosed st.sd st.sw) ω₁.v ω₂.v) (q : Query) :
    allowedAns ω₁ st q = allowedAns ω₂ st q := by
  classical
  unfold allowedAns
  cases frame q with
  | some sxs =>
    rcases sxs with ⟨s, xs⟩
    dsimp only
    by_cases hall : ∀ u ∈ parents s, Disclosed st.sd st.sw u
    · have hmap : (parents s).map (labelNode ω₁.v) = (parents s).map (labelNode ω₂.v) :=
        List.map_congr_left fun u hu => labelNode_congr_of_vAgreeOn hv (hall u hu)
      have hds : Disclosed st.sd st.sw (.inr s) := disclosed_of_parents st.sd st.sw s hall
      simp only [hall, if_true, framedRow]
      by_cases searched : s = l3ParentSite ∨ s = l3Top1Site
      · simp only [searched, if_true, rec]
      · simp only [searched, if_false]
        by_cases root : s = topRootSite
        · subst s
          simp only [if_true, rec]
          cases out : ω₂.top.outcome with
          | exhausted => rfl
          | found a =>
            simp only [canonicalQuery_topRoot', topInputs_of_disclosed hv, hv.2 _ hds]
            by_cases hq : q = wireH 3 0 0 8 (TopInputs.ofVals ω₂.v).left (merkleNodeOf a.rightRaw)
            · simp only [if_pos hall, if_pos hq]
              all_goals exact (if_pos hq).symm
            · simp only [if_pos hall, if_neg hq]
              all_goals exact (if_neg hq).symm
        · simp only [root, if_false, hmap, hv.2 s hds]
    · simp only [hall, if_false]
  | none =>
    cases wotsFrame q with
    | none => rfl
    | some wf =>
      rcases wf with ⟨w, c, lt, rt⟩
      dsimp only
      by_cases hsw : (st.sw w).isSome = true
      · have hpair : honestMsgPair ω₁.v w = honestMsgPair ω₂.v w := by
          unfold honestMsgPair
          rw [labelNode_congr_of_vAgreeOn hv (disclosed_honestMsgChild_of_signed hcons hsw 0),
              labelNode_congr_of_vAgreeOn hv (disclosed_honestMsgChild_of_signed hcons hsw 1)]
        have hcar : auth0CarryOf ω₁.v w = auth0CarryOf ω₂.v w := by
          unfold auth0CarryOf
          rw [labelNode_congr_of_vAgreeOn hv (disclosed_auth0Site_of_signed hsw)]
        simp only [hpair, hcar, hw]
      · rw [dif_neg (fun h => hsw h.1), dif_neg (fun h => hsw h.1)]

theorem canonicalParsedSig_congr_disclosed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) (r : RVal) (ctrs : Fin D_LAYERS → Nat)
    (sp : Option L3Spine) (hgd : gd ∈ sd)
    (hsw : ∀ l : Fin D_LAYERS, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l))
    {v₁ v₂ : CircuitVals} (hv : vAgreeOn (Disclosed sd sw) v₁ v₂) :
    canonicalParsedSig v₁ gd cws r ctrs sp = canonicalParsedSig v₂ gd cws r ctrs sp := by
  have hgd_hist : gd.bgs ∈ histAt sd (htPosToFin gd.htPos).val :=
    mem_histAt_iff.mpr ⟨gd, hgd, rfl, rfl⟩
  have htop : canonicalAuthTopRem v₁ gd sp = canonicalAuthTopRem v₂ gd sp :=
    congrArg (fun u => (authTopStrip u).1) (topSibling_congr sp gd.lf3.val hv)
  have ha0 : ∀ l : Fin D_LAYERS,
      labelNode v₁ (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos)))) =
      labelNode v₂ (.inr (auth0Site (wotsLeafOfPos l (htPosToFin gd.htPos)))) := fun l =>
    labelNode_congr_of_vAgreeOn hv (disclosed_auth0Site_of_signed (by rw [hsw l]; rfl))
  have hbgs1 : canonicalBgsStep1 v₁ gd = canonicalBgsStep1 v₂ gd := by
    unfold canonicalBgsStep1
    apply labelNode_congr_of_vAgreeOn hv
    have hlem : ∀ (st : Nat) (hst : st ≤ capL 2), capL 2 - bgsWordL gd.bgs ⟨2, by decide⟩ ≤ st →
        Disclosed sd sw (bgsLeafLabel11 (htPosToFin gd.htPos)
          ⟨gd.owner 11, by simpa [bgsNumOwners] using gd_owner_lt gd 11⟩ gd.leaf11 st hst) := by
      have ho : bgsOwner gd.bgs ⟨11, by decide⟩ =
          ownerOf ⟨11, by decide⟩ ⟨gd.owner 11, by simpa [bgsNumOwners] using gd_owner_lt gd 11⟩ :=
        bgsOwner_eq_ownerOf gd ⟨11, by decide⟩
      have hle : bgsWordL gd.bgs ⟨2, by decide⟩ ≤ capL 2 := rLDigit_le gd.bgs.rk11 ⟨2, by decide⟩
      intro st hst hge
      cases st with
      | zero =>
        unfold bgsLeafLabel11; dsimp only [Disclosed]
        exact ⟨gd.bgs, hgd_hist, ho, rfl, by omega⟩
      | succ k =>
        unfold bgsLeafLabel11; dsimp only [Disclosed]
        refine ⟨gd.bgs, hgd_hist, ho, ?_⟩
        split_ifs
        · exact Or.inl rfl
        · exact ⟨rfl, by omega⟩
    exact hlem _ (Nat.sub_le _ _) (by change capL 2 - bgsWordL gd.bgs ⟨2, by decide⟩ ≤ capL 2 - bgsWordL gd.bgs ⟨2, by decide⟩; exact le_rfl)
  have hbgsE : canonicalBgsEdges v₁ gd = canonicalBgsEdges v₂ gd := by
    unfold canonicalBgsEdges
    refine List.flatMap_congr fun ri _ => ?_
    unfold canonicalBgsRoundEdges
    refine List.map_congr_left fun d _ => ?_
    apply labelNode_congr_of_vAgreeOn hv
    have ho : bgsOwner gd.bgs ri = ownerOf ri ⟨gd.owner ri.val, gd_owner_lt_bgsNumOwners gd ri.val⟩ :=
      bgsOwner_eq_ownerOf gd ri
    by_cases h11 : ri.val = 11
    · have hri : ri = ⟨11, by decide⟩ := Fin.ext h11
      subst hri
      have hd2 : d.val < 2 := d.isLt
      have hdig : (gd.roundDigits 11).getD d.val 0 = bgsWordL gd.bgs ⟨d.val, by omega⟩ := rfl
      have hcap : bgsRoundCap 11 d.val = capL d.val := by simp [bgsRoundCap]
      have hle : bgsWordL gd.bgs ⟨d.val, by omega⟩ ≤ capL d.val := rLDigit_le gd.bgs.rk11 ⟨d.val, by omega⟩
      have hlf : gd.leaf 11 = gd.bgs.leaf11.val := rfl
      have hrl : bgsRoundL 11 = 2 := rfl
      have hlem : ∀ (st : Nat) (hst : st ≤ bgsRoundCap 11 d.val),
          capL d.val - bgsWordL gd.bgs ⟨d.val, by omega⟩ ≤ st →
          Disclosed sd sw (bgsEdgeLabel (htPosToFin gd.htPos) ⟨11, by decide⟩
            ⟨gd.owner 11, gd_owner_lt_bgsNumOwners gd 11⟩ d
            ⟨siblingIdx (gd.leaf 11 / 2 ^ (bgsRoundL 11 - 1 - d.val)),
              bgsOwnerSub_lt (by omega) (gd_leaf_lt gd 11)⟩ st hst) := by
        intro st hst hge
        cases st with
        | zero =>
          unfold bgsEdgeLabel; dsimp only
          by_cases hbot : d.val + 1 = bgsRoundL 11
          · rw [dif_pos hbot, dif_pos rfl]
            have hd1 : d.val = 1 := by simp [hrl] at hbot; omega
            refine ⟨gd.bgs, hgd_hist, ho, ?_⟩
            rw [if_pos rfl]
            right
            refine ⟨?_, ?_⟩
            · simp only [hlf, hrl, hd1, Nat.reduceSub, pow_zero, Nat.div_one]
            · have hfin : (⟨d.val, by omega⟩ : Fin 3) = ⟨1, by decide⟩ := Fin.ext hd1
              rw [hfin, hd1] at hle hge; omega
          · rw [dif_neg hbot]
            have hd0 : d.val = 0 := by simp [hrl] at hbot; omega
            simp only [Disclosed, ↓reduceDIte, show d.val + 1 ≠ 0 by omega, ↓reduceIte]
            refine ⟨gd.bgs, hgd_hist, ho, Or.inr ⟨?_, ?_⟩⟩
            · simp only [hlf, hrl, hd0, Nat.reduceSub, pow_one]
            · have hfin : (⟨d.val, by omega⟩ : Fin 3) = ⟨0, by decide⟩ := Fin.ext hd0
              rw [hfin, hd0] at hle hge; omega
        | succ k =>
          unfold bgsEdgeLabel; simp only [Disclosed, ↓reduceDIte]
          refine ⟨gd.bgs, hgd_hist, ho, Or.inr ⟨?_, ?_⟩⟩
          · simp only [hlf, hrl]
          · omega
      exact hlem _ (Nat.sub_le _ _) (by rw [hcap, hdig])
    · have hl11 : ri.val < 11 := by have := ri.isLt; unfold BGS_ROUNDS at this; omega
      have hd4 : d.val < 4 := by have := d.isLt; simp [bgsRoundL, h11] at this; exact this
      let lay11 : Fin 11 := ⟨ri.val, hl11⟩
      have hdig : (gd.roundDigits ri.val).getD d.val 0 = bgsWordGL gd.bgs lay11 ⟨d.val, hd4⟩ := by
        unfold GoodDigest.roundDigits bgsWordGL
        by_cases h0 : ri.val = 0
        · simp only [h0, ↓reduceIte, lay11, bgsWord0]; rfl
        · have hm : ri.val - 1 < 10 := by omega
          simp only [h0, h11, hm, ↓reduceDIte, ↓reduceIte, lay11, bgsWordM]; rfl
      have hle : bgsWordGL gd.bgs lay11 ⟨d.val, hd4⟩ ≤ bgsRoundCap ri.val d.val := by
        unfold bgsWordGL bgsRoundCap
        by_cases h0 : ri.val = 0
        · simp only [h0, ↓reduceIte, lay11]; exact r0Digit_le gd.bgs.rk0 ⟨d.val, hd4⟩
        · simp only [h0, h11, ↓reduceIte, lay11]; exact rMDigit_le (gd.bgs.rkM ⟨ri.val - 1, by omega⟩) ⟨d.val, hd4⟩
      have hlf : gd.leaf ri.val = (gd.bgs.leaves0 lay11).val := by
        unfold GoodDigest.leaf
        have hlt : ri.val < 11 := hl11
        simp only [hlt, ↓reduceDIte, lay11]; rfl
      have hrl : bgsRoundL ri.val = 4 := by simp [bgsRoundL, h11]
      have hlem : ∀ (st : Nat) (hst : st ≤ bgsRoundCap ri.val d.val),
          bgsRoundCap ri.val d.val - bgsWordGL gd.bgs lay11 ⟨d.val, hd4⟩ ≤ st →
          Disclosed sd sw (bgsEdgeLabel (htPosToFin gd.htPos) ri
            ⟨gd.owner ri.val, gd_owner_lt_bgsNumOwners gd ri.val⟩ d
            ⟨siblingIdx (gd.leaf ri.val / 2 ^ (bgsRoundL ri.val - 1 - d.val)),
              bgsOwnerSub_lt (by omega) (gd_leaf_lt gd ri.val)⟩ st hst) := by
        intro st hst hge
        cases st with
        | zero =>
          unfold bgsEdgeLabel; dsimp only
          by_cases hbot : d.val + 1 = bgsRoundL ri.val
          · rw [dif_pos hbot, dif_neg h11]
            have hd3 : d.val = 3 := by omega
            left
            refine ⟨gd.bgs, hgd_hist, ho, Or.inr ⟨?_, ?_⟩⟩
            · simp only [hlf, hrl, hd3, Nat.reduceSub, pow_zero, Nat.div_one]; rfl
            · have hfin : (⟨d.val, hd4⟩ : Fin 4) = ⟨3, by decide⟩ := Fin.ext hd3
              dsimp only [lay11] at hle hge ⊢
              rw [hfin, hd3] at hle hge; omega
          · rw [dif_neg hbot]
            simp only [Disclosed, dif_neg h11, show d.val + 1 ≠ 0 by omega, ↓reduceIte]
            left
            refine ⟨gd.bgs, hgd_hist, ho, Or.inr ⟨?_, ?_⟩⟩
            · simp only [hlf, hrl, show 4 - (d.val + 1) = 4 - 1 - d.val by omega]; rfl
            · have hsub : d.val + 1 - 1 = d.val := by omega
              have hfin : (⟨d.val + 1 - 1, by omega⟩ : Fin 4) = ⟨d.val, hd4⟩ := Fin.ext hsub
              dsimp only [lay11] at hle hge ⊢
              rw [hfin, hsub]; omega
        | succ k =>
          unfold bgsEdgeLabel; simp only [Disclosed, dif_neg h11]
          left
          refine ⟨gd.bgs, hgd_hist, ho, Or.inr ⟨?_, ?_⟩⟩
          · simp only [hlf, hrl]; rfl
          · omega
      exact hlem _ (Nat.sub_le _ _) (by rw [hdig])
  have hbgsM : canonicalBgsMerkle v₁ gd = canonicalBgsMerkle v₂ gd := by
    unfold canonicalBgsMerkle
    refine List.map_congr_left fun j _ => ?_
    apply labelNode_congr_of_vAgreeOn hv
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      simp only [bgsMerkleSite, bgsOwnerRootSite, pow_zero, Nat.div_one]
      left; exact ⟨gd.bgs, hgd_hist, Or.inr rfl⟩
    | succ k =>
      simp only [bgsMerkleSite]
      left; exact ⟨gd.bgs, hgd_hist, Or.inr rfl⟩
  have hhtAll : ∀ l : Fin D_LAYERS,
      canonicalHtChainsAll v₁ (htPosToFin gd.htPos) l (cws l) =
      canonicalHtChainsAll v₂ (htPosToFin gd.htPos) l (cws l) := fun l => by
    unfold canonicalHtChainsAll
    refine List.map_congr_left fun c _ => ?_
    apply labelNode_congr_of_vAgreeOn hv
    let wl := wotsLeafOfPos l (htPosToFin gd.htPos)
    have hlem : ∀ (st : Nat) (hst : st ≤ htW l.val - 1), htW l.val - 1 - wotsNat (cws l) c.val ≤ st →
        Disclosed sd sw (htChainLabel l wl.tree wl.leaf c st hst) := by
      intro st hst hge
      cases st with
      | zero =>
        unfold htChainLabel; dsimp only [Disclosed]
        exact ⟨ctrs l, cws l, hsw l, by omega⟩
      | succ k =>
        unfold htChainLabel; dsimp only [Disclosed]
        exact ⟨ctrs l, cws l, hsw l, by omega⟩
    exact hlem _ (Nat.sub_le _ _) le_rfl
  have hhtMid : ∀ (l : Fin D_LAYERS) (sp' : Option L3Spine),
      canonicalHtMidAuth v₁ (htPosToFin gd.htPos) l sp' = canonicalHtMidAuth v₂ (htPosToFin gd.htPos) l sp' :=
        fun l sp' => by
    unfold canonicalHtMidAuth
    refine List.map_congr_left fun j _ => ?_
    apply openingLabel_congr hv sp'
    simp only [htTreeLabel]
    right
    refine ⟨(wotsLeafOfPos l (htPosToFin gd.htPos)).leaf, ?_, Or.inr ⟨?_, rfl⟩⟩
    · have hweq : WotsLeaf.mk l (wotsLeafOfPos l (htPosToFin gd.htPos)).tree
          (wotsLeafOfPos l (htPosToFin gd.htPos)).leaf =
          wotsLeafOfPos l (htPosToFin gd.htPos) := rfl
      rw [hweq, hsw l]; rfl
    · unfold htMidAuthLen at j
      have hcases : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
      rcases hcases with h | h | h | h <;> (have := j.isLt; simp [h, htHeight] at this ⊢; omega)
  unfold canonicalParsedSig canonicalHtStep1 canonicalHtRestChains
  dsimp only
  simp only [htop, ha0, hbgs1, hbgsE, hbgsM, hhtAll, hhtMid]

/-! ### 2. Lazy reveal `revealStep`, `initReveal`, and exact tower laws for `sampleRem` -/

noncomputable def revealStep (D : Finset Query)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (sd' : List GoodDigest) (sw' : WotsLeaf → Option (Nat × WotsDigits))
    (v0 : CircuitVals) : ProbComp CircuitVals := by
  classical
  exact do
    let sv ← sampleFnOnto
      ((listSeed D).filter (fun s => decide (Disclosed sd' sw' (.inl s)) && !decide (Disclosed sd sw (.inl s))))
      v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOnto
      ((listSite D).filter (fun s => decide (Disclosed sd' sw' (.inr s)) && !decide (Disclosed sd sw (.inr s))))
      v0.av ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    return ⟨sv, av⟩

@[simp] theorem probFailure_revealStep (D : Finset Query)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (sd' : List GoodDigest) (sw' : WotsLeaf → Option (Nat × WotsDigits))
    (v0 : CircuitVals) :
    Pr[⊥ | revealStep D sd sw sd' sw' v0] = 0 := by
  classical
  simp [revealStep]

private theorem swap_reveal_helper {α β γ δ : Type}
    (mSk : ProbComp α) (mS1 : ProbComp β) (mS2 : β → ProbComp β)
    (mA1 : ProbComp γ) (mA2 : γ → ProbComp γ) (f : α → β → γ → ProbComp δ) :
    𝒮[mS1 >>= fun s1 => mA1 >>= fun a1 => mSk >>= fun sk => mS2 s1 >>= fun s2 => mA2 a1 >>= fun a2 => f sk s2 a2] =
      𝒮[mSk >>= fun sk => (mS1 >>= mS2) >>= fun s2 => (mA1 >>= mA2) >>= fun a2 => f sk s2 a2] := by
  simp only [bind_assoc]
  trans 𝒮[mS1 >>= fun s1 => mSk >>= fun sk => mA1 >>= fun a1 => mS2 s1 >>= fun s2 => mA2 a1 >>= fun a2 => f sk s2 a2]
  · apply evalSPMF_bind_congr' _; intro s1
    exact evalSPMF_bind_bind_swap mA1 mSk _
  · rw [evalSPMF_bind_bind_swap mS1 mSk _]
    apply evalSPMF_bind_congr' _; intro sk
    apply evalSPMF_bind_congr' _; intro s1
    exact evalSPMF_bind_bind_swap mA1 (mS2 s1) _

theorem reveal_sampleRem_law (D : Finset Query)
    {sd sd' : List GoodDigest} {sw sw' : WotsLeaf → Option (Nat × WotsDigits)}
    (hmono : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) (v0 : CircuitVals) :
    𝒮[revealStep D sd sw sd' sw' v0 >>= fun v1 => sampleRem D sd' sw' v1] =
      𝒮[sampleRem D sd sw v0] := by
  classical
  have hS := sampleFnOnto_split_filter (listSeed D) (listSeed_nodup D)
    (fun s => decide (Disclosed sd sw (.inl s)))
    (fun s => decide (Disclosed sd' sw' (.inl s)))
    (fun s hs => by simpa using hmono (.inl s) (of_decide_eq_true hs)) v0.sv ($ᵗ BitVec 128)
  have hA := sampleFnOnto_split_filter (listSite D) (listSite_nodup D)
    (fun s => decide (Disclosed sd sw (.inr s)))
    (fun s => decide (Disclosed sd' sw' (.inr s)))
    (fun s hs => by simpa using hmono (.inr s) (of_decide_eq_true hs)) v0.av ($ᵗ BitVec 256)
  unfold revealStep sampleRem
  simp only [bind_assoc, pure_bind]
  rw [swap_reveal_helper]
  apply evalSPMF_bind_congr' _; intro sk
  rw [← evalSPMF_bind_left hS]
  apply evalSPMF_bind_congr' _; intro sv
  rw [← evalSPMF_bind_left hA]

noncomputable def initReveal (D : Finset Query) : ProbComp CircuitVals := by
  classical
  exact do
    let sv ← sampleFnOnto ((listSeed D).filter (fun s => decide (Disclosed [] (fun _ => none) (.inl s))))
      (fun _ => 0) ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOnto ((listSite D).filter (fun s => decide (Disclosed [] (fun _ => none) (.inr s))))
      (fun _ => 0) ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    return ⟨sv, av⟩

theorem vAgreeOn_of_mem_support_sampleRem {D : Finset Query} {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {v0 : CircuitVals} {p : SecretKey × CircuitVals}
    (hp : p ∈ support (sampleRem D sd sw v0)) :
    vAgreeOn (Disclosed sd sw) p.2 v0 := by
  classical
  unfold sampleRem at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨sk, _, sv, hsv, av, hav, rfl⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · exact sampleFnOnto_apply_not_mem _ _ _ (by simp [List.mem_filter, hs]) hsv
  · exact sampleFnOnto_apply_not_mem _ _ _ (by simp [List.mem_filter, hs]) hav

private theorem swap_pair_out {α β γ δ ε ζ : Type}
    (m1 : ProbComp α) (m2 : ProbComp β) (m3 : ProbComp γ) (m4 : ProbComp δ) (m5 : ProbComp ε)
    (f : α → β → γ → δ → ε → ProbComp ζ) :
    𝒮[m1 >>= fun a => m2 >>= fun b => m3 >>= fun c => m4 >>= fun d => m5 >>= fun e => f a b c d e] =
      𝒮[m4 >>= fun d => m5 >>= fun e => m1 >>= fun a => m2 >>= fun b => m3 >>= fun c => f a b c d e] := by
  have h1 : ∀ a b, 𝒮[m3 >>= fun c => m4 >>= fun d => m5 >>= fun e => f a b c d e] =
      𝒮[m4 >>= fun d => m5 >>= fun e => m3 >>= fun c => f a b c d e] := fun a b => by
    rw [evalSPMF_bind_bind_swap m3 m4]
    apply evalSPMF_bind_congr' _; intro d
    exact evalSPMF_bind_bind_swap m3 m5 _
  have h2 : ∀ a, 𝒮[m2 >>= fun b => m3 >>= fun c => m4 >>= fun d => m5 >>= fun e => f a b c d e] =
      𝒮[m4 >>= fun d => m5 >>= fun e => m2 >>= fun b => m3 >>= fun c => f a b c d e] := fun a => by
    trans 𝒮[m2 >>= fun b => m4 >>= fun d => m5 >>= fun e => m3 >>= fun c => f a b c d e]
    · apply evalSPMF_bind_congr' _; intro b; exact h1 a b
    · rw [evalSPMF_bind_bind_swap m2 m4]
      apply evalSPMF_bind_congr' _; intro d
      exact evalSPMF_bind_bind_swap m2 m5 _
  trans 𝒮[m1 >>= fun a => m4 >>= fun d => m5 >>= fun e => m2 >>= fun b => m3 >>= fun c => f a b c d e]
  · apply evalSPMF_bind_congr' _; intro a; exact h2 a
  · rw [evalSPMF_bind_bind_swap m1 m4]
    apply evalSPMF_bind_congr' _; intro d
    exact evalSPMF_bind_bind_swap m1 m5 _

/-- Split the ordinary product basis, with no search random variables in it. -/
private theorem ordinary_factor {α : Type} (D : Finset Query)
    (k : SecretKey → CircuitVals → (Message → BitVec 256) →
        (WotsLeaf → Fin M_WOTS → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
      sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun salts =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun ws => k sk ⟨sv,av⟩ salts ws] =
    𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun salts =>
      sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun ws =>
      initReveal D >>= fun v0 => sampleRem D [] (fun _ => none) v0 >>= fun p => k p.1 p.2 salts ws] := by
  classical
  have hS0 : 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))] =
      𝒮[sampleFnOnto ((listSeed D).filter (fun s => decide (Disclosed [] (fun _ => none) (.inl s))))
          (fun _ => 0) ($ᵗ BitVec 128) >>= fun sv1 =>
        sampleFnOnto ((listSeed D).filter (fun s => !decide (Disclosed [] (fun _ => none) (.inl s))))
          sv1 ($ᵗ BitVec 128)] := by
    rw [← sampleFnOnto_const_eq_sampleFn]
    have h := sampleFnOnto_split_filter (listSeed D) (listSeed_nodup D)
      (fun _ => false) (fun s => decide (Disclosed [] (fun _ => none) (.inl s)))
      (fun _ hf => by cases hf) (fun _ => 0) ($ᵗ BitVec 128)
    simpa only [Bool.not_false, Bool.and_true, List.filter_true] using h
  have hA0 : 𝒮[sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      𝒮[sampleFnOnto ((listSite D).filter (fun s => decide (Disclosed [] (fun _ => none) (.inr s))))
          (fun _ => 0) ($ᵗ BitVec 256) >>= fun av1 =>
        sampleFnOnto ((listSite D).filter (fun s => !decide (Disclosed [] (fun _ => none) (.inr s))))
          av1 ($ᵗ BitVec 256)] := by
    rw [← sampleFnOnto_const_eq_sampleFn]
    have h := sampleFnOnto_split_filter (listSite D) (listSite_nodup D)
      (fun _ => false) (fun s => decide (Disclosed [] (fun _ => none) (.inr s)))
      (fun _ hf => by cases hf) (fun _ => 0) ($ᵗ BitVec 256)
    simpa only [Bool.not_false, Bool.and_true, List.filter_true] using h
  unfold initReveal sampleRem
  simp only [bind_assoc, pure_bind]
  rw [swap_pair_out]
  apply evalSPMF_bind_congr' _; intro prfMsg
  apply evalSPMF_bind_congr' _; intro wotsRaw
  symm
  rw [swap_reveal_helper]
  apply evalSPMF_bind_congr' _; intro sk
  rw [← evalSPMF_bind_left hS0]
  apply evalSPMF_bind_congr' _; intro sv
  rw [← evalSPMF_bind_left hA0]

private theorem erase_root_eq (L : List Site) (nd : L.Nodup) :
    L.erase topRootSite = L.filter (· != topRootSite) := by
  induction L with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : s = topRootSite
    · subst s
      simp only [List.erase_cons_head, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false]
      symm
      apply List.filter_eq_self.mpr
      intro x hx
      have ne : x ≠ topRootSite := fun he => fresh (he ▸ hx)
      simp [ne]
    · simp [List.erase_cons, List.filter_cons, eq, ih tail]

/-- Disclose the ordinary spine coordinates and the stopped top dictionary once,
before sampling any as-yet undisclosed labels. The root raw coordinate in v0 is
independent of this dictionary and only programs the selected root address. -/
noncomputable def initTopReveal (D : Finset Query) : ProbComp (CircuitVals × TopRecord) := do
  let v0 ← initReveal D
  let r ← recordFrom v0
  pure (v0,r)

theorem sampleFullSecrets_factor (D : Finset Query) :
    𝒮[sampleFullSecrets M_FTS M_WOTS D] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun salts =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun ws =>
        initTopReveal D >>= fun u => sampleRem D [] (fun _ => none) u.1 >>= fun p =>
        pure (⟨p.1,p.2,salts,ws,u.2⟩ : FullSecrets M_FTS M_WOTS)] := by
  classical
  let saltsD := sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wsD := sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
  let seeds := sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let one := ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let raw := sampleFn (nonRootSites D) 0 one
  let allRaw := sampleFn (listSite D) 0 one
  let skD := ($ᵗ SecretKey : ProbComp SecretKey)
  let emit := fun (sk : SecretKey) (v : CircuitVals) (salts : Message → BitVec 256)
      (ws : WotsLeaf → Fin M_WOTS → BitVec 256) => recordFrom v >>= fun r =>
        pure (⟨sk,v,salts,ws,r⟩ : FullSecrets M_FTS M_WOTS)
  trans 𝒮[saltsD >>= fun salts => wsD >>= fun ws => initReveal D >>= fun v0 =>
    sampleRem D [] (fun _ => none) v0 >>= fun p => emit p.1 p.2 salts ws]
  · rw [← ordinary_factor D emit]
    unfold sampleFullSecrets sampleFullSecretsForSk
    rw [swap_pair_out skD seeds raw saltsD wsD, swap_pair_out skD seeds allRaw saltsD wsD]
    apply evalSPMF_bind_congr' _; intro salts
    apply evalSPMF_bind_congr' _; intro ws
    apply evalSPMF_bind_congr' _; intro sk
    apply evalSPMF_bind_congr' _; intro sv
    let k := fun av => emit sk ⟨sv,av⟩ salts ws
    trans 𝒮[raw >>= fun av => one >>= fun z => k (Function.update av topRootSite z)]
    · apply evalSPMF_bind_congr' _; intro av
      change 𝒮[recordFrom ⟨sv,av⟩ >>= fun r => one >>= fun z =>
              pure (⟨sk,CircuitVals.withRoot ⟨sv,av⟩ z,salts,ws,r⟩ : FullSecrets M_FTS M_WOTS)] = _
      rw [evalSPMF_bind_bind_swap (recordFrom ⟨sv,av⟩) one]
      apply evalSPMF_bind_congr' _; intro z
      change _ = 𝒮[recordFrom (CircuitVals.withRoot ⟨sv,av⟩ z) >>= _]
      simp only [recordFrom, inputs_withRoot, initial_withRoot]
      simp only [CircuitVals.withRoot]
    · rw [evalSPMF_bind_bind_swap raw one]
      have split := sampleFn_erase (listSite D) (listSite_nodup D) 0 one topRootSite
        ((mem_listSite D _).mpr (mem_domSite_topRootSite D))
      rw [erase_root_eq _ (listSite_nodup D)] at split
      simpa only [raw, nonRootSites, bind_assoc, pure_bind] using (evalSPMF_bind_left split k).symm
  · unfold initTopReveal
    simp only [bind_assoc, pure_bind]
    apply evalSPMF_bind_congr' _; intro salts
    apply evalSPMF_bind_congr' _; intro ws
    apply evalSPMF_bind_congr' _; intro v0
    trans 𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p => recordFrom v0 >>= fun r =>
      pure (⟨p.1,p.2,salts,ws,r⟩ : FullSecrets M_FTS M_WOTS)]
    · apply bind_law_on_support; intro p hp
      dsimp only [emit]
      rw [recordFrom_congr (vAgreeOn_of_mem_support_sampleRem hp)]
    · exact evalSPMF_bind_bind_swap _ _ _

/-! ### 3. Splitting `H_msg` from `shared` (`detachedFinalPure`) -/

noncomputable def signStepDetPure (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (st : DetState) (msg : Message) : Option CompactSig × DetState :=
  let found := evalWithAnswerFn baseH (signSearch ω msg)
  let htrace := queriedOn baseH (signSearch ω msg)
  signFromFound ω { st with honestH := htrace ++ st.honestH } msg found

noncomputable def detachedQueryPure (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (st : DetState) (q : Query) : OracleComp World (BitVec 256 × DetState) :=
  match allowedAns ω st q with
  | some ans => pure (ans, st)
  | none =>
      if (hMsgFrame q).isSome then
        pure (baseH q, recordBadDet ω st q (baseH q))
      else do
        let y ← (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))
        pure (y, recordBadDet ω st q y)

noncomputable def detachedRunHashPure {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS) :
    OracleComp HashSpec α → DetState → OracleComp World (α × DetState) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st => detachedQueryPure baseH ω st q >>= fun p => recur p.1 p.2)

noncomputable def detachedInteractPure {α : Type} (baseH : Hash)
    (ω : FullSecrets M_FTS M_WOTS) :
    OracleComp (World + SigningSpec M167Sizes) α → Nat → Nat → DetState →
    OracleComp World (Option (α × Nat) × DetState) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQueryPure baseH ω st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else
            let p := signStepDetPure baseH ω st msg
            recur p.1 (rem - 1) (srem - 1) p.2)

noncomputable def detachedFinalPureWin (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary M167Sizes) : OracleComp World DetState := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteractPure baseH ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then pure st1
      else
        let (_, st2) ← detachedRunHashPure baseH ω
          (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

noncomputable def detachedFinalPure (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary M167Sizes) : OracleComp World DetState :=
  match ω.top.outcome with
  | .exhausted => pure initDetState
  | .found _ => detachedFinalPureWin baseH ω Q adv

theorem simulateQ_fixed_detachedQuery_eq_pure {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (st : DetState) (q : Query) :
    simulateQ (fixed base) (detachedQuery ω st q) =
      simulateQ (fixed base) (detachedQueryPure baseH ω st q) := by
  unfold detachedQuery detachedQueryPure
  cases allowedAns ω st q with
  | some ans => rfl
  | none =>
    by_cases hh : (hMsgFrame q).isSome
    · rw [if_pos hh]
      simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind, simulateQ_pure, hH q hh]
    · rw [if_neg hh]

theorem simulateQ_fixed_detachedRunHash_eq_pure {α : Type} {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (p : OracleComp HashSpec α) :
    ∀ st, simulateQ (fixed base) (detachedRunHash ω p st) =
      simulateQ (fixed base) (detachedRunHashPure baseH ω p st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st; rfl
  | query_bind q k ih =>
    intro st
    change simulateQ (fixed base) (detachedQuery ω st q >>= fun p => detachedRunHash ω (k p.1) p.2) =
      simulateQ (fixed base) (detachedQueryPure baseH ω st q >>= fun p => detachedRunHashPure baseH ω (k p.1) p.2)
    rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedQuery_eq_pure hH]
    exact bind_congr fun p => ih p.1 p.2

theorem simulateQ_fixed_detachedInteract_eq_pure {α : Type} {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, simulateQ (fixed base) (detachedInteract ω p rem srem st) =
      simulateQ (fixed base) (detachedInteractPure baseH ω p rem srem st) := by
  have hHw : ∀ r m, base (wireHMsg r m) = baseH (wireHMsg r m) :=
    fun r m => hH _ (by rw [hMsgFrame_wireHMsg]; rfl)
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; rfl
  | query_bind q k ih =>
    intro rem srem st
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change simulateQ (fixed base) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract ω (k x) rem srem st) =
          simulateQ (fixed base) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteractPure baseH ω (k x) rem srem st)
        rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun x => ih x rem srem st
      | inr hq =>
        change simulateQ (fixed base) (if rem = 0 then pure (none, st) else
            detachedQuery ω st hq >>= fun p => detachedInteract ω (k p.1) (rem - 1) srem p.2) =
          simulateQ (fixed base) (if rem = 0 then pure (none, st) else
            detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure baseH ω (k p.1) (rem - 1) srem p.2)
        split_ifs
        · rfl
        · rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedQuery_eq_pure hH]
          exact bind_congr fun p => ih p.1 (rem - 1) srem p.2
    | inr msg =>
      change simulateQ (fixed base) (if rem = 0 ∨ srem = 0 then pure (none, st) else
          signStepDet ω st msg >>= fun p => detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2) =
        simulateQ (fixed base) (if rem = 0 ∨ srem = 0 then pure (none, st) else
          let p := signStepDetPure baseH ω st msg
          detachedInteractPure baseH ω (k p.1) (rem - 1) (srem - 1) p.2)
      split_ifs
      · rfl
      · rw [simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        have hsp : signStepDetFixed ω base st msg = signStepDetPure baseH ω st msg := by
          unfold signStepDetFixed signStepDetPure
          cases out : ω.top.outcome with
          | exhausted => rw [signSearch, out]; rfl
          | found a =>
            rw [signSearch, out]
            have hc := prSearch_congr (ω₁ := ω) (ω₂ := ω) hHw rfl rfl rfl msg M_FTS 0
            rw [hc.1, hc.2]
        rw [hsp]
        exact ih _ (rem - 1) (srem - 1) _

theorem simulateQ_fixed_detachedFinal_eq_pure {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary M167Sizes) :
    simulateQ (fixed base) (detachedFinal ω Q adv) =
      simulateQ (fixed base) (detachedFinalPure baseH ω Q adv) := by
  cases out : ω.top.outcome with
  | exhausted => simp only [detachedFinal, detachedFinalPure, out]
  | found a =>
    rw [detachedFinal, detachedFinalPure, out, detachedFinalWin, detachedFinalPureWin]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedInteract_eq_pure hH]
    refine bind_congr fun r => ?_
    rcases r with ⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩
    · rfl
    · rfl
    · dsimp only
      split_ifs
      · rfl
      · rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedRunHash_eq_pure hH]

private theorem footprint_detachedFinalPureWin_subset (baseH : Hash)
    (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (detachedFinalPureWin baseH ω Q adv) ⊆
      (allDomain Q adv).filter (fun q => (hMsgFrame q).isNone) := by
  have hrun : ∀ {α : Type} (p : OracleComp HashSpec α) st,
      footprint (detachedRunHashPure baseH ω p st) ⊆
        (footprint (liftM p : OracleComp World α)).filter (fun r => (hMsgFrame r).isNone) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => intro st; simp [detachedRunHashPure]
    | query_bind q k ih =>
      intro st r hr
      change r ∈ footprint (detachedQueryPure baseH ω st q >>= fun p => detachedRunHashPure baseH ω (k p.1) p.2) at hr
      unfold detachedQueryPure at hr
      generalize allowedAns ω st q = oa at hr
      cases oa with
      | some ans =>
        simp only [pure_bind] at hr
        have h1 := Finset.mem_filter.mp (ih ans st hr)
        exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr q _ r).mpr (Or.inr ⟨ans, h1.1⟩), h1.2⟩
      | none =>
        by_cases hh : (hMsgFrame q).isSome
        · rw [if_pos hh, pure_bind] at hr
          have h1 := Finset.mem_filter.mp (ih (baseH q) _ hr)
          exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr q _ r).mpr (Or.inr ⟨baseH q, h1.1⟩), h1.2⟩
        · rw [if_neg hh] at hr
          simp only [bind_assoc, pure_bind] at hr
          rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨y, hy⟩
          · exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr r _ r).mpr (Or.inl rfl), by simpa using hh⟩
          · have h1 := Finset.mem_filter.mp (ih y _ hy)
            exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr q _ r).mpr (Or.inr ⟨y, h1.1⟩), h1.2⟩
  have hint : ∀ {α : Type} (p : OracleComp (World + SigningSpec M167Sizes) α) rem srem st,
      footprint (detachedInteractPure baseH ω p rem srem st) ⊆
        (interactFootprint p rem).filter (fun r => (hMsgFrame r).isNone) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => intro rem srem st; simp [detachedInteractPure]
    | query_bind q k ih =>
      intro rem srem st r hr
      cases q with
      | inl qW =>
        cases qW with
        | inl coin =>
          change r ∈ footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
              detachedInteractPure baseH ω (k x) rem srem st) at hr
          obtain ⟨x, hx⟩ := (mem_footprint_query_inl coin _ r).mp hr
          have h1 := Finset.mem_filter.mp (ih x rem srem st hx)
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv x, h1.1⟩, h1.2⟩
        | inr hq =>
          change r ∈ footprint (if rem = 0 then pure (none, st) else
              detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure baseH ω (k p.1) (rem - 1) srem p.2) at hr
          by_cases h0 : rem = 0
          · rw [if_pos h0] at hr; simp at hr
          · rw [if_neg h0] at hr
            refine Finset.mem_filter.mpr ?_
            show r ∈ (if rem = 0 then ∅ else insert hq ((finsetUniv (BitVec 256)).biUnion
              (fun ans => interactFootprint (k ans) (rem - 1)))) ∧ _
            rw [if_neg h0]
            have hlift : ∀ v st', r ∈ footprint (detachedInteractPure baseH ω (k v) (rem - 1) srem st') →
                r ∈ insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1))) ∧
                  (hMsgFrame r).isNone = true := by
              intro v st' hv
              have h1 := Finset.mem_filter.mp (ih v (rem - 1) srem st' hv)
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, mem_finsetUniv v, h1.1⟩), h1.2⟩
            unfold detachedQueryPure at hr
            generalize allowedAns ω st hq = oa at hr
            cases oa with
            | some ans => rw [pure_bind] at hr; exact hlift ans st hr
            | none =>
              by_cases hh : (hMsgFrame hq).isSome
              · rw [if_pos hh, pure_bind] at hr; exact hlift (baseH hq) _ hr
              · rw [if_neg hh] at hr
                simp only [bind_assoc, pure_bind] at hr
                rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨y, hy⟩
                · exact ⟨Finset.mem_insert_self _ _, by simpa using hh⟩
                · exact hlift y _ hy
      | inr msg =>
        change r ∈ footprint (if rem = 0 ∨ srem = 0 then pure (none, st) else
            let p := signStepDetPure baseH ω st msg
            detachedInteractPure baseH ω (k p.1) (rem - 1) (srem - 1) p.2) at hr
        by_cases h0 : rem = 0
        · rw [if_pos (Or.inl h0)] at hr; simp at hr
        · by_cases hs0 : srem = 0
          · rw [if_pos (Or.inr hs0)] at hr; simp at hr
          · rw [if_neg (by simp [h0, hs0])] at hr
            have h1 := Finset.mem_filter.mp (ih _ (rem - 1) (srem - 1) _ hr)
            refine Finset.mem_filter.mpr ⟨?_, h1.2⟩
            show r ∈ if rem = 0 then ∅ else (finsetUniv (Option CompactSig)).biUnion (fun osig => interactFootprint (k osig) (rem - 1))
            rw [if_neg h0]
            exact Finset.mem_biUnion.mpr ⟨_, mem_finsetUniv _, h1.1⟩
  have hremLe : ∀ {α : Type} (p : OracleComp (World + SigningSpec M167Sizes) α) rem srem st r a remAfter,
      r ∈ support (detachedInteractPure baseH ω p rem srem st) → r.1 = some (a, remAfter) → remAfter ≤ rem := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a =>
      intro rem srem st r a' remAfter hr h1
      simp only [detachedInteractPure, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr; injection h1 with hp; rw [(Prod.mk.inj hp).2]
    | query_bind q k ih =>
      intro rem srem st r a' remAfter hr h1
      cases q with
      | inl qW =>
        cases qW with
        | inl coin =>
          change r ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
              detachedInteractPure baseH ω (k x) rem srem st) at hr
          rcases (mem_support_bind_iff _ _ _).mp hr with ⟨x, _, hkx⟩
          exact ih x rem srem st r a' remAfter hkx h1
        | inr hq =>
          change r ∈ support (if rem = 0 then pure (none, st) else
              detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure baseH ω (k p.1) (rem - 1) srem p.2) at hr
          by_cases h0 : rem = 0
          · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; cases h1
          · rw [if_neg h0, mem_support_bind_iff] at hr
            rcases hr with ⟨p, _, hkp⟩
            exact (ih p.1 (rem - 1) srem p.2 r a' remAfter hkp h1).trans (Nat.sub_le _ _)
      | inr msg =>
        change r ∈ support (if rem = 0 ∨ srem = 0 then pure (none, st) else
            let p := signStepDetPure baseH ω st msg
            detachedInteractPure baseH ω (k p.1) (rem - 1) (srem - 1) p.2) at hr
        by_cases h0 : rem = 0 ∨ srem = 0
        · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; cases h1
        · rw [if_neg h0] at hr
          exact (ih _ (rem - 1) (srem - 1) _ r a' remAfter hr h1).trans (Nat.sub_le _ _)
  unfold detachedFinalPureWin
  set pk := pkRootOf (ω.v.av topRootSite)
  have hsub1 : footprint (detachedInteractPure baseH ω (adv pk) Q (min Q LIFETIME) initDetState) ⊆
      (allDomain Q adv).filter (fun q => (hMsgFrame q).isNone) := by
    intro r hr
    have h1 := Finset.mem_filter.mp (hint (adv pk) Q (min Q LIFETIME) initDetState hr)
    exact Finset.mem_filter.mpr ⟨interactFootprint_subset_allDomain Q adv pk h1.1, h1.2⟩
  have hfb : ∀ {α β : Type} (p : OracleComp World α) (k : α → OracleComp World β) (D : Finset Query),
      footprint p ⊆ D → (∀ x ∈ support p, footprint (k x) ⊆ D) → footprint (p >>= k) ⊆ D := by
    intro α β p k D hp hk
    induction p using OracleComp.inductionOn with
    | pure a => simpa only [pure_bind] using hk a (by simp)
    | query_bind q f ih =>
      rw [bind_assoc]; intro r hr
      cases q with
      | inl coin =>
        obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
        exact ih v (fun q' hq' => hp ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩))
          (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv
      | inr hq =>
        rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
        · exact hp ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
        · exact ih v (fun q' hq' => hp ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩)))
            (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv
  apply hfb _ _ _ hsub1
  intro ⟨res, st1⟩ hres
  cases res with
  | none => simp
  | some p =>
    rcases p with ⟨osig, remAfter⟩
    cases osig with
    | none => simp
    | some forgery =>
      dsimp only
      have hrl := hremLe (adv pk) Q (min Q LIFETIME) initDetState (some (some forgery, remAfter), st1)
        (some forgery) remAfter hres rfl
      split_ifs
      · simp
      · apply footprint_bind_subset_union
        · refine (hrun _ st1).trans ?_
          intro r hr
          have h1 := Finset.mem_filter.mp hr
          refine Finset.mem_filter.mpr ⟨?_, h1.2⟩
          have hcut : ∀ {γ : Type} (prog : OracleComp HashSpec γ) {r1 r2 : Nat}, r1 ≤ r2 →
              footprint (liftM (cut (fun _ => 1) prog r1) : OracleComp World _) ⊆
              footprint (liftM (cut (fun _ => 1) prog r2) : OracleComp World _) := by
            intro γ prog
            induction prog using OracleComp.inductionOn with
            | pure a => intro _ _ _; simp [cut_pure]
            | query_bind q f ih =>
              intro r1 r2 hle; rw [cut_query, cut_query]
              by_cases hc1 : 1 ≤ r1
              · rw [if_pos hc1, if_pos (le_trans hc1 hle)]
                intro r' hr'
                change r' ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (cut (fun _ => 1) (f v) (r1 - 1))) at hr'
                change r' ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (cut (fun _ => 1) (f v) (r2 - 1)))
                rcases (mem_footprint_query_inr q _ r').mp hr' with rfl | ⟨v, hv⟩
                · exact (mem_footprint_query_inr r' _ r').mpr (Or.inl rfl)
                · exact (mem_footprint_query_inr q _ r').mpr (Or.inr ⟨v, ih v (by omega) hv⟩)
              · rw [if_neg hc1]; intro r' hr'; simp at hr'
          have hvf := hcut _ hrl h1.1
          apply verifyFootprint_subset_allDomain Q adv pk
          unfold verifyFootprint
          exact Finset.mem_biUnion.mpr ⟨forgery.message, mem_finsetUniv _,
            Finset.mem_biUnion.mpr ⟨forgery.signature, mem_finsetUniv _, hvf⟩⟩
        · intro _; simp

theorem footprint_detachedFinalPure_subset (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary M167Sizes) : footprint (detachedFinalPure baseH ω Q adv) ⊆
      (allDomain Q adv).filter (fun q => (hMsgFrame q).isNone) := by
  cases out : ω.top.outcome with
  | exhausted => simp [detachedFinalPure, out]
  | found a => rw [detachedFinalPure, out]; exact footprint_detachedFinalPureWin_subset baseH ω Q adv

noncomputable def mergeHO (D : Finset Query)
    (gH : (D.filter (fun q => (hMsgFrame q).isSome)) → BitVec 256)
    (gO : (D.filter (fun q => (hMsgFrame q).isNone)) → BitVec 256) : Hash :=
  fun q =>
    if (hMsgFrame q).isSome then
      extend (D.filter (fun q => (hMsgFrame q).isSome)) ∅ gH q
    else
      extend (D.filter (fun q => (hMsgFrame q).isNone)) ∅ gO q

theorem mergeHO_of_not_isSome (D : Finset Query)
    (gH : (D.filter (fun q => (hMsgFrame q).isSome)) → BitVec 256)
    (gO : (D.filter (fun q => (hMsgFrame q).isNone)) → BitVec 256) {q : Query}
    (hq : ¬ (hMsgFrame q).isSome) :
    mergeHO D gH gO q = extend (D.filter (fun q => (hMsgFrame q).isNone)) ∅ gO q := by
  unfold mergeHO; rw [if_neg hq]

theorem tableDraw_split_H (D : Finset Query) :
    𝒮[tableDraw D >>= fun g => pure (extend D ∅ g)] =
      𝒮[tableDraw (D.filter (fun q => (hMsgFrame q).isSome)) >>= fun gH =>
        tableDraw (D.filter (fun q => (hMsgFrame q).isNone)) >>= fun gO =>
        pure (mergeHO D gH gO)] := by
  classical
  set DH := D.filter (fun q => (hMsgFrame q).isSome)
  set DO := D.filter (fun q => (hMsgFrame q).isNone)
  let fwd : (D → BitVec 256) → (DH → BitVec 256) × (DO → BitVec 256) := fun g =>
    (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  let bwd : (DH → BitVec 256) × (DO → BitVec 256) → (D → BitVec 256) := fun p q =>
    if h : (hMsgFrame q.1).isSome then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, by simpa using h⟩⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro g1 g2 heq
      funext ⟨q, hq⟩
      by_cases hh : (hMsgFrame q).isSome
      · exact congrFun (Prod.mk.inj heq).1 ⟨q, Finset.mem_filter.mpr ⟨hq, hh⟩⟩
      · exact congrFun (Prod.mk.inj heq).2 ⟨q, Finset.mem_filter.mpr ⟨hq, by simpa using hh⟩⟩
    · intro p
      refine ⟨bwd p, Prod.ext ?_ ?_⟩
      · funext ⟨q, hq⟩; simp [fwd, bwd, (Finset.mem_filter.mp hq).2]
      · funext ⟨q, hq⟩
        have hn : ¬ (hMsgFrame q).isSome := by simpa using (Finset.mem_filter.mp hq).2
        simp [fwd, bwd, hn]
  have hext : ∀ g, extend D ∅ g = mergeHO D (fwd g).1 (fwd g).2 := by
    intro g; funext q
    unfold mergeHO extend
    by_cases hh : (hMsgFrame q).isSome
    · rw [if_pos hh]
      by_cases hq : q ∈ D
      · have hqH : q ∈ DH := Finset.mem_filter.mpr ⟨hq, hh⟩
        simp [hq, fwd]; intro h; simp [h] at hh
      · simp [hq]
    · rw [if_neg hh]
      by_cases hq : q ∈ D
      · have hqO : q ∈ DO := Finset.mem_filter.mpr ⟨hq, by simpa using hh⟩
        simp [hq, fwd]; intro h; exact absurd (Option.isSome_iff_ne_none.mpr h) hh
      · simp [hq]
  let e : (D → BitVec 256) ≃ (DH → BitVec 256) × (DO → BitVec 256) := Equiv.ofBijective fwd hbij
  have hcard : Fintype.card (D → BitVec 256) = Fintype.card (DH → BitVec 256) * Fintype.card (DO → BitVec 256) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hneH : ((Fintype.card (DH → BitVec 256) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hneO : ((Fintype.card (DO → BitVec 256) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply evalSPMF_ext; intro h
  simp only [probOutput_bind_eq_tsum, probOutput_pure]
  have hL : ∀ g : D → BitVec 256, Pr[= g | tableDraw D] = ((Fintype.card (D → BitVec 256) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro g; unfold tableDraw; simp only [probOutput_uniformSample]
  have hH1 : ∀ gH : DH → BitVec 256, Pr[= gH | tableDraw DH] = ((Fintype.card (DH → BitVec 256) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro gH; unfold tableDraw; simp only [probOutput_uniformSample]
  have hO1 : ∀ gO : DO → BitVec 256, Pr[= gO | tableDraw DO] = ((Fintype.card (DO → BitVec 256) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro gO; unfold tableDraw; simp only [probOutput_uniformSample]
  change (∑' x : D → BitVec 256, Pr[= x | tableDraw D] * if h = extend D ∅ x then 1 else 0) =
    ∑' x : DH → BitVec 256, Pr[= x | tableDraw DH] *
      ∑' x_1 : DO → BitVec 256, Pr[= x_1 | tableDraw DO] * if h = mergeHO D x x_1 then 1 else 0
  simp_rw [hL, hH1, hO1]
  rw [← Equiv.tsum_eq e.symm]
  simp_rw [hext]
  have heinv : ∀ p : (DH → BitVec 256) × (DO → BitVec 256), fwd (e.symm p) = p := fun p => e.apply_symm_apply p
  simp_rw [heinv]
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun gH => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun gO => ?_
  rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl hneH) (Or.inr hneO), mul_assoc]

theorem detachedWinSt_eq_factor (Q : Nat) (adv : Adversary M167Sizes) :
    let D := allDomain Q adv
    let DH := D.filter (fun q => (hMsgFrame q).isSome)
    𝒮[detachedWinSt Q adv] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        tableDraw DH >>= fun gH =>
        initTopReveal D >>= fun u =>
        sampleRem D [] (fun _ => none) u.1 >>= fun p =>
        (simulateQ shared (detachedFinalPure (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw, u.2⟩ Q adv)).run' ∅] := by
  intro D DH
  set DO := D.filter (fun q => (hMsgFrame q).isNone)
  unfold detachedWinSt
  have h1 : 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      (simulateQ shared (detachedFinal ω Q adv)).run' ∅] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
        tableDraw DH >>= fun gH =>
        (simulateQ shared (detachedFinalPure (extend DH ∅ gH) ω Q adv)).run' ∅] := by
    apply evalSPMF_bind_congr' _; intro ω
    rw [shared_eager _ D (footprint_detachedFinal_subset_allDomain ω Q adv) ∅]
    have hts := evalSPMF_bind_left (tableDraw_split_H D) (fun base => simulateQ (fixed base) (detachedFinal ω Q adv))
    simp only [bind_assoc, pure_bind] at hts
    rw [hts]
    apply evalSPMF_bind_congr' _; intro gH
    rw [shared_eager _ DO (footprint_detachedFinalPure_subset (extend DH ∅ gH) ω Q adv) ∅]
    apply evalSPMF_bind_congr' _; intro gO
    have hHagree : ∀ q, (hMsgFrame q).isSome → mergeHO D gH gO q = extend DH ∅ gH q :=
      fun q hq => by unfold mergeHO; rw [if_pos hq]
    rw [simulateQ_fixed_detachedFinal_eq_pure hHagree]
    have hOagree : ∀ {α : Type} (p : OracleComp World α),
        footprint p ⊆ DO →
        simulateQ (fixed (mergeHO D gH gO)) p = simulateQ (fixed (extend DO ∅ gO)) p := by
      intro α p hp
      refine simulateQ_fixed_congr_on_footprint p fun q hq => ?_
      have hqO : q ∈ DO := hp hq
      have hhn : ¬ (hMsgFrame q).isSome := by simpa using (Finset.mem_filter.mp hqO).2
      exact mergeHO_of_not_isSome D gH gO hhn
    exact congrArg evalSPMF (hOagree _ (footprint_detachedFinalPure_subset (extend DH ∅ gH) ω Q adv))
  rw [h1, evalSPMF_bind_left (sampleFullSecrets_factor D)]
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr' _; intro prfMsg
  apply evalSPMF_bind_congr' _; intro wotsRaw
  have hsw1 : ∀ u : CircuitVals × TopRecord, 𝒮[sampleRem D [] (fun _ => none) u.1 >>= fun p =>
      tableDraw DH >>= fun gH =>
      (simulateQ shared (detachedFinalPure (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw, u.2⟩ Q adv)).run' ∅] =
      𝒮[tableDraw DH >>= fun gH => sampleRem D [] (fun _ => none) u.1 >>= fun p =>
      (simulateQ shared (detachedFinalPure (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw, u.2⟩ Q adv)).run' ∅] :=
    fun u => evalSPMF_bind_bind_swap _ _ _
  trans 𝒮[initTopReveal D >>= fun u => tableDraw DH >>= fun gH => sampleRem D [] (fun _ => none) u.1 >>= fun p =>
      (simulateQ shared (detachedFinalPure (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw, u.2⟩ Q adv)).run' ∅]
  · apply evalSPMF_bind_congr' _; intro u; exact hsw1 u
  · exact evalSPMF_bind_bind_swap _ _ _

end ShrincsGolfCandidate.M167_2832.SecProjO2
