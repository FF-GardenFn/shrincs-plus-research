import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.CoverGT

/-!
# `S = 2,883 B` blind game, §2-pre: the true verification-run invariant and forgery localization
(`BlindGame2899/Localize.lean`; carry1 port: target-aware `wotsBind`, localization through the wire signature)

`Circuit.GoodVerificationRun` cannot hold with the true disclosure set (`CoverGT.not_goodRun_disclosed2899`):
its `bgsLeafDisclosed` field demands a prior at the *same* leaf for every disclosed leaf-guard label, but on the
bottom BGS layer (`s = 8`) a prior at the *sibling* leaf with depth-4 digit `cap 4 = 5` discloses the guard top.

* `GoodVerificationRun2899`: `Circuit.GoodVerificationRun` with `bgsLeafDisclosed` widened by that alternative
  (`s + 1 = BGS_R`, `st = bgsCap BGS_L`, sibling leaf, `e4 = cap 4`). All other fields match `Circuit`.
* `GoodVerificationRun2899.toUniv`: every such run is a `Circuit.GoodVerificationRun` over the augmented digest
  list `augDigests` (`sd` plus each digest's bottom-layer sibling copy) (so `Circuit`'s lower backward lemmas apply unchanged: `bgsVerifyLayerM_backward`,
  `bgsVerifyMerkleM_backward`, `verifyHtLoop_backward`; none of them reads `signedDigests`).
* `bgsVerifyLayersM_backward2899`, `bgsVerifyFtsM_backward2899`, `localize_forgery2899`: `Circuit`'s proofs, re-run
  with the widened field. The conclusion is the true coverage `bgsDigestCoveredGT`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Carry1 (decodePairC decodeTargetC topSplit topStrip_toNat TOP_GATE_R TOP_RAW_R TOP_SQ_RADIX)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- EXT-8's `GoodVerificationRun` with the leaf-guard field widened by the bottom-layer guard-top route. -/
structure GoodVerificationRun2899 (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) : Prop where
  circuitBind : ∀ (q : Query) (s : Site) (xs : List Node),
    frame q = some (s, xs) →
    matchesSite v s (h q) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind : ∀ (w : WotsLeaf) (ctr : Nat) (lt rt : Node) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) →
    decodeTargetC w.l.val (topDigitV v w) (h (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)) = some cw0 →
    ctr % 2 ^ 24 = ctr0 ∧ (lt, rt) = honestMsgPair v w
  signedWotsValid : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) → wotsValid w.l.val cw0
  bgsLeafDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
      (st : Nat) (hst : st ≤ bgsCap BGS_L),
    disclosed (bgsLeafLabel pos s owner leaf st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧
      ((gd.leaves s = leaf ∧ bgsCap BGS_L - (layerCw gd s.val ⟨5, by decide⟩).val ≤ st) ∨
       (s.val + 1 = BGS_R ∧ st = bgsCap BGS_L ∧ siblingIdx (gd.leaves s).val = leaf.val ∧
        (layerCw gd s.val ⟨4, by decide⟩).val = bgsCap 4))
  bgsEdgeDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
      (j : Fin BGS_L) (nodeIdx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ bgsCap j.val),
    disclosed (bgsEdgeLabel pos s owner j nodeIdx st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧
      ((gd.leaves s).val / 2 ^ (4 - j.val) = nodeIdx.val ∨
       (siblingIdx ((gd.leaves s).val / 2 ^ (4 - j.val)) = nodeIdx.val ∧
        bgsCap j.val - (layerCw gd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤ st))
  htDisclosed : ∀ (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1),
    disclosed (htChainLabel w.l w.tree w.leaf ci st hst) →
    ∃ ctr0 cw0, signedWots w = some (ctr0, cw0) ∧
      htW w.l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 w.l.val)⟩).val ≤ st

/-- `gd` with its layer-`s` leaf replaced (used to witness the guard-top route in `augDigests`). -/
def withLeaf (gd : GoodDigest) (s : Fin BGS_R) (leaf : Fin BGS_T) : GoodDigest :=
  { gd with leaves := Function.update gd.leaves s leaf }

theorem withLeaf_leaves_self (gd : GoodDigest) (s : Fin BGS_R) (leaf : Fin BGS_T) :
    (withLeaf gd s leaf).leaves s = leaf := by
  simp [withLeaf]

/-- Moving layer `s`'s leaf does not move layer `s`'s owner tree (which depends only on `uIdx` and layers `< s`). -/
theorem openOwner_withLeaf (gd : GoodDigest) (s : Fin BGS_R) (leaf : Fin BGS_T) :
    openOwner (withLeaf gd s leaf) s = openOwner gd s := by
  have haux : ∀ k ≤ s.val, openOwnerNat (withLeaf gd s leaf) k = openOwnerNat gd k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < BGS_R := by have := s.isLt; omega
      simp only [openOwnerNat, hk', ↓reduceDIte]
      have hne : (⟨k, hk'⟩ : Fin BGS_R) ≠ s := by
        intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
      have h1 : (withLeaf gd s leaf).leaves ⟨k, hk'⟩ = gd.leaves ⟨k, hk'⟩ := by
        simp only [withLeaf, Function.update_of_ne hne]
      rw [h1, ih (by omega)]
  exact Fin.ext (haux s.val le_rfl)

/-- `gd` with its bottom-layer leaf moved to the sibling leaf. -/
def sibAug (gd : GoodDigest) : GoodDigest :=
  withLeaf gd ⟨8, by decide⟩ ⟨siblingIdx (gd.leaves ⟨8, by decide⟩).val, siblingIdx_lt_32 (gd.leaves ⟨8, by decide⟩).isLt⟩

/-- `sd` plus every digest's bottom-layer sibling copy: the digest list EXT-8's run is instantiated on. -/
def augDigests (sd : List GoodDigest) : List GoodDigest := sd ++ sd.map sibAug

theorem mem_augDigests_of_mem {sd : List GoodDigest} {gd : GoodDigest} (h : gd ∈ sd) : gd ∈ augDigests sd :=
  List.mem_append_left _ h

theorem sibAug_mem_augDigests {sd : List GoodDigest} {gd : GoodDigest} (h : gd ∈ sd) :
    sibAug gd ∈ augDigests sd :=
  List.mem_append_right _ (List.mem_map_of_mem h)

/-- A widened run is an EXT-8 run over `augDigests`. -/
theorem GoodVerificationRun2899.toUniv {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests) :
    GoodVerificationRun h v disclosed signedWots (augDigests signedDigests) where
  circuitBind := hrun.circuitBind
  wotsBind := hrun.wotsBind
  signedWotsValid := hrun.signedWotsValid
  bgsLeafDisclosed := by
    intro pos s owner leaf st hst hd
    obtain ⟨gd, hgd, hpos, hown, hcase⟩ := hrun.bgsLeafDisclosed pos s owner leaf st hst hd
    rcases hcase with ⟨hlf, hle⟩ | ⟨hs8, hst8, hsib, _⟩
    · exact ⟨gd, mem_augDigests_of_mem hgd, hpos, hown, hlf, hle⟩
    · have hsEq : s = ⟨8, by decide⟩ := Fin.ext (by show s.val = 8; unfold BGS_R at hs8; omega)
      subst hsEq
      have hleafEq : leaf = ⟨siblingIdx (gd.leaves ⟨8, by decide⟩).val,
          siblingIdx_lt_32 (gd.leaves ⟨8, by decide⟩).isLt⟩ := Fin.ext hsib.symm
      subst hleafEq
      refine ⟨sibAug gd, sibAug_mem_augDigests hgd, hpos, ?_, withLeaf_leaves_self _ _ _, ?_⟩
      · unfold sibAug; rw [openOwner_withLeaf]; exact hown
      · rw [hst8]; exact Nat.sub_le _ _
  bgsEdgeDisclosed := by
    intro pos s owner j nodeIdx st hst hd
    obtain ⟨gd, hgd, rest⟩ := hrun.bgsEdgeDisclosed pos s owner j nodeIdx st hst hd
    exact ⟨gd, mem_augDigests_of_mem hgd, rest⟩
  htDisclosed := hrun.htDisclosed

private theorem map_finRange_succ13 {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      (List.finRange n).map (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [f ⟨n, Nat.lt_succ_self n⟩] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi])]
      simp [List.getElem_map, List.getElem_finRange]
    · have hi' : i = n := by omega
      subst hi'
      rw [List.getElem_append_right (by simp)]
      simp

private theorem map_finRange_congr13 {α : Type} {n m : Nat} (hnm : n = m)
    (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ i (hn : i < n) (hm : i < m), f ⟨i, hn⟩ = g ⟨i, hm⟩) :
    (List.finRange n).map f = (List.finRange m).map g := by
  subst hnm
  apply List.map_congr_left
  intro i _; exact hfg i.val i.isLt i.isLt

theorem bgsVerifyLayersM_backward2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ (rem : Nat) (_hrem : rem ≤ BGS_R) (childOpt : Option (BitVec 256)),
      (rem = BGS_R → childOpt = none) →
      (rem < BGS_R → ∃ cr, childOpt = some cr) →
      siteRed (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨0, by decide⟩
          ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)
        (evalWithAnswerFn h (bgsVerifyLayersM gd nodes rem childOpt)) =
        labelNode v (.inr (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨0, by decide⟩
          ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)) →
      (∀ (hlt : rem < BGS_R), ∃ cr, childOpt = some cr ∧
        siteRed (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨rem, hlt⟩ (bgsOpenOwner gd ⟨rem, hlt⟩)) cr =
          labelNode v (.inr (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨rem, hlt⟩
            (bgsOpenOwner gd ⟨rem, hlt⟩)))) ∧
      ∀ (s : Fin BGS_R), s.val < rem →
        bgsLayerCoveredGT signedDigests gd s ∧
        sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  intro rem
  induction rem with
  | zero =>
    intro _ childOpt _ hsome heq
    obtain ⟨cr, hcr⟩ := hsome (by decide)
    subst hcr
    unfold bgsVerifyLayersM at heq
    simp only [evalWithAnswerFn_pure, Option.getD_some] at heq
    exact ⟨fun _ => ⟨cr, rfl, heq⟩, fun s hs => by omega⟩
  | succ rem ih =>
    intro hrem childOpt htop hsome heq
    have hsLt : rem < BGS_R := by unfold BGS_R at hrem ⊢; omega
    let s : Fin BGS_R := ⟨rem, hsLt⟩
    unfold bgsVerifyLayersM at heq
    simp only [hsLt, ↓reduceDIte, evalWithAnswerFn_bind] at heq
    have hopen : openOwnerNat gd rem = (bgsOpenOwner gd s).val := rfl
    set layerRoot := evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat rem
      (openOwnerNat gd rem)
      (gd.leaves ⟨rem, hsLt⟩).val (layerCw gd rem) childOpt
      (sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1)))
    have hih := ih (by omega) (some layerRoot) (fun hc => by unfold BGS_R at hc hrem; omega) (fun _ => ⟨layerRoot, rfl⟩) heq
    have hrootNext : siteRed (bgsOwnerRootSite pos s (bgsOpenOwner gd s))
        (evalWithAnswerFn h (bgsVerifyLayerM pos.val s.val (bgsOpenOwner gd s).val (gd.leaves s).val
          (layerCw gd s.val) childOpt (sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1)))) =
        labelNode v (.inr (bgsOwnerRootSite pos s (bgsOpenOwner gd s))) := by
      obtain ⟨cr, hcr, h2⟩ := hih.1 hsLt
      have hcr' : layerRoot = cr := Option.some.inj hcr
      rw [← hcr'] at h2
      rw [← hopen]
      exact h2
    have hlayer := bgsVerifyLayerM_backward hrun.toUniv pos s (bgsOpenOwner gd s) (gd.leaves s)
      (layerCw gd s.val) (layerCw_cap gd s.val) childOpt
      (fun hnot => htop (by dsimp only [s] at hnot; unfold BGS_R at hnot hrem ⊢; omega))
      (fun hlast => hsome (by dsimp only [s] at hlast; unfold BGS_R at hlast hrem ⊢; omega))
      (sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1))
      (by simp [sliceNodes])
      hrootNext
    obtain ⟨hchild, hslice, hleafDisc, hedgeDisc⟩ := hlayer
    have hcovS : bgsLayerCoveredGT signedDigests gd s := by
      refine ⟨?_, ?_⟩
      · obtain ⟨sd, hmem, hposEq, hownEq, hcase⟩ :=
          hrun.bgsLeafDisclosed pos s (bgsOpenOwner gd s) (gd.leaves s) _ (Nat.sub_le _ _) hleafDisc
        have hown' : openOwner sd s = openOwner gd s :=
          Fin.ext (by simpa [bgsOpenOwner] using congrArg Fin.val hownEq)
        have h1 : (layerCw gd s.val ⟨5, by decide⟩).val ≤ 8 := layerCw_cap gd s.val ⟨5, by decide⟩
        rcases hcase with ⟨hlfEq, hstLe⟩ | ⟨hs8, hst8, hsib, h4⟩
        · left
          refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, hown', hlfEq, ?_⟩
          have h2 : (layerCw sd s.val ⟨5, by decide⟩).val ≤ 8 := layerCw_cap sd s.val ⟨5, by decide⟩
          change bgsCap BGS_L - (layerCw sd s.val ⟨5, by decide⟩).val ≤
              bgsCap BGS_L - (layerCw gd s.val ⟨5, by decide⟩).val at hstLe
          have hcap5 : bgsCap BGS_L = 8 := rfl
          omega
        · right
          have hcap5 : bgsCap BGS_L = 8 := rfl
          refine ⟨hs8, by omega, sd, hmem, BitVec.eq_of_toNat_eq hposEq, hown', hsib, h4⟩
      · intro j
        have hj6 : j.val < 6 := by have := j.isLt; unfold BGS_L at *; omega
        have hdiscJ := hedgeDisc j
        obtain ⟨sd, hmem, hposEq, hownEq, hdisj⟩ := hrun.bgsEdgeDisclosed pos s (bgsOpenOwner gd s) j _ _ (Nat.sub_le _ _) hdiscJ
        refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, Fin.ext (by simpa [bgsOpenOwner] using congrArg Fin.val hownEq), ?_⟩
        rcases hdisj with hon | ⟨hsibEq, hstLe⟩
        · exact Or.inl (by simpa [BGS_L] using hon)
        · right
          have hdivEq : (sd.leaves s).val / 2 ^ (4 - j.val) = (gd.leaves s).val / 2 ^ (4 - j.val) :=
            siblingIdx_inj (by simpa [BGS_L] using hsibEq)
          refine ⟨hdivEq, ?_⟩
          have h1 := layerCw_cap gd s.val ⟨j.val, hj6⟩
          have h2 := layerCw_cap sd s.val ⟨j.val, hj6⟩
          dsimp only at h1 h2
          change bgsCap j.val - (layerCw sd s.val ⟨j.val, hj6⟩).val ≤
              bgsCap j.val - (layerCw gd s.val ⟨j.val, hj6⟩).val at hstLe
          omega
    refine ⟨?_, ?_⟩
    · intro hlt
      obtain ⟨cr, hcr, hcrEq⟩ := hchild hlt
      refine ⟨cr, hcr, ?_⟩
      have hownNext : (⟨(gd.leaves s).val + 32 * ((bgsOpenOwner gd s).val % 4), by
          have hl : (gd.leaves s).val < 32 := (gd.leaves s).isLt
          change (gd.leaves s).val + 32 * ((bgsOpenOwner gd s).val % 4) < 128; omega⟩ : Fin BGS_O_MID) =
          bgsOpenOwner gd ⟨rem + 1, hlt⟩ := by
        apply Fin.ext
        simp only [bgsOpenOwner, openOwner, openOwnerNat, s, hsLt, ↓reduceDIte]
      rw [hownNext] at hcrEq
      exact hcrEq
    · intro s' hs'
      by_cases hseq : s'.val = rem
      · have hsEq : s' = s := Fin.ext hseq
        subst hsEq
        exact ⟨hcovS, hslice⟩
      · exact hih.2 s' (by omega)

theorem bgsVerifyFtsM_backward2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node)
    (hfts : evalWithAnswerFn h (bgsVerifyFtsM gd nodes) = forestChildren v ⟨gd.pos.toNat, gd.pos.isLt⟩) :
    bgsDigestCoveredGT signedDigests gd ∧
    (∀ s : Fin BGS_R, sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s) ∧
    sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U = bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  unfold bgsVerifyFtsM at hfts
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hfts
  obtain ⟨a0, a1, a2, a3, hA⟩ : ∃ a0 a1 a2 a3 : Node, sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U = [a0, a1, a2, a3] :=
    ⟨_, _, _, _, rfl⟩
  rw [hA] at hfts
  simp only [show BGS_U - 1 = 3 from rfl, List.take, List.getD_cons_succ, List.getD_cons_zero] at hfts
  set owner0Root := evalWithAnswerFn h (bgsVerifyLayersM gd nodes BGS_R none)
  set top := evalWithAnswerFn h (bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val [a0, a1, a2] owner0Root)
  have hidx2 : gd.uIdx.val / 2 ^ 3 < 2 := by
    have := gd.uIdx.isLt; simp only [BGS_O] at this; omega
  have hfnM : ∀ (a b : Nat) (ha : a < 2 ^ (BGS_U - 3)) (hb : b < 2 ^ (BGS_U - 3)), a = b →
      labelNode v (.inr (bgsMerkleSite pos 3 a (by decide) ha)) = labelNode v (.inr (bgsMerkleSite pos 3 b (by decide) hb)) := by
    rintro a _ _ _ rfl; rfl
  have hts : merkleNodeOf top = labelNode v (.inr (bgsMerkleSite pos 3 (gd.uIdx.val / 2 ^ 3) (by decide)
        (by simpa [BGS_U] using hidx2))) ∧
      a3 = labelNode v (.inr (bgsMerkleSite pos 3 (siblingIdx (gd.uIdx.val / 2 ^ 3)) (by decide)
        (by have : siblingIdx (gd.uIdx.val / 2 ^ 3) < 2 := by unfold siblingIdx; split_ifs <;> omega
            simpa [BGS_U] using this))) := by
    unfold mergedChildren forestChildren at hfts
    have h01 : gd.uIdx.val / 2 ^ 3 = 0 ∨ gd.uIdx.val / 2 ^ 3 = 1 := by
      generalize gd.uIdx.val / 2 ^ 3 = q at hidx2 ⊢; omega
    rcases h01 with h0 | h1
    · simp only [show BGS_U - 1 = 3 from rfl, h0, Nat.zero_mod, ↓reduceIte, Prod.mk.injEq] at hfts
      refine ⟨hfts.1.trans (hfnM _ _ _ _ h0.symm), hfts.2.trans (hfnM _ _ _ _ ?_)⟩
      rw [h0]; rfl
    · simp only [show BGS_U - 1 = 3 from rfl, h1, Nat.one_mod, one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hfts
      refine ⟨hfts.2.trans (hfnM _ _ _ _ h1.symm), hfts.1.trans (hfnM _ _ _ _ ?_)⟩
      rw [h1]; rfl
  have hm := bgsVerifyMerkleM_backward hrun.toUniv pos gd.uIdx [a0, a1, a2] 0 rfl owner0Root
    (by simp only [pow_zero, Nat.div_one]; exact hts.1)
  have howner0 : siteRed (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)
      (evalWithAnswerFn h (bgsVerifyLayersM gd nodes BGS_R none)) =
      labelNode v (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)) := by
    rw [siteRed_bgsOwnerRootSite]
    simpa [pow_zero, Nat.div_one, bgsMerkleSite] using hm.1
  have hl := bgsVerifyLayersM_backward2899 hrun gd nodes BGS_R le_rfl none (fun _ => rfl) (fun h => by unfold BGS_R at h; omega) howner0
  refine ⟨fun s => (hl.2 s s.isLt).1, fun s => (hl.2 s s.isLt).2, ?_⟩
  rw [hA]
  unfold bgsMerkleAuthPath
  have hU := map_finRange_congr13 (show BGS_U = 3 + 1 from rfl)
    (fun h : Fin BGS_U => labelNode v (.inr (bgsMerkleSite pos h.val (siblingIdx (gd.uIdx.val / 2 ^ h.val))
      (le_of_lt h.isLt) (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt) h.isLt))))
    (fun h : Fin (3 + 1) => labelNode v (.inr (bgsMerkleSite pos h.val
      (siblingIdx (gd.uIdx.val / 2 ^ h.val)) (by have := h.isLt; have : BGS_U = 4 := rfl; omega)
      (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt)
        (by have := h.isLt; have : BGS_U = 4 := rfl; omega)))))
    (fun _ _ _ => rfl)
  refine Eq.trans ?_ hU.symm
  rw [map_finRange_succ13, show [a0, a1, a2, a3] = [a0, a1, a2] ++ [a3] from rfl, hts.2]
  congr 1
  rw [hm.2]
  apply map_finRange_congr13 (by simp)
  intro i _ _
  simp only [Nat.zero_add, pow_zero, Nat.div_one]

/-- What the localization of the verifier on a wire signature `ws` concludes. -/
def LocalizedC2899 (h : Hash) (v : CircuitVals) (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) (msg : Message) (ws : WireSigC) : Prop :=
  ∃ (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
    decodeHMsgV v (h (wireHMsg ws.p.r msg)) = some gd ∧
    bgsDigestCoveredGT signedDigests gd ∧
    (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
    topFillSig ws.p (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩) = canonicalParsedSig v gd cws ws.p.r ctrs ∧
    ws.raw = (topSplit (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).raw ∧
    ws.sq = (topSplit (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).sq ∧
    TopOK v (carryOfW (h (wireHMsg ws.p.r msg)) ws) ⟨gd.pos.toNat, gd.pos.isLt⟩ ∧
    ∀ l : Fin D_LAYERS, LayerOK h v signedWots ws.p ⟨gd.pos.toNat, gd.pos.isLt⟩ l

/-- **Localization of the verifier on a wire signature**, true coverage (Circuit's `localize_core` with the widened run). -/
theorem localize_core2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    {msg : Message} (ws : WireSigC) (hws : ws.raw < TOP_RAW_R ∧ ws.sq < TOP_SQ_RADIX)
    (hver : evalWithAnswerFn h (verifyCore msg (pkRootOf (v.av topRootSite)) ws) = some ()) :
    LocalizedC2899 h v signedWots signedDigests msg ws := by
  unfold verifyCore at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  cases hmsg : decodeHMsgLo (h (wireHMsg ws.p.r msg)) with
  | none => rw [hmsg] at hver; simp at hver
  | some gd =>
    rw [hmsg] at hver
    dsimp only at hver
    rw [evalWithAnswerFn_bind] at hver
    set frRoot := evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf ws.p)) with hfr_def
    rw [evalWithAnswerFn_bind] at hver
    cases hht : evalWithAnswerFn h (verifyHtLoop ws.p (carryOfW (h (wireHMsg ws.p.r msg)) ws)
        D_LAYERS gd.pos.toNat frRoot []) with
    | none => rw [hht] at hver; simp at hver
    | some topRoot =>
      rw [hht] at hver
      dsimp only at hver
      split_ifs at hver with htop
      · let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
        have hcinR : (carryOfW (h (wireHMsg ws.p.r msg)) ws).gate < TOP_GATE_R ∧
            (carryOfW (h (wireHMsg ws.p.r msg)) ws).raw < TOP_RAW_R ∧
            (carryOfW (h (wireHMsg ws.p.r msg)) ws).sq < TOP_SQ_RADIX :=
          ⟨gateC16_lt (h (wireHMsg ws.p.r msg)), hws.1, hws.2⟩
        obtain ⟨hfrEq, htopOK, hlayers⟩ := verifyHtLoop_backward hrun.toUniv ws.p
          (carryOfW (h (wireHMsg ws.p.r msg)) ws) hcinR pos gd.inRange frRoot topRoot hht htop
        obtain ⟨hcov, hbgsLayers, hbgsAuth⟩ := bgsVerifyFtsM_backward2899 hrun gd (bgsNodesOf ws.p)
          (by rw [← hfr_def]; exact hfrEq)
        have hgateEq : gateC16 (h (wireHMsg ws.p.r msg)) = gcLow (gcNodeV v pos) :=
          htopOK.1.trans (topSplit_gate _)
        have hV : decodeHMsgV v (h (wireHMsg ws.p.r msg)) = some gd := decodeHMsgV_of_gate hmsg hgateEq
        let ctrs : Fin D_LAYERS → Nat := fun l => Classical.choose (hlayers l)
        let cws : Fin D_LAYERS → WotsDigits := fun l => Classical.choose (Classical.choose_spec (hlayers l))
        have hlayerSpec : ∀ l : Fin D_LAYERS,
            let w := wotsLeafOfPos l pos
            signedWots w = some (ctrs l, cws l) ∧
            ws.p.ctrsHt l = ctrs l ∧
            ctrs l < htMaxCtr l.val ∧
            decodePairC l.val (h (wireHWots l.val w.tree.val w.leaf.val (ctrs l)
              (honestMsgPair v w).1 (honestMsgPair v w).2)) = some (cws l, topDigitV v w) ∧
            reconstructWotsChains l.val (cws l) (htStep1Of ws.p l.val) (htOthersOf ws.p l.val) =
              htSavedChains v l w.tree w.leaf (cws l) ∧
            authUsed ws.p l.val (gcNodeV v pos) = htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl :=
          fun l => Classical.choose_spec (Classical.choose_spec (hlayers l))
        have hpieces : ∀ l : Fin D_LAYERS,
            [htStep1Of ws.p l.val] = htStep1Piece v pos cws l ∧
            htOthersOf ws.p l.val = htOthersPiece v pos cws l := by
          intro l
          obtain ⟨_, _, _, _, hrec, _⟩ := hlayerSpec l
          have hlen : (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l)).length =
              htL l.val := by simp only [htSavedChains, List.length_map, List.length_finRange]
          have hsplit := reconstructWotsChains_split (v := cws l) hlen
          rw [← hsplit] at hrec
          have hlenRm : (removeAt (step1Idx l.val (cws l))
              (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l))).length =
              htL l.val - 1 := by
            rw [length_removeAt (by rw [hlen]; exact step1Idx_lt _ _), hlen]
          obtain ⟨h1, h2⟩ := reconstructWotsChains_inj (length_htOthersOf ws.p l.val) hlenRm hrec
          exact ⟨by rw [h1]; rfl, h2⟩
        have hbgs' : sliceNodes (bgsNodesOf (topFillSig ws.p (gcNodeV v pos))) 0 58 =
            canonicalBgsFtsNodes v gd := by
          rw [bgsNodesOf_topFillSig]
          exact bgsSlices_eq_canonical v gd (bgsNodesOf ws.p) hbgsLayers hbgsAuth
        have hht' : ∀ l : Fin D_LAYERS,
            [htStep1Of (topFillSig ws.p (gcNodeV v pos)) l.val] = htStep1Piece v pos cws l ∧
            htOthersOf (topFillSig ws.p (gcNodeV v pos)) l.val = htOthersPiece v pos cws l ∧
            htAuthOf (topFillSig ws.p (gcNodeV v pos)) l.val = htAuthPiece v pos l := by
          intro l
          refine ⟨(hpieces l).1, (hpieces l).2, ?_⟩
          rw [htAuthOf_topFillSig_authUsed]; exact (hlayerSpec l).2.2.2.2.2
        have hctr : ∀ l : Fin D_LAYERS,
            (topFillSig ws.p (gcNodeV v pos)).ctrsHt l = ctrs l % htWireRadix l.val := by
          intro l
          rw [topFillSig_ctrsHt, (hlayerSpec l).2.1, htWireRadix_eq, Nat.mod_eq_of_lt (hlayerSpec l).2.2.1]
        have hpEq : topFillSig ws.p (gcNodeV v pos) = canonicalParsedSig v gd cws ws.p.r ctrs :=
          parsedSig_eq_canonical (p := topFillSig ws.p (gcNodeV v pos)) hbgs' hht' hctr
        exact ⟨gd, ctrs, cws, hV, hcov, fun l => (hlayerSpec l).1, hpEq, htopOK.2.1, htopOK.2.2.1,
          htopOK, hlayers⟩
      · simp at hver

/-- **Forgery localization, true coverage.** Circuit's `localize_forgery` with the widened run; the BGS
    conclusion is `bgsDigestCoveredGT`. -/
theorem localize_forgery2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeSig sig = some p ∧
      decodeHMsgV v (h (wireHMsg p.r msg)) = some gd ∧
      bgsDigestCoveredGT signedDigests gd ∧
      (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      p = topStripSig (canonicalParsedSig v gd cws p.r ctrs) ∧
      sig = encodeSig (topStripSig (canonicalParsedSig v gd cws p.r ctrs)) := by
  unfold verifyIdeal at hver
  cases hdec : decodeSig sig with
  | none => simp only [decodeSigW_eq_none hdec] at hver; simp at hver
  | some p =>
    simp only [decodeSigW_of_decodeSig hdec] at hver
    obtain ⟨gd, ctrs, cws, hV, hcov, hsw, hpEq, hraw, hsq, -, -⟩ :=
      localize_core2899 hrun (wireOf p) (decodeSigW_range (decodeSigW_of_decodeSig hdec)) hver
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    have hstrip : p = topStripSig (topFillSig p (gcNodeV v pos)) := by
      refine ParsedSig.ext' rfl rfl rfl rfl ?_
      funext k
      by_cases hk : k.val = GC_SLOT
      · have hk' : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hk
        subst hk'
        rw [topStripSig_merkle_gc, topFillSig_merkle_gc]
        apply BitVec.eq_of_toNat_eq
        rw [merkle_gc_of_wire p, topStrip_toNat, hraw, hsq] <;> rfl
      · rw [topStripSig_merkle_ne _ hk, topFillSig_merkle_ne _ _ hk]
    have hfin : p = topStripSig (canonicalParsedSig v gd cws p.r ctrs) :=
      hstrip.trans (congrArg topStripSig hpEq)
    refine ⟨p, gd, ctrs, cws, rfl, hV, hcov, hsw, hfin, ?_⟩
    rw [← encodeSig_of_decodeSig hdec]
    exact congrArg encodeSig hfin

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
