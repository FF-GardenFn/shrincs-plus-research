import ShrincsGolfCandidate.Carry1.BindTest
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Localize
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.NoForgery

/-!
# Carry1 · forest lemmas and forgery localization on the dense-design (K) run

Derived from the security argument of the accepted contest entries it follows (the organizer's repository,
Apache License 2.0): the forest (BGS) backward lemmas of the accepted 2,881-byte leader
(`submission/ShrincsGolfCandidate/Bgs4/Security/Circuit.lean`: `bgsGuardChainM_leaf_backward`,
`bgsGuardChainM_edge_backward`, `bgsVerifyOwnerClimbM_backward`, `bgsVerifyLayerM_backward`,
`bgsVerifyMerkleM_backward`), its true-coverage localization (`Ext2899/BlindGame2899/Localize.lean`:
`GoodVerificationRun2899`, `toUniv`, `bgsVerifyLayersM_backward2899`, `bgsVerifyFtsM_backward2899`,
`localize_forgery2899`) and the last step of `no_forgery_when_good` (`Ext2899/BlindGame2899/NoForgery.lean`).
Their proof text is copied below with one change: the run hypothesis is replaced by the fields the proofs read.

1. `ForestRun`: `circuitBind` and the two forest disclosure fields (the leader's widened leaf field). The leader's
   forest lemmas never read `wotsBind`; they are restated on `ForestRun` (`…K` names). `GoodVerificationRunK2899` is
   the leader's `GoodVerificationRun2899` with the target-aware `wotsBind`; it gives a `ForestRun` (`toForest`) and,
   over `augDigests`, the BindTest run (`toUnivK`, the leader's `toUniv` proof).
2. The gate: the whole verifier `verifyCoreK` reads the 16 gate bits from the message digest (`gateC16`, as the
   leader's verifier) into the node recomposition (`carryOf`). `decodeHMsgV_of_gate` turns the gate equation of
   BindTest's `TopOK` into the signer's target-aware message decode; it replaces the leader's `h39`/`hcT` step.
3. `localize_forgeryK`: an accepting run of the whole verifier on a good K trace is localized at the level the
   leader's `NoForgery` consumes (`LocalizedK`), against an abstract wire input `WireSig` (package C's codec).
   `sig_eq_signer_K` is the last step of `no_forgery_when_good`, with the codec's injectivity (`WireInjective`) as
   a hypothesis.
4. `goodRunK2899_of_local`: the run `no_forgery_when_good` builds, built for the K run from the leader's local
   hypotheses with the target-aware `hWotsK` and the all-ones off-trace answer; `localize_forgeryK_real` chains it
   with the localization under the real oracle.

Deterministic: no probability, no oracle sampling, no machine code.
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (Disclosed2899)

/-! ### 0. The leader's private helpers used by its forest lemmas (copied) -/

theorem bgsL_eqK : BGS_L = 5 := rfl
theorem bgsT_eqK : BGS_T = 2 ^ BGS_L := rfl
theorem bgsO_eqK : BGS_O = 2 ^ BGS_U := rfl

theorem two_mul_add_one_lt_powK {a m n : Nat} (ha : a < 2 ^ m) (hmn : n = m + 1) :
    2 * a + 1 < 2 ^ n := by
  subst hmn
  rw [pow_succ]
  omega

theorem two_mul_xor_oneK (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hgt : 1 < 2 ^ (i + 1) := by have := @Nat.one_le_two_pow i; rw [pow_succ]; omega
      simp [Nat.div_eq_of_lt hgt]
    rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

theorem two_mul_add_one_xor_oneK (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_oneK n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem bgsEdgeLabel_capK (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
    (depth : Fin BGS_L) (idx' : Fin (2 ^ (depth.val + 1))) :
    bgsEdgeLabel pos s owner depth idx' (bgsCap depth.val) le_rfl =
      .inr (.bgsEdgeChain pos s owner depth idx'
        ⟨bgsCap depth.val - 1, Nat.sub_lt (bgsCap_pos depth.val) Nat.one_pos⟩) := by
  have hpos := bgsCap_pos depth.val
  have hfn : ∀ st (hst : st ≤ bgsCap depth.val), st = (bgsCap depth.val - 1) + 1 →
      bgsEdgeLabel pos s owner depth idx' st hst =
        .inr (.bgsEdgeChain pos s owner depth idx' ⟨bgsCap depth.val - 1, Nat.sub_lt hpos Nat.one_pos⟩) := by
    intro st hst hstEq; subst hstEq; rfl
  exact hfn _ le_rfl (by omega)

theorem map_finRange_succK {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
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

/-! ### 1. The hypotheses the forest lemmas read, and the K run in the leader's true (widened) form -/

/-- What the leader's forest backward lemmas read of a verification run: `circuitBind` and the two forest disclosure
    fields (the leaf field in the leader's widened `GoodVerificationRun2899` form). -/
structure ForestRun (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedDigests : List GoodDigest) : Prop where
  circuitBind : CircuitBind h v disclosed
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

/-- The leader's own run gives these fields (so the `…K` forest lemmas below are the leader's, restated). -/
theorem forestRun_of_goodRun2899 {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun2899 h v disclosed signedWots signedDigests) :
    ForestRun h v disclosed signedDigests :=
  ⟨hrun.circuitBind, hrun.bgsLeafDisclosed, hrun.bgsEdgeDisclosed⟩

/-- The leader's `GoodVerificationRun2899` (the run its `NoForgery` builds) with ONE change: `wotsBind` is stated with
    the target decoder at the canonical digit, as in BindTest's `GoodVerificationRunK`. -/
structure GoodVerificationRunK2899 (dd : DenseDecoders) (cc : NodeCodec dd.digRadix)
    (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) : Prop where
  circuitBind : ∀ (q : Query) (s : Site) (xs : List Node),
    frame q = some (s, xs) →
    matchesSite v s (h q) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind : ∀ (w : WotsLeaf) (ctr : Nat) (lt rt : Node) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) →
    dd.decodeTarget w.l.val (topDigit cc v w) (h (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)) = some cw0 →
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

theorem GoodVerificationRunK2899.toForest {dd : DenseDecoders} {cc : NodeCodec dd.digRadix} {h : Hash}
    {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRunK2899 dd cc h v disclosed signedWots signedDigests) :
    ForestRun h v disclosed signedDigests :=
  ⟨hrun.circuitBind, hrun.bgsLeafDisclosed, hrun.bgsEdgeDisclosed⟩

section LeaderLocalize
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- The leader's `GoodVerificationRun2899.toUniv`, on the K run: over `augDigests` it is BindTest's run. -/
theorem GoodVerificationRunK2899.toUnivK {dd : DenseDecoders} {cc : NodeCodec dd.digRadix} {h : Hash}
    {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRunK2899 dd cc h v disclosed signedWots signedDigests) :
    GoodVerificationRunK dd cc h v disclosed signedWots (augDigests signedDigests) where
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

end LeaderLocalize

/-! ### 2. The leader's forest backward lemmas, restated (`circuitBind`, then `ForestRun`) -/

theorem bgsGuardChainM_leaf_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T) :
    ∀ steps start (hst : start + steps ≤ bgsCap BGS_L) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val start steps nd) =
        labelNode v (bgsLeafLabel pos s owner leaf (start + steps) hst) →
      disclosed (bgsLeafLabel pos s owner leaf (start + steps) hst) →
      nd = labelNode v (bgsLeafLabel pos s owner leaf start (by omega)) ∧
      disclosed (bgsLeafLabel pos s owner leaf start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val (start + 1) steps
        (guardRed BGS_L start (h (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd)))) =
        labelNode v (bgsLeafLabel pos s owner leaf (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (bgsLeafLabel pos s owner leaf (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .bgsLeafChain pos s owner leaf ⟨start, by omega⟩
    have hfr : frame (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd) = some (site, [nd]) := by
      have hsq : siteQuery site [nd] = wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd := rfl
      rw [← hsq]; exact frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (h (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd)) := by
      apply matchesSite_of_red hne
      rw [siteRed_bgsLeafChain]; exact hmid
    obtain ⟨hxs, hpd⟩ := hcb _ site [nd] hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem bgsGuardChainM_edge_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1))) :
    ∀ steps start (hst : start + steps ≤ bgsCap depth.val) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val depth.val nodeIdx.val start steps nd) =
        labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + steps) hst) →
      disclosed (bgsEdgeLabel pos s owner depth nodeIdx (start + steps) hst) →
      nd = labelNode v (bgsEdgeLabel pos s owner depth nodeIdx start (by omega)) ∧
      disclosed (bgsEdgeLabel pos s owner depth nodeIdx start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val depth.val nodeIdx.val (start + 1) steps
        (guardRed depth.val start (h (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd)))) =
        labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (bgsEdgeLabel pos s owner depth nodeIdx (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .bgsEdgeChain pos s owner depth nodeIdx ⟨start, by omega⟩
    have hfr : frame (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd) = some (site, [nd]) := by
      have hsq : siteQuery site [nd] = wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd := rfl
      rw [← hsq]; exact frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (h (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd)) := by
      apply matchesSite_of_red hne
      rw [siteRed_bgsEdgeChain]; exact hmid
    obtain ⟨hxs, hpd⟩ := hcb _ site [nd] hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem bgsVerifyOwnerClimbM_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
    (cw : BgsDigits) (hcw : ∀ j : Fin 6, (cw j).val ≤ bgsCap j.val) (sigLayer : List Node) :
    ∀ rem h0 (hh : h0 + rem = BGS_L) (st : Node × BitVec 256),
      siteRed (bgsTreeNodeSite pos s owner (h0 + rem) ((leaf.val / 2 ^ h0) / 2 ^ rem) (by omega)
          (by have := div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK)
                (by omega : h0 + rem ≤ BGS_L)
              rw [Nat.div_div_eq_div_mul, ← pow_add]
              exact this))
        (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos.val s.val owner.val cw sigLayer rem h0 (leaf.val / 2 ^ h0) st)).2 =
        labelNode v (.inr (bgsTreeNodeSite pos s owner (h0 + rem) ((leaf.val / 2 ^ h0) / 2 ^ rem) (by omega)
          (by have := div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK)
                (by omega : h0 + rem ≤ BGS_L)
              rw [Nat.div_div_eq_div_mul, ← pow_add]
              exact this))) →
      (∀ (hrem : 0 < rem),
        st.1 = labelNode v (bgsEdgeLabel pos s owner ⟨BGS_L - 1 - h0, by omega⟩
          ⟨leaf.val / 2 ^ h0, by
            have h1 := div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK) (by omega : h0 ≤ BGS_L)
            rwa [show BGS_L - h0 = (BGS_L - 1 - h0) + 1 by omega] at h1⟩ 0 (Nat.zero_le _)) ∧
        disclosed (bgsEdgeLabel pos s owner ⟨BGS_L - 1 - h0, by omega⟩
          ⟨leaf.val / 2 ^ h0, by
            have h1 := div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK) (by omega : h0 ≤ BGS_L)
            rwa [show BGS_L - h0 = (BGS_L - 1 - h0) + 1 by omega] at h1⟩ 0 (Nat.zero_le _))) ∧
      (rem = 0 →
        siteRed (bgsTreeNodeSite pos s owner h0 (leaf.val / 2 ^ h0) (by omega)
          (div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK) (by omega : h0 ≤ BGS_L))) st.2 =
        labelNode v (.inr (bgsTreeNodeSite pos s owner h0 (leaf.val / 2 ^ h0) (by omega)
          (div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK) (by omega : h0 ≤ BGS_L))))) ∧
      ∀ (j : Fin BGS_L), h0 ≤ BGS_L - 1 - j.val → BGS_L - 1 - j.val < h0 + rem →
        let nodeIdx : Fin (2 ^ (j.val + 1)) :=
          ⟨siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)), by
            have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
              (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK)
              (by have := j.isLt; have := bgsL_eqK; omega)
            rwa [show BGS_L - (BGS_L - 1 - j.val) = j.val + 1 by have := j.isLt; have := bgsL_eqK; omega] at h1⟩
        let st := bgsCap j.val - (cw ⟨j.val, by have := j.isLt; have := bgsL_eqK; omega⟩).val
        sigLayer.getD j.val 0 = labelNode v (bgsEdgeLabel pos s owner j nodeIdx st (Nat.sub_le _ _)) ∧
        disclosed (bgsEdgeLabel pos s owner j nodeIdx st (Nat.sub_le _ _)) := by
  intro rem
  induction rem with
  | zero =>
    intro h0 hh st heq
    simp only [bgsVerifyOwnerClimbM, evalWithAnswerFn_pure, Nat.add_zero, pow_zero, Nat.div_one] at heq
    exact ⟨fun hc => absurd hc (lt_irrefl 0), fun _ => heq, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    intro h0 hh st heq
    have hltL : h0 < BGS_L := by omega
    let j : Fin BGS_L := ⟨BGS_L - 1 - h0, by have := bgsL_eqK; omega⟩
    have hj6 : j.val < 6 := by dsimp [j]; have := bgsL_eqK; omega
    let e := (cw ⟨j.val, hj6⟩).val
    have heLe : e ≤ bgsCap j.val := hcw ⟨j.val, hj6⟩
    let idx := leaf.val / 2 ^ h0
    have hidxLt : idx < 2 ^ (j.val + 1) := by
      have h1 := div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK) (by omega : h0 ≤ BGS_L)
      rwa [show BGS_L - h0 = j.val + 1 by dsimp [j]; have := bgsL_eqK; omega] at h1
    have hsibLt : siblingIdx idx < 2 ^ (j.val + 1) := siblingIdx_lt_pow (by omega) hidxLt
    have hx1 : idx ^^^ 1 = siblingIdx idx := by
      unfold siblingIdx
      by_cases hev : idx % 2 = 0
      · have : ∃ k, idx = 2 * k := ⟨idx / 2, by omega⟩
        rcases this with ⟨k, hk⟩; rw [hk, two_mul_xor_oneK]; simp
      · have : ∃ k, idx = 2 * k + 1 := ⟨idx / 2, by omega⟩
        rcases this with ⟨k, hk⟩; rw [hk, two_mul_add_one_xor_oneK]; simp
    unfold bgsVerifyOwnerClimbM at heq
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hj6' : BGS_L - 1 - h0 < 6 := hj6
    rw [dif_pos hj6'] at heq
    set gCur := evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val (BGS_L - 1 - h0) (leaf.val / 2 ^ h0) 0
      (bgsCap (BGS_L - 1 - h0)) st.1)
    set gSib := evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val (BGS_L - 1 - h0) ((leaf.val / 2 ^ h0) ^^^ 1)
      (bgsCap (BGS_L - 1 - h0) - (cw ⟨BGS_L - 1 - h0, hj6'⟩).val) (cw ⟨BGS_L - 1 - h0, hj6'⟩).val (sigLayer.getD (BGS_L - 1 - h0) 0))
    set left := if (leaf.val / 2 ^ h0) % 2 = 0 then gCur else gSib
    set right := if (leaf.val / 2 ^ h0) % 2 = 0 then gSib else gCur
    set curNext := h (wireBgsNode pos.val 0 s.val owner.val (BGS_L - 1 - h0) ((leaf.val / 2 ^ h0) / 2) left right)
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ BGS_L) (ha2 : a2 ≤ BGS_L)
        (hb1 : b1 < 2 ^ (BGS_L - a1)) (hb2 : b2 < 2 ^ (BGS_L - a2)),
        a1 = a2 → b1 = b2 → bgsTreeNodeSite pos s owner a1 b1 ha1 hb1 = bgsTreeNodeSite pos s owner a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    have h1 : h0 + (rem + 1) = (h0 + 1) + rem := by omega
    have h2 : (leaf.val / 2 ^ h0) / 2 ^ (rem + 1) = (leaf.val / 2 ^ (h0 + 1)) / 2 ^ rem := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show h0 + (rem + 1) = h0 + 1 + rem by omega]
    have hdiv2' : (leaf.val / 2 ^ h0) / 2 = leaf.val / 2 ^ (h0 + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hfn _ _ _ _ _ (by omega) _ (by rw [Nat.div_div_eq_div_mul, ← pow_add]; exact div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK) (by omega)) h1 h2, hdiv2'] at heq
    obtain ⟨hnextEdge, hnextTop, hrest⟩ := ih (h0 + 1) (by omega) (chainNodeOf curNext, curNext) heq
    have hidx2Lt : idx / 2 < 2 ^ j.val := by
      have hpow : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ, Nat.mul_comm]
      omega
    have hjSite : bgsTreeNodeSite pos s owner (h0 + 1) (leaf.val / 2 ^ (h0 + 1)) (by omega)
        (div_pow_ltK (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eqK) (by omega : h0 + 1 ≤ BGS_L)) =
        Site.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩ := by
      have hfn' : ∀ (b1 : Nat) (hb1 : b1 < 2 ^ (BGS_L - (h0 + 1))), b1 = idx / 2 →
          bgsTreeNodeSite pos s owner (h0 + 1) b1 (by omega) hb1 = Site.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩ := by
        rintro b1 _ rfl; rfl
      exact hfn' _ _ hdiv2'.symm
    have hmid : siteRed (.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩) curNext =
        labelNode v (.inr (.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩)) := by
      rcases Nat.eq_zero_or_pos rem with hr0 | hrpos
      · have hm0 := hnextTop hr0
        rw [hjSite] at hm0; exact hm0
      · have hE := (hnextEdge hrpos).1
        have hj0 : j.val ≠ 0 := by dsimp [j]; have := bgsL_eqK; omega
        have hne4 : BGS_L - 1 - (h0 + 1) ≠ 4 := by have := bgsL_eqK; omega
        dsimp only at hE
        unfold bgsEdgeLabel at hE
        simp only [hne4, ↓reduceDIte] at hE
        have hsite : ∀ (d1 d2 : Fin BGS_L), d1 = d2 → ∀ (i1 : Fin (2 ^ d1.val)) (i2 : Fin (2 ^ d2.val)),
            i1.val = i2.val → Site.bgsNode pos s owner d1 i1 = Site.bgsNode pos s owner d2 i2 := by
          rintro d1 _ rfl i1 i2 hi; cases Fin.ext hi; rfl
        rw [hsite _ j (Fin.ext (by dsimp [j]; have := bgsL_eqK; omega)) _ ⟨idx / 2, hidx2Lt⟩
          (by dsimp only [idx]; exact hdiv2'.symm)] at hE
        have hsr : siteRed (.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩) = chainNodeOf := by
          simp [siteRed, hj0]
        rw [hsr]; exact hE
    let nodeSite : Site := .bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩
    have hfr : frame (wireBgsNode pos.val 0 s.val owner.val j.val (idx / 2) left right) = some (nodeSite, [left, right]) := by
      have hsq : siteQuery nodeSite [left, right] = wireBgsNode pos.val 0 s.val owner.val j.val (idx / 2) left right := rfl
      rw [← hsq]; exact frame_siteQuery nodeSite [left, right] rfl
    have hne : nodeSite ≠ topRootSite := by intro hc; dsimp only [nodeSite, topRootSite] at hc; cases hc
    have hmatch : matchesSite v nodeSite (h (wireBgsNode pos.val 0 s.val owner.val j.val (idx / 2) left right)) :=
      matchesSite_of_red hne hmid
    obtain ⟨hxs, hpd⟩ := hcb _ nodeSite [left, right] hfr hmatch
    simp only [nodeSite, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hdL : disclosed (bgsEdgeLabel pos s owner j ⟨2 * (idx / 2), Nat.lt_of_succ_lt (two_mul_add_one_lt_powK hidx2Lt rfl)⟩
        (bgsCap j.val) le_rfl) := by
      rw [bgsEdgeLabel_capK]; exact hpd _ (by simp [nodeSite, parents])
    have hdR : disclosed (bgsEdgeLabel pos s owner j ⟨2 * (idx / 2) + 1, two_mul_add_one_lt_powK hidx2Lt rfl⟩
        (bgsCap j.val) le_rfl) := by
      rw [bgsEdgeLabel_capK]; exact hpd _ (by simp [nodeSite, parents])
    have hguards : (gCur = labelNode v (bgsEdgeLabel pos s owner j ⟨idx, hidxLt⟩ (bgsCap j.val) le_rfl) ∧
        disclosed (bgsEdgeLabel pos s owner j ⟨idx, hidxLt⟩ (bgsCap j.val) le_rfl)) ∧
        (gSib = labelNode v (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl) ∧
        disclosed (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl)) := by
      have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (j.val + 1)) (hb : b < 2 ^ (j.val + 1)),
          a = b → bgsEdgeLabel pos s owner j ⟨a, ha⟩ (bgsCap j.val) le_rfl =
            bgsEdgeLabel pos s owner j ⟨b, hb⟩ (bgsCap j.val) le_rfl := by
        rintro a _ _ _ rfl; rfl
      rw [← bgsEdgeLabel_capK] at hL hR
      by_cases hmod : idx % 2 = 0
      · have hmod' : leaf.val / 2 ^ h0 % 2 = 0 := hmod
        have h2m : 2 * (idx / 2) = idx := by omega
        have h2m1 : 2 * (idx / 2) + 1 = siblingIdx idx := by simp [siblingIdx, hmod]; omega
        have hL' : gCur = _ := (if_pos hmod' : left = gCur).symm.trans hL
        have hR' : gSib = _ := (if_pos hmod' : right = gSib).symm.trans hR
        exact ⟨⟨hL'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m)), (congrArg disclosed (hfn _ _ _ _ h2m)).mp hdL⟩,
          ⟨hR'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m1)), (congrArg disclosed (hfn _ _ _ _ h2m1)).mp hdR⟩⟩
      · have hmod' : ¬ (leaf.val / 2 ^ h0 % 2 = 0) := hmod
        have h2m : 2 * (idx / 2) = siblingIdx idx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (idx / 2) + 1 = idx := by omega
        have hL' : gSib = _ := (if_neg hmod' : left = gSib).symm.trans hL
        have hR' : gCur = _ := (if_neg hmod' : right = gCur).symm.trans hR
        exact ⟨⟨hR'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m1)), (congrArg disclosed (hfn _ _ _ _ h2m1)).mp hdR⟩,
          ⟨hL'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m)), (congrArg disclosed (hfn _ _ _ _ h2m)).mp hdL⟩⟩
    have hcurBack := bgsGuardChainM_edge_backwardK hcb pos s owner j ⟨idx, hidxLt⟩
      (bgsCap j.val) 0 (by omega) st.1 (by simpa only [Nat.zero_add] using hguards.1.1)
      (by simpa only [Nat.zero_add] using hguards.1.2)
    have hgSib' : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val j.val (siblingIdx idx)
        (bgsCap j.val - e) e (sigLayer.getD j.val 0)) =
        labelNode v (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl) :=
      (congrArg (fun n => evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val j.val n
        (bgsCap j.val - e) e (sigLayer.getD j.val 0))) hx1).symm.trans hguards.2.1
    have hsibBack := bgsGuardChainM_edge_backwardK hcb pos s owner j ⟨siblingIdx idx, hsibLt⟩
      e (bgsCap j.val - e) (by rw [Nat.sub_add_cancel heLe]) (sigLayer.getD j.val 0)
      (by simp only [Nat.sub_add_cancel heLe]; exact hgSib')
      (by simp only [Nat.sub_add_cancel heLe]; exact hguards.2.2)
    refine ⟨fun _ => hcurBack, fun hc => absurd hc (Nat.succ_ne_zero rem), fun j' hj1 hj2 => ?_⟩
    by_cases hjeq : h0 = BGS_L - 1 - j'.val
    · have hjEq' : j' = j := Fin.ext (by dsimp [j]; unfold BGS_L at *; omega)
      subst hjEq'
      intro nodeIdx st
      have hn : nodeIdx.val = siblingIdx idx := by
        show siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)) = siblingIdx idx
        have hjj : BGS_L - 1 - j.val = h0 := by dsimp [j]; have := bgsL_eqK; omega
        rw [hjj]
      have hfnE : ∀ (n1 n2 : Fin (2 ^ (j.val + 1))), n1.val = n2.val → ∀ (st : Nat) (hst1 hst2 : st ≤ bgsCap j.val),
          (sigLayer.getD j.val 0 = labelNode v (bgsEdgeLabel pos s owner j n2 st hst2) ∧
            disclosed (bgsEdgeLabel pos s owner j n2 st hst2)) →
          (sigLayer.getD j.val 0 = labelNode v (bgsEdgeLabel pos s owner j n1 st hst1) ∧
            disclosed (bgsEdgeLabel pos s owner j n1 st hst1)) := by
        rintro n1 n2 hn' st _ _ hx; cases Fin.ext hn'; exact hx
      exact hfnE nodeIdx ⟨siblingIdx idx, hsibLt⟩ hn st _ _ hsibBack
    · have hj1' : h0 + 1 ≤ BGS_L - 1 - j'.val := by omega
      exact hrest j' hj1' (by omega)

theorem bgsVerifyLayerM_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
    (cw : BgsDigits) (hcw : ∀ j : Fin 6, (cw j).val ≤ bgsCap j.val)
    (childRoot : Option (BitVec 256)) (hnone : ¬ s.val + 1 < BGS_R → childRoot = none)
    (hsome : s.val + 1 < BGS_R → ∃ cr, childRoot = some cr)
    (sigLayer : List Node) (hsigLen : sigLayer.length = BGS_L + 1)
    (hroot : siteRed (bgsOwnerRootSite pos s owner)
      (evalWithAnswerFn h (bgsVerifyLayerM pos.val s.val owner.val leaf.val cw childRoot sigLayer)) =
      labelNode v (.inr (bgsOwnerRootSite pos s owner))) :
    (∀ hlt : s.val + 1 < BGS_R, ∃ cr, childRoot = some cr ∧
      let childOwner : Fin BGS_O_MID := ⟨leaf.val + 32 * (owner.val % 4), by
        have hl : leaf.val < 32 := leaf.isLt; change leaf.val + 32 * (owner.val % 4) < 128; omega⟩
      siteRed (bgsOwnerRootSite pos ⟨s.val + 1, hlt⟩ childOwner) cr =
        labelNode v (.inr (bgsOwnerRootSite pos ⟨s.val + 1, hlt⟩ childOwner))) ∧
    sigLayer = bgsSavedNodes v pos s owner leaf cw ∧
    disclosed (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) (Nat.sub_le _ _)) ∧
    ∀ j : Fin BGS_L, disclosed (bgsEdgeLabel pos s owner j
      ⟨siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)), by
        have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
          (by simpa [BGS_T, BGS_L] using leaf.isLt) (by have := j.isLt; unfold BGS_L at *; omega)
        rwa [show BGS_L - (BGS_L - 1 - j.val) = j.val + 1 by have := j.isLt; unfold BGS_L at *; omega] at h1⟩
      (bgsCap j.val - (cw ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val) (Nat.sub_le _ _)) := by
  unfold bgsVerifyLayerM at hroot
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hroot
  have hdiv : leaf.val / 2 ^ 5 = 0 := Nat.div_eq_of_lt (by simpa [BGS_T] using leaf.isLt)
  set gEnd := evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val
    (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) (cw ⟨5, by decide⟩).val (sigLayer.getD BGS_L 0))
  set leafNd := evalWithAnswerFn h (bgsVerifyLeafNodeM pos.val s.val owner.val leaf.val gEnd childRoot)
  have hclimbEq :
      siteRed (bgsTreeNodeSite pos s owner (0 + BGS_L) ((leaf.val / 2 ^ 0) / 2 ^ BGS_L) (by decide)
        (by rw [pow_zero, Nat.div_one, show BGS_L = 5 by rfl, hdiv]; decide))
      (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos.val s.val owner.val cw sigLayer BGS_L 0 (leaf.val / 2 ^ 0)
        (leafNd, 0))).2 =
      labelNode v (.inr (bgsTreeNodeSite pos s owner (0 + BGS_L) ((leaf.val / 2 ^ 0) / 2 ^ BGS_L) (by decide)
        (by rw [pow_zero, Nat.div_one, show BGS_L = 5 by rfl, hdiv]; decide))) := by
    have htop5 : bgsTreeNodeSite pos s owner (0 + BGS_L) ((leaf.val / 2 ^ 0) / 2 ^ BGS_L) (by decide)
          (by rw [pow_zero, Nat.div_one, show BGS_L = 5 by rfl, hdiv]; decide) =
        bgsOwnerRootSite pos s owner := by
      have hfn : ∀ a b ha hb, a = BGS_L → b = 0 →
          bgsTreeNodeSite pos s owner a b ha hb = bgsOwnerRootSite pos s owner := by
        rintro _ _ _ _ rfl rfl; exact bgsTreeNodeSite_top pos s owner
      exact hfn _ _ _ _ (Nat.zero_add _) (by simpa [pow_zero, Nat.div_one, BGS_L] using hdiv)
    rw [htop5]; simpa only [pow_zero, Nat.div_one] using hroot
  obtain ⟨hleafE, -, hedge⟩ := bgsVerifyOwnerClimbM_backwardK hcb pos s owner leaf cw hcw sigLayer BGS_L 0 rfl _ hclimbEq
  obtain ⟨hleafNdEq0, hleafDisc0⟩ := hleafE (by decide)
  dsimp only at hleafNdEq0
  have hlab : bgsEdgeLabel pos s owner ⟨BGS_L - 1 - 0, by decide⟩
      ⟨leaf.val / 2 ^ 0, by simp only [pow_zero, Nat.div_one]; exact leaf.isLt⟩ 0 (Nat.zero_le _) =
      bgsEdgeLabel pos s owner ⟨4, by decide⟩ ⟨leaf.val, by simpa [BGS_T] using leaf.isLt⟩ 0 (Nat.zero_le _) :=
    bgsEdgeLabel_congr pos s owner _ _ rfl _ _ (by simp) _ _ _ _ rfl
  rw [hlab] at hleafNdEq0 hleafDisc0
  have hleafCap : bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl =
      .inr (.bgsLeafChain pos s owner leaf ⟨bgsCap BGS_L - 1, by decide⟩) := rfl
  have hgEndEq : gEnd = labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl) ∧
      disclosed (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl) ∧
      (∀ hlt : s.val + 1 < BGS_R, ∃ cr, childRoot = some cr ∧
        let childOwner : Fin BGS_O_MID := ⟨leaf.val + 32 * (owner.val % 4), by
          have hl : leaf.val < 32 := leaf.isLt; change leaf.val + 32 * (owner.val % 4) < 128; omega⟩
        siteRed (bgsOwnerRootSite pos ⟨s.val + 1, hlt⟩ childOwner) cr =
          labelNode v (.inr (bgsOwnerRootSite pos ⟨s.val + 1, hlt⟩ childOwner))) := by
    by_cases hlast : s.val + 1 < BGS_R
    · obtain ⟨cr, hcr⟩ := hsome hlast
      have hleafNdDef : leafNd = chainNodeOf (h (wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd
          (some (merkleNodeOf cr)))) := by
        simp only [leafNd, hcr, bgsVerifyLeafNodeM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
          evalWithAnswerFn_pure]
      rw [labelNode_bgsEdgeLabel_leaf_hash v pos s owner leaf hlast, hleafNdDef] at hleafNdEq0
      let sLeaf : Site := .bgsLeaf pos s owner leaf
      have hfrLeaf : frame (wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd (some (merkleNodeOf cr))) =
          some (sLeaf, [gEnd, merkleNodeOf cr]) := by
        have hsq : siteQuery sLeaf [gEnd, merkleNodeOf cr] =
            wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd (some (merkleNodeOf cr)) := by
          simp [sLeaf, siteQuery, hlast]
        rw [← hsq]; exact frame_siteQuery sLeaf [gEnd, merkleNodeOf cr] (by simp [sLeaf, parents_length_bgsLeaf, hlast])
      have hne : sLeaf ≠ topRootSite := by intro hc; dsimp only [sLeaf, topRootSite] at hc; cases hc
      have hmatch : matchesSite v sLeaf (h (wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd
          (some (merkleNodeOf cr)))) := by
        apply matchesSite_of_red hne
        show chainNodeOf _ = labelNode v (.inr (.bgsLeaf pos s owner leaf))
        rw [hleafNdEq0]; rfl
      obtain ⟨hxsLeaf, hpdLeaf⟩ := hcb _ sLeaf _ hfrLeaf hmatch
      simp only [hlast, ↓reduceDIte, sLeaf, parents, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] at hxsLeaf
      refine ⟨hxsLeaf.1.trans (congrArg (labelNode v) hleafCap.symm), ?_, fun _ => ⟨cr, hcr, ?_⟩⟩
      · rw [hleafCap]; exact hpdLeaf _ (by simp [sLeaf, parents, hlast])
      · dsimp only; rw [siteRed_bgsOwnerRootSite]; exact hxsLeaf.2
    · have hleafNdDef : leafNd = gEnd := by
        simp only [leafNd, hnone hlast, bgsVerifyLeafNodeM, evalWithAnswerFn_pure]
      rw [hleafNdDef, bgsEdgeLabel_leaf_top pos s owner leaf hlast] at hleafNdEq0
      rw [bgsEdgeLabel_leaf_top pos s owner leaf hlast] at hleafDisc0
      exact ⟨hleafNdEq0, hleafDisc0, fun hlt => absurd hlt hlast⟩
  have he5 : (cw ⟨5, by decide⟩).val ≤ bgsCap BGS_L := hcw ⟨5, by decide⟩
  have hleafBack := bgsGuardChainM_leaf_backwardK hcb pos s owner leaf (cw ⟨5, by decide⟩).val
    (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) (by rw [Nat.sub_add_cancel he5]) (sigLayer.getD BGS_L 0)
    (by simpa only [Nat.sub_add_cancel he5] using hgEndEq.1)
    (by simpa only [Nat.sub_add_cancel he5] using hgEndEq.2.1)
  refine ⟨hgEndEq.2.2, ?_, hleafBack.2, ?_⟩
  · apply List.ext_getElem
    · simp [hsigLen, bgsSavedNodes, bgsSavedEdges]
    · intro i hi1 hi2
      have hget : sigLayer.getD i 0 = sigLayer[i]?.getD 0 := List.getD_eq_getElem?_getD
      rw [List.getElem?_eq_getElem hi1, Option.getD_some] at hget
      rw [← hget]
      by_cases hi5 : i < BGS_L
      · let j : Fin BGS_L := ⟨i, hi5⟩
        have hstep := (hedge j (by dsimp [j]; omega) (by dsimp [j]; have : BGS_L = 5 := rfl; omega)).1
        rw [hstep]
        unfold bgsSavedNodes bgsSavedEdges
        have hfin : (List.finRange BGS_L)[i]'(by simp [hi5]) = j := Fin.ext (by simp [j])
        simp [hi5, List.getElem_finRange]
        exact congrArg (labelNode v) (bgsEdgeLabel_congr pos s owner _ _ hfin.symm _ _ (by simp [j]) _ _ _ _ (by simp [j]))
      · have hi5' : i = BGS_L := by omega
        subst hi5'
        rw [hleafBack.1]
        unfold bgsSavedNodes bgsSavedEdges
        simp
  · intro j
    exact (hedge j (by omega) (by have := j.isLt; unfold BGS_L at *; omega)).2

theorem bgsVerifyMerkleM_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    (hcb : CircuitBind h v disclosed)
    (pos : Fin (2 ^ H_TOTAL)) (uIdx : Fin BGS_O) :
    ∀ (auth : List Node) (h0 : Nat) (hh : h0 + auth.length = BGS_U - 1) (cur : BitVec 256),
      merkleNodeOf (evalWithAnswerFn h (bgsVerifyMerkleM pos.val h0 (uIdx.val / 2 ^ h0) auth cur)) =
        labelNode v (.inr (bgsMerkleSite pos (BGS_U - 1) (uIdx.val / 2 ^ (BGS_U - 1)) (by decide)
          (div_pow_ltK (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by decide)))) →
      merkleNodeOf cur = labelNode v (.inr (bgsMerkleSite pos h0 (uIdx.val / 2 ^ h0) (by omega)
        (by have := div_pow_ltK (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 ≤ BGS_U); exact this))) ∧
      auth = (List.finRange auth.length).map (fun i =>
        labelNode v (.inr (bgsMerkleSite pos (h0 + i.val) (siblingIdx ((uIdx.val / 2 ^ h0) / 2 ^ i.val)) (by omega)
          (by have hn := div_pow_ltK (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 ≤ BGS_U)
              have h1 := siblingIdx_div_pow_lt hn (by omega : i.val < BGS_U - h0)
              rwa [show BGS_U - h0 - i.val = BGS_U - (h0 + i.val) by omega] at h1)))) := by
  intro auth
  induction auth with
  | nil =>
    intro h0 hh cur heq
    have h0U : h0 = BGS_U - 1 := by simp at hh; omega
    subst h0U
    simp only [bgsVerifyMerkleM, evalWithAnswerFn_pure] at heq
    exact ⟨heq, rfl⟩
  | cons sib rest ih =>
    intro h0 hh cur heq
    have h0Lt : h0 < BGS_U := by simp at hh; omega
    let hFin : Fin BGS_U := ⟨h0, h0Lt⟩
    let nidx := uIdx.val / 2 ^ h0
    have hn : nidx < 2 ^ (BGS_U - h0) := div_pow_ltK (by simpa [BGS_O, BGS_U] using uIdx.isLt) (le_of_lt h0Lt)
    have hn2 : nidx / 2 < 2 ^ (BGS_U - (h0 + 1)) := by
      have := div_pow_ltK hn (by omega : 1 ≤ BGS_U - h0)
      rwa [show BGS_U - h0 - 1 = BGS_U - (h0 + 1) by omega] at this
    unfold bgsVerifyMerkleM at heq
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hdiv2 : uIdx.val / 2 ^ (h0 + 1) = nidx / 2 := by
      dsimp [nidx]; rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [← hdiv2] at heq
    obtain ⟨hmid, hrest⟩ := ih (h0 + 1) (by simp at hh ⊢; omega) _ heq
    let idxFin : Fin (2 ^ (BGS_U - 1 - hFin.val)) :=
      ⟨nidx / 2, by rwa [show BGS_U - 1 - hFin.val = BGS_U - (h0 + 1) by dsimp [hFin]; omega]⟩
    have hmSite : bgsMerkleSite pos (h0 + 1) (uIdx.val / 2 ^ (h0 + 1)) (by omega)
        (div_pow_ltK (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 + 1 ≤ BGS_U)) =
        .bgsMerkle pos hFin idxFin := by
      have hfn : ∀ b (hb : b < 2 ^ (BGS_U - (h0 + 1))), b = nidx / 2 →
          bgsMerkleSite pos (h0 + 1) b (by omega) hb = .bgsMerkle pos hFin idxFin := by
        rintro b _ rfl; rfl
      exact hfn _ _ hdiv2
    rw [hmSite] at hmid
    set left := if nidx % 2 = 0 then merkleNodeOf cur else sib
    set right := if nidx % 2 = 0 then sib else merkleNodeOf cur
    let mSite : Site := .bgsMerkle pos hFin idxFin
    have hfr : frame (wireBgsMerkle pos.val 0 h0 (nidx / 2) left right) = some (mSite, [left, right]) := by
      have hsq : siteQuery mSite [left, right] = wireBgsMerkle pos.val 0 h0 (nidx / 2) left right := by
        simp [mSite, siteQuery, hFin, idxFin]
      rw [← hsq]; exact frame_siteQuery mSite [left, right] rfl
    have hne : mSite ≠ topRootSite := by intro hc; dsimp only [mSite, topRootSite] at hc; cases hc
    have hw : wireBgsMerkle pos.val 0 h0 (uIdx.val / 2 ^ (h0 + 1))
        (if (uIdx.val / 2 ^ h0) % 2 = 0 then merkleNodeOf cur else sib)
        (if (uIdx.val / 2 ^ h0) % 2 = 0 then sib else merkleNodeOf cur) =
        wireBgsMerkle pos.val 0 h0 (nidx / 2) left right := by
      rw [hdiv2]
    rw [hw] at hmid
    have hmatch : matchesSite v mSite (h (wireBgsMerkle pos.val 0 h0 (nidx / 2) left right)) :=
      matchesSite_of_red hne hmid
    obtain ⟨hxs, _⟩ := hcb _ mSite [left, right] hfr hmatch
    simp only [mSite, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hcur_sib : merkleNodeOf cur = labelNode v (.inr (bgsMerkleSite pos h0 nidx (le_of_lt h0Lt) hn)) ∧
        sib = labelNode v (.inr (bgsMerkleSite pos h0 (siblingIdx nidx) (le_of_lt h0Lt)
          (siblingIdx_lt_pow (by omega) hn))) := by
      have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (BGS_U - h0)) (hb2 : b2 < 2 ^ (BGS_U - h0)),
          b1 = b2 → bgsMerkleSite pos h0 b1 (le_of_lt h0Lt) hb1 = bgsMerkleSite pos h0 b2 (le_of_lt h0Lt) hb2 := by
        rintro b1 _ _ _ rfl; rfl
      by_cases hmod : nidx % 2 = 0
      · have h2m : 2 * (nidx / 2) = nidx := by omega
        have h2m1 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hL.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m)),
          hR.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m1))⟩
      · have h2m : 2 * (nidx / 2) = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hR.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m1)),
          hL.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m))⟩
    refine ⟨hcur_sib.1, ?_⟩
    have hmap : ∀ m (hm : h0 + m = BGS_U - 1) (hmEq : m = rest.length + 1),
        (List.finRange m).map (fun i : Fin m =>
          labelNode v (.inr (bgsMerkleSite pos (h0 + i.val) (siblingIdx ((uIdx.val / 2 ^ h0) / 2 ^ i.val)) (by omega)
            (by have hn' := div_pow_ltK (Nat.lt_of_lt_of_eq uIdx.isLt bgsO_eqK)
                  (by omega : h0 ≤ BGS_U)
                have hi := i.isLt
                have h1 := siblingIdx_div_pow_lt hn' (by omega : i.val < BGS_U - h0)
                rwa [show BGS_U - h0 - i.val = BGS_U - (h0 + i.val) by omega] at h1)))) =
        labelNode v (.inr (bgsMerkleSite pos h0 (siblingIdx nidx) (le_of_lt h0Lt) (siblingIdx_lt_pow (by omega) hn))) ::
        (List.finRange rest.length).map (fun i =>
          labelNode v (.inr (bgsMerkleSite pos (h0 + 1 + i.val) (siblingIdx ((uIdx.val / 2 ^ (h0 + 1)) / 2 ^ i.val)) (by omega)
            (by have hn' := div_pow_ltK (Nat.lt_of_lt_of_eq uIdx.isLt bgsO_eqK)
                  (by omega : h0 + 1 ≤ BGS_U)
                have hi := i.isLt
                have h1 := siblingIdx_div_pow_lt hn' (by omega : i.val < BGS_U - (h0 + 1))
                rwa [show BGS_U - (h0 + 1) - i.val = BGS_U - (h0 + 1 + i.val) by omega] at h1)))) := by
      intro m hm hmEq; subst hmEq; rw [map_finRange_succ_consK]; apply congrArg₂ List.cons
      · simp only [Nat.add_zero, pow_zero, Nat.div_one]; rfl
      · apply List.map_congr_left; intro i _
        have h1 : h0 + (i.val + 1) = h0 + 1 + i.val := by omega
        have h2 : (uIdx.val / 2 ^ h0) / 2 ^ (i.val + 1) = (uIdx.val / 2 ^ (h0 + 1)) / 2 ^ i.val := by
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show h0 + (i.val + 1) = h0 + 1 + i.val by omega]
        have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ BGS_U) (ha2 : a2 ≤ BGS_U)
            (hb1 : b1 < 2 ^ (BGS_U - a1)) (hb2 : b2 < 2 ^ (BGS_U - a2)),
            a1 = a2 → b1 = b2 → bgsMerkleSite pos a1 b1 ha1 hb1 = bgsMerkleSite pos a2 b2 ha2 hb2 := by
          rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
        exact congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ _ _ _ _ h1 (by rw [h2]))
    rw [hmap (sib :: rest).length hh rfl, hcur_sib.2]; exact congrArg (List.cons _) hrest

section LeaderForest2899
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem bgsVerifyLayersM_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedDigests : List GoodDigest}
    (hfo : ForestRun h v disclosed signedDigests)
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
    have hlayer := bgsVerifyLayerM_backwardK hfo.circuitBind pos s (bgsOpenOwner gd s) (gd.leaves s)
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
          hfo.bgsLeafDisclosed pos s (bgsOpenOwner gd s) (gd.leaves s) _ (Nat.sub_le _ _) hleafDisc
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
        obtain ⟨sd, hmem, hposEq, hownEq, hdisj⟩ := hfo.bgsEdgeDisclosed pos s (bgsOpenOwner gd s) j _ _ (Nat.sub_le _ _) hdiscJ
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

theorem bgsVerifyFtsM_backwardK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedDigests : List GoodDigest}
    (hfo : ForestRun h v disclosed signedDigests)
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
  have hm := bgsVerifyMerkleM_backwardK hfo.circuitBind pos gd.uIdx [a0, a1, a2] 0 rfl owner0Root
    (by simp only [pow_zero, Nat.div_one]; exact hts.1)
  have howner0 : siteRed (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)
      (evalWithAnswerFn h (bgsVerifyLayersM gd nodes BGS_R none)) =
      labelNode v (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)) := by
    rw [siteRed_bgsOwnerRootSite]
    simpa [pow_zero, Nat.div_one, bgsMerkleSite] using hm.1
  have hl := bgsVerifyLayersM_backwardK hfo gd nodes BGS_R le_rfl none (fun _ => rfl) (fun h => by unfold BGS_R at h; omega) howner0
  refine ⟨fun s => (hl.2 s s.isLt).1, fun s => (hl.2 s s.isLt).2, ?_⟩
  rw [hA]
  unfold bgsMerkleAuthPath
  have hU := map_finRange_congrK (show BGS_U = 3 + 1 from rfl)
    (fun h : Fin BGS_U => labelNode v (.inr (bgsMerkleSite pos h.val (siblingIdx (gd.uIdx.val / 2 ^ h.val))
      (le_of_lt h.isLt) (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt) h.isLt))))
    (fun h : Fin (3 + 1) => labelNode v (.inr (bgsMerkleSite pos h.val
      (siblingIdx (gd.uIdx.val / 2 ^ h.val)) (by have := h.isLt; have : BGS_U = 4 := rfl; omega)
      (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt)
        (by have := h.isLt; have : BGS_U = 4 := rfl; omega)))))
    (fun _ _ _ => rfl)
  refine Eq.trans ?_ hU.symm
  rw [map_finRange_succK, show [a0, a1, a2, a3] = [a0, a1, a2] ++ [a3] from rfl, hts.2]
  congr 1
  rw [hm.2]
  apply map_finRange_congrK (by simp)
  intro i _ _
  simp only [Nat.zero_add, pow_zero, Nat.div_one]

end LeaderForest2899

/-! ### 3. The whole verifier on the dense design, against an abstract wire input -/

/-- What package C's wire decode hands the verifier: the parsed signature in the leader's layout (its slot
    `GC_SLOT`, the wire's `auth[3][8]`, is not read by the dense verifier) and the two node pieces carried on the
    wire (`raw`, the small quotient `sq`). -/
structure WireSig where
  p : ParsedSig
  raw : Nat
  sq : Nat

/-- The non-digit inputs of the node recomposition: the 16 gate bits READ from the message digest answer (`gateC16`,
    exactly as the leader's verifier reads them), and the raw bits and small quotient from the wire. -/
def carryOf (hAns : BitVec 256) (ws : WireSig) : CarryIn := ⟨gateC16 hAns, ws.raw, ws.sq⟩

/-- The whole verifier on the dense design: the leader's `verifyIdeal` after the signature decode, with the
    hypertree loop replaced by BindTest's `verifyHtLoopK` (one probe per layer, full counters, the node recomposed
    from the gate bits of the digest, the raw bits, the four digits and the small quotient). -/
def verifyCoreK (dd : DenseDecoders) (recomp : NodePieces → Option Node) (ctrMax : Nat → Nat)
    (msg : Message) (pk : PublicKey) (ws : WireSig) : OracleComp HashSpec (Option Unit) := do
  let hAns ← hQuery (wireHMsg ws.p.r msg)
  match decodeHMsgLo hAns with
  | none => pure none
  | some gd => do
      let children ← bgsVerifyFtsM gd (bgsNodesOf ws.p)
      let topRes ← verifyHtLoopK dd recomp ctrMax ws.p (carryOf hAns ws) D_LAYERS gd.pos.toNat children []
      match topRes with
      | none => pure none
      | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none

/-- The verify program over an abstract wire decode `decodeW` (package C). -/
def verifyIdealK (decodeW : Bytes S_BYTES → Option WireSig) (dd : DenseDecoders)
    (recomp : NodePieces → Option Node) (ctrMax : Nat → Nat)
    (input : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) :=
  match decodeW input.2.2 with
  | none => pure none
  | some ws => verifyCoreK dd recomp ctrMax input.1 input.2.1 ws

/-! ### 4. Item 2: the gate equation of `TopOK` gives the signer's message decode -/

/-- If the gate bits the verifier read are the low 16 bits of the canonical `auth[3][8]` of the decoded position,
    the verifier's decode is the signer's target-aware decode `decodeHMsgV`. This is the leader's `h39`/`hcT`/`hV`
    step (`Localize.lean`), with the gate equation supplied by BindTest's `TopOK` instead of the splice. -/
theorem decodeHMsgV_of_gate {v : CircuitVals} {ans : BitVec 256} {gd : GoodDigest}
    (hmsg : decodeHMsgLo ans = some gd)
    (hgateEq : gateC16 ans = gcLow (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)) :
    decodeHMsgV v ans = some gd := by
  have hposAns : (⟨(extractPos ans).toNat, (extractPos ans).isLt⟩ : Fin (2 ^ H_TOTAL)) =
      ⟨gd.pos.toNat, gd.pos.isLt⟩ := by
    apply Fin.ext
    show (extractPos ans).toNat = gd.pos.toNat
    have hm := hmsg
    unfold decodeHMsgLo at hm
    rw [decodeHMsg_pos hm, extractPos_gateXor]
  unfold decodeHMsgV gateTgtV
  rw [hposAns, ← hgateEq]
  exact hmsg

/-! ### 5. The canonical wire view with full counters, and the bridge to the leader's reassembly lemma -/

/-- `p` with slot `GC_SLOT` zeroed (the dense verifier does not read it). -/
def dropTop (p : ParsedSig) : ParsedSig :=
  { p with merkle := fun k => if k.val = GC_SLOT then 0 else p.merkle k }

/-- The leader's canonical wire view, with FULL counters (the leader's `mkParsedSig` reduces them mod its wire
    radix). -/
noncomputable def canonicalParsedSigK (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits)
    (r : RVal) (ctrs : Fin D_LAYERS → Nat) : ParsedSig :=
  { canonicalParsedSig v gd cws r ctrs with ctrsHt := ctrs }

/-- Bridge to the leader's `parsedSig_eq_canonical`: `p` with the node `n` at slot `GC_SLOT` and the counters
    reduced as the leader's `mkParsedSig` reduces them. -/
def fillTop (p : ParsedSig) (n : Node) (ctrs : Fin D_LAYERS → Nat) : ParsedSig :=
  { p with ctrsHt := fun l => ctrs l % htWireRadix l.val,
           merkle := fun k => if k.val = GC_SLOT then n else p.merkle k }

theorem list_ext_getDK {xs ys : List Node} (hlen : xs.length = ys.length)
    (h : ∀ i, i < xs.length → xs.getD i 0 = ys.getD i 0) : xs = ys := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hx := h i h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hx
  exact hx

theorem htStep1Of_fillTop (p : ParsedSig) (n : Node) (ctrs : Fin D_LAYERS → Nat) (l : Nat) :
    htStep1Of (fillTop p n ctrs) l = htStep1Of p l := by
  unfold htStep1Of; rfl

theorem htOthersOf_fillTop (p : ParsedSig) (n : Node) (ctrs : Fin D_LAYERS → Nat) (l : Nat) :
    htOthersOf (fillTop p n ctrs) l = htOthersOf p l := by
  unfold htOthersOf; rfl

theorem bgsNodesOf_fillTop (p : ParsedSig) (n : Node) (ctrs : Fin D_LAYERS → Nat) :
    bgsNodesOf (fillTop p n ctrs) = bgsNodesOf p := by
  have hGC : GC_SLOT = 40 := rfl
  funext k
  unfold bgsNodesOf
  by_cases h1 : k.val < 54
  · rw [dif_pos h1, dif_pos h1] <;> rfl
  · rw [dif_neg h1, dif_neg h1]
    by_cases h3 : k.val < 58
    · rw [dif_pos h3, dif_pos h3]
      exact if_neg (show ¬ (k.val - 54 = GC_SLOT) by omega)
    · rw [dif_neg h3, dif_neg h3]

theorem htAuthOf_fillTop_lt (p : ParsedSig) (n : Node) (ctrs : Fin D_LAYERS → Nat) {l : Nat} (hl : l < 3) :
    htAuthOf (fillTop p n ctrs) l = htAuthOf p l := by
  unfold htAuthOf
  apply List.map_congr_left
  intro i hi
  have hi' : i < htHeight l := List.mem_range.mp hi
  have hne : htAuthBase l + i ≠ GC_SLOT := by
    have hGC : GC_SLOT = 40 := rfl
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have e1 : htAuthBase 0 = 4 := rfl
      have e2 : htHeight 0 = 9 := rfl
      omega
    · have e1 : htAuthBase 1 = 13 := rfl
      have e2 : htHeight 1 = 9 := rfl
      omega
    · have e1 : htAuthBase 2 = 22 := rfl
      have e2 : htHeight 2 = 10 := rfl
      omega
  by_cases hb : htAuthBase l + i < MERKLE_SLOTS
  · simp only [hb, ↓reduceDIte]
    exact if_neg hne
  · simp only [hb, ↓reduceDIte]

theorem htAuthOf_fillTop_three (p : ParsedSig) (n : Node) (ctrs : Fin D_LAYERS → Nat) :
    htAuthOf (fillTop p n ctrs) 3 = spliceTop (htAuthOf p 3) n := by
  have hlenA : (htAuthOf p 3).length = 9 := length_htAuthOf p 3
  have htk : ((htAuthOf p 3).take GC_LEVEL).length = 8 := by
    rw [List.length_take, hlenA] <;> rfl
  have hB3 : htAuthBase 3 = 32 := rfl
  have hMS : MERKLE_SLOTS = 41 := rfl
  have hGC : GC_SLOT = 40 := rfl
  apply list_ext_getDK
  · have hsp : (spliceTop (htAuthOf p 3) n).length = 9 := by
      unfold spliceTop
      rw [List.length_append, htk] <;> rfl
    rw [length_htAuthOf, hsp] <;> rfl
  · intro i hi
    rw [length_htAuthOf] at hi
    have hi9 : i < 9 := hi
    have hb : htAuthBase 3 + i < MERKLE_SLOTS := by omega
    rw [getD_htAuthOf (fillTop p n ctrs) hi hb]
    unfold spliceTop
    by_cases hi8 : i < 8
    · rw [getD_append_leftK _ _ _ _ (by rw [htk]; exact hi8), List.getD_eq_getElem?_getD, List.getElem?_take,
        if_pos (show i < GC_LEVEL from hi8), ← List.getD_eq_getElem?_getD, getD_htAuthOf p hi hb]
      exact if_neg (show ¬ (htAuthBase 3 + i = GC_SLOT) by omega)
    · have hi8' : i = 8 := by omega
      subst hi8'
      rw [getD_append_rightK _ _ _ _ htk.le, htk]
      show (if htAuthBase 3 + 8 = GC_SLOT then n else p.merkle ⟨htAuthBase 3 + 8, hb⟩) = [n].getD (8 - 8) 0
      rw [if_pos (show htAuthBase 3 + 8 = GC_SLOT by omega)] <;> rfl

/-- On every layer the bridge's auth path is the one the dense verifier climbed. -/
theorem htAuthOf_fillTop (p : ParsedSig) (n : Node) (ctrs : Fin D_LAYERS → Nat) (l : Fin D_LAYERS) :
    htAuthOf (fillTop p n ctrs) l.val = authUsed p l.val n := by
  by_cases hm : l.val < 3
  · have hmb : htMerged l.val = true := by simp [htMerged, hm]
    rw [htAuthOf_fillTop_lt p n ctrs hm]
    simp [authUsed, hmb]
  · have hl3 : l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
    rw [hl3, htAuthOf_fillTop_three]
    simp [authUsed, htMerged]

/-! ### 6. Item 3: forgery localization for the whole verifier, at the level `NoForgery` consumes -/

/-- The conclusion of the localization: the digest is the signer's (target-aware message decode), the forest is
    covered and canonical, the signer's leaves are signed with `(ctrs, cws)`, the parsed signature is canonical
    outside slot `GC_SLOT` with FULL counters, the two node pieces on the wire are the canonical ones, and
    BindTest's `TopOK` and per-layer `LayerOK` hold. -/
def LocalizedK (dd : DenseDecoders) (cc : NodeCodec dd.digRadix) (h : Hash) (v : CircuitVals)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits)) (signedDigests : List GoodDigest)
    (msg : Message) (ws : WireSig) : Prop :=
  ∃ (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
    decodeHMsgV v (h (wireHMsg ws.p.r msg)) = some gd ∧
    bgsDigestCoveredGT signedDigests gd ∧
    (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
    dropTop ws.p = dropTop (canonicalParsedSigK v gd cws ws.p.r ctrs) ∧
    ws.raw = (cc.split (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).raw ∧
    ws.sq = (cc.split (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).sq ∧
    TopOK cc v (carryOf (h (wireHMsg ws.p.r msg)) ws) ⟨gd.pos.toNat, gd.pos.isLt⟩ ∧
    ∀ l : Fin D_LAYERS, LayerOK dd cc h v signedWots ws.p ⟨gd.pos.toNat, gd.pos.isLt⟩ l

section LeaderLocalizeK
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- **Forgery localization on the dense design.** The leader's `localize_forgery2899`, with BindTest's
    `verifyHtLoopK_backward` for the hypertree part, the restated forest lemmas for the forest part, and the gate
    equation of `TopOK` for the message decode. Package C's codec facts enter as hypotheses: the gate field of the
    split is the low 16 bits (`hgate`), the gate radix holds 16 bits (`hgateR`), the wire pieces are in range
    (`hws`). -/
theorem localize_forgeryK {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (dd : DenseDecoders) (cc : NodeCodec dd.digRadix) (ctrMax : Nat → Nat)
    (hctrMax : ∀ l, ctrMax l ≤ 2 ^ 24) (hgateR : 2 ^ 16 ≤ cc.gateR)
    (hgate : ∀ n : Node, (cc.split n).gate = gcLow n)
    (hrun : GoodVerificationRunK2899 dd cc h v disclosed signedWots signedDigests)
    {msg : Message} (ws : WireSig) (hws : ws.raw < cc.rawR ∧ ws.sq < cc.sqR)
    (hver : evalWithAnswerFn h (verifyCoreK dd cc.recomp ctrMax msg (pkRootOf (v.av topRootSite)) ws) =
      some ()) :
    LocalizedK dd cc h v signedWots signedDigests msg ws := by
  unfold verifyCoreK at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  cases hmsg : decodeHMsgLo (h (wireHMsg ws.p.r msg)) with
  | none => rw [hmsg] at hver; simp at hver
  | some gd =>
    rw [hmsg] at hver
    dsimp only at hver
    rw [evalWithAnswerFn_bind] at hver
    set frRoot := evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf ws.p)) with hfr_def
    rw [evalWithAnswerFn_bind] at hver
    cases hht : evalWithAnswerFn h (verifyHtLoopK dd cc.recomp ctrMax ws.p
        (carryOf (h (wireHMsg ws.p.r msg)) ws) D_LAYERS gd.pos.toNat frRoot []) with
    | none => rw [hht] at hver; simp at hver
    | some topRoot =>
      rw [hht] at hver
      dsimp only at hver
      split_ifs at hver with htop
      · let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
        have hcinR : (carryOf (h (wireHMsg ws.p.r msg)) ws).gate < cc.gateR ∧
            (carryOf (h (wireHMsg ws.p.r msg)) ws).raw < cc.rawR ∧
            (carryOf (h (wireHMsg ws.p.r msg)) ws).sq < cc.sqR :=
          ⟨lt_of_lt_of_le (gateC16_lt (h (wireHMsg ws.p.r msg))) hgateR, hws.1, hws.2⟩
        -- the hypertree part: BindTest, on the run's `toUnivK` view
        obtain ⟨hfrEq, htopOK, hlayers⟩ := verifyHtLoopK_backward dd cc ctrMax hctrMax hrun.toUnivK ws.p
          (carryOf (h (wireHMsg ws.p.r msg)) ws) hcinR pos gd.inRange frRoot topRoot hht htop
        -- the forest part: the restated leader's lemmas, on the run's forest view
        obtain ⟨hcov, hbgsLayers, hbgsAuth⟩ := bgsVerifyFtsM_backwardK hrun.toForest gd (bgsNodesOf ws.p)
          (by rw [← hfr_def]; exact hfrEq)
        -- item 2: the gate equation of `TopOK` gives the signer's target-aware message decode
        have hgateEq : gateC16 (h (wireHMsg ws.p.r msg)) = gcLow (gcNodeV v pos) :=
          htopOK.1.trans (hgate _)
        have hV : decodeHMsgV v (h (wireHMsg ws.p.r msg)) = some gd := decodeHMsgV_of_gate hmsg hgateEq
        -- the leader's per-layer choice
        let ctrs : Fin D_LAYERS → Nat := fun l => Classical.choose (hlayers l)
        let cws : Fin D_LAYERS → WotsDigits := fun l => Classical.choose (Classical.choose_spec (hlayers l))
        have hlayerSpec : ∀ l : Fin D_LAYERS,
            let w := wotsLeafOfPos l pos
            signedWots w = some (ctrs l, cws l) ∧
            ws.p.ctrsHt l = ctrs l ∧
            dd.decodePair l.val (h (wireHWots l.val w.tree.val w.leaf.val (ctrs l)
              (honestMsgPair v w).1 (honestMsgPair v w).2)) = some (cws l, topDigit cc v w) ∧
            reconstructWotsChains l.val (cws l) (htStep1Of ws.p l.val) (htOthersOf ws.p l.val) =
              htSavedChains v l w.tree w.leaf (cws l) ∧
            authUsed ws.p l.val (gcNodeV v pos) = htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl :=
          fun l => Classical.choose_spec (Classical.choose_spec (hlayers l))
        -- the leader's chain pieces
        have hpieces : ∀ l : Fin D_LAYERS,
            [htStep1Of ws.p l.val] = htStep1Piece v pos cws l ∧
            htOthersOf ws.p l.val = htOthersPiece v pos cws l := by
          intro l
          obtain ⟨_, _, _, hrec, _⟩ := hlayerSpec l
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
        -- the leader's reassembly, on the bridge view (canonical node at slot `GC_SLOT`, counters as `mkParsedSig`)
        have hbgs' : sliceNodes (bgsNodesOf (fillTop ws.p (gcNodeV v pos) ctrs)) 0 58 =
            canonicalBgsFtsNodes v gd := by
          rw [bgsNodesOf_fillTop]
          exact bgsSlices_eq_canonical v gd (bgsNodesOf ws.p) hbgsLayers hbgsAuth
        have hht' : ∀ l : Fin D_LAYERS,
            [htStep1Of (fillTop ws.p (gcNodeV v pos) ctrs) l.val] = htStep1Piece v pos cws l ∧
            htOthersOf (fillTop ws.p (gcNodeV v pos) ctrs) l.val = htOthersPiece v pos cws l ∧
            htAuthOf (fillTop ws.p (gcNodeV v pos) ctrs) l.val = htAuthPiece v pos l := by
          intro l
          refine ⟨?_, ?_, ?_⟩
          · rw [htStep1Of_fillTop]; exact (hpieces l).1
          · rw [htOthersOf_fillTop]; exact (hpieces l).2
          · rw [htAuthOf_fillTop]; exact (hlayerSpec l).2.2.2.2
        have hpEq : fillTop ws.p (gcNodeV v pos) ctrs = canonicalParsedSig v gd cws ws.p.r ctrs :=
          parsedSig_eq_canonical (p := fillTop ws.p (gcNodeV v pos) ctrs) hbgs' hht' (fun _ => rfl)
        -- back to the wire view: canonical outside slot `GC_SLOT`, full counters
        have hdrop : dropTop ws.p = dropTop (canonicalParsedSigK v gd cws ws.p.r ctrs) := by
          unfold canonicalParsedSigK
          rw [← hpEq]
          refine ParsedSig.ext' rfl ?_ rfl rfl ?_
          · funext l; exact (hlayerSpec l).2.1
          · funext k
            by_cases hk : k.val = GC_SLOT <;> simp [dropTop, fillTop, hk]
        exact ⟨gd, ctrs, cws, hV, hcov, fun l => (hlayerSpec l).1, hdrop, htopOK.2.1, htopOK.2.2.1,
          htopOK, hlayers⟩
      · simp at hver

/-- The same, from the signature bytes through the abstract wire decode. -/
theorem localize_forgeryK_bytes {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (dd : DenseDecoders) (cc : NodeCodec dd.digRadix) (ctrMax : Nat → Nat)
    (hctrMax : ∀ l, ctrMax l ≤ 2 ^ 24) (hgateR : 2 ^ 16 ≤ cc.gateR)
    (hgate : ∀ n : Node, (cc.split n).gate = gcLow n)
    (decodeW : Bytes S_BYTES → Option WireSig)
    (hwire : ∀ sig ws, decodeW sig = some ws → ws.raw < cc.rawR ∧ ws.sq < cc.sqR)
    (hrun : GoodVerificationRunK2899 dd cc h v disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdealK decodeW dd cc.recomp ctrMax
      (msg, pkRootOf (v.av topRootSite), sig)) = some ()) :
    ∃ ws : WireSig, decodeW sig = some ws ∧ LocalizedK dd cc h v signedWots signedDigests msg ws := by
  unfold verifyIdealK at hver
  cases hd : decodeW sig with
  | none => simp only [hd] at hver; simp at hver
  | some ws =>
    simp only [hd] at hver
    exact ⟨ws, rfl, localize_forgeryK dd cc ctrMax hctrMax hgateR hgate hrun ws (hwire sig ws hd) hver⟩

end LeaderLocalizeK

/-! ### 7. The last step of `no_forgery_when_good`, with the wire codec's injectivity as a hypothesis -/

/-- Package C's obligation: the wire decode is injective on what the dense verifier reads (the parsed signature
    outside slot `GC_SLOT`, the raw bits, the small quotient). -/
def WireInjective (decodeW : Bytes S_BYTES → Option WireSig) : Prop :=
  ∀ (sig1 sig2 : Bytes S_BYTES) (ws1 ws2 : WireSig), decodeW sig1 = some ws1 → decodeW sig2 = some ws2 →
    dropTop ws1.p = dropTop ws2.p → ws1.raw = ws2.raw → ws1.sq = ws2.sq → sig1 = sig2

/-- The leader's closing steps of `no_forgery_when_good` (`gd = gd'` from the same `R`, `ctrs = ctrs'` and
    `cws = cws'` from the signed leaves, then the bytes), on the dense design: a signature `sig` localized to the
    canonical pieces and the signer's signature `sig'` on the same message with the same `R`, whose wire view is
    canonical (package D's honest-signer evaluation with package C's round trip provides this), are the same bytes. -/
theorem sig_eq_signer_K {digRadix : Nat → Nat} {cc : NodeCodec digRadix} {h : Hash} {v : CircuitVals}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {decodeW : Bytes S_BYTES → Option WireSig}
    (hinj : WireInjective decodeW)
    {msg : Message} {sig sig' : Bytes S_BYTES} {ws ws' : WireSig} {gd gd' : GoodDigest}
    {ctrs ctrs' : Fin D_LAYERS → Nat} {cws cws' : Fin D_LAYERS → WotsDigits}
    (hd : decodeW sig = some ws) (hd' : decodeW sig' = some ws')
    (hr : ws.p.r = ws'.p.r)
    (hmsg : decodeHMsgV v (h (wireHMsg ws.p.r msg)) = some gd)
    (hmsg' : decodeHMsgV v (h (wireHMsg ws'.p.r msg)) = some gd')
    (hsw : ∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l))
    (hsw' : ∀ l : Fin D_LAYERS,
      signedWots (wotsLeafOfPos l ⟨gd'.pos.toNat, gd'.pos.isLt⟩) = some (ctrs' l, cws' l))
    (hp : dropTop ws.p = dropTop (canonicalParsedSigK v gd cws ws.p.r ctrs))
    (hp' : dropTop ws'.p = dropTop (canonicalParsedSigK v gd' cws' ws'.p.r ctrs'))
    (hraw : ws.raw = (cc.split (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).raw)
    (hraw' : ws'.raw = (cc.split (gcNodeV v ⟨gd'.pos.toNat, gd'.pos.isLt⟩)).raw)
    (hsq : ws.sq = (cc.split (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).sq)
    (hsq' : ws'.sq = (cc.split (gcNodeV v ⟨gd'.pos.toNat, gd'.pos.isLt⟩)).sq) :
    sig = sig' := by
  have hgd : gd = gd' := by
    rw [hr] at hmsg; rw [hmsg] at hmsg'; exact Option.some.inj hmsg'
  subst hgd
  have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
    intro l
    have h1 := hsw l
    rw [hsw' l] at h1
    injection h1 with hpr
    exact ⟨(Prod.mk.inj hpr).1.symm, (Prod.mk.inj hpr).2.symm⟩
  have hc : ctrs = ctrs' := funext fun l => (hpt l).1
  have hw : cws = cws' := funext fun l => (hpt l).2
  subst hc hw
  exact hinj sig sig' ws ws' hd hd' (by rw [hp, hp', hr]) (by rw [hraw, hraw']) (by rw [hsq, hsq'])

/-- The same, consuming the localization of the forgery directly. -/
theorem sig_eq_signer_of_localizedK {dd : DenseDecoders} {cc : NodeCodec dd.digRadix} {h : Hash}
    {v : CircuitVals} {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    {decodeW : Bytes S_BYTES → Option WireSig} (hinj : WireInjective decodeW)
    {msg : Message} {sig sig' : Bytes S_BYTES} {ws ws' : WireSig} {gd' : GoodDigest}
    {ctrs' : Fin D_LAYERS → Nat} {cws' : Fin D_LAYERS → WotsDigits}
    (hd : decodeW sig = some ws) (hloc : LocalizedK dd cc h v signedWots signedDigests msg ws)
    (hd' : decodeW sig' = some ws') (hr : ws.p.r = ws'.p.r)
    (hmsg' : decodeHMsgV v (h (wireHMsg ws'.p.r msg)) = some gd')
    (hsw' : ∀ l : Fin D_LAYERS,
      signedWots (wotsLeafOfPos l ⟨gd'.pos.toNat, gd'.pos.isLt⟩) = some (ctrs' l, cws' l))
    (hp' : dropTop ws'.p = dropTop (canonicalParsedSigK v gd' cws' ws'.p.r ctrs'))
    (hraw' : ws'.raw = (cc.split (gcNodeV v ⟨gd'.pos.toNat, gd'.pos.isLt⟩)).raw)
    (hsq' : ws'.sq = (cc.split (gcNodeV v ⟨gd'.pos.toNat, gd'.pos.isLt⟩)).sq) :
    sig = sig' := by
  obtain ⟨gd, ctrs, cws, hmsg, -, hsw, hp, hraw, hsq, -, -⟩ := hloc
  exact sig_eq_signer_K hinj hd hd' hr hmsg hmsg' hsw hsw' hp hp' hraw hraw' hsq hsq'

/-! ### 8. The run `no_forgery_when_good` builds, for the K run (target-aware binding, all-ones off-trace answer) -/

section NoForgeryK
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- The off-trace dummy answer: all ones (zero decodes under the dense decoder, rank 0 and digit 0; it is rejected
    by the dense range test, `HWots.decodePair_allOnes`). A named constant, so no simplification rewrites it. -/
def allOnesK : BitVec 256 := BitVec.allOnes 256

open Classical in
/-- The leader's off-trace oracle `h_ver` (`NoForgery.lean`) with ONE change: a query that the verifier did not make
    and that is not a circuit frame answers `allOnesK` instead of zero. -/
noncomputable def hVerK (h_real : Hash) (v : CircuitVals) (Q_ver : Query → Prop) : Hash := fun q =>
  if Q_ver q then h_real q
  else match frame q with
    | some (s, _) => v.raw s ^^^ 1#256
    | none => allOnesK

/-- The leader's construction of the run in `no_forgery_when_good`, for the K run: the local hypotheses are the
    leader's, with `hWotsK` stated with the target decoder at the canonical digit; the leader's signer-side facts
    enter as `hc24` (the signer's counters fit the 24-bit frame field) and the dense decoder's `hall`. -/
theorem goodRunK2899_of_local {dd : DenseDecoders} {cc : NodeCodec dd.digRadix} {h_real : Hash}
    {v : CircuitVals} {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (Q_ver : Query → Prop)
    (hcons : SignedConsistent sd sw)
    (hc24 : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → ctr0 < 2 ^ 24)
    (hall : ∀ l, dd.decodePair l allOnesK = none)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      matchesSite v s (h_real q) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed2899 sd sw u)
    (hWotsK : ∀ q w c lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, lt, rt) →
      sw w = some (ctr0, cw0) → dd.decodeTarget w.l.val (topDigit cc v w) (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ (lt, rt) = honestMsgPair v w) :
    GoodVerificationRunK2899 dd cc (hVerK h_real v Q_ver) v (Disclosed2899 sd sw) sw sd where
  circuitBind := by
    intro q s xs hfr hmatch
    by_cases hq : Q_ver q
    · simp only [hVerK, hq, ↓reduceIte] at hmatch
      exact hCirc q s xs hq hfr hmatch
    · simp only [hVerK, hq, ↓reduceIte, hfr] at hmatch
      exact absurd hmatch (not_matchesSite_xor v s)
  wotsBind := by
    intro w ctr lt rt ctr0 cw0 hsw hdec
    by_cases hq : Q_ver (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)
    · simp only [hVerK, hq, ↓reduceIte] at hdec
      have hRes := hWotsK _ w (ctr % 2 ^ 24) lt rt ctr0 cw0 hq (wotsFrame_wireHWots w ctr lt rt) hsw hdec
      exact ⟨hRes.1.trans (Nat.mod_eq_of_lt (hc24 w ctr0 cw0 hsw)), hRes.2⟩
    · exfalso
      have hfrNone : frame (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt) = none := by
        cases hf : frame (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt) with
        | none => rfl
        | some res =>
          have h0 := queryTag_eq_zero_of_frame hf
          have h4 := queryTag_wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
          rw [h0] at h4; simp [TAG_CIRCUIT, TAG_H_WOTS] at h4
      simp only [hVerK, hq, ↓reduceIte, hfrNone] at hdec
      rw [dd.target_iff, hall] at hdec
      cases hdec
  signedWotsValid := hcons.validWots
  bgsLeafDisclosed := disclosed_bgsLeafDisclosed sd sw
  bgsEdgeDisclosed := disclosed_bgsEdgeDisclosed sd sw
  htDisclosed := disclosed_htDisclosed sd sw

/-- `no_forgery_when_good` on the dense design up to the signer-side facts: an accepting run under the real oracle,
    every verifier query covered by the local hypotheses, localizes on the off-trace oracle `hVerK`, and the message
    digest answer there is the real one. What remains of the leader's proof is signer-side (package D): `hMsg`,
    `trial_index_unique`, the honest signer's evaluation; with package C's codec, `sig_eq_signer_K` closes it. -/
theorem localize_forgeryK_real {dd : DenseDecoders} {cc : NodeCodec dd.digRadix} {h_real : Hash}
    {v : CircuitVals} {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (ctrMax : Nat → Nat) (hctrMax : ∀ l, ctrMax l ≤ 2 ^ 24) (hgateR : 2 ^ 16 ≤ cc.gateR)
    (hgate : ∀ n : Node, (cc.split n).gate = gcLow n)
    (decodeW : Bytes S_BYTES → Option WireSig)
    (hwire : ∀ sig ws, decodeW sig = some ws → ws.raw < cc.rawR ∧ ws.sq < cc.sqR)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h_real (verifyIdealK decodeW dd cc.recomp ctrMax
      (msg, pkRootOf (v.av topRootSite), sig)) = some ())
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (verifyIdealK decodeW dd cc.recomp ctrMax
      (msg, pkRootOf (v.av topRootSite), sig)), Q_ver q)
    (hcons : SignedConsistent sd sw)
    (hc24 : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → ctr0 < 2 ^ 24)
    (hall : ∀ l, dd.decodePair l allOnesK = none)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      matchesSite v s (h_real q) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed2899 sd sw u)
    (hWotsK : ∀ q w c lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, lt, rt) →
      sw w = some (ctr0, cw0) → dd.decodeTarget w.l.val (topDigit cc v w) (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ (lt, rt) = honestMsgPair v w) :
    ∃ ws : WireSig, decodeW sig = some ws ∧
      LocalizedK dd cc (hVerK h_real v Q_ver) v sw sd msg ws ∧
      hVerK h_real v Q_ver (wireHMsg ws.p.r msg) = h_real (wireHMsg ws.p.r msg) := by
  have hcongr : evalWithAnswerFn h_real (verifyIdealK decodeW dd cc.recomp ctrMax
      (msg, pkRootOf (v.av topRootSite), sig)) =
      evalWithAnswerFn (hVerK h_real v Q_ver) (verifyIdealK decodeW dd cc.recomp ctrMax
        (msg, pkRootOf (v.av topRootSite), sig)) := by
    apply evalWithAnswerFn_congr_queriedOn
    intro q hq
    simp [hVerK, hQver q hq]
  obtain ⟨ws, hd, hloc⟩ := localize_forgeryK_bytes dd cc ctrMax hctrMax hgateR hgate decodeW hwire
    (goodRunK2899_of_local Q_ver hcons hc24 hall hCirc hWotsK) (hcongr.symm.trans hver)
  have hqMsgMem : wireHMsg ws.p.r msg ∈
      queriedOn h_real (verifyIdealK decodeW dd cc.recomp ctrMax (msg, pkRootOf (v.av topRootSite), sig)) := by
    unfold verifyIdealK verifyCoreK
    simp only [hd]
    simp [queriedOn, hQuery]
  have hqMsg : Q_ver (wireHMsg ws.p.r msg) := hQver _ hqMsgMem
  exact ⟨ws, hd, hloc, by simp [hVerK, hqMsg]⟩

end NoForgeryK

#print axioms forestRun_of_goodRun2899
#print axioms GoodVerificationRunK2899.toUnivK
#print axioms bgsVerifyFtsM_backwardK
#print axioms decodeHMsgV_of_gate
#print axioms localize_forgeryK
#print axioms localize_forgeryK_bytes
#print axioms sig_eq_signer_K
#print axioms sig_eq_signer_of_localizedK
#print axioms goodRunK2899_of_local
#print axioms localize_forgeryK_real

end ShrincsGolfCandidate.Carry1
