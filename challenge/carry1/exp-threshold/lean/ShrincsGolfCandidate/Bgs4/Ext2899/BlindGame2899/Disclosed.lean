import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Localize
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Frame

/-!
# `S = 2,883 B` blind game, §2: `Disclosed2899`, `disclosed_of_parents`, `no_forgery_when_good`
(`BlindGame2899/Disclosed.lean`)

Port of `BlindGame.lean` §2 onto the `9L5-2883` (`S = 2,883 B`) circuit.

* The disclosure predicate is `WotsPatch2899.Disclosed2899` (D180 `layerCw`, plus the bottom-layer
  sibling guard-top clause).
* `disclosed_bgsLeafDisclosed` / `disclosed_bgsEdgeDisclosed` / `disclosed_htDisclosed`: `Disclosed2899` meets the
  fields of the **widened** run `GoodVerificationRun2899` (`Localize.lean`). It does **not** meet `Circuit`'s field:
  `CoverGT.not_goodRun_disclosed2899`.
* `disclosed_of_parents`: `Disclosed2899` is upward closed (if every parent of a site is disclosed, so is the site).
* `no_forgery_when_good`: merged `H_wots` (`honestWotsSearch`,
  `honestMsgPair`), the PR retry loop (the forger's `R` must be the honest signer's first *accepted* trial
  `R_i = R_0 + i`), and the true coverage `bgsDigestCoveredGT` in the `H_msg` hypothesis.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (Disclosed2899)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- Consistency between `signedDigests` and `signedWots` (both populated together on successful signs). -/
structure SignedConsistent (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Prop where
  ofDigest : ∀ gd ∈ sd, ∀ l : Fin D_LAYERS, (sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩)).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ gd ∈ sd, w = wotsLeafOfPos w.l ⟨gd.pos.toNat, gd.pos.isLt⟩
  validWots : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → wotsValid w.l.val cw0

private theorem siblingIdx_div_two (n : Nat) : siblingIdx n / 2 = n / 2 := by
  unfold siblingIdx; split_ifs <;> omega

theorem disclosed_topRootSite (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) :
    Disclosed2899 sd sw (.inr topRootSite) :=
  Or.inl ⟨rfl, by decide⟩

theorem disclosed_htDisclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1)
    (hd : Disclosed2899 sd sw (htChainLabel w.l w.tree w.leaf ci st hst)) :
    ∃ ctr0 cw0, sw w = some (ctr0, cw0) ∧
      htW w.l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 w.l.val)⟩).val ≤ st := by
  cases st with
  | zero =>
    rcases hd with ⟨ctr0, cw0, hsw, hle⟩
    exact ⟨ctr0, cw0, hsw, by omega⟩
  | succ k =>
    rcases hd with ⟨ctr0, cw0, hsw, hle⟩
    exact ⟨ctr0, cw0, hsw, hle⟩

/-- `Disclosed2899` meets the widened leaf-guard field of `GoodVerificationRun2899`. -/
theorem disclosed_bgsLeafDisclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
    (st : Nat) (hst : st ≤ bgsCap BGS_L)
    (hd : Disclosed2899 sd sw (bgsLeafLabel pos layer owner leaf st hst)) :
    ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
      ((gd.leaves layer = leaf ∧ bgsCap BGS_L - (layerCw gd layer.val ⟨5, by decide⟩).val ≤ st) ∨
       (layer.val + 1 = BGS_R ∧ st = bgsCap BGS_L ∧ siblingIdx (gd.leaves layer).val = leaf.val ∧
        (layerCw gd layer.val ⟨4, by decide⟩).val = bgsCap 4)) := by
  cases st with
  | zero =>
    rcases hd with ⟨gd, hmem, hpos, hown, hlf, hcap⟩
    have hcap' : (layerCw gd layer.val ⟨5, by decide⟩).val = bgsCap BGS_L := hcap
    exact ⟨gd, hmem, hpos, hown, Or.inl ⟨hlf, by omega⟩⟩
  | succ k =>
    rcases hd with ⟨gd, hmem, hpos, hown, ⟨hlf, hle⟩ | ⟨h8, hk, hsib, h4⟩⟩
    · exact ⟨gd, hmem, hpos, hown, Or.inl ⟨hlf, hle⟩⟩
    · exact ⟨gd, hmem, hpos, hown, Or.inr ⟨h8, hk, hsib, h4⟩⟩

/-- `Disclosed2899` meets the edge-guard field (with the bottom layer's guard-top start node). -/
theorem disclosed_bgsEdgeDisclosed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
    (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ (depth.val + 1))) (st : Nat) (hst : st ≤ bgsCap depth.val)
    (hd : Disclosed2899 sd sw (bgsEdgeLabel pos layer owner depth nodeIdx st hst)) :
    ∃ gd ∈ sd, gd.pos.toNat = pos.val ∧ openOwner gd layer = owner ∧
      ((gd.leaves layer).val / 2 ^ (4 - depth.val) = nodeIdx.val ∨
        (siblingIdx ((gd.leaves layer).val / 2 ^ (4 - depth.val)) = nodeIdx.val ∧
          bgsCap depth.val - (layerCw gd layer.val ⟨depth.val, lt_trans depth.isLt (by decide)⟩).val ≤ st)) := by
  cases st with
  | zero =>
    unfold bgsEdgeLabel at hd
    dsimp only at hd
    by_cases h4 : depth.val = 4
    · rw [dif_pos h4] at hd
      have hfin : (⟨depth.val, lt_trans depth.isLt (by decide)⟩ : Fin 6) = ⟨4, by decide⟩ := Fin.ext h4
      by_cases hl : layer.val + 1 < BGS_R
      · rw [if_pos hl] at hd
        rcases hd with ⟨gd, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
        · refine ⟨gd, hmem, hpos, hown, Or.inl ?_⟩
          simp [h4, congrArg Fin.val hlf]
        · refine ⟨gd, hmem, hpos, hown, Or.inr ⟨?_, ?_⟩⟩
          · simpa [h4] using hsib
          · rw [hfin, hcap]; simp [h4]
      · rw [if_neg hl] at hd
        rcases hd with ⟨gd, hmem, hpos, hown, ⟨hlf, _⟩ | ⟨_, _, hsib, hcap⟩⟩
        · refine ⟨gd, hmem, hpos, hown, Or.inl ?_⟩
          simp [h4, congrArg Fin.val hlf]
        · refine ⟨gd, hmem, hpos, hown, Or.inr ⟨?_, ?_⟩⟩
          · simpa [h4] using hsib
          · rw [hfin, hcap]; simp [h4]
    · rw [dif_neg h4] at hd
      rcases hd with ⟨gd, hmem, hpos, hown⟩
      have hne0 : ¬ ((⟨depth.val + 1, by have := depth.isLt; unfold BGS_L at *; omega⟩ : Fin BGS_L).val = 0) := by
        dsimp only; omega
      rw [if_neg hne0] at hown
      rcases hown with ⟨hownEq, hEq | ⟨hsib, hcap⟩⟩
      · refine ⟨gd, hmem, hpos, hownEq, Or.inl ?_⟩
        simpa [show BGS_L - (depth.val + 1) = 4 - depth.val by unfold BGS_L; omega] using hEq
      · refine ⟨gd, hmem, hpos, hownEq, Or.inr ⟨?_, ?_⟩⟩
        · simpa [show BGS_L - (depth.val + 1) = 4 - depth.val by unfold BGS_L; omega] using hsib
        · simp only [show depth.val + 1 - 1 = depth.val by omega] at hcap
          have hfin : (⟨depth.val, by have := depth.isLt; unfold BGS_L at *; omega⟩ : Fin 6) =
              ⟨depth.val, lt_trans depth.isLt (by decide)⟩ := rfl
          rw [hfin] at hcap
          rw [hcap, Nat.sub_self]
  | succ k =>
    rcases hd with ⟨gd, hmem, hpos, hown, hdisj⟩
    exact ⟨gd, hmem, hpos, hown, hdisj⟩

/-- **Upward closure** (`disclosed_of_parents`): a site whose parents are all disclosed is disclosed. -/
theorem disclosed_of_parents (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (s : Site) (hp : ∀ u ∈ parents s, Disclosed2899 sd sw u) :
    Disclosed2899 sd sw (.inr s) := by
  cases s with
  | bgsLeafChain pos layer owner leaf step =>
    have h0 := hp (bgsLeafLabel pos layer owner leaf step.val (Nat.le_of_lt step.isLt)) (by simp [parents])
    rcases disclosed_bgsLeafDisclosed sd sw pos layer owner leaf step.val (Nat.le_of_lt step.isLt) h0 with
      ⟨gd, hm, hp', ho, ⟨hl, hle⟩ | ⟨_, hst8, _, _⟩⟩
    · have hle' : bgsCap BGS_L - (layerCw gd layer.val ⟨BGS_L, by decide⟩).val ≤ step.val := hle
      exact ⟨gd, hm, hp', ho, Or.inl ⟨hl, by omega⟩⟩
    · exact absurd hst8 (by have := step.isLt; omega)
  | bgsLeaf pos layer owner leaf =>
    have h0 := hp (.inr (.bgsLeafChain pos layer owner leaf ⟨bgsCap BGS_L - 1, by decide⟩)) (by
      unfold parents; dsimp only; split_ifs <;> simp)
    rcases h0 with ⟨gd, hm, hp', ho, ⟨hl, _⟩ | ⟨_, _, hsib, h5⟩⟩
    · exact ⟨gd, hm, hp', ho, Or.inl hl⟩
    · exact ⟨gd, hm, hp', ho, Or.inr ⟨hsib, h5⟩⟩
  | bgsEdgeChain pos layer owner depth nodeIdx step =>
    have h0 := hp (bgsEdgeLabel pos layer owner depth nodeIdx step.val (by omega)) (by simp [parents])
    rcases disclosed_bgsEdgeDisclosed sd sw pos layer owner depth nodeIdx step.val (by omega) h0 with
      ⟨gd, hm, hp', ho, hEq | ⟨hsib, hle⟩⟩
    · exact ⟨gd, hm, hp', ho, Or.inl hEq⟩
    · exact ⟨gd, hm, hp', ho, Or.inr ⟨hsib, by omega⟩⟩
  | bgsNode pos layer owner depth idx =>
    have h2lt : 2 * idx.val < 2 ^ (depth.val + 1) := by
      have h1 := idx.isLt
      rw [pow_succ]; omega
    let cap1 : Fin (bgsCap depth.val) := ⟨bgsCap depth.val - 1, by have := bgsCap_pos depth.val; omega⟩
    have h0 := hp (.inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val, h2lt⟩ cap1))
      (by dsimp only [cap1]; simp [parents])
    rcases h0 with ⟨gd, hm, hp', ho, hEq | ⟨hsib, _⟩⟩
    · have hdiv : (gd.leaves layer).val / 2 ^ (BGS_L - depth.val) = idx.val := by
        have hdl := depth.isLt; unfold BGS_L at hdl
        have hpow : 2 ^ (BGS_L - depth.val) = 2 ^ (4 - depth.val) * 2 := by
          rw [show BGS_L - depth.val = (4 - depth.val) + 1 by unfold BGS_L; omega, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul, hEq]; dsimp only; omega
      by_cases h0 : depth.val = 0
      · exact ⟨gd, hm, hp', by rw [if_pos h0]; exact ⟨Or.inl ho, Nat.lt_one_iff.mp (lt_of_lt_of_eq idx.isLt (by rw [h0, pow_zero]))⟩⟩
      · exact ⟨gd, hm, hp', by rw [if_neg h0]; exact ⟨ho, Or.inl hdiv⟩⟩
    · have hdiv2 : ((gd.leaves layer).val / 2 ^ (4 - depth.val)) / 2 = idx.val := by
        have := congrArg (· / 2) hsib
        rw [siblingIdx_div_two] at this
        dsimp only at this
        omega
      have hdiv : (gd.leaves layer).val / 2 ^ (BGS_L - depth.val) = idx.val := by
        have hdl := depth.isLt; unfold BGS_L at hdl
        have hpow : 2 ^ (BGS_L - depth.val) = 2 ^ (4 - depth.val) * 2 := by
          rw [show BGS_L - depth.val = (4 - depth.val) + 1 by unfold BGS_L; omega, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul]; exact hdiv2
      by_cases h0 : depth.val = 0
      · exact ⟨gd, hm, hp', by rw [if_pos h0]; exact ⟨Or.inl ho, Nat.lt_one_iff.mp (lt_of_lt_of_eq idx.isLt (by rw [h0, pow_zero]))⟩⟩
      · exact ⟨gd, hm, hp', by rw [if_neg h0]; exact ⟨ho, Or.inl hdiv⟩⟩
  | bgsMerkle pos h idx =>
    have h2lt : 2 * idx.val < 2 ^ (BGS_U - h.val) := by
      have h1 := idx.isLt
      have : 2 ^ (BGS_U - h.val) = 2 * 2 ^ (BGS_U - 1 - h.val) := by
        rw [show BGS_U - h.val = (BGS_U - 1 - h.val) + 1 by have := h.isLt; unfold BGS_U at *; omega, pow_succ, Nat.mul_comm]
      omega
    have h0 := hp (.inr (bgsMerkleSite pos h.val (2 * idx.val) (Nat.le_of_lt h.isLt) h2lt)) (by simp [parents])
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [bgsMerkleSite, bgsOwnerRootSite, Disclosed2899] at h0
      rcases h0 with ⟨gd, hm, hp', hown, _⟩
      rcases hown with hEq | ⟨_, hSib⟩
      · have hEqv : gd.uIdx.val = 2 * idx.val := by
          have := congrArg Fin.val hEq; simpa [openOwner, openOwnerNat] using this
        exact ⟨gd, hm, hp', Or.inl (by simp only [Nat.zero_add, pow_one]; omega)⟩
      · have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        exact ⟨gd, hm, hp', Or.inl (by simp only [Nat.zero_add, pow_one]; omega)⟩
    | succ k =>
      simp only [bgsMerkleSite, Disclosed2899] at h0
      rcases h0 with ⟨gd, hm, hp', hEq | ⟨_, hSib⟩⟩
      · refine ⟨gd, hm, hp', Or.inl ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hEq]; omega
      · refine ⟨gd, hm, hp', Or.inl ?_⟩
        have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        dsimp only at hdiv ⊢
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
  | htF l tree leaf ci step =>
    have h0 := hp (htChainLabel l tree leaf ci step.val (by omega)) (by simp [parents])
    rcases step with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      simp only [htChainLabel, Disclosed2899] at h0
      rcases h0 with ⟨ctr0, cw0, hsw, h63⟩
      exact ⟨ctr0, cw0, hsw, by omega⟩
    | succ k =>
      simp only [htChainLabel, Disclosed2899] at h0
      rcases h0 with ⟨ctr0, cw0, hsw, hle⟩
      exact ⟨ctr0, cw0, hsw, by dsimp only at hle ⊢; omega⟩
  | htLeaf l tree leaf =>
    have h0Lt : 0 < htL l.val := Security.Circuit.htL_pos l.val
    by_cases hlt : leaf.val < htN l.val
    · have h0 := hp (htChainLabel l tree leaf ⟨0, h0Lt⟩ (htW l.val - 1) le_rfl)
        (by simp only [parents, if_pos hlt, List.mem_map]; exact ⟨⟨0, h0Lt⟩, List.mem_finRange _, rfl⟩)
      rcases disclosed_htDisclosed sd sw ⟨l, tree, leaf⟩ ⟨0, h0Lt⟩ (htW l.val - 1) le_rfl h0 with
        ⟨ctr0, cw0, hsw, _⟩
      exact ⟨leaf, by simp [hsw], Or.inl rfl⟩
    · have h0 := hp (.inl (.ht l tree leaf ⟨0, h0Lt⟩))
        (by simp only [parents, if_neg hlt]; exact List.mem_cons_self)
      rcases h0 with ⟨ctr0, cw0, hsw, _⟩
      exact ⟨leaf, by simp [hsw], Or.inl rfl⟩
  | htH l tree h idx =>
    have h2lt : 2 * idx.val < 2 ^ (htHeight l.val - h.val) := by
      have h1 := idx.isLt
      have : 2 ^ (htHeight l.val - h.val) = 2 * 2 ^ (htHeight l.val - 1 - h.val) := by
        rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ, Nat.mul_comm]
      omega
    have h0 := hp (.inr (htTreeLabel l tree h.val (2 * idx.val) (by omega) h2lt)) (by simp [parents])
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      right
      simp only [htTreeLabel, Disclosed2899] at h0
      rcases h0 with ⟨lf', hsw, hEq | hSib⟩
      · exact ⟨lf', hsw, Or.inl (by simp only [Nat.zero_add, pow_one]; omega)⟩
      · have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        exact ⟨lf', hsw, Or.inl (by simp only [Nat.zero_add, pow_one]; omega)⟩
    | succ k =>
      simp only [htTreeLabel, Disclosed2899] at h0
      rcases h0 with hthr | ⟨lf', hsw, hEq | ⟨_, hSib⟩⟩
      · -- threshold disclosure is upward closed on the top tree
        left
        exact ⟨hthr.1, Nat.le_succ_of_le hthr.2⟩
      · right
        refine ⟨lf', hsw, Or.inl ?_⟩
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hEq]; omega
      · right
        refine ⟨lf', hsw, Or.inl ?_⟩
        have hdiv := congrArg (· / 2) hSib
        rw [siblingIdx_div_two] at hdiv
        dsimp only at hdiv ⊢
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

/-- A disclosed forest site (`bgsMerkleSite`) has a signed digest at its position. -/
theorem disclosed_bgsMerkleSite_pos (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U) (hi : idx < 2 ^ (BGS_U - lvl))
    (hd : Disclosed2899 sd sw (.inr (bgsMerkleSite pos lvl idx hl hi))) :
    ∃ gd ∈ sd, gd.pos.toNat = pos.val := by
  cases lvl with
  | zero =>
    simp only [bgsMerkleSite, bgsOwnerRootSite] at hd
    rcases hd with ⟨gd, hmem, hpos, _⟩
    exact ⟨gd, hmem, hpos⟩
  | succ h =>
    simp only [bgsMerkleSite] at hd
    rcases hd with ⟨gd, hmem, hpos, _⟩
    exact ⟨gd, hmem, hpos⟩

/-- A disclosed hypertree site below the top layer has a signed WOTS leaf in its tree. -/
theorem disclosed_htTreeLabel_signed (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (lvl idx : Nat) (hl : lvl ≤ htHeight l.val)
    (hi : idx < 2 ^ (htHeight l.val - lvl)) (hl3 : l.val < 3)
    (hd : Disclosed2899 sd sw (.inr (htTreeLabel l tree lvl idx hl hi))) :
    ∃ leaf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tree, leaf'⟩).isSome := by
  cases lvl with
  | zero =>
    simp only [htTreeLabel] at hd
    rcases hd with ⟨leaf', hsw, _⟩
    exact ⟨leaf', hsw⟩
  | succ h =>
    simp only [htTreeLabel] at hd
    rcases hd with ⟨hg, _⟩ | ⟨leaf', hsw, _⟩
    · exact absurd hg (by omega)
    · exact ⟨leaf', hsw⟩

/-- Merged `H_wots`: for an unsigned WOTS leaf `w` (`sw w = none`), neither child of the planted input pair
    (`honestMsgChild w b`, `b = 0, 1`) is disclosed. (Wave D: `not_disclosed_honestMsgSite`, for the single root.) -/
theorem not_disclosed_honestMsgChild {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hnone : sw w = none) (b : Fin 2) :
    ¬ Disclosed2899 sd sw (.inr (honestMsgChild w b)) := by
  intro hd
  unfold honestMsgChild at hd
  split_ifs at hd with h0
  · rcases disclosed_bgsMerkleSite_pos sd sw _ _ _ _ _ hd with ⟨gd, hmem, hpos⟩
    have his := hcons.ofDigest gd hmem ⟨0, by decide⟩
    have hwEq : wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = w := by
      rcases w with ⟨⟨l, hl⟩, ⟨tr, htr⟩, ⟨lf, hlf⟩⟩
      dsimp only at h0 hpos
      subst h0
      have hlf1024 : lf < 512 := by simpa [htHeight] using hlf
      have hdiv := htTree_zero_mul_add_leaf gd.pos.toNat
      have hlfLt : htLeaf 0 gd.pos.toNat < 512 := by simpa [htHeight] using htLeaf_lt 0 gd.pos.toNat
      unfold wotsLeafOfPos
      congr 1
      · apply Fin.ext; dsimp only; omega
      · apply Fin.ext; dsimp only; omega
    rw [hwEq, hnone] at his
    cases his
  · obtain ⟨lf', hsw'⟩ := disclosed_htTreeLabel_signed sd sw _ _ _ _ _ _
      (by dsimp only; have := w.l.isLt; unfold D_LAYERS at this; omega) hd
    · obtain ⟨gd, hmem, hwEq'⟩ := hcons.toDigest _ hsw'
      have his := hcons.ofDigest gd hmem w.l
      have hwEq : wotsLeafOfPos w.l ⟨gd.pos.toNat, gd.pos.isLt⟩ = w := by
        have htrEq : htTree (w.l.val - 1) gd.pos.toNat =
            w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val := by
          have := congrArg (fun x : WotsLeaf => x.tree.val) hwEq'
          exact this.symm
        have hsucc := htTree_succ_mul_add_leaf (w.l.val - 1) (by have := w.l.isLt; unfold D_LAYERS at *; omega) gd.pos.toNat
        rw [show w.l.val - 1 + 1 = w.l.val by omega, htrEq] at hsucc
        have hlt1 := htLeaf_lt w.l.val gd.pos.toNat
        have hlt2 := w.leaf.isLt
        have hpos2 : 0 < 2 ^ htHeight w.l.val := by positivity
        have htr' : htTree w.l.val gd.pos.toNat = w.tree.val := by
          have hd1 := congrArg (· / 2 ^ htHeight w.l.val) hsucc
          rw [Nat.mul_comm (htTree w.l.val gd.pos.toNat), Nat.mul_comm w.tree.val,
              Nat.mul_add_div hpos2, Nat.div_eq_of_lt hlt1, Nat.add_zero,
              Nat.mul_add_div hpos2, Nat.div_eq_of_lt hlt2, Nat.add_zero] at hd1
          exact hd1
        have hlf' : htLeaf w.l.val gd.pos.toNat = w.leaf.val := by
          have hm1 := congrArg (· % 2 ^ htHeight w.l.val) hsucc
          rw [Nat.mul_comm (htTree w.l.val gd.pos.toNat), Nat.mul_comm w.tree.val,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at hm1
          exact hm1
        rcases w with ⟨l, tr, lf⟩
        unfold wotsLeafOfPos
        congr 1
        · exact Fin.ext htr'
        · exact Fin.ext hlf'
      rw [hwEq, hnone] at his
      cases his


end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
