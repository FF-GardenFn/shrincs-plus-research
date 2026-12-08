-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecDisclosed
import ShrincsGolfCandidate.M167_2832.SecTransfer

/-!
# `M167_2832` Backward Verifier Extraction — Part 1: BGS-CC (`SecExtractBgs.lean`)

Zero dependency on `Bgs4.Scheme`. Exports:
- `GoodVerificationRun h v sd sw`
- Elementary reconstruction/WOTS helpers (`authTopReconstruct_strip_eq`, `auth0Reconstruct_strip_eq`,
  `wotsDigits_eq_of_le_and_sum_eq`, `decodeHWotsCarry_carry_lt`, `decodeHMsgCarry_carry_lt`,
  `decodeHWotsCarry_validX`, `htMaxCtr_lt_pow24`, `sliceChains_getD`, `sliceMerkle_getD`)
- Backward extraction through `bgsGuardChainM`, `bgsVerifyOwnerClimbM`, `bgsVerifyRoundM`,
  `bgsVerifyRoundsM`, `bgsVerifyMerkleM`, and `bgsVerifyFtsM` → `OccComplete.bgsCoveredList`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecExtract

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccComplete (KnownList bgsCoveredList)
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. `GoodVerificationRun` and Elementary Helpers -/

/-- All forest, WOTS and lower Merkle inputs use ordinary labels. Layer-three
Merkle joins are bound separately, to the committed opening. -/
def OrdinaryBindSite : Site → Prop
  | .htH l _ _ _ => l.val ≠ 3
  | _ => True

structure GoodVerificationRun (h : Hash) (v : CircuitVals)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) : Prop where
  circuitBind : ∀ (q : Query) (s : Site) (xs : List Node),
    OrdinaryBindSite s → frame q = some (s, xs) →
    matchesSite v s (h q) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u
  wotsBind : ∀ (w : WotsLeaf) (ctr : Nat) (lt rt : Node) (ctr0 : Nat) (cw0 : WotsDigits),
    sw w = some (ctr0, cw0) →
    decodeHWotsTarget w.l.val (auth0CarryOf v w)
      (h (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)) = some cw0 →
    ctr % 2 ^ 24 = ctr0 ∧ (lt, rt) = honestMsgPair v w
  signedWotsValid : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
    sw w = some (ctr0, cw0) → wotsValidX w.l.val cw0

theorem authTopReconstruct_strip_eq {rem carry : Nat} {nd : Node}
    (hc : carry < HMSG_T_MSG) (h : authTopReconstruct rem carry = some nd) :
    (authTopStrip nd).1 = rem ∧ (authTopStrip nd).2 = carry := by
  unfold authTopReconstruct at h; dsimp only at h
  split_ifs at h with hlt
  cases h
  have hlt129 : rem * HMSG_T_MSG + carry < 2 ^ 129 :=
    lt_trans hlt (lt_trans merkleRadix_lt (by decide))
  have htn : (BitVec.ofNat 129 (rem * HMSG_T_MSG + carry)).toNat = rem * HMSG_T_MSG + carry := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt129]
  unfold authTopStrip; rw [htn]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem auth0Reconstruct_strip_eq {l rem carry : Nat} {nd : Node}
    (hc : carry < htCarryT l) (h : auth0Reconstruct l rem carry = some nd) :
    (auth0Strip l nd).1 = rem ∧ (auth0Strip l nd).2 = carry := by
  unfold auth0Reconstruct at h; dsimp only at h
  split_ifs at h with hlt
  cases h
  have hlt129 : rem * htCarryT l + carry < 2 ^ 129 :=
    lt_trans hlt (lt_trans merkleRadix_lt (by decide))
  have htn : (BitVec.ofNat 129 (rem * htCarryT l + carry)).toNat = rem * htCarryT l + carry := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt129]
  unfold auth0Strip; rw [htn]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (htCarryT_pos l), Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem wotsDigits_eq_of_le_and_sum_eq {l : Nat} {v1 v2 : WotsDigits}
    (h1 : wotsValid l v1) (h2 : wotsValid l v2)
    (hle : ∀ c : Fin (htL l), wotsNat v1 c.val ≤ wotsNat v2 c.val) : v1 = v2 := by
  have hall : ∀ i : Fin 22, (v1 i).val ≤ (v2 i).val := by
    intro i
    by_cases hi : i.val < htL l
    · simpa [wotsNat, i.isLt] using hle ⟨i.val, hi⟩
    · rw [h1.2.1 i (by omega), h2.2.1 i (by omega)]
  have hsum : ∑ i : Fin 22, (v1 i).val = ∑ i : Fin 22, (v2 i).val :=
    h1.2.2.trans h2.2.2.symm
  funext i; apply Fin.ext; by_contra hne
  have hlt : (v1 i).val < (v2 i).val := lt_of_le_of_ne (hall i) hne
  have hltSum : ∑ j : Fin 22, (v1 j).val < ∑ j : Fin 22, (v2 j).val :=
    Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

theorem siblingIdx_inj {a b : Nat} (h : siblingIdx a = siblingIdx b) : a = b := by
  rw [siblingIdx_eq_ite, siblingIdx_eq_ite] at h; split_ifs at h <;> omega

theorem siblingIdx_symm {a b : Nat} (h : siblingIdx a = b) : a = siblingIdx b := by
  rw [siblingIdx_eq_ite] at h ⊢; split_ifs at h ⊢ <;> omega

theorem decodeHWotsCarry_carry_lt {l : Nat} {a : BitVec 256} {w : WotsDigits} {t : Nat}
    (h : decodeHWotsCarry l a = some (w, t)) : t < htCarryT l := by
  unfold decodeHWotsCarry at h; dsimp only at h
  split_ifs at h with hlt
  cases h; exact Nat.mod_lt _ (htCarryT_pos l)

theorem decodeHMsgCarry_carry_lt {a : BitVec 256} {gd : GoodDigest} {c : Nat}
    (h : decodeHMsgCarry a = some (gd, c)) : c < HMSG_T_MSG := by
  unfold decodeHMsgCarry at h
  split_ifs at h
  cases h; exact Nat.mod_lt _ (by decide)

theorem decodeHWotsCarry_validX {l : Nat} {a : BitVec 256} {w : WotsDigits} {t : Nat}
    (h : decodeHWotsCarry l a = some (w, t)) : wotsValidX l w :=
  ((decodeHWotsCarry_some_iff l a w t).mp h).1

theorem htMaxCtr_lt_pow24 (l : Nat) : htMaxCtr l < 2 ^ 24 := by
  rcases l with _ | _ | _ | _ | k <;> simp [htMaxCtr]

theorem sliceChains_getD (p : ParsedSig) (off len i : Nat) (hi : i < len) (hb : off + i < N_CHAINS) :
    (sliceChains p off len).getD i 0 = p.chains ⟨off + i, hb⟩ := by
  unfold sliceChains
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp [hb]

theorem sliceMerkle_getD (p : ParsedSig) (off len i : Nat) (hi : i < len) (hb : off + i < N_MERKLE_UNCARRY) :
    (sliceMerkle p off len).getD i 0 = p.merkle ⟨off + i, hb⟩ := by
  unfold sliceMerkle
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp [hb]

private theorem bgsNode_congr_depth (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val))
    {d1 d2 : Fin (bgsRoundL lay.val)} {i1 : Fin (2 ^ d1.val)} {i2 : Fin (2 ^ d2.val)}
    (hd : d1.val = d2.val) (hi : i1.val = i2.val) :
    Site.bgsNode pos lay ow d1 i1 = Site.bgsNode pos lay ow d2 i2 := by
  have hd' : d1 = d2 := Fin.ext hd; subst hd'; congr 1; exact Fin.ext hi

private theorem bgsOwnerTreeLabel_congr (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) {k1 k2 : Nat} (hk1 : k1 ≤ bgsRoundL lay.val) (hk2 : k2 ≤ bgsRoundL lay.val)
    {i1 : Fin (2 ^ (bgsRoundL lay.val - k1))} {i2 : Fin (2 ^ (bgsRoundL lay.val - k2))}
    (hk : k1 = k2) (hi : i1.val = i2.val) :
    bgsOwnerTreeLabel pos lay ow k1 hk1 i1 = bgsOwnerTreeLabel pos lay ow k2 hk2 i2 := by
  subst hk; congr 1; exact Fin.ext hi

private theorem bgsOwnerRootSite_congr (pos : Fin (2 ^ H_TOTAL))
    {r1 r2 : Fin BGS_ROUNDS} {o1 : Fin (bgsNumOwners r1.val)} {o2 : Fin (bgsNumOwners r2.val)}
    (hr : r1.val = r2.val) (ho : o1.val = o2.val) :
    bgsOwnerRootSite pos r1 o1 = bgsOwnerRootSite pos r2 o2 := by
  have hr' : r1 = r2 := Fin.ext hr; subst hr'; congr 1; exact Fin.ext ho

private theorem bgsWordGL_le_cap (b : BgsChoice) (r : Fin 11) (d : Fin 4) :
    bgsWordGL b r d ≤ bgsRoundCap r.val d.val := by
  unfold bgsWordGL bgsRoundCap
  by_cases h0 : r.val = 0
  · rw [dif_pos h0, if_pos h0]; exact r0Digit_le b.rk0 d
  · rw [dif_neg h0, if_neg h0, if_neg (by have := r.isLt; omega)]; exact rMDigit_le (b.rkM ⟨r.val - 1, by omega⟩) d

private theorem bgsWordL_le_capL (b : BgsChoice) (j : Fin 3) :
    bgsWordL b j ≤ capL j.val := rLDigit_le b.rk11 j

private theorem gd_roundDigits_11_getD (gd : GoodDigest) {j : Nat} (hj : j < 3) :
    (gd.roundDigits 11).getD j 0 = bgsWordL gd.bgs ⟨j, hj⟩ := rfl

private theorem gd_roundDigits_gl_getD (gd : GoodDigest) {r : Nat} (hr : r < 11) {d : Nat} (hd : d < 4) :
    (gd.roundDigits r).getD d 0 = bgsWordGL gd.bgs ⟨r, hr⟩ ⟨d, hd⟩ := by
  unfold GoodDigest.roundDigits bgsWordGL
  by_cases h0 : r = 0
  · rw [if_pos h0, dif_pos h0]; rfl
  · rw [if_neg h0, if_neg (by omega), dif_pos (by omega), dif_neg h0]; rfl

private theorem gd_leaf_gl_eq (gd : GoodDigest) {r : Nat} (hr : r < 11) :
    gd.leaf r = (gd.bgs.leaves0 ⟨r, hr⟩).val := by
  unfold GoodDigest.leaf; rw [dif_pos hr]; rfl

private theorem gd_roundDigit_le_cap (gd : GoodDigest) (ri : Fin BGS_ROUNDS) (d : Fin (bgsRoundL ri.val)) :
    (gd.roundDigits ri.val).getD d.val 0 ≤ bgsRoundCap ri.val d.val := by
  have h11 : ri.val = 11 ∨ ri.val < 11 := by have := ri.isLt; unfold BGS_ROUNDS at this; omega
  rcases h11 with h11 | hlt
  · have hri : ri = ⟨11, by decide⟩ := Fin.ext h11; subst hri
    have hd2 : d.val < 2 := d.isLt
    rw [gd_roundDigits_11_getD gd (by omega)]
    exact bgsWordL_le_capL gd.bgs ⟨d.val, by omega⟩
  · have hd4 : d.val < 4 := by have := d.isLt; simp [bgsRoundL, show ri.val ≠ 11 by omega] at this; omega
    rw [gd_roundDigits_gl_getD gd hlt hd4]
    exact bgsWordGL_le_cap gd.bgs ⟨ri.val, hlt⟩ ⟨d.val, hd4⟩

private theorem gd_roundDigit11_2_le_cap (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 := by
  rw [gd_roundDigits_11_getD gd (by decide)]
  exact bgsWordL_le_capL gd.bgs ⟨2, by decide⟩

/-! ### 2. BGS Backward Extraction -/

theorem bgsGuardChainM_leaf11_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    ∀ steps start (hst : start + steps ≤ capL 2) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val 11 ow.val 2 lf.val start steps nd) =
        labelNode v (bgsLeafLabel11 pos ow lf (start + steps) hst) →
      Disclosed sd sw (bgsLeafLabel11 pos ow lf (start + steps) hst) →
      nd = labelNode v (bgsLeafLabel11 pos ow lf start (by omega)) ∧
      Disclosed sd sw (bgsLeafLabel11 pos ow lf start (by omega)) := by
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
    have hstepEq : evalWithAnswerFn h (bgsGuardChainM pos.val 11 ow.val 2 lf.val (start + 1) steps
        (bgsGuardRed 11 2 start (h (wireBgsGuard pos.val 11 ow.val 2 lf.val start nd)))) =
        labelNode v (bgsLeafLabel11 pos ow lf (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : Disclosed sd sw (bgsLeafLabel11 pos ow lf (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .bgsLeaf11 pos ow lf ⟨start, by omega⟩
    have hfr : frame (wireBgsGuard pos.val 11 ow.val 2 lf.val start nd) = some (site, [nd]) :=
      frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (h (wireBgsGuard pos.val 11 ow.val 2 lf.val start nd)) := by
      apply matchesSite_of_red hne
      dsimp only [site, siteRed, labelNode_inr]
      unfold bgsGuardRed bgsLeafLabel11 at hmid
      simp only [true_and, labelNode_inr, siteRed] at hmid
      split_ifs at hmid ⊢ <;> exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] trivial hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem bgsGuardChainM_edge_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners lay.val))
    (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) :
    ∀ steps start (hst : start + steps ≤ bgsRoundCap lay.val d.val) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val lay.val ow.val d.val ni.val start steps nd) =
        labelNode v (bgsEdgeLabel pos lay ow d ni (start + steps) hst) →
      Disclosed sd sw (bgsEdgeLabel pos lay ow d ni (start + steps) hst) →
      nd = labelNode v (bgsEdgeLabel pos lay ow d ni start (by omega)) ∧
      Disclosed sd sw (bgsEdgeLabel pos lay ow d ni start (by omega)) := by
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
    have hstepEq : evalWithAnswerFn h (bgsGuardChainM pos.val lay.val ow.val d.val ni.val (start + 1) steps
        (bgsGuardRed lay.val d.val start (h (wireBgsGuard pos.val lay.val ow.val d.val ni.val start nd)))) =
        labelNode v (bgsEdgeLabel pos lay ow d ni (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : Disclosed sd sw (bgsEdgeLabel pos lay ow d ni (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .bgsEdge pos lay ow d ni ⟨start, by omega⟩
    have hfr : frame (wireBgsGuard pos.val lay.val ow.val d.val ni.val start nd) = some (site, [nd]) :=
      frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hndEq : bgsGuardRed lay.val d.val start (h (wireBgsGuard pos.val lay.val ow.val d.val ni.val start nd)) =
        chainNodeOf (h (wireBgsGuard pos.val lay.val ow.val d.val ni.val start nd)) := by
      unfold bgsGuardRed
      have hne2 : ¬ (lay.val = 11 ∧ d.val = 2 ∧ start = 0) := by
        rintro ⟨h11, hd2, _⟩; have := d.isLt; simp [bgsRoundL, h11] at this; omega
      simp [hne2]
    have hmatch : matchesSite v site (h (wireBgsGuard pos.val lay.val ow.val d.val ni.val start nd)) := by
      apply matchesSite_of_red hne
      change chainNodeOf _ = labelNode v (.inr site)
      rw [← hndEq]; exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] trivial hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem bgsVerifyOwnerClimbM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners lay.val))
    (eds : List Node) (ds : List Nat) (lf : Nat) (hlf : lf < 2 ^ bgsRoundL lay.val)
    (hds : ∀ d : Fin (bgsRoundL lay.val), ds.getD d.val 0 ≤ bgsRoundCap lay.val d.val) :
    ∀ rem k (hkr : k + rem = bgsRoundL lay.val) (cur : Node),
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos.val lay.val ow.val (bgsRoundL lay.val) eds ds rem k (lf / 2 ^ k) cur) =
        labelNode v (.inr (bgsOwnerRootSite pos lay ow)) →
      Disclosed sd sw (.inr (bgsOwnerRootSite pos lay ow)) →
      cur = labelNode v (bgsOwnerTreeLabel pos lay ow k (by omega) ⟨lf / 2 ^ k, by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact hlf⟩) ∧
      Disclosed sd sw (bgsOwnerTreeLabel pos lay ow k (by omega) ⟨lf / 2 ^ k, by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact hlf⟩) ∧
      ∀ d : Fin (bgsRoundL lay.val), d.val < rem →
        let kk := bgsRoundL lay.val - 1 - d.val
        let s := siblingIdx (lf / 2 ^ kk)
        have hsLt : s < 2 ^ (d.val + 1) := bgsOwnerSub_lt (by omega) hlf
        eds.getD d.val 0 = labelNode v (bgsEdgeLabel pos lay ow d ⟨s, hsLt⟩
          (bgsRoundCap lay.val d.val - ds.getD d.val 0) (Nat.sub_le _ _)) ∧
        Disclosed sd sw (bgsEdgeLabel pos lay ow d ⟨s, hsLt⟩
          (bgsRoundCap lay.val d.val - ds.getD d.val 0) (Nat.sub_le _ _)) := by
  intro rem
  induction rem with
  | zero =>
    intro k hkr cur heq hdisc
    have hkL : k = bgsRoundL lay.val := by omega
    have hdiv0 : lf / 2 ^ k = 0 := Nat.div_eq_of_lt (by rw [hkL]; exact hlf)
    simp only [bgsVerifyOwnerClimbM, evalWithAnswerFn_pure] at heq
    have hlbl : bgsOwnerTreeLabel pos lay ow k (by omega) ⟨lf / 2 ^ k, by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact hlf⟩ =
        .inr (bgsOwnerRootSite pos lay ow) := by
      unfold bgsOwnerTreeLabel
      rw [dif_neg (by have := bgsRoundL_pos lay.val; omega)]
      exact congrArg Sum.inr (bgsNode_congr_depth pos lay ow (by dsimp; omega) (by dsimp; omega))
    rw [hlbl]
    exact ⟨heq, hdisc, fun _ hd => absurd hd (Nat.not_lt_zero _)⟩
  | succ rem ih =>
    intro k hkr cur heq hdisc
    let dNat := bgsRoundL lay.val - 1 - k
    have hdLt : dNat < bgsRoundL lay.val := by omega
    let df : Fin (bgsRoundL lay.val) := ⟨dNat, hdLt⟩
    have hdEq : dNat = rem := by omega
    have hidxDiv : (lf / 2 ^ k) / 2 = lf / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    simp only [bgsVerifyOwnerClimbM, evalWithAnswerFn_bind] at heq
    rw [hidxDiv] at heq
    obtain ⟨hnxtEq, hnxtDisc, hremAll⟩ := ih (k + 1) (by omega) _ heq hdisc
    have hcap := bgsRoundCap_pos (ri := lay.val) (d := df.val) df.isLt
    have hidxLt : lf / 2 ^ k < 2 ^ (df.val + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show df.val + 1 + k = bgsRoundL lay.val by dsimp [df, dNat]; omega]
      exact hlf
    have hhalfLt : lf / 2 ^ (k + 1) < 2 ^ df.val := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show df.val + (k + 1) = bgsRoundL lay.val by dsimp [df, dNat]; omega]
      exact hlf
    have h21Lt : 2 * (lf / 2 ^ (k + 1)) + 1 < 2 ^ (df.val + 1) := by
      have haux : ∀ a b : Nat, a < b → 2 * a + 1 < 2 * b := by omega
      rw [pow_succ' 2 df.val]; exact haux _ _ hhalfLt
    have h20Lt : 2 * (lf / 2 ^ (k + 1)) < 2 ^ (df.val + 1) := Nat.lt_of_succ_lt h21Lt
    have hsibLt : siblingIdx (lf / 2 ^ k) < 2 ^ (df.val + 1) := bgsOwnerSub_lt (by dsimp [df, dNat]; omega) hlf
    let site : Site := .bgsNode pos lay ow df ⟨lf / 2 ^ (k + 1), hhalfLt⟩
    let gCur := evalWithAnswerFn h (bgsGuardChainM pos.val lay.val ow.val df.val (lf / 2 ^ k) 0 (bgsRoundCap lay.val df.val) cur)
    let gSib := evalWithAnswerFn h (bgsGuardChainM pos.val lay.val ow.val df.val (siblingIdx (lf / 2 ^ k))
      (bgsRoundCap lay.val df.val - ds.getD df.val 0) (ds.getD df.val 0) (eds.getD df.val 0))
    let left := if (lf / 2 ^ k) % 2 = 0 then gCur else gSib
    let right := if (lf / 2 ^ k) % 2 = 0 then gSib else gCur
    have hlblNxt : bgsOwnerTreeLabel pos lay ow (k + 1) (by omega) ⟨lf / 2 ^ (k + 1), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact hlf⟩ = .inr site := by
      unfold bgsOwnerTreeLabel
      rw [dif_neg (Nat.succ_ne_zero k)]
      exact congrArg Sum.inr (bgsNode_congr_depth pos lay ow (by dsimp [df, dNat]; omega) rfl)
    rw [hlblNxt] at hnxtEq
    have hfr : frame (wireBgsNode pos.val lay.val ow.val df.val (lf / 2 ^ (k + 1)) left right) =
        some (site, [left, right]) := frame_siteQuery site [left, right] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (h (wireBgsNode pos.val lay.val ow.val df.val (lf / 2 ^ (k + 1)) left right)) := by
      apply matchesSite_of_red hne
      simp only [evalWithAnswerFn_hQuery] at hnxtEq
      dsimp only [site, siteRed, labelNode_inr]
      have hnxt' : (if lay.val = 0 ∧ df.val = 0 then merkleNodeOf (h (wireBgsNode pos.val lay.val ow.val df.val (lf / 2 ^ (k + 1)) left right))
          else chainNodeOf (h (wireBgsNode pos.val lay.val ow.val df.val (lf / 2 ^ (k + 1)) left right))) =
          labelNode v (.inr site) := by
        simpa only [left, right, gCur, gSib, df, dNat, siblingIdx, hidxDiv] using hnxtEq
      dsimp only [site, labelNode_inr, siteRed] at hnxt'
      split_ifs at hnxt' ⊢ <;> exact hnxt'
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [left, right] trivial hfr hmatch
    have hp0 := hpd (.inr (.bgsEdge pos lay ow df ⟨2 * (lf / 2 ^ (k + 1)), h20Lt⟩
      ⟨bgsRoundCap lay.val df.val - 1, by omega⟩)) (by simp [site, parents])
    have hp1 := hpd (.inr (.bgsEdge pos lay ow df ⟨2 * (lf / 2 ^ (k + 1)) + 1, h21Lt⟩
      ⟨bgsRoundCap lay.val df.val - 1, by omega⟩)) (by simp [site, parents])
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    have hedgeCap : ∀ ni : Fin (2 ^ (df.val + 1)),
        bgsEdgeLabel pos lay ow df ni (bgsRoundCap lay.val df.val) le_rfl =
          .inr (.bgsEdge pos lay ow df ni ⟨bgsRoundCap lay.val df.val - 1, by omega⟩) := by
      intro ni
      have hpos : bgsRoundCap lay.val df.val = (bgsRoundCap lay.val df.val - 1) + 1 := by omega
      have hfn : ∀ st (hst : st ≤ bgsRoundCap lay.val df.val) (m : Nat) (hm : m < bgsRoundCap lay.val df.val),
          st = m + 1 → bgsEdgeLabel pos lay ow df ni st hst = .inr (.bgsEdge pos lay ow df ni ⟨m, hm⟩) := by
        rintro _ _ m hm rfl; rfl
      exact hfn _ _ _ _ hpos
    have hpair : (gCur = labelNode v (bgsEdgeLabel pos lay ow df ⟨lf / 2 ^ k, hidxLt⟩ (bgsRoundCap lay.val df.val) le_rfl) ∧
        Disclosed sd sw (bgsEdgeLabel pos lay ow df ⟨lf / 2 ^ k, hidxLt⟩ (bgsRoundCap lay.val df.val) le_rfl)) ∧
      (gSib = labelNode v (bgsEdgeLabel pos lay ow df ⟨siblingIdx (lf / 2 ^ k), hsibLt⟩ (bgsRoundCap lay.val df.val) le_rfl) ∧
        Disclosed sd sw (bgsEdgeLabel pos lay ow df ⟨siblingIdx (lf / 2 ^ k), hsibLt⟩ (bgsRoundCap lay.val df.val) le_rfl)) := by
      have h2m : 2 * (lf / 2 ^ (k + 1)) = 2 * ((lf / 2 ^ k) / 2) := by rw [← hidxDiv]
      by_cases hev : (lf / 2 ^ k) % 2 = 0
      · have h0 : 2 * (lf / 2 ^ (k + 1)) = lf / 2 ^ k := by omega
        have h1 : 2 * (lf / 2 ^ (k + 1)) + 1 = siblingIdx (lf / 2 ^ k) := by rw [siblingIdx_eq_ite, if_pos hev]; omega
        have hL : left = gCur := by simp [left, hev]
        have hR : right = gSib := by simp [right, hev]
        rw [hL, hR] at hxs
        have hf0 : (⟨2 * (lf / 2 ^ (k + 1)), h20Lt⟩ : Fin (2 ^ (df.val + 1))) = ⟨lf / 2 ^ k, hidxLt⟩ := Fin.ext h0
        have hf1 : (⟨2 * (lf / 2 ^ (k + 1)) + 1, h21Lt⟩ : Fin (2 ^ (df.val + 1))) = ⟨siblingIdx (lf / 2 ^ k), hsibLt⟩ := Fin.ext h1
        rw [hedgeCap, hedgeCap, ← hf0, ← hf1]
        exact ⟨⟨hxs.1, hp0⟩, ⟨hxs.2, hp1⟩⟩
      · have h0 : 2 * (lf / 2 ^ (k + 1)) = siblingIdx (lf / 2 ^ k) := by rw [siblingIdx_eq_ite, if_neg hev]; omega
        have h1 : 2 * (lf / 2 ^ (k + 1)) + 1 = lf / 2 ^ k := by omega
        have hL : left = gSib := by simp [left, hev]
        have hR : right = gCur := by simp [right, hev]
        rw [hL, hR] at hxs
        have hf0 : (⟨2 * (lf / 2 ^ (k + 1)), h20Lt⟩ : Fin (2 ^ (df.val + 1))) = ⟨siblingIdx (lf / 2 ^ k), hsibLt⟩ := Fin.ext h0
        have hf1 : (⟨2 * (lf / 2 ^ (k + 1)) + 1, h21Lt⟩ : Fin (2 ^ (df.val + 1))) = ⟨lf / 2 ^ k, hidxLt⟩ := Fin.ext h1
        rw [hedgeCap, hedgeCap, ← hf0, ← hf1]
        exact ⟨⟨hxs.2, hp1⟩, ⟨hxs.1, hp0⟩⟩
    have hcurBack := bgsGuardChainM_edge_backward hrun pos lay ow df ⟨lf / 2 ^ k, hidxLt⟩
      (bgsRoundCap lay.val df.val) 0 (by omega) cur
      (by simpa only [Nat.zero_add] using hpair.1.1) (by simpa only [Nat.zero_add] using hpair.1.2)
    have hcapSub : bgsRoundCap lay.val df.val - ds.getD df.val 0 + ds.getD df.val 0 = bgsRoundCap lay.val df.val :=
      Nat.sub_add_cancel (hds df)
    have hsibBack := bgsGuardChainM_edge_backward hrun pos lay ow df ⟨siblingIdx (lf / 2 ^ k), hsibLt⟩
      (ds.getD df.val 0) (bgsRoundCap lay.val df.val - ds.getD df.val 0) (by omega) (eds.getD df.val 0)
      (by simpa only [hcapSub] using hpair.2.1) (by simpa only [hcapSub] using hpair.2.2)
    have hlbl0 : bgsEdgeLabel pos lay ow df ⟨lf / 2 ^ k, hidxLt⟩ 0 (Nat.zero_le _) =
        bgsOwnerTreeLabel pos lay ow k (by omega) ⟨lf / 2 ^ k, by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; exact hlf⟩ := by
      rw [bgsEdgeLabel_zero_eq_ownerTreeLabel]
      exact bgsOwnerTreeLabel_congr pos lay ow _ _ (by dsimp [df, dNat]; omega) rfl
    rw [hlbl0] at hcurBack
    refine ⟨hcurBack.1, hcurBack.2, ?_⟩
    intro d hd
    by_cases hltRem : d.val < rem
    · exact hremAll d hltRem
    · have hdEqDf : d = df := Fin.ext (by dsimp [df, dNat]; omega)
      subst hdEqDf
      have hkEq : bgsRoundL lay.val - 1 - df.val = k := by dsimp [df, dNat]; omega
      simpa only [hkEq] using hsibBack

theorem bgsVerifyRoundM_gl_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig)
    (r : Fin 11) (childRoot : Node) :
    let pos := htPosToFin gd.htPos
    let rR : Fin BGS_ROUNDS := ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩
    let nextR : Fin BGS_ROUNDS := ⟨r.val + 1, by have := r.isLt; unfold BGS_ROUNDS; omega⟩
    let ow : Fin (bgsNumOwners rR.val) := ⟨gd.owner r.val, gd_owner_lt_bgsNumOwners gd r.val⟩
    let nextOw : Fin (bgsNumOwners nextR.val) := ⟨gd.owner (r.val + 1), gd_owner_lt_bgsNumOwners gd (r.val + 1)⟩
    evalWithAnswerFn h (bgsVerifyRoundM gd p r.val childRoot) =
      labelNode v (.inr (bgsOwnerRootSite pos rR ow)) →
    Disclosed sd sw (.inr (bgsOwnerRootSite pos rR ow)) →
    childRoot = labelNode v (.inr (bgsOwnerRootSite pos nextR nextOw)) ∧
    Disclosed sd sw (.inr (bgsOwnerRootSite pos nextR nextOw)) ∧
    sliceChains p (bgsRoundEdgeOff r.val) (bgsRoundL r.val) = canonicalBgsRoundEdges v gd rR ∧
    ∀ d : Fin 4,
      (∃ b ∈ histAt sd pos.val,
        bgsOwner b rR = bgsOwner gd.bgs rR ∧
        priorMeetsGL (gd.bgs.leaves0 r) (bgsWordGL gd.bgs r) (b.leaves0 r) (bgsWordGL b r) d) ∨
      (∀ x : Nibble, inSibBlock d (gd.bgs.leaves0 r) x →
        KnownList (histAt sd pos.val) nextR ((bgsOwner gd.bgs rR).shift x)) := by
  dsimp only
  intro heq hdisc
  let pos := htPosToFin gd.htPos
  let rR : Fin BGS_ROUNDS := ⟨r.val, by have := r.isLt; unfold BGS_ROUNDS; omega⟩
  let nextR : Fin BGS_ROUNDS := ⟨r.val + 1, by have := r.isLt; unfold BGS_ROUNDS; omega⟩
  let ow : Fin (bgsNumOwners rR.val) := ⟨gd.owner r.val, gd_owner_lt_bgsNumOwners gd r.val⟩
  let nextOw : Fin (bgsNumOwners nextR.val) := ⟨gd.owner (r.val + 1), gd_owner_lt_bgsNumOwners gd (r.val + 1)⟩
  have hne11 : r.val ≠ 11 := by have := r.isLt; omega
  have hL4 : bgsRoundL r.val = 4 := by unfold bgsRoundL; simp [hne11]
  unfold bgsVerifyRoundM at heq; dsimp only at heq
  rw [if_neg hne11, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at heq
  have hposEq : gd.posNat = pos.val := rfl
  have hlfLt : gd.leaf r.val < 2 ^ bgsRoundL rR.val := gd_leaf_lt gd r.val
  have hcl := bgsVerifyOwnerClimbM_backward hrun pos rR ow
    (sliceChains p (bgsRoundEdgeOff r.val) (bgsRoundL r.val)) (gd.roundDigits r.val) (gd.leaf r.val) hlfLt
    (gd_roundDigit_le_cap gd rR) (bgsRoundL rR.val) 0 (by simp)
    (chainNodeOf (h (wireBgsLeafGL gd.posNat r.val (gd.owner r.val) (gd.leaf r.val) childRoot)))
    (by simpa only [hposEq, pow_zero, Nat.div_one] using heq) hdisc
  have hlf16 : gd.leaf r.val < 16 := by rw [hL4] at hlfLt; exact hlfLt
  let site : Site := .bgsLeafGL pos r ow ⟨gd.leaf r.val, hlf16⟩
  have hlbl0 : bgsOwnerTreeLabel pos rR ow 0 (Nat.zero_le _) ⟨gd.leaf r.val / 2 ^ 0, by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.zero_le _)]; exact hlfLt⟩ =
      .inr site := by
    unfold bgsOwnerTreeLabel; rw [dif_pos rfl]
    unfold bgsEdgeLabel; dsimp only
    rw [dif_pos (by have := bgsRoundL_pos rR.val; omega), dif_neg hne11]
    apply congrArg Sum.inr
    dsimp only [site]; congr 1
    exact Fin.ext (by simp)
  rw [hlbl0] at hcl
  have hfr : frame (wireBgsLeafGL pos.val r.val ow.val (gd.leaf r.val) childRoot) = some (site, [childRoot]) :=
    frame_siteQuery site [childRoot] rfl
  have hneTop : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
  have hmatch : matchesSite v site (h (wireBgsLeafGL pos.val r.val ow.val (gd.leaf r.val) childRoot)) := by
    apply matchesSite_of_red hneTop
    change chainNodeOf _ = labelNode v (.inr site)
    exact hcl.1
  obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [childRoot] trivial hfr hmatch
  have hnextOwEq : (ow.val % 16) * 16 + gd.leaf r.val = nextOw.val := by
    have h1 := bgsOwner_addr_eq gd.bgs nextR
    have h2 := bgsOwner_succ gd.bgs r
    rw [h2, Owner.shift_addr] at h1
    have h3 := bgsOwner_addr_eq gd.bgs rR
    have hmod2 : (bgsOwner gd.bgs rR).addr % 16 = (bgsOwner gd.bgs rR).recent.val := by
      unfold Owner.addr; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (bgsOwner gd.bgs rR).recent.isLt]
    have hlfV : (gd.bgs.leaves0 r).val = gd.leaf r.val := (gd_leaf_gl_eq gd r.isLt).symm
    dsimp only [ow, nextOw, GoodDigest.owner, GoodDigest.bgs, nextR, rR] at h1 h3 hmod2 hlfV ⊢
    rw [← h1, ← h3, hmod2, hlfV]
  have hparSite : bgsOwnerRootSite pos nextR ⟨(ow.val % 16) * 16 + gd.leaf r.val, by
      have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [nextR, bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩ =
      bgsOwnerRootSite pos nextR nextOw :=
    bgsOwnerRootSite_congr pos rfl hnextOwEq
  simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
  rw [hparSite] at hxs
  have hchildDisc : Disclosed sd sw (.inr (bgsOwnerRootSite pos nextR nextOw)) := by
    rw [← hparSite]
    exact hpd (.inr (bgsOwnerRootSite pos nextR ⟨(ow.val % 16) * 16 + gd.leaf r.val, by
      have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [nextR, bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩))
      (by simp [site, parents, nextR])
  have hedges : sliceChains p (bgsRoundEdgeOff r.val) (bgsRoundL r.val) = canonicalBgsRoundEdges v gd rR := by
    apply List.ext_getElem (by simp [sliceChains, canonicalBgsRoundEdges, rR])
    intro d hd1 hd2
    simp only [sliceChains, List.length_map, List.length_range] at hd1
    have hget : (sliceChains p (bgsRoundEdgeOff r.val) (bgsRoundL r.val))[d] =
        (sliceChains p (bgsRoundEdgeOff r.val) (bgsRoundL r.val)).getD d 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [sliceChains] using hd1), Option.getD_some]
    rw [hget]
    let df : Fin (bgsRoundL rR.val) := (List.finRange (bgsRoundL rR.val))[d]'(by simp [rR]; exact hd1)
    have hdf : df.val = d := by simp [df]
    have hed := (hcl.2.2 df (by rw [hdf]; exact hd1)).1
    simpa only [canonicalBgsRoundEdges, List.getElem_map, df, hdf] using hed
  refine ⟨hxs, hchildDisc, hedges, ?_⟩
  intro d
  have hdL : d.val < bgsRoundL rR.val := by dsimp [rR]; rw [hL4]; exact d.isLt
  have hedDisc := (hcl.2.2 ⟨d.val, hdL⟩ hdL).2
  have hownEq : ownerOf rR ow = bgsOwner gd.bgs rR := (bgsOwner_eq_ownerOf gd rR).symm
  have hsub3 : bgsRoundL rR.val - 1 - d.val = 3 - d.val := by dsimp [rR]; rw [hL4]
  have hdis := disclosed_bgsEdgeLabel_gl pos r ow ⟨d.val, hdL⟩
    ⟨siblingIdx (gd.leaf r.val / 2 ^ (bgsRoundL rR.val - 1 - d.val)),
      bgsOwnerSub_lt (by rw [hsub3]; have := d.isLt; dsimp [rR]; rw [hL4]; omega) hlfLt⟩
    (bgsRoundCap rR.val d.val - (gd.roundDigits rR.val).getD d.val 0) (Nat.sub_le _ _) hedDisc
  have hlfG : gd.leaf r.val = (gd.bgs.leaves0 r).val := gd_leaf_gl_eq gd r.isLt
  have hdigEq : (gd.roundDigits rR.val).getD d.val 0 = bgsWordGL gd.bgs r d := gd_roundDigits_gl_getD gd r.isLt d.isLt
  have hcapGe : bgsWordGL gd.bgs r d ≤ bgsRoundCap rR.val d.val := bgsWordGL_le_cap gd.bgs r d
  rcases hdis with ⟨b, hb, hbo, hdir | ⟨hsib, hwt⟩⟩ | hsk
  · left; refine ⟨b, hb, hbo.trans hownEq, Or.inl ?_⟩
    unfold inSibBlock; dsimp only at hdir; rw [hsub3, hlfG] at hdir; exact hdir
  · left; refine ⟨b, hb, hbo.trans hownEq, Or.inr ⟨?_, ?_⟩⟩
    · unfold inSameSubtree; dsimp only at hsib; rw [hsub3, hlfG] at hsib; exact siblingIdx_inj hsib
    · dsimp only at hwt; rw [hdigEq] at hwt
      have hcapB : bgsWordGL b r d ≤ bgsRoundCap r.val d.val := bgsWordGL_le_cap b r d
      have hcapG : bgsWordGL gd.bgs r d ≤ bgsRoundCap r.val d.val := bgsWordGL_le_cap gd.bgs r d
      change bgsRoundCap r.val d.val - bgsWordGL b r d ≤ bgsRoundCap r.val d.val - bgsWordGL gd.bgs r d at hwt
      omega
  · right; intro x hx
    rw [← hownEq]
    apply hsk x
    dsimp only [inSibBlock] at hx
    dsimp only; rw [hsub3, hlfG]; exact hx

theorem bgsVerifyRoundM_11_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
    let pos := htPosToFin gd.htPos
    let r11 : Fin BGS_ROUNDS := ⟨11, by decide⟩
    let ow : Fin (bgsNumOwners 11) := ⟨gd.owner 11, gd_owner_lt_bgsNumOwners gd 11⟩
    evalWithAnswerFn h (bgsVerifyRoundM gd p 11 childRoot) =
      labelNode v (.inr (bgsOwnerRootSite pos r11 ow)) →
    Disclosed sd sw (.inr (bgsOwnerRootSite pos r11 ow)) →
    p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd ∧
    sliceChains p (bgsRoundEdgeOff 11) (bgsRoundL 11) = canonicalBgsRoundEdges v gd r11 ∧
    ∀ j : Fin 3, ∃ b ∈ histAt sd pos.val,
      bgsOwner b r11 = bgsOwner gd.bgs r11 ∧
      priorMeetsLGT gd.bgs.leaf11 (bgsWordL gd.bgs) b.leaf11 (bgsWordL b) j := by
  dsimp only
  intro heq hdisc
  let pos := htPosToFin gd.htPos
  let r11 : Fin BGS_ROUNDS := ⟨11, by decide⟩
  let ow : Fin (bgsNumOwners 11) := ⟨gd.owner 11, gd_owner_lt_bgsNumOwners gd 11⟩
  let ow256 : Fin 256 := ⟨gd.owner 11, by simpa [bgsNumOwners] using gd_owner_lt_bgsNumOwners gd 11⟩
  unfold bgsVerifyRoundM at heq; dsimp only at heq
  rw [if_pos rfl, evalWithAnswerFn_bind] at heq
  have hposEq : gd.posNat = pos.val := rfl
  have hlfLt : gd.leaf 11 < 2 ^ bgsRoundL 11 := gd_leaf_lt gd 11
  have hcl := bgsVerifyOwnerClimbM_backward hrun pos r11 ow
    (sliceChains p (bgsRoundEdgeOff 11) (bgsRoundL 11)) (gd.roundDigits 11) (gd.leaf 11) hlfLt
    (gd_roundDigit_le_cap gd r11) (bgsRoundL 11) 0 (by decide)
    (evalWithAnswerFn h (bgsGuardChainM gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11)
      (capL 2 - (gd.roundDigits 11).getD 2 0) ((gd.roundDigits 11).getD 2 0) (p.step1 ⟨0, by decide⟩)))
    (by simpa only [hposEq, pow_zero, Nat.div_one] using heq) hdisc
  have hlbl0 : bgsOwnerTreeLabel pos r11 ow 0 (Nat.zero_le _) ⟨gd.leaf 11 / 2 ^ 0, by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (Nat.zero_le _)]; exact hlfLt⟩ =
      bgsLeafLabel11 pos ow256 gd.leaf11 (capL 2) le_rfl := by
    unfold bgsOwnerTreeLabel; rw [dif_pos rfl]
    unfold bgsEdgeLabel; dsimp only
    rw [dif_pos (by decide), dif_pos rfl]
    apply congrArg Sum.inr
    congr 1; exact Fin.ext (by simp [GoodDigest.leaf])
  rw [hlbl0] at hcl
  have hd2Le : (gd.roundDigits 11).getD 2 0 ≤ capL 2 := gd_roundDigit11_2_le_cap gd
  have hcapSub2 : capL 2 - (gd.roundDigits 11).getD 2 0 + (gd.roundDigits 11).getD 2 0 = capL 2 :=
    Nat.sub_add_cancel hd2Le
  have hlf11Back := bgsGuardChainM_leaf11_backward hrun pos ow256 gd.leaf11
    ((gd.roundDigits 11).getD 2 0) (capL 2 - (gd.roundDigits 11).getD 2 0) (by omega) (p.step1 ⟨0, by decide⟩)
    (by
      have h1 : evalWithAnswerFn h (bgsGuardChainM pos.val 11 ow256.val 2 gd.leaf11.val
          (capL 2 - (gd.roundDigits 11).getD 2 0) ((gd.roundDigits 11).getD 2 0) (p.step1 ⟨0, by decide⟩)) =
          labelNode v (bgsLeafLabel11 pos ow256 gd.leaf11 (capL 2) le_rfl) := hcl.1
      simpa only [hcapSub2] using h1)
    (by simpa only [hcapSub2] using hcl.2.1)
  have hedges : sliceChains p (bgsRoundEdgeOff 11) (bgsRoundL 11) = canonicalBgsRoundEdges v gd r11 := by
    apply List.ext_getElem (by simp [sliceChains, canonicalBgsRoundEdges, r11])
    intro d hd1 hd2
    simp only [sliceChains, List.length_map, List.length_range] at hd1
    have hget : (sliceChains p (bgsRoundEdgeOff 11) (bgsRoundL 11))[d] =
        (sliceChains p (bgsRoundEdgeOff 11) (bgsRoundL 11)).getD d 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [sliceChains] using hd1), Option.getD_some]
    rw [hget]
    let df : Fin (bgsRoundL r11.val) := (List.finRange (bgsRoundL r11.val))[d]'(by simp [r11]; exact hd1)
    have hdf : df.val = d := by simp [df]
    have hed := (hcl.2.2 df (by rw [hdf]; exact hd1)).1
    simpa only [canonicalBgsRoundEdges, List.getElem_map, df, hdf] using hed
  have hownEq : ownerOf r11 ow = bgsOwner gd.bgs r11 := (bgsOwner_eq_ownerOf gd r11).symm
  have hL2 : bgsRoundL r11.val = 2 := rfl
  refine ⟨hlf11Back.1, hedges, ?_⟩
  intro j
  fin_cases j
  · have hedDisc := (hcl.2.2 ⟨0, by decide⟩ (by decide)).2
    obtain ⟨b, hb, hbo, hdir | ⟨hsib, hwt⟩⟩ := disclosed_bgsEdgeLabel_11 pos ow ⟨0, by decide⟩ _ _ _ hedDisc
    · refine ⟨b, hb, hbo.trans hownEq, ?_⟩
      unfold priorMeetsLGT; rw [if_pos rfl]; left
      dsimp only at hdir; rw [hL2] at hdir
      simpa [siblingIdx, GoodDigest.leaf, GoodDigest.bgs] using hdir
    · refine ⟨b, hb, hbo.trans hownEq, ?_⟩
      unfold priorMeetsLGT; rw [if_pos rfl]; right
      have h0Eq : (gd.roundDigits 11).getD 0 0 = bgsWordL gd.bgs ⟨0, by decide⟩ := gd_roundDigits_11_getD gd (by decide)
      have hcapB : bgsWordL b ⟨0, by decide⟩ ≤ capL 0 := bgsWordL_le_capL b ⟨0, by decide⟩
      have hcapG : bgsWordL gd.bgs ⟨0, by decide⟩ ≤ capL 0 := bgsWordL_le_capL gd.bgs ⟨0, by decide⟩
      refine ⟨?_, ?_⟩
      · dsimp only at hsib; rw [hL2] at hsib
        exact siblingIdx_inj (by simpa [GoodDigest.leaf, GoodDigest.bgs] using hsib)
      · dsimp only at hwt; rw [h0Eq] at hwt
        change capL 0 - bgsWordL b ⟨0, by decide⟩ ≤ capL 0 - bgsWordL gd.bgs ⟨0, by decide⟩ at hwt
        change bgsWordL gd.bgs ⟨0, by decide⟩ ≤ bgsWordL b ⟨0, by decide⟩; omega
  · have hedDisc := (hcl.2.2 ⟨1, by decide⟩ (by decide)).2
    obtain ⟨b, hb, hbo, hdir | ⟨hsib, hwt⟩⟩ := disclosed_bgsEdgeLabel_11 pos ow ⟨1, by decide⟩ _ _ _ hedDisc
    · refine ⟨b, hb, hbo.trans hownEq, ?_⟩
      unfold priorMeetsLGT; rw [if_neg (by decide), if_pos rfl]; left
      dsimp only at hdir; rw [hL2] at hdir
      simpa [siblingIdx, GoodDigest.leaf, GoodDigest.bgs] using hdir
    · refine ⟨b, hb, hbo.trans hownEq, ?_⟩
      unfold priorMeetsLGT; rw [if_neg (by decide), if_pos rfl]; right
      have h1Eq : (gd.roundDigits 11).getD 1 0 = bgsWordL gd.bgs ⟨1, by decide⟩ := gd_roundDigits_11_getD gd (by decide)
      have hcapB : bgsWordL b ⟨1, by decide⟩ ≤ capL 1 := bgsWordL_le_capL b ⟨1, by decide⟩
      have hcapG : bgsWordL gd.bgs ⟨1, by decide⟩ ≤ capL 1 := bgsWordL_le_capL gd.bgs ⟨1, by decide⟩
      refine ⟨?_, ?_⟩
      · dsimp only at hsib; rw [hL2] at hsib
        exact siblingIdx_inj (by simpa [GoodDigest.leaf, GoodDigest.bgs] using hsib)
      · dsimp only at hwt; rw [h1Eq] at hwt
        change capL 1 - bgsWordL b ⟨1, by decide⟩ ≤ capL 1 - bgsWordL gd.bgs ⟨1, by decide⟩ at hwt
        change bgsWordL gd.bgs ⟨1, by decide⟩ ≤ bgsWordL b ⟨1, by decide⟩; omega
  · obtain ⟨b, hb, hbo, hbody⟩ := disclosed_bgsLeafLabel11 pos ow256 gd.leaf11 _ _ hlf11Back.2
    have h2Eq : (gd.roundDigits 11).getD 2 0 = bgsWordL gd.bgs ⟨2, by decide⟩ := gd_roundDigits_11_getD gd (by decide)
    have hcapB : bgsWordL b ⟨2, by decide⟩ ≤ capL 2 := bgsWordL_le_capL b ⟨2, by decide⟩
    have hcapG : bgsWordL gd.bgs ⟨2, by decide⟩ ≤ capL 2 := bgsWordL_le_capL gd.bgs ⟨2, by decide⟩
    refine ⟨b, hb, hbo.trans hownEq, ?_⟩
    unfold priorMeetsLGT; rw [if_neg (by decide), if_neg (by decide)]
    rw [h2Eq] at hbody
    by_cases hw0 : bgsWordL gd.bgs ⟨2, by decide⟩ = 0
    · rw [if_pos (by omega)] at hbody
      rcases hbody with hl | ⟨hs, hw1⟩
      · left; exact ⟨congrArg Fin.val hl, by change bgsWordL gd.bgs ⟨2, by decide⟩ ≤ bgsWordL b ⟨2, by decide⟩; omega⟩
      · right; refine ⟨hw0, siblingIdx_symm hs, hw1⟩
    · rw [if_neg (by have : capL 2 = 20 := rfl; omega)] at hbody
      left; exact ⟨congrArg Fin.val hbody.1, by have := hbody.2; change bgsWordL gd.bgs ⟨2, by decide⟩ ≤ bgsWordL b ⟨2, by decide⟩; omega⟩

theorem bgsVerifyRoundsM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig) :
    let pos := htPosToFin gd.htPos
    let ow0 : Fin (bgsNumOwners 0) := ⟨gd.owner 0, gd_owner_lt_bgsNumOwners gd 0⟩
    evalWithAnswerFn h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) =
      labelNode v (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ow0)) →
    Disclosed sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ow0)) →
    p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd ∧
    (∀ ri : Fin BGS_ROUNDS, sliceChains p (bgsRoundEdgeOff ri.val) (bgsRoundL ri.val) = canonicalBgsRoundEdges v gd ri) ∧
    bgsCoveredList (histAt sd pos.val) gd.bgs := by
  dsimp only
  let pos := htPosToFin gd.htPos
  have hstep : ∀ k (hk : k < BGS_ROUNDS) (cur : Node),
      evalWithAnswerFn h (bgsVerifyRoundsM gd p k cur) =
        labelNode v (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.owner 0, gd_owner_lt_bgsNumOwners gd 0⟩)) →
      Disclosed sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.owner 0, gd_owner_lt_bgsNumOwners gd 0⟩)) →
      cur = labelNode v (.inr (bgsOwnerRootSite pos ⟨k, hk⟩ ⟨gd.owner k, gd_owner_lt_bgsNumOwners gd k⟩)) ∧
      Disclosed sd sw (.inr (bgsOwnerRootSite pos ⟨k, hk⟩ ⟨gd.owner k, gd_owner_lt_bgsNumOwners gd k⟩)) ∧
      (∀ r : Fin 11, r.val < k →
        sliceChains p (bgsRoundEdgeOff r.val) (bgsRoundL r.val) = canonicalBgsRoundEdges v gd ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
        ∀ d : Fin 4,
          (∃ b ∈ histAt sd pos.val,
            bgsOwner b ⟨r.val, by unfold BGS_ROUNDS; omega⟩ = bgsOwner gd.bgs ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
            priorMeetsGL (gd.bgs.leaves0 r) (bgsWordGL gd.bgs r) (b.leaves0 r) (bgsWordGL b r) d) ∨
          (∀ x : Nibble, inSibBlock d (gd.bgs.leaves0 r) x →
            KnownList (histAt sd pos.val) ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
              ((bgsOwner gd.bgs ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift x))) := by
    intro k
    induction k with
    | zero =>
      intro _ cur heq hdisc
      simp only [bgsVerifyRoundsM, evalWithAnswerFn_pure] at heq
      exact ⟨heq, hdisc, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk cur heq hdisc
      simp only [bgsVerifyRoundsM, evalWithAnswerFn_bind] at heq
      obtain ⟨hkEq, hkDisc, hltK⟩ := ih (by omega) _ heq hdisc
      have hk11 : k < 11 := by unfold BGS_ROUNDS at hk; omega
      obtain ⟨hnextEq, hnextDisc, hedK, hcovK⟩ := bgsVerifyRoundM_gl_backward hrun gd p ⟨k, hk11⟩ cur hkEq hkDisc
      refine ⟨hnextEq, hnextDisc, ?_⟩
      intro r hr
      by_cases hlt : r.val < k
      · exact hltK r hlt
      · have hrEq : r = ⟨k, hk11⟩ := Fin.ext (by dsimp only; omega)
        subst hrEq; exact ⟨hedK, hcovK⟩
  intro heq hdisc
  unfold bgsVerifyRoundsM at heq; rw [evalWithAnswerFn_bind] at heq
  obtain ⟨h11Eq, h11Disc, h0to10⟩ := hstep 11 (by decide) _ heq hdisc
  obtain ⟨hs1, hed11, hcov11⟩ := bgsVerifyRoundM_11_backward hrun gd p 0 h11Eq h11Disc
  refine ⟨hs1, ?_, ?_, hcov11⟩
  · intro ri
    by_cases h11 : ri.val = 11
    · have : ri = ⟨11, by decide⟩ := Fin.ext h11; subst this; exact hed11
    · exact (h0to10 ⟨ri.val, by have := ri.isLt; unfold BGS_ROUNDS at this; omega⟩ (by have := ri.isLt; unfold BGS_ROUNDS at this; omega)).1
  · intro r d; exact (h0to10 r r.isLt).2 d

theorem bgsVerifyMerkleM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw)
    (pos : Fin (2 ^ H_TOTAL)) (uInit : Fin 16) (auth : List Node) :
    ∀ k (hk : k ≤ BGS_U_LOG - 1) (hlen : auth.length = BGS_U_LOG - 1 - k) (cur : Node),
      evalWithAnswerFn h (bgsVerifyMerkleM pos.val k (uInit.val / 2 ^ k) auth cur) =
        labelNode v (.inr (bgsMerkleSite pos (BGS_U_LOG - 1) (uInit.val / 2 ^ (BGS_U_LOG - 1)) le_rfl
          (by have := uInit.isLt; unfold BGS_U_LOG; omega))) →
      Disclosed sd sw (.inr (bgsMerkleSite pos (BGS_U_LOG - 1) (uInit.val / 2 ^ (BGS_U_LOG - 1)) le_rfl
          (by have := uInit.isLt; unfold BGS_U_LOG; omega))) →
      cur = labelNode v (.inr (bgsMerkleSite pos k (uInit.val / 2 ^ k) hk
        (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by unfold BGS_U_LOG at *; omega)]; exact uInit.isLt))) ∧
      Disclosed sd sw (.inr (bgsMerkleSite pos k (uInit.val / 2 ^ k) hk
        (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by unfold BGS_U_LOG at *; omega)]; exact uInit.isLt))) ∧
      ∀ j (hj : j < auth.length),
        auth[j] = labelNode v (.inr (bgsMerkleSite pos (k + j) (siblingIdx (uInit.val / 2 ^ (k + j)))
          (by unfold BGS_U_LOG at *; omega) (bgsMerkleSib_lt uInit.isLt (by unfold BGS_U_LOG at *; omega)))) := by
  induction auth with
  | nil =>
    intro k hk hlen cur heq hdisc
    have hk3 : k = BGS_U_LOG - 1 := by simp [BGS_U_LOG] at hlen hk ⊢; omega
    subst hk3
    simp only [bgsVerifyMerkleM, evalWithAnswerFn_pure] at heq
    exact ⟨heq, hdisc, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons sib rest ih =>
    intro k hk hlen cur heq hdisc
    have hkLt : k < BGS_U_LOG - 1 := by simp [BGS_U_LOG] at hlen hk ⊢; omega
    have hdiv : (uInit.val / 2 ^ k) / 2 = uInit.val / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    simp only [bgsVerifyMerkleM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    rw [hdiv] at heq
    obtain ⟨hnxtEq, hnxtDisc, hrest⟩ := ih (k + 1) (by unfold BGS_U_LOG at hkLt ⊢; omega) (by simp [BGS_U_LOG] at hlen ⊢; omega) _ heq hdisc
    let left := if (uInit.val / 2 ^ k) % 2 = 0 then cur else sib
    let right := if (uInit.val / 2 ^ k) % 2 = 0 then sib else cur
    have hidxLt : uInit.val / 2 ^ (k + 1) < 2 ^ (BGS_U_LOG - 1 - k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show BGS_U_LOG - 1 - k + (k + 1) = 4 by unfold BGS_U_LOG at hkLt ⊢; omega]
      exact uInit.isLt
    let site : Site := .bgsMerkle pos ⟨k, hkLt⟩ ⟨uInit.val / 2 ^ (k + 1), hidxLt⟩
    have hsiteEq : bgsMerkleSite pos (k + 1) (uInit.val / 2 ^ (k + 1)) (by unfold BGS_U_LOG at hkLt ⊢; omega)
        (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by unfold BGS_U_LOG at hkLt ⊢; omega)]; exact uInit.isLt) = site := rfl
    rw [hsiteEq] at hnxtEq
    have hfr : frame (wireBgsMerkle pos.val k (uInit.val / 2 ^ (k + 1)) left right) = some (site, [left, right]) :=
      frame_siteQuery site [left, right] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (h (wireBgsMerkle pos.val k (uInit.val / 2 ^ (k + 1)) left right)) := by
      apply matchesSite_of_red hne
      simpa [site, siteRed, labelNode_inr, left, right, hdiv] using hnxtEq
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [left, right] trivial hfr hmatch
    have h21 : 2 * (uInit.val / 2 ^ (k + 1)) + 1 < 2 ^ (BGS_U_LOG - k) := by
      have haux : ∀ a b : Nat, a < b → 2 * a + 1 < 2 * b := by omega
      rw [show BGS_U_LOG - k = (BGS_U_LOG - 1 - k) + 1 by unfold BGS_U_LOG at hkLt ⊢; omega,
          pow_succ' 2 (BGS_U_LOG - 1 - k)]
      exact haux _ _ hidxLt
    have hp0 := hpd (.inr (bgsMerkleSite pos k (2 * (uInit.val / 2 ^ (k + 1))) (Nat.le_of_lt hkLt) (Nat.lt_of_succ_lt h21)))
      (by simp [site, parents])
    have hp1 := hpd (.inr (bgsMerkleSite pos k (2 * (uInit.val / 2 ^ (k + 1)) + 1) (Nat.le_of_lt hkLt) h21))
      (by simp [site, parents])
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    have h2m : 2 * (uInit.val / 2 ^ (k + 1)) = 2 * ((uInit.val / 2 ^ k) / 2) := by rw [← hdiv]
    have hpair : (cur = labelNode v (.inr (bgsMerkleSite pos k (uInit.val / 2 ^ k) hk
          (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by unfold BGS_U_LOG at *; omega)]; exact uInit.isLt))) ∧
        Disclosed sd sw (.inr (bgsMerkleSite pos k (uInit.val / 2 ^ k) hk
          (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by unfold BGS_U_LOG at *; omega)]; exact uInit.isLt)))) ∧
      sib = labelNode v (.inr (bgsMerkleSite pos k (siblingIdx (uInit.val / 2 ^ k)) hk (bgsMerkleSib_lt uInit.isLt (by omega)))) := by
      have huLt : uInit.val / 2 ^ k < 2 ^ (BGS_U_LOG - k) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by unfold BGS_U_LOG at *; omega)]; exact uInit.isLt
      have hsLt : siblingIdx (uInit.val / 2 ^ k) < 2 ^ (BGS_U_LOG - k) := bgsMerkleSib_lt uInit.isLt (by omega)
      have hmc : ∀ a b (hk1 hk2 : k ≤ BGS_U_LOG - 1) ha hb, a = b →
          bgsMerkleSite pos k a hk1 ha = bgsMerkleSite pos k b hk2 hb := by
        rintro a _ _ _ ha hb rfl; rfl
      by_cases hev : (uInit.val / 2 ^ k) % 2 = 0
      · have h0 : 2 * (uInit.val / 2 ^ (k + 1)) = uInit.val / 2 ^ k := by omega
        have h1 : 2 * (uInit.val / 2 ^ (k + 1)) + 1 = siblingIdx (uInit.val / 2 ^ k) := by rw [siblingIdx_eq_ite, if_pos hev]; omega
        have hL : left = cur := by simp [left, hev]
        have hR : right = sib := by simp [right, hev]
        rw [hL, hR] at hxs
        rw [hmc _ _ _ hk _ huLt h0, hmc _ _ _ hk _ hsLt h1] at hxs
        rw [hmc _ _ _ hk _ huLt h0] at hp0
        exact ⟨⟨hxs.1, hp0⟩, hxs.2⟩
      · have h0 : 2 * (uInit.val / 2 ^ (k + 1)) = siblingIdx (uInit.val / 2 ^ k) := by rw [siblingIdx_eq_ite, if_neg hev]; omega
        have h1 : 2 * (uInit.val / 2 ^ (k + 1)) + 1 = uInit.val / 2 ^ k := by omega
        have hL : left = sib := by simp [left, hev]
        have hR : right = cur := by simp [right, hev]
        rw [hL, hR] at hxs
        rw [hmc _ _ _ hk _ hsLt h0, hmc _ _ _ hk _ huLt h1] at hxs
        rw [hmc _ _ _ hk _ huLt h1] at hp1
        exact ⟨⟨hxs.2, hp1⟩, hxs.1⟩
    refine ⟨hpair.1.1, hpair.1.2, ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [List.getElem_cons_zero, Nat.add_zero] using hpair.2
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      simpa only [List.getElem_cons_succ, show k + (j' + 1) = k + 1 + j' by omega] using hrest j' hj'

theorem bgsVerifyFtsM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRun h v sd sw) (gd : GoodDigest) (p : ParsedSig)
    (heq : evalWithAnswerFn h (bgsVerifyFtsM gd p) = honestMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)))
    (hd0 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)) ⟨0, by decide⟩)))
    (hd1 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)) ⟨1, by decide⟩))) :
    p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd ∧
    (∀ ri : Fin BGS_ROUNDS, sliceChains p (bgsRoundEdgeOff ri.val) (bgsRoundL ri.val) = canonicalBgsRoundEdges v gd ri) ∧
    (∀ j : Fin 4, p.merkle ⟨j.val, by have := j.isLt; unfold N_MERKLE_UNCARRY; omega⟩ =
      (canonicalBgsMerkle v gd).getD j.val 0) ∧
    bgsCoveredList (histAt sd gd.posNat) gd.bgs := by
  let pos := htPosToFin gd.htPos
  have h16 : gd.uInit.val < 16 := gd.uInit.isLt
  have hchild : ∀ b : Fin 2, honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ pos) b =
      bgsMerkleSite pos (BGS_U_LOG - 1) b.val le_rfl (by have := b.isLt; unfold BGS_U_LOG; omega) := by
    intro b; unfold honestMsgChild wotsLeafOfPos; dsimp only [↓reduceDIte]
    have hpLt : htTree 0 pos.val * 2 ^ htHeight 0 + htLeaf 0 pos.val < 2 ^ H_TOTAL := by
      rw [htTree_zero_mul_add_leaf]; exact pos.isLt
    have hp : (⟨htTree 0 pos.val * 2 ^ htHeight 0 + htLeaf 0 pos.val, hpLt⟩ : Fin (2 ^ H_TOTAL)) = pos :=
      Fin.ext (htTree_zero_mul_add_leaf pos.val)
    exact congrArg (fun p' => bgsMerkleSite p' (BGS_U_LOG - 1) b.val le_rfl (by have := b.isLt; unfold BGS_U_LOG; omega)) hp
  have hbit : gd.uInit.val / 2 ^ (BGS_U_LOG - 1) = 0 ∨ gd.uInit.val / 2 ^ (BGS_U_LOG - 1) = 1 := by
    unfold BGS_U_LOG; omega
  change evalWithAnswerFn h (bgsVerifyFtsM gd p) = honestMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ pos) at heq
  change Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ pos) ⟨0, by decide⟩)) at hd0
  change Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ pos) ⟨1, by decide⟩)) at hd1
  unfold bgsVerifyFtsM at heq; dsimp only at heq
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at heq
  have hcurAndTop :
      evalWithAnswerFn h (bgsVerifyMerkleM pos.val 0 gd.uInit.val (sliceMerkle p 0 (BGS_U_LOG - 1))
        (evalWithAnswerFn h (bgsVerifyRoundsM gd p BGS_ROUNDS 0))) =
        labelNode v (.inr (bgsMerkleSite pos (BGS_U_LOG - 1) (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) le_rfl
          (by unfold BGS_U_LOG; omega))) ∧
      Disclosed sd sw (.inr (bgsMerkleSite pos (BGS_U_LOG - 1) (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) le_rfl
          (by unfold BGS_U_LOG; omega))) ∧
      p.merkle ⟨3, by decide⟩ = labelNode v (.inr (bgsMerkleSite pos 3 (siblingIdx (gd.uInit.val / 2 ^ 3))
          (by decide) (bgsMerkleSib_lt gd.uInit.isLt le_rfl))) := by
    have hmc : ∀ a b ha hb, a = b → bgsMerkleSite pos (BGS_U_LOG - 1) a le_rfl ha = bgsMerkleSite pos (BGS_U_LOG - 1) b le_rfl hb := by
      rintro a _ ha hb rfl; rfl
    rcases hbit with hb0 | hb1
    · have hmod : (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) % 2 = 0 := by rw [hb0]
      rw [if_pos hmod] at heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [honestMsgPair] at h1 h2
      rw [hchild 0] at h1; rw [hchild ⟨0, by decide⟩] at hd0
      rw [hchild 1] at h2; rw [hchild ⟨1, by decide⟩] at hd1
      rw [hmc _ _ _ (by decide) hb0]
      refine ⟨h1, hd0, ?_⟩
      change p.merkle ⟨3, by decide⟩ = _ at h2
      rw [h2]; exact congrArg (fun s => labelNode v (.inr s)) (hmc _ _ (by decide) _ (by change 1 = siblingIdx (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)); rw [hb0]; decide))
    · have hmod : (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) % 2 ≠ 0 := by rw [hb1]; decide
      rw [if_neg hmod] at heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [honestMsgPair] at h1 h2
      rw [hchild 0] at h1; rw [hchild ⟨0, by decide⟩] at hd0
      rw [hchild 1] at h2; rw [hchild ⟨1, by decide⟩] at hd1
      rw [hmc _ _ _ (by decide) hb1]
      refine ⟨h2, hd1, ?_⟩
      change p.merkle ⟨3, by decide⟩ = _ at h1
      rw [h1]; exact congrArg (fun s => labelNode v (.inr s)) (hmc _ _ (by decide) _ (by change 0 = siblingIdx (gd.uInit.val / 2 ^ (BGS_U_LOG - 1)); rw [hb1]; decide))
  have hmk := bgsVerifyMerkleM_backward hrun pos gd.uInit (sliceMerkle p 0 (BGS_U_LOG - 1)) 0 (by decide)
    (by simp [sliceMerkle]) _ (by simpa only [pow_zero, Nat.div_one] using hcurAndTop.1) hcurAndTop.2.1
  have how0 : bgsMerkleSite pos 0 (gd.uInit.val / 2 ^ 0) (by decide)
      (by rw [pow_zero, Nat.div_one]; exact gd.uInit.isLt) =
      bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.owner 0, gd_owner_lt_bgsNumOwners gd 0⟩ :=
    bgsOwnerRootSite_congr pos rfl (by change gd.uInit.val / 1 = bgsOwnerOf gd.uInit gd.leaves0 0; simp [bgsOwnerOf])
  rw [how0] at hmk
  obtain ⟨hs1, hedges, hcov⟩ := bgsVerifyRoundsM_backward hrun gd p hmk.1 hmk.2.1
  refine ⟨hs1, hedges, ?_, hcov⟩
  intro j
  have hgetC : (canonicalBgsMerkle v gd).getD j.val 0 =
      labelNode v (.inr (bgsMerkleSite pos j.val (siblingIdx (gd.uInit.val / 2 ^ j.val))
        (by unfold BGS_U_LOG; have := j.isLt; omega) (bgsMerkleSib_lt gd.uInit.isLt (by have := j.isLt; omega)))) := by
    unfold canonicalBgsMerkle
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_map, List.getElem_finRange]
    rfl
  rw [hgetC]
  by_cases hj3 : j.val < 3
  · have h3 := hmk.2.2 j.val (by simp [sliceMerkle]; exact hj3)
    have hsm : (sliceMerkle p 0 (BGS_U_LOG - 1))[j.val]'(by simp [sliceMerkle]; exact hj3) =
        p.merkle ⟨j.val, by unfold N_MERKLE_UNCARRY; omega⟩ := by
      simp [sliceMerkle, show j.val < N_MERKLE_UNCARRY by unfold N_MERKLE_UNCARRY; omega]
    rw [hsm] at h3; simpa only [Nat.zero_add] using h3
  · have hjEq : j.val = 3 := by have := j.isLt; omega
    have hfin : (⟨j.val, by have := j.isLt; unfold N_MERKLE_UNCARRY; omega⟩ : Fin N_MERKLE_UNCARRY) = ⟨3, by decide⟩ := Fin.ext hjEq
    rw [hfin, hcurAndTop.2.2]
    congr 1; congr 1
    have hmc : ∀ a b (ha : a ≤ BGS_U_LOG - 1) (hb : b ≤ BGS_U_LOG - 1) ia ib hia hib,
        a = b → ia = ib → bgsMerkleSite pos a ia ha hia = bgsMerkleSite pos b ib hb hib := by
      rintro a _ _ _ ia _ _ _ rfl rfl; rfl
    exact hmc _ _ _ _ _ _ _ _ hjEq.symm (by rw [hjEq])

end ShrincsGolfCandidate.M167_2832.SecExtract
