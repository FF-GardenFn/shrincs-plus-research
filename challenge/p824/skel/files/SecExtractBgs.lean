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

/-- BGS and WOTS chains still bind to ordinary parents. All binary HT
joins (including the synthetic roots) are handled by OpeningBindingZ. -/
def OrdinaryBindSite : Site → Prop
  | .htH .. => False
  | _ => True

structure GoodVerificationRunZ (h : Hash) (v : CircuitVals)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (f : PadRecords) : Prop where
  circuitBind : ∀ (q : Query) (s : Site) (xs : List Node),
    OrdinaryBindSite s → frame q = some (s, xs) →
    matchesSite v s (h q) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u
  wotsBind : ∀ (w : WotsLeaf) (ctr : Nat) (lt rt : Node) (ctr0 : Nat) (cw0 : WotsDigits),
    sw w = some (ctr0, cw0) →
    decodeHWotsTarget w.l.val (auth0CarryOf v w)
      (h (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt)) = some cw0 →
    ctr % 2 ^ 24 = ctr0 ∧ (lt, rt) = selMsgPairZ v f w
  signedWotsValid : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
    sw w = some (ctr0, cw0) → wotsValidX w.l.val cw0

abbrev GoodVerificationRun := GoodVerificationRunZ

variable {f : PadRecords}

theorem authTopReconstruct_strip_eq {rem carry : Nat} {nd : Node}
    (hc : carry < HMSG_T_MSG) (h : authTopReconstruct rem carry = some nd) :
    (authTopStrip nd).1 = rem ∧ (authTopStrip nd).2 = carry := sorry

theorem auth0Reconstruct_strip_eq {l rem carry : Nat} {nd : Node}
    (hc : carry < htCarryT l) (h : auth0Reconstruct l rem carry = some nd) :
    (auth0Strip l nd).1 = rem ∧ (auth0Strip l nd).2 = carry := sorry

theorem wotsDigits_eq_of_le_and_sum_eq {l : Nat} {v1 v2 : WotsDigits}
    (h1 : wotsValid l v1) (h2 : wotsValid l v2)
    (hle : ∀ c : Fin (htL l), wotsNat v1 c.val ≤ wotsNat v2 c.val) : v1 = v2 := sorry

theorem siblingIdx_inj {a b : Nat} (h : siblingIdx a = siblingIdx b) : a = b := sorry

theorem siblingIdx_symm {a b : Nat} (h : siblingIdx a = b) : a = siblingIdx b := sorry

theorem decodeHWotsCarry_carry_lt {l : Nat} {a : BitVec 256} {w : WotsDigits} {t : Nat}
    (h : decodeHWotsCarry l a = some (w, t)) : t < htCarryT l := sorry

theorem decodeHMsgCarry_carry_lt {a : BitVec 256} {gd : GoodDigest} {c : Nat}
    (h : decodeHMsgCarry a = some (gd, c)) : c < HMSG_T_MSG := sorry

theorem decodeHWotsCarry_validX {l : Nat} {a : BitVec 256} {w : WotsDigits} {t : Nat}
    (h : decodeHWotsCarry l a = some (w, t)) : wotsValidX l w := sorry

theorem htMaxCtr_lt_pow24 (l : Nat) : htMaxCtr l < 2 ^ 24 := sorry

theorem sliceChains_getD (p : ParsedSig) (off len i : Nat) (hi : i < len) (hb : off + i < N_CHAINS) :
    (sliceChains p off len).getD i 0 = p.chains ⟨off + i, hb⟩ := sorry

theorem sliceMerkle_getD (p : ParsedSig) (off len i : Nat) (hi : i < len) (hb : off + i < N_MERKLE_UNCARRY) :
    (sliceMerkle p off len).getD i 0 = p.merkle ⟨off + i, hb⟩ := sorry

private theorem bgsNode_congr_depth (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val))
    {d1 d2 : Fin (bgsRoundL lay.val)} {i1 : Fin (2 ^ d1.val)} {i2 : Fin (2 ^ d2.val)}
    (hd : d1.val = d2.val) (hi : i1.val = i2.val) :
    Site.bgsNode pos lay ow d1 i1 = Site.bgsNode pos lay ow d2 i2 := sorry

private theorem bgsOwnerTreeLabel_congr (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) {k1 k2 : Nat} (hk1 : k1 ≤ bgsRoundL lay.val) (hk2 : k2 ≤ bgsRoundL lay.val)
    {i1 : Fin (2 ^ (bgsRoundL lay.val - k1))} {i2 : Fin (2 ^ (bgsRoundL lay.val - k2))}
    (hk : k1 = k2) (hi : i1.val = i2.val) :
    bgsOwnerTreeLabel pos lay ow k1 hk1 i1 = bgsOwnerTreeLabel pos lay ow k2 hk2 i2 := sorry

private theorem bgsOwnerRootSite_congr (pos : Fin (2 ^ H_TOTAL))
    {r1 r2 : Fin BGS_ROUNDS} {o1 : Fin (bgsNumOwners r1.val)} {o2 : Fin (bgsNumOwners r2.val)}
    (hr : r1.val = r2.val) (ho : o1.val = o2.val) :
    bgsOwnerRootSite pos r1 o1 = bgsOwnerRootSite pos r2 o2 := sorry

private theorem bgsWordGL_le_cap (b : BgsChoice) (r : Fin 11) (d : Fin 4) :
    bgsWordGL b r d ≤ bgsRoundCap r.val d.val := sorry

private theorem bgsWordL_le_capL (b : BgsChoice) (j : Fin 3) :
    bgsWordL b j ≤ capL j.val := sorry

private theorem gd_roundDigits_11_getD (gd : GoodDigest) {j : Nat} (hj : j < 3) :
    (gd.roundDigits 11).getD j 0 = bgsWordL gd.bgs ⟨j, hj⟩ := sorry

private theorem gd_roundDigits_gl_getD (gd : GoodDigest) {r : Nat} (hr : r < 11) {d : Nat} (hd : d < 4) :
    (gd.roundDigits r).getD d 0 = bgsWordGL gd.bgs ⟨r, hr⟩ ⟨d, hd⟩ := sorry

private theorem gd_leaf_gl_eq (gd : GoodDigest) {r : Nat} (hr : r < 11) :
    gd.leaf r = (gd.bgs.leaves0 ⟨r, hr⟩).val := sorry

private theorem gd_roundDigit_le_cap (gd : GoodDigest) (ri : Fin BGS_ROUNDS) (d : Fin (bgsRoundL ri.val)) :
    (gd.roundDigits ri.val).getD d.val 0 ≤ bgsRoundCap ri.val d.val := sorry

private theorem gd_roundDigit11_2_le_cap (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 := sorry

/-! ### 2. BGS Backward Extraction -/

theorem bgsGuardChainM_leaf11_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f)
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    ∀ steps start (hst : start + steps ≤ capL 2) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val 11 ow.val 2 lf.val start steps nd) =
        labelNode v (bgsLeafLabel11 pos ow lf (start + steps) hst) →
      Disclosed sd sw (bgsLeafLabel11 pos ow lf (start + steps) hst) →
      nd = labelNode v (bgsLeafLabel11 pos ow lf start (by omega)) ∧
      Disclosed sd sw (bgsLeafLabel11 pos ow lf start (by omega)) := sorry

theorem bgsGuardChainM_edge_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners lay.val))
    (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) :
    ∀ steps start (hst : start + steps ≤ bgsRoundCap lay.val d.val) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val lay.val ow.val d.val ni.val start steps nd) =
        labelNode v (bgsEdgeLabel pos lay ow d ni (start + steps) hst) →
      Disclosed sd sw (bgsEdgeLabel pos lay ow d ni (start + steps) hst) →
      nd = labelNode v (bgsEdgeLabel pos lay ow d ni start (by omega)) ∧
      Disclosed sd sw (bgsEdgeLabel pos lay ow d ni start (by omega)) := sorry

theorem bgsVerifyOwnerClimbM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f)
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
          (bgsRoundCap lay.val d.val - ds.getD d.val 0) (Nat.sub_le _ _)) := sorry

theorem bgsVerifyRoundM_gl_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f) (gd : GoodDigest) (p : ParsedSig)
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
        KnownList (histAt sd pos.val) nextR ((bgsOwner gd.bgs rR).shift x)) := sorry

theorem bgsVerifyRoundM_11_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f) (gd : GoodDigest) (p : ParsedSig) (childRoot : Node) :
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
      priorMeetsLGT gd.bgs.leaf11 (bgsWordL gd.bgs) b.leaf11 (bgsWordL b) j := sorry

theorem bgsVerifyRoundsM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f) (gd : GoodDigest) (p : ParsedSig) :
    let pos := htPosToFin gd.htPos
    let ow0 : Fin (bgsNumOwners 0) := ⟨gd.owner 0, gd_owner_lt_bgsNumOwners gd 0⟩
    evalWithAnswerFn h (bgsVerifyRoundsM gd p BGS_ROUNDS 0) =
      labelNode v (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ow0)) →
    Disclosed sd sw (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ow0)) →
    p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd ∧
    (∀ ri : Fin BGS_ROUNDS, sliceChains p (bgsRoundEdgeOff ri.val) (bgsRoundL ri.val) = canonicalBgsRoundEdges v gd ri) ∧
    bgsCoveredList (histAt sd pos.val) gd.bgs := sorry

theorem bgsVerifyMerkleM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f)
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
          (by unfold BGS_U_LOG at *; omega) (bgsMerkleSib_lt uInit.isLt (by unfold BGS_U_LOG at *; omega)))) := sorry

theorem bgsVerifyFtsM_backward {h : Hash} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hrun : GoodVerificationRunZ h v sd sw f) (gd : GoodDigest) (p : ParsedSig)
    (heq : evalWithAnswerFn h (bgsVerifyFtsM gd p) = ordinaryMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)))
    (hd0 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)) ⟨0, by decide⟩)))
    (hd1 : Disclosed sd sw (.inr (honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)) ⟨1, by decide⟩))) :
    p.step1 ⟨0, by decide⟩ = canonicalBgsStep1 v gd ∧
    (∀ ri : Fin BGS_ROUNDS, sliceChains p (bgsRoundEdgeOff ri.val) (bgsRoundL ri.val) = canonicalBgsRoundEdges v gd ri) ∧
    (∀ j : Fin 4, p.merkle ⟨j.val, by have := j.isLt; unfold N_MERKLE_UNCARRY; omega⟩ =
      (canonicalBgsMerkle v gd).getD j.val 0) ∧
    bgsCoveredList (histAt sd gd.posNat) gd.bgs := sorry

end ShrincsGolfCandidate.M167_2832.SecExtract
