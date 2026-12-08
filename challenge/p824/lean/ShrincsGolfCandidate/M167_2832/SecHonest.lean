-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecTopFailure

/-!
# `M167_2832` Honest Evaluation Under `AgreesOnCircuit` (`SecHonest.lean`)

Ordinary BGS, chain and Merkle facts use `AgreesOnCircuit` up to the halves.
`AgreesOnSearch` replays the stopped top scan, including exhaustion. The frozen
heap supplies each opening and message target; signatures are compact.
-/

namespace ShrincsGolfCandidate.M167_2832.SecHonest

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit
open ShrincsGolfCandidate.M167_2832.SecFrame

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

/-! ### 1. Small Arithmetic & `GoodDigest` Helpers -/

theorem gd_htLeafAt_eq_htLeaf (gd : GoodDigest) {l : Nat} (hl : l < D_LAYERS) :
    gd.htLeafAt l = htLeaf l gd.posNat := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (htLeaf_htPosToNat_0 gd.htPos).symm
  · exact (htLeaf_htPosToNat_1 gd.htPos).symm
  · exact (htLeaf_htPosToNat_2 gd.htPos).symm
  · exact (htLeaf_htPosToNat_3 gd.htPos).symm

theorem gd_owner_lt_bgsNumOwners (gd : GoodDigest) (ri : Nat) :
    gd.owner ri < bgsNumOwners ri := gd_owner_lt gd ri

theorem bgsOwnerSub_lt {ri d k : Nat} (hL : d + 1 + k = bgsRoundL ri) {lf : Nat} (hlf : lf < 2 ^ bgsRoundL ri) :
    siblingIdx (lf / 2 ^ k) < 2 ^ (d + 1) := by
  have hdiv : lf / 2 ^ k < 2 ^ (d + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, hL]; exact hlf
  exact siblingIdx_lt_pow (by omega) hdiv

theorem bgsMerkleSib_lt {u k : Nat} (hu : u < 16) (hk : k ≤ 3) :
    siblingIdx (u / 2 ^ k) < 2 ^ (BGS_U_LOG - k) := by
  have hdiv : u / 2 ^ k < 2 ^ (BGS_U_LOG - k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have h4 : BGS_U_LOG - k + k = 4 := by unfold BGS_U_LOG; omega
    rw [h4]; exact hu
  exact siblingIdx_lt_pow (by unfold BGS_U_LOG; omega) hdiv

def htMidAuthLen (l : Nat) : Nat := if l < 3 then htHeight l - 1 else 7

theorem htMidSib_lt {l : Nat} (hl : l < D_LAYERS) {lf j : Nat}
    (hlf : lf < 2 ^ htHeight l) (hj : j < htMidAuthLen l) :
    siblingIdx (lf / 2 ^ (j + 1)) < 2 ^ (htHeight l - (j + 1)) := by
  have hjh : j + 1 < htHeight l := by
    unfold htMidAuthLen at hj
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> (simp [htHeight] at hj ⊢; omega)
  have hdiv : lf / 2 ^ (j + 1) < 2 ^ (htHeight l - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
    exact hlf
  exact siblingIdx_lt_pow (by omega) hdiv

/-! ### 2. Canonical Query Expansion Lemmas -/

private theorem canonicalQuery_bgsLeaf11 (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) (st : Fin (capL 2)) :
    canonicalQuery v (.bgsLeaf11 pos ow lf st) =
      wireBgsGuard pos.val 11 ow.val 2 lf.val st.val (labelNode v (bgsLeafLabel11 pos ow lf st.val (Nat.le_of_lt st.isLt))) := rfl

private theorem canonicalQuery_bgsLeafGL (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin 11) (ow : Fin (bgsNumOwners lay.val)) (lf : Fin 16) :
    canonicalQuery v (.bgsLeafGL pos lay ow lf) =
      wireBgsLeafGL pos.val lay.val ow.val lf.val
        (labelNode v (.inr (bgsOwnerRootSite pos ⟨lay.val + 1, by have := lay.isLt; unfold BGS_ROUNDS; omega⟩
          ⟨(ow.val % 16) * 16 + lf.val, by
            have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
            have h2 := lf.isLt
            simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩))) := rfl

private theorem canonicalQuery_bgsEdge (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners lay.val))
    (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) (st : Fin (bgsRoundCap lay.val d.val)) :
    canonicalQuery v (.bgsEdge pos lay ow d ni st) =
      wireBgsGuard pos.val lay.val ow.val d.val ni.val st.val
        (labelNode v (bgsEdgeLabel pos lay ow d ni st.val (Nat.le_of_lt st.isLt))) := rfl

private theorem bgsEdgeLabel_succ_eq (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1)))
    (st : Nat) (hst : st ≤ bgsRoundCap lay.val d.val) (hpos : 0 < st) :
    bgsEdgeLabel pos lay ow d ni st hst = .inr (.bgsEdge pos lay ow d ni ⟨st - 1, by omega⟩) := by
  cases st with
  | zero => omega
  | succ k => rfl

private theorem canonicalQuery_bgsNode (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners lay.val))
    (d : Fin (bgsRoundL lay.val)) (idx : Fin (2 ^ d.val)) :
    canonicalQuery v (.bgsNode pos lay ow d idx) =
      wireBgsNode pos.val lay.val ow.val d.val idx.val
        (labelNode v (bgsEdgeLabel pos lay ow d ⟨2 * idx.val, by have := idx.isLt; rw [pow_succ]; omega⟩
          (bgsRoundCap lay.val d.val) le_rfl))
        (labelNode v (bgsEdgeLabel pos lay ow d ⟨2 * idx.val + 1, by have := idx.isLt; rw [pow_succ]; omega⟩
          (bgsRoundCap lay.val d.val) le_rfl)) := by
  have hcap : 0 < bgsRoundCap lay.val d.val := bgsRoundCap_pos d.isLt
  rw [bgsEdgeLabel_succ_eq _ _ _ _ _ _ le_rfl hcap, bgsEdgeLabel_succ_eq _ _ _ _ _ _ le_rfl hcap]
  rfl

private theorem canonicalQuery_bgsMerkle (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (h : Fin (BGS_U_LOG - 1)) (idx : Fin (2 ^ (BGS_U_LOG - 1 - h.val))) :
    canonicalQuery v (.bgsMerkle pos h idx) =
      wireBgsMerkle pos.val h.val idx.val
        (labelNode v (.inr (bgsMerkleSite pos h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show BGS_U_LOG - h.val = (BGS_U_LOG - 1 - h.val) + 1 by omega, pow_succ]; omega))))
        (labelNode v (.inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show BGS_U_LOG - h.val = (BGS_U_LOG - 1 - h.val) + 1 by omega, pow_succ]; omega)))) := rfl

private theorem canonicalQuery_htF (v : CircuitVals)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) (st : Fin (htW l.val - 1)) :
    canonicalQuery v (.htF l tr lf ci st) =
      wireF l.val tr.val lf.val ci.val st.val
        (labelNode v (htChainLabel l tr lf ci st.val (Nat.le_of_lt st.isLt))) := rfl

private theorem canonicalQuery_htH (v : CircuitVals)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
    (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    canonicalQuery v (.htH l tr h idx) =
      wireH l.val tr.val idx.val h.val
        (labelNode v (.inr (htTreeLabel l tr h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ]; omega))))
        (labelNode v (.inr (htTreeLabel l tr h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ]; omega)))) := rfl

/-! ### 3. BGS Agreement Under `AgreesOnCircuit` -/

theorem bgsR11Seed_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    bgsR11Seed h skSeed pos.val ow.val lf.val = labelNode v (.inl (.bgs11 pos ow lf)) := by
  unfold bgsR11Seed
  have hp : lf.val / 2 < 2 := by have := lf.isLt; omega
  by_cases h0 : lf.val % 2 = 0
  · rw [if_pos h0, hag.prfBgsLo pos ow ⟨lf.val / 2, hp⟩]
    simp only [labelNode_inl]
    congr 2; exact congrArg (Seed.bgs11 pos ow) (Fin.ext (by dsimp; omega))
  · rw [if_neg h0, hag.prfBgsHi pos ow ⟨lf.val / 2, hp⟩]
    simp only [labelNode_inl]
    congr 2; exact congrArg (Seed.bgs11 pos ow) (Fin.ext (by dsimp; omega))

theorem bgsGuardVal_r11_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    ∀ k (hk : k ≤ capL 2),
      bgsGuardVal h pos.val 11 ow.val 2 lf.val 0 k (labelNode v (.inl (.bgs11 pos ow lf))) =
        labelNode v (bgsLeafLabel11 pos ow lf k hk) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hstep := bgsGuardVal_add h pos.val 11 ow.val 2 lf.val k 1 0 (labelNode v (.inl (.bgs11 pos ow lf)))
    rw [Nat.zero_add] at hstep
    rw [← hstep, ih (by omega)]
    unfold bgsGuardVal
    rw [← canonicalQuery_bgsLeaf11 v pos ow lf ⟨k, by omega⟩, hag.site (.bgsLeaf11 pos ow lf ⟨k, by omega⟩) (by intro e; cases e)]
    simp only [bgsGuardVal, bgsLeafLabel11, labelNode_inr, siteRed_bgsLeaf11]

theorem bgsR11Leaf_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    bgsR11Leaf h skSeed pos.val ow.val lf.val =
      labelNode v (.inr (.bgsLeaf11 pos ow lf ⟨capL 2 - 1, by decide⟩)) := by
  unfold bgsR11Leaf
  rw [bgsR11Seed_agrees hag pos ow lf, bgsGuardVal_r11_agrees hag pos ow lf (capL 2) le_rfl]
  rfl

theorem bgsGuardVal_edge_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) :
    ∀ k (hk : k ≤ bgsRoundCap lay.val d.val),
      bgsGuardVal h pos.val lay.val ow.val d.val ni.val 0 k
          (labelNode v (bgsEdgeLabel pos lay ow d ni 0 (Nat.zero_le _))) =
        labelNode v (bgsEdgeLabel pos lay ow d ni k hk) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hstep := bgsGuardVal_add h pos.val lay.val ow.val d.val ni.val k 1 0
      (labelNode v (bgsEdgeLabel pos lay ow d ni 0 (Nat.zero_le _)))
    rw [Nat.zero_add] at hstep
    rw [← hstep, ih (by omega)]
    unfold bgsGuardVal
    rw [← canonicalQuery_bgsEdge v pos lay ow d ni ⟨k, by omega⟩, hag.site (.bgsEdge pos lay ow d ni ⟨k, by omega⟩) (by intro e; cases e)]
    simp only [bgsGuardVal, bgsEdgeLabel, labelNode_inr, siteRed_bgsEdge]

/-- Canonical label of a node at climb height `k ≤ bgsRoundL lay.val` in a BGS owner tree. -/
def bgsOwnerTreeLabel (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (k : Nat) (hk : k ≤ bgsRoundL lay.val)
    (idx : Fin (2 ^ (bgsRoundL lay.val - k))) : Label :=
  if h0 : k = 0 then
    bgsEdgeLabel pos lay ow ⟨bgsRoundL lay.val - 1, by have := bgsRoundL_pos lay.val; omega⟩
      ⟨idx.val, lt_of_lt_of_eq idx.isLt (by rw [h0, Nat.sub_zero, Nat.sub_add_cancel (bgsRoundL_pos lay.val)])⟩
      0 (Nat.zero_le _)
  else
    .inr (.bgsNode pos lay ow ⟨bgsRoundL lay.val - k, by omega⟩ idx)

private theorem bgsNode_congr_depth (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) {d1 d2 : Fin (bgsRoundL lay.val)}
    {i1 : Fin (2 ^ d1.val)} {i2 : Fin (2 ^ d2.val)}
    (hd : d1.val = d2.val) (hi : i1.val = i2.val) :
    Site.bgsNode pos lay ow d1 i1 = Site.bgsNode pos lay ow d2 i2 := by
  have : d1 = d2 := Fin.ext hd; subst this; exact congrArg _ (Fin.ext hi)

private theorem bgsOwnerTreeLabel_congr (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) {k1 k2 : Nat} {hk1 : k1 ≤ bgsRoundL lay.val} {hk2 : k2 ≤ bgsRoundL lay.val}
    {i1 : Fin (2 ^ (bgsRoundL lay.val - k1))} {i2 : Fin (2 ^ (bgsRoundL lay.val - k2))}
    (hk : k1 = k2) (hi : i1.val = i2.val) :
    bgsOwnerTreeLabel pos lay ow k1 hk1 i1 = bgsOwnerTreeLabel pos lay ow k2 hk2 i2 := by
  subst hk; exact congrArg _ (Fin.ext hi)

private theorem bgsOwnerRootSite_congr (pos : Fin (2 ^ H_TOTAL)) {l1 l2 : Fin BGS_ROUNDS}
    {o1 : Fin (bgsNumOwners l1.val)} {o2 : Fin (bgsNumOwners l2.val)}
    (hl : l1.val = l2.val) (ho : o1.val = o2.val) :
    bgsOwnerRootSite pos l1 o1 = bgsOwnerRootSite pos l2 o2 := by
  have : l1 = l2 := Fin.ext hl; subst this; exact congrArg _ (Fin.ext ho)

theorem bgsEdgeLabel_zero_eq_ownerTreeLabel (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) :
    bgsEdgeLabel pos lay ow d ni 0 (Nat.zero_le _) =
      bgsOwnerTreeLabel pos lay ow (bgsRoundL lay.val - 1 - d.val) (by omega)
        ⟨ni.val, lt_of_lt_of_eq ni.isLt (by congr 1; omega)⟩ := by
  rcases d with ⟨dv, hdv⟩
  unfold bgsOwnerTreeLabel
  by_cases h0 : bgsRoundL lay.val - 1 - dv = 0
  · rw [dif_pos h0]
    have hdvEq : dv = bgsRoundL lay.val - 1 := by omega
    subst hdvEq; rfl
  · rw [dif_neg h0]
    have hne : dv + 1 ≠ bgsRoundL lay.val := by omega
    unfold bgsEdgeLabel; rw [dif_neg hne]
    exact congrArg Sum.inr (bgsNode_congr_depth pos lay ow (by dsimp; omega) rfl)

theorem bgsOwnerLayer_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (leaves : List Node)
    (hlen : leaves.length = 2 ^ bgsRoundL lay.val)
    (hlvs : ∀ idx : Fin (2 ^ bgsRoundL lay.val),
      leaves.getD idx.val 0 = labelNode v (bgsOwnerTreeLabel pos lay ow 0 (Nat.zero_le _) idx)) :
    ∀ k (hk : k ≤ bgsRoundL lay.val) (idx : Fin (2 ^ (bgsRoundL lay.val - k))),
      (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k).getD idx.val 0 =
        labelNode v (bgsOwnerTreeLabel pos lay ow k hk idx) := by
  have hlenAll : ∀ m ≤ bgsRoundL lay.val,
      (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves m).length = 2 ^ (bgsRoundL lay.val - m) := by
    intro m; induction m with
    | zero => intro _; simpa [bgsOwnerLayer] using hlen
    | succ j ihj =>
      intro hj
      simp only [bgsOwnerLayer, List.length_map, List.length_range, ihj (by omega)]
      rw [show bgsRoundL lay.val - j = (bgsRoundL lay.val - (j + 1)) + 1 by omega, pow_succ]; omega
  intro k
  induction k with
  | zero => intro _ idx; exact hlvs idx
  | succ k ih =>
    intro hk idx
    let dNat := bgsRoundL lay.val - 1 - k
    have hdLt : dNat < bgsRoundL lay.val := by omega
    let d : Fin (bgsRoundL lay.val) := ⟨dNat, hdLt⟩
    have hdVal : d.val = bgsRoundL lay.val - 1 - k := rfl
    have hprevLen : (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k).length = 2 ^ (bgsRoundL lay.val - k) :=
      hlenAll k (by omega)
    have hidxHalf : idx.val < (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k).length / 2 := by
      rw [hprevLen, show bgsRoundL lay.val - k = (bgsRoundL lay.val - (k + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
      exact idx.isLt
    have hLk : bgsRoundL lay.val - k = d.val + 1 := by omega
    have h20 : 2 * idx.val < 2 ^ (d.val + 1) := by
      have := idx.isLt; rw [show d.val + 1 = (bgsRoundL lay.val - (k + 1)) + 1 by omega, pow_succ]; omega
    have h21 : 2 * idx.val + 1 < 2 ^ (d.val + 1) := by
      have := idx.isLt; rw [show d.val + 1 = (bgsRoundL lay.val - (k + 1)) + 1 by omega, pow_succ]; omega
    have hgd : ∀ j (hj : j < 2 ^ (d.val + 1)),
        (((bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k).zipIdx.map fun (nd, j) =>
            bgsGuardVal h pos.val lay.val ow.val d.val j 0 (bgsRoundCap lay.val d.val) nd).getD j 0) =
          labelNode v (bgsEdgeLabel pos lay ow d ⟨j, hj⟩ (bgsRoundCap lay.val d.val) le_rfl) := by
      intro j hj
      have hjP : j < (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k).length := by
        rw [hprevLen, hLk]; exact hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hjP)]
      simp only [List.getElem_zipIdx, Nat.zero_add, Option.map_some, Option.getD_some]
      have hget : (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k)[j] =
          (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k).getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjP, Option.getD_some]
      rw [hget, ih (by omega) ⟨j, by rwa [hLk]⟩]
      have hlbl' : bgsOwnerTreeLabel pos lay ow k (by omega) ⟨j, by rwa [hLk]⟩ =
          bgsEdgeLabel pos lay ow d ⟨j, hj⟩ 0 (Nat.zero_le _) :=
        (bgsOwnerTreeLabel_congr pos lay ow (k1 := k) (k2 := bgsRoundL lay.val - 1 - d.val)
          (by dsimp [d, dNat]; omega) rfl).trans
          (bgsEdgeLabel_zero_eq_ownerTreeLabel pos lay ow d ⟨j, hj⟩).symm
      rw [hlbl']
      exact bgsGuardVal_edge_agrees hag pos lay ow d ⟨j, hj⟩ (bgsRoundCap lay.val d.val) le_rfl
    unfold bgsOwnerLayer; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidxHalf]
    simp only [Option.map_some, Option.getD_some]
    rw [hgd (2 * idx.val) h20, hgd (2 * idx.val + 1) h21]
    have hdEq : bgsRoundL lay.val - (k + 1) = d.val := by omega
    let idx' : Fin (2 ^ d.val) := ⟨idx.val, by rw [← hdEq]; exact idx.isLt⟩
    have hq := canonicalQuery_bgsNode v pos lay ow d idx'
    change (if lay.val = 0 ∧ d.val = 0 then merkleNodeOf _ else chainNodeOf _) = _
    rw [← hq, hag.site (.bgsNode pos lay ow d idx') (by intro e; cases e)]
    unfold bgsOwnerTreeLabel
    rw [dif_neg (Nat.succ_ne_zero k)]
    have hsite := bgsNode_congr_depth pos lay ow (d1 := d) (d2 := ⟨bgsRoundL lay.val - (k + 1), by omega⟩) (i1 := idx') (i2 := idx)
      hdEq.symm rfl
    rw [← hsite]; simp only [labelNode_inr, siteRed]; split_ifs <;> rfl

theorem bgsRoundRoots_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) :
    ∀ s (hs : s ≤ 11) (ow : Fin (bgsNumOwners (11 - s))),
      (bgsRoundRoots h skSeed pos.val s).getD ow.val 0 =
        labelNode v (.inr (bgsOwnerRootSite pos ⟨11 - s, by unfold BGS_ROUNDS; omega⟩ ow)) := by
  intro s
  induction s with
  | zero =>
    intro _ ow
    have how256 : ow.val < 256 := ow.isLt
    unfold bgsRoundRoots
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range how256]
    simp only [Option.map_some, Option.getD_some]
    have hlvs : ∀ idx : Fin (2 ^ bgsRoundL 11),
        ((List.range 4).map fun lf => bgsR11Leaf h skSeed pos.val ow.val lf).getD idx.val 0 =
          labelNode v (bgsOwnerTreeLabel pos ⟨11, by decide⟩ ow 0 (Nat.zero_le _) idx) := by
      intro idx
      have hidx4 : idx.val < 4 := idx.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx4]
      simp only [Option.map_some, Option.getD_some]
      rw [bgsR11Leaf_agrees hag pos ⟨ow.val, how256⟩ ⟨idx.val, hidx4⟩]
      rfl
    have hol := bgsOwnerLayer_agrees hag pos ⟨11, by decide⟩ ow
      ((List.range 4).map fun lf => bgsR11Leaf h skSeed pos.val ow.val lf) (by simp [bgsRoundL]) hlvs 2 le_rfl ⟨0, by decide⟩
    exact hol
  | succ s ih =>
    intro hs ow
    let ri := 11 - (s + 1)
    have hri11 : ri < 11 := by omega
    have hri10 : 10 - s = ri := by omega
    have hriSucc : 11 - s = ri + 1 := by omega
    have howLt : ow.val < (if ri = 0 then 16 else 256) := ow.isLt
    unfold bgsRoundRoots; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hri10, List.getElem?_range howLt]
    simp only [Option.map_some, Option.getD_some]
    let leaves := (List.range 16).map fun lf =>
      chainNodeOf (h (wireBgsLeafGL pos.val ri ow.val lf ((bgsRoundRoots h skSeed pos.val s).getD ((ow.val % 16) * 16 + lf) 0)))
    have hL4 : bgsRoundL ri = 4 := by unfold bgsRoundL; simp [show ri ≠ 11 by omega]
    have hlvs : ∀ idx : Fin (2 ^ bgsRoundL ri),
        leaves.getD idx.val 0 = labelNode v (bgsOwnerTreeLabel pos ⟨ri, by unfold BGS_ROUNDS; omega⟩ ow 0 (Nat.zero_le _) idx) := by
      intro idx
      have hidx16 : idx.val < 16 := lt_of_lt_of_eq idx.isLt (by rw [hL4]; decide)
      dsimp only [leaves]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx16]
      simp only [Option.map_some, Option.getD_some]
      have hnextOw : (ow.val % 16) * 16 + idx.val < bgsNumOwners (11 - s) := by
        have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
        simp only [bgsNumOwners, show 11 - s ≠ 0 by omega, ↓reduceIte]; omega
      have hih := ih (by omega) ⟨(ow.val % 16) * 16 + idx.val, hnextOw⟩
      rw [hih]
      have hq := canonicalQuery_bgsLeafGL v pos ⟨ri, hri11⟩ ow ⟨idx.val, hidx16⟩
      have hsiteEq : bgsOwnerRootSite pos ⟨11 - s, by unfold BGS_ROUNDS; omega⟩ ⟨(ow.val % 16) * 16 + idx.val, hnextOw⟩ =
          bgsOwnerRootSite pos ⟨ri + 1, by unfold BGS_ROUNDS; omega⟩ ⟨(ow.val % 16) * 16 + idx.val, by
            have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
            simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩ :=
        bgsOwnerRootSite_congr pos (by dsimp; exact hriSucc) rfl
      rw [hsiteEq, ← hq, hag.site (.bgsLeafGL pos ⟨ri, hri11⟩ ow ⟨idx.val, hidx16⟩) (by intro e; cases e)]
      unfold bgsOwnerTreeLabel bgsEdgeLabel
      simp only [↓reduceDIte, show ri ≠ 11 by omega]
      have hbot : bgsRoundL ri - 1 + 1 = bgsRoundL ri := by omega
      rw [dif_pos hbot]; rfl
    have hol := bgsOwnerLayer_agrees hag pos ⟨ri, by unfold BGS_ROUNDS; omega⟩ ow leaves (by simp [leaves, hL4]) hlvs
      (bgsRoundL ri) le_rfl ⟨0, by simp⟩
    have hne4 : bgsRoundL ri ≠ 0 := by omega
    unfold bgsOwnerTreeLabel at hol
    rw [dif_neg hne4] at hol
    have hgoal : (bgsOwnerLayer h pos.val ri ow.val 4 leaves 4).getD 0 0 =
        (bgsOwnerLayer h pos.val ri ow.val (bgsRoundL ri) leaves (bgsRoundL ri)).getD 0 0 := by
      rw [hL4]
    change (bgsOwnerLayer h pos.val ri ow.val 4 leaves 4).getD 0 0 = _
    rw [hgoal, hol]
    exact congrArg (fun s => labelNode v (.inr s))
      (bgsNode_congr_depth pos ⟨ri, by unfold BGS_ROUNDS; omega⟩ ow (Nat.sub_self _) rfl)

theorem bgsRoundLeavesOf_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (idx : Fin (2 ^ bgsRoundL lay.val)) :
    (bgsRoundLeavesOf h skSeed pos.val lay.val ow.val).getD idx.val 0 =
      labelNode v (bgsOwnerTreeLabel pos lay ow 0 (Nat.zero_le _) idx) := by
  unfold bgsRoundLeavesOf
  by_cases h11 : lay.val = 11
  · rw [if_pos h11]
    have hidx4 : idx.val < 4 := by have := idx.isLt; simp [bgsRoundL, h11] at this; exact this
    have how256 : ow.val < 256 := by simpa [bgsNumOwners, h11] using ow.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx4]
    simp only [Option.map_some, Option.getD_some, bgsR11Leaf_agrees hag pos ⟨ow.val, how256⟩ ⟨idx.val, hidx4⟩]
    unfold bgsOwnerTreeLabel; rw [dif_pos rfl]; unfold bgsEdgeLabel; dsimp only
    rw [dif_pos (by have := bgsRoundL_pos lay.val; omega), dif_pos h11]
  · rw [if_neg h11]
    have hlay11 : lay.val < 11 := by have := lay.isLt; unfold BGS_ROUNDS at this; omega
    have hidx16 : idx.val < 16 := by have := idx.isLt; simp [bgsRoundL, h11] at this; exact this
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx16]
    simp only [Option.map_some, Option.getD_some]
    have hnextOw : (ow.val % 16) * 16 + idx.val < bgsNumOwners (11 - (11 - lay.val - 1)) := by
      have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [bgsNumOwners, show 11 - (11 - lay.val - 1) ≠ 0 by omega, ↓reduceIte]; omega
    rw [bgsRoundRoots_agrees hag pos (11 - lay.val - 1) (by omega) ⟨(ow.val % 16) * 16 + idx.val, hnextOw⟩]
    have hsiteEq : bgsOwnerRootSite pos ⟨11 - (11 - lay.val - 1), by unfold BGS_ROUNDS; omega⟩
        ⟨(ow.val % 16) * 16 + idx.val, hnextOw⟩ =
        bgsOwnerRootSite pos ⟨lay.val + 1, by unfold BGS_ROUNDS; omega⟩
          ⟨(ow.val % 16) * 16 + idx.val, by
            have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
            simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩ :=
      bgsOwnerRootSite_congr pos (by dsimp; omega) rfl
    rw [hsiteEq, ← canonicalQuery_bgsLeafGL v pos ⟨lay.val, hlay11⟩ ow ⟨idx.val, hidx16⟩,
      hag.site (.bgsLeafGL pos ⟨lay.val, hlay11⟩ ow ⟨idx.val, hidx16⟩) (by intro e; cases e)]
    unfold bgsOwnerTreeLabel; rw [dif_pos rfl]; unfold bgsEdgeLabel; dsimp only
    rw [dif_pos (by have := bgsRoundL_pos lay.val; omega), dif_neg h11]
    rfl

theorem bgsTopLevel_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) :
    ∀ k (hk : k ≤ 3) (idx : Nat) (hi : idx < 2 ^ (BGS_U_LOG - k)),
      (bgsTopLevel h skSeed pos.val k).getD idx 0 =
        labelNode v (.inr (bgsMerkleSite pos k idx hk hi)) := by
  intro k
  induction k with
  | zero =>
    intro _ idx hi
    have hi16 : idx < 16 := hi
    unfold bgsTopLevel
    exact bgsRoundRoots_agrees hag pos 11 le_rfl ⟨idx, hi16⟩
  | succ k ih =>
    intro hk idx hi
    have hlen := bgsTopLevel_len h skSeed pos.val k (by omega)
    have hiHalf : idx < (bgsTopLevel h skSeed pos.val k).length / 2 := by
      rw [hlen, show 4 - k = (BGS_U_LOG - (k + 1)) + 1 by unfold BGS_U_LOG; omega, pow_succ,
        Nat.mul_div_cancel _ (by decide)]
      exact hi
    unfold bgsTopLevel
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hiHalf]
    simp only [Option.map_some, Option.getD_some]
    have h20 : 2 * idx < 2 ^ (BGS_U_LOG - k) := by
      rw [show BGS_U_LOG - k = (BGS_U_LOG - (k + 1)) + 1 by unfold BGS_U_LOG; omega, pow_succ]; omega
    have h21 : 2 * idx + 1 < 2 ^ (BGS_U_LOG - k) := by
      rw [show BGS_U_LOG - k = (BGS_U_LOG - (k + 1)) + 1 by unfold BGS_U_LOG; omega, pow_succ]; omega
    rw [ih (by omega) (2 * idx) h20, ih (by omega) (2 * idx + 1) h21]
    let hf : Fin (BGS_U_LOG - 1) := ⟨k, by unfold BGS_U_LOG; omega⟩
    let ixf : Fin (2 ^ (BGS_U_LOG - 1 - hf.val)) := ⟨idx, by
      have hsub : BGS_U_LOG - 1 - hf.val = BGS_U_LOG - (k + 1) := by dsimp [hf]; unfold BGS_U_LOG; omega
      rwa [hsub]⟩
    rw [← canonicalQuery_bgsMerkle v pos hf ixf, hag.site (.bgsMerkle pos hf ixf) (by intro e; cases e)]
    rfl

theorem bgsTopPair_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) :
    bgsTopPair h skSeed pos.val = honestMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ pos) := by
  unfold bgsTopPair honestMsgPair; dsimp only
  rw [bgsTopLevel_agrees hag pos 3 le_rfl 0 (by decide),
      bgsTopLevel_agrees hag pos 3 le_rfl 1 (by decide)]
  have hp : (⟨htTree 0 pos.val * 1024 + htLeaf 0 pos.val, by
      have h1 : htTree 0 pos.val * 1024 + htLeaf 0 pos.val = pos.val := by
        simpa [htHeight] using htTree_zero_mul_add_leaf pos.val
      rw [h1]; exact pos.isLt⟩ : Fin (2 ^ H_TOTAL)) = pos :=
    Fin.ext (by simpa [htHeight] using htTree_zero_mul_add_leaf pos.val)
  unfold honestMsgChild wotsLeafOfPos
  simp only [↓reduceDIte, hp]
  rfl

/-! ### 4. HT Agreement Under `AgreesOnCircuit` -/

theorem htSeedVal_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    htSeedVal h skSeed l.val tr.val lf.val ci.val = labelNode v (.inl (.ht l tr lf ci)) := by
  unfold htSeedVal
  have hp : ci.val / 2 < (htL l.val + 1) / 2 := by have := ci.isLt; omega
  by_cases h0 : ci.val % 2 = 0
  · rw [if_pos h0, hag.prfHtLo l tr lf ⟨ci.val / 2, hp⟩]
    simp only [labelNode_inl]
    congr 2; exact congrArg (Seed.ht l tr lf) (Fin.ext (by dsimp; omega))
  · have h1 : 2 * (ci.val / 2) + 1 < htL l.val := by have := ci.isLt; omega
    rw [if_neg h0, hag.prfHtHi l tr lf ⟨ci.val / 2, hp⟩ h1]
    simp only [labelNode_inl]
    congr 2; exact congrArg (Seed.ht l tr lf) (Fin.ext (by dsimp; omega))

theorem htChainVal_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ k (hk : k ≤ htW l.val - 1),
      htChainVal h l.val tr.val lf.val ci.val 0 k (labelNode v (.inl (.ht l tr lf ci))) =
        labelNode v (htChainLabel l tr lf ci k hk) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hadd : ∀ a b st nd,
        htChainVal h l.val tr.val lf.val ci.val (st + a) b (htChainVal h l.val tr.val lf.val ci.val st a nd) =
          htChainVal h l.val tr.val lf.val ci.val st (a + b) nd := by
      intro a; induction a with
      | zero => intro b st nd; simp [htChainVal]
      | succ a iha =>
        intro b st nd
        rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [htChainVal]
        rw [show st + (a + 1) = (st + 1) + a by omega]; exact iha b (st + 1) _
    have hstep := hadd k 1 0 (labelNode v (.inl (.ht l tr lf ci)))
    rw [Nat.zero_add] at hstep
    rw [← hstep, ih (by omega)]
    unfold htChainVal
    rw [← canonicalQuery_htF v l tr lf ci ⟨k, by omega⟩, hag.site (.htF l tr lf ci ⟨k, by omega⟩) (by intro e; cases e)]
    simp only [htChainVal, htChainLabel, labelNode_inr, siteRed_htF, chainRed]

theorem htLeafEnd_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    htLeafEnd h skSeed l.val tr.val lf.val ci.val =
      labelNode v (htChainLabel l tr lf ci (htW l.val - 1) le_rfl) := by
  unfold htLeafEnd
  rw [htSeedVal_agrees hag l tr lf ci, htChainVal_agrees hag l tr lf ci (htW l.val - 1) le_rfl]

theorem htLeafMid_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (w : WotsDigits) :
    htLeafMid h skSeed l.val tr.val lf.val ci.val w =
      labelNode v (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat w ci.val) (Nat.sub_le _ _)) := by
  unfold htLeafMid
  rw [htSeedVal_agrees hag l tr lf ci, htChainVal_agrees hag l tr lf ci _ (Nat.sub_le _ _)]

theorem htTreeNode_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) :
    ∀ k (hk : k < htHeight l.val) (idx : Nat) (hi : idx < 2 ^ (htHeight l.val - k)),
      htTreeNode h skSeed l.val tr.val k idx =
        labelNode v (.inr (htTreeLabel l tr k idx hk.le hi)) := by
  intro k
  induction k with
  | zero =>
    intro _ idx hi
    let lf : Fin (2 ^ htHeight l.val) := ⟨idx, by simpa using hi⟩
    unfold htTreeNode
    by_cases hN : idx < htN l.val
    · rw [if_pos hN]
      have hlist : ((List.range (htL l.val)).map fun ch => htLeafEnd h skSeed l.val tr.val idx ch) =
          (parents (.htLeaf l tr lf)).map (labelNode v) := by
        simp only [parents, lf, hN, ↓reduceIte, List.map_map]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_def]
        exact htLeafEnd_agrees hag l tr lf ⟨i, hi1⟩
      unfold htLeafRaw
      rw [hlist]
      have hq : wireWotsLeaf l.val tr.val idx ((parents (.htLeaf l tr lf)).map (labelNode v)) =
          canonicalQuery v (.htLeaf l tr lf) := rfl
      rw [hq, hag.site (.htLeaf l tr lf) (by intro e; cases e)]
      rfl
    · rw [if_neg hN]
      unfold htPadLeafRaw; dsimp only
      have hp0 : (0 : Nat) < (htL l.val + 1) / 2 := by have := one_lt_htL l.val; omega
      rw [hag.prfHtLo l tr lf ⟨0, hp0⟩, hag.prfHtHi l tr lf ⟨0, hp0⟩ (one_lt_htL l.val)]
      simp only [Nat.mul_zero]
      have hq : wireWotsLeaf l.val tr.val idx
          [seedNode (v.sv (.ht l tr lf ⟨0, htL_pos l.val⟩)),
           seedNode (v.sv (.ht l tr lf ⟨1, one_lt_htL l.val⟩))] =
          canonicalQuery v (.htLeaf l tr lf) := by
        unfold canonicalQuery siteQuery parents; simp [lf, hN]
      rw [hq, hag.site (.htLeaf l tr lf) (by intro e; cases e)]
      rfl
  | succ k ih =>
    intro hk idx hi
    unfold htTreeNode
    have h20 : 2 * idx < 2 ^ (htHeight l.val - k) := by
      rw [show htHeight l.val - k = (htHeight l.val - (k + 1)) + 1 by omega, pow_succ]; omega
    have h21 : 2 * idx + 1 < 2 ^ (htHeight l.val - k) := by
      rw [show htHeight l.val - k = (htHeight l.val - (k + 1)) + 1 by omega, pow_succ]; omega
    rw [ih (by omega) (2 * idx) h20, ih (by omega) (2 * idx + 1) h21]
    let hf : Fin (htHeight l.val) := ⟨k, by omega⟩
    let ixf : Fin (2 ^ (htHeight l.val - 1 - hf.val)) :=
      ⟨idx, by simpa [hf, show htHeight l.val - 1 - k = htHeight l.val - (k + 1) by omega] using hi⟩
    have notRoot : Site.htH l tr hf ixf ≠ topRootSite := by
      intro eq
      have hl := congrArg (fun s => match s with | Site.htH ly _ _ _ => ly.val | _ => 0) eq
      have hh := congrArg (fun s => match s with | Site.htH _ _ hh _ => hh.val | _ => 0) eq
      change l.val = 3 at hl
      change k = 8 at hh
      rw [hl] at hk
      change k + 1 < 9 at hk
      omega
    rw [← canonicalQuery_htH v l tr hf ixf, hag.site (.htH l tr hf ixf) notRoot]
    rfl

attribute [local irreducible] htTreeNode

private theorem ordinary_level (h : Hash) (seed : BitVec 128) {v : CircuitVals}
    (hag : AgreesOnCircuit h seed v) (k j : Nat) (hk : k ≤ 8) (hj : j < 2 ^ (9 - k)) :
    ((ordinaryL3Heap h seed).level k).getD j 0 =
      labelNode v (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ k j (by change k ≤ 9; omega) hj)) :=
  (ordinaryL3Heap_level_getD h seed hk hj).trans
    (htTreeNode_agrees hag ⟨3, by decide⟩ ⟨0, by decide⟩ k (by change k < 9; omega) j hj)

theorem topInputs_agree {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h seed v) :
    TopInputs.ofHeap (ordinaryL3Heap h seed) = TopInputs.ofVals v := by
  unfold TopInputs.ofHeap TopInputs.ofVals L3Heap.topLeft
  rw [ordinary_level h seed hag 6 7 (by decide) (by decide), ordinary_level h seed hag 6 6 (by decide) (by decide),
      ordinary_level h seed hag 7 2 (by decide) (by decide), ordinary_level h seed hag 8 0 (by decide) (by decide)]
  rfl

/-- The search on an abstract heap whose four inputs and baseline pair are known
(stated for an abstract heap so that nothing can evaluate the ordinary build). -/
private theorem eval_search_of_inputs {h : Hash} {hp : L3Heap} {i : TopInputs} {r : TopRecord}
    (d : (hp.level 6).getD 7 0 = i.d) (l6 : (hp.level 6).getD 6 0 = i.left6)
    (l7 : (hp.level 7).getD 2 0 = i.left7) (left : hp.topLeft = i.left)
    (parent : (hp.level 7).getD 3 0 = merkleNodeOf (h (i.first 0)))
    (right : hp.topRight = merkleNodeOf (h (i.last (merkleNodeOf (h (i.first 0))))))
    (scan : evalWithAnswerFn h (topTrialsM i TOP_TRIALS 0) = r.outcome) :
    evalWithAnswerFn h (searchL3SpineM hp) = r.result i := by
  have scan' : evalWithAnswerFn h (topTrialsM i ((TOP_TRIALS - 1) + 1) 0) = r.outcome := scan
  rw [topTrialsM_step] at scan'
  rw [TopRecord.result_eq_topOutcome, ← scan', searchL3SpineM_eq, left, right, d, l6, l7]
  by_cases hit : (merkleNodeOf (h (i.last (merkleNodeOf (h (i.first 0)))))).toNat % 256 =
      i.left.toNat % 256
  · rw [if_pos hit, if_pos (show (i.trial h 0).Hit i from hit), evalWithAnswerFn_pure, parent]
    have hz : i.interval 0 = i.d := by simp [TopInputs.interval]
    show PadResult.found (⟨0, i.d, merkleNodeOf (h (i.first 0)),
        merkleNodeOf (h (i.last (merkleNodeOf (h (i.first 0)))))⟩ : L3Spine) =
      PadResult.found (⟨0, i.interval 0, merkleNodeOf (h (i.first 0)),
        merkleNodeOf (h (i.last (merkleNodeOf (h (i.first 0)))))⟩ : L3Spine)
    rw [hz]
  · rw [if_neg hit, if_neg (show ¬ (i.trial h 0).Hit i from hit)]
    exact eval_searchL3NonzeroM_record h i _ _

theorem eval_topSearch_honest {h : Hash} {seed : BitVec 128} {v : CircuitVals} {r : TopRecord}
    (ag : AgreesOnSearch h seed v r) :
    evalWithAnswerFn h (searchL3SpineM (ordinaryL3Heap h seed)) = r.result (.ofVals v) := by
  have inputs : TopInputs.ofHeap (ordinaryL3Heap h seed) = TopInputs.ofVals v :=
    topInputs_agree ag.ordinary
  have pa : h ((TopInputs.ofVals v).first 0) = v.av l3ParentSite := by
    rw [first_zero_canonical]; exact ag.ordinary.site _ (Ne.symm topRootSite_ne_l3ParentSite)
  have ra : h ((TopInputs.ofVals v).last (merkleNodeOf (v.av l3ParentSite))) = v.av l3Top1Site := by
    rw [last_zero_canonical]; exact ag.ordinary.site _ (Ne.symm topRootSite_ne_l3Top1Site)
  have parent : ((ordinaryL3Heap h seed).level 7).getD 3 0 =
      merkleNodeOf (h ((TopInputs.ofVals v).first 0)) := by
    rw [pa]; exact ordinary_level h seed ag.ordinary 7 3 (by decide) (by decide)
  have right : (ordinaryL3Heap h seed).topRight =
      merkleNodeOf (h ((TopInputs.ofVals v).last (merkleNodeOf (h ((TopInputs.ofVals v).first 0))))) := by
    rw [pa, ra]; exact ordinary_level h seed ag.ordinary 8 1 (by decide) (by decide)
  exact eval_search_of_inputs (congrArg TopInputs.d inputs) (congrArg TopInputs.left6 inputs)
    (congrArg TopInputs.left7 inputs) (congrArg TopInputs.left inputs) parent right ag.scan

/-- The message carry and the cleared quotient recover the opposite half for
either physical side, including when the low-byte subtraction wraps. -/
theorem restore_opening_halves {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    {r : TopRecord} {a : TopTrial} (ag : AgreesOnSearch h seed v r) (hw : r.outcome = .found a) :
    let left := (TopInputs.ofVals v).left
    let right := merkleNodeOf a.rightRaw
    authTopRestore (clearTopQuotient (authTopStrip right).1) (authTopStrip right).2 left = some right ∧
    authTopRestore (clearTopQuotient (authTopStrip left).1) (authTopStrip left).2 right = some left := by
  have hit : (merkleNodeOf a.rightRaw).toNat % 256 = (TopInputs.ofVals v).left.toNat % 256 :=
    (topTrialsM_found h (.ofVals v) (ag.scan.trans hw)).2.2.2.1
  exact ⟨authTopRestore_strip (inMerkle_merkleNodeOf _) hit.symm,
    authTopRestore_strip (inMerkle_merkleNodeOf (v.av l3Top0Site)) hit⟩

theorem eval_keygenIdeal_honest {h : Hash} {sk : SecretKey} {v : CircuitVals} {r : TopRecord}
    (ag : AgreesOnSearch h (skSeedOf sk) v r) :
    evalWithAnswerFn h (keygenIdeal sk) =
      match r.outcome with | .exhausted => none | .found _ => some (pkRootOf (v.av topRootSite)) := by
  rw [eval_keygenIdeal_search, eval_topSearch_honest ag]
  cases hw : r.outcome with
  | exhausted => simp [TopRecord.result, hw]
  | found w =>
    simp only [TopRecord.result, hw]
    rw [frozenL3Heap_topLeft, frozenL3Heap_topRight]
    have hl := congrArg TopInputs.left (topInputs_agree ag.ordinary)
    change (ordinaryL3Heap h (skSeedOf sk)).topLeft = (TopInputs.ofVals v).left at hl
    have hq : wireH 3 0 0 8 (TopInputs.ofVals v).left (w.spine (.ofVals v)).right =
        canonicalQuery v topRootSite (some (w.spine (.ofVals v))) := rfl
    rw [hl, hq, ag.root w hw]

theorem canonL3Heap_topSib_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) (lf3 : Nat) :
    (frozenL3Heap h skSeed w).topSib lf3 = topSibling v (some w) lf3 := by
  unfold L3Heap.topSib topSibling
  rw [frozenL3Heap_topLeft, frozenL3Heap_topRight]
  have hl := congrArg TopInputs.left (topInputs_agree hag)
  change (ordinaryL3Heap h skSeed).topLeft = (TopInputs.ofVals v).left at hl
  rw [hl]; split_ifs <;> rfl

theorem l3CarryFn_canonL3Heap {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) :
    (fun lf3 => (authTopStrip ((frozenL3Heap h skSeed w).topSib lf3)).2) = l3CarryWith v (some w) := by
  funext lf3; unfold l3CarryWith; rw [canonL3Heap_topSib_agrees hag w lf3]

theorem htCanonAuth0_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) :
    htCanonAuth0 h skSeed l.val (htTree l.val pos.val) (htLeaf l.val pos.val) =
      labelNode v (.inr (auth0Site (wotsLeafOfPos l pos))) := by
  unfold htCanonAuth0
  have hsib : siblingIdx (htLeaf l.val pos.val) < 2 ^ (htHeight l.val - 0) := by
    rw [Nat.sub_zero]; exact siblingIdx_lt_pow (htHeight_pos l.val) (htLeaf_lt_pow l.val pos.val)
  exact htTreeNode_agrees hag l ⟨htTree l.val pos.val, htTree_lt_pow l.isLt pos.isLt⟩ 0 (htHeight_pos _)
    (siblingIdx (htLeaf l.val pos.val)) hsib

theorem htCanonCur_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (gd : GoodDigest) :
    htCanonCur h skSeed gd l.val = honestMsgPair v (wotsLeafOfPos l (htPosToFin gd.htPos)) := by
  rcases l with ⟨lv, hlv⟩
  cases lv with
  | zero => exact bgsTopPair_agrees hag (htPosToFin gd.htPos)
  | succ k =>
    have hk3 : k < 3 := by unfold D_LAYERS at hlv; omega
    have hmul : htTree (k + 1) gd.posNat * 2 ^ htHeight (k + 1) + htLeaf (k + 1) gd.posNat =
        htTree k gd.posNat := htTree_succ_mul_add_leaf hk3 gd.posNat
    unfold htCanonCur honestMsgPair honestMsgChild wotsLeafOfPos
    dsimp only
    rw [dif_neg (Nat.succ_ne_zero k)]
    have hposLt : gd.posNat < 2 ^ H_TOTAL := htPosToNat_lt gd.htPos
    have htrK : htTree k gd.posNat < 2 ^ htTreeBits k := htTree_lt_pow (by unfold D_LAYERS; omega) hposLt
    have h0 : 0 < 2 ^ (htHeight k - (htHeight k - 1)) := by
      rw [show htHeight k - (htHeight k - 1) = 1 by have := htHeight_pos k; omega]; decide
    have h1 : 1 < 2 ^ (htHeight k - (htHeight k - 1)) := by
      rw [show htHeight k - (htHeight k - 1) = 1 by have := htHeight_pos k; omega]; decide
    rw [htTreeNode_agrees hag ⟨k, by unfold D_LAYERS; omega⟩ ⟨htTree k gd.posNat, htrK⟩
          (htHeight k - 1) (by have := htHeight_pos k; show htHeight k - 1 < htHeight k; omega) 0 h0,
        htTreeNode_agrees hag ⟨k, by unfold D_LAYERS; omega⟩ ⟨htTree k gd.posNat, htrK⟩
          (htHeight k - 1) (by have := htHeight_pos k; show htHeight k - 1 < htHeight k; omega) 1 h1]
    simp only [Nat.add_sub_cancel, Prod.mk.injEq]
    have htrEq : (⟨htTree k gd.posNat, htrK⟩ : Fin (2 ^ htTreeBits k)) =
        ⟨htTree (k + 1) gd.posNat * 2 ^ htHeight (k + 1) + htLeaf (k + 1) gd.posNat, by rw [hmul]; exact htrK⟩ :=
      Fin.ext hmul.symm
    constructor <;> exact congrArg (fun t => labelNode v (.inr (htTreeLabel ⟨k, by unfold D_LAYERS; omega⟩ t _ _ _ _))) htrEq

/-! ### 5. Honest WOTS Search, `TrialRejected`, and `canonicalParsedSig` -/

/-- Signer's `H_wots` counter search at WOTS leaf `w` on its honest merged input pair. -/
def honestWotsSearch (h : Hash) (v : CircuitVals) (w : WotsLeaf) : Option (Nat × WotsDigits) :=
  evalWithAnswerFn h (searchLoop
    (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgPair v w).1 (honestMsgPair v w).2)
    (decodeHWotsTarget w.l.val (auth0CarryOf v w))
    (htMaxCtr w.l.val) 0)

/-- Trial `i` is rejected under `(h, v)`: `H_msg` fails to decode or some HT layer WOTS search fails. -/
def TrialRejected (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat)
    (sp : Option L3Spine := none) : Prop :=
  ∀ gd, decodeHMsgTarget (l3CarryWith v sp) (h (wireHMsg (rAt r0 i) msg)) = some gd →
    ∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos)) = none

def canonicalAuthTopRem (v : CircuitVals) (gd : GoodDigest) (sp : Option L3Spine := none) : Nat :=
  (authTopStrip (topSibling v sp gd.lf3.val)).1

def canonicalBgsStep1 (v : CircuitVals) (gd : GoodDigest) : Node :=
  labelNode v (bgsLeafLabel11 (htPosToFin gd.htPos)
    ⟨gd.owner 11, by simpa [bgsNumOwners] using gd_owner_lt gd 11⟩
    gd.leaf11 (capL 2 - (gd.roundDigits 11).getD 2 0) (Nat.sub_le _ _))

def canonicalBgsRoundEdges (v : CircuitVals) (gd : GoodDigest) (ri : Fin BGS_ROUNDS) : List Node :=
  (List.finRange (bgsRoundL ri.val)).map fun d =>
    let kk := bgsRoundL ri.val - 1 - d.val
    let s := siblingIdx (gd.leaf ri.val / 2 ^ kk)
    labelNode v (bgsEdgeLabel (htPosToFin gd.htPos) ri
      ⟨gd.owner ri.val, gd_owner_lt_bgsNumOwners gd ri.val⟩ d
      ⟨s, bgsOwnerSub_lt (by omega) (gd_leaf_lt gd ri.val)⟩
      (bgsRoundCap ri.val d.val - (gd.roundDigits ri.val).getD d.val 0) (Nat.sub_le _ _))

def canonicalBgsEdges (v : CircuitVals) (gd : GoodDigest) : List Node :=
  (List.finRange BGS_ROUNDS).flatMap (canonicalBgsRoundEdges v gd)

def canonicalBgsMerkle (v : CircuitVals) (gd : GoodDigest) : List Node :=
  (List.finRange 4).map fun j =>
    labelNode v (.inr (bgsMerkleSite (htPosToFin gd.htPos) j.val
      (siblingIdx (gd.uInit.val / 2 ^ j.val)) (by unfold BGS_U_LOG; have := j.isLt; omega)
      (bgsMerkleSib_lt gd.uInit.isLt (by have := j.isLt; omega))))

def canonicalHtChainsAll (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) (w : WotsDigits) : List Node :=
  let wl := wotsLeafOfPos l pos
  (List.finRange (htL l.val)).map fun c =>
    labelNode v (htChainLabel l wl.tree wl.leaf c ((htW l.val - 1) - wotsNat w c.val) (Nat.sub_le _ _))

def canonicalHtStep1 (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) (w : WotsDigits) : Node :=
  (splitStep1Chain l.val w (canonicalHtChainsAll v pos l w)).1

def canonicalHtRestChains (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) (w : WotsDigits) : List Node :=
  (splitStep1Chain l.val w (canonicalHtChainsAll v pos l w)).2

def canonicalHtMidAuth (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) (sp : Option L3Spine := none) : List Node :=
  let wl := wotsLeafOfPos l pos
  (List.finRange (htMidAuthLen l.val)).map fun j =>
    openingLabel v sp (.inr (htTreeLabel l wl.tree (j.val + 1)
      (siblingIdx (wl.leaf.val / 2 ^ (j.val + 1)))
      (by
        unfold htMidAuthLen at j
        have hcases : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
        rcases hcases with h | h | h | h <;> (have := j.isLt; simp [h, htHeight] at this ⊢; omega))
      (htMidSib_lt l.isLt wl.leaf.isLt j.isLt)))

/-- Canonical `ParsedSig` produced by honest signing under planted values `v`. -/
def canonicalParsedSig (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits)
    (r : RVal) (ctrs : Fin D_LAYERS → Nat) (sp : Option L3Spine := none) : ParsedSig :=
  let pos := htPosToFin gd.htPos
  let l0 : Fin D_LAYERS := ⟨0, by decide⟩
  let l1 : Fin D_LAYERS := ⟨1, by decide⟩
  let l2 : Fin D_LAYERS := ⟨2, by decide⟩
  let l3 : Fin D_LAYERS := ⟨3, by decide⟩
  mkParsedSig r
    [ctrs l0, ctrs l1, ctrs l2, ctrs l3]
    (canonicalAuthTopRem v gd sp)
    [(auth0Strip 0 (labelNode v (.inr (auth0Site (wotsLeafOfPos l0 pos))))).1,
     (auth0Strip 1 (labelNode v (.inr (auth0Site (wotsLeafOfPos l1 pos))))).1,
     (auth0Strip 2 (labelNode v (.inr (auth0Site (wotsLeafOfPos l2 pos))))).1,
     (auth0Strip 3 (labelNode v (.inr (auth0Site (wotsLeafOfPos l3 pos))))).1]
    [canonicalBgsStep1 v gd,
     canonicalHtStep1 v pos l0 (cws l0),
     canonicalHtStep1 v pos l1 (cws l1),
     canonicalHtStep1 v pos l2 (cws l2),
     canonicalHtStep1 v pos l3 (cws l3)]
    (canonicalBgsEdges v gd ++
      canonicalHtRestChains v pos l0 (cws l0) ++
      canonicalHtRestChains v pos l1 (cws l1) ++
      canonicalHtRestChains v pos l2 (cws l2) ++
      canonicalHtRestChains v pos l3 (cws l3))
    (canonicalBgsMerkle v gd ++
      canonicalHtMidAuth v pos l0 ++
      canonicalHtMidAuth v pos l1 ++
      canonicalHtMidAuth v pos l2 ++
      canonicalHtMidAuth v pos l3 sp)

/-! ### 6. Honest Evaluation of `bgsSignFtsM`, `signHtLayerM`, `signAttemptM`, `signIdeal` -/

theorem eval_bgsSignFtsM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsSignFtsM skSeed gd) =
      (honestMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)),
       canonicalBgsStep1 v gd,
       canonicalBgsEdges v gd,
       canonicalBgsMerkle v gd) := by
  rw [eval_bgsSignFtsM_eq]
  simp only [Prod.mk.injEq]
  refine ⟨bgsTopPair_agrees hag (htPosToFin gd.htPos), ?_, ?_, ?_⟩
  · unfold canonicalBgsStep1
    have hlf11 : gd.leaf 11 = gd.leaf11.val := rfl
    have hposVal : gd.posNat = (htPosToFin gd.htPos).val := rfl
    rw [hlf11, hposVal,
      bgsR11Seed_agrees hag (htPosToFin gd.htPos) ⟨gd.owner 11, by simpa [bgsNumOwners] using gd_owner_lt gd 11⟩ gd.leaf11]
    exact bgsGuardVal_r11_agrees hag (htPosToFin gd.htPos) ⟨gd.owner 11, by simpa [bgsNumOwners] using gd_owner_lt gd 11⟩ gd.leaf11 _ (Nat.sub_le _ _)
  · have hround : ∀ ri : Fin BGS_ROUNDS, bgsCanonEdges h skSeed gd ri.val = canonicalBgsRoundEdges v gd ri := by
      intro ri
      apply List.ext_getElem (by simp [bgsCanonEdges, canonicalBgsRoundEdges])
      intro d hd1 hd2
      simp only [bgsCanonEdges, List.length_map, List.length_range] at hd1
      simp only [bgsCanonEdges, canonicalBgsRoundEdges, List.getElem_map, List.getElem_range, List.getElem_finRange]
      let df : Fin (bgsRoundL ri.val) := (List.finRange (bgsRoundL ri.val))[d]'(by simp; exact hd1)
      have hdf : df.val = d := by simp [df]
      let ow : Fin (bgsNumOwners ri.val) := ⟨gd.owner ri.val, gd_owner_lt_bgsNumOwners gd ri.val⟩
      set kk := bgsRoundL ri.val - 1 - d
      set s := siblingIdx (gd.leaf ri.val / 2 ^ kk)
      have hsLt : s < 2 ^ (bgsRoundL ri.val - kk) := by
        rw [show bgsRoundL ri.val - kk = d + 1 by omega]
        exact bgsOwnerSub_lt (by omega) (gd_leaf_lt gd ri.val)
      change (if s < 2 ^ (bgsRoundL ri.val - kk) then _ else 0) = _
      rw [if_pos hsLt]
      have hposVal : gd.posNat = (htPosToFin gd.htPos).val := rfl
      have hlen : (bgsRoundLeavesOf h skSeed (htPosToFin gd.htPos).val ri.val ow.val).length = 2 ^ bgsRoundL ri.val := by
        unfold bgsRoundLeavesOf bgsRoundL; split_ifs <;> simp
      have hol := bgsOwnerLayer_agrees hag (htPosToFin gd.htPos) ri ow
        (bgsRoundLeavesOf h skSeed (htPosToFin gd.htPos).val ri.val ow.val) hlen
        (bgsRoundLeavesOf_agrees hag (htPosToFin gd.htPos) ri ow) kk (by omega) ⟨s, hsLt⟩
      have hsLtD : s < 2 ^ (df.val + 1) := by rw [hdf]; exact bgsOwnerSub_lt (by omega) (gd_leaf_lt gd ri.val)
      have hlbl : bgsOwnerTreeLabel (htPosToFin gd.htPos) ri ow kk (by omega) ⟨s, hsLt⟩ =
          bgsEdgeLabel (htPosToFin gd.htPos) ri ow df ⟨s, hsLtD⟩ 0 (Nat.zero_le _) := by
        rw [bgsEdgeLabel_zero_eq_ownerTreeLabel (htPosToFin gd.htPos) ri ow df ⟨s, hsLtD⟩]
        exact bgsOwnerTreeLabel_congr (htPosToFin gd.htPos) ri ow (by dsimp [kk]; omega) rfl
      rw [hlbl] at hol
      have hgv := bgsGuardVal_edge_agrees hag (htPosToFin gd.htPos) ri ow df ⟨s, hsLtD⟩
        (bgsRoundCap ri.val d - (gd.roundDigits ri.val).getD d 0) (by rw [hdf]; exact Nat.sub_le _ _)
      rw [← hol] at hgv
      simpa only [hposVal, ow, s, siblingIdx, hdf, kk, Fin.val_cast] using hgv
    unfold canonicalBgsEdges
    have hfl : (List.finRange BGS_ROUNDS).flatMap (canonicalBgsRoundEdges v gd) =
        (List.range 12).flatMap (fun ri => bgsCanonEdges h skSeed gd ri) := by
      have h12 : List.range 12 = (List.finRange BGS_ROUNDS).map Fin.val := by decide
      rw [h12, List.flatMap_map]
      apply List.flatMap_congr; intro ri _; exact (hround ri).symm
    exact hfl.symm
  · apply List.ext_getElem (by simp [canonicalBgsMerkle])
    intro j hj1 hj2
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hj1
    simp only [canonicalBgsMerkle, List.getElem_map, List.getElem_finRange]
    by_cases hj3 : j < 3
    · rw [List.getElem_append_left (by simp; exact hj3)]
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      exact bgsTopLevel_agrees hag (htPosToFin gd.htPos) j (by omega)
        (siblingIdx (gd.uInit.val / 2 ^ j)) (bgsMerkleSib_lt gd.uInit.isLt (by omega))
    · have hjEq : j = 3 := by omega
      subst hjEq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
      exact bgsTopLevel_agrees hag (htPosToFin gd.htPos) 3 le_rfl
        (siblingIdx (gd.uInit.val / 2 ^ 3)) (bgsMerkleSib_lt gd.uInit.isLt le_rfl)

/-- On the top tree the committed opening label is the frozen lookup of the ordinary label. -/
private theorem openingLabel_top_lookup (v : CircuitVals) (w : L3Spine)
    (tr : Fin (2 ^ htTreeBits 3)) (htr : tr.val = 0) (k idx : Nat)
    (hk : k + 1 ≤ htHeight 3) (hi : idx < 2 ^ (htHeight 3 - (k + 1))) :
    openingLabel v (some w) (.inr (htTreeLabel ⟨3, by decide⟩ tr (k + 1) idx hk hi)) =
      w.lookup (k + 1) idx (labelNode v (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ (k + 1) idx hk hi))) := by
  have e : tr = ⟨0, by decide⟩ := Fin.ext htr
  subst e
  show (if (3 : Nat) = 3 ∧ (0 : Nat) = 0 then
      w.lookup (k + 1) idx (labelNode v (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ (k + 1) idx hk hi)))
    else labelNode v (.inr (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ (k + 1) idx hk hi))) = _
  exact if_pos ⟨rfl, rfl⟩

private theorem canonL3Heap_authMid_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) (gd : GoodDigest) (l : Fin D_LAYERS) (hl3Eq : l.val = 3) :
    (frozenL3Heap h skSeed w).authMid (gd.htLeafAt l.val) = canonicalHtMidAuth v (htPosToFin gd.htPos) l (some w) := by
  have hlf3' : l = ⟨3, by decide⟩ := Fin.ext hl3Eq
  subst hlf3'
  have hlfEq : gd.htLeafAt 3 = htLeaf 3 gd.posNat := gd_htLeafAt_eq_htLeaf gd (by decide)
  have htree3 : htTree 3 gd.posNat = 0 := (gd_htTree_eq gd).1
  have hwl : (wotsLeafOfPos ⟨3, by decide⟩ (htPosToFin gd.htPos)).leaf.val = gd.htLeafAt 3 := hlfEq.symm
  have htr : (wotsLeafOfPos ⟨3, by decide⟩ (htPosToFin gd.htPos)).tree = ⟨0, by simp [wotsLeafOfPos, htTreeBits]⟩ :=
    Fin.ext (by dsimp [wotsLeafOfPos]; exact htree3)
  apply List.ext_getElem (by simp [L3Heap.authMid, canonicalHtMidAuth, htMidAuthLen])
  intro j hj1 hj2
  simp only [L3Heap.authMid, List.length_map, List.length_range] at hj1
  simp only [L3Heap.authMid, canonicalHtMidAuth, List.getElem_map, List.getElem_range, List.getElem_finRange]
  have hlfPow : gd.htLeafAt 3 < 2 ^ htHeight 3 := lt_of_lt_of_le (gd_htLeafAt_lt gd (by decide)) (htN_le_pow_height (by decide))
  have hidx : siblingIdx (gd.htLeafAt 3 / 2 ^ (j + 1)) < 2 ^ (9 - (j + 1)) := by
    have := htMidSib_lt (l := 3) (by decide) (lf := gd.htLeafAt 3) (j := j) hlfPow (by simp [htMidAuthLen]; exact hj1)
    simpa [htHeight] using this
  change ((frozenL3Heap h skSeed w).level (j + 1)).getD (siblingIdx (gd.htLeafAt 3 / 2 ^ (j + 1))) 0 = _
  rw [frozenL3Heap_level_getD h skSeed w (by omega) hidx, ← hwl]
  have ha := htTreeNode_agrees hag ⟨3, by decide⟩ ⟨0, by decide⟩ (j + 1) (by simp [htHeight]; omega)
    (siblingIdx ((wotsLeafOfPos ⟨3, by decide⟩ (htPosToFin gd.htPos)).leaf.val / 2 ^ (j + 1)))
    (by have := htMidSib_lt (l := 3) (by decide) (wotsLeafOfPos ⟨3, by decide⟩ (htPosToFin gd.htPos)).leaf.isLt
          (by simp [htMidAuthLen]; exact hj1); simpa [htHeight] using this)
  rw [ha]
  exact (openingLabel_top_lookup v w _ (congrArg Fin.val htr) _ _ _ _).symm

private theorem htTreeLabel_congr {l : Fin D_LAYERS} {t1 t2 : Fin (2 ^ htTreeBits l.val)}
    {a b : Nat} (ha' : a ≤ htHeight l.val) (hb' : b ≤ htHeight l.val)
    {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b))
    (ht : t1 = t2) (hlv : a = b) (hi : ia = ib) :
    htTreeLabel l t1 a ia ha' hia = htTreeLabel l t2 b ib hb' hib := by
  subst ht; subst hlv; subst hi; rfl

private theorem htMidAuth_lt3_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : GoodDigest) (l : Fin D_LAYERS) (hl3 : l.val < 3) :
    (((List.range (htHeight l.val - 1)).map fun j =>
        htTreeNode h skSeed l.val (htTree l.val gd.posNat) j ((gd.htLeafAt l.val / 2 ^ j) ^^^ 1)) ++
      [if gd.htLeafAt l.val < 2 ^ (htHeight l.val - 1) then
         htTreeNode h skSeed l.val (htTree l.val gd.posNat) (htHeight l.val - 1) 1
       else
         htTreeNode h skSeed l.val (htTree l.val gd.posNat) (htHeight l.val - 1) 0]).drop 1 =
      canonicalHtMidAuth v (htPosToFin gd.htPos) l := by
  let hh := htHeight l.val
  let half := 2 ^ (hh - 1)
  let pos := htPosToFin gd.htPos
  let wl := wotsLeafOfPos l pos
  have hlfEq : gd.htLeafAt l.val = htLeaf l.val gd.posNat := gd_htLeafAt_eq_htLeaf gd l.isLt
  have hwlLeaf : wl.leaf.val = gd.htLeafAt l.val := hlfEq.symm
  have htrVal : htTree l.val gd.posNat = wl.tree.val := rfl
  have hlfPow : gd.htLeafAt l.val < 2 ^ hh := lt_of_lt_of_le (gd_htLeafAt_lt gd l.isLt) (htN_le_pow_height l.isLt)
  have hht2 : 2 ≤ hh := by
    have hcases : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
    rcases hcases with hl | hl | hl <;> simp [hh, hl, htHeight]
  have hhalf2 : 2 * half = 2 ^ hh := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hrangeEq : List.range (hh - 1) = List.range ((hh - 2) + 1) := by congr 1; omega
  change (((List.range (hh - 1)).map fun j =>
        htTreeNode h skSeed l.val (htTree l.val gd.posNat) j ((gd.htLeafAt l.val / 2 ^ j) ^^^ 1)) ++
      [if gd.htLeafAt l.val < half then
         htTreeNode h skSeed l.val (htTree l.val gd.posNat) (hh - 1) 1
       else
         htTreeNode h skSeed l.val (htTree l.val gd.posNat) (hh - 1) 0]).drop 1 = _
  rw [hrangeEq, list_range_succ_zero, List.map_cons, List.map_map,
    List.cons_append, List.drop_succ_cons, List.drop_zero]
  apply List.ext_getElem (by simp [canonicalHtMidAuth, htMidAuthLen, hl3, hh]; omega)
  intro j hj1 hj2
  have hjMid : j < htMidAuthLen l.val := by
    simpa [canonicalHtMidAuth] using hj2
  have hj2' : j < hh - 1 := by
    simpa [htMidAuthLen, hl3, hh] using hjMid
  simp only [canonicalHtMidAuth, List.getElem_map, List.getElem_finRange]
  by_cases hj : j < hh - 2
  · rw [List.getElem_append_left (by simp; exact hj)]
    simp only [List.getElem_map, List.getElem_range, Function.comp_def]
    have harg : (gd.htLeafAt l.val / 2 ^ (j + 1)) ^^^ 1 = siblingIdx (wl.leaf.val / 2 ^ (j + 1)) := by
      rw [hwlLeaf]; rfl
    have ha := htTreeNode_agrees hag l wl.tree (j + 1) (by dsimp [hh] at *; omega)
      (siblingIdx (wl.leaf.val / 2 ^ (j + 1))) (htMidSib_lt l.isLt wl.leaf.isLt hjMid)
    rw [harg, htrVal, ha]
    exact congrArg (fun s => labelNode v (.inr s)) (htTreeLabel_congr _ _ _ _ rfl rfl rfl)
  · have hjEq : j = hh - 2 := by omega
    subst hjEq
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
    have hhSub : hh - 2 + 1 = hh - 1 := by omega
    have htop : (if gd.htLeafAt l.val < half then 1 else 0) = siblingIdx (wl.leaf.val / 2 ^ (hh - 1)) := by
      rw [siblingIdx_eq_ite, hwlLeaf]
      by_cases hlt : gd.htLeafAt l.val < half
      · have hq0 : gd.htLeafAt l.val / 2 ^ (hh - 1) = 0 := Nat.div_eq_of_lt hlt
        rw [if_pos hlt, hq0]; decide
      · have hq1 : gd.htLeafAt l.val / 2 ^ (hh - 1) = 1 :=
          Nat.div_eq_of_lt_le (by rw [one_mul]; exact Nat.le_of_not_lt hlt)
            (by change gd.htLeafAt l.val < 2 * half; rw [hhalf2]; exact hlfPow)
        rw [if_neg hlt, hq1]; decide
    have htopN : (if gd.htLeafAt l.val < half then htTreeNode h skSeed l.val (htTree l.val gd.posNat) (hh - 1) 1
        else htTreeNode h skSeed l.val (htTree l.val gd.posNat) (hh - 1) 0) =
        htTreeNode h skSeed l.val wl.tree.val (hh - 1) (siblingIdx (wl.leaf.val / 2 ^ (hh - 1))) := by
      rw [htrVal, ← htop]; split_ifs <;> rfl
    have ha := htTreeNode_agrees hag l wl.tree (hh - 1) (by dsimp [hh]; have := htHeight_pos l.val; omega)
      (siblingIdx (wl.leaf.val / 2 ^ (hh - 1))) (by
        have := htMidSib_lt l.isLt wl.leaf.isLt hjMid
        simpa only [hhSub] using this)
    rw [htopN, ha]
    exact congrArg (fun s => labelNode v (.inr s))
      (htTreeLabel_congr _ _ _ _ rfl hhSub.symm (by simp only [Fin.val_cast, hhSub]; rfl))

theorem eval_signHtLayerM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) (gd : GoodDigest) (l : Fin D_LAYERS) :
    let pos := htPosToFin gd.htPos
    let wl := wotsLeafOfPos l pos
    evalWithAnswerFn h (signHtLayerM skSeed (frozenL3Heap h skSeed w) gd l.val
        (honestMsgPair v wl).1 (honestMsgPair v wl).2) =
      match honestWotsSearch h v wl with
      | none => none
      | some (ctr, wdigs) =>
          some (ctr,
            (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).1,
            canonicalHtStep1 v pos l wdigs,
            canonicalHtRestChains v pos l wdigs,
            canonicalHtMidAuth v pos l (if l.val < 3 then none else some w),
            if hl3 : l.val < 3 then (honestMsgPair v (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ pos)).1 else 0,
            if hl3 : l.val < 3 then (honestMsgPair v (wotsLeafOfPos ⟨l.val + 1, by unfold D_LAYERS; omega⟩ pos)).2 else 0) := by
  dsimp only
  set pos := htPosToFin gd.htPos
  set wl := wotsLeafOfPos l pos
  have hlfEq : gd.htLeafAt l.val = htLeaf l.val gd.posNat := gd_htLeafAt_eq_htLeaf gd l.isLt
  have hlfN : gd.htLeafAt l.val < htN l.val := gd_htLeafAt_lt gd l.isLt
  have hlfPow : gd.htLeafAt l.val < 2 ^ htHeight l.val := lt_of_lt_of_le hlfN (htN_le_pow_height l.isLt)
  have hsibN : gd.htLeafAt l.val ^^^ 1 < htN l.val := by
    have hev := htN_even l.val
    rw [nat_xor_one]; split_ifs <;> omega
  have hauth0Step : ∀ (jp : Node → OracleComp HashSpec (Option (Nat × Nat × Node × List Node × List Node × Node × Node))),
      evalWithAnswerFn h (if l.val = 3 then (pure ((frozenL3Heap h skSeed w).auth0 (gd.htLeafAt l.val)) >>= jp) else
        (htLeafM skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val ^^^ 1) none >>= fun x => pure (merkleNodeOf x.1) >>= jp)) =
      evalWithAnswerFn h (jp (labelNode v (.inr (auth0Site wl)))) := by
    intro jp
    have ha0 : htCanonAuth0 h skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) =
        labelNode v (.inr (auth0Site wl)) := by
      rw [hlfEq]; exact htCanonAuth0_agrees hag l pos
    by_cases h3 : l.val = 3
    · rw [if_pos h3, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ← ha0]
      unfold L3Heap.auth0 htCanonAuth0
      have htree3 : htTree l.val gd.posNat = 0 := by rw [h3]; exact (gd_htTree_eq gd).1
      have hsib512 : gd.htLeafAt l.val ^^^ 1 < 2 ^ (9 - 0) := by
        have hlt3 : gd.htLeafAt l.val ^^^ 1 < htN 3 := by rw [← h3]; exact hsibN
        exact lt_of_lt_of_le hlt3 (by decide)
      rw [frozenL3Heap_level_getD h skSeed w (by decide) hsib512, htree3, h3]
      rfl
    · rw [if_neg h3, evalWithAnswerFn_bind,
        eval_htLeafM_spec h skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val ^^^ 1) none (fun _ h => by cases h),
        evalWithAnswerFn_bind, evalWithAnswerFn_pure, ← ha0]
      unfold htCanonAuth0 htTreeNode; rw [if_pos hsibN]
  unfold signHtLayerM; dsimp only
  rw [hauth0Step, evalWithAnswerFn_bind]
  have hsearchEq : evalWithAnswerFn h (searchLoop
        (fun ctr => wireHWots l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) ctr (honestMsgPair v wl).1 (honestMsgPair v wl).2)
        (decodeHWotsTarget l.val (auth0Strip l.val (labelNode v (.inr (auth0Site wl)))).2)
        (htMaxCtr l.val) 0) = honestWotsSearch h v wl := by
    unfold honestWotsSearch auth0CarryOf wl wotsLeafOfPos
    dsimp only; rw [hlfEq]; rfl
  rw [hsearchEq]
  cases hf : honestWotsSearch h v wl with
  | none => rw [evalWithAnswerFn_pure]
  | some pW =>
    rcases pW with ⟨ctr, wdigs⟩
    dsimp only
    obtain ⟨_, _, hdecTgt⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ 0 (ctr, wdigs) hf
    have hdecCarry := (decodeHWotsTarget_some_iff l.val (auth0CarryOf v wl) _ wdigs).mp hdecTgt
    have hv : wotsValidX l.val wdigs := ((decodeHWotsCarry_some_iff l.val _ _ _).mp hdecCarry).1
    have hchList : ((List.range (htL l.val)).map fun c => htLeafMid h skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) c wdigs) =
        canonicalHtChainsAll v pos l wdigs := by
      apply List.ext_getElem (by simp [canonicalHtChainsAll])
      intro c hc1 hc2
      simp only [List.length_map, List.length_range] at hc1
      simp only [canonicalHtChainsAll, List.getElem_map, List.getElem_range, List.getElem_finRange]
      rw [hlfEq]
      exact htLeafMid_agrees hag l wl.tree wl.leaf ⟨c, hc1⟩ wdigs
    by_cases hl3 : l.val < 3
    · simp only [if_pos hl3, dif_pos hl3]
      set hh := htHeight l.val
      set half := 2 ^ (hh - 1)
      have hht2 : 2 ≤ hh := by
        have hcases : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
        rcases hcases with hl | hl | hl <;> simp [hh, hl, htHeight]
      have hhalf2 : 2 * half = 2 ^ hh := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hca0 : labelNode v (.inr (auth0Site wl)) = htTreeNode h skSeed l.val (htTree l.val gd.posNat) 0 (gd.htLeafAt l.val ^^^ 1) := by
        rw [hlfEq]; exact (htCanonAuth0_agrees hag l pos).symm
      have hneSib : gd.htLeafAt l.val ≠ gd.htLeafAt l.val ^^^ 1 := by
        rw [nat_xor_one]; split_ifs <;> omega
      rw [evalWithAnswerFn_bind]
      have hsubL := eval_htSubtreeM_spec h skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) wdigs hv
        (gd.htLeafAt l.val ^^^ 1) hneSib hlfN (hh - 1) 0 (Nat.zero_mod _)
      have hsubR := eval_htSubtreeM_spec h skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) wdigs hv
        (gd.htLeafAt l.val ^^^ 1) hneSib hlfN (hh - 1) half (Nat.mod_self _)
      rw [← hca0] at hsubL hsubR
      rw [hsubL]; dsimp only
      rw [evalWithAnswerFn_bind, hsubR]; dsimp only
      rw [evalWithAnswerFn_pure]
      have hdiv0 : 0 / half = 0 := Nat.zero_div _
      have hdiv1 : half / half = 1 := Nat.div_self (by positivity)
      rw [hdiv0, hdiv1]
      have hchEq : (if gd.htLeafAt l.val < half then
            if 0 ≤ gd.htLeafAt l.val ∧ gd.htLeafAt l.val < 0 + half then
              some ((List.range (htL l.val)).map fun c => htLeafMid h skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) c wdigs)
            else none
          else
            if half ≤ gd.htLeafAt l.val ∧ gd.htLeafAt l.val < half + half then
              some ((List.range (htL l.val)).map fun c => htLeafMid h skSeed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) c wdigs)
            else none).getD [] = canonicalHtChainsAll v pos l wdigs := by
        rw [hchList]; split_ifs <;> simp at * <;> omega
      have hmidEq : ((if gd.htLeafAt l.val < half then
            if 0 ≤ gd.htLeafAt l.val ∧ gd.htLeafAt l.val < 0 + half then
              (List.range (hh - 1)).map fun j => htTreeNode h skSeed l.val (htTree l.val gd.posNat) j ((gd.htLeafAt l.val / 2 ^ j) ^^^ 1)
            else []
          else
            if half ≤ gd.htLeafAt l.val ∧ gd.htLeafAt l.val < half + half then
              (List.range (hh - 1)).map fun j => htTreeNode h skSeed l.val (htTree l.val gd.posNat) j ((gd.htLeafAt l.val / 2 ^ j) ^^^ 1)
            else []) ++
            [if gd.htLeafAt l.val < half then htTreeNode h skSeed l.val (htTree l.val gd.posNat) (hh - 1) 1
             else htTreeNode h skSeed l.val (htTree l.val gd.posNat) (hh - 1) 0]).drop 1 =
          canonicalHtMidAuth v pos l := by
        have hif : (if gd.htLeafAt l.val < half then
              if 0 ≤ gd.htLeafAt l.val ∧ gd.htLeafAt l.val < 0 + half then
                (List.range (hh - 1)).map fun j => htTreeNode h skSeed l.val (htTree l.val gd.posNat) j ((gd.htLeafAt l.val / 2 ^ j) ^^^ 1)
              else []
            else
              if half ≤ gd.htLeafAt l.val ∧ gd.htLeafAt l.val < half + half then
                (List.range (hh - 1)).map fun j => htTreeNode h skSeed l.val (htTree l.val gd.posNat) j ((gd.htLeafAt l.val / 2 ^ j) ^^^ 1)
              else []) =
            (List.range (hh - 1)).map fun j => htTreeNode h skSeed l.val (htTree l.val gd.posNat) j ((gd.htLeafAt l.val / 2 ^ j) ^^^ 1) := by
          split_ifs <;> first | rfl | omega
        rw [hif]; exact htMidAuth_lt3_agrees hag gd l hl3
      have hpair := htCanonCur_agrees hag ⟨l.val + 1, by unfold D_LAYERS; omega⟩ gd
      unfold htCanonCur at hpair
      rw [hchEq, hmidEq]
      simp only [canonicalHtStep1, canonicalHtRestChains, Option.some.injEq, Prod.mk.injEq, true_and]
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · have hl3Eq : l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
      have htree3 : htTree l.val gd.posNat = 0 := by rw [hl3Eq]; exact (gd_htTree_eq gd).1
      simp only [if_neg hl3, dif_neg hl3, evalWithAnswerFn_bind, eval_htLeafSkipM_eq, evalWithAnswerFn_pure]
      have hch3 : ((List.range (htL 3)).map fun c => htLeafMid h skSeed 3 0 (gd.htLeafAt l.val) c wdigs) =
          canonicalHtChainsAll v pos l wdigs := by
        rw [← htree3, ← hl3Eq]; exact hchList
      have hmid3 : (frozenL3Heap h skSeed w).authMid (gd.htLeafAt l.val) = canonicalHtMidAuth v pos l (some w) :=
        canonL3Heap_authMid_agrees hag w gd l hl3Eq
      rw [hch3, hmid3]
      simp only [canonicalHtStep1, canonicalHtRestChains, hl3Eq]

attribute [local irreducible] bgsSignFtsM signHtLayerM encodeCompactSig honestMsgPair honestWotsSearch
  canonicalBgsStep1 canonicalBgsEdges canonicalBgsMerkle canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth

theorem eval_signAttemptM_honest_inr {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) (r : RVal) (gd : GoodDigest) {sig : CompactSig}
    (ha : evalWithAnswerFn h (signAttemptM skSeed (frozenL3Heap h skSeed w) r gd) = Sum.inr sig) :
    ∃ (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSig v gd cws r ctrs (some w)) := by
  have hbgs := eval_bgsSignFtsM_honest hag gd
  have hs0 := eval_signHtLayerM_honest hag w gd ⟨0, by decide⟩
  have hs1 := eval_signHtLayerM_honest hag w gd ⟨1, by decide⟩
  have hs2 := eval_signHtLayerM_honest hag w gd ⟨2, by decide⟩
  have hs3 := eval_signHtLayerM_honest hag w gd ⟨3, by decide⟩
  unfold signAttemptM at ha
  rw [evalWithAnswerFn_bind, hbgs] at ha; dsimp only at ha
  rw [evalWithAnswerFn_bind, hs0] at ha
  cases h0 : honestWotsSearch h v (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)) with
  | none => rw [h0] at ha; dsimp only at ha; rw [evalWithAnswerFn_pure] at ha; cases ha
  | some p0 =>
    rcases p0 with ⟨c0, w0⟩
    rw [h0] at ha; dsimp only at ha; rw [dif_pos (by decide), dif_pos (by decide)] at ha
    rw [evalWithAnswerFn_bind, hs1] at ha
    cases h1 : honestWotsSearch h v (wotsLeafOfPos ⟨1, by decide⟩ (htPosToFin gd.htPos)) with
    | none => rw [h1] at ha; dsimp only at ha; rw [evalWithAnswerFn_pure] at ha; cases ha
    | some p1 =>
      rcases p1 with ⟨c1, w1⟩
      rw [h1] at ha; dsimp only at ha; rw [dif_pos (by decide), dif_pos (by decide)] at ha
      rw [evalWithAnswerFn_bind, hs2] at ha
      cases h2 : honestWotsSearch h v (wotsLeafOfPos ⟨2, by decide⟩ (htPosToFin gd.htPos)) with
      | none => rw [h2] at ha; dsimp only at ha; rw [evalWithAnswerFn_pure] at ha; cases ha
      | some p2 =>
        rcases p2 with ⟨c2, w2⟩
        rw [h2] at ha; dsimp only at ha; rw [dif_pos (by decide), dif_pos (by decide)] at ha
        rw [evalWithAnswerFn_bind, hs3] at ha
        cases h3 : honestWotsSearch h v (wotsLeafOfPos ⟨3, by decide⟩ (htPosToFin gd.htPos)) with
        | none => rw [h3] at ha; dsimp only at ha; rw [evalWithAnswerFn_pure] at ha; cases ha
        | some p3 =>
          rcases p3 with ⟨c3, w3⟩
          rw [h3] at ha; dsimp only at ha; rw [evalWithAnswerFn_pure] at ha
          injection ha with ha
          refine ⟨![c0, c1, c2, c3], ![w0, w1, w2, w3], ?_, ?_⟩
          · intro l; fin_cases l <;> assumption
          · rw [← ha]
            unfold canonicalParsedSig canonicalAuthTopRem
            rw [canonL3Heap_topSib_agrees hag w gd.lf3.val]
            rfl

theorem eval_signAttemptM_honest_inl {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) (r : RVal) (gd : GoodDigest) {fl : Nat}
    (ha : evalWithAnswerFn h (signAttemptM skSeed (frozenL3Heap h skSeed w) r gd) = Sum.inl fl) :
    ∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos)) = none := by
  have hbgs := eval_bgsSignFtsM_honest hag gd
  have hs0 := eval_signHtLayerM_honest hag w gd ⟨0, by decide⟩
  have hs1 := eval_signHtLayerM_honest hag w gd ⟨1, by decide⟩
  have hs2 := eval_signHtLayerM_honest hag w gd ⟨2, by decide⟩
  have hs3 := eval_signHtLayerM_honest hag w gd ⟨3, by decide⟩
  unfold signAttemptM at ha
  rw [evalWithAnswerFn_bind, hbgs] at ha; dsimp only at ha
  rw [evalWithAnswerFn_bind, hs0] at ha
  cases h0 : honestWotsSearch h v (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)) with
  | none => exact ⟨⟨0, by decide⟩, h0⟩
  | some p0 =>
    rcases p0 with ⟨c0, w0⟩
    rw [h0] at ha; dsimp only at ha; rw [dif_pos (by decide), dif_pos (by decide)] at ha
    rw [evalWithAnswerFn_bind, hs1] at ha
    cases h1 : honestWotsSearch h v (wotsLeafOfPos ⟨1, by decide⟩ (htPosToFin gd.htPos)) with
    | none => exact ⟨⟨1, by decide⟩, h1⟩
    | some p1 =>
      rcases p1 with ⟨c1, w1⟩
      rw [h1] at ha; dsimp only at ha; rw [dif_pos (by decide), dif_pos (by decide)] at ha
      rw [evalWithAnswerFn_bind, hs2] at ha
      cases h2 : honestWotsSearch h v (wotsLeafOfPos ⟨2, by decide⟩ (htPosToFin gd.htPos)) with
      | none => exact ⟨⟨2, by decide⟩, h2⟩
      | some p2 =>
        rcases p2 with ⟨c2, w2⟩
        rw [h2] at ha; dsimp only at ha; rw [dif_pos (by decide), dif_pos (by decide)] at ha
        rw [evalWithAnswerFn_bind, hs3] at ha
        cases h3 : honestWotsSearch h v (wotsLeafOfPos ⟨3, by decide⟩ (htPosToFin gd.htPos)) with
        | none => exact ⟨⟨3, by decide⟩, h3⟩
        | some p3 =>
          rcases p3 with ⟨c3, w3⟩
          rw [h3] at ha; dsimp only at ha; rw [evalWithAnswerFn_pure] at ha; cases ha

theorem eval_signTryLoopPlain_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) (r0 : RVal) (msg : Message) :
    ∀ fuel i sig,
      evalWithAnswerFn h (signTryLoopPlain skSeed msg (frozenL3Heap h skSeed w) r0 fuel i) = some sig →
      ∃ (j : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
        i ≤ j ∧ j < i + fuel ∧ (∀ k, i ≤ k → k < j → TrialRejected h v r0 msg k (some w)) ∧
        decodeHMsgTarget (l3CarryWith v (some w)) (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
        sig = encodeCompactSig (canonicalParsedSig v gd cws (rAt r0 j) ctrs (some w)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ heq; simp [signTryLoopPlain] at heq
  | succ fuel ih =>
    intro i sig heq
    rw [signTryLoopPlain, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    dsimp only at heq
    rw [l3CarryFn_canonL3Heap hag w] at heq
    cases hd : decodeHMsgTarget (l3CarryWith v (some w)) (h (wireHMsg (rAt r0 i) msg)) with
    | none =>
      rw [hd] at heq
      obtain ⟨j, gd, ctrs, cws, h1, h2, hrej, hdj, hS, hsig⟩ := ih (i + 1) sig heq
      refine ⟨j, gd, ctrs, cws, by omega, by omega, fun k hk1 hk2 => ?_, hdj, hS, hsig⟩
      by_cases hki : k = i
      · subst hki; intro gd' hgd'; rw [hd] at hgd'; cases hgd'
      · exact hrej k (by omega) hk2
    | some gd =>
      rw [hd] at heq; dsimp only at heq
      rw [evalWithAnswerFn_bind] at heq
      cases ha : evalWithAnswerFn h (signAttemptM skSeed (frozenL3Heap h skSeed w) (rAt r0 i) gd) with
      | inl fl =>
        rw [ha] at heq; dsimp only at heq
        obtain ⟨j, gd', ctrs, cws, h1, h2, hrej, hdj, hS, hsig⟩ := ih (i + 1) sig heq
        refine ⟨j, gd', ctrs, cws, by omega, by omega, fun k hk1 hk2 => ?_, hdj, hS, hsig⟩
        by_cases hki : k = i
        · subst hki; intro gd'' hgd''
          rw [hd] at hgd''; cases hgd''
          exact eval_signAttemptM_honest_inl hag w (rAt r0 k) gd ha
        · exact hrej k (by omega) hk2
      | inr sig' =>
        rw [ha] at heq; dsimp only at heq; rw [evalWithAnswerFn_pure] at heq
        obtain ⟨ctrs, cws, hS, hsig'⟩ := eval_signAttemptM_honest_inr hag w (rAt r0 i) gd ha
        refine ⟨i, gd, ctrs, cws, le_rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), hd, hS, ?_⟩
        rw [← Option.some.inj heq]; exact hsig'

theorem signTryLoopPlain_isSome_of_accept {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (w : L3Spine) (r0 : RVal) (msg : Message) {j : Nat} {gd : GoodDigest}
    (hdj : decodeHMsgTarget (l3CarryWith v (some w)) (h (wireHMsg (rAt r0 j) msg)) = some gd)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos))).isSome) :
    ∀ fuel i0, i0 ≤ j → j < i0 + fuel → (∀ k, i0 ≤ k → k < j → TrialRejected h v r0 msg k (some w)) →
      (evalWithAnswerFn h (signTryLoopPlain skSeed msg (frozenL3Heap h skSeed w) r0 fuel i0)).isSome := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h2 _; omega
  | succ fuel ih =>
    intro i0 h1 h2 hrej
    rw [signTryLoopPlain, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    dsimp only
    rw [l3CarryFn_canonL3Heap hag w]
    by_cases hij : i0 = j
    · subst hij
      rw [hdj]; dsimp only; rw [evalWithAnswerFn_bind]
      cases ha : evalWithAnswerFn h (signAttemptM skSeed (frozenL3Heap h skSeed w) (rAt r0 i0) gd) with
      | inl fl =>
        exfalso
        obtain ⟨l, hl⟩ := eval_signAttemptM_honest_inl hag w (rAt r0 i0) gd ha
        have := haj l; rw [hl] at this; cases this
      | inr sig => simp
    · have hrejI := hrej i0 le_rfl (by omega)
      have ihI := ih (i0 + 1) (by omega) (by omega) (fun k hk1 hk2 => hrej k (by omega) hk2)
      cases hd : decodeHMsgTarget (l3CarryWith v (some w)) (h (wireHMsg (rAt r0 i0) msg)) with
      | none => exact ihI
      | some gd0 =>
        dsimp only; rw [evalWithAnswerFn_bind]
        cases ha : evalWithAnswerFn h (signAttemptM skSeed (frozenL3Heap h skSeed w) (rAt r0 i0) gd0) with
        | inl _ => exact ihI
        | inr sig =>
          exfalso
          obtain ⟨ctrs, cws, hS, _⟩ := eval_signAttemptM_honest_inr hag w (rAt r0 i0) gd0 ha
          obtain ⟨l, hl⟩ := hrejI gd0 hd
          rw [hS l] at hl; cases hl

/-- Evaluation of the shared preamble. Exhaustion has no salt query and no
message trial. The same structural outcome applies to all messages. -/
theorem eval_withSigningHeap_honest {h : Hash} {sk : SecretKey} {v : CircuitVals} {r : TopRecord}
    (ag : AgreesOnSearch h (skSeedOf sk) v r) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    evalWithAnswerFn h (withSigningHeap sk msg run) =
      match r.outcome with
      | .exhausted => .exhausted
      | .found a => .found (evalWithAnswerFn h (run (frozenL3Heap h (skSeedOf sk) (a.spine (.ofVals v)))
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) := by
  rw [withSigningHeap_eq, evalWithAnswerFn_bind, eval_buildL3HeapM_false_search,
    eval_topSearch_honest ag, TopRecord.result_eq_topOutcome]
  generalize r.outcome = o
  cases o with
  | exhausted => simp only [topOutcome, signingFinish, evalWithAnswerFn_pure]
  | found a => simp only [topOutcome, eval_signingFinish_found]

/-- Both signers at an abstract fuel (so no definitional unfolding of the loop is possible). -/
theorem eval_signPlainWithFuel_found {h : Hash} {sk : SecretKey} {v : CircuitVals} {r : TopRecord}
    {a : TopTrial} (ag : AgreesOnSearch h (skSeedOf sk) v r) (hw : r.outcome = .found a)
    (msg : Message) (fuel : Nat) :
    evalWithAnswerFn h (signIdealPlainWithFuel fuel sk msg) =
      evalWithAnswerFn h (signTryLoopPlain (skSeedOf sk) msg (frozenL3Heap h (skSeedOf sk) (a.spine (.ofVals v)))
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0) := by
  unfold signIdealPlainWithFuel
  rw [evalWithAnswerFn_map, eval_withSigningHeap_honest ag, hw]
  all_goals rfl

theorem eval_signPlainWithFuel_exhausted {h : Hash} {sk : SecretKey} {v : CircuitVals} {r : TopRecord}
    (ag : AgreesOnSearch h (skSeedOf sk) v r) (hw : r.outcome = .exhausted) (msg : Message) (fuel : Nat) :
    evalWithAnswerFn h (signIdealPlainWithFuel fuel sk msg) = none := by
  unfold signIdealPlainWithFuel
  rw [evalWithAnswerFn_map, eval_withSigningHeap_honest ag, hw]
  all_goals rfl

theorem eval_signMemoWithFuel_found {h : Hash} {sk : SecretKey} {v : CircuitVals} {r : TopRecord}
    {a : TopTrial} (ag : AgreesOnSearch h (skSeedOf sk) v r) (hw : r.outcome = .found a)
    (msg : Message) (fuel : Nat) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk msg) =
      evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) msg (frozenL3Heap h (skSeedOf sk) (a.spine (.ofVals v)))
        (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) fuel 0 0 [] []) := by
  unfold signIdealWithFuel
  rw [evalWithAnswerFn_map, eval_withSigningHeap_honest ag, hw]
  all_goals rfl

theorem eval_signMemoWithFuel_exhausted {h : Hash} {sk : SecretKey} {v : CircuitVals} {r : TopRecord}
    (ag : AgreesOnSearch h (skSeedOf sk) v r) (hw : r.outcome = .exhausted) (msg : Message) (fuel : Nat) :
    evalWithAnswerFn h (signIdealWithFuel fuel sk msg) = none := by
  unfold signIdealWithFuel
  rw [evalWithAnswerFn_map, eval_withSigningHeap_honest ag, hw]
  all_goals rfl

theorem eval_signIdealPlain_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {r : TopRecord} {a : TopTrial} {sig : CompactSig}
    (ag : AgreesOnSearch h (skSeedOf sk) v r) (hw : r.outcome = .found a)
    (hsg : evalWithAnswerFn h (signIdealPlain sk msg) = some sig) :
    let sp := some (a.spine (.ofVals v))
    let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
    ∃ (i : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      i < M_FTS ∧ (∀ k < i, TrialRejected h v r0 msg k sp) ∧
      decodeHMsgTarget (l3CarryWith v sp) (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSig v gd cws (rAt r0 i) ctrs sp) := by
  have hsg' : evalWithAnswerFn h (signIdealPlainWithFuel M_FTS sk msg) = some sig := hsg
  rw [eval_signPlainWithFuel_found ag hw] at hsg'
  obtain ⟨j, gd, ctrs, cws, _, hj, prev, hd, hs, wire⟩ :=
    eval_signTryLoopPlain_honest ag.ordinary (a.spine (.ofVals v)) _ msg M_FTS 0 sig hsg'
  exact ⟨j, gd, ctrs, cws, by omega, fun k hk => prev k (Nat.zero_le _) hk, hd, hs, wire⟩

theorem eval_signIdeal_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {r : TopRecord} {a : TopTrial} {sig : CompactSig}
    (ag : AgreesOnSearch h (skSeedOf sk) v r) (hw : r.outcome = .found a)
    (hsg : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    let sp := some (a.spine (.ofVals v))
    let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
    ∃ (i : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      i < M_FTS ∧ (∀ k < i, TrialRejected h v r0 msg k sp) ∧
      decodeHMsgTarget (l3CarryWith v sp) (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSig v gd cws (rAt r0 i) ctrs sp) := by
  rcases eval_signIdeal_eq_plain h sk msg with hn | he
  · rw [hn] at hsg; cases hsg
  · exact eval_signIdealPlain_honest ag hw (he.symm.trans hsg)

theorem signIdealPlain_isSome_of_accept {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {r : TopRecord} {a : TopTrial} (ag : AgreesOnSearch h (skSeedOf sk) v r)
    (hw : r.outcome = .found a) {j : Nat} {gd : GoodDigest} (hj : j < M_FTS)
    (hdj : decodeHMsgTarget (l3CarryWith v (some (a.spine (.ofVals v))))
      (h (wireHMsg (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) j) msg)) = some gd)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l (htPosToFin gd.htPos))).isSome)
    (hrej : ∀ k < j, TrialRejected h v (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg k
      (some (a.spine (.ofVals v)))) :
    (evalWithAnswerFn h (signIdealPlain sk msg)).isSome := by
  show (evalWithAnswerFn h (signIdealPlainWithFuel M_FTS sk msg)).isSome
  rw [eval_signPlainWithFuel_found ag hw]
  exact signTryLoopPlain_isSome_of_accept ag.ordinary (a.spine (.ofVals v)) _ msg hdj haj
    M_FTS 0 (Nat.zero_le _) (by omega) (fun k _ hk => hrej k hk)

end ShrincsGolfCandidate.M167_2832.SecHonest
