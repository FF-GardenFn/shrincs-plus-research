import ShrincsGolfCandidate.M167_2832.SecFrame
import ShrincsGolfCandidate.M167_2832.SchemePadFacts

/-!
# `M167_2832` Honest Evaluation Under `AgreesOnCircuit` (`SecHonest.lean`)

The ordinary DAG is used only below the physical full roots. Search records
select the values consumed by the next WOTS and by each authentication slot.
Only a top success reaches the salt; lower strict and total attempts agree on
the scheme's key-wide good event.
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

/-! ### 1. Small Arithmetic & `GoodDigest` Helpers -/

theorem gd_htLeafAt_eq_htLeaf (gd : GoodDigest) {l : Nat} (hl : l < D_LAYERS) :
    gd.htLeafAt l = htLeaf l gd.posNat := sorry

theorem gd_owner_lt_bgsNumOwners (gd : GoodDigest) (ri : Nat) :
    gd.owner ri < bgsNumOwners ri := sorry

theorem bgsOwnerSub_lt {ri d k : Nat} (hL : d + 1 + k = bgsRoundL ri) {lf : Nat} (hlf : lf < 2 ^ bgsRoundL ri) :
    siblingIdx (lf / 2 ^ k) < 2 ^ (d + 1) := sorry

theorem bgsMerkleSib_lt {u k : Nat} (hu : u < 16) (hk : k ≤ 3) :
    siblingIdx (u / 2 ^ k) < 2 ^ (BGS_U_LOG - k) := sorry

def htMidAuthLen (l : Nat) : Nat := if l < 3 then htHeight l - 1 else 7

theorem htMidSib_lt {l : Nat} (hl : l < D_LAYERS) {lf j : Nat}
    (hlf : lf < 2 ^ htHeight l) (hj : j < htMidAuthLen l) :
    siblingIdx (lf / 2 ^ (j + 1)) < 2 ^ (htHeight l - (j + 1)) := sorry

/-! ### 2. Canonical Query Expansion Lemmas -/

private theorem canonicalQuery_bgsLeaf11 (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) (st : Fin (capL 2)) :
    canonicalQuery v (.bgsLeaf11 pos ow lf st) =
      wireBgsGuard pos.val 11 ow.val 2 lf.val st.val (labelNode v (bgsLeafLabel11 pos ow lf st.val (Nat.le_of_lt st.isLt))) := sorry

private theorem canonicalQuery_bgsLeafGL (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin 11) (ow : Fin (bgsNumOwners lay.val)) (lf : Fin 16) :
    canonicalQuery v (.bgsLeafGL pos lay ow lf) =
      wireBgsLeafGL pos.val lay.val ow.val lf.val
        (labelNode v (.inr (bgsOwnerRootSite pos ⟨lay.val + 1, by have := lay.isLt; unfold BGS_ROUNDS; omega⟩
          ⟨(ow.val % 16) * 16 + lf.val, by
            have h1 : ow.val % 16 < 16 := Nat.mod_lt _ (by decide)
            have h2 := lf.isLt
            simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega⟩))) := sorry

private theorem canonicalQuery_bgsEdge (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners lay.val))
    (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) (st : Fin (bgsRoundCap lay.val d.val)) :
    canonicalQuery v (.bgsEdge pos lay ow d ni st) =
      wireBgsGuard pos.val lay.val ow.val d.val ni.val st.val
        (labelNode v (bgsEdgeLabel pos lay ow d ni st.val (Nat.le_of_lt st.isLt))) := sorry

private theorem bgsEdgeLabel_succ_eq (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1)))
    (st : Nat) (hst : st ≤ bgsRoundCap lay.val d.val) (hpos : 0 < st) :
    bgsEdgeLabel pos lay ow d ni st hst = .inr (.bgsEdge pos lay ow d ni ⟨st - 1, by omega⟩) := sorry

private theorem canonicalQuery_bgsNode (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS) (ow : Fin (bgsNumOwners lay.val))
    (d : Fin (bgsRoundL lay.val)) (idx : Fin (2 ^ d.val)) :
    canonicalQuery v (.bgsNode pos lay ow d idx) =
      wireBgsNode pos.val lay.val ow.val d.val idx.val
        (labelNode v (bgsEdgeLabel pos lay ow d ⟨2 * idx.val, by have := idx.isLt; rw [pow_succ]; omega⟩
          (bgsRoundCap lay.val d.val) le_rfl))
        (labelNode v (bgsEdgeLabel pos lay ow d ⟨2 * idx.val + 1, by have := idx.isLt; rw [pow_succ]; omega⟩
          (bgsRoundCap lay.val d.val) le_rfl)) := sorry

private theorem canonicalQuery_bgsMerkle (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (h : Fin (BGS_U_LOG - 1)) (idx : Fin (2 ^ (BGS_U_LOG - 1 - h.val))) :
    canonicalQuery v (.bgsMerkle pos h idx) =
      wireBgsMerkle pos.val h.val idx.val
        (labelNode v (.inr (bgsMerkleSite pos h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show BGS_U_LOG - h.val = (BGS_U_LOG - 1 - h.val) + 1 by omega, pow_succ]; omega))))
        (labelNode v (.inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show BGS_U_LOG - h.val = (BGS_U_LOG - 1 - h.val) + 1 by omega, pow_succ]; omega)))) := sorry

private theorem canonicalQuery_htF (v : CircuitVals)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) (st : Fin (htW l.val - 1)) :
    canonicalQuery v (.htF l tr lf ci st) =
      wireF l.val tr.val lf.val ci.val st.val
        (labelNode v (htChainLabel l tr lf ci st.val (Nat.le_of_lt st.isLt))) := sorry

private theorem canonicalQuery_htH (v : CircuitVals)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
    (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    canonicalQuery v (.htH l tr h idx) =
      wireH l.val tr.val idx.val h.val
        (labelNode v (.inr (htTreeLabel l tr h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ]; omega))))
        (labelNode v (.inr (htTreeLabel l tr h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
          (by have := idx.isLt; have := h.isLt; rw [show htHeight l.val - h.val = (htHeight l.val - 1 - h.val) + 1 by omega, pow_succ]; omega)))) := sorry

/-! ### 3. BGS Agreement Under `AgreesOnCircuit` -/

theorem bgsR11Seed_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    bgsR11Seed h skSeed pos.val ow.val lf.val = labelNode v (.inl (.bgs11 pos ow lf)) := sorry

theorem bgsGuardVal_r11_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    ∀ k (hk : k ≤ capL 2),
      bgsGuardVal h pos.val 11 ow.val 2 lf.val 0 k (labelNode v (.inl (.bgs11 pos ow lf))) =
        labelNode v (bgsLeafLabel11 pos ow lf k hk) := sorry

theorem bgsR11Leaf_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (ow : Fin 256) (lf : Fin 4) :
    bgsR11Leaf h skSeed pos.val ow.val lf.val =
      labelNode v (.inr (.bgsLeaf11 pos ow lf ⟨capL 2 - 1, by decide⟩)) := sorry

theorem bgsGuardVal_edge_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) :
    ∀ k (hk : k ≤ bgsRoundCap lay.val d.val),
      bgsGuardVal h pos.val lay.val ow.val d.val ni.val 0 k
          (labelNode v (bgsEdgeLabel pos lay ow d ni 0 (Nat.zero_le _))) =
        labelNode v (bgsEdgeLabel pos lay ow d ni k hk) := sorry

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
    Site.bgsNode pos lay ow d1 i1 = Site.bgsNode pos lay ow d2 i2 := sorry

private theorem bgsOwnerTreeLabel_congr (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) {k1 k2 : Nat} {hk1 : k1 ≤ bgsRoundL lay.val} {hk2 : k2 ≤ bgsRoundL lay.val}
    {i1 : Fin (2 ^ (bgsRoundL lay.val - k1))} {i2 : Fin (2 ^ (bgsRoundL lay.val - k2))}
    (hk : k1 = k2) (hi : i1.val = i2.val) :
    bgsOwnerTreeLabel pos lay ow k1 hk1 i1 = bgsOwnerTreeLabel pos lay ow k2 hk2 i2 := sorry

private theorem bgsOwnerRootSite_congr (pos : Fin (2 ^ H_TOTAL)) {l1 l2 : Fin BGS_ROUNDS}
    {o1 : Fin (bgsNumOwners l1.val)} {o2 : Fin (bgsNumOwners l2.val)}
    (hl : l1.val = l2.val) (ho : o1.val = o2.val) :
    bgsOwnerRootSite pos l1 o1 = bgsOwnerRootSite pos l2 o2 := sorry

theorem bgsEdgeLabel_zero_eq_ownerTreeLabel (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (d : Fin (bgsRoundL lay.val)) (ni : Fin (2 ^ (d.val + 1))) :
    bgsEdgeLabel pos lay ow d ni 0 (Nat.zero_le _) =
      bgsOwnerTreeLabel pos lay ow (bgsRoundL lay.val - 1 - d.val) (by omega)
        ⟨ni.val, lt_of_lt_of_eq ni.isLt (by congr 1; omega)⟩ := sorry

theorem bgsOwnerLayer_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (leaves : List Node)
    (hlen : leaves.length = 2 ^ bgsRoundL lay.val)
    (hlvs : ∀ idx : Fin (2 ^ bgsRoundL lay.val),
      leaves.getD idx.val 0 = labelNode v (bgsOwnerTreeLabel pos lay ow 0 (Nat.zero_le _) idx)) :
    ∀ k (hk : k ≤ bgsRoundL lay.val) (idx : Fin (2 ^ (bgsRoundL lay.val - k))),
      (bgsOwnerLayer h pos.val lay.val ow.val (bgsRoundL lay.val) leaves k).getD idx.val 0 =
        labelNode v (bgsOwnerTreeLabel pos lay ow k hk idx) := sorry

theorem bgsRoundRoots_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) :
    ∀ s (hs : s ≤ 11) (ow : Fin (bgsNumOwners (11 - s))),
      (bgsRoundRoots h skSeed pos.val s).getD ow.val 0 =
        labelNode v (.inr (bgsOwnerRootSite pos ⟨11 - s, by unfold BGS_ROUNDS; omega⟩ ow)) := sorry

theorem bgsRoundLeavesOf_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (lay : Fin BGS_ROUNDS)
    (ow : Fin (bgsNumOwners lay.val)) (idx : Fin (2 ^ bgsRoundL lay.val)) :
    (bgsRoundLeavesOf h skSeed pos.val lay.val ow.val).getD idx.val 0 =
      labelNode v (bgsOwnerTreeLabel pos lay ow 0 (Nat.zero_le _) idx) := sorry

theorem bgsTopLevel_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) :
    ∀ k (hk : k ≤ 3) (idx : Nat) (hi : idx < 2 ^ (BGS_U_LOG - k)),
      (bgsTopLevel h skSeed pos.val k).getD idx 0 =
        labelNode v (.inr (bgsMerkleSite pos k idx hk hi)) := sorry

/-- Ordinary coordinates; used for the BGS pair below layer zero. -/
def ordinaryMsgPair (v : CircuitVals) (w : WotsLeaf) : Node × Node :=
  (labelNode v (.inr (honestMsgChild w 0)), labelNode v (.inr (honestMsgChild w 1)))

theorem selMsgPairZ_zero (v : CircuitVals) (f : (k : TreeKey) → PadRecord k) (pos : Fin (2^H_TOTAL)) :
    selMsgPairZ v f (wotsLeafOfPos 0 pos) = ordinaryMsgPair v (wotsLeafOfPos 0 pos) := sorry

theorem bgsTopPair_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) :
    bgsTopPair h skSeed pos.val = ordinaryMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ pos) := sorry

/-! ### 4. HT Agreement Under `AgreesOnCircuit` -/

theorem htSeedVal_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    htSeedVal h skSeed l.val tr.val lf.val ci.val = labelNode v (.inl (.ht l tr lf ci)) := sorry

theorem htChainVal_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ k (hk : k ≤ htW l.val - 1),
      htChainVal h l.val tr.val lf.val ci.val 0 k (labelNode v (.inl (.ht l tr lf ci))) =
        labelNode v (htChainLabel l tr lf ci k hk) := sorry

theorem htLeafEnd_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    htLeafEnd h skSeed l.val tr.val lf.val ci.val =
      labelNode v (htChainLabel l tr lf ci (htW l.val - 1) le_rfl) := sorry

theorem htLeafMid_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (w : WotsDigits) :
    htLeafMid h skSeed l.val tr.val lf.val ci.val w =
      labelNode v (htChainLabel l tr lf ci ((htW l.val - 1) - wotsNat w ci.val) (Nat.sub_le _ _)) := sorry

theorem htTreeNode_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) :
    ∀ k (hk : k < htHeight l.val) (idx : Nat) (hi : idx < 2 ^ (htHeight l.val - k)),
      htTreeNode h skSeed l.val tr.val k idx =
        labelNode v (.inr (htTreeLabel l tr k idx hk.le hi)) := sorry


abbrev PadRecords := (k : TreeKey) → PadRecord k

def keyAt (gd : GoodDigest) (l : Fin D_LAYERS) : TreeKey :=
  ⟨l, (wotsLeafOfPos l (htPosToFin gd.htPos)).tree⟩

def topTreeKey : TreeKey := ⟨3,0⟩

def topSpine (f : PadRecords) : Option (PadSpine 3) :=
  match (f topTreeKey).outcome with
  | .found w => some w
  | .exhausted => none

/-- The same forest as Scheme.PadGood, indexed by returned-position candidates,
not by dense ranks, not by the trees a particular signing run happened to use. -/
def PadGood (f : PadRecords) : Prop :=
  ∀ gd : GoodDigest, ∀ l : Fin D_LAYERS, padEnabled l.val = true →
    ∃ w, (f (keyAt gd l)).outcome = .found w

private theorem top_reachable : ∃ p : HTPos, htTree 3 (htPosToNat p) = 0 := sorry

theorem PadGood.top_found {f : PadRecords} (hg : PadGood f) :
    ∃ w, (f topTreeKey).outcome = .found w := sorry

private theorem padBase_lt_height (l : Nat) : padBase l < htHeight l := sorry

/-- Every coordinate read by ofNodes lies below the full root. Out-of-range
defaults of the two getters are immaterial. -/
private theorem padInputs_congr (l : Nat) {a b : Nat → Nat → Node}
    (he : ∀ k j, k < htHeight l → j < 2^(htHeight l-k) → a k j = b k j) :
    PadInputs.ofNodes l a = PadInputs.ofNodes l b := sorry

theorem ordinaryPadInputs_agree {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (k : TreeKey)
    (hr : ∃ p : HTPos, htTree k.1.val (htPosToNat p) = k.2.val) (he : padEnabled k.1.val = true) :
    ordinaryPadInputs h seed k.1.val k.2.val = (f k).inputs := sorry

attribute [local irreducible] htTreeNode searchPadM padNonzeroM

theorem padOutcome_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (k : TreeKey)
    (hr : ∃ p : HTPos, htTree k.1.val (htPosToNat p) = k.2.val) (he : padEnabled k.1.val = true) :
    padOutcome h seed k.1.val k.2.val = (f k).outcome := sorry

theorem padGood_iff {h : Hash} {sk : SecretKey} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h (skSeedOf sk) v f) : Scheme.PadGood h sk ↔ PadGood f := sorry

/-- No success hypothesis: both total views take trial zero on exhaustion. -/
theorem frozenNode_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (b : TreeKey)
    (hr : ∃ p : HTPos, htTree b.1.val (htPosToNat p) = b.2.val)
    (k j : Nat) (hk : k < htHeight b.1.val) (hj : j < 2^(htHeight b.1.val-k)) :
    frozenNode h seed b.1.val b.2.val k j =
      openingLabel v f (.inr (htTreeLabel b.1 b.2 k j hk.le hj)) := sorry

private theorem top_level_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (k j : Nat) (hk : k ≤ 8) (hj : j < 2^(9-k)) :
    ((canonL3Heap h seed).level k).getD j 0 =
      openingLabel v f (.inr (htTreeLabel 3 0 k j (by change k ≤ 9; omega) hj)) := sorry

private theorem top_outcome_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) : padOutcome h seed 3 0 = (f topTreeKey).outcome := sorry

theorem htRoot3Raw_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) {w : PadSpine 3} (hw : (f topTreeKey).outcome = .found w) :
    htRoot3Raw h seed = v.av topRootSite := sorry

theorem eval_keygenIdeal_honest {h : Hash} {sk : SecretKey} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h (skSeedOf sk) v f) :
    evalWithAnswerFn h (keygenIdeal sk) =
      match (f topTreeKey).outcome with
      | .exhausted => none
      | .found _ => some (pkRootOf (v.av topRootSite)) := sorry

/-- The opposite *whole* half. The salt carry is its residue modulo HMSG_T_MSG. -/
noncomputable def oppositeTop (v : CircuitVals) (f : PadRecords) (lf : Nat) : Node :=
  if lf / 256 = 0 then openingLabel v f (.inr l3Top1Site) else openingLabel v f (.inr l3Top0Site)

theorem canonL3Heap_topSib_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (lf3 : Nat) :
    (canonL3Heap h seed).topSib lf3 = oppositeTop v f lf3 := sorry

theorem oppositeTop_carry (v : CircuitVals) (f : PadRecords) (lf : Nat) :
    (authTopStrip (oppositeTop v f lf)).2 = l3CarryWith v (topSpine f) lf := sorry

theorem l3CarryFn_canonL3Heap {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) :
    (fun lf => (authTopStrip ((canonL3Heap h seed).topSib lf)).2) = l3CarryWith v (topSpine f) := sorry

theorem htCanonAuth0_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) :
    htCanonAuth0 h skSeed l.val (htTree l.val pos.val) (htLeaf l.val pos.val) =
      labelNode v (.inr (auth0Site (wotsLeafOfPos l pos))) := sorry

theorem htCanonCur_agrees {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {f : PadRecords} (ag : AgreesOnSearchZ h skSeed v f) (l : Fin D_LAYERS) (gd : GoodDigest) :
    htCanonCur h skSeed gd l.val = selMsgPairZ v f (wotsLeafOfPos l (htPosToFin gd.htPos)) := sorry

/-! ### 5. Honest WOTS Search, `TrialRejected`, and `canonicalParsedSig` -/

/-- Signer's `H_wots` counter search at WOTS leaf `w` on its honest merged input pair. -/
noncomputable def honestWotsSearch (h : Hash) (v : CircuitVals) (f : PadRecords) (w : WotsLeaf) : Option (Nat × WotsDigits) :=
  evalWithAnswerFn h (searchLoop
    (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (selMsgPairZ v f w).1 (selMsgPairZ v f w).2)
    (decodeHWotsTarget w.l.val (auth0CarryOf v w))
    (htMaxCtr w.l.val) 0)

/-- Trial `i` is rejected under `(h, v)`: `H_msg` fails to decode or some HT layer WOTS search fails. -/
def TrialRejected (h : Hash) (v : CircuitVals) (f : PadRecords) (r0 : RVal) (msg : Message) (i : Nat) : Prop :=
  ∀ gd, decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt r0 i) msg)) = some gd →
    ∃ l : Fin D_LAYERS, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = none

noncomputable def canonicalAuthTopRem (v : CircuitVals) (f : PadRecords) (gd : GoodDigest) : Nat :=
  (authTopStrip (oppositeTop v f gd.lf3.val)).1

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

noncomputable def canonicalHtMidAuth (v : CircuitVals) (f : PadRecords) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) : List Node :=
  let wl := wotsLeafOfPos l pos
  (List.finRange (htMidAuthLen l.val)).map fun j =>
    openingLabel v f (.inr (htTreeLabel l wl.tree (j.val + 1)
      (siblingIdx (wl.leaf.val / 2 ^ (j.val + 1)))
      (by
        unfold htMidAuthLen at j
        have hcases : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
        rcases hcases with h | h | h | h <;> (have := j.isLt; simp [h, htHeight] at this ⊢; omega))
      (htMidSib_lt l.isLt wl.leaf.isLt j.isLt)))

/-- Canonical `ParsedSig` produced by honest signing under planted values `v`. -/
noncomputable def canonicalParsedSigZ (v : CircuitVals) (f : PadRecords) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits)
    (r : RVal) (ctrs : Fin D_LAYERS → Nat) : ParsedSig :=
  let pos := htPosToFin gd.htPos
  let l0 : Fin D_LAYERS := ⟨0, by decide⟩
  let l1 : Fin D_LAYERS := ⟨1, by decide⟩
  let l2 : Fin D_LAYERS := ⟨2, by decide⟩
  let l3 : Fin D_LAYERS := ⟨3, by decide⟩
  mkParsedSig r
    [ctrs l0, ctrs l1, ctrs l2, ctrs l3]
    (canonicalAuthTopRem v f gd)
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
      canonicalHtMidAuth v f pos l0 ++
      canonicalHtMidAuth v f pos l1 ++
      canonicalHtMidAuth v f pos l2 ++
      canonicalHtMidAuth v f pos l3)

noncomputable abbrev canonicalParsedSig := canonicalParsedSigZ

/-! ### 6. Honest Evaluation of `bgsSignFtsM`, `signHtLayerM`, `signAttemptM`, `signIdeal` -/

theorem eval_bgsSignFtsM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsSignFtsM skSeed gd) =
      (ordinaryMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ (htPosToFin gd.htPos)),
       canonicalBgsStep1 v gd,
       canonicalBgsEdges v gd,
       canonicalBgsMerkle v gd) := sorry


private theorem frozenAuth_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (gd : GoodDigest) (l : Fin D_LAYERS) :
    ((List.range (htMidAuthLen l.val)).map (fun j =>
        frozenNode h seed l.val (htTree l.val gd.posNat) (j+1)
          ((gd.htLeafAt l.val / 2^(j+1)) ^^^ 1))) =
      canonicalHtMidAuth v f (htPosToFin gd.htPos) l := sorry

private theorem chains_agree {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    (ag : AgreesOnCircuit h seed v) (gd : GoodDigest) (l : Fin D_LAYERS) (ds : WotsDigits) :
    ((List.range (htL l.val)).map fun c =>
      htLeafMid h seed l.val (htTree l.val gd.posNat) (gd.htLeafAt l.val) c ds) =
      canonicalHtChainsAll v (htPosToFin gd.htPos) l ds := sorry

noncomputable def honestLayerOut (v : CircuitVals) (f : PadRecords) (gd : GoodDigest) (l : Fin D_LAYERS)
    (ctr : Nat) (ds : WotsDigits) : HtOut :=
  let p := htPosToFin gd.htPos
  let w := wotsLeafOfPos l p
  (ctr, (auth0Strip l.val (labelNode v (.inr (auth0Site w)))).1,
   canonicalHtStep1 v p l ds, canonicalHtRestChains v p l ds, canonicalHtMidAuth v f p l,
   if hl : l.val < 3 then (selMsgPairZ v f (wotsLeafOfPos ⟨l.val+1,by unfold D_LAYERS; omega⟩ p)).1 else 0,
   if hl : l.val < 3 then (selMsgPairZ v f (wotsLeafOfPos ⟨l.val+1,by unfold D_LAYERS; omega⟩ p)).2 else 0)

/-- A subtree capture is indexed by its physical (height,index). Only these
two lists, not any of the candidate search queries, are concatenated. -/
private theorem lookup_joined (a b : Captures) (key : Nat × Nat) :
    (a++b).lookup key = (a.lookup key).orElse (fun _ => b.lookup key) := sorry

private theorem capturedInputs {l : Nat} (en : padEnabled l = true) (ord : Nat → Nat → Node)
    (c0 c1 : Captures)
    (rows : ∀ (side : Fin 2) (k j : Nat), (if side.val = 0 then c0 else c1).lookup (k,j) =
      if padEnabled l = true ∧ padBase l ≤ k ∧ k < htHeight l ∧ k ≤ htHeight l-1 ∧
          (j = padIndex l k ∨ j = padIndex l k-1) ∧ j / 2^(htHeight l-1-k) = side.val
      then some (ord k j) else none) :
    PadInputs.ofNodes l (fun k j => ((c0++c1).lookup (k,j)).getD 0) = PadInputs.ofNodes l ord := sorry

/-- For either orientation the travelling half is precisely the last sibling
in the full bottom-up authentication list. This is pure index arithmetic. -/
private theorem fullAuth_eq {H lf : Nat} (hh : 0 < H) (live : lf < 2^H) (nd : Nat → Nat → Node) :
    ((List.range (H-1)).map (fun k => nd k ((lf / 2^k) ^^^ 1))) ++
      [if lf < 2^(H-1) then nd (H-1) 1 else nd (H-1) 0] =
    (List.range H).map (fun k => nd k ((lf / 2^k) ^^^ 1)) := sorry

private theorem drop_first_range {H : Nat} (hh : 0 < H) (nd : Nat → Node) :
    ((List.range H).map nd).drop 1 = (List.range (H-1)).map (fun j => nd (j+1)) := sorry

private theorem frozen_upper_left {h : Hash} {seed : BitVec 128} {l tree : Nat} (en : padEnabled l = true)
    {w : PadSpine l} (win : padOutcome h seed l tree = .found w) :
    htTreeNode h seed l tree (htHeight l-1) 0 = frozenNode h seed l tree (htHeight l-1) 0 := sorry

private theorem frozen_auth_map {h : Hash} {seed : BitVec 128} {l tree : Nat} (en : padEnabled l = true)
    {w : PadSpine l} (win : padOutcome h seed l tree = .found w) (lf : Nat) :
    (((List.range (htHeight l)).map fun k => htTreeNode h seed l tree k ((lf / 2^k) ^^^ 1)).mapIdx
      (fun k x => w.lookup k ((lf / 2^k) ^^^ 1) x)) =
      (List.range (htHeight l)).map fun k => frozenNode h seed l tree k ((lf / 2^k) ^^^ 1) := sorry

private theorem htTreeLabel_congr {l : Fin D_LAYERS} {t1 t2 : Fin (2 ^ htTreeBits l.val)}
    {a b : Nat} (ha' : a ≤ htHeight l.val) (hb' : b ≤ htHeight l.val)
    {ia ib : Nat} (hia : ia < 2 ^ (htHeight l.val - a)) (hib : ib < 2 ^ (htHeight l.val - b))
    (ht : t1 = t2) (hlv : a = b) (hi : ia = ib) :
    htTreeLabel l t1 a ia ha' hia = htTreeLabel l t2 b ib hb' hib := sorry

private theorem canonL3Heap_authMid_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (gd : GoodDigest) (l : Fin D_LAYERS) (hl : l.val = 3) :
    (canonL3Heap h seed).authMid (gd.htLeafAt l.val) = canonicalHtMidAuth v f (htPosToFin gd.htPos) l := sorry

private theorem htMidAuth_lt3_agrees {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (gd : GoodDigest) (l : Fin D_LAYERS) (hl : l.val < 3) :
    (((List.range (htHeight l.val-1)).map fun k => frozenNode h seed l.val (htTree l.val gd.posNat)
          k ((gd.htLeafAt l.val / 2^k) ^^^ 1)) ++
      [if gd.htLeafAt l.val < 2^(htHeight l.val-1) then
         frozenNode h seed l.val (htTree l.val gd.posNat) (htHeight l.val-1) 1
       else frozenNode h seed l.val (htTree l.val gd.posNat) (htHeight l.val-1) 0]).drop 1 =
      canonicalHtMidAuth v f (htPosToFin gd.htPos) l := sorry

attribute [local irreducible] evalWithAnswerFn searchLoop htSubtreeM htSubtreeCapM htLeafM htLeafSkipM

private theorem eval_signHtLayerWith_spec {α : Type} (h : Hash) (seed : BitVec 128)
    (gd : GoodDigest) (l : Fin D_LAYERS) (x y : Node) (miss : α) (hit fail : HtOut → α)
    (good : padEnabled l.val = true →
      ∃ w, padOutcome h seed l.val (htTree l.val gd.posNat) = .found w) :
    let tr := htTree l.val gd.posNat
    let lf := gd.htLeafAt l.val
    let a0 := htCanonAuth0 h seed l.val tr lf
    evalWithAnswerFn h (signHtLayerWith miss hit fail seed (canonL3Heap h seed) gd l.val x y) =
      match evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val tr lf c x y)
          (decodeHWotsTarget l.val (auth0Strip l.val a0).2) (htMaxCtr l.val) 0) with
      | none => miss
      | some (ctr,ds) =>
        let ch := (List.range (htL l.val)).map (fun i => htLeafMid h seed l.val tr lf i ds)
        let auth := (List.range (if l.val < 3 then htHeight l.val - 1 else 7)).map
          (fun i => frozenNode h seed l.val tr (i+1) ((lf / 2^(i+1)) ^^^ 1))
        hit (ctr,(auth0Strip l.val a0).1,(splitStep1Chain l.val ds ch).1,
          (splitStep1Chain l.val ds ch).2,auth,
          if l.val < 3 then frozenNode h seed l.val tr (htHeight l.val-1) 0 else 0,
          if l.val < 3 then frozenNode h seed l.val tr (htHeight l.val-1) 1 else 0) := sorry

/-- The strict and total continuations read the same captured halves, stopped
scan and ordered WOTS inputs. Transport those fields to circuit coordinates. -/
theorem eval_signHtLayerWith_honest {α : Type} {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    {f : PadRecords} (ag : AgreesOnSearchZ h seed v f) (hg : PadGood f)
    (gd : GoodDigest) (l : Fin D_LAYERS) (miss : α) (hit fail : HtOut → α) :
    let wl := wotsLeafOfPos l (htPosToFin gd.htPos)
    evalWithAnswerFn h (signHtLayerWith miss hit fail seed (canonL3Heap h seed) gd l.val
      (selMsgPairZ v f wl).1 (selMsgPairZ v f wl).2) =
      match honestWotsSearch h v f wl with
      | none => miss
      | some (ctr,ds) => hit (honestLayerOut v f gd l ctr ds) := sorry

theorem eval_signHtLayerM_honest {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (hg : PadGood f) (gd : GoodDigest) (l : Fin D_LAYERS) :
    let wl := wotsLeafOfPos l (htPosToFin gd.htPos)
    evalWithAnswerFn h (signHtLayerM seed (canonL3Heap h seed) gd l.val
        (selMsgPairZ v f wl).1 (selMsgPairZ v f wl).2) =
      match honestWotsSearch h v f wl with
      | none => .found none
      | some (ctr,ds) => .found (some (honestLayerOut v f gd l ctr ds)) := sorry

attribute [local irreducible] bgsSignFtsM signHtLayerM signHtLayerWith encodeCompactSig
  selMsgPairZ honestWotsSearch canonicalBgsStep1 canonicalBgsEdges canonicalBgsMerkle
  canonicalHtStep1 canonicalHtRestChains canonicalHtMidAuth

/-- A pure four-leaf decision, also used to relate the strict and total
attempts on good keys. The record enters the bytes only after four hits. -/
noncomputable def attemptFields (v : CircuitVals) (f : PadRecords) (gd : GoodDigest) (r : RVal)
    (ws : Fin D_LAYERS → Option (Nat × WotsDigits)) : Sum Nat CompactSig :=
  match ws 0 with
  | none => .inl 0
  | some (c0,d0) => match ws 1 with
    | none => .inl 1
    | some (c1,d1) => match ws 2 with
      | none => .inl 2
      | some (c2,d2) => match ws 3 with
        | none => .inl 3
        | some (c3,d3) => .inr (encodeCompactSig (canonicalParsedSigZ v f gd
            ![d0,d1,d2,d3] r ![c0,c1,c2,c3]))

private noncomputable def wordsAt (h : Hash) (v : CircuitVals) (f : PadRecords) (gd : GoodDigest)
    (l : Fin D_LAYERS) := honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos))

/-- The very same words are consumed by the strict and total continuations. -/
private theorem eval_attempts {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (hg : PadGood f) (r : RVal) (gd : GoodDigest) :
    let decision := attemptFields v f gd r (wordsAt h v f gd)
    evalWithAnswerFn h (signAttemptM seed (canonL3Heap h seed) r gd) = .found decision ∧
    evalWithAnswerFn h (signAttemptTotalM seed (canonL3Heap h seed) r gd) = decision := sorry

private theorem attemptFields_inr {v f gd r ws sig}
    (hs : attemptFields v f gd r ws = .inr sig) :
    ∃ (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      (∀ l, ws l = some (ctrs l, cws l)) ∧ sig = encodeCompactSig (canonicalParsedSigZ v f gd cws r ctrs) := sorry

private theorem attemptFields_inl {v f gd r ws fl}
    (hs : attemptFields v f gd r ws = .inl fl) : ∃ l, ws l = none := sorry

theorem eval_signAttemptM_honest_inr {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (hg : PadGood f) (r : RVal) (gd : GoodDigest) {sig : CompactSig}
    (ha : evalWithAnswerFn h (signAttemptM seed (canonL3Heap h seed) r gd) = .found (Sum.inr sig)) :
    ∃ (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      (∀ l, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l,cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSigZ v f gd cws r ctrs) := sorry

theorem eval_signAttemptM_honest_inl {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (hg : PadGood f) (r : RVal) (gd : GoodDigest) {fl : Nat}
    (ha : evalWithAnswerFn h (signAttemptM seed (canonL3Heap h seed) r gd) = .found (Sum.inl fl)) :
    ∃ l, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = none := sorry

theorem eval_signAttemptTotalM_honest_inr {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (hg : PadGood f) (r : RVal) (gd : GoodDigest) {sig : CompactSig}
    (ha : evalWithAnswerFn h (signAttemptTotalM seed (canonL3Heap h seed) r gd) = Sum.inr sig) :
    ∃ (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      (∀ l, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l,cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSigZ v f gd cws r ctrs) := sorry

theorem eval_signAttemptTotalM_honest_inl {h : Hash} {seed : BitVec 128} {v : CircuitVals} {f : PadRecords}
    (ag : AgreesOnSearchZ h seed v f) (hg : PadGood f) (r : RVal) (gd : GoodDigest) {fl : Nat}
    (ha : evalWithAnswerFn h (signAttemptTotalM seed (canonL3Heap h seed) r gd) = Sum.inl fl) :
    ∃ l, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = none := sorry

theorem eval_signTryLoopPlain_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {f : PadRecords} (ag : AgreesOnSearchZ h skSeed v f) (hg : PadGood f) (r0 : RVal) (msg : Message) :
    ∀ fuel i sig,
      evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel i) = some sig →
      ∃ (j : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
        i ≤ j ∧ j < i + fuel ∧ (∀ k, i ≤ k → k < j → TrialRejected h v f r0 msg k) ∧
        decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        (∀ l : Fin D_LAYERS, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
        sig = encodeCompactSig (canonicalParsedSigZ v f gd cws (rAt r0 j) ctrs) := sorry

theorem signTryLoopPlain_isSome_of_accept {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {f : PadRecords} (ag : AgreesOnSearchZ h skSeed v f) (hg : PadGood f) (r0 : RVal) (msg : Message) {j : Nat} {gd : GoodDigest}
    (hdj : decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt r0 j) msg)) = some gd)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos))).isSome) :
    ∀ fuel i0, i0 ≤ j → j < i0 + fuel → (∀ k, i0 ≤ k → k < j → TrialRejected h v f r0 msg k) →
      (evalWithAnswerFn h (signTryLoopPlain skSeed msg (canonL3Heap h skSeed) r0 fuel i0)).isSome := sorry

theorem eval_signIdealPlain_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : CompactSig}
    {f : PadRecords} (ag : AgreesOnSearchZ h (skSeedOf sk) v f) (hg : PadGood f)
    (hsg : evalWithAnswerFn h (signIdealPlain sk msg) = some sig) :
    let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
    ∃ (i : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      i < M_FTS ∧ (∀ k < i, TrialRejected h v f r0 msg k) ∧
      decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSigZ v f gd cws (rAt r0 i) ctrs) := sorry

theorem eval_signIdeal_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : CompactSig}
    {f : PadRecords} (ag : AgreesOnSearchZ h (skSeedOf sk) v f) (hg : PadGood f)
    (hsg : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
    ∃ (i : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      i < M_FTS ∧ (∀ k < i, TrialRejected h v f r0 msg k) ∧
      decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos)) = some (ctrs l, cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSigZ v f gd cws (rAt r0 i) ctrs) := sorry

theorem signIdealPlain_isSome_of_accept {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {f : PadRecords} (ag : AgreesOnSearchZ h (skSeedOf sk) v f) (hg : PadGood f) {j : Nat} {gd : GoodDigest}
    (hj : j < M_FTS)
    (hdj : decodeHMsgTarget (l3CarryWith v (topSpine f)) (h (wireHMsg (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) j) msg)) = some gd)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v f (wotsLeafOfPos l (htPosToFin gd.htPos))).isSome)
    (hrej : ∀ k < j, TrialRejected h v f (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg k) :
    (evalWithAnswerFn h (signIdealPlain sk msg)).isSome := sorry

end ShrincsGolfCandidate.M167_2832.SecHonest
