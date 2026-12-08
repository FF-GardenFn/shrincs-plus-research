import ShrincsGolfCandidate.M167_2832.SchemeCorrect
import ShrincsGolfCandidate.M167_2832.OccOwner

/-!
# `M167_2832` Circuit DAG, Site Reductions, and Planted Assignment (`SecCircuit.lean`)

Bit-exact circuit address space (`WotsLeaf`, `Seed`, `Site`, `Label`), DAG `parents`,
strict topological `labelDepth`, per-site label reduction `siteRed`, canonical `siteQuery`,
planted values (`CircuitVals`), `matchesSite`, and finiteness of `WotsLeaf`, `Seed`, `Site`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecCircuit

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccOwner

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Basic Parameter Bounds & Bit-Layout Arithmetic -/

/-- WOTS+C search vector length (`2^22`, strictly above max `htMaxCtr 3 = 2,721,772`). -/
def M_WOTS : Nat := 2 ^ 22

def htSearchCap (mWots l : Nat) : Nat := min mWots (htMaxCtr l)

theorem htSearchCap_le (mWots l : Nat) : htSearchCap mWots l ≤ mWots := sorry

theorem htSearchCap_M_WOTS {l : Nat} (hl : l < D_LAYERS) : htSearchCap M_WOTS l = htMaxCtr l := sorry

theorem M_WOTS_le_pow24 : M_WOTS ≤ 2 ^ 24 := sorry

/-- Number of owners in BGS round `ri` (`16` at round `0`, `256` at rounds `1..11`). -/
def bgsNumOwners (ri : Nat) : Nat := if ri = 0 then 16 else 256

theorem bgsNumOwners_le_256 (ri : Nat) : bgsNumOwners ri ≤ 256 := sorry

theorem bgsRoundL_pos (ri : Nat) : 0 < bgsRoundL ri := sorry

theorem bgsRoundL_le_4 (ri : Nat) : bgsRoundL ri ≤ 4 := sorry

theorem bgsRoundCap_pos {ri d : Nat} (hd : d < bgsRoundL ri) : 0 < bgsRoundCap ri d := sorry

theorem bgsRoundCap_le_16 {ri d : Nat} (hd : d < bgsRoundL ri) : bgsRoundCap ri d ≤ 16 := sorry

theorem htHeight_pos (l : Nat) : 0 < htHeight l := sorry

theorem htHeight_le_ten (l : Nat) : htHeight l ≤ 10 := sorry

theorem htL_pos (l : Nat) : 0 < htL l := sorry

theorem one_lt_htL (l : Nat) : 1 < htL l := sorry

theorem htL_le_22 (l : Nat) : htL l ≤ 22 := sorry

theorem htW_sub_one_le_53 (l : Nat) : htW l - 1 ≤ 53 := sorry

theorem htTreeBits_le_28 (l : Nat) : htTreeBits l ≤ 28 := sorry

def htLeafArity (l leaf : Nat) : Nat := if leaf < htN l then htL l else 2

theorem htLeafArity_le_htL (l leaf : Nat) : htLeafArity l leaf ≤ htL l := sorry

theorem htBitOffset_add_height_add_treeBits {l : Nat} (hl : l < D_LAYERS) :
    htBitOffset l + htHeight l + htTreeBits l = H_TOTAL := sorry

theorem htBitOffset_succ {l : Nat} (hl : l < 3) :
    htBitOffset (l + 1) = htBitOffset l + htHeight l := sorry

theorem htTreeBits_eq_add {l : Nat} (hl : l < 3) :
    htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := sorry

theorem htTree_lt_pow {l : Nat} (hl : l < D_LAYERS) {pos : Nat} (hpos : pos < 2 ^ H_TOTAL) :
    htTree l pos < 2 ^ htTreeBits l := sorry

theorem htLeaf_lt_pow (l pos : Nat) : htLeaf l pos < 2 ^ htHeight l := sorry

theorem htTree_zero_mul_add_leaf (pos : Nat) :
    htTree 0 pos * 2 ^ htHeight 0 + htLeaf 0 pos = pos := sorry

theorem htTree_succ_mul_add_leaf {l : Nat} (hl : l < 3) (pos : Nat) :
    htTree (l + 1) pos * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos = htTree l pos := sorry

/-- Bit-0 sibling index `i ^^^ 1`. -/
def siblingIdx (i : Nat) : Nat := i ^^^ 1

theorem siblingIdx_eq_ite (i : Nat) :
    siblingIdx i = if i % 2 = 0 then i + 1 else i - 1 := sorry

theorem siblingIdx_lt_pow {h i : Nat} (hh : 0 < h) (hi : i < 2 ^ h) :
    siblingIdx i < 2 ^ h := sorry

theorem siblingIdx_div_two (i : Nat) : siblingIdx i / 2 = i / 2 := sorry

theorem siblingIdx_invol (i : Nat) : siblingIdx (siblingIdx i) = i := sorry

theorem siblingIdx_ne (i : Nat) : siblingIdx i ≠ i := sorry

/-! ### 2. Circuit Address Types (`WotsLeaf`, `Seed`, `Site`, `Label`) -/

structure WotsLeaf where
  l    : Fin D_LAYERS
  tree : Fin (2 ^ htTreeBits l.val)
  leaf : Fin (2 ^ htHeight l.val)
  deriving DecidableEq

def wotsLeafOfPos (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) : WotsLeaf :=
  ⟨l, ⟨htTree l.val pos.val, htTree_lt_pow l.isLt pos.isLt⟩,
      ⟨htLeaf l.val pos.val, htLeaf_lt_pow l.val pos.val⟩⟩

def htPosToFin (p : HTPos) : Fin (2 ^ H_TOTAL) :=
  ⟨htPosToNat p, htPosToNat_lt p⟩

theorem htPosToFin_inj {p q : HTPos} (h : htPosToFin p = htPosToFin q) : p = q := sorry

inductive Seed where
  | bgs11 (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (leaf : Fin 4)
  | ht (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
       (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
  deriving DecidableEq

inductive Site where
  | bgsLeaf11 (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (leaf : Fin 4) (step : Fin (capL 2))
  | bgsLeafGL (pos : Fin (2 ^ H_TOTAL)) (layer : Fin 11)
      (owner : Fin (bgsNumOwners layer.val)) (leaf : Fin 16)
  | bgsEdge (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
      (owner : Fin (bgsNumOwners layer.val)) (depth : Fin (bgsRoundL layer.val))
      (nodeIdx : Fin (2 ^ (depth.val + 1))) (step : Fin (bgsRoundCap layer.val depth.val))
  | bgsNode (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
      (owner : Fin (bgsNumOwners layer.val)) (depth : Fin (bgsRoundL layer.val))
      (idx : Fin (2 ^ depth.val))
  | bgsMerkle (pos : Fin (2 ^ H_TOTAL)) (h : Fin (BGS_U_LOG - 1))
      (idx : Fin (2 ^ (BGS_U_LOG - 1 - h.val)))
  | htF (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1))
  | htLeaf (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val))
  | htH (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val)))
  deriving DecidableEq

abbrev Label := Seed ⊕ Site

/-! ### 3. Canonical Site Constructors & DAG `parents` -/

def bgsOwnerRootSite (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
    (owner : Fin (bgsNumOwners layer.val)) : Site :=
  .bgsNode pos layer owner ⟨0, bgsRoundL_pos layer.val⟩ ⟨0, by simp⟩

def topRootSite : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨0, by decide⟩

def l3Top0Site : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩

def l3Top1Site : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩

def bgsLeafLabel11 (pos : Fin (2 ^ H_TOTAL)) (owner : Fin 256) (leaf : Fin 4)
    (st : Nat) (hst : st ≤ capL 2) : Label :=
  match st with
  | 0 => .inl (.bgs11 pos owner leaf)
  | k + 1 => .inr (.bgsLeaf11 pos owner leaf ⟨k, by omega⟩)

def bgsEdgeLabel (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_ROUNDS)
    (owner : Fin (bgsNumOwners layer.val)) (depth : Fin (bgsRoundL layer.val))
    (nodeIdx : Fin (2 ^ (depth.val + 1))) (st : Nat) (hst : st ≤ bgsRoundCap layer.val depth.val) : Label :=
  match st with
  | 0 =>
    if hbot : depth.val + 1 = bgsRoundL layer.val then
      if h11 : layer.val = 11 then
        .inr (.bgsLeaf11 pos
          ⟨owner.val, lt_of_lt_of_eq owner.isLt (by simp [bgsNumOwners, h11])⟩
          ⟨nodeIdx.val, lt_of_lt_of_eq nodeIdx.isLt (by
            have : depth.val + 1 = 2 := by rw [hbot]; simp [bgsRoundL, h11]
            rw [this]; decide)⟩
          ⟨capL 2 - 1, by decide⟩)
      else
        .inr (.bgsLeafGL pos ⟨layer.val, by have := layer.isLt; unfold BGS_ROUNDS at this; omega⟩
          owner
          ⟨nodeIdx.val, lt_of_lt_of_eq nodeIdx.isLt (by
            have : depth.val + 1 = 4 := by rw [hbot]; simp [bgsRoundL, h11]
            rw [this]; decide)⟩)
    else
      .inr (.bgsNode pos layer owner ⟨depth.val + 1, by omega⟩ nodeIdx)
  | k + 1 => .inr (.bgsEdge pos layer owner depth nodeIdx ⟨k, by omega⟩)

def htChainLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (st : Nat) (hst : st ≤ htW l.val - 1) : Label :=
  match st with
  | 0 => .inl (.ht l tree leaf ci)
  | k + 1 => .inr (.htF l tree leaf ci ⟨k, by omega⟩)

def bgsMerkleSite (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U_LOG - 1)
    (hi : idx < 2 ^ (BGS_U_LOG - lvl)) : Site :=
  match lvl with
  | 0 => bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨idx, by simpa [bgsNumOwners, BGS_U_LOG] using hi⟩
  | h + 1 =>
    .bgsMerkle pos ⟨h, by omega⟩
      ⟨idx, by rwa [show BGS_U_LOG - 1 - h = BGS_U_LOG - (h + 1) by omega]⟩

def htTreeLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (lvl idx : Nat)
    (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) : Site :=
  match lvl with
  | 0 => .htLeaf l tree ⟨idx, by simpa using hi⟩
  | h + 1 =>
    .htH l tree ⟨h, by omega⟩
      ⟨idx, by rwa [show htHeight l.val - 1 - h = htHeight l.val - (h + 1) by omega]⟩

theorem htTreeLabel_topRootSite :
    htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ 9 0 (by decide) (by decide) = topRootSite := sorry

/-- Merged `H_wots` child `b ∈ Fin 2` signed by WOTS leaf `w`. -/
def honestMsgChild (w : WotsLeaf) (b : Fin 2) : Site :=
  if h0 : w.l.val = 0 then
    .bgsMerkle
      ⟨w.tree.val * 1024 + w.leaf.val, by
        have ht := w.tree.isLt; have hl := w.leaf.isLt
        simp only [h0, htTreeBits, htHeight] at ht hl; unfold H_TOTAL; omega⟩
      ⟨2, by decide⟩
      ⟨b.val, by simpa [BGS_U_LOG] using b.isLt⟩
  else
    let prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    let childIdx := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hprevTr : childIdx < 2 ^ htTreeBits prevL.val := by
      have htb := htTreeBits_eq_add (l := prevL.val) (by dsimp [prevL]; have := w.l.isLt; unfold D_LAYERS at this; omega)
      have hpe : prevL.val + 1 = w.l.val := by dsimp [prevL]; omega
      rw [htb, hpe, pow_add]
      have h1 := w.tree.isLt; have h2 := w.leaf.isLt
      calc w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
          < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left h2 _
        _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
        _ ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := Nat.mul_le_mul_right _ h1
        _ = 2 ^ htHeight w.l.val * 2 ^ htTreeBits w.l.val := Nat.mul_comm _ _
    htTreeLabel prevL ⟨childIdx, hprevTr⟩ (htHeight prevL.val - 1) b.val (Nat.sub_le _ _) (by
      have := htHeight_pos prevL.val
      rw [show htHeight prevL.val - (htHeight prevL.val - 1) = 1 by omega]
      simpa using b.isLt)

theorem honestMsgChild_ne (w : WotsLeaf) : honestMsgChild w 0 ≠ honestMsgChild w 1 := sorry

private theorem two_mul_add_one_lt_pow {a m n : Nat} (ha : a < 2 ^ m) (hmn : n = m + 1) :
    2 * a + 1 < 2 ^ n := sorry

/-- Ordered parent wire labels feeding into circuit site `s`. -/
def parents (s : Site) : List Label :=
  match s with
  | .bgsLeaf11 pos owner leaf step =>
    [bgsLeafLabel11 pos owner leaf step.val (Nat.le_of_lt step.isLt)]
  | .bgsLeafGL pos layer owner leaf =>
    let nextOw : Fin (bgsNumOwners (layer.val + 1)) :=
      ⟨(owner.val % 16) * 16 + leaf.val, by
        have h1 : owner.val % 16 < 16 := Nat.mod_lt _ (by decide)
        have h2 : leaf.val < 16 := leaf.isLt
        simp only [bgsNumOwners, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        omega⟩
    [.inr (bgsOwnerRootSite pos ⟨layer.val + 1, by have := layer.isLt; unfold BGS_ROUNDS; omega⟩ nextOw)]
  | .bgsEdge pos layer owner depth nodeIdx step =>
    [bgsEdgeLabel pos layer owner depth nodeIdx step.val (Nat.le_of_lt step.isLt)]
  | .bgsNode pos layer owner depth idx =>
    let cap1 : Fin (bgsRoundCap layer.val depth.val) :=
      ⟨bgsRoundCap layer.val depth.val - 1, by have := bgsRoundCap_pos depth.isLt; omega⟩
    [.inr (.bgsEdge pos layer owner depth ⟨2 * idx.val,
        Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt rfl)⟩ cap1),
     .inr (.bgsEdge pos layer owner depth ⟨2 * idx.val + 1,
        two_mul_add_one_lt_pow idx.isLt rfl⟩ cap1)]
  | .bgsMerkle pos h idx =>
    [.inr (bgsMerkleSite pos h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]
  | .htF l tree leaf ci step =>
    [htChainLabel l tree leaf ci step.val (Nat.le_of_lt step.isLt)]
  | .htLeaf l tree leaf =>
    if leaf.val < htN l.val then
      (List.finRange (htL l.val)).map fun c => htChainLabel l tree leaf c (htW l.val - 1) le_rfl
    else [.inl (.ht l tree leaf ⟨0, htL_pos l.val⟩), .inl (.ht l tree leaf ⟨1, one_lt_htL l.val⟩)]
  | .htH l tree h idx =>
    [.inr (htTreeLabel l tree h.val (2 * idx.val) (Nat.le_of_lt h.isLt)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (htTreeLabel l tree h.val (2 * idx.val + 1) (Nat.le_of_lt h.isLt)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]

@[simp] theorem parents_length_bgsLeaf11 (pos ow lf st) : (parents (.bgsLeaf11 pos ow lf st)).length = 1 := sorry
@[simp] theorem parents_length_bgsLeafGL (pos lay ow lf) : (parents (.bgsLeafGL pos lay ow lf)).length = 1 := sorry
@[simp] theorem parents_length_bgsEdge (pos lay ow d ni st) : (parents (.bgsEdge pos lay ow d ni st)).length = 1 := sorry
@[simp] theorem parents_length_bgsNode (pos lay ow d idx) : (parents (.bgsNode pos lay ow d idx)).length = 2 := sorry
@[simp] theorem parents_length_bgsMerkle (pos h idx) : (parents (.bgsMerkle pos h idx)).length = 2 := sorry
@[simp] theorem parents_length_htF (l tr lf ci st) : (parents (.htF l tr lf ci st)).length = 1 := sorry
@[simp] theorem parents_length_htH (l tr h idx) : (parents (.htH l tr h idx)).length = 2 := sorry
@[simp] theorem parents_length_htLeaf (l tr lf) : (parents (.htLeaf l tr lf)).length = htLeafArity l.val lf.val := sorry

/-- Strict topological depth on `Label`. -/
def labelDepth : Label → Nat
  | .inl (.bgs11 _ _ _) => 0
  | .inl (.ht _ _ _ _) => 0
  | .inr (.bgsLeaf11 _ _ _ step) => 1 + step.val
  | .inr (.bgsLeafGL _ layer _ _) => (11 - layer.val) * 100
  | .inr (.bgsEdge _ layer _ depth _ step) => (11 - layer.val) * 100 + 22 + (3 - depth.val) * 18 + step.val
  | .inr (.bgsNode _ layer _ depth _) => (11 - layer.val) * 100 + 22 + (3 - depth.val) * 18 + 16
  | .inr (.bgsMerkle _ h _) => 1300 + h.val
  | .inr (.htF _ _ _ _ step) => 1 + step.val
  | .inr (.htLeaf _ _ _) => 60
  | .inr (.htH _ _ h _) => 61 + h.val

private theorem labelDepth_htChainLabel_le (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val))
    (lf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (st : Nat) (hst : st ≤ htW l.val - 1) :
    labelDepth (htChainLabel l tr lf ci st hst) ≤ st := sorry

theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) :
    labelDepth u < labelDepth (.inr s) := sorry

/-! ### 4. Per-Site Reductions, Canonical Queries, and Planted Values -/

def siteRed : Site → BitVec 256 → Node
  | .bgsLeaf11 _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .bgsLeafGL .. => chainNodeOf
  | .bgsEdge .. => chainNodeOf
  | .bgsNode _ layer _ depth _ => if layer.val = 0 ∧ depth.val = 0 then merkleNodeOf else chainNodeOf
  | .bgsMerkle .. => merkleNodeOf
  | .htF _ _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .htLeaf .. => merkleNodeOf
  | .htH .. => merkleNodeOf

theorem siteRed_bgsLeaf11 (pos ow lf step a) :
    siteRed (.bgsLeaf11 pos ow lf step) a = bgsGuardRed 11 2 step.val a := sorry

theorem siteRed_bgsEdge (pos lay ow d ni step a) :
    siteRed (.bgsEdge pos lay ow d ni step) a = bgsGuardRed lay.val d.val step.val a := sorry

theorem siteRed_htF (l tr lf ci step a) :
    siteRed (.htF l tr lf ci step) a = chainRed step.val a := sorry

/-- Canonical wire query of site `s` with parent node list `xs`. -/
def siteQuery (s : Site) (xs : List Node) : Query :=
  match s with
  | .bgsLeaf11 pos owner leaf step => wireBgsGuard pos.val 11 owner.val 2 leaf.val step.val (xs.getD 0 0)
  | .bgsLeafGL pos layer owner leaf => wireBgsLeafGL pos.val layer.val owner.val leaf.val (xs.getD 0 0)
  | .bgsEdge pos layer owner depth nodeIdx step =>
      wireBgsGuard pos.val layer.val owner.val depth.val nodeIdx.val step.val (xs.getD 0 0)
  | .bgsNode pos layer owner depth idx =>
      wireBgsNode pos.val layer.val owner.val depth.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .bgsMerkle pos h idx =>
      wireBgsMerkle pos.val h.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .htF l tree leaf ci step => wireF l.val tree.val leaf.val ci.val step.val (xs.getD 0 0)
  | .htLeaf l tree leaf => wireWotsLeaf l.val tree.val leaf.val xs
  | .htH l tree h idx => wireH l.val tree.val idx.val h.val (xs.getD 0 0) (xs.getD 1 0)

theorem queryTag_siteQuery (s : Site) (xs : List Node) :
    queryTag (siteQuery s xs) = TAG_CIRCUIT := sorry

structure CircuitVals where
  sv : Seed → BitVec 128
  av : Site → BitVec 256

def labelNode (v : CircuitVals) : Label → Node
  | .inl s => seedNode (v.sv s)
  | .inr s => siteRed s (v.av s)

@[simp] theorem labelNode_inl (v : CircuitVals) (s : Seed) : labelNode v (.inl s) = seedNode (v.sv s) := sorry
@[simp] theorem labelNode_inr (v : CircuitVals) (s : Site) : labelNode v (.inr s) = siteRed s (v.av s) := sorry

def canonicalQuery (v : CircuitVals) (s : Site) : Query :=
  siteQuery s ((parents s).map (labelNode v))

/-! ### Physical pad records

The list is a trace, not a list of independent random words. The trial
counter is deliberately absent from the key used by the replay dictionary. -/

abbrev TreeKey := (l : Fin D_LAYERS) × Fin (2 ^ htTreeBits l.val)

structure TriedRow where
  trial : Nat
  childHeight : Nat
  parentIdx : Nat
  left : Node
  right : Node
  raw : BitVec 256
  deriving DecidableEq

structure PadRecord (k : TreeKey) where
  inputs : PadInputs k.1.val
  rows : List TriedRow
  outcome : PadResult (PadSpine k.1.val)

abbrev ForestZ := (k : TreeKey) → PadRecord k

def topKey : TreeKey := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩

def searched (k : TreeKey) : Prop :=
  padEnabled k.1.val = true ∧ ∃ p : HTPos, htTree k.1.val (htPosToNat p) = k.2.val

theorem searched_topKey : searched topKey := sorry

/-- Reachable, enabled *lower* physical headers; the top is handled separately. -/
abbrev TreeKeyZ := {k : TreeKey // searched k ∧ k.1.val < 2}

theorem TreeKeyZ.shape (b : TreeKeyZ) : padJoins b.val.1.val = 4 ∧ padMod b.val.1.val = 256 := sorry

def opened (sd : List GoodDigest) (k : TreeKey) : Prop :=
  k.1.val = 3 ∨ ∃ gd ∈ sd, htTree k.1.val gd.posNat = k.2.val

theorem opened_mono {sd sd' : List GoodDigest} (hh : ∀ gd ∈ sd, gd ∈ sd') {k : TreeKey} :
    opened sd k → opened sd' k := sorry

def TriedRow.key (k : TreeKey) (a : TriedRow) : Query :=
  wireH k.1.val k.2.val a.parentIdx a.childHeight a.left a.right

def replayRows (k : TreeKey) : List TriedRow → Query → Option (BitVec 256)
  | [], _ => none
  | a :: as, q => if q = a.key k then some a.raw else replayRows k as q

def recordReplay {k : TreeKey} (r : PadRecord k) (q : Query) : Option (BitVec 256) :=
  replayRows k r.rows q

def PadRecord.spine? {k : TreeKey} (r : PadRecord k) : Option (PadSpine k.1.val) :=
  match r.outcome with
  | .exhausted => none
  | .found w => some w

def PadRecord.zeroSpine {k : TreeKey} (r : PadRecord k) : PadSpine k.1.val :=
  ⟨0, r.inputs.basePath⟩

def PadRecord.selectedOrZero {k : TreeKey} (r : PadRecord k) : PadSpine k.1.val :=
  r.spine?.getD r.zeroSpine

/-- Total operand on the detached lower-exhaustion branch. The real signer
never returns this opening on exhaustion. At the top there is no PK row. -/
def PadRecord.consume {k : TreeKey} (r : PadRecord k) (h idx : Nat) (ordinary : Node) : Node :=
  match r.outcome with
  | .found w => w.lookup h idx ordinary
  | .exhausted => if k.1.val = 3 then ordinary else r.zeroSpine.lookup h idx ordinary

theorem pad_height (l : Nat) : 0 < padBase l ∧ padBase l + padJoins l + 1 = htHeight l := sorry

theorem padIndex_lt (l h : Nat) : padIndex l h < 2 ^ (htHeight l - h) := sorry

theorem padIndex_step {l h : Nat} (hh : h < htHeight l) :
    padIndex l h = 2 * (padIndex l h / 2) + 1 ∧
    padIndex l h / 2 = padIndex l (h+1) := sorry

abbrev Col (k : TreeKey) := Fin (padJoins k.1.val)

def colSite (k : TreeKey) (j : Col k) : Site :=
  let h := padBase k.1.val + j.val
  have hh : h < htHeight k.1.val := by dsimp [h]; have := pad_height k.1.val; have := j.isLt; omega
  .htH k.1 k.2 ⟨h,hh⟩ ⟨padIndex k.1.val h / 2, by
    rw [(padIndex_step hh).2, show htHeight k.1.val - 1 - h = htHeight k.1.val - (h+1) by omega]
    exact padIndex_lt ..⟩

def joinZ (k : TreeKey) (j : Col k) (s z : Node) : Query :=
  wireH k.1.val k.2.val (padIndex k.1.val (padBase k.1.val+j.val) / 2)
    (padBase k.1.val+j.val) s z

def rootSite (k : TreeKey) : Site :=
  .htH k.1 k.2 ⟨htHeight k.1.val - 1, by have := htHeight_pos k.1.val; omega⟩ ⟨0, Nat.two_pow_pos _⟩

def pathSite (k : TreeKey) (j : Fin (padJoins k.1.val+1)) : Site :=
  htTreeLabel k.1 k.2 (padBase k.1.val + j.val) (padIndex k.1.val (padBase k.1.val+j.val))
    (by have := pad_height k.1.val; have := j.isLt; omega) (padIndex_lt ..)

def siblingSite (k : TreeKey) (j : Col k) : Site :=
  htTreeLabel k.1 k.2 (padBase k.1.val + j.val) (padIndex k.1.val (padBase k.1.val+j.val)-1)
    (by have := pad_height k.1.val; have := j.isLt; omega)
    (lt_of_le_of_lt (Nat.sub_le _ _) (padIndex_lt ..))

def leftHalfSite (k : TreeKey) : Site :=
  htTreeLabel k.1 k.2 (htHeight k.1.val-1) 0 (Nat.sub_le ..) (Nat.two_pow_pos _)

theorem colSite_pathSite (k : TreeKey) (j : Col k) : colSite k j = pathSite k j.succ := sorry

theorem parents_colSite (k : TreeKey) (j : Col k) :
    parents (colSite k j) = [.inr (siblingSite k j), .inr (pathSite k j.castSucc)] := sorry

def inputsOfVals (v : CircuitVals) (k : TreeKey) : PadInputs k.1.val where
  left := labelNode v (.inr (leftHalfSite k))
  basePath j := labelNode v (.inr (pathSite k j))
  sibling j := labelNode v (.inr (siblingSite k j))

abbrev padInputsOfVals (k : TreeKey) (v : CircuitVals) := inputsOfVals v k

theorem basePath_succ (v : CircuitVals) (k : TreeKey) (j : Col k) :
    (inputsOfVals v k).basePath j.succ = merkleNodeOf (v.av (colSite k j)) := sorry

def siteTree? : Site → Option TreeKey
  | .htH l tr _ _ => some ⟨l,tr⟩
  | _ => none

def siteHeight : Site → Nat
  | .htH _ _ h _ => h.val
  | _ => 0

theorem colSite_tree (k : TreeKey) (j : Col k) : siteTree? (colSite k j) = some k := sorry
theorem rootSite_tree (k : TreeKey) : siteTree? (rootSite k) = some k := sorry

theorem colSite_injective (k : TreeKey) : Function.Injective (colSite k) := sorry

theorem colSite_ne_rootSite (k : TreeKey) (j : Col k) : colSite k j ≠ rootSite k := sorry

def SearchSite (s : Site) (k : TreeKey) : Prop :=
  searched k ∧ ∃ j : Col k, s = colSite k j

def ReservedRoot (s : Site) (k : TreeKey) : Prop := searched k ∧ s = rootSite k

noncomputable def openingLabel (v : CircuitVals) (f : ForestZ) : Label → Node := by
  classical
  exact fun u => match u with
    | .inr (.htH l tr h idx) =>
      let k : TreeKey := ⟨l,tr⟩
      if searched k then (f k).consume (h.val+1) idx.val (labelNode v u) else labelNode v u
    | _ => labelNode v u

noncomputable abbrev openingLabelZ := openingLabel

noncomputable def openingQuery (v : CircuitVals) (f : ForestZ) (s : Site) : Query :=
  siteQuery s ((parents s).map (openingLabel v f))

/-- Raw target of a *producer*. In particular no tweak is applied at D.
The winning spine supplies the two operands of the complete recorded key. -/
noncomputable def authRawZ (v : CircuitVals) (f : ForestZ) (s : Site) : BitVec 256 := by
  classical
  exact match s with
    | .htH l tr h idx =>
      let k : TreeKey := ⟨l,tr⟩
      if SearchSite s k then
        match (f k).outcome with
        | .found w =>
          if hj : h.val - padBase l.val < padJoins l.val then
            let j : Col k := ⟨h.val - padBase l.val,hj⟩
            (recordReplay (f k) (joinZ k j ((f k).inputs.sibling j) (w.path j.castSucc))).getD (v.av s)
          else v.av s
        | .exhausted => v.av s
      else v.av s
    | _ => v.av s

def honestMsgPair (v : CircuitVals) (w : WotsLeaf) : Node × Node :=
  (labelNode v (.inr (honestMsgChild w 0)), labelNode v (.inr (honestMsgChild w 1)))

noncomputable def selMsgPairZ (v : CircuitVals) (f : ForestZ) (w : WotsLeaf) : Node × Node :=
  (openingLabelZ v f (.inr (honestMsgChild w 0)), openingLabelZ v f (.inr (honestMsgChild w 1)))

def auth0Site (w : WotsLeaf) : Site :=
  .htLeaf w.l w.tree ⟨siblingIdx w.leaf.val, siblingIdx_lt_pow (htHeight_pos w.l.val) w.leaf.isLt⟩

def auth0CarryOf (v : CircuitVals) (w : WotsLeaf) : Nat :=
  (auth0Strip w.l.val (labelNode v (.inr (auth0Site w)))).2

theorem auth0CarryOf_lt (v : CircuitVals) (w : WotsLeaf) : auth0CarryOf v w < htCarryT w.l.val := sorry

/-- Ordinary top carry, retained for the zero-path comparison. -/
def l3CarryOf (v : CircuitVals) (lf3 : Nat) : Nat :=
  (authTopStrip (if lf3 / 256 = 0 then labelNode v (.inr l3Top1Site) else labelNode v (.inr l3Top0Site))).2

theorem l3CarryOf_lt (v : CircuitVals) (lf3 : Nat) : l3CarryOf v lf3 < HMSG_T_MSG := sorry

/-- The real message selector consumes the selected opposite top half. -/
def l3CarryWith (v : CircuitVals) (sp : Option (PadSpine 3)) (lf3 : Nat) : Nat :=
  (authTopStrip (if lf3 / 256 = 0 then
    match sp with
    | some w => w.lookup 8 1 (labelNode v (.inr l3Top1Site))
    | none => labelNode v (.inr l3Top1Site)
   else labelNode v (.inr l3Top0Site))).2

theorem l3CarryWith_lt (v : CircuitVals) (sp : Option (PadSpine 3)) (lf3 : Nat) :
    l3CarryWith v sp lf3 < HMSG_T_MSG := sorry

def l3CarryOfZ (v : CircuitVals) (f : ForestZ) : Nat → Nat := l3CarryWith v (f topKey).spine?

theorem l3CarryOfZ_lt (v : CircuitVals) (f : ForestZ) (lf3 : Nat) : l3CarryOfZ v f lf3 < HMSG_T_MSG := sorry

/-- Raw answer `x` matches site `s`'s planted output reduction (`pkRootOf` at `topRootSite`). -/
def matchesSite (v : CircuitVals) (s : Site) (x : BitVec 256) : Prop :=
  if s = topRootSite then pkRootOf x = pkRootOf (v.av topRootSite)
  else siteRed s x = siteRed s (v.av s)

noncomputable def bindingVals (v : CircuitVals) (f : ForestZ) : CircuitVals :=
  {v with av := authRawZ v f}

def matchesOpeningSiteZ (v : CircuitVals) (f : ForestZ) : Site → BitVec 256 → Prop :=
  matchesSite (bindingVals v f)

theorem matchesSite_of_eq {v : CircuitVals} {s : Site} {x : BitVec 256} (heq : x = v.av s) :
    matchesSite v s x := sorry

theorem matchesSite_of_red {v : CircuitVals} {s : Site} {x : BitVec 256} (hne : s ≠ topRootSite)
    (heq : siteRed s x = labelNode v (.inr s)) : matchesSite v s x := sorry

private theorem toNat_mod_two_siteRed (s : Site) (x : BitVec 256) :
    (siteRed s x).toNat % 2 = x.toNat % 2 := sorry

private theorem toNat_xor_one_mod_two (x : BitVec 256) : (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := sorry

theorem not_matchesSite_xor (v : CircuitVals) (s : Site) : ¬ matchesSite v s (v.av s ^^^ 1#256) := sorry

/-! ### 5. Finiteness of `WotsLeaf`, `Seed`, `Site` -/

theorem finite_wotsLeaf : Finite WotsLeaf := sorry

theorem finite_seed : Finite Seed := sorry

private theorem lt_1024_of_lt_pow {a k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 10) : a < 1024 := sorry

theorem finite_site : Finite Site := sorry

end ShrincsGolfCandidate.M167_2832.SecCircuit
