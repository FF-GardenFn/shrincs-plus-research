import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# `S = 2,883 B` Circuit DAG, Query Framing, Planted Overlay, Honest Evaluation and Forgery Localization

Port of the Bgs4 `Security/Circuit.lean` onto the `bgs9l5-2883` (`9L5` Butterfly, `S = 2,883 B`)
`Scheme.lean`. The circuit address space (`Seed`, `Site`, `Label`, `WotsLeaf`) keeps the Wave D
shape; the `9L5-2883` parameters are:
* **site reductions** (`siteRed`): BGS leaf-guard step `0` and WOTS step `0` are true-width
  `step1NodeOf` (`150·2^121`); every other guard / chain step, BGS leaf and inner BGS node is
  `chainNodeOf` (`138·2^121`); owner roots, forest Merkle nodes, WOTS leaves and HT nodes are
  `merkleNodeOf` (`138·2^120`); the top root enters `pk` through `pkRootOf`;
* **bottom forest leaf = guard top**: on BGS layer `BGS_R - 1` (`8`) the depth-4 edge guard starts at the
  leaf guard's top (`bgsEdgeLabel`), and `Site.bgsLeaf` on that layer is never queried;
* **EXT-PAD secret pad leaves**: HT leaves `≥ htN l` (layer 3, `418..511`) are hashed `Site.htLeaf` sites with the
  two pair-`0` PRF seeds `Seed.ht l tree leaf 0/1` as parents (`htLeafArity = 2`, `Scheme.padLeafM`); there are
  no public zero nodes (`zeroSite` is constantly `false`), so every `htH` has two secret children;
* **merged `H_wots`**: the forest root and the HT roots of layers `0..2` are never hashed; the
  `H_wots` query of WOTS leaf `w` takes the two children `honestMsgChild w 0/1` of the merged root;
* `skip_top` (layer-3 signer), raw 97-bit `R`, D180 codewords (`layerCw`) and the PR retry loop
  (`signTryLoop`, `eval_signIdeal_honest` names the first accepted trial).
Carry1 port (the carry1 dense design on the accepted 2,881-byte leader; derived from the organizer's repository,
Apache License 2.0): the honest `H_wots` search aims at the target digit (`honestWotsSearch` with `decodeTargetC` at
`topDigitV`), the signer loops carry the layer targets (`tg`), the run's `wotsBind` is target-aware, and
`verifyHtLoop_backward` / `localize_forgery` are the binding lemma's proofs (`Carry1/BindTest.lean`,
`Carry1/BindLocalize.lean`) at the real decoders and the real top-node codec.
Main results: exact injective framing (`frame`, `prfFrame`), the planted overlay (`CircuitVals`,
`circuitOverlay`, `AgreesOnCircuit`), honest evaluation (`eval_signIdeal_honest`,
`eval_keygenIdeal_honest`) and deterministic forgery localization (`localize_forgery`,
`localize_forgery_eq_honest`).
-/

namespace ShrincsGolfCandidate.Bgs4.Security.Circuit

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1 (decodePairC decodeTargetC decodePairC_valid decodePairC_digit_lt
  decodeTargetC_some_iff decodeTargetC_valid nodeDigit topSplit topRecomp TopPieces TopCarry TopPiecesOK
  topSplit_topRecomp TOP_GATE_R TOP_RAW_R TOP_SQ_RADIX htDigitRadix topStrip topStrip_toNat)

/-! ### 1. Hypertree / BGS Bit-Layout Arithmetic and Circuit Address Types -/

theorem htHeight_pos (l : Nat) : 0 < htHeight l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htHeight]

theorem htHeight_le_ten (l : Nat) : htHeight l ≤ 10 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htHeight]

theorem htL_pos (l : Nat) : 0 < htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem circuit_htL_le_24 (l : Nat) : htL l ≤ 24 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem circuit_htL_pos (l : Nat) : 0 < htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem circuit_one_lt_htL (l : Nat) : 1 < htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

/-- EXT-PAD: inputs of the layer-`l` WOTS-leaf site at `leaf` (`htL l` chain ends, or the `2` pad seeds). -/
def htLeafArity (l leaf : Nat) : Nat := if leaf < htN l then htL l else 2

theorem htLeafArity_le_htL (l leaf : Nat) : htLeafArity l leaf ≤ htL l := by
  unfold htLeafArity; split_ifs
  · exact le_rfl
  · rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem circuit_htW_gt_one (l : Nat) : 1 < htW l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htW]

theorem htW_sub_one_le_79 (l : Nat) : htW l - 1 ≤ 79 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htW]

theorem htTreeBits_le_28 (l : Nat) : htTreeBits l ≤ 28 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htTreeBits]

theorem bgsCap_pos (d : Nat) : 0 < bgsCap d := by
  rcases d with _ | _ | _ | _ | _ | _ | n <;> simp [bgsCap]

private theorem circuit_bgsCap_le_nine (d : Nat) : bgsCap d ≤ 9 := by
  rcases d with _ | _ | _ | _ | _ | _ | n <;> simp [bgsCap]

theorem htBitOffset_add_height_add_treeBits (l : Nat) (hl : l < D_LAYERS) :
    htBitOffset l + htHeight l + htTreeBits l = H_TOTAL := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htBitOffset_succ (l : Nat) (hl : l < 3) :
    htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem htTreeBits_eq_add (l : Nat) (hl : l < 3) :
    htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem htTree_lt (l : Nat) (hl : l < D_LAYERS) {pos : Nat} (hpos : pos < 2 ^ H_TOTAL) :
    htTree l pos < 2 ^ htTreeBits l := by
  unfold htTree
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, htBitOffset_add_height_add_treeBits l hl]
  exact hpos

theorem htLeaf_lt (l : Nat) (pos : Nat) : htLeaf l pos < 2 ^ htHeight l :=
  Nat.mod_lt _ (by positivity)

theorem ht_remPos_div (l : Nat) (pos : Nat) :
    (pos / 2 ^ htBitOffset l) / 2 ^ htHeight l = htTree l pos := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl

theorem ht_remPos_mod (l : Nat) (pos : Nat) :
    (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l = htLeaf l pos := rfl

theorem ht_remPos_next (l : Nat) (hl : l < 3) (pos : Nat) :
    htTree l pos = pos / 2 ^ htBitOffset (l + 1) := by
  rw [htTree, htBitOffset_succ l hl]

theorem htTree_mul_add_leaf_eq_div (l : Nat) (pos : Nat) :
    htTree l pos * 2 ^ htHeight l + htLeaf l pos = pos / 2 ^ htBitOffset l := by
  rw [← ht_remPos_div l pos, ← ht_remPos_mod l pos, Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem htTree_zero_mul_add_leaf (pos : Nat) :
    htTree 0 pos * 512 + htLeaf 0 pos = pos := by
  have h := htTree_mul_add_leaf_eq_div 0 pos
  simpa [htHeight, htBitOffset] using h

theorem htTree_succ_mul_add_leaf (l : Nat) (hl : l < 3) (pos : Nat) :
    htTree (l + 1) pos * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos = htTree l pos := by
  rw [htTree_mul_add_leaf_eq_div, ht_remPos_next l hl]

theorem htTree_three_eq_zero {pos : Nat} (hpos : pos < 2 ^ H_TOTAL) : htTree 3 pos = 0 := by
  have h := htTree_lt 3 (by decide) hpos
  simp [htTreeBits] at h
  exact h

/-- Sibling node index at the same tree level (`2b ↔ 2b+1`). -/
def siblingIdx (n : Nat) : Nat :=
  if n % 2 = 0 then n + 1 else n - 1

theorem siblingIdx_two_mul (b : Nat) : siblingIdx (2 * b) = 2 * b + 1 := by
  simp [siblingIdx]

theorem siblingIdx_two_mul_add_one (b : Nat) : siblingIdx (2 * b + 1) = 2 * b := by
  simp [siblingIdx]

theorem siblingIdx_lt_pow {n k : Nat} (hk : 1 ≤ k) (hn : n < 2 ^ k) :
    siblingIdx n < 2 ^ k := by
  have heven : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  unfold siblingIdx
  split_ifs with h <;> omega

private theorem xor_one_eq_siblingIdx (n : Nat) : n ^^^ 1 = siblingIdx n := by
  unfold siblingIdx
  apply Nat.eq_of_testBit_eq
  intro i
  have hxor : (n ^^^ 1).testBit i = xor (n.testBit i) ((1 : Nat).testBit i) := Nat.testBit_xor n 1 i
  rw [hxor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    split_ifs with h
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : n % 2 = 1 := by omega
      have h1 : (n - 1) % 2 = 0 := by omega
      simp [h0, h1]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    split_ifs with h <;> (congr 1; omega)

theorem siblingIdx_div_pow_lt {leaf h lvl : Nat} (hlf : leaf < 2 ^ h) (hlvl : lvl < h) :
    siblingIdx (leaf / 2 ^ lvl) < 2 ^ (h - lvl) := by
  apply siblingIdx_lt_pow (by omega)
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show lvl + (h - lvl) = h by omega]
  exact hlf

/-- Step-0 PRF seed addresses (`BGS` owner-tree leaves and `HT` WOTS leaves). -/
inductive Seed where
  | bgs (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
  | ht (layer : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits layer.val))
      (leaf : Fin (2 ^ htHeight layer.val)) (chain : Fin (htL layer.val))
  deriving DecidableEq

/-- Output addresses of all `TAG_CIRCUIT` hash calls in the `Bgs4` DAG. -/
inductive Site where
  | bgsLeafChain (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
      (leaf : Fin BGS_T) (step : Fin (bgsCap BGS_L))
  | bgsLeaf (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
      (leaf : Fin BGS_T)
  | bgsEdgeChain (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
      (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ (depth.val + 1))) (step : Fin (bgsCap depth.val))
  | bgsNode (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
      (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ depth.val))
  | bgsMerkle (pos : Fin (2 ^ H_TOTAL)) (h : Fin BGS_U) (idx : Fin (2 ^ (BGS_U - 1 - h.val)))
  | htF (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (chain : Fin (htL l.val)) (step : Fin (htW l.val - 1))
  | htLeaf (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
  | htH (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
      (idx : Fin (2 ^ (htHeight l.val - 1 - h.val)))
  deriving DecidableEq

/-- Unified circuit wire label (`inl` = step-0 seed, `inr` = hashed circuit site). -/
abbrev Label := Seed ⊕ Site

/-- Root site of layer-`s` owner tree `(pos, layer, owner)`. -/
def bgsOwnerRootSite (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) : Site :=
  .bgsNode pos layer owner ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Top root of the BGS-CC forest at position `pos` (root of `u`-level owner Merkle tree). -/
def forestRootSite (pos : Fin (2 ^ H_TOTAL)) : Site :=
  .bgsMerkle pos ⟨BGS_U - 1, by decide⟩ ⟨0, by decide⟩

/-- The single top public-key circuit site (HT layer 3 tree 0 root). -/
def topRootSite : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨htHeight 3 - 1, by decide⟩ ⟨0, by decide⟩

/-- Layer-`l` hypertree WOTS leaf address. -/
structure WotsLeaf where
  l    : Fin D_LAYERS
  tree : Fin (2 ^ htTreeBits l.val)
  leaf : Fin (2 ^ htHeight l.val)
  deriving DecidableEq

/-- Unique hypertree WOTS leaf at layer `l` visited by global 37-bit position `pos`. -/
def wotsLeafOfPos (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) : WotsLeaf :=
  ⟨l, ⟨htTree l.val pos.val, htTree_lt l.val l.isLt pos.isLt⟩,
      ⟨htLeaf l.val pos.val, htLeaf_lt l.val pos.val⟩⟩

/-- Root site signed by WOTS leaf `w` (`forestRootSite` at layer 0; child HT root at `l + 1`). -/
def honestMsgSite (w : WotsLeaf) : Site :=
  if h0 : w.l.val = 0 then
    forestRootSite ⟨w.tree.val * 512 + w.leaf.val, by
      have ht := w.tree.isLt
      have hl := w.leaf.isLt
      simp only [h0, htTreeBits, htHeight] at ht hl
      unfold H_TOTAL
      omega⟩
  else
    let prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    let childIdx := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hprevTr : childIdx < 2 ^ htTreeBits prevL.val := by
      have htb := htTreeBits_eq_add prevL.val (by dsimp only [prevL]; have := w.l.isLt; unfold D_LAYERS at this; omega)
      have hprevEq : prevL.val + 1 = w.l.val := by dsimp only [prevL]; omega
      rw [htb, hprevEq, pow_add]
      have h1 := w.tree.isLt
      have h2 := w.leaf.isLt
      calc
        w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
          < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left h2 _
        _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
        _ ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := Nat.mul_le_mul_right _ h1
        _ = 2 ^ htHeight w.l.val * 2 ^ htTreeBits w.l.val := Nat.mul_comm _ _
    .htH prevL ⟨childIdx, hprevTr⟩
      ⟨htHeight prevL.val - 1, by have := htHeight_pos prevL.val; omega⟩ ⟨0, by simp⟩

theorem honestMsgSite_wotsLeafOfPos_zero (pos : Fin (2 ^ H_TOTAL)) :
    honestMsgSite (wotsLeafOfPos ⟨0, by decide⟩ pos) = forestRootSite pos := by
  unfold honestMsgSite wotsLeafOfPos forestRootSite
  dsimp only [↓reduceDIte]
  exact congrArg (fun p => Site.bgsMerkle p ⟨BGS_U - 1, by decide⟩ ⟨0, by decide⟩)
    (Fin.ext (htTree_zero_mul_add_leaf pos.val))

theorem honestMsgSite_wotsLeafOfPos_succ (l : Nat) (hl : l < 3) (pos : Fin (2 ^ H_TOTAL)) :
    honestMsgSite (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ pos) =
      .htH ⟨l, by unfold D_LAYERS; omega⟩ ⟨htTree l pos.val, htTree_lt l (by unfold D_LAYERS; omega) pos.isLt⟩
        ⟨htHeight l - 1, by dsimp only; have := htHeight_pos l; omega⟩ ⟨0, by simp⟩ := by
  unfold honestMsgSite wotsLeafOfPos
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  congr 1
  exact Fin.ext (htTree_succ_mul_add_leaf l hl pos.val)

/-- Chain label along BGS leaf guard chain (`st = 0` is PRF seed, `st = k + 1` is `bgsLeafChain k`). -/
def bgsLeafLabel (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
    (leaf : Fin BGS_T) (st : Nat) (_hst : st ≤ bgsCap BGS_L) : Label :=
  match st with
  | 0 => .inl (.bgs pos layer owner leaf)
  | k + 1 => .inr (.bgsLeafChain pos layer owner leaf ⟨k, by omega⟩)

/-- Chain label along BGS edge guard chain at depth `depth ∈ 0..5`.
    `st = 0` is `bgsLeaf` (`depth = 5`, layers `0..6`), the leaf guard's top `bgsLeafChain … (cap - 1)`
    (`depth = 5`, bottom layer `BGS_R - 1`: bottom leaf = guard top), or `bgsNode (depth + 1)` (`depth < 5`);
    `st = k + 1` is `bgsEdgeChain depth nodeIdx k`. -/
def bgsEdgeLabel (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
    (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ (depth.val + 1)))
    (st : Nat) (_hst : st ≤ bgsCap depth.val) : Label :=
  match st with
  | 0 =>
    if h4 : depth.val = 4 then
      if layer.val + 1 < BGS_R then
        .inr (.bgsLeaf pos layer owner ⟨nodeIdx.val,
          lt_of_lt_of_eq nodeIdx.isLt (by simp [h4, BGS_T])⟩)
      else
        .inr (.bgsLeafChain pos layer owner ⟨nodeIdx.val,
          lt_of_lt_of_eq nodeIdx.isLt (by simp [h4, BGS_T])⟩ ⟨bgsCap BGS_L - 1, by decide⟩)
    else
      .inr (.bgsNode pos layer owner ⟨depth.val + 1, by have := depth.isLt; unfold BGS_L at *; omega⟩
        ⟨nodeIdx.val, by
          have := nodeIdx.isLt
          exact this⟩)
  | k + 1 => .inr (.bgsEdgeChain pos layer owner depth nodeIdx ⟨k, by omega⟩)

/-- Chain label along WOTS chain `chain` at HT leaf `(l, tree, leaf)`. -/
def htChainLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (chain : Fin (htL l.val)) (st : Nat) (_hst : st ≤ htW l.val - 1) : Label :=
  match st with
  | 0 => .inl (.ht l tree leaf chain)
  | k + 1 => .inr (.htF l tree leaf chain ⟨k, by omega⟩)

/-- Site at bottom-up level `lvl ∈ 0..BGS_L` inside owner tree `(pos, layer, owner)`. -/
def bgsTreeNodeSite (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
    (lvl idx : Nat) (_hl : lvl ≤ BGS_L) (hi : idx < 2 ^ (BGS_L - lvl)) : Site :=
  match lvl with
  | 0 => .bgsLeaf pos layer owner ⟨idx, by simpa [BGS_T, BGS_L] using hi⟩
  | h + 1 =>
    .bgsNode pos layer owner ⟨BGS_L - 1 - h, by unfold BGS_L; omega⟩
      ⟨idx, lt_of_lt_of_eq hi (congrArg (2 ^ ·) (by dsimp only; unfold BGS_L; omega))⟩

/-- Site at height `lvl ∈ 0..BGS_U` inside the BGS layer-0 owner Merkle tree. -/
def bgsMerkleSite (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U)
    (hi : idx < 2 ^ (BGS_U - lvl)) : Site :=
  match lvl with
  | 0 => bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨idx, by have : 2 ^ (BGS_U - 0) ≤ BGS_O_MID := by decide
                                                      omega⟩
  | h + 1 =>
    .bgsMerkle pos ⟨h, by have : h + 1 ≤ BGS_U := hl; unfold BGS_U at this ⊢; omega⟩
      ⟨idx, lt_of_lt_of_eq hi (congrArg (2 ^ ·) (by dsimp only; unfold BGS_U; omega))⟩

/-- Tree site at bottom-up level `lvl ∈ 0..htHeight l` within HT tree `(l, tree)`. -/
def htTreeLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (lvl idx : Nat)
    (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) : Site :=
  match lvl with
  | 0 => .htLeaf l tree ⟨idx, by simpa using hi⟩
  | h + 1 =>
    .htH l tree ⟨h, by omega⟩
      ⟨idx, by rwa [show htHeight l.val - 1 - h = htHeight l.val - (h + 1) by omega]⟩

theorem bgsTreeNodeSite_top (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) :
    bgsTreeNodeSite pos layer owner BGS_L 0 le_rfl (by simp [BGS_L]) = bgsOwnerRootSite pos layer owner := rfl

theorem bgsMerkleSite_top (pos : Fin (2 ^ H_TOTAL)) :
    bgsMerkleSite pos BGS_U 0 le_rfl (by simp [BGS_U]) = forestRootSite pos := rfl

theorem htTreeLabel_top (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) :
    htTreeLabel l tree (htHeight l.val) 0 le_rfl (by simp) =
      .htH l tree ⟨htHeight l.val - 1, by have := htHeight_pos l.val; omega⟩ ⟨0, by simp⟩ := by
  rcases l with ⟨l, hl⟩
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

theorem htTreeLabel_topRootSite :
    htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ (htHeight 3) 0 le_rfl (by decide) = topRootSite := rfl

/-- **Merged `H_wots`** (`CONTRACT_2899.md` §5.2): child `b ∈ {0, 1}` of the (never hashed) merged root
    `honestMsgSite w` signed by WOTS leaf `w`: the height-`(u-1)` forest Merkle nodes at layer `0`, the
    two half roots of the child HT tree at `l ≥ 1`. The `H_wots` query of `w` is
    `wireHWots l tree leaf ctr (labelNode (honestMsgChild w 0)) (labelNode (honestMsgChild w 1))`. -/
def honestMsgChild (w : WotsLeaf) (b : Fin 2) : Site :=
  if h0 : w.l.val = 0 then
    bgsMerkleSite ⟨w.tree.val * 512 + w.leaf.val, by
      have ht := w.tree.isLt
      have hl := w.leaf.isLt
      simp only [h0, htTreeBits, htHeight] at ht hl
      unfold H_TOTAL
      omega⟩ (BGS_U - 1) b.val (by decide) (by have := b.isLt; simpa [BGS_U] using this)
  else
    let prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    let childIdx := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hprevTr : childIdx < 2 ^ htTreeBits prevL.val := by
      have htb := htTreeBits_eq_add prevL.val (by dsimp only [prevL]; have := w.l.isLt; unfold D_LAYERS at this; omega)
      have hprevEq : prevL.val + 1 = w.l.val := by dsimp only [prevL]; omega
      rw [htb, hprevEq, pow_add]
      have h1 := w.tree.isLt
      have h2 := w.leaf.isLt
      calc
        w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
          < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left h2 _
        _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
        _ ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := Nat.mul_le_mul_right _ h1
        _ = 2 ^ htHeight w.l.val * 2 ^ htTreeBits w.l.val := Nat.mul_comm _ _
    htTreeLabel prevL ⟨childIdx, hprevTr⟩ (htHeight prevL.val - 1) b.val (Nat.sub_le _ _) (by
      have := htHeight_pos prevL.val
      rw [show htHeight prevL.val - (htHeight prevL.val - 1) = 1 by omega]
      have := b.isLt; simpa using this)


/-! ### 2. DAG Parents, Query Framing, 129+127 Bit Split, and PRF Framing -/

private theorem two_mul_add_one_lt_pow {a m n : Nat} (ha : a < 2 ^ m) (hmn : n = m + 1) :
    2 * a + 1 < 2 ^ n := by
  subst hmn
  rw [pow_succ]
  omega

/-- Exact ordered list of parent wire labels feeding into circuit site `s`. -/
def parents (s : Site) : List Label :=
  match s with
  | .bgsLeafChain pos layer owner leaf step =>
    [bgsLeafLabel pos layer owner leaf step.val (Nat.le_of_lt step.isLt)]
  | .bgsLeaf pos layer owner leaf =>
    let guardEnd := .inr (.bgsLeafChain pos layer owner leaf ⟨bgsCap BGS_L - 1, by decide⟩)
    if h : layer.val + 1 < BGS_R then
      let childOwner : Fin BGS_O_MID :=
        ⟨leaf.val + 32 * (owner.val % 4), by
          have hl : leaf.val < 32 := leaf.isLt
          change leaf.val + 32 * (owner.val % 4) < 128
          omega⟩
      [guardEnd, .inr (bgsOwnerRootSite pos ⟨layer.val + 1, h⟩ childOwner)]
    else
      [guardEnd]
  | .bgsEdgeChain pos layer owner depth nodeIdx step =>
    [bgsEdgeLabel pos layer owner depth nodeIdx step.val (by omega)]
  | .bgsNode pos layer owner depth idx =>
    let cap1 : Fin (bgsCap depth.val) := ⟨bgsCap depth.val - 1, by have := bgsCap_pos depth.val; omega⟩
    [.inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val,
        Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt rfl)⟩ cap1),
     .inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val + 1,
        two_mul_add_one_lt_pow idx.isLt rfl⟩ cap1)]
  | .bgsMerkle pos h idx =>
    [.inr (bgsMerkleSite pos h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]
  | .htF l tree leaf chain step =>
    [htChainLabel l tree leaf chain step.val (by omega)]
  | .htLeaf l tree leaf =>
    if leaf.val < htN l.val then
      (List.finRange (htL l.val)).map fun c => htChainLabel l tree leaf c (htW l.val - 1) le_rfl
    else [.inl (.ht l tree leaf ⟨0, circuit_htL_pos l.val⟩), .inl (.ht l tree leaf ⟨1, circuit_one_lt_htL l.val⟩)]
  | .htH l tree h idx =>
    [.inr (htTreeLabel l tree h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]

@[simp] theorem parents_length_bgsLeafChain (pos layer owner leaf step) :
    (parents (.bgsLeafChain pos layer owner leaf step)).length = 1 := rfl
@[simp] theorem parents_length_bgsEdgeChain (pos layer owner depth nodeIdx step) :
    (parents (.bgsEdgeChain pos layer owner depth nodeIdx step)).length = 1 := rfl
@[simp] theorem parents_length_bgsNode (pos layer owner depth idx) :
    (parents (.bgsNode pos layer owner depth idx)).length = 2 := rfl
@[simp] theorem parents_length_bgsMerkle (pos h idx) :
    (parents (.bgsMerkle pos h idx)).length = 2 := rfl
@[simp] theorem parents_length_htF (l tree leaf chain step) :
    (parents (.htF l tree leaf chain step)).length = 1 := rfl
@[simp] theorem parents_length_htLeaf (l tree leaf) :
    (parents (.htLeaf l tree leaf)).length = htLeafArity l.val leaf.val := by
  unfold htLeafArity; simp only [parents]; split_ifs <;> simp
theorem parents_htLeaf_present (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (hpres : leaf.val < htN l.val) :
    parents (.htLeaf l tree leaf) =
      (List.finRange (htL l.val)).map fun c => htChainLabel l tree leaf c (htW l.val - 1) le_rfl := by
  simp only [parents]; split_ifs; rfl

/-- EXT-PAD: the secret pad leaf's parents are its two pair-`0` PRF seeds. -/
theorem parents_htLeaf_pad (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (hpad : ¬ leaf.val < htN l.val) :
    parents (.htLeaf l tree leaf) =
      [.inl (.ht l tree leaf ⟨0, circuit_htL_pos l.val⟩), .inl (.ht l tree leaf ⟨1, circuit_one_lt_htL l.val⟩)] := by
  simp only [parents]; split_ifs; rfl

@[simp] theorem parents_length_htH (l tree h idx) :
    (parents (.htH l tree h idx)).length = 2 := rfl

theorem parents_length_bgsLeaf (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
    (leaf : Fin BGS_T) :
    (parents (.bgsLeaf pos layer owner leaf)).length = if layer.val + 1 < BGS_R then 2 else 1 := by
  unfold parents
  dsimp only
  split_ifs <;> rfl

theorem parents_length_le_24 (s : Site) : (parents s).length ≤ 24 := by
  cases s with
  | bgsLeaf pos layer owner leaf =>
    rw [parents_length_bgsLeaf]; split_ifs <;> decide
  | htLeaf l _ leaf =>
    simp only [parents_length_htLeaf]; have := circuit_htL_le_24 l.val; have := htLeafArity_le_htL l.val leaf.val; omega
  | _ => simp

/-- Topological DAG depth ensuring `labelDepth u < labelDepth (.inr s)` for every `u ∈ parents s`. -/
def labelDepth : Label → Nat
  | .inl (.bgs _ layer _ _) => (BGS_R - 1 - layer.val) * 80
  | .inl (.ht _ _ _ _) => 0
  | .inr (.bgsLeafChain _ layer _ _ step) => (BGS_R - 1 - layer.val) * 80 + step.val + 1
  | .inr (.bgsLeaf _ layer _ _) => (BGS_R - 1 - layer.val) * 80 + 10
  | .inr (.bgsEdgeChain _ layer _ depth _ step) =>
    (BGS_R - 1 - layer.val) * 80 + 11 + (5 - depth.val) * 10 + step.val
  | .inr (.bgsNode _ layer _ depth _) =>
    (BGS_R - 1 - layer.val) * 80 + 11 + (5 - depth.val) * 10 + 9
  | .inr (.bgsMerkle _ h _) => 800 + h.val
  | .inr (.htF _ _ _ _ step) => step.val + 1
  | .inr (.htLeaf _ _ _) => 80
  | .inr (.htH _ _ h _) => 81 + h.val

theorem labelDepth_bgsLeafLabel (pos layer owner leaf st h) :
    labelDepth (bgsLeafLabel pos layer owner leaf st h) = (BGS_R - 1 - layer.val) * 80 + st := by
  cases st
  · simp [bgsLeafLabel, labelDepth]
  · simp [bgsLeafLabel, labelDepth]; omega

theorem labelDepth_bgsEdgeLabel (pos layer owner depth nodeIdx st h) :
    labelDepth (bgsEdgeLabel pos layer owner depth nodeIdx st h) =
      if st = 0 then
        if depth.val = 4 then
          (if layer.val + 1 < BGS_R then (BGS_R - 1 - layer.val) * 80 + 10
           else (BGS_R - 1 - layer.val) * 80 + bgsCap BGS_L)
        else (BGS_R - 1 - layer.val) * 80 + 11 + (5 - (depth.val + 1)) * 10 + 9
      else (BGS_R - 1 - layer.val) * 80 + 11 + (5 - depth.val) * 10 + (st - 1) := by
  cases st with
  | zero =>
    simp only [↓reduceIte, bgsEdgeLabel]
    split_ifs <;> simp [labelDepth, bgsCap, BGS_L]
  | succ k =>
    simp [bgsEdgeLabel, labelDepth]

theorem labelDepth_bgsMerkleSite (pos lvl idx hl hi) :
    labelDepth (.inr (bgsMerkleSite pos lvl idx hl hi)) =
      if lvl = 0 then (BGS_R - 1) * 80 + 70 else 799 + lvl := by
  cases lvl with
  | zero =>
    simp [bgsMerkleSite, bgsOwnerRootSite, labelDepth]
  | succ k =>
    simp [bgsMerkleSite, labelDepth]; omega

theorem labelDepth_htChainLabel (l tree leaf chain st h) :
    labelDepth (htChainLabel l tree leaf chain st h) = st := by
  cases st <;> rfl

theorem labelDepth_htTreeLabel (l tree lvl idx hl hi) :
    labelDepth (.inr (htTreeLabel l tree lvl idx hl hi)) = 80 + lvl := by
  cases lvl with
  | zero => rfl
  | succ k => simp [htTreeLabel, labelDepth]; omega

theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) :
    labelDepth u < labelDepth (.inr s) := by
  cases s with
  | bgsLeafChain pos layer owner leaf step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_bgsLeafLabel]; simp [labelDepth]
  | bgsLeaf pos layer owner leaf =>
    unfold parents at hu
    dsimp only at hu
    split_ifs at hu with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [labelDepth, bgsCap, BGS_L]
      · simp only [bgsOwnerRootSite, labelDepth]
        have := layer.isLt
        have hmul : (BGS_R - 1 - (layer.val + 1)) * 80 + 80 = (BGS_R - 1 - layer.val) * 80 := by
          have : BGS_R - 1 - layer.val = (BGS_R - 1 - (layer.val + 1)) + 1 := by unfold BGS_R at *; omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega
    · simp only [List.mem_singleton] at hu
      subst hu
      simp [labelDepth, bgsCap, BGS_L]
  | bgsEdgeChain pos layer owner depth nodeIdx step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_bgsEdgeLabel]
    simp only [labelDepth]
    have hd : depth.val < 5 := depth.isLt
    have hcap6 : bgsCap BGS_L ≤ 9 := circuit_bgsCap_le_nine BGS_L
    split_ifs <;> omega
  | bgsNode pos layer owner depth idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    have hcap := circuit_bgsCap_le_nine depth.val
    rcases hu with rfl | rfl <;> (simp [labelDepth]; omega)
  | bgsMerkle pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
    · rw [labelDepth_bgsMerkleSite]; simp only [labelDepth, BGS_R]
      split_ifs <;> omega
  | htF l tree leaf chain step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_htChainLabel]; simp [labelDepth]
  | htLeaf l tree leaf =>
    simp only [parents] at hu
    split_ifs at hu
    · simp only [List.mem_map] at hu
      rcases hu with ⟨c, _, rfl⟩
      have := htW_sub_one_le_79 l.val
      rw [labelDepth_htChainLabel]; simp [labelDepth]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> simp [labelDepth]
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> (rw [labelDepth_htTreeLabel]; simp [labelDepth])

/-- Construct the exact wire `Query` for circuit site `s` on input nodes `xs`. -/
def siteQuery (s : Site) (xs : List Node) : Query :=
  match s with
  | .bgsLeafChain pos layer owner leaf step =>
    wireBgsGuard pos.val 0 layer.val owner.val BGS_L leaf.val step.val (xs.getD 0 0)
  | .bgsLeaf pos layer owner leaf =>
    if layer.val + 1 < BGS_R then
      wireBgsLeaf pos.val 0 layer.val owner.val leaf.val (xs.getD 0 0) (some (xs.getD 1 0))
    else
      wireBgsLeaf pos.val 0 layer.val owner.val leaf.val (xs.getD 0 0) none
  | .bgsEdgeChain pos layer owner depth nodeIdx step =>
    wireBgsGuard pos.val 0 layer.val owner.val depth.val nodeIdx.val step.val (xs.getD 0 0)
  | .bgsNode pos layer owner depth idx =>
    wireBgsNode pos.val 0 layer.val owner.val depth.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .bgsMerkle pos h idx =>
    wireBgsMerkle pos.val 0 h.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .htF l tree leaf chain step =>
    wireF l.val tree.val leaf.val chain.val step.val (xs.getD 0 0)
  | .htLeaf l tree leaf =>
    wireWotsLeaf l.val tree.val leaf.val xs
  | .htH l tree h idx =>
    wireH l.val tree.val idx.val h.val (xs.getD 0 0) (xs.getD 1 0)

theorem queryTag_siteQuery (s : Site) (xs : List Node) :
    queryTag (siteQuery s xs) = TAG_CIRCUIT := by
  cases s with
  | bgsLeaf pos layer owner leaf =>
    unfold siteQuery
    dsimp only
    split_ifs <;> simp only [wireBgsLeaf, queryTag_wireCircuit]
  | _ =>
    simp only [siteQuery, wireBgsGuard, wireBgsNode, wireBgsMerkle, wireF, wireWotsLeaf, wireH,
      queryTag_wireCircuit]

/-- Extract `n` 129-bit nodes from payload words `2..2+2n-1` of `q` using high-bit mask `hiMask`. -/
def extractNodes (q : Query) (hiMask n : Nat) : List Node :=
  (List.range n).map fun i =>
    mkNodeWords (unpackWord q.2 (2 + 2 * i)) (unpackWord q.2 (2 + 2 * i + 1))
      (decide ((hiMask / 2 ^ i) % 2 = 1))

@[simp] theorem extractNodes_length (q : Query) (hiMask n : Nat) :
    (extractNodes q hiMask n).length = n := by
  simp [extractNodes]

/-- Helper for `frame` taking already-extracted uniform header fields. -/
def frameFromFields (q : Query) (kind layer word1 idx1 idx2 step hiMask : Nat) :
    Option (Site × List Node) :=
  let cand : Option (Site × List Node) :=
    if kind = KIND_F_HT then
      if hl : layer < D_LAYERS then
        if htr : word1 < 2 ^ htTreeBits layer then
          if hlf : idx1 < 2 ^ htHeight layer then
            if hch : idx2 < htL layer then
              if hst : step < htW layer - 1 then
                some (.htF ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨idx2, hch⟩ ⟨step, hst⟩,
                      extractNodes q hiMask 1)
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_WOTS_LEAF then
      if hl : layer < D_LAYERS then
        if htr : word1 < 2 ^ htTreeBits layer then
          if hlf : idx1 < 2 ^ htHeight layer then
            some (.htLeaf ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩, extractNodes q hiMask (htLeafArity layer idx1))
          else none
        else none
      else none
    else if kind = KIND_H_HT then
      if hl : layer < D_LAYERS then
        if htr : word1 < 2 ^ htTreeBits layer then
          if hh : idx2 < htHeight layer then
            if hidx : idx1 < 2 ^ (htHeight layer - 1 - idx2) then
              some (.htH ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx2, hh⟩ ⟨idx1, hidx⟩,
                    extractNodes q hiMask 2)
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_GUARD then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hlay : layer < BGS_R then
        if hpos : pos < 2 ^ H_TOTAL then
          if _hbkt : bkt = 0 then
            if hown : owner < BGS_O_MID then
              if _hd6 : idx2 = BGS_L then
                if hlf : idx1 < BGS_T then
                  if hst : step < bgsCap BGS_L then
                    some (.bgsLeafChain ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx1, hlf⟩ ⟨step, hst⟩,
                          extractNodes q hiMask 1)
                  else none
                else none
              else if hd : idx2 < BGS_L then
                if hni : idx1 < 2 ^ (idx2 + 1) then
                  if hst : step < bgsCap idx2 then
                    some (.bgsEdgeChain ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx2, hd⟩ ⟨idx1, hni⟩ ⟨step, hst⟩,
                          extractNodes q hiMask 1)
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_LEAF then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hlay : layer < BGS_R then
        if hpos : pos < 2 ^ H_TOTAL then
          if _hbkt : bkt = 0 then
            if hown : owner < BGS_O_MID then
              if hlf : idx1 < BGS_T then
                let n := if layer + 1 < BGS_R then 2 else 1
                some (.bgsLeaf ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx1, hlf⟩,
                      extractNodes q hiMask n)
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_NODE then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hlay : layer < BGS_R then
        if hpos : pos < 2 ^ H_TOTAL then
          if _hbkt : bkt = 0 then
            if hown : owner < BGS_O_MID then
              if hd : idx2 < BGS_L then
                if hni : idx1 < 2 ^ idx2 then
                  some (.bgsNode ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx2, hd⟩ ⟨idx1, hni⟩,
                        extractNodes q hiMask 2)
                else none
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_MERKLE then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hpos : pos < 2 ^ H_TOTAL then
        if _hbkt : bkt = 0 then
          if _hown : owner = 0 then
            if hh : idx2 < BGS_U then
              if hidx : idx1 < 2 ^ (BGS_U - 1 - idx2) then
                some (.bgsMerkle ⟨pos, hpos⟩ ⟨idx2, hh⟩ ⟨idx1, hidx⟩, extractNodes q hiMask 2)
              else none
            else none
          else none
        else none
      else none
    else none
  match cand with
  | none => none
  | some (s, xs) =>
    if q = siteQuery s xs ∧ xs.length = (parents s).length then some (s, xs) else none

/-- Decidable inverse of `siteQuery`: recovers `(s, xs)` from any valid circuit query `q`. -/
def frame (q : Query) : Option (Site × List Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  frameFromFields q ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) w1
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 32) ((w0 / 2 ^ 33) % 128) ((w0 / 2 ^ 40) % 2 ^ 24)

theorem siteQuery_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frame frameFromFields at hf
  dsimp only at hf
  split at hf
  · cases hf
  · split_ifs at hf with hcond
    injection hf with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact hcond

theorem queryTag_eq_zero_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) :
    queryTag q = TAG_CIRCUIT := by
  rw [(siteQuery_of_frame hf).1]
  exact queryTag_siteQuery s xs

private theorem wireCircuit_word0 (b : Nat) (hb : 1 ≤ b) (k l t i j s : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb k l t i j s ns).2 0 = packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns) := by
  rw [wireCircuit, query_word b hb _ (by omega)]; rfl

private theorem wireCircuit_word1 (b : Nat) (hb : 1 ≤ b) (k l t i j s : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb k l t i j s ns).2 1 = BitVec.ofNat 64 t := by
  rw [wireCircuit, query_word b hb _ (by omega)]; rfl

private theorem packHdr0_fields_extract (t k l i j s h : Nat)
    (ht : t < 256) (hk : k < 16) (hl : l < 16) (hi : i < 4096)
    (hj : j < 32) (hs : s < 128) (hh : h < 2 ^ 24) :
    let w := (packHdr0 t k l i j s h).toNat
    (w / 2 ^ 8) % 16 = k ∧
    (w / 2 ^ 12) % 16 = l ∧
    (w / 2 ^ 16) % 4096 = i ∧
    (w / 2 ^ 28) % 32 = j ∧
    (w / 2 ^ 33) % 128 = s ∧
    (w / 2 ^ 40) % 2 ^ 24 = h := by
  dsimp only
  have hw : (packHdr0 t k l i j s h).toNat =
      t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 := by
    simp only [packHdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hh]
    have hlt : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 < 2 ^ 64 := by
      have hle : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 ≤
          255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 127 * 2 ^ 33 + (2 ^ 24 - 1) * 2 ^ 40 := by
        gcongr <;> omega
      exact lt_of_le_of_lt hle (by norm_num)
    exact Nat.mod_eq_of_lt hlt
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem hiMaskOf_lt_24 {ns : List Node} (hlen : ns.length ≤ 24) :
    hiMaskOf ns < 2 ^ 24 := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  have hlt : hiMaskOf ns < 2 ^ ns.length := by
    unfold hiMaskOf; simpa using aux ns 0 0 (by norm_num)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlen)

private theorem bgsWord1_of_fields {pos owner : Nat} (hpos : pos < 2 ^ H_TOTAL) (hown : owner < BGS_O_MID) :
    bgsWord1 pos 0 owner < 2 ^ 64 ∧
    (bgsWord1 pos 0 owner) % 2 ^ 40 = pos ∧
    ((bgsWord1 pos 0 owner) / 2 ^ 40) % 2 ^ 8 = 0 ∧
    (bgsWord1 pos 0 owner) / 2 ^ 48 = owner := by
  have hp40 : pos < 1099511627776 := lt_of_lt_of_le hpos (by norm_num [H_TOTAL])
  have ho64 : owner < 65536 := lt_of_lt_of_le hown (by norm_num [BGS_O_MID])
  have hbw : bgsWord1 pos 0 owner = pos + owner * 2 ^ 48 := by
    simp [bgsWord1, Nat.mod_eq_of_lt hp40, Nat.mod_eq_of_lt ho64]
  refine ⟨bgsWord1_lt pos 0 owner, ?_, ?_, ?_⟩ <;> rw [hbw] <;> omega

private theorem extractNodes_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (k l t i j s : Nat) (ns : List Node) (hnb : 2 + 2 * ns.length ≤ 8 * b) :
    extractNodes (wireCircuit b hb k l t i j s ns) (hiMaskOf ns) ns.length = ns := by
  apply List.ext_getElem
  · simp [extractNodes]
  · intro idx h1 h2
    simp only [extractNodes, List.getElem_map, List.getElem_range]
    have hlo0 : unpackWord (wireCircuit b hb k l t i j s ns).2 (2 + 2 * idx) = nodeLo0 ns[idx] := by
      rw [wireCircuit, query_word b hb _ (by omega)]
      simp only [show 2 + 2 * idx ≠ 0 by omega, show 2 + 2 * idx ≠ 1 by omega, ite_false,
        nodesPayloadWord, show 2 + 2 * idx - 2 = 2 * idx by omega,
        show 2 * idx / 2 = idx by omega, show 2 * idx % 2 = 0 by omega, ite_true,
        List.getElem?_eq_getElem h2]
    have hlo1 : unpackWord (wireCircuit b hb k l t i j s ns).2 (2 + 2 * idx + 1) = nodeLo1 ns[idx] := by
      rw [wireCircuit, query_word b hb _ (by omega)]
      simp only [show 2 + 2 * idx + 1 ≠ 0 by omega, show 2 + 2 * idx + 1 ≠ 1 by omega, ite_false,
        nodesPayloadWord, show 2 + 2 * idx + 1 - 2 = 2 * idx + 1 by omega,
        show (2 * idx + 1) / 2 = idx by omega, show (2 * idx + 1) % 2 = 1 by omega,
        Nat.one_ne_zero, ite_false, List.getElem?_eq_getElem h2]
    have hhi : decide ((hiMaskOf ns / 2 ^ idx) % 2 = 1) = nodeHi ns[idx] := by
      rw [hiMaskOf_bit ns h2]
      unfold nodeHiBit
      cases nodeHi ns[idx] <;> decide
    rw [hlo0, hlo1, hhi, mkNodeWords_eta]

theorem frame_siteQuery (s : Site) (xs : List Node) (hlen : xs.length = (parents s).length) :
    frame (siteQuery s xs) = some (s, xs) := by
  cases s with
  | bgsLeafChain pos layer owner leaf step =>
    simp only [parents_length_bgsLeafChain] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.bgsLeafChain pos layer owner leaf step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_GUARD layer.val (bgsWord1 pos.val 0 owner.val)
        leaf.val BGS_L step.val [x] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer.val leaf.val BGS_L step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hlf4096 : leaf.val < 4096 := lt_trans leaf.isLt (by decide)
    have hst128 : step.val < 128 := lt_of_lt_of_le step.isLt (le_trans (circuit_bgsCap_le_nine _) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_GUARD layer.val leaf.val BGS_L step.val (hiMaskOf [x])
      (by decide) (by decide) hlay16 hlf4096 (by decide) hst128 (hiMaskOf_lt_24 (ns := [x]) (by simp))
    have hns : extractNodes q (hiMaskOf [x]) 1 = [x] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    have hst' : step.val < bgsCap 5 := step.isLt
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
      KIND_BGS_GUARD, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, BGS_L,
      show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide,
      layer.isLt, pos.isLt, owner.isLt, leaf.isLt, hst',
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | bgsLeaf pos layer owner leaf =>
    rw [parents_length_bgsLeaf] at hlen
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hlf4096 : leaf.val < 4096 := lt_trans leaf.isLt (by decide)
    by_cases hlast : layer.val + 1 < BGS_R
    · simp only [hlast, ↓reduceIte] at hlen
      rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
      generalize hq_def : siteQuery (.bgsLeaf pos layer owner leaf) [x0, x1] = q
      have hsq : q = wireCircuit 1 (by decide) KIND_BGS_LEAF layer.val (bgsWord1 pos.val 0 owner.val)
          leaf.val 0 0 [x0, x1] := by
        rw [← hq_def]; simp [siteQuery, hlast, wireBgsLeaf]
      have hw0 : unpackWord q.2 0 =
          packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0, x1]) := by
        rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
      have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
        rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hbw.1
      have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0, x1])
        (by decide) (by decide) hlay16 hlf4096 (by decide) (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
      have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
        rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
      unfold frame
      dsimp only at hf ⊢
      rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
      unfold frameFromFields
      simp only [hlast, hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
        KIND_BGS_LEAF, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD,
        show ¬ (4 = 0) by decide, show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide,
        show ¬ (4 = 3) by decide,
        layer.isLt, pos.isLt, owner.isLt, leaf.isLt,
        ↓reduceIte, ↓reduceDIte, Fin.eta]
      exact if_pos ⟨hq_def.symm, by simp [parents_length_bgsLeaf, hlast]⟩
    · simp only [hlast, ↓reduceIte] at hlen
      rcases List.length_eq_one_iff.mp hlen with ⟨x0, rfl⟩
      generalize hq_def : siteQuery (.bgsLeaf pos layer owner leaf) [x0] = q
      have hsq : q = wireCircuit 1 (by decide) KIND_BGS_LEAF layer.val (bgsWord1 pos.val 0 owner.val)
          leaf.val 0 0 [x0] := by
        rw [← hq_def]; simp [siteQuery, hlast, wireBgsLeaf]
      have hw0 : unpackWord q.2 0 =
          packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0]) := by
        rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
      have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
        rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hbw.1
      have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0])
        (by decide) (by decide) hlay16 hlf4096 (by decide) (by decide) (hiMaskOf_lt_24 (ns := [x0]) (by simp))
      have hns : extractNodes q (hiMaskOf [x0]) 1 = [x0] := by
        rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0] (by simp)
      unfold frame
      dsimp only at hf ⊢
      rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
      unfold frameFromFields
      simp only [hlast, hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
        KIND_BGS_LEAF, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD,
        show ¬ (4 = 0) by decide, show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide,
        show ¬ (4 = 3) by decide,
        layer.isLt, pos.isLt, owner.isLt, leaf.isLt,
        ↓reduceIte, ↓reduceDIte, Fin.eta]
      exact if_pos ⟨hq_def.symm, by simp [parents_length_bgsLeaf, hlast]⟩
  | bgsEdgeChain pos layer owner depth nodeIdx step =>
    simp only [parents_length_bgsEdgeChain] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.bgsEdgeChain pos layer owner depth nodeIdx step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_GUARD layer.val (bgsWord1 pos.val 0 owner.val)
        nodeIdx.val depth.val step.val [x] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer.val nodeIdx.val depth.val step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hdne : depth.val ≠ BGS_L := by have := depth.isLt; unfold BGS_L at *; omega
    have hni4096 : nodeIdx.val < 4096 := by
      have h1 := nodeIdx.isLt
      have h2 := depth.isLt
      have h3 : depth.val + 1 ≤ 6 := by unfold BGS_L at h2; omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3) (by decide))
    have hd32 : depth.val < 32 := lt_trans depth.isLt (by decide)
    have hst128 : step.val < 128 := lt_of_lt_of_le step.isLt (le_trans (circuit_bgsCap_le_nine _) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_GUARD layer.val nodeIdx.val depth.val step.val (hiMaskOf [x])
      (by decide) (by decide) hlay16 hni4096 hd32 hst128 (hiMaskOf_lt_24 (ns := [x]) (by simp))
    have hns : extractNodes q (hiMaskOf [x]) 1 = [x] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2, hdne,
      KIND_BGS_GUARD, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT,
      show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide,
      layer.isLt, pos.isLt, owner.isLt, depth.isLt, nodeIdx.isLt, step.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | bgsNode pos layer owner depth idx =>
    simp only [parents_length_bgsNode] at hlen
    rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
    generalize hq_def : siteQuery (.bgsNode pos layer owner depth idx) [x0, x1] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_NODE layer.val (bgsWord1 pos.val 0 owner.val)
        idx.val depth.val 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer.val idx.val depth.val 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 : depth.val ≤ 6 := by have := depth.isLt; unfold BGS_L at *; omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h2) (by decide))
    have hd32 : depth.val < 32 := lt_trans depth.isLt (by decide)
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_NODE layer.val idx.val depth.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) hlay16 hidx4096 hd32 (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
      KIND_BGS_NODE, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD, KIND_BGS_LEAF,
      show ¬ (5 = 0) by decide, show ¬ (5 = 1) by decide, show ¬ (5 = 2) by decide,
      show ¬ (5 = 3) by decide, show ¬ (5 = 4) by decide,
      layer.isLt, pos.isLt, owner.isLt, depth.isLt, idx.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | bgsMerkle pos h idx =>
    simp only [parents_length_bgsMerkle] at hlen
    rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
    generalize hq_def : siteQuery (.bgsMerkle pos h idx) [x0, x1] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos.val 0 0)
        idx.val h.val 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_MERKLE 0 idx.val h.val 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt (by decide : 0 < BGS_O_MID)
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 0 := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 : BGS_U - 1 - h.val ≤ 6 := by unfold BGS_U; omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h2) (by decide))
    have hh32 : h.val < 32 := lt_trans h.isLt (by decide)
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_MERKLE 0 idx.val h.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (by decide) hidx4096 hh32 (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
      KIND_BGS_MERKLE, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD, KIND_BGS_LEAF, KIND_BGS_NODE,
      show ¬ (6 = 0) by decide, show ¬ (6 = 1) by decide, show ¬ (6 = 2) by decide,
      show ¬ (6 = 3) by decide, show ¬ (6 = 4) by decide, show ¬ (6 = 5) by decide,
      pos.isLt, h.isLt, idx.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | htF l tree leaf chain step =>
    simp only [parents_length_htF] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.htF l tree leaf chain step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_F_HT l.val tree.val leaf.val chain.val step.val [x] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_F_HT l.val leaf.val chain.val step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
    have hlf4096 : leaf.val < 4096 :=
      lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
    have hch32 : chain.val < 32 := by have := chain.isLt; have := circuit_htL_le_24 l.val; omega
    have hst128 : step.val < 128 := by have := step.isLt; have := htW_sub_one_le_79 l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_F_HT l.val leaf.val chain.val step.val (hiMaskOf [x])
      (by decide) (by decide) hl16 hlf4096 hch32 hst128 (hiMaskOf_lt_24 (ns := [x]) (by simp))
    have hns : extractNodes q (hiMaskOf [x]) 1 = [x] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_F_HT, l.isLt, tree.isLt, leaf.isLt, chain.isLt, step.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | htLeaf l tree leaf =>
    simp only [parents_length_htLeaf] at hlen
    generalize hq_def : siteQuery (.htLeaf l tree leaf) xs = q
    have hsq : q = wireCircuit (htWotsLeafBlocks l.val) (one_le_htWotsLeafBlocks l.val) KIND_WOTS_LEAF l.val tree.val leaf.val 0 0 xs := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF l.val leaf.val 0 0 (hiMaskOf xs) := by
      rw [hsq]; exact wireCircuit_word0 _ _ _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
    have hlf4096 : leaf.val < 4096 :=
      lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
    have hxs24 : xs.length ≤ 24 := by
      rw [hlen]; have := circuit_htL_le_24 l.val; have := htLeafArity_le_htL l.val leaf.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_WOTS_LEAF l.val leaf.val 0 0 (hiMaskOf xs)
      (by decide) (by decide) hl16 hlf4096 (by decide) (by decide) (hiMaskOf_lt_24 hxs24)
    have hns : extractNodes q (hiMaskOf xs) (htLeafArity l.val leaf.val) = xs := by
      rw [hsq]
      have h := extractNodes_wireCircuit _ (one_le_htWotsLeafBlocks l.val) KIND_WOTS_LEAF l.val tree.val leaf.val 0 0 xs
        (by rw [hlen]; have := htWotsLeafBlocks_words l.val; have := htLeafArity_le_htL l.val leaf.val; omega)
      rwa [hlen] at h
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_WOTS_LEAF, KIND_F_HT, show ¬ (1 = 0) by decide,
      l.isLt, tree.isLt, leaf.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, by rw [hlen, parents_length_htLeaf]⟩
  | htH l tree h idx =>
    simp only [parents_length_htH] at hlen
    rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
    generalize hq_def : siteQuery (.htH l tree h idx) [x0, x1] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_H_HT l.val tree.val idx.val h.val 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_H_HT l.val idx.val h.val 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 := htHeight_le_ten l.val
      have h3 : htHeight l.val - 1 - h.val ≤ 10 := by omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3) (by decide))
    have hh32 : h.val < 32 := by have := h.isLt; have := htHeight_le_ten l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_H_HT l.val idx.val h.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) hl16 hidx4096 hh32 (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_H_HT, KIND_F_HT, KIND_WOTS_LEAF, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
      l.isLt, tree.isLt, h.isLt, idx.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩

theorem siteQuery_inj {s1 s2 : Site} {xs1 xs2 : List Node}
    (h1 : xs1.length = (parents s1).length) (h2 : xs2.length = (parents s2).length)
    (heq : siteQuery s1 xs1 = siteQuery s2 xs2) :
    s1 = s2 ∧ xs1 = xs2 := by
  have h := frame_siteQuery s1 xs1 h1
  rw [heq, frame_siteQuery s2 xs2 h2] at h
  injection h with hp
  exact Prod.mk.inj hp.symm

/-! ### Per-Site Label Reductions (`CONTRACT_2899.md` §2) -/

/-- The 129-bit wire label every consumer derives from the raw 256-bit answer of site `s`:
    `step1NodeOf` (`141·2^121`: BGS leaf-guard step `0`, WOTS step `0`), `chainNodeOf` (`134·2^121`:
    every other guard step, BGS edge guards, BGS leaves, BGS internal tree nodes, WOTS steps `≥ 1`),
    `merkleNodeOf` (`134·2^120`: BGS owner roots, BGS forest Merkle nodes, WOTS leaves, HT Merkle nodes). -/
def siteRed : Site → BitVec 256 → Node
  | .bgsLeafChain _ _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .bgsLeaf .. => chainNodeOf
  | .bgsEdgeChain .. => chainNodeOf
  | .bgsNode _ _ _ depth _ => if depth.val = 0 then merkleNodeOf else chainNodeOf
  | .bgsMerkle .. => merkleNodeOf
  | .htF _ _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .htLeaf .. => merkleNodeOf
  | .htH .. => merkleNodeOf

theorem guardRed_leaf_zero (a : BitVec 256) : guardRed BGS_L 0 a = step1NodeOf a := by
  simp [guardRed]

theorem guardRed_leaf_succ (k : Nat) (a : BitVec 256) : guardRed BGS_L (k + 1) a = chainNodeOf a := by
  simp [guardRed]

theorem guardRed_edge {d : Nat} (hd : d < BGS_L) (st : Nat) (a : BitVec 256) :
    guardRed d st a = chainNodeOf a := by
  simp [guardRed, show d ≠ BGS_L by omega]

/-- The leaf-guard step reduction is the site reduction of `bgsLeafChain`. -/
theorem siteRed_bgsLeafChain (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
    (leaf : Fin BGS_T) (step : Fin (bgsCap BGS_L)) (a : BitVec 256) :
    siteRed (.bgsLeafChain pos layer owner leaf step) a = guardRed BGS_L step.val a := by
  unfold siteRed guardRed; by_cases h : step.val = 0 <;> simp [h]

/-- The edge-guard step reduction is the site reduction of `bgsEdgeChain`. -/
theorem siteRed_bgsEdgeChain (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID)
    (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ (depth.val + 1))) (step : Fin (bgsCap depth.val))
    (a : BitVec 256) :
    siteRed (.bgsEdgeChain pos layer owner depth nodeIdx step) a = guardRed depth.val step.val a := by
  rw [guardRed_edge depth.isLt]; rfl

/-- The WOTS step reduction is the site reduction of `htF`. -/
theorem siteRed_htF_eq_chainRed (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1)) (a : BitVec 256) :
    siteRed (.htF l tree leaf ci step) a = chainRed step.val a := by
  unfold siteRed chainRed; by_cases h : step.val = 0 <;> simp [h]

theorem chainRed_zero (a : BitVec 256) : chainRed 0 a = step1NodeOf a := by simp [chainRed]

theorem chainRed_succ (k : Nat) (a : BitVec 256) : chainRed (k + 1) a = chainNodeOf a := by
  simp [chainRed]

/-! ### PRF Query Framing (`TAG_PRF`) -/

/-- Pack two 128-bit PRF seeds into a 256-bit oracle answer (`lo` in bits `0..127`, `hi` in `128..255`). -/
def combinePrfAns (lo hi : BitVec 128) : BitVec 256 :=
  hi ++ lo

@[simp] theorem extractLo_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [combinePrfAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
    hi', decide_true, Bool.true_and, ↓reduceIte]

@[simp] theorem extractHi_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 128 128 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [combinePrfAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi',
    decide_true, Bool.true_and, show ¬ (128 + i < 128) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- Canonical `wirePrf` query that generates step-0 seed `s`. -/
def seedPrfQuery (skSeed : BitVec 128) : Seed → Query
  | .bgs pos layer owner leaf => wireBgsPrf pos.val 0 layer.val owner.val (leaf.val / 2) skSeed
  | .ht l tree leaf chain => wirePrfHt l.val tree.val leaf.val (chain.val / 2) skSeed

/-- Helper for `prfFrame` taking already-extracted header fields. -/
def prfFrameFromFields (skSeed : BitVec 128) (q : Query) (kind layer word1 idx1 idx2 : Nat) :
    Option (Seed × Option Seed) :=
  if kind = 1 then
    let pos := word1 % 2 ^ 40
    let bkt := (word1 / 2 ^ 40) % 2 ^ 8
    let owner := word1 / 2 ^ 48
    if hlay : layer < BGS_R then
      if hpos : pos < 2 ^ H_TOTAL then
        if hbkt : bkt = 0 then
          if hown : owner < BGS_O_MID then
            if hp : idx1 < BGS_T / 2 then
              if q = wireBgsPrf pos 0 layer owner idx1 skSeed then
                some (.bgs ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨2 * idx1, by unfold BGS_T at *; omega⟩,
                  some (.bgs ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨2 * idx1 + 1, by unfold BGS_T at *; omega⟩))
              else none
            else none
          else none
        else none
      else none
    else none
  else if kind = 0 then
    if hl : layer < D_LAYERS then
      if htr : word1 < 2 ^ htTreeBits layer then
        if hlf : idx1 < 2 ^ htHeight layer then
          if hp : idx2 < (htL layer + 1) / 2 then
            if q = wirePrfHt layer word1 idx1 idx2 skSeed then
              let s0 : Seed := .ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2, by dsimp only; omega⟩
              let s1 : Option Seed :=
                if h1 : 2 * idx2 + 1 < htL layer then
                  some (.ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2 + 1, h1⟩)
                else none
              some (s0, s1)
            else none
          else none
        else none
      else none
    else none
  else none

/-- Decidable inverse of `wireBgsPrf` / `wirePrfHt`: recovers the 1 or 2 `Seed`s answered by `q`. -/
def prfFrame (skSeed : BitVec 128) (q : Query) : Option (Seed × Option Seed) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  prfFrameFromFields skSeed q ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) w1
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 32)

theorem prfFrame_wireBgsPrf (skSeed : BitVec 128)
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) (pair : Fin (BGS_T / 2)) :
    prfFrame skSeed (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed) =
      some (.bgs pos layer owner ⟨2 * pair.val, by have := pair.isLt; unfold BGS_T at *; omega⟩,
        some (.bgs pos layer owner ⟨2 * pair.val + 1, by have := pair.isLt; unfold BGS_T at *; omega⟩)) := by
  generalize hq_def : wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 = packHdr0 TAG_PRF 1 layer.val pair.val 0 0 0 := by
    rw [← hq_def, wireBgsPrf, wirePrf, query_word 1 (by decide) _ (by decide)]; rfl
  have hbw := bgsWord1_of_fields pos.isLt owner.isLt
  have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
    rw [← hq_def, wireBgsPrf, wirePrf, query_word 1 (by decide) _ (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
  have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
  have hp4096 : pair.val < 4096 := lt_trans pair.isLt (by decide)
  have hf := packHdr0_fields_extract TAG_PRF 1 layer.val pair.val 0 0 0
    (by decide) (by decide) hlay16 hp4096 (by decide) (by decide) (by decide)
  unfold prfFrame
  dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameFromFields
  simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, layer.isLt, pos.isLt, owner.isLt, pair.isLt,
    hq_def.symm, ↓reduceIte, ↓reduceDIte, Fin.eta]

theorem prfFrame_wirePrfHt (skSeed : BitVec 128)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    prfFrame skSeed (wirePrfHt l.val tree.val leaf.val pair.val skSeed) =
      some (.ht l tree leaf ⟨2 * pair.val, by omega⟩,
        if h1 : 2 * pair.val + 1 < htL l.val then
          some (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩)
        else none) := by
  generalize hq_def : wirePrfHt l.val tree.val leaf.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 = packHdr0 TAG_PRF 0 l.val leaf.val pair.val 0 0 := by
    rw [← hq_def, wirePrfHt, wirePrf, query_word 1 (by decide) _ (by decide)]; rfl
  have htr64 : tree.val < 2 ^ 64 :=
    lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_28 l.val) (by decide)))
  have hw1 : (unpackWord q.2 1).toNat = tree.val := by
    rw [← hq_def, wirePrfHt, wirePrf, query_word 1 (by decide) _ (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
  have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
  have hlf4096 : leaf.val < 4096 :=
    lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
  have hp32 : pair.val < 32 := by have := pair.isLt; have := circuit_htL_le_24 l.val; omega
  have hf := packHdr0_fields_extract TAG_PRF 0 l.val leaf.val pair.val 0 0
    (by decide) (by decide) hl16 hlf4096 hp32 (by decide) (by decide)
  unfold prfFrame
  dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameFromFields
  simp only [Nat.zero_ne_one, l.isLt, tree.isLt, leaf.isLt, pair.isLt,
    hq_def.symm, ↓reduceIte, ↓reduceDIte, Fin.eta]

theorem wirePrf_of_prfFrame {skSeed : BitVec 128} {q : Query} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (s0, os1)) :
    q = seedPrfQuery skSeed s0 ∧ (∀ s1, os1 = some s1 → q = seedPrfQuery skSeed s1) := by
  unfold prfFrame prfFrameFromFields at hf
  dsimp only at hf
  by_cases hk1 : (unpackWord q.2 0).toNat / 2 ^ 8 % 16 = 1
  · rw [if_pos hk1] at hf
    generalize hpos_def : (unpackWord q.2 1).toNat % 2 ^ 40 = pos at hf
    generalize hbkt_def : (unpackWord q.2 1).toNat / 2 ^ 40 % 2 ^ 8 = bkt at hf
    generalize hown_def : (unpackWord q.2 1).toNat / 2 ^ 48 = owner at hf
    generalize hlay_def : (unpackWord q.2 0).toNat / 2 ^ 12 % 16 = layer at hf
    generalize hpair_def : (unpackWord q.2 0).toNat / 2 ^ 16 % 4096 = pair at hf
    by_cases hlay : layer < BGS_R
    · rw [dif_pos hlay] at hf
      by_cases hpos : pos < 2 ^ H_TOTAL
      · rw [dif_pos hpos] at hf
        by_cases hbkt : bkt = 0
        · rw [dif_pos hbkt] at hf
          by_cases hown : owner < BGS_O_MID
          · rw [dif_pos hown] at hf
            by_cases hp : pair < BGS_T / 2
            · rw [dif_pos hp] at hf
              by_cases hq : q = wireBgsPrf pos 0 layer owner pair skSeed
              · rw [if_pos hq] at hf
                injection hf with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                refine ⟨?_, ?_⟩
                · dsimp only [seedPrfQuery]; rw [show 2 * pair / 2 = pair by omega]; exact hq
                · intro s1 hs1
                  injection hs1 with hs1'
                  subst hs1'
                  dsimp only [seedPrfQuery]; rw [show (2 * pair + 1) / 2 = pair by omega]; exact hq
              · rw [if_neg hq] at hf; cases hf
            · rw [dif_neg hp] at hf; cases hf
          · rw [dif_neg hown] at hf; cases hf
        · rw [dif_neg hbkt] at hf; cases hf
      · rw [dif_neg hpos] at hf; cases hf
    · rw [dif_neg hlay] at hf; cases hf
  · rw [if_neg hk1] at hf
    by_cases hk0 : (unpackWord q.2 0).toNat / 2 ^ 8 % 16 = 0
    · rw [if_pos hk0] at hf
      generalize hl_def : (unpackWord q.2 0).toNat / 2 ^ 12 % 16 = layer at hf
      generalize htr_def : (unpackWord q.2 1).toNat = tree at hf
      generalize hlf_def : (unpackWord q.2 0).toNat / 2 ^ 16 % 4096 = leaf at hf
      generalize hp_def : (unpackWord q.2 0).toNat / 2 ^ 28 % 32 = pair at hf
      by_cases hl : layer < D_LAYERS
      · rw [dif_pos hl] at hf
        by_cases htr : tree < 2 ^ htTreeBits layer
        · rw [dif_pos htr] at hf
          by_cases hlf : leaf < 2 ^ htHeight layer
          · rw [dif_pos hlf] at hf
            by_cases hp : pair < (htL layer + 1) / 2
            · rw [dif_pos hp] at hf
              by_cases hq : q = wirePrfHt layer tree leaf pair skSeed
              · rw [if_pos hq] at hf
                injection hf with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                refine ⟨?_, ?_⟩
                · dsimp only [seedPrfQuery]; rw [show 2 * pair / 2 = pair by omega]; exact hq
                · intro s1 hs1
                  by_cases h1 : 2 * pair + 1 < htL layer
                  · rw [dif_pos h1] at hs1
                    injection hs1 with hs1'
                    subst hs1'
                    dsimp only [seedPrfQuery]; rw [show (2 * pair + 1) / 2 = pair by omega]; exact hq
                  · rw [dif_neg h1] at hs1; cases hs1
              · rw [if_neg hq] at hf; cases hf
            · rw [dif_neg hp] at hf; cases hf
          · rw [dif_neg hlf] at hf; cases hf
        · rw [dif_neg htr] at hf; cases hf
      · rw [dif_neg hl] at hf; cases hf
    · rw [if_neg hk0] at hf; cases hf

theorem queryTag_eq_prf_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hf : prfFrame skSeed q = some res) :
    queryTag q = TAG_PRF := by
  rcases res with ⟨s0, os1⟩
  rw [(wirePrf_of_prfFrame hf).1]
  cases s0 with
  | bgs => simp only [seedPrfQuery, queryTag_wireBgsPrf]
  | ht => simp only [seedPrfQuery, queryTag_wirePrfHt]

theorem prfFrame_eq_none_of_frame {skSeed : BitVec 128} {q : Query} {res : Site × List Node}
    (hf : frame q = some res) :
    prfFrame skSeed q = none := by
  cases hp : prfFrame skSeed q with
  | none => rfl
  | some r =>
    exfalso
    have h0 := queryTag_eq_zero_of_frame hf
    have h1 := queryTag_eq_prf_of_prfFrame hp
    rw [h0] at h1
    simp [TAG_CIRCUIT, TAG_PRF] at h1

theorem frame_eq_none_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hp : prfFrame skSeed q = some res) :
    frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some r =>
    exfalso
    have h0 := queryTag_eq_zero_of_frame hf
    have h1 := queryTag_eq_prf_of_prfFrame hp
    rw [h0] at h1
    simp [TAG_CIRCUIT, TAG_PRF] at h1

/-! ### 3. Planted Assignment, Circuit Overlay, and Honest Agreement -/

/-- Planted circuit values: 128-bit step-0 PRF seeds and the full 256-bit answer of every site. -/
structure CircuitVals where
  sv : Seed → BitVec 128
  av : Site → BitVec 256

/-- EXT-PAD: there are no public zero sites any more (every HT leaf `≥ htN l` is a hashed secret pad leaf,
    `Scheme.padLeafM`). Kept, constantly `false`, so `CircuitVals.raw` keeps its shape for downstream `simp` sets. -/
def zeroSite : Site → Bool := fun _ => false

/-- The raw 256-bit value a consumer sees at site `s`: the planted answer (EXT-PAD: at every site). -/
def CircuitVals.raw (v : CircuitVals) (s : Site) : BitVec 256 := if zeroSite s then 0 else v.av s

theorem CircuitVals.raw_of_not_zero (v : CircuitVals) {s : Site} (hs : zeroSite s = false) :
    v.raw s = v.av s := by simp [CircuitVals.raw, hs]

@[simp] theorem zeroSite_eq_false (s : Site) : zeroSite s = false := rfl

/-- EXT-PAD: every raw site value is the planted answer. -/
@[simp] theorem CircuitVals.raw_eq (v : CircuitVals) (s : Site) : v.raw s = v.av s := rfl

@[simp] theorem zeroSite_htLeaf (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) : zeroSite (.htLeaf l tree leaf) = false := rfl

@[simp] theorem raw_bgsLeafChain (v : CircuitVals) (pos layer owner leaf step) :
    v.raw (.bgsLeafChain pos layer owner leaf step) = v.av (.bgsLeafChain pos layer owner leaf step) := rfl
@[simp] theorem raw_bgsLeaf (v : CircuitVals) (pos layer owner leaf) :
    v.raw (.bgsLeaf pos layer owner leaf) = v.av (.bgsLeaf pos layer owner leaf) := rfl
@[simp] theorem raw_bgsEdgeChain (v : CircuitVals) (pos layer owner depth nodeIdx step) :
    v.raw (.bgsEdgeChain pos layer owner depth nodeIdx step) =
      v.av (.bgsEdgeChain pos layer owner depth nodeIdx step) := rfl
@[simp] theorem raw_bgsNode (v : CircuitVals) (pos layer owner depth idx) :
    v.raw (.bgsNode pos layer owner depth idx) = v.av (.bgsNode pos layer owner depth idx) := rfl
@[simp] theorem raw_bgsMerkle (v : CircuitVals) (pos h idx) :
    v.raw (.bgsMerkle pos h idx) = v.av (.bgsMerkle pos h idx) := rfl
@[simp] theorem raw_htF (v : CircuitVals) (l tree leaf chain step) :
    v.raw (.htF l tree leaf chain step) = v.av (.htF l tree leaf chain step) := rfl
@[simp] theorem raw_htH' (v : CircuitVals) (l tree h idx) :
    v.raw (.htH l tree h idx) = v.av (.htH l tree h idx) := rfl
theorem raw_htLeaf_present (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (hlf : leaf.val < htN l.val) :
    v.raw (.htLeaf l tree leaf) = v.av (.htLeaf l tree leaf) := by
  simp [CircuitVals.raw, hlf]
theorem raw_htLeaf_pad (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) :
    v.raw (.htLeaf l tree leaf) = v.av (.htLeaf l tree leaf) := rfl

/-- 129-bit node value carried on wire label `u` (the site-specific reduction of its raw value). -/
def labelNode (v : CircuitVals) : Label → Node
  | .inl s => seedNode (v.sv s)
  | .inr s => siteRed s (v.raw s)

@[simp] theorem labelNode_inr (v : CircuitVals) (s : Site) : labelNode v (.inr s) = siteRed s (v.raw s) := rfl

theorem merkleNodeOf_zero : merkleNodeOf (0 : BitVec 256) = 0 := by
  apply BitVec.eq_of_toNat_eq; rw [merkleNodeOf_toNat]; simp

/-- The honest merged `H_wots` input pair `(left, right)` of WOTS leaf `w`. -/
def honestMsgPair (v : CircuitVals) (w : WotsLeaf) : Node × Node :=
  (labelNode v (.inr (honestMsgChild w 0)), labelNode v (.inr (honestMsgChild w 1)))

/-- Children of the merged forest root at `pos` (`bgsMerkle pos (u - 2) 0/1`): the layer-0 `H_wots` input. -/
def forestChildren (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) : Node × Node :=
  (labelNode v (.inr (bgsMerkleSite pos (BGS_U - 1) 0 (by decide) (by decide))),
   labelNode v (.inr (bgsMerkleSite pos (BGS_U - 1) 1 (by decide) (by decide))))

/-- Children of the merged root of HT tree `(l, tree)` (`l < 3`): the two half roots. -/
def htTreeChildren (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) : Node × Node :=
  (labelNode v (.inr (htTreeLabel l tree (htHeight l.val - 1) 0 (Nat.sub_le _ _)
      (by have := htHeight_pos l.val; rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide))),
   labelNode v (.inr (htTreeLabel l tree (htHeight l.val - 1) 1 (Nat.sub_le _ _)
      (by have := htHeight_pos l.val; rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide))))


theorem honestMsgPair_wotsLeafOfPos_zero (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) :
    honestMsgPair v (wotsLeafOfPos ⟨0, by decide⟩ pos) = forestChildren v pos := by
  have hp : (⟨htTree 0 pos.val * 512 + htLeaf 0 pos.val, by
      have := htTree_zero_mul_add_leaf pos.val; rw [this]; exact pos.isLt⟩ : Fin (2 ^ H_TOTAL)) = pos :=
    Fin.ext (htTree_zero_mul_add_leaf pos.val)
  have hc : ∀ b : Fin 2, honestMsgChild (wotsLeafOfPos ⟨0, by decide⟩ pos) b =
      bgsMerkleSite pos (BGS_U - 1) b.val (by decide) (by have := b.isLt; simpa [BGS_U] using this) := by
    intro b
    unfold honestMsgChild wotsLeafOfPos
    dsimp only [↓reduceDIte]
    exact congrArg (fun p => bgsMerkleSite p (BGS_U - 1) b.val (by decide)
      (by have := b.isLt; simpa [BGS_U] using this)) hp
  unfold honestMsgPair forestChildren
  rw [hc 0, hc 1]; rfl

theorem honestMsgPair_wotsLeafOfPos_succ (v : CircuitVals) (l : Nat) (hl : l < 3) (pos : Fin (2 ^ H_TOTAL)) :
    honestMsgPair v (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ pos) =
      htTreeChildren v ⟨l, by unfold D_LAYERS; omega⟩
        ⟨htTree l pos.val, htTree_lt l (by unfold D_LAYERS; omega) pos.isLt⟩ := by
  have hc : ∀ b : Fin 2, honestMsgChild (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ pos) b =
      htTreeLabel ⟨l, by unfold D_LAYERS; omega⟩ ⟨htTree l pos.val, htTree_lt l (by unfold D_LAYERS; omega) pos.isLt⟩
        (htHeight l - 1) b.val (Nat.sub_le _ _)
        (by have := htHeight_pos l; have := b.isLt
            rw [show htHeight l - (htHeight l - 1) = 1 by omega]; simpa using this) := by
    intro b
    unfold honestMsgChild wotsLeafOfPos
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    congr 1
    exact Fin.ext (htTree_succ_mul_add_leaf l hl pos.val)
  unfold honestMsgPair htTreeChildren
  rw [hc 0, hc 1]; rfl

/-- Canonical wire query at circuit site `s` when fed planted parent values from `v`. -/
def canonicalQuery (v : CircuitVals) (s : Site) : Query :=
  siteQuery s ((parents s).map (labelNode v))

/-- Overlay planted PRF seeds and canonical circuit site answers on top of `base`. -/
def circuitOverlay (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (q : Query) : BitVec 256 :=
  match prfFrame skSeed q with
  | some (s0, some s1) => combinePrfAns (v.sv s0) (v.sv s1)
  | some (s0, none)    => combinePrfAns (v.sv s0) ((base q).extractLsb' 128 128)
  | none =>
    match frame q with
    | some (s, xs) =>
      if xs = (parents s).map (labelNode v) then
        v.av s
      else
        base q
    | none => base q

theorem circuitOverlay_of_prfFrame_some {base : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {q : Query} {s0 s1 : Seed} (h : prfFrame skSeed q = some (s0, some s1)) :
    circuitOverlay base skSeed v q = combinePrfAns (v.sv s0) (v.sv s1) := by
  unfold circuitOverlay; rw [h]

theorem circuitOverlay_of_prfFrame_none {base : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {q : Query} {s0 : Seed} (h : prfFrame skSeed q = some (s0, none)) :
    circuitOverlay base skSeed v q = combinePrfAns (v.sv s0) ((base q).extractLsb' 128 128) := by
  unfold circuitOverlay; rw [h]

theorem circuitOverlay_of_frame_canonical {base : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {q : Query} {s : Site} (hfr : frame q = some (s, (parents s).map (labelNode v))) :
    circuitOverlay base skSeed v q = v.av s := by
  have hprf : prfFrame skSeed q = none := prfFrame_eq_none_of_frame hfr
  unfold circuitOverlay; rw [hprf, hfr]; dsimp only; rw [if_pos rfl]

theorem circuitOverlay_prf_bgs (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) (pair : Fin (BGS_T / 2)) :
    circuitOverlay base skSeed v (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed) =
      combinePrfAns (v.sv (.bgs pos layer owner ⟨2 * pair.val, by have := pair.isLt; unfold BGS_T at *; omega⟩))
                    (v.sv (.bgs pos layer owner ⟨2 * pair.val + 1, by have := pair.isLt; unfold BGS_T at *; omega⟩)) :=
  circuitOverlay_of_prfFrame_some (prfFrame_wireBgsPrf skSeed pos layer owner pair)

theorem circuitOverlay_prf_ht_lo (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    (circuitOverlay base skSeed v (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩) := by
  have hpf := prfFrame_wirePrfHt skSeed l tree leaf pair
  by_cases h1 : 2 * pair.val + 1 < htL l.val
  · rw [dif_pos h1] at hpf
    rw [circuitOverlay_of_prfFrame_some hpf, extractLo_combinePrfAns]
  · rw [dif_neg h1] at hpf
    rw [circuitOverlay_of_prfFrame_none hpf, extractLo_combinePrfAns]

theorem circuitOverlay_prf_ht_hi (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) (h1 : 2 * pair.val + 1 < htL l.val) :
    (circuitOverlay base skSeed v (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩) := by
  have hpf := prfFrame_wirePrfHt skSeed l tree leaf pair
  rw [dif_pos h1] at hpf
  rw [circuitOverlay_of_prfFrame_some hpf, extractHi_combinePrfAns]

theorem circuitOverlay_canonicalQuery (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (s : Site) :
    circuitOverlay base skSeed v (canonicalQuery v s) = v.av s :=
  circuitOverlay_of_frame_canonical (frame_siteQuery s _ (List.length_map _))

theorem circuitOverlay_noncanonical (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} {s : Site} {xs : List Node}
    (hfr : frame q = some (s, xs)) (hne : xs ≠ (parents s).map (labelNode v)) :
    circuitOverlay base skSeed v q = base q := by
  have hprf : prfFrame skSeed q = none := prfFrame_eq_none_of_frame hfr
  unfold circuitOverlay
  rw [hprf, hfr]; dsimp only; rw [if_neg hne]

theorem circuitOverlay_other_tag (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} (h0 : queryTag q ≠ TAG_CIRCUIT) (h1 : queryTag q ≠ TAG_PRF) :
    circuitOverlay base skSeed v q = base q := by
  have hprf : prfFrame skSeed q = none := by
    cases hp : prfFrame skSeed q with
    | none => rfl
    | some r => exact absurd (queryTag_eq_prf_of_prfFrame hp) h1
  have hfr : frame q = none := by
    cases hf : frame q with
    | none => rfl
    | some r => exact absurd (queryTag_eq_zero_of_frame hf) h0
  unfold circuitOverlay
  rw [hprf, hfr]

/-- Predicate asserting that oracle `h` agrees with planted circuit values `(skSeed, v)`
    on all canonical PRF and circuit queries. -/
structure AgreesOnCircuit (h : Hash) (skSeed : BitVec 128) (v : CircuitVals) : Prop where
  prfBgsLo : ∀ (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) (pair : Fin (BGS_T / 2)),
    (h (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.bgs pos layer owner ⟨2 * pair.val, by have := pair.isLt; unfold BGS_T at *; omega⟩)
  prfBgsHi : ∀ (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_O_MID) (pair : Fin (BGS_T / 2)),
    (h (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.bgs pos layer owner ⟨2 * pair.val + 1, by have := pair.isLt; unfold BGS_T at *; omega⟩)
  prfHtLo : ∀ (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)),
    (h (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩)
  prfHtHi : ∀ (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)) (h1 : 2 * pair.val + 1 < htL l.val),
    (h (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩)
  site : ∀ s : Site, h (canonicalQuery v s) = v.av s

theorem circuitOverlay_agrees (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (circuitOverlay base skSeed v) skSeed v where
  prfBgsLo pos layer owner pair := by rw [circuitOverlay_prf_bgs, extractLo_combinePrfAns]
  prfBgsHi pos layer owner pair := by rw [circuitOverlay_prf_bgs, extractHi_combinePrfAns]
  prfHtLo := circuitOverlay_prf_ht_lo base skSeed v
  prfHtHi := circuitOverlay_prf_ht_hi base skSeed v
  site s := circuitOverlay_canonicalQuery base skSeed v s

/-! ### Canonical Signature Layout (`58` logical BGS nodes + per-layer HT step-1 / other / auth pieces) -/

private theorem map_finRange_succ {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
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

private theorem reverse_map_finRange_succ {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).reverse.map f =
      f ⟨n, Nat.lt_succ_self n⟩ ::
        (List.finRange n).reverse.map (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
  rw [List.map_reverse, List.map_reverse, map_finRange_succ, List.reverse_append]
  rfl

private theorem map_finRange_succ_cons {α : Type} {n : Nat} (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      f ⟨0, Nat.zero_lt_succ n⟩ ::
        (List.finRange n).map (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  rw [List.finRange_succ, List.map_cons, List.map_map]; rfl

private theorem flatMap_finRange_succ_cons {α : Type} {n : Nat} (f : Fin (n + 1) → List α) :
    (List.finRange (n + 1)).flatMap f =
      f ⟨0, Nat.zero_lt_succ n⟩ ++
        (List.finRange n).flatMap (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl

private theorem map_finRange_congr {α : Type} {n m : Nat} (hnm : n = m)
    (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ i (hn : i < n) (hm : i < m), f ⟨i, hn⟩ = g ⟨i, hm⟩) :
    (List.finRange n).map f = (List.finRange m).map g := by
  subst hnm
  apply List.map_congr_left
  intro i _; exact hfg i.val i.isLt i.isLt

private theorem div_pow_lt {n h k : Nat} (hn : n < 2 ^ h) (hk : k ≤ h) :
    n / 2 ^ k < 2 ^ (h - k) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show k + (h - k) = h by omega]
  exact hn

private theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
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

private theorem two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem siblingIdx_inj {a b : Nat} (h : siblingIdx a = siblingIdx b) : a = b := by
  unfold siblingIdx at h
  split_ifs at h <;> omega

def bgsOpenOwner (gd : GoodDigest) (s : Fin BGS_R) : Fin BGS_O_MID :=
  openOwner gd s

theorem layerCw_cap (gd : GoodDigest) (s : Nat) (j : Fin 6) : (layerCw gd s j).val ≤ bgsCap j.val :=
  validBgsCw_layerCw gd s j

/-- Canonical `5` saved edge-guard nodes `[edge_0, ..., edge_4]` of a BGS owner layer. -/
def bgsSavedEdges (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (owner : Fin BGS_O_MID) (leaf : Fin BGS_T) (cw : BgsDigits) : List Node :=
  (List.finRange BGS_L).map fun j =>
    labelNode v (bgsEdgeLabel pos s owner j
      ⟨siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)), by
        have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
          (by simpa [BGS_T, BGS_L] using leaf.isLt) (by have := j.isLt; unfold BGS_L at *; omega)
        have hexp : BGS_L - (BGS_L - 1 - j.val) = j.val + 1 := by
          have := j.isLt; unfold BGS_L at *; omega
        rwa [hexp] at h1⟩
      (bgsCap j.val - (cw ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val)
      (Nat.sub_le _ _))

/-- Canonical `6` saved signature nodes `[edge_0, ..., edge_4, leaf]` of a BGS owner layer. -/
def bgsSavedNodes (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (owner : Fin BGS_O_MID) (leaf : Fin BGS_T) (cw : BgsDigits) : List Node :=
  bgsSavedEdges v pos s owner leaf cw ++
    [labelNode v (bgsLeafLabel pos s owner leaf
      (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) (Nat.sub_le _ _))]

/-- Canonical `6` saved signature nodes of BGS layer `s` for digest `gd`. -/
noncomputable def canonicalBgsLayerNodes (v : CircuitVals) (gd : GoodDigest) (s : Fin BGS_R) : List Node :=
  bgsSavedNodes v ⟨gd.pos.toNat, gd.pos.isLt⟩ s (bgsOpenOwner gd s) (gd.leaves s) (layerCw gd s.val)

/-- Canonical `BGS_U = 4` layer-0 owner Merkle auth nodes for `uIdx` (the last one is the sibling child
    of the merged forest root). -/
def bgsMerkleAuthPath (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (uIdx : Fin BGS_O) : List Node :=
  (List.finRange BGS_U).map fun h =>
    labelNode v (.inr (bgsMerkleSite pos h.val (siblingIdx (uIdx.val / 2 ^ h.val))
      (le_of_lt h.isLt)
      (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) h.isLt)))

/-- Canonical `58` BGS-CC FTS signature nodes (layers `8 .. 0` followed by `u = 4` Merkle auth). -/
noncomputable def canonicalBgsFtsNodes (v : CircuitVals) (gd : GoodDigest) : List Node :=
  (List.finRange BGS_R).flatMap (fun k =>
    canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; unfold BGS_R at *; omega⟩) ++
  bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx

/-- Canonical `htL l` saved HT WOTS+C chain nodes for a step function `vf`. -/
def htSavedChainsOfFn (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vf : Nat → Nat) : List Node :=
  (List.finRange (htL l.val)).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))

/-- Canonical `htL l` saved HT WOTS+C chain nodes for codeword `vHt`. -/
def htSavedChains (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : List Node :=
  (List.finRange (htL l.val)).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci
      (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val)
      (Nat.sub_le _ _))

/-- Canonical HT authentication path of length `height` (`≤ htHeight l`) for leaf `leaf`. -/
def htAuthPath (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (height : Nat) (hh : height ≤ htHeight l.val) : List Node :=
  (List.finRange height).map fun lvl =>
    labelNode v (.inr (htTreeLabel l tree lvl.val (siblingIdx (leaf.val / 2 ^ lvl.val))
      (by omega) (siblingIdx_div_pow_lt leaf.isLt (by omega))))

/-- Per-layer canonical HT pieces of the wire view (`WAVE_D_2925_CONTRACT.md` §4): the step-1 node
    (chain `step1Idx`), the `htL l - 1` other chains, and the `htHeight l` auth nodes. -/
def htStep1Piece (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (cws : Fin D_LAYERS → WotsDigits)
    (l : Fin D_LAYERS) : List Node :=
  [(htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l)).getD
    (step1Idx l.val (cws l)) 0]

def htOthersPiece (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (cws : Fin D_LAYERS → WotsDigits)
    (l : Fin D_LAYERS) : List Node :=
  removeAt (step1Idx l.val (cws l))
    (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l))

def htAuthPiece (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) : List Node :=
  htAuthPath v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (htHeight l.val) le_rfl

theorem htStep1Piece_congr (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) {cws cws' : Fin D_LAYERS → WotsDigits}
    {l : Fin D_LAYERS} (h : cws l = cws' l) : htStep1Piece v pos cws l = htStep1Piece v pos cws' l := by
  simp only [htStep1Piece, h]

theorem htOthersPiece_congr (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) {cws cws' : Fin D_LAYERS → WotsDigits}
    {l : Fin D_LAYERS} (h : cws l = cws' l) : htOthersPiece v pos cws l = htOthersPiece v pos cws' l := by
  simp only [htOthersPiece, h]

def canonicalHtStep1 (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (cws : Fin D_LAYERS → WotsDigits) : List Node :=
  (List.finRange D_LAYERS).flatMap (htStep1Piece v pos cws)

def canonicalHtOthers (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (cws : Fin D_LAYERS → WotsDigits) : List Node :=
  (List.finRange D_LAYERS).flatMap (htOthersPiece v pos cws)

def canonicalHtAuths (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) : List Node :=
  (List.finRange D_LAYERS).flatMap (htAuthPiece v pos)

/-- Canonical wire-view signature determined by `(v, gd, cws)`, the chain-range node `r` and the HT
    counters. -/
noncomputable def canonicalParsedSig (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits)
    (r : RVal) (ctrs : Fin D_LAYERS → Nat) : ParsedSig :=
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  mkParsedSig r (canonicalBgsFtsNodes v gd) (canonicalHtStep1 v pos cws) (canonicalHtOthers v pos cws)
    (canonicalHtAuths v pos) ((List.finRange D_LAYERS).map ctrs)

/-! #### Gate carry (circuit view): the gate target is the canonical `auth[3][8]` -/

private theorem gc_sib_lt (pos : Fin (2 ^ H_TOTAL)) :
    (pos.val / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1 < 2 ^ (htHeight 3 - GC_LEVEL) := by
  have hp := pos.isLt
  simp only [H_TOTAL, htBitOffset, GC_LEVEL, htHeight, Nat.reducePow, Nat.reduceSub] at hp ⊢
  have hq : pos.val / 268435456 / 256 < 2 := by omega
  generalize pos.val / 268435456 / 256 = q at hq ⊢
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> decide

/-- The circuit's `auth[3][8]` node of position `pos` (level-`8` sibling of the top leaf, tree `0`). -/
def gcNodeV (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) : Node :=
  merkleNodeOf (v.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL
    ((pos.val / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1) (by decide) (gc_sib_lt pos)))


/-! #### Carry1: the layer target digit of a WOTS leaf (digit `l` of the canonical `auth[3][8]`) -/

theorem posOfLeaf_lt (w : WotsLeaf) :
    (w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val) * 2 ^ htBitOffset w.l.val < 2 ^ H_TOTAL := by
  have ht := w.tree.isLt
  have hf := w.leaf.isLt
  have hH := htBitOffset_add_height_add_treeBits w.l.val w.l.isLt
  have h1 : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val < 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := by
    calc w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
        < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left hf _
      _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
      _ ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := Nat.mul_le_mul_right _ ht
  have h2 : 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val * 2 ^ htBitOffset w.l.val = 2 ^ H_TOTAL := by
    rw [← hH, pow_add, pow_add]; ring
  rw [← h2]
  exact mul_lt_mul_of_pos_right h1 (by positivity)

/-- The least position under WOTS leaf `w`. -/
def posOfLeaf (w : WotsLeaf) : Fin (2 ^ H_TOTAL) :=
  ⟨(w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val) * 2 ^ htBitOffset w.l.val, posOfLeaf_lt w⟩

/-- The canonical target digit of WOTS leaf `w`: digit `w.l` of the circuit's `auth[3][8]` under `w` (a function of
    the planted values and of the leaf address through the one bit `leaf3 ≥ 256`). -/
def topDigitV (v : CircuitVals) (w : WotsLeaf) : Nat := nodeDigit w.l.val (gcNodeV v (posOfLeaf w))

theorem htBitOffset_le_three (l : Nat) (hl : l < D_LAYERS) : htBitOffset l ≤ htBitOffset 3 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem div_mul_pow_div_pow {n a c : Nat} (hac : a ≤ c) : n / 2 ^ a * 2 ^ a / 2 ^ c = n / 2 ^ c := by
  have hpa : 0 < 2 ^ a := by positivity
  have hc : 2 ^ c = 2 ^ a * 2 ^ (c - a) := by rw [← pow_add]; congr 1; omega
  rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpa]

theorem posOfLeaf_wotsLeafOfPos_div (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) :
    (posOfLeaf (wotsLeafOfPos l pos)).val / 2 ^ htBitOffset 3 = pos.val / 2 ^ htBitOffset 3 := by
  show (htTree l.val pos.val * 2 ^ htHeight l.val + htLeaf l.val pos.val) * 2 ^ htBitOffset l.val /
    2 ^ htBitOffset 3 = _
  rw [htTree_mul_add_leaf_eq_div]
  exact div_mul_pow_div_pow (htBitOffset_le_three l.val l.isLt)

theorem gcNodeV_congr (v : CircuitVals) {p1 p2 : Fin (2 ^ H_TOTAL)}
    (hp : p1.val / 2 ^ htBitOffset 3 = p2.val / 2 ^ htBitOffset 3) : gcNodeV v p1 = gcNodeV v p2 := by
  unfold gcNodeV
  have key : ∀ (i1 i2 : Nat) (hi1 : i1 < 2 ^ (htHeight 3 - GC_LEVEL)) (hi2 : i2 < 2 ^ (htHeight 3 - GC_LEVEL)),
      i1 = i2 → merkleNodeOf (v.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL i1 (by decide) hi1)) =
        merkleNodeOf (v.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL i2 (by decide) hi2)) := by
    rintro i1 _ _ _ rfl; rfl
  exact key _ _ _ _ (by rw [hp])

/-- On every layer of position `pos`, the target digit is digit `l` of `gcNodeV v pos`. -/
theorem topDigitV_wotsLeafOfPos (v : CircuitVals) (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) :
    topDigitV v (wotsLeafOfPos l pos) = nodeDigit l.val (gcNodeV v pos) := by
  show nodeDigit l.val (gcNodeV v (posOfLeaf (wotsLeafOfPos l pos))) = _
  rw [gcNodeV_congr v (posOfLeaf_wotsLeafOfPos_div l pos)]

/-- The split's layer digits are the node digits. -/
theorem topSplit_digits_getD (n : Node) {l : Nat} (hl : l < D_LAYERS) :
    (topSplit n).digits.getD l 0 = nodeDigit l n := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

/-- The signer's `H_wots` counter search at WOTS leaf `w` on the honest merged input `honestMsgPair v w`, aimed at the
    canonical target digit `topDigitV v w` (carry1: the target decoder `decodeTargetC`). -/
def honestWotsSearch (h : Hash) (v : CircuitVals) (w : WotsLeaf) : Option (Nat × WotsDigits) :=
  evalWithAnswerFn h (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgPair v w).1
    (honestMsgPair v w).2) (decodeTargetC w.l.val (topDigitV v w)) (htMaxCtr w.l.val) 0)

/-- The circuit's gate target of position `pos`. -/
def gateTgtV (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) : Nat := gcLow (gcNodeV v pos)

/-- Signer-side `H_msg` decode at the circuit's gate target. -/
def decodeHMsgV (v : CircuitVals) (ans : BitVec 256) : Option GoodDigest :=
  decodeHMsg (gateXor (gateTgtV v ⟨(extractPos ans).toNat, (extractPos ans).isLt⟩) ans)

/-- Trial `i` of the signer's path-rejection loop (`signTryLoop`, `CONTRACT_2899.md` §6) is rejected under `h`
    (gate carry: the trial decodes at the circuit's gate target `decodeHMsgV`). -/
def TrialRejected (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) : Prop :=
  ∀ gd, decodeHMsgV v (h (wireHMsg (rAt r0 i) msg)) = some gd →
    ∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = none

private theorem htTreeLabel_congr' {l : Fin D_LAYERS} {t1 t2 : Fin (2 ^ htTreeBits l.val)} {lvl i1 i2 : Nat}
    {hl1 hl2 : lvl ≤ htHeight l.val} {hi1 : i1 < 2 ^ (htHeight l.val - lvl)}
    {hi2 : i2 < 2 ^ (htHeight l.val - lvl)}
    (ht : t1 = t2) (hi : i1 = i2) : htTreeLabel l t1 lvl i1 hl1 hi1 = htTreeLabel l t2 lvl i2 hl2 hi2 := by
  subst ht; subst hi; rfl

/-- The canonical layer-`3` auth piece carries `gcNodeV` at level `8`. -/
theorem htAuthPiece_three_gc (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) :
    (htAuthPiece v pos ⟨3, by decide⟩).getD GC_LEVEL 0 = gcNodeV v pos := by
  unfold htAuthPiece htAuthPath
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [GC_LEVEL, htHeight]), Option.map_some, Option.getD_some]
  simp only [labelNode_inr]
  have hp := pos.isLt
  have hlab : ∀ (hl1 hl2 : GC_LEVEL ≤ htHeight 3) hi1 hi2,
      htTreeLabel ⟨3, by decide⟩ (wotsLeafOfPos ⟨3, by decide⟩ pos).tree GC_LEVEL
        (siblingIdx ((wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val / 2 ^ GC_LEVEL)) hl1 hi1 =
      htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL
        ((pos.val / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL) ^^^ 1) hl2 hi2 := by
    intro hl1 hl2 hi1 hi2
    apply htTreeLabel_congr'
    · exact Fin.ext (htTree_three_eq_zero pos.isLt)
    · rw [xor_one_eq_siblingIdx]
      congr 1
      show htLeaf 3 pos.val / 2 ^ GC_LEVEL = pos.val / 2 ^ htBitOffset 3 / 2 ^ GC_LEVEL
      simp only [htLeaf, htBitOffset, htHeight, GC_LEVEL, H_TOTAL, Nat.reducePow] at hp ⊢
      omega
  have key : ∀ (lv : Nat) (hlv : lv = GC_LEVEL) (hl1 : lv ≤ htHeight 3)
      (hi1 : siblingIdx ((wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val / 2 ^ lv) < 2 ^ (htHeight 3 - lv)),
      siteRed (htTreeLabel ⟨3, by decide⟩ (wotsLeafOfPos ⟨3, by decide⟩ pos).tree lv
          (siblingIdx ((wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val / 2 ^ lv)) hl1 hi1)
        (v.raw (htTreeLabel ⟨3, by decide⟩ (wotsLeafOfPos ⟨3, by decide⟩ pos).tree lv
          (siblingIdx ((wotsLeafOfPos ⟨3, by decide⟩ pos).leaf.val / 2 ^ lv)) hl1 hi1)) =
      gcNodeV v pos := by
    intro lv hlv hl1 hi1
    subst hlv
    unfold gcNodeV
    rw [hlab hl1 (by decide) hi1 (gc_sib_lt pos)]
    rfl
  exact key _ (by first | rfl | simp) _ _


theorem sliceNodes_add (nodes : Fin TOTAL_NODES → Node) (start a b : Nat) :
    sliceNodes nodes start (a + b) =
      sliceNodes nodes start a ++ sliceNodes nodes (start + a) b := by
  apply List.ext_getElem
  · simp [sliceNodes]
  · intro i h1 h2
    simp only [sliceNodes, List.length_map, List.length_range] at h1
    by_cases hi : i < a
    · simp [sliceNodes, List.getElem_append_left, hi]
    · have hge : a ≤ i := by omega
      simp [sliceNodes, List.getElem_append_right, hge,
        show start + a + (i - a) = start + i by omega]

/-! ### Canonical Query Expansion Lemmas -/

private theorem canonicalQuery_bgsLeafChain (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T) (step : Fin (bgsCap BGS_L)) :
    canonicalQuery v (.bgsLeafChain pos s owner leaf step) =
      wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val step.val
        (labelNode v (bgsLeafLabel pos s owner leaf step.val (by have := step.isLt; omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_bgsEdgeChain (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1))) (step : Fin (bgsCap depth.val)) :
    canonicalQuery v (.bgsEdgeChain pos s owner depth nodeIdx step) =
      wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val step.val
        (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx step.val (by have := step.isLt; omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem bgsEdgeLabel_cap (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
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

private theorem canonicalQuery_bgsNode (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (depth : Fin BGS_L)
    (idx : Fin (2 ^ depth.val)) :
    canonicalQuery v (.bgsNode pos s owner depth idx) =
      wireBgsNode pos.val 0 s.val owner.val depth.val idx.val
        (labelNode v (bgsEdgeLabel pos s owner depth
          ⟨2 * idx.val, Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt rfl)⟩
          (bgsCap depth.val) le_rfl))
        (labelNode v (bgsEdgeLabel pos s owner depth
          ⟨2 * idx.val + 1, two_mul_add_one_lt_pow idx.isLt rfl⟩
          (bgsCap depth.val) le_rfl)) := by
  rw [bgsEdgeLabel_cap, bgsEdgeLabel_cap]
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, labelNode]

private theorem canonicalQuery_bgsMerkle (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (h : Fin BGS_U) (idx : Fin (2 ^ (BGS_U - 1 - h.val))) :
    canonicalQuery v (.bgsMerkle pos h idx) =
      wireBgsMerkle pos.val 0 h.val idx.val
        (labelNode v (.inr (bgsMerkleSite pos h.val (2 * idx.val) (le_of_lt h.isLt)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega))))))
        (labelNode v (.inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (le_of_lt h.isLt)
          (two_mul_add_one_lt_pow idx.isLt (by omega))))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ]

private theorem canonicalQuery_htF (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1)) :
    canonicalQuery v (.htF l tree leaf ci step) =
      wireF l.val tree.val leaf.val ci.val step.val
        (labelNode v (htChainLabel l tree leaf ci step.val (by omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_htH (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
    (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    canonicalQuery v (.htH l tree h idx) =
      wireH l.val tree.val idx.val h.val
        (labelNode v (.inr (htTreeLabel l tree h.val (2 * idx.val) (by omega)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega))))))
        (labelNode v (.inr (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
          (two_mul_add_one_lt_pow idx.isLt (by omega))))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ]

theorem labelNode_bgsMerkleSite (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat)
    (hl : lvl ≤ BGS_U) (hi : idx < 2 ^ (BGS_U - lvl)) :
    labelNode v (.inr (bgsMerkleSite pos lvl idx hl hi)) = merkleNodeOf (v.av (bgsMerkleSite pos lvl idx hl hi)) := by
  cases lvl with
  | zero => simp [bgsMerkleSite, bgsOwnerRootSite, siteRed, CircuitVals.raw, zeroSite]
  | succ k => simp [bgsMerkleSite, siteRed, CircuitVals.raw, zeroSite]

theorem labelNode_htTreeLabel (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (lvl idx : Nat) (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) :
    labelNode v (.inr (htTreeLabel l tree lvl idx hl hi)) = merkleNodeOf (v.raw (htTreeLabel l tree lvl idx hl hi)) := by
  cases lvl with
  | zero => simp [htTreeLabel, siteRed]
  | succ k => simp [htTreeLabel, siteRed]

/-- Every site except a zero leaf carries its planted answer. -/
theorem raw_htH (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    v.raw (.htH l tree h idx) = v.av (.htH l tree h idx) := rfl

theorem raw_htTreeLabel_succ (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (k idx : Nat) (hl : k + 1 ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - (k + 1))) :
    v.raw (htTreeLabel l tree (k + 1) idx hl hi) = v.av (htTreeLabel l tree (k + 1) idx hl hi) := rfl

/-! ### Honest Evaluation Theorems under `AgreesOnCircuit` -/

theorem eval_bgsGuardChainM_leaf_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T) :
    ∀ steps start (hle : start + steps ≤ bgsCap BGS_L),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val start steps
        (labelNode v (bgsLeafLabel pos s owner leaf start (by omega)))) =
      labelNode v (bgsLeafLabel pos s owner leaf (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : guardRed BGS_L start (h (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start
        (labelNode v (bgsLeafLabel pos s owner leaf start (by omega))))) =
        labelNode v (bgsLeafLabel pos s owner leaf (start + 1) (by omega)) := by
      rw [← canonicalQuery_bgsLeafChain v pos s owner leaf ⟨start, by omega⟩, hag.site,
        ← siteRed_bgsLeafChain pos s owner leaf ⟨start, by omega⟩]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

theorem eval_bgsGuardChainM_edge_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1))) :
    ∀ steps start (hle : start + steps ≤ bgsCap depth.val),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val depth.val nodeIdx.val start steps
        (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx start (by omega)))) =
      labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : guardRed depth.val start (h (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start
        (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx start (by omega))))) =
        labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + 1) (by omega)) := by
      rw [← canonicalQuery_bgsEdgeChain v pos s owner depth nodeIdx ⟨start, by omega⟩, hag.site,
        guardRed_edge depth.isLt]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

private theorem eval_bgsGuardWithSave_leaf_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
    (saveE : Option Nat) (hle : ∀ e, saveE = some e → e ≤ bgsCap BGS_L) :
    evalWithAnswerFn h (bgsGuardWithSave pos.val s.val owner.val BGS_L leaf.val (bgsCap BGS_L) saveE
      (seedNode (v.sv (.bgs pos s owner leaf)))) =
    (labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl),
     saveE.map fun e => labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - e) (Nat.sub_le _ _))) := by
  cases saveE with
  | none =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_none]
    have hc := eval_bgsGuardChainM_leaf_honest hag pos s owner leaf (bgsCap BGS_L) 0 (by simp)
    simp only [Nat.zero_add] at hc
    simpa [bgsLeafLabel, labelNode] using hc
  | some e =>
    have he : e ≤ bgsCap BGS_L := hle e rfl
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_some]
    have hc1 := eval_bgsGuardChainM_leaf_honest hag pos s owner leaf (bgsCap BGS_L - e) 0 (by omega)
    simp only [Nat.zero_add] at hc1
    have hmid : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val 0 (bgsCap BGS_L - e)
        (seedNode (v.sv (.bgs pos s owner leaf)))) =
        labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - e) (Nat.sub_le _ _)) := by
      simpa [bgsLeafLabel, labelNode] using hc1
    rw [hmid]
    have hc2 := eval_bgsGuardChainM_leaf_honest hag pos s owner leaf e (bgsCap BGS_L - e) (by omega)
    have hadd : bgsCap BGS_L - e + e = bgsCap BGS_L := Nat.sub_add_cancel he
    rw [hc2]; simp only [hadd]

private theorem eval_bgsGuardWithSave_edge_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1)))
    (saveE : Option Nat) (hle : ∀ e, saveE = some e → e ≤ bgsCap depth.val) :
    evalWithAnswerFn h (bgsGuardWithSave pos.val s.val owner.val depth.val nodeIdx.val (bgsCap depth.val) saveE
      (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx 0 (Nat.zero_le _)))) =
    (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (bgsCap depth.val) le_rfl),
     saveE.map fun e => labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (bgsCap depth.val - e) (Nat.sub_le _ _))) := by
  cases saveE with
  | none =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_none]
    have hc := eval_bgsGuardChainM_edge_honest hag pos s owner depth nodeIdx (bgsCap depth.val) 0 (by simp)
    simpa [Nat.zero_add] using hc
  | some e =>
    have he : e ≤ bgsCap depth.val := hle e rfl
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_some]
    have hc1 := eval_bgsGuardChainM_edge_honest hag pos s owner depth nodeIdx (bgsCap depth.val - e) 0 (by omega)
    simp only [Nat.zero_add] at hc1
    rw [hc1]
    have hc2 := eval_bgsGuardChainM_edge_honest hag pos s owner depth nodeIdx e (bgsCap depth.val - e) (by omega)
    have hadd : bgsCap depth.val - e + e = bgsCap depth.val := Nat.sub_add_cancel he
    rw [hc2]; simp only [hadd]

private theorem bgsL_eq : BGS_L = 5 := rfl
private theorem bgsT_eq : BGS_T = 2 ^ BGS_L := rfl
private theorem bgsR_eq : BGS_R = 9 := rfl
private theorem bgsO_eq : BGS_O = 2 ^ BGS_U := rfl

/-- The leaf node consumed by the depth-4 edge guard: `chainNodeOf (wireBgsLeaf …)` on layers `0..7`, the
    leaf guard's top on the bottom layer (bottom leaf = guard top). -/
theorem labelNode_bgsEdgeLabel_leaf_top (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (owner : Fin BGS_O_MID) (leaf : Fin BGS_T) (hlast : ¬ s.val + 1 < BGS_R) :
    labelNode v (bgsEdgeLabel pos s owner ⟨4, by decide⟩ ⟨leaf.val, by simpa [BGS_T] using leaf.isLt⟩ 0
      (Nat.zero_le _)) = labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl) := by
  simp only [bgsEdgeLabel, ↓reduceDIte, hlast, ↓reduceIte]
  rfl

theorem labelNode_bgsEdgeLabel_leaf_hash (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (owner : Fin BGS_O_MID) (leaf : Fin BGS_T) (hlast : s.val + 1 < BGS_R) :
    labelNode v (bgsEdgeLabel pos s owner ⟨4, by decide⟩ ⟨leaf.val, by simpa [BGS_T] using leaf.isLt⟩ 0
      (Nat.zero_le _)) = chainNodeOf (v.av (.bgsLeaf pos s owner leaf)) := by
  simp only [bgsEdgeLabel, ↓reduceDIte, hlast, ↓reduceIte, labelNode_inr, raw_bgsLeaf]
  rfl

private theorem eval_bgsLeafOneM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
    (rNext : Option (List (BitVec 256)))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_O_MID).map fun lf => v.av (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    evalWithAnswerFn h (bgsLeafOneM pos.val s.val owner.val leaf.val rNext targetLeaf cw
      (seedNode (v.sv (.bgs pos s owner leaf)))) =
    (labelNode v (bgsEdgeLabel pos s owner ⟨4, by decide⟩ ⟨leaf.val, by simpa [BGS_T] using leaf.isLt⟩ 0
      (Nat.zero_le _)),
     match targetLeaf, cw with
     | some tl, some d =>
       if tl = leaf.val then
         some (labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - (d ⟨5, by decide⟩).val) (Nat.sub_le _ _)))
       else none
     | _, _ => none) := by
  unfold bgsLeafOneM
  simp only [evalWithAnswerFn_bind]
  rw [eval_bgsGuardWithSave_leaf_honest hag pos s owner leaf _ ?hle]
  case hle =>
    intro e he
    rcases targetLeaf with _ | tl <;> rcases cw with _ | d <;> simp at he
    obtain ⟨-, rfl⟩ := he
    exact hcw ⟨5, by decide⟩
  by_cases hlast : s.val + 1 < BGS_R
  · rw [hrNext hlast]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    refine Prod.ext ?_ ?_
    swap
    · rcases targetLeaf with _ | tl <;> rcases cw with _ | d
      · rfl
      · rfl
      · rfl
      · dsimp only; split_ifs <;> rfl
    dsimp only
    rw [labelNode_bgsEdgeLabel_leaf_hash v pos s owner leaf hlast]
    congr 1
    have hchildLt : leaf.val + 32 * (owner.val % 4) < BGS_O_MID := by
      have hl : leaf.val < 32 := leaf.isLt
      change leaf.val + 32 * (owner.val % 4) < 128
      omega
    have hq : wireBgsLeaf pos.val 0 s.val owner.val leaf.val
        (labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl))
        (some (merkleNodeOf (((List.finRange BGS_O_MID).map fun lf =>
          v.av (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)).getD (leaf.val + 32 * (owner.val % 4)) 0))) =
          canonicalQuery v (.bgsLeaf pos s owner leaf) := by
      have hlen : leaf.val + 32 * (owner.val % 4) < (List.finRange BGS_O_MID).length := by
        simpa using hchildLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlen,
        List.getElem_finRange, Option.map_some, Option.getD_some]
      simp only [canonicalQuery, siteQuery, parents, hlast, ↓reduceDIte, ↓reduceIte,
        bgsLeafLabel, labelNode, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, bgsOwnerRootSite, siteRed, raw_bgsNode,
        raw_bgsLeafChain]
      rfl
    rw [hq, hag.site]
  · rw [hrNone hlast]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    refine Prod.ext (labelNode_bgsEdgeLabel_leaf_top v pos s owner leaf hlast).symm ?_
    rcases targetLeaf with _ | tl <;> rcases cw with _ | d
    · rfl
    · rfl
    · rfl
    · dsimp only; split_ifs <;> rfl

private theorem eval_bgsMergeEdgeM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
    (height : Nat) (hh : height < BGS_L) (base : Nat) (hbase : base < 2 ^ (BGS_L - (height + 1)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node)
    (hleft : left = labelNode v (bgsEdgeLabel pos s owner
      ⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩
      ⟨2 * base, by
        have : BGS_L - height = (⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩ : Fin BGS_L).val + 1 := by
          dsimp only; have := bgsL_eq; omega
        have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
          rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        rw [← this, hpow]; omega⟩ 0 (Nat.zero_le _)))
    (hright : right = labelNode v (bgsEdgeLabel pos s owner
      ⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩
      ⟨2 * base + 1, by
        have : BGS_L - height = (⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩ : Fin BGS_L).val + 1 := by
          dsimp only; have := bgsL_eq; omega
        have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
          rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        rw [← this, hpow]; omega⟩ 0 (Nat.zero_le _))) :
    let depth : Fin BGS_L := ⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩
    let idx0 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base, by
      have : BGS_L - height = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
        rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
      rw [← this, hpow]; omega⟩
    let idx1 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base + 1, by
      have : BGS_L - height = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
        rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
      rw [← this, hpow]; omega⟩
    let res := evalWithAnswerFn h (bgsMergeEdgeM pos.val s.val owner.val height base targetLeaf cw left right svL svR)
    res.1 = v.av (bgsTreeNodeSite pos s owner (height + 1) base (by have := bgsL_eq; omega) hbase) ∧
    (∀ tl d, targetLeaf = some tl → cw = some d →
      res.2 =
        if tl / 2 ^ height = 2 * base then
          labelNode v (bgsEdgeLabel pos s owner depth idx1
            (bgsCap depth.val - (d ⟨depth.val, by have := depth.isLt; have := bgsL_eq; omega⟩).val)
            (Nat.sub_le _ _)) :: svL
        else if tl / 2 ^ height = 2 * base + 1 then
          labelNode v (bgsEdgeLabel pos s owner depth idx0
            (bgsCap depth.val - (d ⟨depth.val, by have := depth.isLt; have := bgsL_eq; omega⟩).val)
            (Nat.sub_le _ _)) :: svR
        else []) := by
  intro depth idx0 idx1
  have hroot : h (wireBgsNode pos.val 0 s.val owner.val depth.val base
      (labelNode v (bgsEdgeLabel pos s owner depth idx0 (bgsCap depth.val) le_rfl))
      (labelNode v (bgsEdgeLabel pos s owner depth idx1 (bgsCap depth.val) le_rfl))) =
      v.av (bgsTreeNodeSite pos s owner (height + 1) base (by have := bgsL_eq; omega) hbase) := by
    have hq : wireBgsNode pos.val 0 s.val owner.val depth.val base
        (labelNode v (bgsEdgeLabel pos s owner depth idx0 (bgsCap depth.val) le_rfl))
        (labelNode v (bgsEdgeLabel pos s owner depth idx1 (bgsCap depth.val) le_rfl)) =
        canonicalQuery v (.bgsNode pos s owner depth ⟨base, by
          simpa [depth, show BGS_L - (height + 1) = BGS_L - 1 - height by omega] using hbase⟩) := by
      simpa [idx0, idx1] using (canonicalQuery_bgsNode v pos s owner depth ⟨base, by
        simpa [depth, show BGS_L - (height + 1) = BGS_L - 1 - height by omega] using hbase⟩).symm
    rw [hq, hag.site]
    rfl
  rcases targetLeaf with _ | tl <;> rcases cw with _ | d
  · unfold bgsMergeEdgeM
    rw [hleft, hright]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
    have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
    dsimp only [depth, idx0, idx1] at hgL hgR hroot
    rw [hgL, hgR]; dsimp only; rw [hroot]; exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · unfold bgsMergeEdgeM
    rw [hleft, hright]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
    have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
    dsimp only [depth, idx0, idx1] at hgL hgR hroot
    rw [hgL, hgR]; dsimp only; rw [hroot]; exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · unfold bgsMergeEdgeM
    rw [hleft, hright]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
    have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
    dsimp only [depth, idx0, idx1] at hgL hgR hroot
    rw [hgL, hgR]; dsimp only; rw [hroot]
    exact ⟨by split_ifs <;> simp only [evalWithAnswerFn_pure], fun _ _ _ h => by cases h⟩
  · have hd6 : depth.val < 6 := by have := depth.isLt; have := bgsL_eq; omega
    have hd6' : BGS_L - 1 - height < 6 := hd6
    unfold bgsMergeEdgeM
    rw [hleft, hright]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    by_cases hev : tl / 2 ^ height = 2 * base
    · have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
      have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 (some (d ⟨depth.val, hd6⟩).val)
        (by intro _ h'; cases h'; exact hcw ⟨depth.val, hd6⟩)
      dsimp only [depth, idx0, idx1] at hgL hgR hroot
      simp only [hd6', ↓reduceDIte, hev, ↓reduceIte]
      have hsL : (if hj : BGS_L - 1 - height < 6 then (if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
        rw [dif_pos hd6', if_neg (by omega)]
      have hsR : (if hj : BGS_L - 1 - height < 6 then (if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = some (d ⟨BGS_L - 1 - height, hd6'⟩).val := by
        rw [dif_pos hd6', if_pos hev]
      rw [hsL, hsR]
      rw [hgL, hgR]; simp only [evalWithAnswerFn_pure]; rw [hroot]
      refine ⟨rfl, fun tl' d' htl hd => ?_⟩
      cases htl; cases hd
      simp only [hev, ↓reduceIte, Option.map_some]
      rfl
    · by_cases hodd : tl / 2 ^ height = 2 * base + 1
      · have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 (some (d ⟨depth.val, hd6⟩).val)
          (by intro _ h'; cases h'; exact hcw ⟨depth.val, hd6⟩)
        have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
        dsimp only [depth, idx0, idx1] at hgL hgR hroot
        have hne' : 2 * base + 1 ≠ 2 * base := by omega
        simp only [hd6', ↓reduceDIte, hodd, hne', ↓reduceIte]
        have hsL : (if hj : BGS_L - 1 - height < 6 then (if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = some (d ⟨BGS_L - 1 - height, hd6'⟩).val := by
          rw [dif_pos hd6', if_pos hodd]
        have hsR : (if hj : BGS_L - 1 - height < 6 then (if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
          rw [dif_pos hd6', if_neg hev]
        rw [hsL, hsR]
        rw [hgL, hgR]; simp only [evalWithAnswerFn_pure]; rw [hroot]
        refine ⟨rfl, fun tl' d' htl hd => ?_⟩
        cases htl; cases hd
        simp only [hodd, hne', ↓reduceIte, Option.map_some]
        rfl
      · have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
        have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
        dsimp only [depth, idx0, idx1] at hgL hgR hroot
        simp only [hev, hodd, ↓reduceIte]
        have hsL : (if hj : BGS_L - 1 - height < 6 then (if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
          rw [dif_pos hd6', if_neg hodd]
        have hsR : (if hj : BGS_L - 1 - height < 6 then (if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
          rw [dif_pos hd6', if_neg hev]
        rw [hsL, hsR]
        rw [hgL, hgR]; simp only [evalWithAnswerFn_pure]; rw [hroot]
        refine ⟨rfl, fun tl' d' htl hd => ?_⟩
        cases htl; cases hd
        simp only [hev, hodd, ↓reduceIte]

theorem eval_bgsOwnerSubtreeM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
    (rNext : Option (List (BitVec 256)))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_O_MID).map fun lf => v.av (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    ∀ (k : Nat) (hk : k < BGS_L) (base : Nat) (hbase : base < 2 ^ (BGS_L - (k + 1))),
      let res := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos.val s.val owner.val rNext targetLeaf cw k base)
      res.1 = v.av (bgsTreeNodeSite pos s owner (k + 1) base (by have := bgsL_eq; omega) hbase) ∧
      (∀ (tl : Fin BGS_T) (d : BgsDigits), targetLeaf = some tl.val → cw = some d → tl.val / 2 ^ (k + 1) = base →
        res.2 = ((List.finRange (k + 1)).map fun i =>
          let depth : Fin BGS_L := ⟨BGS_L - 1 - k + i.val, by have := i.isLt; have := bgsL_eq; omega⟩
          labelNode v (bgsEdgeLabel pos s owner depth
            ⟨siblingIdx (tl.val / 2 ^ (BGS_L - 1 - depth.val)), by
              have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - depth.val)
                (Nat.lt_of_lt_of_eq tl.isLt bgsT_eq)
                (by have := depth.isLt; have := bgsL_eq; omega)
              rwa [show BGS_L - (BGS_L - 1 - depth.val) = depth.val + 1 by have := depth.isLt; have := bgsL_eq; omega] at h1⟩
            (bgsCap depth.val - (d ⟨depth.val, by have := depth.isLt; have := bgsL_eq; omega⟩).val)
            (Nat.sub_le _ _))) ++
          [labelNode v (bgsLeafLabel pos s owner tl
            (bgsCap BGS_L - (d ⟨5, by decide⟩).val) (Nat.sub_le _ _))]) := by
  intro k
  induction k with
  | zero =>
    intro hk0 base hbase
    have hbase16 : base < 16 := by simpa [BGS_L] using hbase
    have hbasePair : base < BGS_T / 2 := by simpa [BGS_T] using hbase16
    let pairFin : Fin (BGS_T / 2) := ⟨base, hbasePair⟩
    let lf0 : Fin BGS_T := ⟨2 * base, by unfold BGS_T; omega⟩
    let lf1 : Fin BGS_T := ⟨2 * base + 1, by unfold BGS_T; omega⟩
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hprf0 : seedNode ((h (wireBgsPrf pos.val 0 s.val owner.val base skSeed)).extractLsb' 0 128) =
        seedNode (v.sv (.bgs pos s owner lf0)) := by
      congr 1; exact hag.prfBgsLo pos s owner pairFin
    have hprf1 : seedNode ((h (wireBgsPrf pos.val 0 s.val owner.val base skSeed)).extractLsb' 128 128) =
        seedNode (v.sv (.bgs pos s owner lf1)) := by
      congr 1; exact hag.prfBgsHi pos s owner pairFin
    rw [hprf0, hprf1]
    have hlSpec := eval_bgsLeafOneM_honest hag pos s owner lf0 rNext hrNext hrNone targetLeaf cw hcw
    have hrSpec := eval_bgsLeafOneM_honest hag pos s owner lf1 rNext hrNext hrNone targetLeaf cw hcw
    generalize hlEq : evalWithAnswerFn h (bgsLeafOneM pos.val s.val owner.val (2 * base) rNext targetLeaf cw
      (seedNode (v.sv (.bgs pos s owner lf0)))) = lRes at hlSpec ⊢
    generalize hrEq : evalWithAnswerFn h (bgsLeafOneM pos.val s.val owner.val (2 * base + 1) rNext targetLeaf cw
      (seedNode (v.sv (.bgs pos s owner lf1)))) = rRes at hrSpec ⊢
    rcases lRes with ⟨lNd, lSv⟩
    rcases rRes with ⟨rNd, rSv⟩
    dsimp only at hlSpec hrSpec ⊢
    obtain ⟨hlNd, hlSv⟩ := Prod.mk.inj hlSpec
    obtain ⟨hrNd, hrSv⟩ := Prod.mk.inj hrSpec
    let depth4 : Fin BGS_L := ⟨4, by decide⟩
    let idx0 : Fin (2 ^ (depth4.val + 1)) := ⟨2 * base, by simpa [depth4] using show 2 * base < 32 by omega⟩
    let idx1 : Fin (2 ^ (depth4.val + 1)) := ⟨2 * base + 1, by simpa [depth4] using show 2 * base + 1 < 32 by omega⟩
    refine ⟨(eval_bgsMergeEdgeM_honest hag pos s owner 0 hk0 base hbase targetLeaf cw hcw
      lNd rNd _ _ hlNd hrNd).1, fun tl d htl hcwEq hdiv => ?_⟩
    subst htl hcwEq
    have hcases : tl.val = 2 * base ∨ tl.val = 2 * base + 1 := by simp at hdiv; omega
    have hfin1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
    rw [(eval_bgsMergeEdgeM_honest hag pos s owner 0 hk0 base hbase (some tl.val) (some d) hcw
      lNd rNd _ _ hlNd hrNd).2 tl.val d rfl rfl, hlSv, hrSv]
    simp only [hfin1, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      bgsL_eq, Nat.reduceSub, Nat.add_zero]
    rcases hcases with h0 | h1
    · have hev : tl.val / 2 ^ 0 = 2 * base := by simp [h0]
      simp only [hev, ↓reduceIte]
      have htlLf : tl = lf0 := Fin.ext h0
      apply congrArg₂ List.cons
      · congr 1; simp [siblingIdx_two_mul]
      · simp only [htlLf, ↓reduceIte]
    · have hodd : tl.val / 2 ^ 0 = 2 * base + 1 := by simp [h1]
      simp only [hodd, Nat.succ_ne_self, ↓reduceIte]
      have htlLf : tl = lf1 := Fin.ext h1
      apply congrArg₂ List.cons
      · congr 1; simp [siblingIdx_two_mul_add_one]
      · simp only [htlLf, ↓reduceIte]
  | succ k ih =>
    intro hk base hbase
    have hk' : k < BGS_L := by omega
    have hbaseL : 2 * base < 2 ^ (BGS_L - (k + 1)) := by
      have hpow : 2 ^ (BGS_L - (k + 1)) = 2 * 2 ^ (BGS_L - (k + 1 + 1)) := by
        rw [show BGS_L - (k + 1) = (BGS_L - (k + 1 + 1)) + 1 by have := bgsL_eq; omega, pow_succ, Nat.mul_comm]
      omega
    have hbaseR : 2 * base + 1 < 2 ^ (BGS_L - (k + 1)) := by
      have hpow : 2 ^ (BGS_L - (k + 1)) = 2 * 2 ^ (BGS_L - (k + 1 + 1)) := by
        rw [show BGS_L - (k + 1) = (BGS_L - (k + 1 + 1)) + 1 by have := bgsL_eq; omega, pow_succ, Nat.mul_comm]
      omega
    have hL := ih hk' (2 * base) hbaseL
    have hR := ih hk' (2 * base + 1) hbaseR
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind]
    generalize hLEq : evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos.val s.val owner.val rNext targetLeaf cw k (2 * base)) = lRes at hL ⊢
    generalize hREq : evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos.val s.val owner.val rNext targetLeaf cw k (2 * base + 1)) = rRes at hR ⊢
    rcases lRes with ⟨lNd, svL⟩
    rcases rRes with ⟨rNd, svR⟩
    dsimp only at hL hR ⊢
    let depth : Fin BGS_L := ⟨BGS_L - 1 - (k + 1), by have := bgsL_eq; omega⟩
    let idx0 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base, by
      have : BGS_L - (k + 1) = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      rwa [← this]⟩
    let idx1 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base + 1, by
      have : BGS_L - (k + 1) = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      rwa [← this]⟩
    have hfnAv : ∀ d1 d2 : Fin BGS_L, d1 = d2 →
        ∀ (i1 : Fin (2 ^ d1.val)) (i2 : Fin (2 ^ d2.val)), i1.val = i2.val →
        v.av (.bgsNode pos s owner d1 i1) = v.av (.bgsNode pos s owner d2 i2) := by
      rintro d1 _ rfl i1 i2 hi; cases Fin.ext hi; rfl
    have hndL : chainNodeOf lNd = labelNode v (bgsEdgeLabel pos s owner depth idx0 0 (Nat.zero_le _)) := by
      rw [hL.1]; unfold bgsEdgeLabel
      have hne4 : depth.val ≠ 4 := by dsimp [depth]; have := bgsL_eq; omega
      simp only [hne4, ↓reduceDIte, labelNode, siteRed, Nat.add_one_ne_zero, ↓reduceIte, raw_bgsNode]
      exact congrArg chainNodeOf (hfnAv _ _ (Fin.ext (by dsimp [depth]; have := bgsL_eq; omega)) _ _ rfl)
    have hndR : chainNodeOf rNd = labelNode v (bgsEdgeLabel pos s owner depth idx1 0 (Nat.zero_le _)) := by
      rw [hR.1]; unfold bgsEdgeLabel
      have hne4 : depth.val ≠ 4 := by dsimp [depth]; have := bgsL_eq; omega
      simp only [hne4, ↓reduceDIte, labelNode, siteRed, Nat.add_one_ne_zero, ↓reduceIte, raw_bgsNode]
      exact congrArg chainNodeOf (hfnAv _ _ (Fin.ext (by dsimp [depth]; have := bgsL_eq; omega)) _ _ rfl)
    have hm := eval_bgsMergeEdgeM_honest hag pos s owner (k + 1) hk base hbase targetLeaf cw hcw
      (chainNodeOf lNd) (chainNodeOf rNd) svL svR hndL hndR
    refine ⟨hm.1, fun tl d htl hcwEq hdiv => ?_⟩
    subst htl hcwEq
    have h2 := hm.2 tl.val d rfl rfl
    dsimp only at h2
    have hcases : tl.val / 2 ^ (k + 1) = 2 * base ∨ tl.val / 2 ^ (k + 1) = 2 * base + 1 := by
      have h1 : tl.val / 2 ^ (k + 1 + 1) = (tl.val / 2 ^ (k + 1)) / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      rw [hdiv] at h1; omega
    have hdivEq : BGS_L - 1 - depth.val = k + 1 := by dsimp [depth]; have := bgsL_eq; omega
    have hfnEdge : ∀ (d1 d2 : Fin BGS_L), d1 = d2 →
        ∀ (n1 : Fin (2 ^ (d1.val + 1))) (n2 : Fin (2 ^ (d2.val + 1))), n1.val = n2.val →
        ∀ (s1 s2 : Nat) hs1 hs2, s1 = s2 →
        labelNode v (bgsEdgeLabel pos s owner d1 n1 s1 hs1) =
        labelNode v (bgsEdgeLabel pos s owner d2 n2 s2 hs2) := by
      rintro d1 _ rfl n1 n2 hn s1 _ _ _ rfl
      have : n1 = n2 := Fin.ext hn
      subst this; rfl
    rw [map_finRange_succ_cons, List.cons_append, h2]
    rcases hcases with heven | hodd
    · have hsvL := hL.2 tl d rfl rfl heven
      rw [if_pos heven, hsvL]
      have hsib : siblingIdx (tl.val / 2 ^ (BGS_L - 1 - depth.val)) = 2 * base + 1 := by
        rw [hdivEq, heven, siblingIdx_two_mul]
      apply congrArg₂ List.cons
      · apply hfnEdge _ _ rfl _ _ hsib.symm _ _ _ _ rfl
      · apply congrArg (· ++ _)
        apply List.map_congr_left; intro i _
        have hdNat : BGS_L - 1 - (k + 1) + (i.val + 1) = BGS_L - 1 - k + i.val := by have := bgsL_eq; omega
        have hdEq : (⟨BGS_L - 1 - (k + 1) + (i.val + 1), by have := i.isLt; have := bgsL_eq; omega⟩ : Fin BGS_L) =
            ⟨BGS_L - 1 - k + i.val, by have := i.isLt; have := bgsL_eq; omega⟩ := Fin.ext hdNat
        refine hfnEdge _ _ hdEq.symm _ _ ?_ _ _ _ _ ?_
        · dsimp only; rw [hdNat]
        · dsimp only; simp only [hdNat]
    · have hne : tl.val / 2 ^ (k + 1) ≠ 2 * base := by omega
      have hsvR := hR.2 tl d rfl rfl hodd
      rw [if_neg hne, if_pos hodd, hsvR]
      have hsib : siblingIdx (tl.val / 2 ^ (BGS_L - 1 - depth.val)) = 2 * base := by
        rw [hdivEq, hodd, siblingIdx_two_mul_add_one]
      apply congrArg₂ List.cons
      · apply hfnEdge _ _ rfl _ _ hsib.symm _ _ _ _ rfl
      · apply congrArg (· ++ _)
        apply List.map_congr_left; intro i _
        have hdNat : BGS_L - 1 - (k + 1) + (i.val + 1) = BGS_L - 1 - k + i.val := by have := bgsL_eq; omega
        have hdEq : (⟨BGS_L - 1 - (k + 1) + (i.val + 1), by have := i.isLt; have := bgsL_eq; omega⟩ : Fin BGS_L) =
            ⟨BGS_L - 1 - k + i.val, by have := i.isLt; have := bgsL_eq; omega⟩ := Fin.ext hdNat
        refine hfnEdge _ _ hdEq.symm _ _ ?_ _ _ _ _ ?_
        · dsimp only; rw [hdNat]
        · dsimp only; simp only [hdNat]

theorem eval_bgsOwnerTreeM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
    (rNext : Option (List (BitVec 256)))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_O_MID).map fun lf => v.av (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    let res := evalWithAnswerFn h (bgsOwnerTreeM skSeed pos.val s.val owner.val rNext targetLeaf cw)
    res.1 = v.av (bgsOwnerRootSite pos s owner) ∧
    (∀ (tl : Fin BGS_T) (d : BgsDigits), targetLeaf = some tl.val → cw = some d →
      res.2 = bgsSavedNodes v pos s owner tl d) := by
  have hsub := eval_bgsOwnerSubtreeM_honest hag pos s owner rNext hrNext hrNone targetLeaf cw hcw 4 (by decide) 0 (by decide)
  have htop5 : bgsTreeNodeSite pos s owner (4 + 1) 0 (by decide) (by decide) = bgsOwnerRootSite pos s owner :=
    bgsTreeNodeSite_top pos s owner
  refine ⟨?_, fun tl d htl hcwEq => ?_⟩
  · dsimp only [bgsOwnerTreeM]
    exact hsub.1.trans (congrArg v.av htop5)
  · have hdiv : tl.val / 2 ^ 5 = 0 := Nat.div_eq_of_lt (by simpa [BGS_T] using tl.isLt)
    have hres := hsub.2 tl d htl hcwEq hdiv
    dsimp only [bgsOwnerTreeM]
    refine hres.trans ?_
    unfold bgsSavedNodes bgsSavedEdges
    congr 1

theorem eval_bgsBuildLayerOwnersM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (rNext : Option (List (BitVec 256)))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_O_MID).map fun lf => v.av (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (openOwner : Fin BGS_O_MID) (tl : Fin BGS_T) (cw : BgsDigits) (hcw : validBgsCw (some cw))
    (nOwn : Nat) (hnOwn : nOwn ≤ BGS_O_MID) (hopenLt : openOwner.val < nOwn) :
    evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext openOwner.val tl.val cw nOwn nOwn [] []) =
      ((List.finRange nOwn).map (fun owner =>
          v.av (bgsOwnerRootSite pos s ⟨owner.val, lt_of_lt_of_le owner.isLt hnOwn⟩)),
       bgsSavedNodes v pos s openOwner tl cw) := by
  have hinv : ∀ (rem : Nat) (hrem : rem ≤ nOwn) (roots : List (BitVec 256)) (saved : List Node),
      roots = (List.finRange (nOwn - rem)).reverse.map (fun owner =>
        v.av (bgsOwnerRootSite pos s ⟨owner.val, by omega⟩)) →
      (openOwner.val < nOwn - rem → saved = bgsSavedNodes v pos s openOwner tl cw) →
      evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext openOwner.val tl.val cw nOwn rem roots saved) =
        ((List.finRange nOwn).map (fun owner =>
            v.av (bgsOwnerRootSite pos s ⟨owner.val, lt_of_lt_of_le owner.isLt hnOwn⟩)),
         bgsSavedNodes v pos s openOwner tl cw) := by
    intro rem
    induction rem with
    | zero =>
      intro _ roots saved hroots hsaved
      simp only [bgsBuildLayerOwnersM, evalWithAnswerFn_pure, Nat.sub_zero] at hroots hsaved ⊢
      refine Prod.ext ?_ (hsaved hopenLt)
      rw [hroots, ← List.map_reverse, List.reverse_reverse]
    | succ rem ih =>
      intro hrem roots saved hroots hsaved
      unfold bgsBuildLayerOwnersM
      simp only [evalWithAnswerFn_bind]
      set own := nOwn - (rem + 1)
      have hownLt : own < BGS_O_MID := by dsimp only [own]; omega
      let ownFin : Fin BGS_O_MID := ⟨own, hownLt⟩
      have hcw' : validBgsCw (if own = openOwner.val then some cw else none) := by
        split_ifs; exact hcw; trivial
      have hspec := eval_bgsOwnerTreeM_honest hag pos s ownFin rNext hrNext hrNone
        (if own = openOwner.val then some tl.val else none)
        (if own = openOwner.val then some cw else none) hcw'
      dsimp only at hspec
      apply ih (by omega)
      · have hfn : ∀ m (hm : m ≤ nOwn), m = (nOwn - (rem + 1)) + 1 →
            (List.finRange m).reverse.map (fun owner : Fin m =>
              v.av (bgsOwnerRootSite pos s ⟨owner.val, by omega⟩)) =
            v.av (bgsOwnerRootSite pos s ownFin) ::
              (List.finRange (nOwn - (rem + 1))).reverse.map (fun owner =>
                v.av (bgsOwnerRootSite pos s ⟨owner.val, by omega⟩)) := by
          intro m hm hmEq; subst hmEq; rw [reverse_map_finRange_succ]
        rw [hspec.1, hroots, hfn (nOwn - rem) (by omega) (by omega)]
      · intro hlt
        by_cases heq : own = openOwner.val
        · simp only [heq, ↓reduceIte]
          have hownEq : ownFin = openOwner := Fin.ext heq
          have h1 := hspec.2 tl cw (by simp [heq]) (by simp [heq])
          simpa [heq, hownEq] using h1
        · simp only [heq, ↓reduceIte]
          exact hsaved (by omega)
  exact hinv nOwn le_rfl [] [] (by simp) (by intro h'; omega)

theorem bgsLayerOwners_le (s : Nat) : bgsLayerOwners s ≤ BGS_O_MID := by
  unfold bgsLayerOwners; split_ifs <;> decide

theorem bgsLayerOwners_succ (s : Nat) : bgsLayerOwners (s + 1) = BGS_O_MID := by
  simp [bgsLayerOwners]

theorem bgsOpenOwner_lt (gd : GoodDigest) (s : Fin BGS_R) :
    (bgsOpenOwner gd s).val < bgsLayerOwners s.val := by
  unfold bgsOpenOwner openOwner bgsLayerOwners
  by_cases h0 : s.val = 0
  · simp only [h0, openOwnerNat, ↓reduceIte]; exact gd.uIdx.isLt
  · simp only [h0, ↓reduceIte]; exact openOwnerNat_lt gd s.val

private theorem flatMap_finRange_succ {α : Type} (n : Nat) (f : Fin (n + 1) → List α) :
    (List.finRange (n + 1)).flatMap f =
      (List.finRange n).flatMap (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ f ⟨n, Nat.lt_succ_self n⟩ := by
  have hfr : List.finRange (n + 1) =
      (List.finRange n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨n, Nat.lt_succ_self n⟩] := by
    simpa using map_finRange_succ n id
  rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem eval_bgsSignLayersM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsSignLayersM skSeed gd BGS_R none []) =
      ((List.finRange BGS_O).map (fun owner => v.av (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨0, by decide⟩
          ⟨owner.val, lt_of_lt_of_le owner.isLt (by decide)⟩)),
       (List.finRange BGS_R).flatMap fun k =>
         canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hinv : ∀ (rem : Nat) (hrem : rem ≤ BGS_R) (rNext : Option (List (BitVec 256))) (acc : List Node),
      (∀ hlast : rem < BGS_R,
        rNext = some ((List.finRange (bgsLayerOwners rem)).map fun lf =>
          v.av (bgsOwnerRootSite pos ⟨rem, hlast⟩ ⟨lf.val, lt_of_lt_of_le lf.isLt (bgsLayerOwners_le rem)⟩))) →
      (rem = BGS_R → rNext = none) →
      acc = (List.finRange (BGS_R - rem)).flatMap (fun k =>
        canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) →
      evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext acc) =
        ((List.finRange BGS_O).map (fun owner => v.av (bgsOwnerRootSite pos ⟨0, by decide⟩
            ⟨owner.val, lt_of_lt_of_le owner.isLt (by decide)⟩)),
         (List.finRange BGS_R).flatMap fun k =>
           canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) := by
    intro rem
    induction rem with
    | zero =>
      intro _ rNext acc hnext _ hacc
      unfold bgsSignLayersM
      simp only [evalWithAnswerFn_pure, hnext (by decide), Option.getD_some]
      rw [hacc]
      rfl
    | succ rem ih =>
      intro hrem rNext acc hnext htop hacc
      unfold bgsSignLayersM
      have hsLt : rem < BGS_R := by have := bgsR_eq; omega
      let s : Fin BGS_R := ⟨rem, hsLt⟩
      simp only [hsLt, ↓reduceDIte, evalWithAnswerFn_bind]
      have hopen : openOwnerNat gd rem = (bgsOpenOwner gd s).val := rfl
      have hcw : validBgsCw (some (layerCw gd s.val)) := validBgsCw_layerCw gd s.val
      have hb := eval_bgsBuildLayerOwnersM_honest hag pos s rNext
        (fun hlast => by
          rw [hnext (by simpa [s] using hlast)]
          exact congrArg some (map_finRange_congr (bgsLayerOwners_succ rem) _ _ (fun _ _ _ => rfl)))
        (fun hnot => htop (by dsimp only [s] at hnot; have := bgsR_eq; omega))
        (bgsOpenOwner gd s) (gd.leaves s) (layerCw gd s.val) hcw
        (bgsLayerOwners rem) (bgsLayerOwners_le rem) (bgsOpenOwner_lt gd s)
      have hcan : bgsSavedNodes v pos s (bgsOpenOwner gd s) (gd.leaves s) (layerCw gd s.val) =
          canonicalBgsLayerNodes v gd s := rfl
      have hb1 : (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext
          (bgsOpenOwner gd s).val (gd.leaves s).val (layerCw gd s.val)
          (bgsLayerOwners rem) (bgsLayerOwners rem) [] [])).1 =
          (List.finRange (bgsLayerOwners rem)).map (fun owner =>
            v.av (bgsOwnerRootSite pos s ⟨owner.val, lt_of_lt_of_le owner.isLt (bgsLayerOwners_le rem)⟩)) :=
        congrArg Prod.fst hb
      have hb2 : (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext
          (bgsOpenOwner gd s).val (gd.leaves s).val (layerCw gd s.val)
          (bgsLayerOwners rem) (bgsLayerOwners rem) [] [])).2 =
          canonicalBgsLayerNodes v gd s :=
        (congrArg Prod.snd hb).trans hcan
      rw [← hopen] at hb1 hb2
      rw [hb1, hb2]
      apply ih (by omega)
      · intro _; rfl
      · intro hcon; have := bgsR_eq; omega
      · have hsEq : (⟨BGS_R - 1 - (BGS_R - (rem + 1)), by have := bgsR_eq; omega⟩ : Fin BGS_R) = s := by
          exact Fin.ext (by dsimp only [s]; have := bgsR_eq; omega)
        have hfn : ∀ m (hmEq : m = (BGS_R - (rem + 1)) + 1),
            (List.finRange m).flatMap (fun k : Fin m =>
              canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) =
            (List.finRange (BGS_R - (rem + 1))).flatMap (fun k =>
              canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) ++
            canonicalBgsLayerNodes v gd s := by
          rintro m rfl
          rw [flatMap_finRange_succ]
          exact congrArg₂ (· ++ ·) rfl (congrArg (canonicalBgsLayerNodes v gd) hsEq)
        rw [hacc, ← hfn (BGS_R - rem) (by have := bgsR_eq; omega)]
  exact hinv BGS_R le_rfl none [] (fun h => by have := bgsR_eq; omega) (fun _ => rfl) (by simp [bgsR_eq])

private theorem eval_bgsMerklePairM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL))
    (height : Fin BGS_U) :
    ∀ (idx curLen : Nat) (hcur : 2 * (idx + curLen) ≤ 2 ^ (BGS_U - height.val))
      (cur acc : List (BitVec 256)),
      cur = (List.finRange (2 * curLen)).map (fun j =>
        v.av (bgsMerkleSite pos height.val (2 * idx + j.val) (le_of_lt height.isLt) (by omega))) →
      acc = (List.finRange idx).reverse.map (fun j =>
        v.av (bgsMerkleSite pos (height.val + 1) j.val height.isLt (by
          have := j.isLt; rw [show BGS_U - (height.val + 1) = BGS_U - 1 - height.val by omega]
          have : 2 ^ (BGS_U - height.val) = 2 * 2 ^ (BGS_U - 1 - height.val) := by
            rw [show BGS_U - height.val = (BGS_U - 1 - height.val) + 1 by have := height.isLt; omega, pow_succ, Nat.mul_comm]
          omega))) →
      evalWithAnswerFn h (bgsMerklePairM pos.val height.val idx cur acc) =
        (List.finRange (idx + curLen)).map (fun j =>
          v.av (bgsMerkleSite pos (height.val + 1) j.val height.isLt (by
            have := j.isLt
            have : 2 ^ (BGS_U - height.val) = 2 * 2 ^ (BGS_U - 1 - height.val) := by
              rw [show BGS_U - height.val = (BGS_U - 1 - height.val) + 1 by have := height.isLt; omega, pow_succ, Nat.mul_comm]
            rw [show BGS_U - (height.val + 1) = BGS_U - 1 - height.val by omega]; omega))) := by
  intro idx curLen
  induction curLen generalizing idx with
  | zero =>
    intro hcur cur acc hcurEq haccEq
    have hnil : cur = [] := by simp [hcurEq]
    subst hnil
    simp only [bgsMerklePairM, evalWithAnswerFn_pure, Nat.add_zero]
    rw [haccEq, ← List.map_reverse, List.reverse_reverse]
  | succ curLen ih =>
    intro hcur cur acc hcurEq haccEq
    have h2 : 2 * (curLen + 1) = (2 * curLen + 1) + 1 := by omega
    have hcur1 : cur = (List.finRange ((2 * curLen + 1) + 1)).map (fun j =>
        v.av (bgsMerkleSite pos height.val (2 * idx + j.val) (le_of_lt height.isLt) (by omega))) := by
      rw [hcurEq]; exact map_finRange_congr h2 _ _ (fun _ _ _ => rfl)
    rw [hcur1, map_finRange_succ_cons, map_finRange_succ_cons]
    dsimp only
    unfold bgsMerklePairM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hidxLt : idx < 2 ^ (BGS_U - 1 - height.val) := by
      have : 2 ^ (BGS_U - height.val) = 2 * 2 ^ (BGS_U - 1 - height.val) := by
        rw [show BGS_U - height.val = (BGS_U - 1 - height.val) + 1 by have := height.isLt; omega, pow_succ, Nat.mul_comm]
      omega
    have hnode : h (wireBgsMerkle pos.val 0 height.val idx
        (merkleNodeOf (v.av (bgsMerkleSite pos height.val (2 * idx + 0) (le_of_lt height.isLt) (by omega))))
        (merkleNodeOf (v.av (bgsMerkleSite pos height.val (2 * idx + (0 + 1)) (le_of_lt height.isLt) (by omega))))) =
        v.av (.bgsMerkle pos height ⟨idx, hidxLt⟩) := by
      have hq : wireBgsMerkle pos.val 0 height.val idx
          (merkleNodeOf (v.av (bgsMerkleSite pos height.val (2 * idx + 0) (le_of_lt height.isLt) (by omega))))
          (merkleNodeOf (v.av (bgsMerkleSite pos height.val (2 * idx + (0 + 1)) (le_of_lt height.isLt) (by omega)))) =
          canonicalQuery v (.bgsMerkle pos height ⟨idx, hidxLt⟩) := by
        rw [canonicalQuery_bgsMerkle, labelNode_bgsMerkleSite, labelNode_bgsMerkleSite]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      rw [hq, hag.site]
    rw [hnode]
    have hih := ih (idx + 1) (by omega)
      ((List.finRange (2 * curLen)).map fun j =>
        v.av (bgsMerkleSite pos height.val (2 * (idx + 1) + j.val) (le_of_lt height.isLt) (by omega)))
      (v.av (.bgsMerkle pos height ⟨idx, hidxLt⟩) :: acc)
      rfl
      (by rw [haccEq, reverse_map_finRange_succ]; rfl)
    have hrest : (List.finRange (2 * curLen)).map (fun j =>
        v.av (bgsMerkleSite pos height.val (2 * idx + (j.val + 1 + 1)) (le_of_lt height.isLt) (by omega))) =
        (List.finRange (2 * curLen)).map (fun j =>
        v.av (bgsMerkleSite pos height.val (2 * (idx + 1) + j.val) (le_of_lt height.isLt) (by omega))) := by
      apply List.map_congr_left; intro j _
      congr 1; congr 1; omega
    rw [hrest, hih]
    apply map_finRange_congr (by omega)
    intro i _ _; rfl

theorem eval_bgsMerkleReduceM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (uIdx : Fin BGS_O) :
    ∀ (rem height : Nat) (hrm : height + rem + 1 = BGS_U)
      (cur : List (BitVec 256)) (auth : List Node),
      cur = (List.finRange (2 ^ (rem + 1))).map (fun j =>
        v.av (bgsMerkleSite pos height j.val (by omega) (by rw [show BGS_U - height = rem + 1 by omega]; exact j.isLt))) →
      auth = (List.finRange height).reverse.map (fun h0 =>
        labelNode v (.inr (bgsMerkleSite pos h0.val (siblingIdx (uIdx.val / 2 ^ h0.val)) (le_of_lt (by omega))
          (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega))))) →
      evalWithAnswerFn h (bgsMerkleReduceM pos.val rem height (uIdx.val / 2 ^ height) cur auth) =
        ((List.finRange 2).map (fun j =>
          v.av (bgsMerkleSite pos (BGS_U - 1) j.val (by decide) (by have := j.isLt; simpa [BGS_U] using this))),
         (List.finRange (BGS_U - 1)).map (fun h0 =>
          labelNode v (.inr (bgsMerkleSite pos h0.val (siblingIdx (uIdx.val / 2 ^ h0.val)) (by omega)
            (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega)))))) := by
  intro rem
  induction rem with
  | zero =>
    intro height hrm cur auth hcur hauth
    have hhe : height = BGS_U - 1 := by omega
    subst hhe
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_pure]
    refine Prod.ext ?_ ?_
    · rw [hcur]; exact map_finRange_congr (by decide) _ _ (fun _ _ _ => rfl)
    · rw [hauth, ← List.map_reverse, List.reverse_reverse]
  | succ rem ih =>
    intro height hrm cur auth hcur hauth
    have hltU : height < BGS_U := by omega
    let hFin : Fin BGS_U := ⟨height, hltU⟩
    have hidxLt : uIdx.val / 2 ^ height < 2 ^ (rem + 2) := by
      have h1 := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : height ≤ BGS_U)
      rwa [show BGS_U - height = rem + 2 by omega] at h1
    have hsibLt : siblingIdx (uIdx.val / 2 ^ height) < 2 ^ (rem + 2) :=
      siblingIdx_lt_pow (by omega) hidxLt
    have hx1 : (uIdx.val / 2 ^ height) ^^^ 1 = siblingIdx (uIdx.val / 2 ^ height) := by
      unfold siblingIdx
      by_cases hev : (uIdx.val / 2 ^ height) % 2 = 0
      · have : ∃ k, uIdx.val / 2 ^ height = 2 * k := ⟨(uIdx.val / 2 ^ height) / 2, by omega⟩
        rcases this with ⟨k, hk⟩
        rw [hk, two_mul_xor_one]; simp
      · have : ∃ k, uIdx.val / 2 ^ height = 2 * k + 1 := ⟨(uIdx.val / 2 ^ height) / 2, by omega⟩
        rcases this with ⟨k, hk⟩
        rw [hk, two_mul_add_one_xor_one]; simp
    have hsibVal : merkleNodeOf (cur.getD ((uIdx.val / 2 ^ height) ^^^ 1) 0) =
        labelNode v (.inr (bgsMerkleSite pos height (siblingIdx (uIdx.val / 2 ^ height)) (le_of_lt hltU)
          (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) hltU))) := by
      rw [labelNode_bgsMerkleSite, hx1, hcur, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hsibLt]), Option.map_some, Option.getD_some,
          List.getElem_finRange]
      rfl
    have hcurPow : 2 ^ (rem + 1 + 1) = 2 * 2 ^ (rem + 1) := by rw [pow_succ, Nat.mul_comm]
    have hcur' : cur = (List.finRange (2 * 2 ^ (rem + 1))).map (fun j =>
        v.av (bgsMerkleSite pos hFin.val (2 * 0 + j.val) (le_of_lt hFin.isLt) (by
          rw [show BGS_U - hFin.val = rem + 1 + 1 by dsimp [hFin]; omega]
          have := j.isLt; omega))) := by
      rw [hcur]
      exact map_finRange_congr hcurPow _ _ (fun i _ _ => by simp [hFin])
    have hpair := eval_bgsMerklePairM_honest hag pos hFin 0 (2 ^ (rem + 1)) (by
      rw [Nat.zero_add, ← hcurPow, show BGS_U - hFin.val = rem + 1 + 1 by dsimp [hFin]; omega])
      cur [] hcur' (by simp)
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_bind]
    rw [hpair, hsibVal]
    have hdiv2 : (uIdx.val / 2 ^ height) / 2 = uIdx.val / 2 ^ (height + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hdiv2]
    refine ih (height + 1) (by omega) _ _ ?_ ?_
    · apply map_finRange_congr (by simp)
      intro i _ _; rfl
    · rw [hauth, reverse_map_finRange_succ height (fun h0 =>
        labelNode v (.inr (bgsMerkleSite pos h0.val (siblingIdx (uIdx.val / 2 ^ h0.val)) (by omega)
          (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega)))))]

theorem eval_bgsSignFtsM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsSignFtsM skSeed gd) =
      (forestChildren v ⟨gd.pos.toNat, gd.pos.isLt⟩, canonicalBgsFtsNodes v gd) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  unfold bgsSignFtsM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [eval_bgsSignLayersM_honest hag gd]
  dsimp only
  have hcur : (List.finRange BGS_O).map (fun owner => v.av (bgsOwnerRootSite pos ⟨0, by decide⟩
        ⟨owner.val, lt_of_lt_of_le owner.isLt (by decide)⟩)) =
      (List.finRange (2 ^ (BGS_U - 1 + 1))).map (fun j =>
        v.av (bgsMerkleSite pos 0 j.val (by decide) (by rw [Nat.sub_zero]; exact j.isLt))) := by
    apply map_finRange_congr (by decide : BGS_O = 2 ^ (BGS_U - 1 + 1))
    intro i _ _; rfl
  have hm := eval_bgsMerkleReduceM_honest hag pos gd.uIdx (BGS_U - 1) 0 (by decide) _ [] hcur (by simp)
  simp only [pow_zero, Nat.div_one] at hm
  rw [hm]
  dsimp only
  have hidx2 : gd.uIdx.val / 2 ^ (BGS_U - 1) < 2 := by
    have := gd.uIdx.isLt; simp only [BGS_O, BGS_U] at this ⊢; omega
  have hsib01 : ∀ q : Nat, q < 2 → q ^^^ 1 = siblingIdx q ∧ siblingIdx q < 2 := by
    intro q hq; interval_cases q <;> decide
  obtain ⟨hx, hsibLt⟩ := hsib01 _ hidx2
  have hfin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
  refine Prod.ext ?_ ?_
  · simp only [hfin2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, forestChildren,
      labelNode_bgsMerkleSite]
    rfl
  · dsimp only
    unfold canonicalBgsFtsNodes bgsMerkleAuthPath
    rw [List.append_assoc]
    congr 1
    have hU := map_finRange_congr (show BGS_U = (BGS_U - 1) + 1 from rfl)
      (fun h : Fin BGS_U => labelNode v (.inr (bgsMerkleSite pos h.val (siblingIdx (gd.uIdx.val / 2 ^ h.val))
        (le_of_lt h.isLt) (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt) h.isLt))))
      (fun h : Fin ((BGS_U - 1) + 1) => labelNode v (.inr (bgsMerkleSite pos h.val
        (siblingIdx (gd.uIdx.val / 2 ^ h.val)) (by have := h.isLt; have : BGS_U = 4 := rfl; omega)
        (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt)
          (by have := h.isLt; have : BGS_U = 4 := rfl; omega)))))
      (fun _ _ _ => rfl)
    refine Eq.trans ?_ hU.symm
    conv_rhs => rw [map_finRange_succ]
    congr 1
    simp only [List.singleton_inj]
    rw [labelNode_bgsMerkleSite, hx, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [hsibLt]), Option.map_some, Option.getD_some, List.getElem_finRange]
    rfl

theorem eval_chainM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ steps start (hle : start + steps ≤ htW l.val - 1),
      evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val start steps
        (labelNode v (htChainLabel l tree leaf ci start (by omega)))) =
      labelNode v (htChainLabel l tree leaf ci (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : chainRed start (h (wireF l.val tree.val leaf.val ci.val start
        (labelNode v (htChainLabel l tree leaf ci start (by omega))))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1) (by omega)) := by
      rw [← canonicalQuery_htF v l tree leaf ci ⟨start, by omega⟩, hag.site,
        ← siteRed_htF_eq_chainRed l tree leaf ci ⟨start, by omega⟩]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

private theorem eval_chainWithSave_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV l.val saveV) :
    evalWithAnswerFn h (chainWithSave l.val tree.val leaf.val ci.val (htW l.val - 1) saveV
      (seedNode (v.sv (.ht l tree leaf ci)))) =
    (labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl),
     match saveV with
     | none => none
     | some vf => some (labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))) := by
  cases saveV with
  | none =>
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc := eval_chainM_ht_honest hag l tree leaf ci (htW l.val - 1) 0 (by simp)
    simp only [Nat.zero_add] at hc
    simpa [htChainLabel, labelNode] using hc
  | some vf =>
    have hle : vf ci.val ≤ htW l.val - 1 := by
      have h0 := hsv ci.val ci.isLt
      have hw := htW_pos l.val
      omega
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc1 := eval_chainM_ht_honest hag l tree leaf ci (htW l.val - 1 - vf ci.val) 0 (by omega)
    simp only [Nat.zero_add] at hc1
    have hmid : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val 0 (htW l.val - 1 - vf ci.val)
        (seedNode (v.sv (.ht l tree leaf ci)))) =
        labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)) := by
      simpa [htChainLabel, labelNode] using hc1
    rw [hmid]
    have hc2 := eval_chainM_ht_honest hag l tree leaf ci (vf ci.val) (htW l.val - 1 - vf ci.val) (by omega)
    have hadd : htW l.val - 1 - vf ci.val + vf ci.val = htW l.val - 1 := Nat.sub_add_cancel hle
    rw [hc2]; simp only [hadd]

theorem eval_leafM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (hpres : leaf.val < htN l.val)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV l.val saveV) :
    evalWithAnswerFn h (leafM skSeed l.val tree.val leaf.val saveV) =
      (v.av (.htLeaf l tree leaf),
       match saveV with
       | none => []
       | some vf => htSavedChainsOfFn v l tree leaf vf) := by
  have hgo : ∀ (rem pair : Nat) (hrem : pair + rem = (htL l.val + 1) / 2)
      (ends saved : List Node),
      ends = (List.finRange (min (htL l.val) (2 * pair))).reverse.map (fun ci =>
        labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) →
      saved = (match saveV with
        | none => []
        | some vf => (List.finRange (min (htL l.val) (2 * pair))).reverse.map (fun ci =>
          labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))) →
      evalWithAnswerFn h (leafM.goPairs skSeed l.val tree.val leaf.val saveV (htL l.val) (htW l.val - 1) pair rem ends saved) =
        ((List.finRange (htL l.val)).map (fun ci => labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl)),
         match saveV with
         | none => []
         | some vf => htSavedChainsOfFn v l tree leaf vf) := by
    intro rem
    induction rem with
    | zero =>
      intro pair hrem ends saved hends hsaved
      have hmin : min (htL l.val) (2 * pair) = htL l.val := by omega
      simp only [leafM.goPairs, evalWithAnswerFn_pure]
      refine Prod.ext ?_ ?_
      · rw [hends, ← List.map_reverse, List.reverse_reverse]
        exact map_finRange_congr hmin _ _ (fun i _ _ => rfl)
      · cases saveV with
        | none => simp only [hsaved, List.reverse_nil]
        | some vf =>
          dsimp only at hsaved ⊢
          rw [hsaved, ← List.map_reverse, List.reverse_reverse]
          exact map_finRange_congr hmin _ _ (fun i _ _ => rfl)
    | succ rem ih =>
      intro pair hrem ends saved hends hsaved
      have hpLt : pair < (htL l.val + 1) / 2 := by omega
      have h2p : 2 * pair < htL l.val := by omega
      let pairFin : Fin ((htL l.val + 1) / 2) := ⟨pair, hpLt⟩
      let c0 : Fin (htL l.val) := ⟨2 * pair, h2p⟩
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hs0 : seedNode ((h (wirePrfHt l.val tree.val leaf.val pair skSeed)).extractLsb' 0 128) =
          seedNode (v.sv (.ht l tree leaf c0)) := by
        congr 1; exact hag.prfHtLo l tree leaf pairFin
      rw [hs0]
      have hc0 := eval_chainWithSave_ht_honest hag l tree leaf c0 saveV hsv
      generalize hce0 : evalWithAnswerFn h (chainWithSave l.val tree.val leaf.val (2 * pair) (htW l.val - 1) saveV
        (seedNode (v.sv (.ht l tree leaf c0)))) = r0 at hc0 ⊢
      rcases r0 with ⟨e0, sv0⟩
      rw [hc0] at *
      cases hc0
      dsimp only at *
      by_cases hci1 : 2 * pair + 1 < htL l.val
      · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind]
        let c1 : Fin (htL l.val) := ⟨2 * pair + 1, hci1⟩
        have hs1 : seedNode ((h (wirePrfHt l.val tree.val leaf.val pair skSeed)).extractLsb' 128 128) =
            seedNode (v.sv (.ht l tree leaf c1)) := by
          congr 1; exact hag.prfHtHi l tree leaf pairFin hci1
        rw [hs1]
        have hc1 := eval_chainWithSave_ht_honest hag l tree leaf c1 saveV hsv
        generalize hce1 : evalWithAnswerFn h (chainWithSave l.val tree.val leaf.val (2 * pair + 1) (htW l.val - 1) saveV
          (seedNode (v.sv (.ht l tree leaf c1)))) = r1 at hc1 ⊢
        rcases r1 with ⟨e1, sv1⟩
        rw [hc1] at *
        cases hc1
        dsimp only at *
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) =
              (List.finRange (min (htL l.val) (2 * pair))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) ++
              [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1) le_rfl),
               labelNode v (htChainLabel l tree leaf c1 (htW l.val - 1) le_rfl)] := by
            have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = (2 * pair + 1) + 1)
              (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin ((2 * pair + 1) + 1) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
              (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
          rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min (htL l.val) (2 * pair))).map
                  (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _)),
                 labelNode v (htChainLabel l tree leaf c1 (htW l.val - 1 - vf (2 * pair + 1)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = (2 * pair + 1) + 1)
                (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin ((2 * pair + 1) + 1) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
                (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
            rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
      · simp only [hci1, ↓reduceIte]
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) =
              (List.finRange (min (htL l.val) (2 * pair))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) ++
              [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1) le_rfl)] := by
            have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = 2 * pair + 1)
              (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair + 1) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
              (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            rw [hA, hB, map_finRange_succ]
          rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min (htL l.val) (2 * pair))).map
                  (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = 2 * pair + 1)
                (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair + 1) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
                (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              rw [hA, hB, map_finRange_succ]
            rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
  unfold leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have hgo0 := hgo ((htL l.val + 1) / 2) 0 (by simp) [] [] (by simp) (by cases saveV <;> simp)
  generalize hgoEq : evalWithAnswerFn h (leafM.goPairs skSeed l.val tree.val leaf.val saveV (htL l.val) (htW l.val - 1) 0 ((htL l.val + 1) / 2) [] []) = goRes
  rw [hgoEq] at hgo0
  rcases goRes with ⟨ends, saved⟩
  injection hgo0 with hends hsaved
  dsimp only
  have hleafNode : h (wireWotsLeaf l.val tree.val leaf.val ends) = v.av (.htLeaf l tree leaf) := by
    have hq : wireWotsLeaf l.val tree.val leaf.val ends = canonicalQuery v (.htLeaf l tree leaf) := by
      simp only [canonicalQuery, siteQuery, parents_htLeaf_present l tree leaf hpres, List.map_map,
        Function.comp_def, hends]
    rw [hq, hag.site]
  exact Prod.ext hleafNode hsaved

/-- EXT-PAD: the honest secret pad leaf is the planted answer of its `Site.htLeaf`. -/
theorem eval_padLeafM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (hpad : ¬ leaf.val < htN l.val) :
    evalWithAnswerFn h (padLeafM skSeed l.val tree.val leaf.val) = v.av (.htLeaf l tree leaf) := by
  have hp0 : 0 < (htL l.val + 1) / 2 := by have := circuit_htL_pos l.val; omega
  have hlo := hag.prfHtLo l tree leaf ⟨0, hp0⟩
  have hhi := hag.prfHtHi l tree leaf ⟨0, hp0⟩ (by simpa using circuit_one_lt_htL l.val)
  simp only [Nat.mul_zero, Nat.zero_add] at hlo hhi
  unfold padLeafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rw [hlo, hhi, ← hag.site]
  simp only [canonicalQuery, siteQuery]
  rw [parents_htLeaf_pad l tree leaf hpad]
  rfl

theorem eval_treehashM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV l.val saveV) :
    ∀ height (hh : height ≤ htHeight l.val) base (hb : base < 2 ^ (htHeight l.val - height)),
      let res := evalWithAnswerFn h (treehashM skSeed l.val tree.val targetLeaf saveV height base)
      res.1 = v.raw (htTreeLabel l tree height base hh hb) ∧
      ∀ (tl : Fin (2 ^ htHeight l.val)) vf, targetLeaf = some tl.val → saveV = some vf → tl.val / 2 ^ height = base →
        tl.val < htN l.val →
        res.2.1 = htAuthPath v l tree tl height hh ∧
        res.2.2 = htSavedChainsOfFn v l tree tl vf := by
  intro height
  induction height with
  | zero =>
    intro hh base hb
    have hlt : base < 2 ^ htHeight l.val := by simpa using hb
    let lf : Fin (2 ^ htHeight l.val) := ⟨base, hlt⟩
    unfold treehashM
    by_cases hpres : base < htN l.val
    · simp only [hpres, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      let sv' : Option (Nat → Nat) := match targetLeaf with | some tl => if tl = base then saveV else none | none => none
      have hsv' : validSaveV l.val sv' := by
        cases targetLeaf with
        | none => trivial
        | some tl =>
          by_cases heq : tl = base
          · simp only [sv', heq, ↓reduceIte]; exact hsv
          · simp only [sv', heq, ↓reduceIte]; trivial
      have hlf := eval_leafM_honest hag l tree lf hpres sv' hsv'
      have hnd : (evalWithAnswerFn h (leafM skSeed l.val tree.val base sv')).1 = v.raw (.htLeaf l tree lf) := by
        rw [raw_htLeaf_present v l tree lf hpres]; exact congrArg Prod.fst hlf
      refine ⟨hnd, fun tl vf htl hvf hdiv _ => ?_⟩
      subst htl hvf
      simp only [pow_zero, Nat.div_one] at hdiv
      have htlEq : tl = lf := Fin.ext hdiv
      subst htlEq
      have hsvEq : sv' = some vf := by dsimp only [sv']; simp [hdiv]
      have hlf2 := eval_leafM_honest hag l tree lf hpres (some vf) hsv
      have hsv2 : (evalWithAnswerFn h (leafM skSeed l.val tree.val base (some vf))).2 =
          htSavedChainsOfFn v l tree lf vf :=
        congrArg Prod.snd hlf2
      exact ⟨by simp [htAuthPath],
        (congrArg (fun s => (evalWithAnswerFn h (leafM skSeed l.val tree.val base s)).2) hsvEq).trans hsv2⟩
    · simp only [hpres, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      refine ⟨(eval_padLeafM_honest hag l tree lf hpres).trans (raw_htLeaf_pad v l tree lf).symm,
        fun tl vf _ _ hdiv htlN => ?_⟩
      simp only [pow_zero, Nat.div_one] at hdiv
      exact absurd (hdiv ▸ htlN) hpres
  | succ height ih =>
    intro hh base hb
    have hltH : height < htHeight l.val := by omega
    have hPow : 2 ^ (htHeight l.val - height) = 2 * 2 ^ (htHeight l.val - (height + 1)) := by
      rw [show htHeight l.val - height = (htHeight l.val - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
    have hbL : 2 * base < 2 ^ (htHeight l.val - height) := by rw [hPow]; omega
    have hbR : 2 * base + 1 < 2 ^ (htHeight l.val - height) := by rw [hPow]; omega
    have ihL := ih (by omega) (2 * base) hbL
    have ihR := ih (by omega) (2 * base + 1) hbR
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    generalize hLEq : evalWithAnswerFn h (treehashM skSeed l.val tree.val targetLeaf saveV height (2 * base)) = resL at ihL ⊢
    generalize hREq : evalWithAnswerFn h (treehashM skSeed l.val tree.val targetLeaf saveV height (2 * base + 1)) = resR at ihR ⊢
    rcases resL with ⟨lNd, authL, svL⟩
    rcases resR with ⟨rNd, authR, svR⟩
    dsimp only at ihL ihR ⊢
    have hlEq : lNd = v.raw (htTreeLabel l tree height (2 * base) (by omega) hbL) := ihL.1
    have hrEq : rNd = v.raw (htTreeLabel l tree height (2 * base + 1) (by omega) hbR) := ihR.1
    have hnode : h (wireH l.val tree.val base height (merkleNodeOf lNd) (merkleNodeOf rNd)) =
        v.raw (htTreeLabel l tree (height + 1) base hh hb) := by
      let hFin : Fin (htHeight l.val) := ⟨height, hltH⟩
      let idxFin : Fin (2 ^ (htHeight l.val - 1 - hFin.val)) :=
        ⟨base, by simpa [hFin, show htHeight l.val - 1 - height = htHeight l.val - (height + 1) by omega] using hb⟩
      have hq : wireH l.val tree.val base height (merkleNodeOf lNd) (merkleNodeOf rNd) =
          canonicalQuery v (.htH l tree hFin idxFin) := by
        rw [canonicalQuery_htH, hlEq, hrEq, labelNode_htTreeLabel, labelNode_htTreeLabel]
      rw [hq, hag.site]
      rfl
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (h (wireH l.val tree.val base height (merkleNodeOf lNd) (merkleNodeOf rNd)), [], [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then
              pure (h (wireH l.val tree.val base height (merkleNodeOf lNd) (merkleNodeOf rNd)),
                authL ++ [merkleNodeOf rNd], svL)
            else if tl / 2 ^ height = 2 * base + 1 then
              pure (h (wireH l.val tree.val base height (merkleNodeOf lNd) (merkleNodeOf rNd)),
                authR ++ [merkleNodeOf lNd], svR)
            else pure (h (wireH l.val tree.val base height (merkleNodeOf lNd) (merkleNodeOf rNd)), [], []))).1 =
        v.raw (htTreeLabel l tree (height + 1) base hh hb) := by
      cases targetLeaf with
      | none => simp [hnode]
      | some tl => dsimp only; split_ifs <;> simp [hnode]
    refine ⟨hfst, fun tl vf htl hvf hdiv htlN => ?_⟩
    subst htl hvf
    dsimp only
    have hcases : tl.val / 2 ^ height = 2 * base ∨ tl.val / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl.val / 2 ^ height) / 2 = base := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    rcases hcases with hL | hR
    · obtain ⟨haL, hsL⟩ := ihL.2 tl vf rfl rfl hL htlN
      simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
      refine ⟨?_, hsL⟩
      rw [haL]
      unfold htAuthPath
      rw [map_finRange_succ]
      apply congrArg₂ List.append rfl
      simp only [List.singleton_inj]
      rw [hrEq, labelNode_htTreeLabel]
      have hsib : siblingIdx (tl.val / 2 ^ height) = 2 * base + 1 := by rw [hL, siblingIdx_two_mul]
      have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - height)) (hb' : b < 2 ^ (htHeight l.val - height)),
          a = b → htTreeLabel l tree height a (by omega) ha = htTreeLabel l tree height b (by omega) hb' := by
        rintro a _ _ _ rfl; rfl
      exact congrArg (fun x => merkleNodeOf (v.raw x)) (hfn _ _ _ _ hsib.symm)
    · have hne : tl.val / 2 ^ height ≠ 2 * base := by omega
      obtain ⟨haR, hsR⟩ := ihR.2 tl vf rfl rfl hR htlN
      rw [if_neg hne, if_pos hR]; simp only [evalWithAnswerFn_pure]
      refine ⟨?_, hsR⟩
      rw [haR]
      unfold htAuthPath
      rw [map_finRange_succ]
      apply congrArg₂ List.append rfl
      simp only [List.singleton_inj]
      rw [hlEq, labelNode_htTreeLabel]
      have hsib : siblingIdx (tl.val / 2 ^ height) = 2 * base := by rw [hR, siblingIdx_two_mul_add_one]
      have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - height)) (hb' : b < 2 ^ (htHeight l.val - height)),
          a = b → htTreeLabel l tree height a (by omega) ha = htTreeLabel l tree height b (by omega) hb' := by
        rintro a _ _ _ rfl; rfl
      exact congrArg (fun x => merkleNodeOf (v.raw x)) (hfn _ _ _ _ hsib.symm)

/-- `skip_top` target leaf (`leafSkipM`): the revealed chain nodes, no tails, no WOTS leaf hash. -/
theorem eval_leafSkipM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (vf : Nat → Nat) (hsv : validSaveV l.val (some vf)) :
    evalWithAnswerFn h (leafSkipM skSeed l.val tree.val leaf.val vf) = htSavedChainsOfFn v l tree leaf vf := by
  have hchain : ∀ ci : Fin (htL l.val),
      evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val 0 (htW l.val - 1 - vf ci.val)
        (seedNode (v.sv (.ht l tree leaf ci)))) =
      labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)) := by
    intro ci
    have hc := eval_chainM_ht_honest hag l tree leaf ci (htW l.val - 1 - vf ci.val) 0 (by omega)
    simp only [Nat.zero_add] at hc
    exact hc
  have hgo : ∀ (rem pair : Nat) (hrem : pair + rem = (htL l.val + 1) / 2) (saved : List Node),
      saved = (List.finRange (min (htL l.val) (2 * pair))).reverse.map (fun ci =>
          labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) →
      evalWithAnswerFn h (leafSkipM.goPairs skSeed l.val tree.val leaf.val vf (htL l.val) (htW l.val - 1) pair rem saved) =
        htSavedChainsOfFn v l tree leaf vf := by
    intro rem
    induction rem with
    | zero =>
      intro pair hrem saved hsaved
      have hmin : min (htL l.val) (2 * pair) = htL l.val := by omega
      simp only [leafSkipM.goPairs, evalWithAnswerFn_pure]
      rw [hsaved, ← List.map_reverse, List.reverse_reverse]
      unfold htSavedChainsOfFn
      exact map_finRange_congr hmin _ _ (fun i _ _ => rfl)
    | succ rem ih =>
      intro pair hrem saved hsaved
      have hpLt : pair < (htL l.val + 1) / 2 := by omega
      have h2p : 2 * pair < htL l.val := by omega
      let pairFin : Fin ((htL l.val + 1) / 2) := ⟨pair, hpLt⟩
      let c0 : Fin (htL l.val) := ⟨2 * pair, h2p⟩
      unfold leafSkipM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hs0 : seedNode ((h (wirePrfHt l.val tree.val leaf.val pair skSeed)).extractLsb' 0 128) =
          seedNode (v.sv (.ht l tree leaf c0)) := by
        congr 1; exact hag.prfHtLo l tree leaf pairFin
      rw [hs0, hchain c0]
      by_cases hci1 : 2 * pair + 1 < htL l.val
      · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind]
        let c1 : Fin (htL l.val) := ⟨2 * pair + 1, hci1⟩
        have hs1 : seedNode ((h (wirePrfHt l.val tree.val leaf.val pair skSeed)).extractLsb' 128 128) =
            seedNode (v.sv (.ht l tree leaf c1)) := by
          congr 1; exact hag.prfHtHi l tree leaf pairFin hci1
        rw [hs1, hchain c1]
        apply ih (pair + 1) (by omega)
        rw [hsaved]
        have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
            (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
            (List.finRange (min (htL l.val) (2 * pair))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
            [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _)),
             labelNode v (htChainLabel l tree leaf c1 (htW l.val - 1 - vf (2 * pair + 1)) (Nat.sub_le _ _))] := by
          have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = (2 * pair + 1) + 1)
            (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun ci : Fin ((2 * pair + 1) + 1) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun _ _ _ => rfl)
          have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
            (fun ci : Fin (min (htL l.val) (2 * pair)) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun ci : Fin (2 * pair) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun _ _ _ => rfl)
          rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
        rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
      · simp only [hci1, ↓reduceIte]
        apply ih (pair + 1) (by omega)
        rw [hsaved]
        have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
            (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
            (List.finRange (min (htL l.val) (2 * pair))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
            [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _))] := by
          have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = 2 * pair + 1)
            (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun ci : Fin (2 * pair + 1) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun _ _ _ => rfl)
          have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
            (fun ci : Fin (min (htL l.val) (2 * pair)) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun ci : Fin (2 * pair) =>
              labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
            (fun _ _ _ => rfl)
          rw [hA, hB, map_finRange_succ]
        rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
  unfold leafSkipM
  exact hgo ((htL l.val + 1) / 2) 0 (by simp) [] (by simp)

theorem htAuthPath_succ (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (tl : Fin (2 ^ htHeight l.val)) (height : Nat) (hh : height + 1 ≤ htHeight l.val) :
    htAuthPath v l tree tl (height + 1) hh =
      htAuthPath v l tree tl height (by omega) ++
        [merkleNodeOf (v.raw (htTreeLabel l tree height (siblingIdx (tl.val / 2 ^ height)) (by omega)
          (siblingIdx_div_pow_lt tl.isLt (by omega))))] := by
  unfold htAuthPath
  rw [map_finRange_succ, labelNode_htTreeLabel]

/-- `skip_top` signer tree (`treehashSkipM`): the auth path and the target's revealed chains. -/
theorem eval_treehashSkipM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (tl : Fin (2 ^ htHeight l.val))
    (vf : Nat → Nat) (hsv : validSaveV l.val (some vf)) :
    ∀ height (hh : height ≤ htHeight l.val) base (_hb : base < 2 ^ (htHeight l.val - height)),
      tl.val / 2 ^ height = base →
      evalWithAnswerFn h (treehashSkipM skSeed l.val tree.val tl.val vf height base) =
        (htAuthPath v l tree tl height hh, htSavedChainsOfFn v l tree tl vf) := by
  intro height
  induction height with
  | zero =>
    intro hh base _ hdiv
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    unfold treehashSkipM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [eval_leafSkipM_honest hag l tree tl vf hsv]
    simp [htAuthPath]
  | succ height ih =>
    intro hh base hb hdiv
    have hltH : height < htHeight l.val := by omega
    have hPow : 2 ^ (htHeight l.val - height) = 2 * 2 ^ (htHeight l.val - (height + 1)) := by
      rw [show htHeight l.val - height = (htHeight l.val - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
    have hbL : 2 * base < 2 ^ (htHeight l.val - height) := by rw [hPow]; omega
    have hbR : 2 * base + 1 < 2 ^ (htHeight l.val - height) := by rw [hPow]; omega
    have hcases : tl.val / 2 ^ height = 2 * base ∨ tl.val / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl.val / 2 ^ height) / 2 = base := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - height)) (hb' : b < 2 ^ (htHeight l.val - height)),
        a = b → htTreeLabel l tree height a (by omega) ha = htTreeLabel l tree height b (by omega) hb' := by
      rintro a _ _ _ rfl; rfl
    unfold treehashSkipM
    rcases hcases with hL | hR
    · simp only [hL, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [ih (by omega) (2 * base) hbL hL]
      have hr := (eval_treehashM_ht_honest hag l tree none none trivial height (by omega) (2 * base + 1) hbR).1
      generalize hrEq : evalWithAnswerFn h (treehashM skSeed l.val tree.val none none height (2 * base + 1)) = rr at hr
      rcases rr with ⟨rNd, _, _⟩
      dsimp only at hr ⊢
      rw [htAuthPath_succ, hr]
      have hsib : siblingIdx (tl.val / 2 ^ height) = 2 * base + 1 := by rw [hL, siblingIdx_two_mul]
      rw [hfn _ _ _ _ hsib]
    · have hne : tl.val / 2 ^ height ≠ 2 * base := by omega
      simp only [hne, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [ih (by omega) (2 * base + 1) hbR hR]
      have hl := (eval_treehashM_ht_honest hag l tree none none trivial height (by omega) (2 * base) hbL).1
      generalize hlEq : evalWithAnswerFn h (treehashM skSeed l.val tree.val none none height (2 * base)) = rr at hl
      rcases rr with ⟨lNd, _, _⟩
      dsimp only at hl ⊢
      rw [htAuthPath_succ, hl]
      have hsib : siblingIdx (tl.val / 2 ^ height) = 2 * base := by rw [hR, siblingIdx_two_mul_add_one]
      rw [hfn _ _ _ _ hsib]

/-- Merged layer tree (`treeTopM`): the root's two children, the auth path and the target's chains. -/
theorem eval_treeTopM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (tl : Fin (2 ^ htHeight l.val))
    (htl : tl.val < htN l.val) (vf : Nat → Nat) (hsv : validSaveV l.val (some vf)) :
    evalWithAnswerFn h (treeTopM skSeed l.val tree.val (some tl.val) (some vf)) =
      (htTreeChildren v l tree, htAuthPath v l tree tl (htHeight l.val) le_rfl, htSavedChainsOfFn v l tree tl vf) := by
  have hpos := htHeight_pos l.val
  have hb0 : 0 < 2 ^ (htHeight l.val - (htHeight l.val - 1)) := by positivity
  have hb1 : 1 < 2 ^ (htHeight l.val - (htHeight l.val - 1)) := by
    rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide
  have hL := eval_treehashM_ht_honest hag l tree (some tl.val) (some vf) hsv (htHeight l.val - 1) (Nat.sub_le _ _) 0 hb0
  have hR := eval_treehashM_ht_honest hag l tree (some tl.val) (some vf) hsv (htHeight l.val - 1) (Nat.sub_le _ _) 1 hb1
  have htlDiv : tl.val / 2 ^ (htHeight l.val - 1) < 2 := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_succ, show htHeight l.val - 1 + 1 = htHeight l.val by omega]; exact tl.isLt
  unfold treeTopM
  simp only [evalWithAnswerFn_bind]
  generalize hLEq : evalWithAnswerFn h (treehashM skSeed l.val tree.val (some tl.val) (some vf) (htHeight l.val - 1) 0) = resL at hL ⊢
  generalize hREq : evalWithAnswerFn h (treehashM skSeed l.val tree.val (some tl.val) (some vf) (htHeight l.val - 1) 1) = resR at hR ⊢
  rcases resL with ⟨lNd, authL, svL⟩
  rcases resR with ⟨rNd, authR, svR⟩
  dsimp only at hL hR ⊢
  have hch : (merkleNodeOf lNd, merkleNodeOf rNd) = htTreeChildren v l tree := by
    rw [hL.1, hR.1]; unfold htTreeChildren; rw [labelNode_htTreeLabel, labelNode_htTreeLabel]
  have hsplit := htAuthPath_succ v l tree tl (htHeight l.val - 1) (by omega)
  have hhEq : htHeight l.val - 1 + 1 = htHeight l.val := by omega
  have hfnA : ∀ (a b : Nat) (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val), a = b →
      htAuthPath v l tree tl a ha = htAuthPath v l tree tl b hb := by rintro a _ _ _ rfl; rfl
  have hfnT : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - (htHeight l.val - 1)))
      (hb : b < 2 ^ (htHeight l.val - (htHeight l.val - 1))), a = b →
      htTreeLabel l tree (htHeight l.val - 1) a (Nat.sub_le _ _) ha =
        htTreeLabel l tree (htHeight l.val - 1) b (Nat.sub_le _ _) hb := by rintro a _ _ _ rfl; rfl
  have h01 : tl.val / 2 ^ (htHeight l.val - 1) = 0 ∨ tl.val / 2 ^ (htHeight l.val - 1) = 1 := by
    generalize tl.val / 2 ^ (htHeight l.val - 1) = q at htlDiv ⊢; omega
  rcases h01 with h0 | h1
  · obtain ⟨haL, hsL⟩ := hL.2 tl vf rfl rfl h0 htl
    simp only [h0, ↓reduceIte, evalWithAnswerFn_pure]
    rw [hch, haL, hsL, hfnA (htHeight l.val) (htHeight l.val - 1 + 1) le_rfl (by omega) hhEq.symm, hsplit, hR.1]
    have hsib : siblingIdx (tl.val / 2 ^ (htHeight l.val - 1)) = 1 := by rw [h0]; rfl
    rw [hfnT _ _ _ _ hsib]
  · obtain ⟨haR, hsR⟩ := hR.2 tl vf rfl rfl h1 htl
    simp only [h1, Nat.one_ne_zero, ↓reduceIte, evalWithAnswerFn_pure]
    rw [hch, haR, hsR, hfnA (htHeight l.val) (htHeight l.val - 1 + 1) le_rfl (by omega) hhEq.symm, hsplit, hL.1]
    have hsib : siblingIdx (tl.val / 2 ^ (htHeight l.val - 1)) = 0 := by rw [h1]; rfl
    rw [hfnT _ _ _ _ hsib]

/-- One signer HT layer (`htLayerSignM`): merged layers return the root's children; every layer returns its
    auth path and the target's revealed chains. -/
theorem eval_htLayerSignM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (tl : Fin (2 ^ htHeight l.val))
    (htl : tl.val < htN l.val) (vf : Nat → Nat) (hsv : validSaveV l.val (some vf)) :
    let res := evalWithAnswerFn h (htLayerSignM skSeed l.val tree.val tl.val vf)
    res.1 = (if l.val < 3 then htTreeChildren v l tree else (0, 0)) ∧
    res.2.1 = htAuthPath v l tree tl (htHeight l.val) le_rfl ∧ res.2.2 = htSavedChainsOfFn v l tree tl vf := by
  unfold htLayerSignM
  by_cases hm : l.val < 3
  · have hmb : htMerged l.val = true := by simp [htMerged, hm]
    simp only [hmb, ↓reduceIte]
    rw [eval_treeTopM_honest hag l tree tl htl vf hsv]
    exact ⟨by rw [if_pos hm], rfl, rfl⟩
  · have hmb : htMerged l.val = false := by simp [htMerged, hm]
    simp only [hmb, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hdiv : tl.val / 2 ^ htHeight l.val = 0 := Nat.div_eq_of_lt tl.isLt
    rw [eval_treehashSkipM_honest hag l tree tl vf hsv (htHeight l.val) le_rfl 0 (by simp) hdiv]
    exact ⟨by rw [if_neg hm], rfl, rfl⟩

theorem htLeaf_lt_htN_of_lt_posLimit {p : Nat} (hp : p < 2 ^ H_TOTAL) (hlim : p < POS_LIMIT)
    (l : Fin D_LAYERS) : htLeaf l.val p < htN l.val := by
  have h1 := (posInRange_iff (by simpa [H_TOTAL] using hp)).mpr hlim
  unfold posInRange at h1
  have h2 := List.all_eq_true.mp h1 l.val (List.mem_range.mpr (by have := l.isLt; unfold D_LAYERS at this; omega))
  simpa using h2

/-- The honest `H_wots` input pair carried into HT layer `D_LAYERS - rem` (`rem = 4`: forest children; `rem ∈ 1..3`:
    children of the merged root of the previous layer's tree; `rem = 0`: the top layer's dummy `(0, 0)`). -/
private def curPair (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (rem : Nat) (hrem : rem ≤ D_LAYERS) : Node × Node :=
  if rem = D_LAYERS then forestChildren v pos
  else if rem = 0 then (0, 0)
  else
    let prevL : Fin D_LAYERS := ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩
    htTreeChildren v prevL ⟨htTree prevL.val pos.val, htTree_lt prevL.val prevL.isLt pos.isLt⟩

private theorem htTreeChildren_congr (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l1 l2 : Fin D_LAYERS)
    (hl : l1 = l2) :
    htTreeChildren v l1 ⟨htTree l1.val pos.val, htTree_lt l1.val l1.isLt pos.isLt⟩ =
      htTreeChildren v l2 ⟨htTree l2.val pos.val, htTree_lt l2.val l2.isLt pos.isLt⟩ := by
  subst hl; rfl

private theorem curPair_succ (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (rem : Nat) (hrem : rem + 1 ≤ D_LAYERS) :
    curPair v pos (rem + 1) hrem =
      honestMsgPair v (wotsLeafOfPos ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩ pos) := by
  by_cases hrem3 : rem = 3
  · subst hrem3
    have h4 : (3 + 1 : Nat) = D_LAYERS := rfl
    simp only [curPair, h4, ↓reduceIte]
    exact (honestMsgPair_wotsLeafOfPos_zero v pos).symm
  · have hne4 : rem + 1 ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
    simp only [curPair, hne4, Nat.add_one_ne_zero, ↓reduceIte]
    have hlt3 : 3 - (rem + 1) < 3 := by omega
    have hlEq : (⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩ : Fin D_LAYERS) =
        ⟨3 - (rem + 1) + 1, by unfold D_LAYERS; omega⟩ := Fin.ext (by dsimp only; unfold D_LAYERS at hrem ⊢; omega)
    rw [hlEq, honestMsgPair_wotsLeafOfPos_succ v (3 - (rem + 1)) hlt3 pos]
    exact htTreeChildren_congr v pos _ _ (Fin.ext (by dsimp only; unfold D_LAYERS; omega))

private theorem flatMap_layers_succ {α : Type} (rem : Nat) (hrem : rem + 1 ≤ D_LAYERS)
    (F : Fin D_LAYERS → List α) :
    (List.finRange (rem + 1)).flatMap (fun i : Fin (rem + 1) => F ⟨D_LAYERS - (rem + 1) + i.val, by omega⟩) =
      F ⟨D_LAYERS - (rem + 1), by omega⟩ ++
        (List.finRange rem).flatMap (fun i : Fin rem => F ⟨D_LAYERS - rem + i.val, by omega⟩) := by
  rw [flatMap_finRange_succ_cons]
  congr 1
  apply List.flatMap_congr; intro i _
  congr 1; apply Fin.ext; dsimp only; omega

private theorem map_layers_succ {α : Type} (rem : Nat) (hrem : rem + 1 ≤ D_LAYERS)
    (F : Fin D_LAYERS → α) :
    (List.finRange (rem + 1)).map (fun i : Fin (rem + 1) => F ⟨D_LAYERS - (rem + 1) + i.val, by omega⟩) =
      F ⟨D_LAYERS - (rem + 1), by omega⟩ ::
        (List.finRange rem).map (fun i : Fin rem => F ⟨D_LAYERS - rem + i.val, by omega⟩) := by
  rw [map_finRange_succ_cons]
  congr 1
  apply List.map_congr_left; intro i _
  congr 1; apply Fin.ext; dsimp only; omega

/-- One step of the honest signer HT loop: the search at layer `l = D_LAYERS - (rem + 1)`, its tree's merged
    children (the next input pair) and the layer's wire pieces. -/
private theorem signHtLoop_step {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (hpos : pos.val < POS_LIMIT)
    (tg : Nat → Nat) (htg : ∀ l : Fin D_LAYERS, tg l.val = topDigitV v (wotsLeafOfPos l pos))
    (rem : Nat) (hrem : rem + 1 ≤ D_LAYERS) (a1 aO aA : List Node) (aC : List Nat) :
    let l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
    let w := wotsLeafOfPos l pos
    evalWithAnswerFn h (signHtLoop skSeed tg (rem + 1) (pos.val / 2 ^ htBitOffset (D_LAYERS - (rem + 1)))
        (curPair v pos (rem + 1) hrem) a1 aO aA aC) =
      match honestWotsSearch h v w with
      | none => none
      | some (ctrL, vHt) =>
        evalWithAnswerFn h (signHtLoop skSeed tg rem (pos.val / 2 ^ htBitOffset (D_LAYERS - rem))
          (curPair v pos rem (by omega))
          (a1 ++ [(htSavedChains v l w.tree w.leaf vHt).getD (step1Idx l.val vHt) 0])
          (aO ++ removeAt (step1Idx l.val vHt) (htSavedChains v l w.tree w.leaf vHt))
          (aA ++ htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl) (ctrL :: aC)) := by
  intro l w
  have hl_eq : l.val = D_LAYERS - (rem + 1) := rfl
  have htree_eq : (pos.val / 2 ^ htBitOffset l.val) / 2 ^ htHeight l.val = w.tree.val := by
    rw [ht_remPos_div]; rfl
  have hleaf_eq : (pos.val / 2 ^ htBitOffset l.val) % 2 ^ htHeight l.val = w.leaf.val := by
    rw [ht_remPos_mod]; rfl
  have hcur := curPair_succ v pos rem hrem
  conv_lhs => unfold signHtLoop
  simp only [show D_LAYERS - (rem + 1) = l.val from rfl]
  simp only [htree_eq, hleaf_eq, hcur, htg l]
  rw [evalWithAnswerFn_bind]
  show evalWithAnswerFn h (match honestWotsSearch h v w with
    | none => pure none
    | some (ctrL, vHt) => _) = _
  cases hs : honestWotsSearch h v w with
  | none => rfl
  | some pW =>
    rcases pW with ⟨ctrL, vHt⟩
    dsimp only
    rw [evalWithAnswerFn_bind]
    obtain ⟨-, -, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ 0 ctrL vHt
      (by unfold honestWotsSearch at hs; exact hs)
    have hsv : validSaveV l.val (some (htVf vHt)) := htVf_validSaveV (decodeTargetC_valid hdecW)
    have htl : w.leaf.val < htN l.val := htLeaf_lt_htN_of_lt_posLimit pos.isLt hpos l
    have hls := eval_htLayerSignM_honest hag l w.tree w.leaf htl (htVf vHt) hsv
    generalize hlsEq : evalWithAnswerFn h (htLayerSignM skSeed l.val w.tree.val w.leaf.val (htVf vHt)) = ls at hls
    rcases ls with ⟨next, authL, chainsL⟩
    obtain ⟨hnext, hauth, hch⟩ := hls
    dsimp only at hnext hauth hch ⊢
    have hchEq : chainsL = htSavedChains v l w.tree w.leaf vHt := by
      rw [hch]
      unfold htSavedChainsOfFn htSavedChains
      apply List.map_congr_left
      intro ci _
      have h23 : ci.val < 24 := lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)
      simp only [htVf, h23, ↓reduceDIte]
    have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem) := by
      by_cases hrem0 : rem = 0
      · subst hrem0
        have hl3 : l.val = 3 := by dsimp only [l, D_LAYERS]
        change htTree l.val pos.val = pos.val / 2 ^ htBitOffset D_LAYERS
        rw [hl3, htTree_three_eq_zero pos.isLt]
        symm
        exact Nat.div_eq_of_lt (by simp [D_LAYERS, htBitOffset]; exact pos.isLt)
      · have hlt3 : l.val < 3 := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
        have hsucc : l.val + 1 = D_LAYERS - rem := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
        change htTree l.val pos.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem)
        rw [← hsucc]
        exact ht_remPos_next l.val hlt3 pos.val
    have hnextEq : next = curPair v pos rem (by omega) := by
      rw [hnext]
      by_cases hrem0 : rem = 0
      · subst hrem0
        have hl3 : ¬ l.val < 3 := by dsimp only [l, D_LAYERS]; omega
        rw [if_neg hl3]; simp [curPair, D_LAYERS]
      · have hlt3 : l.val < 3 := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
        have hne4 : rem ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
        rw [if_pos hlt3]
        simp only [curPair, hne4, hrem0, ↓reduceIte]
        exact htTreeChildren_congr v pos l _ (Fin.ext (by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega))
    rw [htreeNext, hnextEq, hauth, hchEq]

theorem eval_signHtLoop_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (hpos : pos.val < POS_LIMIT)
    (tg : Nat → Nat) (htg : ∀ l : Fin D_LAYERS, tg l.val = topDigitV v (wotsLeafOfPos l pos))
    (acc1 accO accA res1 resO resA : List Node) (resC : List Nat)
    (hsg : evalWithAnswerFn h (signHtLoop skSeed tg D_LAYERS pos.val (forestChildren v pos) acc1 accO accA []) =
      some (res1, resO, resA, resC)) :
    ∃ (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      (∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l pos) = some (ctrs l, cws l)) ∧
      res1 = acc1 ++ canonicalHtStep1 v pos cws ∧
      resO = accO ++ canonicalHtOthers v pos cws ∧
      resA = accA ++ canonicalHtAuths v pos ∧
      resC = (List.finRange D_LAYERS).map ctrs := by
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ D_LAYERS) (a1 aO aA : List Node) (aC : List Nat)
      (r1 rO rA : List Node) (rC : List Nat),
      evalWithAnswerFn h (signHtLoop skSeed tg rem (pos.val / 2 ^ htBitOffset (D_LAYERS - rem)) (curPair v pos rem hrem)
        a1 aO aA aC) = some (r1, rO, rA, rC) →
      ∃ (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
        (∀ i : Fin rem, honestWotsSearch h v (wotsLeafOfPos ⟨D_LAYERS - rem + i.val, by omega⟩ pos) =
          some (ctrs ⟨D_LAYERS - rem + i.val, by omega⟩, cws ⟨D_LAYERS - rem + i.val, by omega⟩)) ∧
        r1 = a1 ++ (List.finRange rem).flatMap (fun i => htStep1Piece v pos cws ⟨D_LAYERS - rem + i.val, by omega⟩) ∧
        rO = aO ++ (List.finRange rem).flatMap (fun i => htOthersPiece v pos cws ⟨D_LAYERS - rem + i.val, by omega⟩) ∧
        rA = aA ++ (List.finRange rem).flatMap (fun i => htAuthPiece v pos ⟨D_LAYERS - rem + i.val, by omega⟩) ∧
        rC = aC.reverse ++ (List.finRange rem).map (fun i => ctrs ⟨D_LAYERS - rem + i.val, by omega⟩) := by
    intro rem
    induction rem with
    | zero =>
      intro _ a1 aO aA aC r1 rO rA rC heq
      simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨fun _ => 0, fun _ _ => 0, fun i => Fin.elim0 i, by simp, by simp, by simp, by simp⟩
    | succ rem ih =>
      intro hrem a1 aO aA aC r1 rO rA rC heq
      rw [signHtLoop_step hag pos hpos tg htg rem hrem a1 aO aA aC] at heq
      set l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      set w := wotsLeafOfPos l pos
      cases hs : honestWotsSearch h v w with
      | none => rw [hs] at heq; cases heq
      | some pW =>
        rw [hs] at heq
        rcases pW with ⟨ctrL, vHt⟩
        dsimp only at heq
        obtain ⟨ctrs', cws', hihS, hih1, hihO, hihA, hihC⟩ := ih (by omega) _ _ _ _ r1 rO rA rC heq
        have hneL : ∀ i : Fin rem, (⟨D_LAYERS - rem + i.val, by omega⟩ : Fin D_LAYERS) ≠ l := by
          intro i hc; have := congrArg Fin.val hc; dsimp only [l] at this; omega
        refine ⟨Function.update ctrs' l ctrL, Function.update cws' l vHt, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i.val = 0
          · have hle : (⟨D_LAYERS - (rem + 1) + i.val, by omega⟩ : Fin D_LAYERS) = l :=
              Fin.ext (by dsimp only [l]; omega)
            rw [hle, Function.update_self, Function.update_self]; exact hs
          · have hle : (⟨D_LAYERS - (rem + 1) + i.val, by omega⟩ : Fin D_LAYERS) =
                ⟨D_LAYERS - rem + (i.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hle, Function.update_of_ne (hneL ⟨i.val - 1, by omega⟩),
              Function.update_of_ne (hneL ⟨i.val - 1, by omega⟩)]
            exact hihS ⟨i.val - 1, by omega⟩
        · rw [hih1, flatMap_layers_succ rem hrem, List.append_assoc]
          congr 1
          congr 1
          · have hu : Function.update cws' l vHt ⟨D_LAYERS - (rem + 1), by omega⟩ = vHt :=
              Function.update_self l vHt cws'
            simp only [htStep1Piece, hu]; rfl
          · apply List.flatMap_congr; intro i _
            exact htStep1Piece_congr v pos (Function.update_of_ne (hneL i) _ _).symm
        · rw [hihO, flatMap_layers_succ rem hrem, List.append_assoc]
          congr 1
          congr 1
          · have hu : Function.update cws' l vHt ⟨D_LAYERS - (rem + 1), by omega⟩ = vHt :=
              Function.update_self l vHt cws'
            simp only [htOthersPiece, hu]; rfl
          · apply List.flatMap_congr; intro i _
            exact htOthersPiece_congr v pos (Function.update_of_ne (hneL i) _ _).symm
        · rw [hihA, flatMap_layers_succ rem hrem, List.append_assoc]
          rfl
        · rw [hihC, map_layers_succ rem hrem, List.reverse_cons, List.append_assoc, List.singleton_append]
          congr 1
          congr 1
          · exact (Function.update_self l ctrL ctrs').symm
          · apply List.map_congr_left; intro i _
            exact (Function.update_of_ne (hneL i) _ _).symm
  have h4 := hloop D_LAYERS le_rfl acc1 accO accA [] res1 resO resA resC (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, curPair, ↓reduceIte]
    exact hsg)
  rcases h4 with ⟨ctrs, cws, hS, h1, hO, hA, hC⟩
  have hl0 : ∀ l : Fin D_LAYERS, (⟨D_LAYERS - D_LAYERS + l.val, by omega⟩ : Fin D_LAYERS) = l :=
    fun l => Fin.ext (by dsimp only; omega)
  refine ⟨ctrs, cws, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    have hSl := hS l
    rw [hl0] at hSl
    exact hSl
  · rw [h1]; congr 1
  · rw [hO]; congr 1
  · rw [hA]; congr 1
  · rw [hC]; simp only [List.reverse_nil, List.nil_append]
    apply List.map_congr_left; intro l _; rw [hl0]

/-- The signer HT loop is rejected (`none`) iff some layer's honest `H_wots` search is exhausted. -/
theorem eval_signHtLoop_none_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (hpos : pos.val < POS_LIMIT)
    (tg : Nat → Nat) (htg : ∀ l : Fin D_LAYERS, tg l.val = topDigitV v (wotsLeafOfPos l pos))
    (acc1 accO accA : List Node)
    (hsg : evalWithAnswerFn h (signHtLoop skSeed tg D_LAYERS pos.val (forestChildren v pos) acc1 accO accA []) = none) :
    ∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l pos) = none := by
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ D_LAYERS) (a1 aO aA : List Node) (aC : List Nat),
      evalWithAnswerFn h (signHtLoop skSeed tg rem (pos.val / 2 ^ htBitOffset (D_LAYERS - rem)) (curPair v pos rem hrem)
        a1 aO aA aC) = none →
      ∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l pos) = none := by
    intro rem
    induction rem with
    | zero =>
      intro _ a1 aO aA aC heq
      simp [signHtLoop] at heq
    | succ rem ih =>
      intro hrem a1 aO aA aC heq
      rw [signHtLoop_step hag pos hpos tg htg rem hrem a1 aO aA aC] at heq
      cases hs : honestWotsSearch h v (wotsLeafOfPos ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩ pos) with
      | none => exact ⟨_, hs⟩
      | some pW =>
        rw [hs] at heq
        rcases pW with ⟨ctrL, vHt⟩
        exact ih (by omega) _ _ _ _ heq
  exact hloop D_LAYERS le_rfl acc1 accO accA [] (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, curPair, ↓reduceIte]
    exact hsg)

/-- The signer's table target is the circuit's gate target. -/
theorem gateTgt_eq_V {h : Hash} {skSeed : BitVec 128} {v : CircuitVals} (hag : AgreesOnCircuit h skSeed v)
    {tbl : Nat → Nat → BitVec 256} (htbl : TopCanon h skSeed tbl) (pos : Fin (2 ^ H_TOTAL)) :
    gateTgt tbl pos.val = gateTgtV v pos := by
  unfold gateTgt gateTgtV gcNodeV
  congr 2
  rw [htbl GC_LEVEL _ (by decide) (gc_sib_lt pos)]
  unfold canonTop
  exact (eval_treehashM_ht_honest hag ⟨3, by decide⟩ ⟨0, by decide⟩ none none trivial GC_LEVEL (by decide) _
    (gc_sib_lt pos)).1

theorem decodeHMsgT_eq_V {h : Hash} {skSeed : BitVec 128} {v : CircuitVals} (hag : AgreesOnCircuit h skSeed v)
    {tbl : Nat → Nat → BitVec 256} (htbl : TopCanon h skSeed tbl) (ans : BitVec 256) :
    decodeHMsgT tbl ans = decodeHMsgV v ans := by
  unfold decodeHMsgT decodeHMsgV
  rw [gateTgt_eq_V hag htbl ⟨(extractPos ans).toNat, (extractPos ans).isLt⟩]

/-- The signer's table node `auth[3][8]` is the circuit's. -/
theorem topNodeOf_eq_V {h : Hash} {skSeed : BitVec 128} {v : CircuitVals} (hag : AgreesOnCircuit h skSeed v)
    {tbl : Nat → Nat → BitVec 256} (htbl : TopCanon h skSeed tbl) (pos : Fin (2 ^ H_TOTAL)) :
    topNodeOf tbl pos.val = gcNodeV v pos := by
  unfold topNodeOf gcNodeV
  congr 1
  rw [htbl GC_LEVEL _ (by decide) (gc_sib_lt pos)]
  unfold canonTop
  exact (eval_treehashM_ht_honest hag ⟨3, by decide⟩ ⟨0, by decide⟩ none none trivial GC_LEVEL (by decide) _
    (gc_sib_lt pos)).1

/-- The signer's layer targets are the circuit's target digits. -/
theorem layerTgt_eq_V {h : Hash} {skSeed : BitVec 128} {v : CircuitVals} (hag : AgreesOnCircuit h skSeed v)
    {tbl : Nat → Nat → BitVec 256} (htbl : TopCanon h skSeed tbl) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) :
    layerTgt tbl pos.val l.val = topDigitV v (wotsLeafOfPos l pos) := by
  unfold layerTgt
  rw [topNodeOf_eq_V hag htbl pos, topDigitV_wotsLeafOfPos]

/-- **Honest PR trial loop** (`signTryLoop`): an accepted run names the first accepted trial `j`; every earlier
    trial `i ≤ k < j` is rejected (`TrialRejected`). -/
theorem eval_signTryLoop_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) {tbl : Nat → Nat → BitVec 256} (htbl : TopCanon h skSeed tbl)
    (r0 : RVal) (msg : Message) :
    ∀ fuel i res, evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg fuel i) = some res →
      ∃ (j : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
        i ≤ j ∧ j < i + fuel ∧ (∀ k, i ≤ k → k < j → TrialRejected h v r0 msg k) ∧
        decodeHMsgV v (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        (∀ l : Fin D_LAYERS,
          honestWotsSearch h v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
        res = (rAt r0 j, canonicalBgsFtsNodes v gd,
          (canonicalHtStep1 v ⟨gd.pos.toNat, gd.pos.isLt⟩ cws, canonicalHtOthers v ⟨gd.pos.toNat, gd.pos.isLt⟩ cws,
           canonicalHtAuths v ⟨gd.pos.toNat, gd.pos.isLt⟩, (List.finRange D_LAYERS).map ctrs)) := by
  intro fuel
  induction fuel with
  | zero => intro i res heq; simp [signTryLoop] at heq
  | succ fuel ih =>
    intro i res heq
    unfold signTryLoop at heq
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, decodeHMsgT_eq_V hag htbl] at heq
    cases hdec : decodeHMsgV v (h (wireHMsg (rAt r0 i) msg)) with
    | none =>
      rw [hdec] at heq
      obtain ⟨j, gd, ctrs, cws, hij, hjf, hrej, hd, hS, hres⟩ := ih (i + 1) res heq
      refine ⟨j, gd, ctrs, cws, by omega, by omega, fun k hik hkj => ?_, hd, hS, hres⟩
      by_cases hki : k = i
      · subst hki; intro gd' hgd'; rw [hdec] at hgd'; cases hgd'
      · exact hrej k (by omega) hkj
    | some gd =>
      rw [hdec] at heq
      dsimp only at heq
      simp only [evalWithAnswerFn_bind] at heq
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      rw [eval_bgsSignFtsM_honest hag gd] at heq
      dsimp only at heq
      rw [evalWithAnswerFn_signHtLoopG_gd h skSeed tbl htbl (layerTgt tbl gd.pos.toNat) gd] at heq
      cases hht : evalWithAnswerFn h (signHtLoop skSeed (layerTgt tbl gd.pos.toNat) D_LAYERS pos.val
          (forestChildren v pos) [] [] [] []) with
      | none =>
        rw [hht] at heq
        obtain ⟨j, gd', ctrs, cws, hij, hjf, hrej, hd, hS, hres⟩ := ih (i + 1) res heq
        refine ⟨j, gd', ctrs, cws, by omega, by omega, fun k hik hkj => ?_, hd, hS, hres⟩
        by_cases hki : k = i
        · subst hki
          intro gd'' hgd''
          rw [hdec] at hgd''; cases hgd''
          exact eval_signHtLoop_none_honest hag pos gd.inRange _ (layerTgt_eq_V hag htbl pos) [] [] [] hht
        · exact hrej k (by omega) hkj
      | some htRes =>
        rw [hht] at heq
        rcases htRes with ⟨s1s, oths, auths, ctrsHt⟩
        simp only [evalWithAnswerFn_pure, Option.some.injEq] at heq
        obtain ⟨ctrs, cws, hS, h1, hO, hA, hC⟩ :=
          eval_signHtLoop_honest hag pos gd.inRange _ (layerTgt_eq_V hag htbl pos) [] [] [] s1s oths auths ctrsHt hht
        refine ⟨i, gd, ctrs, cws, le_rfl, by omega, fun k hik hki => absurd hki (by omega), hdec, hS, ?_⟩
        rw [← heq]
        simp only [List.nil_append] at h1 hO hA
        rw [h1, hO, hA, hC]

/-- **Honest signing** (`CONTRACT_2899.md` §6): every signature names its first accepted trial `i < 2^27`
    (`R_i = R_0 + i`), every earlier trial is rejected, and the signature is the canonical wire view. -/
theorem eval_signIdealPlain_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsg : evalWithAnswerFn h (signIdealPlain (sk, msg)) = some sig) :
    let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
    ∃ (i : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      i < M_FTS ∧ (∀ k < i, TrialRejected h v r0 msg k) ∧
      decodeHMsgV v (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS,
        honestWotsSearch h v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      sig = encodeSig (topStripSig (canonicalParsedSig v gd cws (rAt r0 i) ctrs)) := by
  unfold signIdealPlain at hsg
  dsimp only at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
  have htbl := topTable_canon h (skSeedOf sk)
  cases ht : evalWithAnswerFn h (signTryLoop (skSeedOf sk) (evalWithAnswerFn h (topTableM (skSeedOf sk))) r0 msg
      M_FTS 0) with
  | none => rw [ht] at hsg; simp at hsg
  | some res =>
    rw [ht] at hsg
    obtain ⟨j, gd, ctrs, cws, _, hjf, hrej, hd, hS, hres⟩ := eval_signTryLoop_honest hag htbl r0 msg M_FTS 0 res ht
    subst hres
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
    exact ⟨j, gd, ctrs, cws, by omega, fun k hk => hrej k (Nat.zero_le _) hk, hd, hS, hsg.symm⟩

theorem eval_signIdeal_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
    ∃ (i : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      i < M_FTS ∧ (∀ k < i, TrialRejected h v r0 msg k) ∧
      decodeHMsgV v (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS,
        honestWotsSearch h v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      sig = encodeSig (topStripSig (canonicalParsedSig v gd cws (rAt r0 i) ctrs)) :=
  eval_signIdealPlain_honest hag (evalWithAnswerFn_signIdeal_some h (sk, msg) sig hsg)

theorem eval_keygenIdeal_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) :
    evalWithAnswerFn h (keygenIdeal sk) = some (pkRootOf (v.av topRootSite)) := by
  unfold keygenIdeal
  rw [evalWithAnswerFn_bind]
  have hth := (eval_treehashM_ht_honest hag ⟨3, by decide⟩ ⟨0, by decide⟩ none none trivial (htHeight 3) le_rfl 0 (by decide)).1
  generalize hres : evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rw [hres] at hth
  rcases res with ⟨root, a, s⟩
  dsimp only at hth ⊢
  simp only [evalWithAnswerFn_pure, hth, htTreeLabel_topRootSite]
  rfl

/-! ### 4. BGS Coverage Predicate & Deterministic Forgery Localization (`localize_forgery`) -/

/-- BGS-CC single-layer covering predicate (`s ∈ Fin BGS_R`):
    the target leaf guard (`c_6 = 5`) and every sibling edge guard (`j ∈ 0..5`)
    are disclosed by prior signed digests `(gd' ∈ sdList)` at the same `(pos, owner)`. -/
def bgsLayerCovered (sdList : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  let pos := gd.pos
  let owner := openOwner gd s
  let leaf := gd.leaves s
  let cw := layerCw gd s.val
  (∃ sd ∈ sdList, sd.pos = pos ∧ openOwner sd s = owner ∧ sd.leaves s = leaf ∧
    (cw ⟨5, by decide⟩).val ≤ (layerCw sd s.val ⟨5, by decide⟩).val) ∧
  ∀ j : Fin BGS_L, ∃ sd ∈ sdList, sd.pos = pos ∧ openOwner sd s = owner ∧
    ((sd.leaves s).val / 2 ^ (4 - j.val) = siblingIdx (leaf.val / 2 ^ (4 - j.val)) ∨
     ((sd.leaves s).val / 2 ^ (4 - j.val) = leaf.val / 2 ^ (4 - j.val) ∧
      (cw ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤
        (layerCw sd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val))

/-- Full BGS-CC digest covering across all `BGS_R = 9` layers. -/
def bgsDigestCovered (sdList : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ s : Fin BGS_R, bgsLayerCovered sdList gd s

/-- Answer matching predicate: a raw answer `x` at site `s` matches the planted circuit when its
    site label reduction agrees (only the `128`-bit `pkRootOf` of `topRootSite` enters `pk`). -/
def matchesSite (v : CircuitVals) (s : Site) (x : BitVec 256) : Prop :=
  if s = topRootSite then pkRootOf x = pkRootOf (v.av topRootSite) else siteRed s x = siteRed s (v.raw s)

theorem matchesSite_of_eq {v : CircuitVals} {s : Site} {x : BitVec 256} (heq : x = v.raw s) :
    matchesSite v s x := by
  unfold matchesSite; split_ifs with hs
  · subst hs; rw [heq]; rfl
  · rw [heq]

theorem matchesSite_of_red {v : CircuitVals} {s : Site} {x : BitVec 256} (hne : s ≠ topRootSite)
    (heq : siteRed s x = labelNode v (.inr s)) : matchesSite v s x := by
  unfold matchesSite; rw [if_neg hne]; exact heq

/-- Abstract circuit & oracle binding invariant maintained along any execution trace
    of `SigningSpec` against the real `circuitOverlay`. -/
structure GoodVerificationRun (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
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
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧ gd.leaves s = leaf ∧
      bgsCap BGS_L - (layerCw gd s.val ⟨5, by decide⟩).val ≤ st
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

theorem bgsGuardChainM_leaf_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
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
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem bgsGuardChainM_edge_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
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
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem siteRed_bgsTreeNodeSite_lt (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
    (lvl idx : Nat) (hl : lvl ≤ BGS_L) (hi : idx < 2 ^ (BGS_L - lvl)) (hlt : lvl < BGS_L) :
    siteRed (bgsTreeNodeSite pos s owner lvl idx hl hi) = chainNodeOf := by
  cases lvl with
  | zero => rfl
  | succ k =>
    simp only [bgsTreeNodeSite, siteRed]
    rw [if_neg (by unfold BGS_L at *; omega)]

theorem bgsVerifyOwnerClimbM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) (leaf : Fin BGS_T)
    (cw : BgsDigits) (hcw : ∀ j : Fin 6, (cw j).val ≤ bgsCap j.val) (sigLayer : List Node) :
    ∀ rem h0 (hh : h0 + rem = BGS_L) (st : Node × BitVec 256),
      siteRed (bgsTreeNodeSite pos s owner (h0 + rem) ((leaf.val / 2 ^ h0) / 2 ^ rem) (by omega)
          (by have := div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq)
                (by omega : h0 + rem ≤ BGS_L)
              rw [Nat.div_div_eq_div_mul, ← pow_add]
              exact this))
        (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos.val s.val owner.val cw sigLayer rem h0 (leaf.val / 2 ^ h0) st)).2 =
        labelNode v (.inr (bgsTreeNodeSite pos s owner (h0 + rem) ((leaf.val / 2 ^ h0) / 2 ^ rem) (by omega)
          (by have := div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq)
                (by omega : h0 + rem ≤ BGS_L)
              rw [Nat.div_div_eq_div_mul, ← pow_add]
              exact this))) →
      (∀ (hrem : 0 < rem),
        st.1 = labelNode v (bgsEdgeLabel pos s owner ⟨BGS_L - 1 - h0, by omega⟩
          ⟨leaf.val / 2 ^ h0, by
            have h1 := div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L)
            rwa [show BGS_L - h0 = (BGS_L - 1 - h0) + 1 by omega] at h1⟩ 0 (Nat.zero_le _)) ∧
        disclosed (bgsEdgeLabel pos s owner ⟨BGS_L - 1 - h0, by omega⟩
          ⟨leaf.val / 2 ^ h0, by
            have h1 := div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L)
            rwa [show BGS_L - h0 = (BGS_L - 1 - h0) + 1 by omega] at h1⟩ 0 (Nat.zero_le _))) ∧
      (rem = 0 →
        siteRed (bgsTreeNodeSite pos s owner h0 (leaf.val / 2 ^ h0) (by omega)
          (div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L))) st.2 =
        labelNode v (.inr (bgsTreeNodeSite pos s owner h0 (leaf.val / 2 ^ h0) (by omega)
          (div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L))))) ∧
      ∀ (j : Fin BGS_L), h0 ≤ BGS_L - 1 - j.val → BGS_L - 1 - j.val < h0 + rem →
        let nodeIdx : Fin (2 ^ (j.val + 1)) :=
          ⟨siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)), by
            have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
              (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq)
              (by have := j.isLt; have := bgsL_eq; omega)
            rwa [show BGS_L - (BGS_L - 1 - j.val) = j.val + 1 by have := j.isLt; have := bgsL_eq; omega] at h1⟩
        let st := bgsCap j.val - (cw ⟨j.val, by have := j.isLt; have := bgsL_eq; omega⟩).val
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
    let j : Fin BGS_L := ⟨BGS_L - 1 - h0, by have := bgsL_eq; omega⟩
    have hj6 : j.val < 6 := by dsimp [j]; have := bgsL_eq; omega
    let e := (cw ⟨j.val, hj6⟩).val
    have heLe : e ≤ bgsCap j.val := hcw ⟨j.val, hj6⟩
    let idx := leaf.val / 2 ^ h0
    have hidxLt : idx < 2 ^ (j.val + 1) := by
      have h1 := div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L)
      rwa [show BGS_L - h0 = j.val + 1 by dsimp [j]; have := bgsL_eq; omega] at h1
    have hsibLt : siblingIdx idx < 2 ^ (j.val + 1) := siblingIdx_lt_pow (by omega) hidxLt
    have hx1 : idx ^^^ 1 = siblingIdx idx := by
      unfold siblingIdx
      by_cases hev : idx % 2 = 0
      · have : ∃ k, idx = 2 * k := ⟨idx / 2, by omega⟩
        rcases this with ⟨k, hk⟩; rw [hk, two_mul_xor_one]; simp
      · have : ∃ k, idx = 2 * k + 1 := ⟨idx / 2, by omega⟩
        rcases this with ⟨k, hk⟩; rw [hk, two_mul_add_one_xor_one]; simp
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
    rw [hfn _ _ _ _ _ (by omega) _ (by rw [Nat.div_div_eq_div_mul, ← pow_add]; exact div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega)) h1 h2, hdiv2'] at heq
    obtain ⟨hnextEdge, hnextTop, hrest⟩ := ih (h0 + 1) (by omega) (chainNodeOf curNext, curNext) heq
    have hidx2Lt : idx / 2 < 2 ^ j.val := by
      have hpow : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ, Nat.mul_comm]
      omega
    have hjSite : bgsTreeNodeSite pos s owner (h0 + 1) (leaf.val / 2 ^ (h0 + 1)) (by omega)
        (div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 + 1 ≤ BGS_L)) =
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
        have hj0 : j.val ≠ 0 := by dsimp [j]; have := bgsL_eq; omega
        have hne4 : BGS_L - 1 - (h0 + 1) ≠ 4 := by have := bgsL_eq; omega
        dsimp only at hE
        unfold bgsEdgeLabel at hE
        simp only [hne4, ↓reduceDIte] at hE
        have hsite : ∀ (d1 d2 : Fin BGS_L), d1 = d2 → ∀ (i1 : Fin (2 ^ d1.val)) (i2 : Fin (2 ^ d2.val)),
            i1.val = i2.val → Site.bgsNode pos s owner d1 i1 = Site.bgsNode pos s owner d2 i2 := by
          rintro d1 _ rfl i1 i2 hi; cases Fin.ext hi; rfl
        rw [hsite _ j (Fin.ext (by dsimp [j]; have := bgsL_eq; omega)) _ ⟨idx / 2, hidx2Lt⟩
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
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ nodeSite [left, right] hfr hmatch
    simp only [nodeSite, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hdL : disclosed (bgsEdgeLabel pos s owner j ⟨2 * (idx / 2), Nat.lt_of_succ_lt (two_mul_add_one_lt_pow hidx2Lt rfl)⟩
        (bgsCap j.val) le_rfl) := by
      rw [bgsEdgeLabel_cap]; exact hpd _ (by simp [nodeSite, parents])
    have hdR : disclosed (bgsEdgeLabel pos s owner j ⟨2 * (idx / 2) + 1, two_mul_add_one_lt_pow hidx2Lt rfl⟩
        (bgsCap j.val) le_rfl) := by
      rw [bgsEdgeLabel_cap]; exact hpd _ (by simp [nodeSite, parents])
    have hguards : (gCur = labelNode v (bgsEdgeLabel pos s owner j ⟨idx, hidxLt⟩ (bgsCap j.val) le_rfl) ∧
        disclosed (bgsEdgeLabel pos s owner j ⟨idx, hidxLt⟩ (bgsCap j.val) le_rfl)) ∧
        (gSib = labelNode v (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl) ∧
        disclosed (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl)) := by
      have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (j.val + 1)) (hb : b < 2 ^ (j.val + 1)),
          a = b → bgsEdgeLabel pos s owner j ⟨a, ha⟩ (bgsCap j.val) le_rfl =
            bgsEdgeLabel pos s owner j ⟨b, hb⟩ (bgsCap j.val) le_rfl := by
        rintro a _ _ _ rfl; rfl
      rw [← bgsEdgeLabel_cap] at hL hR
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
    have hcurBack := bgsGuardChainM_edge_backward hrun pos s owner j ⟨idx, hidxLt⟩
      (bgsCap j.val) 0 (by omega) st.1 (by simpa only [Nat.zero_add] using hguards.1.1)
      (by simpa only [Nat.zero_add] using hguards.1.2)
    have hgSib' : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val j.val (siblingIdx idx)
        (bgsCap j.val - e) e (sigLayer.getD j.val 0)) =
        labelNode v (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl) :=
      (congrArg (fun n => evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val j.val n
        (bgsCap j.val - e) e (sigLayer.getD j.val 0))) hx1).symm.trans hguards.2.1
    have hsibBack := bgsGuardChainM_edge_backward hrun pos s owner j ⟨siblingIdx idx, hsibLt⟩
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
        have hjj : BGS_L - 1 - j.val = h0 := by dsimp [j]; have := bgsL_eq; omega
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

theorem siteRed_bgsOwnerRootSite (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) :
    siteRed (bgsOwnerRootSite pos s owner) = merkleNodeOf := by
  simp [bgsOwnerRootSite, siteRed]

theorem siteRed_bgsMerkleSite (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U)
    (hi : idx < 2 ^ (BGS_U - lvl)) : siteRed (bgsMerkleSite pos lvl idx hl hi) = merkleNodeOf := by
  cases lvl with
  | zero => simp [bgsMerkleSite, bgsOwnerRootSite, siteRed]
  | succ k => simp [bgsMerkleSite, siteRed]

theorem bgsEdgeLabel_congr (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID) :
    ∀ (d1 d2 : Fin BGS_L), d1 = d2 →
      ∀ (n1 : Fin (2 ^ (d1.val + 1))) (n2 : Fin (2 ^ (d2.val + 1))), n1.val = n2.val →
      ∀ (s1 s2 : Nat) hs1 hs2, s1 = s2 →
      bgsEdgeLabel pos s owner d1 n1 s1 hs1 = bgsEdgeLabel pos s owner d2 n2 s2 hs2 := by
  rintro d1 _ rfl n1 n2 hn s1 _ _ _ rfl; cases Fin.ext hn; rfl

theorem bgsEdgeLabel_leaf_top (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_O_MID)
    (leaf : Fin BGS_T) (hlast : ¬ s.val + 1 < BGS_R) :
    bgsEdgeLabel pos s owner ⟨4, by decide⟩ ⟨leaf.val, by simpa [BGS_T] using leaf.isLt⟩ 0 (Nat.zero_le _) =
      bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl := by
  simp only [bgsEdgeLabel, ↓reduceDIte, hlast, ↓reduceIte]
  rfl

theorem bgsVerifyLayerM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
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
  obtain ⟨hleafE, -, hedge⟩ := bgsVerifyOwnerClimbM_backward hrun pos s owner leaf cw hcw sigLayer BGS_L 0 rfl _ hclimbEq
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
      obtain ⟨hxsLeaf, hpdLeaf⟩ := hrun.circuitBind _ sLeaf _ hfrLeaf hmatch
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
  have hleafBack := bgsGuardChainM_leaf_backward hrun pos s owner leaf (cw ⟨5, by decide⟩).val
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

theorem bgsVerifyLayersM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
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
        bgsLayerCovered signedDigests gd s ∧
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
    have hlayer := bgsVerifyLayerM_backward hrun pos s (bgsOpenOwner gd s) (gd.leaves s)
      (layerCw gd s.val) (layerCw_cap gd s.val) childOpt
      (fun hnot => htop (by dsimp only [s] at hnot; unfold BGS_R at hnot hrem ⊢; omega))
      (fun hlast => hsome (by dsimp only [s] at hlast; unfold BGS_R at hlast hrem ⊢; omega))
      (sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1))
      (by simp [sliceNodes])
      hrootNext
    obtain ⟨hchild, hslice, hleafDisc, hedgeDisc⟩ := hlayer
    have hcovS : bgsLayerCovered signedDigests gd s := by
      refine ⟨?_, ?_⟩
      · obtain ⟨sd, hmem, hposEq, hownEq, hlfEq, hstLe⟩ :=
          hrun.bgsLeafDisclosed pos s (bgsOpenOwner gd s) (gd.leaves s) _ (Nat.sub_le _ _) hleafDisc
        refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, hownEq,
          hlfEq, ?_⟩
        have h1 : (layerCw gd s.val ⟨5, by decide⟩).val ≤ 8 := layerCw_cap gd s.val ⟨5, by decide⟩
        have h2 : (layerCw sd s.val ⟨5, by decide⟩).val ≤ 8 := layerCw_cap sd s.val ⟨5, by decide⟩
        change bgsCap BGS_L - (layerCw sd s.val ⟨5, by decide⟩).val ≤
            bgsCap BGS_L - (layerCw gd s.val ⟨5, by decide⟩).val at hstLe
        have hcap5 : bgsCap BGS_L = 8 := rfl
        omega
      · intro j
        have hj6 : j.val < 6 := by have := j.isLt; unfold BGS_L at *; omega
        have hdiscJ := hedgeDisc j
        obtain ⟨sd, hmem, hposEq, hownEq, hdisj⟩ := hrun.bgsEdgeDisclosed pos s (bgsOpenOwner gd s) j _ _ (Nat.sub_le _ _) hdiscJ
        refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, hownEq, ?_⟩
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

theorem bgsVerifyMerkleM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (pos : Fin (2 ^ H_TOTAL)) (uIdx : Fin BGS_O) :
    ∀ (auth : List Node) (h0 : Nat) (hh : h0 + auth.length = BGS_U - 1) (cur : BitVec 256),
      merkleNodeOf (evalWithAnswerFn h (bgsVerifyMerkleM pos.val h0 (uIdx.val / 2 ^ h0) auth cur)) =
        labelNode v (.inr (bgsMerkleSite pos (BGS_U - 1) (uIdx.val / 2 ^ (BGS_U - 1)) (by decide)
          (div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by decide)))) →
      merkleNodeOf cur = labelNode v (.inr (bgsMerkleSite pos h0 (uIdx.val / 2 ^ h0) (by omega)
        (by have := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 ≤ BGS_U); exact this))) ∧
      auth = (List.finRange auth.length).map (fun i =>
        labelNode v (.inr (bgsMerkleSite pos (h0 + i.val) (siblingIdx ((uIdx.val / 2 ^ h0) / 2 ^ i.val)) (by omega)
          (by have hn := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 ≤ BGS_U)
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
    have hn : nidx < 2 ^ (BGS_U - h0) := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (le_of_lt h0Lt)
    have hn2 : nidx / 2 < 2 ^ (BGS_U - (h0 + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ BGS_U - h0)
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
        (div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 + 1 ≤ BGS_U)) =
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
    obtain ⟨hxs, _⟩ := hrun.circuitBind _ mSite [left, right] hfr hmatch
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
            (by have hn' := div_pow_lt (Nat.lt_of_lt_of_eq uIdx.isLt bgsO_eq)
                  (by omega : h0 ≤ BGS_U)
                have hi := i.isLt
                have h1 := siblingIdx_div_pow_lt hn' (by omega : i.val < BGS_U - h0)
                rwa [show BGS_U - h0 - i.val = BGS_U - (h0 + i.val) by omega] at h1)))) =
        labelNode v (.inr (bgsMerkleSite pos h0 (siblingIdx nidx) (le_of_lt h0Lt) (siblingIdx_lt_pow (by omega) hn))) ::
        (List.finRange rest.length).map (fun i =>
          labelNode v (.inr (bgsMerkleSite pos (h0 + 1 + i.val) (siblingIdx ((uIdx.val / 2 ^ (h0 + 1)) / 2 ^ i.val)) (by omega)
            (by have hn' := div_pow_lt (Nat.lt_of_lt_of_eq uIdx.isLt bgsO_eq)
                  (by omega : h0 + 1 ≤ BGS_U)
                have hi := i.isLt
                have h1 := siblingIdx_div_pow_lt hn' (by omega : i.val < BGS_U - (h0 + 1))
                rwa [show BGS_U - (h0 + 1) - i.val = BGS_U - (h0 + 1 + i.val) by omega] at h1)))) := by
      intro m hm hmEq; subst hmEq; rw [map_finRange_succ_cons]; apply congrArg₂ List.cons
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

theorem bgsVerifyFtsM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node)
    (hfts : evalWithAnswerFn h (bgsVerifyFtsM gd nodes) = forestChildren v ⟨gd.pos.toNat, gd.pos.isLt⟩) :
    bgsDigestCovered signedDigests gd ∧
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
  have hm := bgsVerifyMerkleM_backward hrun pos gd.uIdx [a0, a1, a2] 0 rfl owner0Root
    (by simp only [pow_zero, Nat.div_one]; exact hts.1)
  have howner0 : siteRed (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)
      (evalWithAnswerFn h (bgsVerifyLayersM gd nodes BGS_R none)) =
      labelNode v (.inr (bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩)) := by
    rw [siteRed_bgsOwnerRootSite]
    simpa [pow_zero, Nat.div_one, bgsMerkleSite] using hm.1
  have hl := bgsVerifyLayersM_backward hrun gd nodes BGS_R le_rfl none (fun _ => rfl) (fun h => by unfold BGS_R at h; omega) howner0
  refine ⟨fun s => (hl.2 s s.isLt).1, fun s => (hl.2 s s.isLt).2, ?_⟩
  rw [hA]
  unfold bgsMerkleAuthPath
  have hU := map_finRange_congr (show BGS_U = 3 + 1 from rfl)
    (fun h : Fin BGS_U => labelNode v (.inr (bgsMerkleSite pos h.val (siblingIdx (gd.uIdx.val / 2 ^ h.val))
      (le_of_lt h.isLt) (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt) h.isLt))))
    (fun h : Fin (3 + 1) => labelNode v (.inr (bgsMerkleSite pos h.val
      (siblingIdx (gd.uIdx.val / 2 ^ h.val)) (by have := h.isLt; have : BGS_U = 4 := rfl; omega)
      (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using gd.uIdx.isLt)
        (by have := h.isLt; have : BGS_U = 4 := rfl; omega)))))
    (fun _ _ _ => rfl)
  refine Eq.trans ?_ hU.symm
  rw [map_finRange_succ, show [a0, a1, a2, a3] = [a0, a1, a2] ++ [a3] from rfl, hts.2]
  congr 1
  rw [hm.2]
  apply map_finRange_congr (by simp)
  intro i _ _
  simp only [Nat.zero_add, pow_zero, Nat.div_one]

theorem siteRed_htF (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) (st : Fin (htW l.val - 1)) (x : BitVec 256) :
    siteRed (.htF l tree leaf ci st) x = chainRed st.val x := by
  by_cases h0 : st.val = 0 <;> simp [siteRed, chainRed, h0]

theorem siteRed_htTreeLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (lvl idx : Nat) (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) :
    siteRed (htTreeLabel l tree lvl idx hl hi) = merkleNodeOf := by
  cases lvl with
  | zero => simp [htTreeLabel, siteRed]
  | succ k => simp [htTreeLabel, siteRed]

private def siteHtLayer : Site → Nat
  | .htH l _ _ _ => l.val
  | _ => 0

theorem htTreeLabel_ne_top (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (lvl idx : Nat) (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl))
    (hlt : lvl < htHeight l.val) : htTreeLabel l tree lvl idx hl hi ≠ topRootSite := by
  intro hc
  have h1 := congrArg (fun s => labelDepth (.inr s)) hc
  simp only [labelDepth_htTreeLabel] at h1
  have h2 : labelDepth (.inr topRootSite) = 89 := rfl
  rw [h2] at h1
  cases lvl with
  | zero => omega
  | succ k =>
    have h3 := congrArg siteHtLayer hc
    have h4 : siteHtLayer topRootSite = 3 := rfl
    have h5 : siteHtLayer (htTreeLabel l tree (k + 1) idx hl hi) = l.val := rfl
    rw [h4, h5] at h3
    have hH : htHeight l.val = 9 := by rw [h3]; rfl
    omega

theorem chainM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ steps start (hst : start + steps ≤ htW l.val - 1) (nd : Node),
      evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val start steps nd) =
        labelNode v (htChainLabel l tree leaf ci (start + steps) hst) →
      disclosed (htChainLabel l tree leaf ci (start + steps) hst) →
      nd = labelNode v (htChainLabel l tree leaf ci start (by omega)) ∧
      disclosed (htChainLabel l tree leaf ci start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val (start + 1) steps
        (chainRed start (h (wireF l.val tree.val leaf.val ci.val start nd)))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let s : Site := .htF l tree leaf ci ⟨start, by omega⟩
    have hfr : frame (wireF l.val tree.val leaf.val ci.val start nd) = some (s, [nd]) := by
      have hsq : siteQuery s [nd] = wireF l.val tree.val leaf.val ci.val start nd := rfl
      rw [← hsq]; exact frame_siteQuery s [nd] rfl
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : matchesSite v s (h (wireF l.val tree.val leaf.val ci.val start nd)) := by
      apply matchesSite_of_red hne
      rw [siteRed_htF]; exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [nd] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [s, parents])⟩

private theorem eval_goChains_spec (h : Hash) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep ci cs acc) =
        acc.reverse ++ (List.finRange cs.length).map fun i =>
          evalWithAnswerFn h (chainM layer tree leaf (ci + i.val)
            (maxStep - vf (ci + i.val)) (vf (ci + i.val)) cs[i.val]) := by
  intro cs
  induction cs with
  | nil => intro ci acc; simp [verifyLeafM.goChains]
  | cons nd rest ih =>
    intro ci acc
    simp only [verifyLeafM.goChains, evalWithAnswerFn_bind]
    rw [ih (ci + 1), List.reverse_cons, List.append_assoc, List.singleton_append]
    apply congrArg (acc.reverse ++ ·)
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
        congr 1; simp [show ci + 1 + j = ci + (j + 1) by omega]

theorem authClimbM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) :
    ∀ (auth : List Node) (lvl nidx : Nat) (hl : lvl + auth.length ≤ htHeight l.val)
      (hn : nidx < 2 ^ (htHeight l.val - lvl)) (cur : BitVec 256),
      matchesSite v (htTreeLabel l tree (lvl + auth.length) (nidx / 2 ^ auth.length) hl
          (by have := div_pow_lt hn (by omega : auth.length ≤ htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - auth.length = htHeight l.val - (lvl + auth.length) by omega] at this))
        (evalWithAnswerFn h (authClimbM l.val tree.val lvl nidx auth cur)) →
      matchesSite v (htTreeLabel l tree lvl nidx (by omega) hn) cur ∧
      auth = (List.finRange auth.length).map fun i =>
        labelNode v (.inr (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
          (by have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this))) := by
  intro auth
  induction auth with
  | nil =>
    intro lvl nidx hl hn cur hmatch
    simp only [authClimbM, evalWithAnswerFn_pure, List.length_nil, Nat.add_zero, pow_zero,
      Nat.div_one] at hmatch
    exact ⟨hmatch, rfl⟩
  | cons sib rest ih =>
    intro lvl nidx hl hn cur hmatch
    have hl' : lvl + rest.length + 1 ≤ htHeight l.val := by simp only [List.length_cons] at hl; omega
    simp only [authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hmatch
    have hn2 : nidx / 2 < 2 ^ (htHeight l.val - (lvl + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ htHeight l.val - lvl)
      rwa [show htHeight l.val - (lvl + 1) = htHeight l.val - lvl - 1 by omega]
    set left := if nidx % 2 = 0 then merkleNodeOf cur else sib
    set right := if nidx % 2 = 0 then sib else merkleNodeOf cur
    have hEqNext :
        matchesSite v (htTreeLabel l tree (lvl + 1 + rest.length) ((nidx / 2) / 2 ^ rest.length) (by omega)
            (by have := div_pow_lt hn2 (by omega : rest.length ≤ htHeight l.val - (lvl + 1))
                rwa [show htHeight l.val - (lvl + 1) - rest.length = htHeight l.val - (lvl + 1 + rest.length) by omega] at this))
          (evalWithAnswerFn h (authClimbM l.val tree.val (lvl + 1) (nidx / 2) rest
            (h (wireH l.val tree.val (nidx / 2) lvl left right)))) := by
      have h1 : lvl + (sib :: rest).length = lvl + 1 + rest.length := by simp; omega
      have h2 : nidx / 2 ^ (sib :: rest).length = (nidx / 2) / 2 ^ rest.length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
          (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
          a1 = a2 → b1 = b2 →
          htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      rw [hfn _ _ _ _ _ _ _ _ h1.symm h2.symm]
      exact hmatch
    obtain ⟨hmid, hrest⟩ := ih (lvl + 1) (nidx / 2) (by omega) hn2 _ hEqNext
    let hFin : Fin (htHeight l.val) := ⟨lvl, by omega⟩
    let idxFin : Fin (2 ^ (htHeight l.val - 1 - hFin.val)) :=
      ⟨nidx / 2, by rwa [show htHeight l.val - 1 - hFin.val = htHeight l.val - (lvl + 1) by dsimp only [hFin]; omega]⟩
    let s : Site := .htH l tree hFin idxFin
    have hfr : frame (wireH l.val tree.val (nidx / 2) lvl left right) = some (s, [left, right]) := by
      have hsq : siteQuery s [left, right] = wireH l.val tree.val (nidx / 2) lvl left right := rfl
      rw [← hsq]; exact frame_siteQuery s [left, right] rfl
    have hsSite : htTreeLabel l tree (lvl + 1) (nidx / 2) (by omega) hn2 = s := rfl
    rw [hsSite] at hmid
    obtain ⟨hxs, _⟩ := hrun.circuitBind _ s [left, right] hfr hmid
    simp only [s, hFin, idxFin, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hneT : htTreeLabel l tree lvl nidx (by omega) hn ≠ topRootSite :=
      htTreeLabel_ne_top l tree lvl nidx _ hn (by omega)
    have hcur_sib : matchesSite v (htTreeLabel l tree lvl nidx (by omega) hn) cur ∧
        sib = labelNode v (.inr (htTreeLabel l tree lvl (siblingIdx nidx) (by omega)
          (siblingIdx_lt_pow (by omega) hn))) := by
      have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (htHeight l.val - lvl)) (hb2 : b2 < 2 ^ (htHeight l.val - lvl)),
          b1 = b2 → htTreeLabel l tree lvl b1 (by omega) hb1 = htTreeLabel l tree lvl b2 (by omega) hb2 := by
        rintro b1 _ _ _ rfl; rfl
      by_cases hmod : nidx % 2 = 0
      · have h2m : 2 * (nidx / 2) = nidx := by omega
        have h2m1 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        refine ⟨matchesSite_of_red hneT ?_, hR.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m1))⟩
        rw [siteRed_htTreeLabel]
        exact hL.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m))
      · have h2m : 2 * (nidx / 2) = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        refine ⟨matchesSite_of_red hneT ?_, hL.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m))⟩
        rw [siteRed_htTreeLabel]
        exact hR.trans (congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ h2m1))
    refine ⟨hcur_sib.1, ?_⟩
    have hmap : ∀ m (hm : lvl + m ≤ htHeight l.val) (hmEq : m = rest.length + 1),
        (List.finRange m).map (fun i : Fin m =>
          labelNode v (.inr (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
            (by have hi := i.isLt
                have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
                rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this)))) =
        labelNode v (.inr (htTreeLabel l tree lvl (siblingIdx nidx) (by omega) (siblingIdx_lt_pow (by omega) hn))) ::
        (List.finRange rest.length).map (fun i =>
          labelNode v (.inr (htTreeLabel l tree (lvl + 1 + i.val) (siblingIdx ((nidx / 2) / 2 ^ i.val)) (by omega)
            (by have hi := i.isLt
                have := siblingIdx_div_pow_lt hn2 (by omega : i.val < htHeight l.val - (lvl + 1))
                rwa [show htHeight l.val - (lvl + 1) - i.val = htHeight l.val - (lvl + 1 + i.val) by omega] at this)))) := by
      intro m hm hmEq; subst hmEq; rw [map_finRange_succ_cons]; apply congrArg₂ List.cons
      · simp only [Nat.add_zero, pow_zero, Nat.div_one]
      · apply List.map_congr_left; intro i _
        have h1 : lvl + (i.val + 1) = lvl + 1 + i.val := by omega
        have h2 : siblingIdx (nidx / 2 ^ (i.val + 1)) = siblingIdx ((nidx / 2) / 2 ^ i.val) := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
            (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
            a1 = a2 → b1 = b2 →
            htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
          rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
        exact congrArg (fun x => labelNode v (.inr x)) (hfn _ _ _ _ _ _ _ _ h1 h2)
    rw [hmap (sib :: rest).length hl rfl, hcur_sib.2]; exact congrArg (List.cons _) hrest

private theorem take_append_getD_eq {α : Type} (xs : List α) (n : Nat) (d : α) (h : xs.length = n + 1) :
    xs.take n ++ [xs.getD n d] = xs := by
  have hn : n < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
  conv_rhs => rw [← List.take_append_drop n xs]
  congr 1
  rw [List.drop_eq_getElem_cons hn, List.drop_of_length_le (by omega)]

/-- Backward localization of one verified HT leaf plus `k` auth levels (`k = htHeight l - 1` on the merged
    layers `0..2`, `k = htHeight l` on the top layer). -/
theorem verifyLeafClimb_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (hpres : leaf.val < htN l.val) (vHt : WotsDigits)
    (hvValid : wotsValid l.val vHt)
    (chains auth : List Node) (k : Nat) (hk : k ≤ htHeight l.val)
    (hchLen : chains.length = htL l.val) (hauthLen : auth.length = k)
    (hroot : matchesSite v (htTreeLabel l tree k (leaf.val / 2 ^ k) hk
        (by have := div_pow_lt leaf.isLt hk; exact this))
        (evalWithAnswerFn h (authClimbM l.val tree.val 0 leaf.val auth
          (evalWithAnswerFn h (verifyLeafM l.val tree.val leaf.val (htVf vHt) chains))))) :
    auth = htAuthPath v l tree leaf k hk ∧
    chains = htSavedChains v l tree leaf vHt ∧
    ∀ ci : Fin (htL l.val), disclosed (htChainLabel l tree leaf ci
      (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val) (Nat.sub_le _ _)) := by
  unfold verifyLeafM at hroot
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  set endpoints := evalWithAnswerFn h (verifyLeafM.goChains l.val tree.val leaf.val (htVf vHt) (htW l.val - 1) 0 chains [])
    with hend_def
  have hclimb : matchesSite v (htTreeLabel l tree (0 + auth.length) (leaf.val / 2 ^ auth.length) (by omega)
        (by have := div_pow_lt leaf.isLt (by omega : auth.length ≤ htHeight l.val)
            rwa [Nat.zero_add]))
      (evalWithAnswerFn h (authClimbM l.val tree.val 0 leaf.val auth
        (h (wireWotsLeaf l.val tree.val leaf.val endpoints)))) := by
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
        (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
        a1 = a2 → b1 = b2 →
        htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    rw [hfn _ k _ (leaf.val / 2 ^ k) _ hk _ (by have := div_pow_lt leaf.isLt hk; exact this)
      (by omega) (by rw [hauthLen])]
    exact hroot
  obtain ⟨hleafMatch, hauthEq⟩ := authClimbM_ht_backward hrun l tree auth 0 leaf.val (by omega)
    (by simp only [Nat.sub_zero]; exact leaf.isLt) _ hclimb
  have hendSpec := eval_goChains_spec h l.val tree.val leaf.val (htW l.val - 1) (htVf vHt) chains 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hendSpec
  rw [← hend_def] at hendSpec
  have hendLen : endpoints.length = htL l.val := by rw [hendSpec]; simp [hchLen]
  let sLeaf : Site := .htLeaf l tree leaf
  have hfrLeaf : frame (wireWotsLeaf l.val tree.val leaf.val endpoints) = some (sLeaf, endpoints) :=
    frame_siteQuery sLeaf endpoints (by simp [sLeaf, hendLen, htLeafArity, hpres])
  obtain ⟨hendEq, hendDisc⟩ := hrun.circuitBind _ sLeaf endpoints hfrLeaf hleafMatch
  have hchainsStep : ∀ ci : Fin (htL l.val),
      chains[ci.val]'(by omega) = labelNode v (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val) (Nat.sub_le _ _)) ∧
      disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val) (Nat.sub_le _ _)) := by
    intro ci
    have h23 : ci.val < 24 := lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)
    have hciLen : ci.val < endpoints.length := by omega
    have hget : endpoints[ci.val]'hciLen = labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendEq
      simp only [List.getElem?_eq_getElem hciLen, sLeaf, parents_htLeaf_present l tree leaf hpres, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : ci.val < (List.finRange (htL l.val)).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
      exact hg
    have hget2 : endpoints[ci.val]'hciLen =
        evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val
          (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (vHt ⟨ci.val, h23⟩).val (chains[ci.val]'(by omega))) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendSpec
      have hfinLen : ci.val < (List.finRange chains.length).length := by simp [hchLen]
      rw [List.getElem?_eq_getElem hciLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
          List.getElem_finRange, Option.map_some] at hg
      injection hg with hg'
      simp only [Fin.val_cast, htVf, h23, ↓reduceDIte] at hg'
      exact hg'
    have hvLe : (vHt ⟨ci.val, h23⟩).val ≤ htW l.val - 1 := by
      have := hvValid.1 ⟨ci.val, h23⟩; omega
    have haddMax : htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val = htW l.val - 1 := by omega
    have hchEq : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val
        (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (vHt ⟨ci.val, h23⟩).val (chains[ci.val]'(by omega))) =
        labelNode v (htChainLabel l tree leaf ci
          (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val) (by omega)) := by
      rw [← hget2, hget]; simp only [haddMax]
    have hdiscMax : disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val) (by omega)) := by
      have hm : htChainLabel l tree leaf ci (htW l.val - 1) le_rfl ∈ parents sLeaf := by
        simp only [sLeaf, parents_htLeaf_present l tree leaf hpres, List.mem_map]
        exact ⟨ci, List.mem_finRange ci, rfl⟩
      simpa only [haddMax] using hendDisc _ hm
    exact chainM_ht_backward hrun l tree leaf ci (vHt ⟨ci.val, h23⟩).val
      (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (by omega) _ hchEq hdiscMax
  refine ⟨?_, ?_, fun ci => (hchainsStep ci).2⟩
  · rw [hauthEq]; unfold htAuthPath
    exact map_finRange_congr hauthLen _ _ (fun i _ _ => by simp only [Nat.zero_add])
  · apply List.ext_getElem
    · simp [hchLen, htSavedChains]
    · intro i h1 h2
      simp only [htSavedChains, List.getElem_map, List.getElem_finRange]
      exact (hchainsStep ⟨i, by omega⟩).1

/-! #### Carry1: the backward hypertree argument on the dense design

The leader's `verifyHtLoop_backward`, re-proved for the carry1 verifier (one probe per layer with the full counter,
the four carried digits collected in `ds`, the top node recomposed by `topRecomp` and spliced at level `GC_LEVEL`).
The proof is the binding lemma's (`Carry1/BindTest.lean`, `verifyHtLoopK_backward`) at the real decoders and the
real top-node codec: the layer-`3` step pins the recomposed node by the root binding (`node_eq_gcNodeV`), codec
injectivity (`topSplit_topRecomp`) pins all four collected digits, and every layer's `wotsBind` is invoked with the
target decoder at the canonical digit (`topDigitV`). -/

/-- The auth path the verifier climbs on layer `l`: the wire's on the merged layers, the spliced one on the top. -/
def authUsed (p : ParsedSig) (l : Nat) (node : Node) : List Node :=
  if htMerged l then htAuthOf p l else topSpliceAuth (htAuthOf p l) node

theorem topSpliceAuth_getD (auth : List Node) (node : Node) (hlen : GC_LEVEL ≤ auth.length) :
    (topSpliceAuth auth node).getD GC_LEVEL 0 = node := by
  have htk : (auth.take GC_LEVEL).length = GC_LEVEL := by rw [List.length_take]; omega
  unfold topSpliceAuth
  rw [getD_append_right _ _ _ _ htk.le, htk, Nat.sub_self]
  rfl

/-- The node equation: a spliced path equal to the canonical layer-3 path carries the canonical `auth[3][8]`. -/
theorem node_eq_gcNodeV {v : CircuitVals} (pos : Fin (2 ^ H_TOTAL)) {auth : List Node} {node : Node}
    (l : Fin D_LAYERS) (hl3 : l.val = 3) (hlen : GC_LEVEL ≤ auth.length)
    (heq : topSpliceAuth auth node =
      htAuthPath v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (htHeight l.val) le_rfl) :
    node = gcNodeV v pos := by
  have hl : l = ⟨3, by decide⟩ := Fin.ext hl3
  subst hl
  have h1 := topSpliceAuth_getD auth node hlen
  rw [heq] at h1
  exact h1.symm.trans (htAuthPiece_three_gc v pos)

/-- Layer `l` of position `pos`: the signer's leaf is signed with `(ctr0, cw0)`, the transmitted counter IS `ctr0`
    (full counter, below `htMaxCtr`), the signer's own digest query decodes to `(cw0, target digit)`, and the chains
    and the auth path the verifier climbed are the canonical ones (on layer 3 the spliced path). -/
def LayerOK (h : Hash) (v : CircuitVals) (signedWots : WotsLeaf → Option (Nat × WotsDigits)) (p : ParsedSig)
    (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) : Prop :=
  let w := wotsLeafOfPos l pos
  ∃ ctr0 cw0,
    signedWots w = some (ctr0, cw0) ∧
    p.ctrsHt l = ctr0 ∧
    ctr0 < htMaxCtr l.val ∧
    decodePairC l.val (h (wireHWots l.val w.tree.val w.leaf.val ctr0 (honestMsgPair v w).1 (honestMsgPair v w).2)) =
      some (cw0, topDigitV v w) ∧
    reconstructWotsChains l.val cw0 (htStep1Of p l.val) (htOthersOf p l.val) = htSavedChains v l w.tree w.leaf cw0 ∧
    authUsed p l.val (gcNodeV v pos) = htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl

/-- The top node: the carried gate bits, raw bits and quotient digit are those of the canonical split of
    `auth[3][8]`, and the recomposition of that split is the canonical node. -/
def TopOK (v : CircuitVals) (cin : TopCarry) (pos : Fin (2 ^ H_TOTAL)) : Prop :=
  cin.gate = (topSplit (gcNodeV v pos)).gate ∧
  cin.raw = (topSplit (gcNodeV v pos)).raw ∧
  cin.sq = (topSplit (gcNodeV v pos)).sq ∧
  topRecomp (topSplit (gcNodeV v pos)) = some (gcNodeV v pos)

theorem verifyHtLoop_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (p : ParsedSig) (cin : TopCarry) (hcin : cin.gate < TOP_GATE_R ∧ cin.raw < TOP_RAW_R ∧ cin.sq < TOP_SQ_RADIX)
    (pos : Fin (2 ^ H_TOTAL)) (hpos : pos.val < POS_LIMIT) (children : Node × Node) (topRoot : BitVec 256)
    (hver : evalWithAnswerFn h (verifyHtLoop p cin D_LAYERS pos.val children []) = some topRoot)
    (htop : pkRootOf topRoot = pkRootOf (v.av topRootSite)) :
    children = forestChildren v pos ∧
    TopOK v cin pos ∧
    ∀ l : Fin D_LAYERS, LayerOK h v signedWots p pos l := by
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ D_LAYERS) (cur : Node × Node) (ds : List Nat),
      ds.length = D_LAYERS - rem →
      (∀ i, i < ds.length → ds.getD i 0 < htDigitRadix i) →
      evalWithAnswerFn h (verifyHtLoop p cin rem
        (pos.val / 2 ^ htBitOffset (D_LAYERS - rem)) cur ds) = some topRoot →
      cur = curPair v pos rem hrem ∧
      (∃ rest, ds ++ rest = (topSplit (gcNodeV v pos)).digits) ∧
      TopOK v cin pos ∧
      ∀ i : Fin rem, LayerOK h v signedWots p pos
        ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro _ cur ds _ _ heq
      simp [verifyHtLoop] at heq
    | succ rem ih =>
      intro hrem cur ds hdsLen hdsR heq
      unfold verifyHtLoop at heq
      rw [evalWithAnswerFn_bind] at heq
      set l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      have hl_eq : l.val = D_LAYERS - (rem + 1) := rfl
      set w := wotsLeafOfPos l pos
      have htree_eq : (pos.val / 2 ^ htBitOffset l.val) / 2 ^ htHeight l.val = w.tree.val := by
        rw [ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset l.val) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [ht_remPos_mod]; rfl
      simp only [show D_LAYERS - (rem + 1) = l.val from rfl] at heq
      simp only [htree_eq, hleaf_eq] at heq
      split at heq
      · simp at heq
      · rename_i vHt d hres0
        -- the single probe: the full counter is in range and the pair decoder gave `(vHt, d)`
        obtain ⟨hctrLt, hdec⟩ := evalWithAnswerFn_probeHWots_some hres0
        have hvValid : wotsValid l.val vHt := decodePairC_valid hdec
        have hdLt : d < htDigitRadix l.val := decodePairC_digit_lt hdec
        have hds' : ∀ i, i < (ds ++ [d]).length → (ds ++ [d]).getD i 0 < htDigitRadix i := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < ds.length
          · rw [getD_append_left _ _ _ _ hlt]; exact hdsR i hlt
          · have hieq : i = ds.length := by omega
            rw [hieq, getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
            have hdl : ds.length = l.val := hdsLen
            rw [hdl]
            exact hdLt
        rw [evalWithAnswerFn_bind] at heq
        set chains := reconstructWotsChains l.val vHt (htStep1Of p l.val) (htOthersOf p l.val)
        set leafAns := evalWithAnswerFn h (verifyLeafM l.val w.tree.val w.leaf.val (htVf vHt) chains)
        have hchLen : chains.length = htL l.val :=
          length_reconstructWotsChains l.val vHt _ (length_htOthersOf p l.val)
        have hauthLen : (htAuthOf p l.val).length = htHeight l.val := length_htAuthOf p l.val
        have hhpos := htHeight_pos l.val
        -- the per-layer localization, from the layer's top; it also returns the digit prefix and the node facts
        -- established by the layers above (for layer 3: by its own root binding)
        have hlayerCore : authUsed p l.val (gcNodeV v pos) = htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl ∧
            chains = htSavedChains v l w.tree w.leaf vHt ∧
            (∀ ci : Fin (htL l.val), disclosed (htChainLabel l w.tree w.leaf ci
              (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (Codebook.htL_le_24 l.val)⟩).val)
              (Nat.sub_le _ _))) ∧
            (∃ rest, ds ++ [d] ++ rest = (topSplit (gcNodeV v pos)).digits) ∧
            TopOK v cin pos ∧
            (0 < rem → ∃ (hrem' : rem ≤ D_LAYERS), ∀ i : Fin rem, LayerOK h v signedWots p pos
              ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem' ⊢; omega⟩) := by
          by_cases hm : l.val < 3
          · have hmb : htMerged l.val = true := by simp [htMerged, hm]
            simp only [hmb, ↓reduceIte, evalWithAnswerFn_bind] at heq
            set top := evalWithAnswerFn h (authClimbM l.val w.tree.val 0 w.leaf.val
              ((htAuthOf p l.val).take (htHeight l.val - 1)) leafAns)
            have hrem0 : 0 < rem := by have : D_LAYERS = 4 := rfl; dsimp only [l] at hm; omega
            have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem) := by
              have hsucc : l.val + 1 = D_LAYERS - rem := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
              change htTree l.val pos.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem)
              rw [← hsucc]
              exact ht_remPos_next l.val hm pos.val
            rw [htreeNext] at heq
            have hlen' : (ds ++ [d]).length = D_LAYERS - rem := by
              rw [List.length_append, List.length_singleton, hdsLen]; unfold D_LAYERS at hrem ⊢; omega
            -- the layers above first: their facts include the node equation and the digit prefix
            obtain ⟨hreqNext, hprefNext, htopNext, hlayersNext⟩ := ih (by omega) _ (ds ++ [d]) hlen' hds' heq
            have hne4 : rem ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
            have hcp : curPair v pos rem (by omega) = htTreeChildren v l w.tree := by
              have hrem0' : rem ≠ 0 := by omega
              simp only [curPair, hne4, hrem0', ↓reduceIte]
              exact htTreeChildren_congr v pos _ _ (Fin.ext (by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega))
            rw [hcp] at hreqNext
            have hdivLt : w.leaf.val / 2 ^ (htHeight l.val - 1) < 2 := by
              apply Nat.div_lt_of_lt_mul
              rw [← pow_succ, show htHeight l.val - 1 + 1 = htHeight l.val by omega]; exact w.leaf.isLt
            have hfnT : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - (htHeight l.val - 1)))
                (hb : b < 2 ^ (htHeight l.val - (htHeight l.val - 1))), a = b →
                htTreeLabel l w.tree (htHeight l.val - 1) a (Nat.sub_le _ _) ha =
                  htTreeLabel l w.tree (htHeight l.val - 1) b (Nat.sub_le _ _) hb := by rintro a _ _ _ rfl; rfl
            have hb1 : 1 < 2 ^ (htHeight l.val - (htHeight l.val - 1)) := by
              rw [show htHeight l.val - (htHeight l.val - 1) = 1 by omega]; decide
            have hts : merkleNodeOf top = labelNode v (.inr (htTreeLabel l w.tree (htHeight l.val - 1)
                  (w.leaf.val / 2 ^ (htHeight l.val - 1)) (Nat.sub_le _ _)
                  (by have := div_pow_lt w.leaf.isLt (Nat.sub_le (htHeight l.val) 1); exact this))) ∧
                (htAuthOf p l.val).getD (htHeight l.val - 1) 0 = labelNode v (.inr (htTreeLabel l w.tree
                  (htHeight l.val - 1) (siblingIdx (w.leaf.val / 2 ^ (htHeight l.val - 1))) (Nat.sub_le _ _)
                  (siblingIdx_div_pow_lt w.leaf.isLt (by omega)))) := by
              unfold mergedChildren htTreeChildren at hreqNext
              have h01 : w.leaf.val / 2 ^ (htHeight l.val - 1) = 0 ∨ w.leaf.val / 2 ^ (htHeight l.val - 1) = 1 := by
                generalize w.leaf.val / 2 ^ (htHeight l.val - 1) = q at hdivLt ⊢; omega
              rcases h01 with h0 | h1
              · simp only [h0, Nat.zero_mod, ↓reduceIte, Prod.mk.injEq] at hreqNext
                refine ⟨hreqNext.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ h0.symm)),
                  hreqNext.2.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ ?_))⟩
                rw [h0]; rfl
              · simp only [h1, Nat.one_mod, one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hreqNext
                refine ⟨hreqNext.2.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ h1.symm)),
                  hreqNext.1.trans (congrArg (fun x => labelNode v (.inr x)) (hfnT _ _ _ _ ?_))⟩
                rw [h1]; rfl
            have hneT : htTreeLabel l w.tree (htHeight l.val - 1) (w.leaf.val / 2 ^ (htHeight l.val - 1))
                (Nat.sub_le _ _) (by have := div_pow_lt w.leaf.isLt (Nat.sub_le (htHeight l.val) 1); exact this) ≠
                topRootSite := htTreeLabel_ne_top l w.tree _ _ _ _ (by omega)
            have hmatchTop : matchesSite v (htTreeLabel l w.tree (htHeight l.val - 1)
                (w.leaf.val / 2 ^ (htHeight l.val - 1)) (Nat.sub_le _ _)
                (by have := div_pow_lt w.leaf.isLt (Nat.sub_le (htHeight l.val) 1); exact this)) top := by
              apply matchesSite_of_red hneT
              exact (congrFun (siteRed_htTreeLabel _ _ _ _ _ _) top).trans hts.1
            have hTakeLen : ((htAuthOf p l.val).take (htHeight l.val - 1)).length = htHeight l.val - 1 := by
              simp [hauthLen]
            obtain ⟨hauthT, hchEq, hdisc⟩ := verifyLeafClimb_ht_backward hrun l w.tree w.leaf
              (htLeaf_lt_htN_of_lt_posLimit pos.isLt hpos l) vHt hvValid chains
              _ (htHeight l.val - 1) (Nat.sub_le _ _) hchLen hTakeLen hmatchTop
            refine ⟨?_, hchEq, hdisc, hprefNext, htopNext, fun _ => ⟨by omega, hlayersNext⟩⟩
            · have hau : authUsed p l.val (gcNodeV v pos) = htAuthOf p l.val := by simp [authUsed, hmb]
              rw [hau]
              have hsplit : htAuthOf p l.val =
                  (htAuthOf p l.val).take (htHeight l.val - 1) ++ [(htAuthOf p l.val).getD (htHeight l.val - 1) 0] :=
                (take_append_getD_eq _ _ _ (by rw [hauthLen]; omega)).symm
              have hfnA : ∀ (a b : Nat) (ha : a ≤ htHeight l.val) (hb : b ≤ htHeight l.val), a = b →
                  htAuthPath v l w.tree w.leaf a ha = htAuthPath v l w.tree w.leaf b hb := by rintro a _ _ _ rfl; rfl
              rw [hsplit, hauthT, hts.2, hfnA (htHeight l.val) (htHeight l.val - 1 + 1) le_rfl (by omega) (by omega)]
              refine Eq.trans ?_ (htAuthPath_succ v l w.tree w.leaf (htHeight l.val - 1) (by omega)).symm
              exact congrArg (fun x => _ ++ [x]) (labelNode_htTreeLabel _ _ _ _ _ _ _)
          · have hmb : htMerged l.val = false := by simp [htMerged, hm]
            simp only [hmb, Bool.false_eq_true, ↓reduceIte] at heq
            split at heq
            · simp at heq
            · rename_i node hnode
              simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at heq
              have hl3 : l.val = 3 := by dsimp only [l] at hm ⊢; unfold D_LAYERS at hrem hm ⊢; omega
              have hrem0 : rem = 0 := by have : D_LAYERS = 4 := rfl; dsimp only [l] at hl3; omega
              have htree0 : w.tree.val = 0 := by
                change htTree l.val pos.val = 0
                rw [hl3]; exact htTree_three_eq_zero pos.isLt
              have hdiv0 : w.leaf.val / 2 ^ htHeight l.val = 0 := Nat.div_eq_of_lt w.leaf.isLt
              have htopL : htTreeLabel l w.tree (htHeight l.val) (w.leaf.val / 2 ^ htHeight l.val) le_rfl
                  (by have := div_pow_lt w.leaf.isLt (le_refl (htHeight l.val)); exact this) = topRootSite := by
                have hfn : ∀ (l1 : Fin D_LAYERS) (t1 : Fin (2 ^ htTreeBits l1.val)) (b : Nat)
                    (hb : b < 2 ^ (htHeight l1.val - htHeight l1.val)),
                    l1 = ⟨3, by decide⟩ → t1.val = 0 → b = 0 →
                    htTreeLabel l1 t1 (htHeight l1.val) b le_rfl hb = topRootSite := by
                  intro l1 t1 b hb hl1 ht1 hb0
                  subst hl1 hb0
                  have ht1' : t1 = ⟨0, by decide⟩ := Fin.ext ht1
                  subst ht1'; rfl
                exact hfn l w.tree _ _ (Fin.ext hl3) htree0 hdiv0
              have hspLen : (topSpliceAuth (htAuthOf p l.val) node).length = htHeight l.val := by
                unfold topSpliceAuth
                rw [List.length_append, List.length_take, length_htAuthOf, List.length_singleton, hl3]
                decide
              -- the ROOT BINDING: the spliced layer-3 climb ends at the planted top root
              have hmatchTop : matchesSite v (htTreeLabel l w.tree (htHeight l.val) (w.leaf.val / 2 ^ htHeight l.val)
                  le_rfl (by have := div_pow_lt w.leaf.isLt (le_refl (htHeight l.val)); exact this))
                  (evalWithAnswerFn h (authClimbM l.val w.tree.val 0 w.leaf.val
                    (topSpliceAuth (htAuthOf p l.val) node) leafAns)) := by
                rw [htopL, heq]
                simp only [matchesSite, ↓reduceIte]
                exact htop
              obtain ⟨hauthT, hchEq, hdisc⟩ := verifyLeafClimb_ht_backward hrun l w.tree w.leaf
                (htLeaf_lt_htN_of_lt_posLimit pos.isLt hpos l) vHt hvValid chains
                _ (htHeight l.val) le_rfl hchLen hspLen hmatchTop
              -- THE NODE EQUATION (before any `wotsBind`): the recomposed node is the canonical `auth[3][8]`
              have hnodeEq : node = gcNodeV v pos :=
                node_eq_gcNodeV pos l hl3 (by rw [length_htAuthOf, hl3]; decide) hauthT
              -- codec injectivity: the four digits the verifier decoded are the canonical split's
              have hlen4 : (ds ++ [d]).length = D_LAYERS := by
                rw [List.length_append, List.length_singleton, hdsLen, hrem0]; decide
              have hsplit : topSplit node = ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ :=
                topSplit_topRecomp _ _ hnode ⟨hcin.1, hcin.2.1, hcin.2.2, hlen4, hds'⟩
              have hsplit' : topSplit (gcNodeV v pos) = ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ := by
                rw [← hnodeEq]; exact hsplit
              have hau : authUsed p l.val (gcNodeV v pos) = topSpliceAuth (htAuthOf p l.val) (gcNodeV v pos) := by
                simp [authUsed, hmb]
              refine ⟨?_, hchEq, hdisc, ⟨[], ?_⟩, ?_, fun h' => absurd h' (by omega)⟩
              · rw [hau, ← hnodeEq]; exact hauthT
              · exact (List.append_nil _).trans (congrArg TopPieces.digits hsplit').symm
              · exact ⟨(congrArg TopPieces.gate hsplit').symm, (congrArg TopPieces.raw hsplit').symm,
                  (congrArg TopPieces.sq hsplit').symm, by rw [hsplit', ← hnodeEq]; exact hnode⟩
        obtain ⟨hauthEq, hchEq, hdiscAll, hpref, htopOK, hnext⟩ := hlayerCore
        have h0Lt : 0 < htL w.l.val := Scheme.htL_pos w.l.val
        obtain ⟨ctr0, cw0, hsw0, _⟩ := hrun.htDisclosed w ⟨0, h0Lt⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨0, h0Lt⟩)
        have hcwValid : wotsValid l.val cw0 := hrun.signedWotsValid w ctr0 cw0 hsw0
        have hle : ∀ ci : Fin 24, (vHt ci).val ≤ (cw0 ci).val := by
          intro ci
          by_cases hlt : ci.val < htL l.val
          · obtain ⟨ctr0', cw0', hsw', hstepLe⟩ :=
              hrun.htDisclosed w ⟨ci.val, hlt⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨ci.val, hlt⟩)
            rw [hsw0] at hsw'
            injection hsw' with hp
            have hcwEq : cw0 = cw0' := (Prod.mk.inj hp).2
            subst hcwEq
            have h1 := hvValid.1 ci
            have h2 := hcwValid.1 ci
            change htW l.val - 1 - (cw0 ci).val ≤ htW l.val - 1 - (vHt ci).val at hstepLe
            omega
          · have h0 : (vHt ci).val = 0 := hvValid.2.1 ci (by omega)
            omega
        have hvEq : cw0 = vHt := wots_incomparable l.val hcwValid hvValid hle
        subst hvEq
        -- THE DECISIVE STEP. The digit this layer decoded is the canonical one: the prefix fact came back from the
        -- layer-3 step (node equation + codec injectivity) through the induction, BEFORE this layer's `wotsBind`.
        have hdCanon : (topSplit (gcNodeV v pos)).digits.getD l.val 0 = d := by
          obtain ⟨rest, hrest⟩ := hpref
          have hdl : l.val = ds.length := hdsLen.symm
          rw [← hrest, hdl, List.append_assoc, getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
          rfl
        have hdT : d = topDigitV v w :=
          hdCanon.symm.trans ((topSplit_digits_getD _ l.isLt).trans (topDigitV_wotsLeafOfPos v l pos).symm)
        -- so the pair decode IS the target decode at the canonical digit
        have hdecT : decodeTargetC w.l.val (topDigitV v w)
            (h (wireHWots w.l.val w.tree.val w.leaf.val (p.ctrsHt l) cur.1 cur.2)) = some cw0 := by
          rw [decodeTargetC_some_iff, ← hdT]; exact hdec
        -- and the target-aware `wotsBind` alone makes the query the signer's
        obtain ⟨hctrMod, hcurEq⟩ := hrun.wotsBind w (p.ctrsHt l) cur.1 cur.2 ctr0 cw0 hsw0 hdecT
        have hctrLt' : p.ctrsHt l < 2 ^ 24 := lt_of_lt_of_le hctrLt (le_trans (htMaxCtr_le _) (by decide))
        have hctrEq : p.ctrsHt l = ctr0 := (Nat.mod_eq_of_lt hctrLt').symm.trans hctrMod
        have hdecHon : decodePairC l.val (h (wireHWots l.val w.tree.val w.leaf.val ctr0
            (honestMsgPair v w).1 (honestMsgPair v w).2)) = some (cw0, topDigitV v w) := by
          rw [← hcurEq, ← hctrEq, ← hdT]; exact hdec
        have hlayerL : LayerOK h v signedWots p pos l :=
          ⟨ctr0, cw0, hsw0, hctrEq, by rw [← hctrEq]; exact hctrLt, hdecHon, hchEq, hauthEq⟩
        refine ⟨?_, ?_, htopOK, ?_⟩
        · rw [curPair_succ v pos rem hrem]
          exact (Prod.ext rfl rfl : cur = (cur.1, cur.2)).trans hcurEq
        · obtain ⟨rest, hrest⟩ := hpref
          exact ⟨[d] ++ rest, by rw [← List.append_assoc]; exact hrest⟩
        · intro i
          by_cases hi : i.val = 0
          · have hle : (⟨D_LAYERS - (rem + 1) + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) = l :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            rw [hle]; exact hlayerL
          · obtain ⟨hrem', hlayersNext⟩ := hnext (by omega)
            have hle : (⟨D_LAYERS - (rem + 1) + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) =
                ⟨D_LAYERS - rem + (i.val - 1), by unfold D_LAYERS at hrem ⊢; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hle]; exact hlayersNext ⟨i.val - 1, by omega⟩
  have h4 := hloop D_LAYERS le_rfl children [] (by simp) (by simp) (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one]
    exact hver)
  refine ⟨?_, h4.2.2.1, ?_⟩
  · simpa only [curPair, ↓reduceIte] using h4.1
  · intro l
    have hl0 : (⟨D_LAYERS - D_LAYERS + l.val, by unfold D_LAYERS at *; omega⟩ : Fin D_LAYERS) = l :=
      Fin.ext (by dsimp only; omega)
    have hl := h4.2.2.2 l
    rw [hl0] at hl
    exact hl

/-! ### Wire-View Reassembly (`ParsedSig` determined by its BGS / HT views) -/

theorem getD_htOthersOf (p : ParsedSig) {l i : Nat} (hi : i < htL l - 1) (hb : htOthBase l + i < CHAIN_SLOTS) :
    (htOthersOf p l).getD i 0 = p.chains ⟨htOthBase l + i, hb⟩ := by
  unfold htOthersOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, dif_pos hb]

theorem getD_htAuthOf (p : ParsedSig) {l i : Nat} (hi : i < htHeight l) (hb : htAuthBase l + i < MERKLE_SLOTS) :
    (htAuthOf p l).getD i 0 = p.merkle ⟨htAuthBase l + i, hb⟩ := by
  unfold htAuthOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, dif_pos hb]

/-- A `ParsedSig` is the `mkParsedSig` of any lists agreeing with its BGS / HT views. -/
theorem parsedSig_eq_mk_of_views {p : ParsedSig} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (hfts : ∀ k (hk : k < 58), bgsNodesOf p ⟨k, by unfold TOTAL_NODES; omega⟩ = fts.getD k 0)
    (hs1 : ∀ l < D_LAYERS, htStep1Of p l = s1s.getD l 0)
    (hoth : ∀ l < D_LAYERS, ∀ i < htL l - 1, (htOthersOf p l).getD i 0 = oths.getD (htOthBase l - 45 + i) 0)
    (hauth : ∀ l < D_LAYERS, ∀ i < htHeight l, (htAuthOf p l).getD i 0 = auths.getD (htAuthBase l - 4 + i) 0)
    (hctr : ∀ l : Fin D_LAYERS, p.ctrsHt l = ctrs.getD l.val 0 % htWireRadix l.val) :
    p = mkParsedSig p.r fts s1s oths auths ctrs := by
  have hb : ∀ s, bgsLayerSigBase s = (8 - s) * 6 := fun _ => rfl
  refine ParsedSig.ext' rfl ?_ ?_ ?_ ?_
  · funext l; exact hctr l
  · funext k
    have hk := k.isLt
    unfold STEP1_SLOTS at hk
    simp only [mkParsedSig]
    split_ifs with hk9
    · have hidx : bgsLayerSigBase k.val + 5 < 58 := by rw [hb]; omega
      rw [← hfts _ hidx]
      unfold bgsNodesOf
      rw [dif_pos (by simp only [hb]; omega), dif_neg (by simp only [hb]; omega)]
      congr 1; apply Fin.ext; simp only [hb]; omega
    · rw [← hs1 (k.val - 9) (by unfold D_LAYERS; omega)]
      unfold htStep1Of
      rw [dif_pos (by unfold STEP1_SLOTS; omega)]
      congr 1; apply Fin.ext; dsimp only; omega
  · funext k
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    simp only [mkParsedSig]
    split_ifs with hk45
    · have hidx : bgsLayerSigBase (k.val / 5) + k.val % 5 < 58 := by rw [hb]; omega
      rw [← hfts _ hidx]
      unfold bgsNodesOf
      rw [dif_pos (by simp only [hb]; omega), dif_pos (by simp only [hb]; omega)]
      congr 1; apply Fin.ext; simp only [hb]; omega
    · have hcase : ∃ l, l < D_LAYERS ∧ ∃ i, i < htL l - 1 ∧ k.val = htOthBase l + i := by
        by_cases h1 : k.val < 64
        · exact ⟨0, by decide, k.val - 45, by simp [htL]; omega, by simp [htOthBase]; omega⟩
        · by_cases h2 : k.val < 83
          · exact ⟨1, by decide, k.val - 64, by simp [htL]; omega, by simp [htOthBase]; omega⟩
          · by_cases h3 : k.val < 104
            · exact ⟨2, by decide, k.val - 83, by simp [htL]; omega, by simp [htOthBase]; omega⟩
            · exact ⟨3, by decide, k.val - 104, by simp [htL]; omega, by simp [htOthBase]; omega⟩
      obtain ⟨l, hl, i, hi, hki⟩ := hcase
      have h45 : 45 ≤ htOthBase l := by
        have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      have hb : htOthBase l + i < CHAIN_SLOTS := by unfold CHAIN_SLOTS; omega
      have h := hoth l hl i hi
      rw [getD_htOthersOf p hi hb] at h
      rw [show k.val - 45 = htOthBase l - 45 + i by omega, ← h]
      congr 1; apply Fin.ext; dsimp only; omega
  · funext k
    have hk := k.isLt
    unfold MERKLE_SLOTS at hk
    simp only [mkParsedSig]
    split_ifs with hk4
    · rw [← hfts (54 + k.val) (by omega)]
      unfold bgsNodesOf
      rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · have hcase : ∃ l, l < D_LAYERS ∧ ∃ i, i < htHeight l ∧ k.val = htAuthBase l + i := by
        by_cases h1 : k.val < 13
        · exact ⟨0, by decide, k.val - 4, by simp [htHeight]; omega, by simp [htAuthBase]; omega⟩
        · by_cases h2 : k.val < 22
          · exact ⟨1, by decide, k.val - 13, by simp [htHeight]; omega, by simp [htAuthBase]; omega⟩
          · by_cases h3 : k.val < 32
            · exact ⟨2, by decide, k.val - 22, by simp [htHeight]; omega, by simp [htAuthBase]; omega⟩
            · exact ⟨3, by decide, k.val - 32, by simp [htHeight]; omega, by simp [htAuthBase]; omega⟩
      obtain ⟨l, hl, i, hi, hki⟩ := hcase
      have h4 : 4 ≤ htAuthBase l := by
        have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      have hb : htAuthBase l + i < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
      have h := hauth l hl i hi
      rw [getD_htAuthOf p hi hb] at h
      rw [show k.val - 4 = htAuthBase l - 4 + i by omega, ← h]
      congr 1; apply Fin.ext; dsimp only; omega

private theorem finRange_four : List.finRange D_LAYERS =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide

theorem length_htSavedChains (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : (htSavedChains v l tree leaf vHt).length = htL l.val := by
  simp [htSavedChains]

theorem length_htOthersPiece (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (cws : Fin D_LAYERS → WotsDigits)
    (l : Fin D_LAYERS) : (htOthersPiece v pos cws l).length = htL l.val - 1 := by
  have hL : (htSavedChains v l (wotsLeafOfPos l pos).tree (wotsLeafOfPos l pos).leaf (cws l)).length = htL l.val := by
    simp only [htSavedChains, List.length_map, List.length_finRange]
  unfold htOthersPiece
  rw [length_removeAt (by rw [hL]; exact step1Idx_lt _ _), hL]

theorem length_htAuthPiece (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) :
    (htAuthPiece v pos l).length = htHeight l.val := by
  simp [htAuthPiece, htAuthPath]

/-- The canonical wire view is determined by the per-layer canonical pieces. -/
theorem parsedSig_eq_canonical {p : ParsedSig} {v : CircuitVals} {gd : GoodDigest}
    {cws : Fin D_LAYERS → WotsDigits} {ctrs : Fin D_LAYERS → Nat}
    (hbgs : sliceNodes (bgsNodesOf p) 0 58 = canonicalBgsFtsNodes v gd)
    (hht : ∀ l : Fin D_LAYERS,
      [htStep1Of p l.val] = htStep1Piece v ⟨gd.pos.toNat, gd.pos.isLt⟩ cws l ∧
      htOthersOf p l.val = htOthersPiece v ⟨gd.pos.toNat, gd.pos.isLt⟩ cws l ∧
      htAuthOf p l.val = htAuthPiece v ⟨gd.pos.toNat, gd.pos.isLt⟩ l)
    (hctr : ∀ l, p.ctrsHt l = ctrs l % htWireRadix l.val) :
    p = canonicalParsedSig v gd cws p.r ctrs := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  unfold canonicalParsedSig
  dsimp only
  apply parsedSig_eq_mk_of_views
  · intro k hk
    rw [← hbgs]
    simp only [sliceNodes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, Nat.zero_add, show k < TOTAL_NODES by unfold TOTAL_NODES; omega,
      ↓reduceDIte]
  · intro l hl
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    unfold canonicalHtStep1
    rw [finRange_four]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [← (hht ⟨0, by decide⟩).1]; rfl
    · rw [← (hht ⟨0, by decide⟩).1, ← (hht ⟨1, by decide⟩).1]; rfl
    · rw [← (hht ⟨0, by decide⟩).1, ← (hht ⟨1, by decide⟩).1, ← (hht ⟨2, by decide⟩).1]; rfl
    · rw [← (hht ⟨0, by decide⟩).1, ← (hht ⟨1, by decide⟩).1, ← (hht ⟨2, by decide⟩).1,
        ← (hht ⟨3, by decide⟩).1]; rfl
  · intro l hl i hi
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    unfold canonicalHtOthers
    rw [finRange_four]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have L0 : (htOthersPiece v pos cws ⟨0, by decide⟩).length = 19 := by rw [length_htOthersPiece]; rfl
    have L1 : (htOthersPiece v pos cws ⟨1, by decide⟩).length = 19 := by rw [length_htOthersPiece]; rfl
    have L2 : (htOthersPiece v pos cws ⟨2, by decide⟩).length = 21 := by rw [length_htOthersPiece]; rfl
    have B0 : htOthBase 0 = 45 := rfl
    have B1 : htOthBase 1 = 64 := rfl
    have B2 : htOthBase 2 = 83 := rfl
    have B3 : htOthBase 3 = 104 := rfl
    rcases hcases with rfl | rfl | rfl | rfl
    · have hi' : i < 19 := hi
      rw [(hht ⟨0, by decide⟩).2.1, getD_append_left _ _ _ _ (by rw [L0, B0]; omega), B0]
      congr 1; omega
    · have hi' : i < 19 := hi
      rw [(hht ⟨1, by decide⟩).2.1, getD_append_right _ _ _ _ (by rw [L0, B1]; omega),
        getD_append_left _ _ _ _ (by rw [L1, L0, B1]; omega), L0, B1]
      congr 1; omega
    · have hi' : i < 21 := hi
      rw [(hht ⟨2, by decide⟩).2.1, getD_append_right _ _ _ _ (by rw [L0, B2]; omega),
        getD_append_right _ _ _ _ (by rw [L1, L0, B2]; omega),
        getD_append_left _ _ _ _ (by rw [L2, L1, L0, B2]; omega), L0, L1, B2]
      congr 1; omega
    · have hi' : i < 21 := hi
      rw [(hht ⟨3, by decide⟩).2.1, getD_append_right _ _ _ _ (by rw [L0, B3]; omega),
        getD_append_right _ _ _ _ (by rw [L1, L0, B3]; omega),
        getD_append_right _ _ _ _ (by rw [L2, L1, L0, B3]; omega), L0, L1, L2, B3]
      congr 1; omega
  · intro l hl i hi
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    unfold canonicalHtAuths
    rw [finRange_four]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have L0 : (htAuthPiece v pos ⟨0, by decide⟩).length = 9 := by rw [length_htAuthPiece]; rfl
    have L1 : (htAuthPiece v pos ⟨1, by decide⟩).length = 9 := by rw [length_htAuthPiece]; rfl
    have L2 : (htAuthPiece v pos ⟨2, by decide⟩).length = 10 := by rw [length_htAuthPiece]; rfl
    have B0 : htAuthBase 0 = 4 := rfl
    have B1 : htAuthBase 1 = 13 := rfl
    have B2 : htAuthBase 2 = 22 := rfl
    have B3 : htAuthBase 3 = 32 := rfl
    rcases hcases with rfl | rfl | rfl | rfl
    · have hi' : i < 9 := hi
      rw [(hht ⟨0, by decide⟩).2.2, getD_append_left _ _ _ _ (by rw [L0, B0]; omega), B0]
      congr 1; omega
    · have hi' : i < 9 := hi
      rw [(hht ⟨1, by decide⟩).2.2, getD_append_right _ _ _ _ (by rw [L0, B1]; omega),
        getD_append_left _ _ _ _ (by rw [L1, L0, B1]; omega), L0, B1]
      congr 1; omega
    · have hi' : i < 10 := hi
      rw [(hht ⟨2, by decide⟩).2.2, getD_append_right _ _ _ _ (by rw [L0, B2]; omega),
        getD_append_right _ _ _ _ (by rw [L1, L0, B2]; omega),
        getD_append_left _ _ _ _ (by rw [L2, L1, L0, B2]; omega), L0, L1, B2]
      congr 1; omega
    · have hi' : i < 9 := hi
      rw [(hht ⟨3, by decide⟩).2.2, getD_append_right _ _ _ _ (by rw [L0, B3]; omega),
        getD_append_right _ _ _ _ (by rw [L1, L0, B3]; omega),
        getD_append_right _ _ _ _ (by rw [L2, L1, L0, B3]; omega), L0, L1, L2, B3]
      congr 1; omega
  · intro l
    rw [hctr l, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact l.isLt),
      Option.getD_some, List.getElem_map, List.getElem_finRange]
    rfl

/-- The `58` logical BGS signature nodes are determined by the `9` layer slices and the auth slice. -/
theorem bgsSlices_eq_canonical (v : CircuitVals) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node)
    (hbgsLayers : ∀ s : Fin BGS_R,
      sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s)
    (hbgsAuth : sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U =
      bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx) :
    sliceNodes nodes 0 58 = canonicalBgsFtsNodes v gd := by
  have hfin9 : List.finRange BGS_R =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by decide
  have hsplit : sliceNodes nodes 0 58 =
      sliceNodes nodes 0 6 ++ sliceNodes nodes 6 6 ++
      sliceNodes nodes 12 6 ++ sliceNodes nodes 18 6 ++
      sliceNodes nodes 24 6 ++ sliceNodes nodes 30 6 ++
      sliceNodes nodes 36 6 ++ sliceNodes nodes 42 6 ++
      sliceNodes nodes 48 6 ++ sliceNodes nodes 54 4 := by
    have s0 := sliceNodes_add nodes 0 6 52
    have s1 := sliceNodes_add nodes 6 6 46
    have s2 := sliceNodes_add nodes 12 6 40
    have s3 := sliceNodes_add nodes 18 6 34
    have s4 := sliceNodes_add nodes 24 6 28
    have s5 := sliceNodes_add nodes 30 6 22
    have s6 := sliceNodes_add nodes 36 6 16
    have s7 := sliceNodes_add nodes 42 6 10
    have s8 := sliceNodes_add nodes 48 6 4
    change sliceNodes nodes 0 (6 + 52) = _
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    simp only [List.append_assoc]
  rw [hsplit]
  unfold canonicalBgsFtsNodes
  rw [hfin9]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have b8 : sliceNodes nodes 0 6 = canonicalBgsLayerNodes v gd ⟨8, by decide⟩ := hbgsLayers ⟨8, by decide⟩
  have b7 : sliceNodes nodes 6 6 = canonicalBgsLayerNodes v gd ⟨7, by decide⟩ := hbgsLayers ⟨7, by decide⟩
  have b6 : sliceNodes nodes 12 6 = canonicalBgsLayerNodes v gd ⟨6, by decide⟩ := hbgsLayers ⟨6, by decide⟩
  have b5 : sliceNodes nodes 18 6 = canonicalBgsLayerNodes v gd ⟨5, by decide⟩ := hbgsLayers ⟨5, by decide⟩
  have b4 : sliceNodes nodes 24 6 = canonicalBgsLayerNodes v gd ⟨4, by decide⟩ := hbgsLayers ⟨4, by decide⟩
  have b3 : sliceNodes nodes 30 6 = canonicalBgsLayerNodes v gd ⟨3, by decide⟩ := hbgsLayers ⟨3, by decide⟩
  have b2 : sliceNodes nodes 36 6 = canonicalBgsLayerNodes v gd ⟨2, by decide⟩ := hbgsLayers ⟨2, by decide⟩
  have b1 : sliceNodes nodes 42 6 = canonicalBgsLayerNodes v gd ⟨1, by decide⟩ := hbgsLayers ⟨1, by decide⟩
  have b0 : sliceNodes nodes 48 6 = canonicalBgsLayerNodes v gd ⟨0, by decide⟩ := hbgsLayers ⟨0, by decide⟩
  have ba : sliceNodes nodes 54 4 = bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx := hbgsAuth
  rw [b8, b7, b6, b5, b4, b3, b2, b1, b0, ba]
  simp only [List.append_assoc]
  rfl

/-! #### Carry1: localization of the whole verifier (`Carry1/BindLocalize.lean`, at the real codec)

The gate bits the verifier read are pinned by the gate equation of `TopOK` (`decodeHMsgV_of_gate`, in place of the
leader's splice-first `h39`/`hcT` step), the forest part by the leader's lemmas, the hypertree part by
`verifyHtLoop_backward`; the wire view is reassembled by the leader's `parsedSig_eq_canonical` on the view filled
with the canonical node (`topFillSig`), and the wire slot `40` is the strip of that node (`TopOK`'s raw and `sq`). -/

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

/-- On every layer the filled view's auth path is the one the verifier climbed. -/
theorem htAuthOf_topFillSig_authUsed (p : ParsedSig) (n : Node) (l : Fin D_LAYERS) :
    htAuthOf (topFillSig p n) l.val = authUsed p l.val n := by
  by_cases hm : l.val < 3
  · have hmb : htMerged l.val = true := by simp [htMerged, hm]
    rw [htAuthOf_topFillSig_of_lt3 hm p n]
    simp [authUsed, hmb]
  · have hl3 : l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
    rw [hl3, htAuthOf_topFillSig_three]
    simp [authUsed, htMerged]

/-- What the localization of the verifier on a wire signature `ws` concludes. -/
def LocalizedC (h : Hash) (v : CircuitVals) (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) (msg : Message) (ws : WireSigC) : Prop :=
  ∃ (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
    decodeHMsgV v (h (wireHMsg ws.p.r msg)) = some gd ∧
    bgsDigestCovered signedDigests gd ∧
    (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
    topFillSig ws.p (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩) = canonicalParsedSig v gd cws ws.p.r ctrs ∧
    ws.raw = (topSplit (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).raw ∧
    ws.sq = (topSplit (gcNodeV v ⟨gd.pos.toNat, gd.pos.isLt⟩)).sq ∧
    TopOK v (carryOfW (h (wireHMsg ws.p.r msg)) ws) ⟨gd.pos.toNat, gd.pos.isLt⟩ ∧
    ∀ l : Fin D_LAYERS, LayerOK h v signedWots ws.p ⟨gd.pos.toNat, gd.pos.isLt⟩ l

/-- **Localization of the verifier on a wire signature** (`Carry1/BindLocalize.lean`, `localize_forgeryK`). -/
theorem localize_core {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    {msg : Message} (ws : WireSigC) (hws : ws.raw < TOP_RAW_R ∧ ws.sq < TOP_SQ_RADIX)
    (hver : evalWithAnswerFn h (verifyCore msg (pkRootOf (v.av topRootSite)) ws) = some ()) :
    LocalizedC h v signedWots signedDigests msg ws := by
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
        obtain ⟨hfrEq, htopOK, hlayers⟩ := verifyHtLoop_backward hrun ws.p
          (carryOfW (h (wireHMsg ws.p.r msg)) ws) hcinR pos gd.inRange frRoot topRoot hht htop
        obtain ⟨hcov, hbgsLayers, hbgsAuth⟩ := bgsVerifyFtsM_backward hrun gd (bgsNodesOf ws.p)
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

/-- Deterministic forgery localization and canonical signature reconstruction (carry1): any accepting signature
    under `GoodVerificationRun` has its BGS-CC digest covered by `signedDigests`, and its whole wire view is the strip
    (`topStripSig`) of the canonical one determined by `(gd, v, signedWots)` and its own 97-bit `r`. -/
theorem localize_forgery {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeSig sig = some p ∧
      decodeHMsgV v (h (wireHMsg p.r msg)) = some gd ∧
      bgsDigestCovered signedDigests gd ∧
      (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      p = topStripSig (canonicalParsedSig v gd cws p.r ctrs) ∧
      sig = encodeSig (topStripSig (canonicalParsedSig v gd cws p.r ctrs)) := by
  unfold verifyIdeal at hver
  cases hdec : decodeSig sig with
  | none => simp only [decodeSigW_eq_none hdec] at hver; simp at hver
  | some p =>
    simp only [decodeSigW_of_decodeSig hdec] at hver
    obtain ⟨gd, ctrs, cws, hV, hcov, hsw, hpEq, hraw, hsq, -, -⟩ :=
      localize_core hrun (wireOf p) (decodeSigW_range (decodeSigW_of_decodeSig hdec)) hver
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

/-- **Strong-unforgeability localization**: an accepting signature whose 97-bit `r` is the honest signer's
    first accepted randomizer `R_i = R_0 + i` (every earlier trial rejected) is byte-for-byte the honest
    signature, provided every signed WOTS leaf was signed by the honest merged-input search. -/
theorem localize_forgery_eq_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    {disclosed : Label → Prop} {signedWots : WotsLeaf → Option (Nat × WotsDigits)}
    {signedDigests : List GoodDigest}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (hsw : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
      signedWots w = some (ctr0, cw0) → honestWotsSearch h v w = some (ctr0, cw0))
    {msg : Message} {sig sig' : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ())
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig')
    (hr : ∀ p, decodeSig sig = some p → ∀ (i : Nat) (gd' : GoodDigest),
      (∀ k < i, TrialRejected h v (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg k) →
      decodeHMsgV v (h (wireHMsg (rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) i) msg)) = some gd' →
      p.r = rAt (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) i) :
    sig = sig' := by
  obtain ⟨p, gd, ctrs, cws, hdec, hmsg, _, hswAll, _, hsigEq⟩ := localize_forgery hrun hver
  obtain ⟨i', gd', ctrs', cws', _, hrej', hmsg', hS', hsigEq'⟩ := eval_signIdeal_honest hag hsg
  have hrEq := hr p hdec i' gd' hrej' hmsg'
  have hgdEq : gd = gd' := by
    rw [hrEq] at hmsg
    rw [hmsg] at hmsg'
    injection hmsg'
  subst hgdEq
  have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
    intro l
    have h1 := hsw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) (ctrs l) (cws l) (hswAll l)
    have h2 := hS' l
    rw [h1] at h2
    injection h2 with hp
    exact Prod.mk.inj hp
  have hc : ctrs = ctrs' := funext fun l => (hpt l).1
  have hw : cws = cws' := funext fun l => (hpt l).2
  subst hc hw
  rw [hsigEq, hsigEq', hrEq]

end ShrincsGolfCandidate.Bgs4.Security.Circuit
