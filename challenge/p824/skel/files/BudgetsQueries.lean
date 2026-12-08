import ShrincsGolfCandidate.M167_2832.BudgetsInfra

/-!
# `M167_2832` Budgets: Query Tags, Exact Block Counts, and Path Coverage (`BudgetsQueries.lean`)

Proves:
- `OnlyQueries (fun q => queryTag q < 2)` for `buildL3HeapM`, `bgsSignFtsM`, `htLeafM`, `htLeafSkipM`,
  `htPadLeafM`, `htSubtreeM`.
- Exact block counts for signing:
  - `compBlocks_bgsSignFtsM`: `= 573,214` (`BGS_SIGN_BLOCKS`)
  - `compBlocks_htLeafM`: `= htLeafBlocks ly` (`[941, 941, 1109, 941]`)
  - `compBlocks_htSubtreeM_pair`: `= htTreeCost ly` (`[933777, 933777, 567209]`)
  - `compBlocks_htLeafSkipM_3`: `= 517` (`htTreeCost 3`)
- `covL l pos q` (`H_wots` queries on layer `l` of `pos`) and `covL_inj`, `prefix_mono`.
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

/-! ### 1. `OnlyQueries` Tag Lemmas (`queryTag q < 2` for all PRF / Circuit helpers) -/


/-- Only Merkle joins own a tree key. In particular the precomputed bottom sibling
    performs no such join, even when its leaf belongs to a previously visited tree. -/
def joinKey (q : Query) : Option (Nat × Nat) :=
  let w := (unpackWord q.2 0).toNat
  if queryTag q = TAG_CIRCUIT ∧ w / 256 % 16 = KIND_H_HT then
    some (w / 4096 % 16, (unpackWord q.2 1).toNat)
  else none

theorem joinKey_circuit (b : Nat) (hb : 1 ≤ b) (k l u a j s : Nat) (ns : List Node) :
    joinKey (wireCircuit b hb k l u a j s ns) =
      if k % 16 = KIND_H_HT then some (l % 16,u % 2^64) else none := sorry

@[simp] theorem joinKey_wireH (l u a j : Nat) (x y : Node) :
    joinKey (wireH l u a j x y) = some (l % 16,u % 2^64) := sorry

theorem joinKey_none_of_tag {q : Query} (h : queryTag q ≠ TAG_CIRCUIT) : joinKey q = none := sorry

def LeafFrame (q : Query) := queryTag q < 2 ∧ joinKey q = none

def TreeFrame (l u : Nat) (q : Query) := queryTag q < 2 ∧
  (joinKey q = none ∨ joinKey q = some (l % 16,u % 2^64))

theorem LeafFrame.tree {q : Query} (hq : LeafFrame q) (l u : Nat) : TreeFrame l u q := sorry

private theorem frame_join (l u a j : Nat) (x y : Node) : TreeFrame l u (wireH l u a j x y) := sorry

private theorem frame_prf (bg : Bool) (l u a j : Nat) (s : BitVec 128) :
    LeafFrame (wirePrf bg l u a j s) := sorry

private theorem frame_circuit (b : Nat) (hb : 1 ≤ b) (k l u a j s : Nat) (ns : List Node)
    (hk : k % 16 ≠ KIND_H_HT) : LeafFrame (wireCircuit b hb k l u a j s ns) := sorry
theorem frames_bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      OnlyQueries LeafFrame
        (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) := sorry

theorem frames_bgsGuardWithSave (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) :
    OnlyQueries LeafFrame
      (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) := sorry

theorem frames_bgsRound11LeavesM (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) :
    ∀ rem acc sv,
      OnlyQueries LeafFrame
        (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) := sorry

theorem frames_bgsRoundGLLeavesM (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      OnlyQueries LeafFrame
        (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) := sorry

theorem frames_bgsEdgeGuardListM (pos ri owner d cap : Nat) (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv,
      OnlyQueries LeafFrame
        (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) := sorry

theorem frames_bgsNodeMergeListM (pos ri owner d : Nat) :
    ∀ p cur acc,
      OnlyQueries LeafFrame
        (bgsNodeMergeListM pos ri owner d p cur acc) := sorry

theorem frames_bgsClimbOwnerM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges,
      OnlyQueries LeafFrame
        (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) := sorry

theorem frames_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List Node)
    (activeLeaf : Option Nat) (digs : List Nat) :
    OnlyQueries LeafFrame
      (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs) := sorry

theorem frames_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    ∀ rem roots gd eds,
      OnlyQueries LeafFrame
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := sorry

theorem frames_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc,
      OnlyQueries LeafFrame
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := sorry

theorem frames_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc,
      OnlyQueries LeafFrame (bgsMerklePairM pos k p cur acc) := sorry

theorem frames_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth,
      OnlyQueries LeafFrame (bgsMerkleReduceM pos rem k idx cur auth) := sorry

theorem frames_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OnlyQueries LeafFrame (bgsSignFtsM skSeed gd) := sorry

theorem frames_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      OnlyQueries LeafFrame (htChainM layer tree leaf ch start steps nd) := sorry

theorem frames_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    OnlyQueries LeafFrame (htLeafOneChainM layer tree lf ch digs sd) := sorry

theorem frames_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries LeafFrame
        (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) := sorry

theorem frames_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    OnlyQueries LeafFrame (htLeafM skSeed layer tree lf digs) := sorry

theorem frames_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : WotsDigits) :
    ∀ rem midsAcc,
      OnlyQueries LeafFrame
        (htLeafSkipPairsM skSeed layer tree lf nPairs digs rem midsAcc) := sorry

theorem frames_htLeafSkipM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : WotsDigits) :
    OnlyQueries LeafFrame (htLeafSkipM skSeed layer tree lf digs) := sorry

theorem frames_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries LeafFrame (htPadLeafM skSeed layer tree lf) := sorry

theorem frames_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node) :
    ∀ h base,
      OnlyQueries (TreeFrame layer tree)
        (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h base) := sorry

theorem frames_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries LeafFrame (buildL3LeavesM skSeed rem acc) := sorry

theorem frames_htMerklePairL3M (h : Nat) :
    ∀ idx cur acc, OnlyQueries (TreeFrame 3 0) (htMerklePairL3M h idx cur acc) := sorry

theorem frames_buildL3LevelsM :
    ∀ rem h cur acc, OnlyQueries (TreeFrame 3 0) (buildL3LevelsM rem h cur acc) := sorry


theorem frames_prefix (l u : Nat) (i : PadInputs l) (t : Nat) :
    ∀ n hn, OnlyQueries (TreeFrame l u) (padPrefixM l u i t n hn) := sorry

theorem frames_nonzero (l u : Nat) (i : PadInputs l) :
    ∀ n t, OnlyQueries (TreeFrame l u) (padNonzeroM l u i n t) := sorry

theorem frames_search (l u : Nat) (i : PadInputs l) :
    OnlyQueries (TreeFrame l u) (searchPadM l u i) := sorry

theorem frames_cap (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) :
    ∀ k b, OnlyQueries (TreeFrame l u) (htSubtreeCapM s l u f ds sib a k b) := sorry

theorem frames_ordinaryL3 (s : BitVec 128) : OnlyQueries (TreeFrame 3 0) (ordinaryL3HeapM s) := sorry

theorem frames_buildL3 (s : BitVec 128) (root : Bool) :
    OnlyQueries (TreeFrame 3 0) (buildL3HeapM s root) := sorry

private theorem leaf_tags {α : Type} {p : OracleComp HashSpec α} (h : OnlyQueries LeafFrame p) :
    OnlyQueries (fun q => queryTag q < 2) p := sorry

private theorem tree_tags {α : Type} {p : OracleComp HashSpec α} {l u : Nat} (h : OnlyQueries (TreeFrame l u) p) :
    OnlyQueries (fun q => queryTag q < 2) p := sorry

theorem onlyQueries_buildL3HeapM (s : BitVec 128) (root : Bool) :
    OnlyQueries (fun q => queryTag q < 2) (buildL3HeapM s root) := sorry

theorem onlyQueries_searchPadM (l u : Nat) (i : PadInputs l) :
    OnlyQueries (fun q => queryTag q < 2) (searchPadM l u i) := sorry

theorem onlyQueries_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OnlyQueries (fun q => queryTag q < 2) (bgsSignFtsM skSeed gd) := sorry

theorem onlyQueries_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafM skSeed layer tree lf digs) := sorry

theorem onlyQueries_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries (fun q => queryTag q < 2) (htPadLeafM skSeed layer tree lf) := sorry

theorem onlyQueries_htLeafSkipM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafSkipM skSeed layer tree lf digs) := sorry

theorem onlyQueries_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node) :
    ∀ h base,
      OnlyQueries (fun q => queryTag q < 2)
        (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h base) := sorry

theorem onlyQueries_bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) := sorry

theorem onlyQueries_bgsGuardWithSave (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) := sorry

theorem onlyQueries_bgsRound11LeavesM (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) :
    ∀ rem acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) := sorry

theorem onlyQueries_bgsRoundGLLeavesM (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) := sorry

theorem onlyQueries_bgsEdgeGuardListM (pos ri owner d cap : Nat) (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) := sorry

theorem onlyQueries_bgsNodeMergeListM (pos ri owner d : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsNodeMergeListM pos ri owner d p cur acc) := sorry

theorem onlyQueries_bgsClimbOwnerM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) := sorry

theorem onlyQueries_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List Node)
    (activeLeaf : Option Nat) (digs : List Nat) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs) := sorry

theorem onlyQueries_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    ∀ rem roots gd eds,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := sorry

theorem onlyQueries_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := sorry

theorem onlyQueries_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerklePairM pos k p cur acc) := sorry

theorem onlyQueries_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerkleReduceM pos rem k idx cur auth) := sorry

theorem onlyQueries_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2) (htChainM layer tree leaf ch start steps nd) := sorry

theorem onlyQueries_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafOneChainM layer tree lf ch digs sd) := sorry

theorem onlyQueries_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) := sorry

theorem onlyQueries_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : WotsDigits) :
    ∀ rem midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafSkipPairsM skSeed layer tree lf nPairs digs rem midsAcc) := sorry

theorem onlyQueries_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LeavesM skSeed rem acc) := sorry

theorem onlyQueries_htMerklePairL3M (h : Nat) :
    ∀ idx cur acc, OnlyQueries (fun q => queryTag q < 2) (htMerklePairL3M h idx cur acc) := sorry

theorem onlyQueries_buildL3LevelsM :
    ∀ rem h cur acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LevelsM rem h cur acc) := sorry

/-! ### 2. Exact Block Counts for `bgsSignFtsM` and `signHtLayerM` -/

abbrev BGS_SIGN_BLOCKS : Nat := 573214

def htLeafBlocks : Nat → Nat
  | 2 => 1109
  | _ => 941

def htSibCost : Nat → Nat
  | 0 => 941
  | 1 => 941
  | 2 => 1109
  | _ => 0

def htTreeCost : Nat → Nat
  | 0 => 933777
  | 1 => 933777
  | 2 => 567209
  | _ => 517

private theorem compBlocks_bgsGuardWithSave (h : Hash) (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hs : ∀ v, saveE = some v → v ≤ cap) :
    compBlocks h (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) = cap := sorry

private theorem compBlocks_bgsRound11LeavesM (h : Hash) (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) {d2 : Nat} (hd2 : d2 ≤ capL 2) :
    ∀ rem acc sv,
      compBlocks h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) = 41 * rem ∧
      (evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv)).1.length =
        acc.length + 2 * rem := sorry

private theorem compBlocks_bgsRoundGLLeavesM (h : Hash) (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      compBlocks h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) = rem ∧
      (evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc)).length = acc.length + rem := sorry

private theorem compBlocks_bgsEdgeGuardListM (h : Hash) (pos ri owner d cap : Nat)
    (sibPos : Option Nat) {ed : Nat} (hed : ed ≤ cap) :
    ∀ j cur acc sv,
      compBlocks h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) = cur.length * cap ∧
      (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv)).1.length =
        acc.length + cur.length := sorry

private theorem compBlocks_bgsNodeMergeListM (h : Hash) (pos ri owner d : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsNodeMergeListM pos ri owner d p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner d p cur acc)).length = acc.length + cur.length / 2 := sorry

private theorem compBlocks_bgsClimbOwnerM (h : Hash) (pos ri owner L : Nat)
    (activeLeaf : Option Nat) (digs : List Nat)
    (hdigs : ∀ d < L, digs.getD d 0 ≤ bgsRoundCap ri d) :
    ∀ rem k cur edges, k + rem = L → cur.length = 2 ^ rem →
      compBlocks h (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) =
        ∑ j ∈ Finset.range rem, (2 ^ (rem - j) * bgsRoundCap ri (rem - 1 - j) + 2 ^ (rem - 1 - j)) := sorry

private def bgsOwnerBlocks (ri : Nat) : Nat :=
  if ri = 11 then 169 else if ri = 0 then 321 else 205

private theorem gd_roundDigits_le' (gd : GoodDigest) (ri : Nat) :
    ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := sorry

private theorem gd_round11_d2_le' (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 := sorry

private theorem compBlocks_bgsBuildOwnerM (h : Hash) (skSeed : BitVec 128) (pos ri owner : Nat)
    (nextRoots : List Node) (activeLeaf : Option Nat) (gd : GoodDigest) (_hri : ri < 12) :
    compBlocks h (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf (gd.roundDigits ri)) =
      bgsOwnerBlocks ri := sorry

private theorem compBlocks_bgsBuildRoundOwnersM (h : Hash) (skSeed : BitVec 128)
    (pos ri nOwners openOwner targetLeaf : Nat) (nextRoots : List Node) (gd : GoodDigest) (hri : ri < 12) :
    ∀ rem roots g eds,
      compBlocks h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots
          (gd.roundDigits ri) rem roots g eds) = rem * bgsOwnerBlocks ri ∧
      (evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots
          (gd.roundDigits ri) rem roots g eds)).1.length = roots.length + rem := sorry

private theorem compBlocks_bgsBuildMiddleRoundsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc, rem ≤ 10 →
      compBlocks h (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) = rem * (256 * 205) := sorry

private theorem compBlocks_bgsMerklePairM (h : Hash) (pos k : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsMerklePairM pos k p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsMerklePairM pos k p cur acc)).length = acc.length + cur.length / 2 := sorry

private theorem compBlocks_bgsMerkleReduceM (h : Hash) (pos : Nat) :
    ∀ rem k idx cur auth, cur.length = 2 ^ (rem + 1) →
      compBlocks h (bgsMerkleReduceM pos rem k idx cur auth) = 2 ^ (rem + 1) - 2 := sorry

theorem compBlocks_bgsSignFtsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS := sorry

/-! ### 3. Exact Block Counts for `htLeafM`, `htSubtreeM`, and `htLeafSkipM` -/

private theorem compBlocks_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat)
    (digs : Option WotsDigits) (sd : Node)
    (hv : ∀ v, digs = some v → wotsNat v ch ≤ htW layer - 1) :
    compBlocks h (htLeafOneChainM layer tree lf ch digs sd) = htW layer - 1 := sorry

private theorem compBlocks_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    ∀ rem endsAcc midsAcc,
      compBlocks h (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := sorry

theorem compBlocks_htLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → wotsValidX layer v) :
    compBlocks h (htLeafM skSeed layer tree lf digs) = htLeafBlocks layer := sorry

theorem compBlocks_htLeafSkipM_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat)
    (digs : WotsDigits) (hv : wotsValidX 3 digs) :
    compBlocks h (htLeafSkipM skSeed 3 tree lf digs) = htTreeCost 3 := sorry

private theorem compBlocks_htSubtreeM (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (digs : WotsDigits) (hv : wotsValidX layer digs) (precompSib : Nat) (precompNode : Node) :
    ∀ k base,
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode k base) =
        (∑ i ∈ Finset.range (2 ^ k),
          if base + i = precompSib then 0
          else if base + i < htN layer then htLeafBlocks layer
          else 7) + (2 ^ k - 1) := sorry

theorem compBlocks_htSubtreeM_pair (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (hly : layer < 3) (digs : WotsDigits) (hv : wotsValidX layer digs)
    (precompSib : Nat) (hsib : precompSib < htN layer) (precompNode : Node) :
    compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) 0) +
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) (2 ^ (htHeight layer - 1))) =
      htTreeCost layer := sorry

/-! ### 4. Path Coverage of `H_wots` Queries (`covL` & Injectivity) -/

/-- `q` is one of the layer-`l` `H_wots` search queries on the hypertree path of `pos`. -/
def covL (l pos : Nat) (q : Query) : Prop :=
  ∃ c ch1 ch2, c < 2 ^ 24 ∧ q = wireHWots l (htTree l pos) (htLeaf l pos) c ch1 ch2

theorem queryTag_of_covL {l pos : Nat} {q : Query} (hq : covL l pos q) : queryTag q = TAG_H_WOTS := sorry

theorem htMaxCtr_lt_pow24 (l : Nat) : htMaxCtr l < 2 ^ 24 := sorry

theorem htTree_lt {l pos : Nat} (hpos : pos < 2 ^ 38) : htTree l pos < 2 ^ 64 := sorry

theorem htLeaf_lt {l pos : Nat} (hl : l < D_LAYERS) : htLeaf l pos < 4096 := sorry

theorem prefix_eq_tree_leaf (l pos : Nat) :
    pos / 2 ^ htBitOffset l = htTree l pos * 2 ^ htHeight l + htLeaf l pos := sorry

theorem covL_inj {l l' pos pos' : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < D_LAYERS)
    (hpos : pos < 2 ^ 38) (hpos' : pos' < 2 ^ 38) (h1 : covL l pos q) (h2 : covL l' pos' q) :
    l = l' ∧ pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l := sorry

theorem covL_layer_ne {l l' pos : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < l)
    (hpos : pos < 2 ^ 38) (h1 : covL l pos q) (h2 : covL l' pos q) : False := sorry

theorem prefix_mono {l l' pos pos' : Nat} (hll : l ≤ l') (hl' : l' < D_LAYERS)
    (h : pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l) :
    pos / 2 ^ htBitOffset l' = pos' / 2 ^ htBitOffset l' := sorry

theorem ev_const_pc {α : Type} (m : ProbComp α) (c : ENNReal) :
    expectedValue m (fun _ => c) = c := sorry


/-- A cache reachable on an ordinary run has a consistent deterministic trace.
Only addresses on that trace can have become occupied. -/
theorem trace_cover {α : Type} (oa : OracleComp HashSpec α) (c : RCache)
    (x : α × RCache) (hx : x ∈ support (roRun oa c)) :
    ∃ h : Hash, (∀ q u, c q = some u → h q = u) ∧ evalWithAnswerFn h oa = x.1 ∧
      ∀ q, c q = none → q ∉ queryTrace h oa → x.2 q = none := sorry


/-! ### Deferred sampling at one physical tree

The ordinary build contributes one known operand per column. In a paid trial a
column can acquire one further operand even when an earlier column was a cache hit.
The next trial starts with these sets, rather than an independent oracle. -/

abbrev padCol (l u : Nat) (j : Fin (padJoins l)) (a b : Node) : Query :=
  wireH l u (padIndex l (padBase l + j.val) / 2) (padBase l + j.val) a b

abbrev inputCol {l : Nat} (u : Nat) (i : PadInputs l) (j : Fin (padJoins l)) (b : Node) :=
  padCol l u j (i.sibling j) b

private theorem col_inj {l u : Nat} (hl : l < 4) (hu : u < 2^64)
    {j k : Fin (padJoins l)} {a b v w : Node}
    (he : padCol l u j a v = padCol l u k b w) : j = k ∧ v = w := sorry

private abbrev tweaked {l : Nat} (i : PadInputs l) (t : Nat) : Node :=
  i.basePath ⟨0, Nat.zero_lt_succ _⟩ ^^^ BitVec.ofNat 129 t

private theorem tweak_inj {l : Nat} (i : PadInputs l) {s t : Nat}
    (hs : s < PAD_TRIALS) (ht : t < PAD_TRIALS) (e : tweaked i s = tweaked i t) : s = t := sorry

structure ScanClean {l : Nat} (u : Nat) (i : PadInputs l) (t : Nat) (c : RCache) : Prop where
  first : ∀ (j : Fin (padJoins l)), j.val = 0 → ∀ s, t ≤ s → s < PAD_TRIALS →
    c (inputCol u i j (tweaked i s)) = none
  column : ∀ j, ∃ S : Finset Node, S.card ≤ t ∧ ∀ b, b ∉ S → c (inputCol u i j b) = none

/-- This trace test is enough for either ordinary builder. It mentions operands,
    not raw answers, and applies before the first paid trial. -/
theorem clean_of_ordinary {α : Type} {l u : Nat} (p : OracleComp HashSpec α)
    (inputs : α → PadInputs l) (c : RCache)
    (hf : ∀ j a b, c (padCol l u j a b) = none)
    (ht : ∀ h : Hash, let i := inputs (evalWithAnswerFn h p)
      ∀ j b, inputCol u i j b ∈ fixedQueries h p → b = i.basePath j.castSucc)
    (x : α × RCache) (hx : x ∈ support (roRun p c)) : ScanClean u (inputs x.1) 1 x.2 := sorry

private abbrev prefixAt {l : Nat} (u : Nat) (i : PadInputs l) (t : Nat)
    (n : Nat) (hn : n ≤ padJoins l) := padPrefixM l u i t n hn

private theorem prefix_cost {l u t : Nat} {i : PadInputs l} (h : Hash) :
    ∀ n hn, compBlocks h (prefixAt u i t n hn) = n := sorry

/-- An address visited in a prefix identifies the column and that column's
    unique operand on this particular execution. -/
private theorem prefix_mem {l u t : Nat} {i : PadInputs l} (hl : l < 4) (hu : u < 2^64)
    (h : Hash) (j : Fin (padJoins l)) (b : Node) :
    ∀ n hn, inputCol u i j b ∈ fixedQueries h (prefixAt u i t n hn) →
      j.val < n ∧ b = (evalWithAnswerFn h (prefixAt u i t j.val j.isLt.le)) (Fin.last j.val) := sorry

private theorem clean_next {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c)
    (x) (hx : x ∈ support (roRun (prefixAt u i t (padJoins l) le_rfl) c)) :
    ScanClean u i (t+1) x.2 := sorry

private theorem nat_ratio (a b : Nat) (hb : 0 < b) :
    (a : ENNReal) / (b : ENNReal) = ENNReal.ofReal ((a : ℝ) / (b : ℝ)) := sorry

/-- The integer fibre count gives a strictly better maximum than the convenient
    atom used in the SPEC geometric bound (2^64 has remainder 120 modulo 136). -/
theorem merkle_fibre_bound_lt_padAtom :
    ((256 * ((2^64 / 136 + 1) * 2^64) : Nat) : ℝ) / ((2^256 : Nat) : ℝ) < padAtom := sorry

/-- Uniform raw answers with an assigned Merkle label inject into the three
unused fields: eight bits, the upper-digit quotient by 136, and 64 bits. -/
private theorem pad_point (p : Node) :
    Pr[fun u : BitVec 256 => merkleNodeOf u = p | ($ᵗ BitVec 256 : ProbComp _)] ≤
      ENNReal.ofReal padAtom := sorry

private theorem pad_seen (seen : Finset Node) :
    Pr[fun u : BitVec 256 => merkleNodeOf u ∈ seen | ($ᵗ BitVec 256 : ProbComp _)] ≤
      (seen.card : ENNReal) * ENNReal.ofReal padAtom := sorry


private theorem V_bind_fixed {α β : Type} (z : ENNReal) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) (c : RCache) (n : Nat) (hn : ∀ h, compBlocks h p = n) :
    V z (p >>= k) c = z^n * expectedValue (roRun p c) (fun x => V z (k x.1) x.2) := sorry



private noncomputable def lowFrac (m : Nat) : ℝ := ((2^120 / m : Nat) : ℝ) / 2^120
private noncomputable def aliasStep : ℝ := ((PAD_TRIALS+1 : Nat) : ℝ) * padAtom

private theorem alias_nn : 0 ≤ aliasStep := sorry
private theorem low_bounds {m : Nat} (hm : m = 161 ∨ m = 256) :
    0 ≤ lowFrac m ∧ lowFrac m ≤ 1 := sorry

/-- Within each upper 136-bit word, choose the first appropriate residue in
    each complete block of m low words. No uniformity claim about the high digit. -/
private theorem residue_mass {m : Nat} (hm : m = 161 ∨ m = 256) (w : Nat) :
    ENNReal.ofReal (lowFrac m) ≤
      Pr[fun a : BitVec 256 => (merkleNodeOf a).toNat % m = w % m | ($ᵗ BitVec 256 : ProbComp _)] := sorry

private noncomputable def stale (q : Query) (c : RCache) : ENNReal := if c q = none then 0 else 1

private noncomputable def endEV {l : Nat} (u : Nat) (i : PadInputs l) (t n : Nat)
    (hn : n ≤ padJoins l) (c : RCache) (f : Node → RCache → ENNReal) :=
  expectedValue (roRun (prefixAt u i t n hn) c) fun x => f (x.1 (Fin.last n)) x.2

private theorem endEV_step {l u t n : Nat} (i : PadInputs l) (hn : n+1 ≤ padJoins l)
    (c : RCache) (f : Node → RCache → ENNReal) :
    endEV u i t (n+1) hn c f =
      endEV u i t n (by omega) c fun b k =>
        expectedValue ((HashSpec.randomOracle (inputCol u i ⟨n,hn⟩ b)).run k)
          fun y => f (merkleNodeOf y.1) y.2 := sorry

private theorem endEV_future {l u t n : Nat} {i : PadInputs l} {hn : n ≤ padJoins l}
    (hl : l < 4) (hu : u < 2^64) {j : Fin (padJoins l)} (hj : n ≤ j.val) (b : Node)
    {c : RCache} (hc : c (inputCol u i j b) = none) {x}
    (hx : x ∈ support (roRun (prefixAt u i t n hn) c)) : x.2 (inputCol u i j b) = none := sorry

/-- At depth j the chance of an already occupied operand is at most jδ.
    A cached previous column is allowed to lose with probability one. -/
private theorem stale_le {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c) :
    ∀ j (hj : j < padJoins l), endEV u i t j hj.le c (fun b k => stale (inputCol u i ⟨j,hj⟩ b) k) ≤
      ENNReal.ofReal ((j : ℝ)*aliasStep) := sorry

private theorem last_miss {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c)
    {n : Nat} (hn : n+1 ≤ padJoins l) {m : Nat} (hm : m = 161 ∨ m = 256) (w : Nat) :
    endEV u i t (n+1) hn c (fun b _ => if b.toNat % m ≠ w % m then 1 else 0) ≤
      ENNReal.ofReal (1 - (1 - (n:ℝ)*aliasStep)*lowFrac m) := sorry


noncomputable def exhaustion {α : Type} : PadResult α → ENNReal
  | .exhausted => 1
  | .found _ => 0

private theorem trial_miss {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c)
    (hd : 0 < padJoins l) (hm : padMod l = 161 ∨ padMod l = 256) :
    expectedValue (roRun (prefixAt u i t (padJoins l) le_rfl) c)
      (fun x => if ¬ padAgrees l i x.1 = true then 1 else 0) ≤
      ENNReal.ofReal (1 - padHit (padJoins l) (padMod l)) := sorry

theorem scan_bounds {l u : Nat} (i : PadInputs l) (hl : l < 4) (hu : u < 2^64)
    (hd : 0 < padJoins l) (hm : padMod l = 161 ∨ padMod l = 256)
    (z : ENNReal) (G : ℝ) (hg : 1 ≤ G)
    (hp : padHit (padJoins l) (padMod l) ≤ 1)
    (hstep : z^padJoins l * ENNReal.ofReal (1+(1-padHit (padJoins l) (padMod l))*(G-1)) ≤ ENNReal.ofReal G) :
    ∀ n t, t+n ≤ PAD_TRIALS → ∀ c, ScanClean u i t c →
      V z (padNonzeroM l u i n t) c ≤ ENNReal.ofReal G ∧
      expectedValue (roRun (padNonzeroM l u i n t) c) (fun x => exhaustion x.1) ≤
        ENNReal.ofReal (1-padHit (padJoins l) (padMod l))^n := sorry

theorem search_bounds {l u : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (hi : ScanClean u i 1 c) (hd : 0 < padJoins l)
    (hm : padMod l = 161 ∨ padMod l = 256) (z : ENNReal) (G : ℝ) (hg : 1 ≤ G)
    (hp : padHit (padJoins l) (padMod l) ≤ 1)
    (hstep : z^padJoins l * ENNReal.ofReal (1+(1-padHit (padJoins l) (padMod l))*(G-1)) ≤ ENNReal.ofReal G) :
    V z (searchPadM l u i) c ≤ ENNReal.ofReal G ∧
      expectedValue (roRun (searchPadM l u i) c) (fun x => exhaustion x.1) ≤
        ENNReal.ofReal ((1-padHit (padJoins l) (padMod l))^(PAD_TRIALS-1)) := sorry

theorem geo_budget_step {z : ENNReal} {r p : ℝ} {d : Nat}
    (hz : z ≤ ENNReal.ofReal r) (hr : 0 ≤ r) (hp : p ≤ 1)
    (hg : 1 ≤ padFactor p r d) (hd : 0 < 1-(1-p)*r^d) :
    z^d * ENNReal.ofReal (1+(1-p)*(padFactor p r d-1)) ≤ ENNReal.ofReal (padFactor p r d) := sorry

abbrev heapInputs (hp : L3Heap) : PadInputs 3 :=
  PadInputs.ofNodes 3 (fun k j => (hp.level k).getD j 0)

private theorem buildL3LeavesM_blocks_len (h : Hash) (skSeed : BitVec 128) :
    ∀ rem acc,
      compBlocks h (buildL3LeavesM skSeed rem acc) =
        (∑ j ∈ Finset.range rem, if 512 - (rem - j) < htN 3 then 941 else 7) ∧
      (evalWithAnswerFn h (buildL3LeavesM skSeed rem acc)).length = acc.length + rem := sorry

private theorem htMerklePairL3M_blocks_len (h : Hash) (ht : Nat) :
    ∀ (cur : List Node) (idx : Nat) (acc : List Node),
      compBlocks h (htMerklePairL3M ht idx cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (htMerklePairL3M ht idx cur acc)).length = acc.length + cur.length / 2 := sorry

private theorem buildL3LevelsM_blocks (h : Hash) :
    ∀ rem ht cur acc, cur.length = 2 ^ (rem + 1) →
      compBlocks h (buildL3LevelsM rem ht cur acc) = 2 ^ (rem + 1) - 2 := sorry

private theorem sum_l3_leaves_blocks :
    (∑ j ∈ Finset.range 512, if 512 - (512 - j) < htN 3 then 941 else 7) = 392128 := sorry

private theorem ordinary_blocks (h : Hash) (seed : BitVec 128) :
    compBlocks h (ordinaryL3HeapM seed) = 392638 := sorry

attribute [local irreducible] ordinaryL3HeapM buildL3HeapM searchPadM padNonzeroM

theorem top_clean (seed : BitVec 128) (x) (hx : x ∈ support (roRun (ordinaryL3HeapM seed) ∅)) :
    ScanClean 0 (heapInputs x.1) 1 x.2 := sorry

theorem V_build_geometric {z : ENNReal} {r : ℝ} (hz : z ≤ ENNReal.ofReal r)
    (h1 : 1 ≤ z) (hr : 0 ≤ r) (hg : 1 ≤ padFactor (padHit 2 161) r 2)
    (hd : 0 < 1-(1-padHit 2 161)*r^2) (seed : BitVec 128) (root : Bool) :
    V z (buildL3HeapM seed root) ∅ ≤
      z^(392638 + if root then 1 else 0) * ENNReal.ofReal (padFactor (padHit 2 161) r 2) := sorry

theorem V_keygenIdeal_product (sk : SecretKey) : V zKeygen (keygenIdeal sk) ∅ ≤
    zKeygen^392639 * ENNReal.ofReal (padFactor (padHit 2 161) PadRow.Zk 2) := sorry

theorem V_keygenIdeal_millionths (sk : SecretKey) :
    V zKeygen (keygenIdeal sk) ∅ ≤ ENNReal.ofReal (61439350445/1000000 : ℝ) := sorry

theorem V_keygenIdeal_le (sk : SecretKey) : V zKeygen (keygenIdeal sk) ∅ ≤ (2 : ENNReal)^16 := sorry

theorem search_blocks_le (h : Hash) (l u : Nat) (i : PadInputs l) :
    compBlocks h (searchPadM l u i) ≤ padJoins l * (PAD_TRIALS-1) := sorry

abbrev WalkOut := HtSubOut × Captures

def walkHalf (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (a : Node) (base : Nat) :
    OracleComp HashSpec WalkOut :=
  if padEnabled l then htSubtreeCapM s l u f ds (f ^^^ 1) a (htHeight l-1) base
  else do let out ← htSubtreeM s l u f ds (f ^^^ 1) a (htHeight l-1) base; pure (out,[])

def walkPair (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (a : Node) :
    OracleComp HashSpec (WalkOut × WalkOut) := do
  let x ← walkHalf s l u f ds a 0
  let y ← walkHalf s l u f ds a (2^(htHeight l-1))
  pure (x,y)

abbrev walkInputs (l : Nat) (p : WalkOut × WalkOut) : PadInputs l :=
  PadInputs.ofNodes l fun h j => ((p.1.2 ++ p.2.2).lookup (h,j)).getD 0

theorem walk_frames (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (a : Node) :
    OnlyQueries (TreeFrame l u) (walkPair s l u f ds a) := sorry

/-- Capturing labels changes neither the ordinary output nor a single address.
    This trace equality also holds for a precomputed sibling supplied by a continuation. -/
private theorem capture_trace (h : Hash) (s : BitVec 128) (l u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) : ∀ k b,
    (evalWithAnswerFn h (htSubtreeCapM s l u f ds sib a k b)).1 =
      evalWithAnswerFn h (htSubtreeM s l u f ds sib a k b) ∧
    fixedQueries h (htSubtreeCapM s l u f ds sib a k b) = fixedQueries h (htSubtreeM s l u f ds sib a k b) := sorry

theorem walk_cost (h : Hash) (s : BitVec 128) {l : Nat} (hl : l < 3) (u f : Nat)
    (ds : WotsDigits) (hv : wotsValidX l ds) (hs : f ^^^ 1 < htN l) (a : Node) :
    compBlocks h (walkPair s l u f ds a) = htTreeCost l := sorry

theorem walk_clean (s : BitVec 128) {l u f : Nat} (hl : l < 2) (he : padEnabled l = true) (hu : u < 2^64)
    (hf : f < htN l) (ds : WotsDigits) (a : Node) (c : RCache)
    (hfree : ∀ q, joinKey q = some (l,u) → c q = none) (x)
    (hx : x ∈ support (roRun (walkPair s l u f ds a) c)) :
    ScanClean u (walkInputs l x.1) 1 x.2 := sorry


/-! ### Finite cylinders for the structural event -/

private noncomputable def probeDigits (l : Nat) : {v : WotsDigits // wotsValidX l v} :=
  unrankWotsEquiv l ⟨0, sorry⟩

/-- One full, ordinary input for a lower-tree probe. Leaf 0 is opened with a
    valid dummy codeword and its real sibling, so all captured nodes are ordinary. -/
noncomputable def lowerInputM (seed : BitVec 128) (l u : Nat) : OracleComp HashSpec (PadInputs l) := do
  let a ← htLeafM seed l u 1 none
  let x ← walkPair seed l u 0 (probeDigits l).1 (merkleNodeOf a.1)
  pure (walkInputs l x)

noncomputable irreducible_def padProbe (seed : BitVec 128) (l u : Nat) : OracleComp HashSpec (PadResult (PadSpine l)) :=
  if h : l = 3 then (by subst l; exact ordinaryL3HeapM seed >>= fun hp => searchPadM 3 0 (heapInputs hp))
  else lowerInputM seed l u >>= searchPadM l u

private theorem eval_lowerInput (h : Hash) (s : BitVec 128) {l u : Nat} (hl : l < 2) (he : padEnabled l = true) (hu : u < 2^64) :
    evalWithAnswerFn h (lowerInputM s l u) = ordinaryPadInputs h s l u := sorry

theorem padOutcome_enabled (h : Hash) (s : BitVec 128) (l u : Nat) (en : padEnabled l = true) :
    padOutcome h s l u = evalWithAnswerFn h (searchPadM l u (ordinaryPadInputs h s l u)) := sorry

theorem eval_padProbe (h : Hash) (s : BitVec 128) {l u : Nat} (hl : l < 4)
    (hen : padEnabled l = true) (hu : u < 2^64) (htop : l = 3 → u = 0) :
    evalWithAnswerFn h (padProbe s l u) = padOutcome h s l u := sorry

private theorem tail_at {l u : Nat} {i : PadInputs l} {c : RCache} (hl : l < 4)
    (hu : u < 2^64) (hen : padEnabled l = true) (hi : ScanClean u i 1 c) :
    expectedValue (roRun (searchPadM l u i) c) (fun x => exhaustion x.1) ≤
      ENNReal.ofReal ((1-padHit (padJoins l) (padMod l))^(PAD_TRIALS-1)) := sorry

theorem padProbe_tail (s : BitVec 128) {l u : Nat} (hl : l < 4) (hen : padEnabled l = true)
    (hu : u < 2^64) (htop : l = 3 → u = 0) :
    expectedValue (withRandomOracle (padProbe s l u)) exhaustion ≤
      ENNReal.ofReal ((1-padHit (padJoins l) (padMod l))^(PAD_TRIALS-1)) := sorry

abbrev Upper0 := Fin (htN 1) × Fin (htN 2) × Fin (htN 3)
abbrev Upper1 := Fin (htN 2) × Fin (htN 3)
def tree0Of (p : Upper0) := p.1.val + 1024*(p.2.1.val + 512*p.2.2.val)
def tree1Of (p : Upper1) := p.1.val + 512*p.2.val

noncomputable def padTrees (l : Nat) : Finset Nat :=
  if padEnabled l then match l with
    | 0 => Finset.univ.image tree0Of
    | 1 => Finset.univ.image tree1Of
    | 3 => {0}
    | _ => ∅
  else ∅

theorem mem_padTrees (gd : GoodDigest) {l : Nat} (hl : l < 4) (hen : padEnabled l = true) :
    htTree l gd.posNat ∈ padTrees l := sorry

private theorem trees_prop {l u : Nat} (hl : l < 4) (hu : u ∈ padTrees l) :
    padEnabled l = true ∧ u < 2^64 ∧ (l = 3 → u = 0) := sorry

private theorem card_padTrees (l : Nat) (hl : l < 4) : (padTrees l).card ≤ reachableEnabledTrees l := sorry

noncomputable abbrev padFootprint (sk : SecretKey) (l u : Nat) : Finset Query :=
  footprint (padProbe (skSeedOf sk) l u)

noncomputable irreducible_def Q_pad (sk : SecretKey) : Finset Query :=
  (Finset.range D_LAYERS).biUnion fun l => (padTrees l).biUnion fun u => footprint (padProbe (skSeedOf sk) l u)

theorem footprint_padProbe {sk : SecretKey} {l u : Nat} (hl : l < D_LAYERS) (hu : u ∈ padTrees l) :
    footprint (padProbe (skSeedOf sk) l u) ⊆ Q_pad sk := sorry

/-- Pointwise cylinder statement for replay on larger domains or arbitrary completions. -/
theorem padGood_congr_on (sk : SecretKey) {h h' : Hash}
    (agree : ∀ q ∈ Q_pad sk, h q = h' q) : PadGood h sk ↔ PadGood h' sk := sorry

open Classical in
private theorem finite_event_union {α ι : Type} [DecidableEq ι] (m : ProbComp α) (s : Finset ι)
    (P : ι → α → Prop) : Pr[fun a => ∃ i ∈ s, P i a | m] ≤ ∑ i ∈ s, Pr[P i | m] := sorry

/-- Uniform on any finite extension of the structural cylinder. No per-message
    union and no products of success probabilities of different searches. -/
theorem prob_not_PadGood_le (sk : SecretKey) (D : Finset Query) (cover : Q_pad sk ⊆ D) :
    Pr[fun g => ¬ PadGood (extend D ∅ g) sk | tableDraw D] ≤ ENNReal.ofReal epsPad := sorry

end ShrincsGolfCandidate.M167_2832.Budgets
