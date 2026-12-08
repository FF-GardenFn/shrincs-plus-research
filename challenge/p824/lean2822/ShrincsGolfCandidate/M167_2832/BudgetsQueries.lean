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
      if k % 16 = KIND_H_HT then some (l % 16,u % 2^64) else none := by
  let hdr := packHdr0 TAG_CIRCUIT k l a j s (hiMaskOf ns)
  have w0 : unpackWord (wireCircuit b hb k l u a j s ns).2 0 = hdr := by
    unfold wireCircuit
    rw [query_word b hb _ (by omega : 0 < 8*b), if_pos rfl]
  have w1 : unpackWord (wireCircuit b hb k l u a j s ns).2 1 = BitVec.ofNat 64 u := by
    unfold wireCircuit
    rw [query_word b hb _ (by omega : 1 < 8*b), if_neg Nat.one_ne_zero, if_pos rfl]
  have kind : hdr.toNat / 256 % 16 = k % 16 := by
    simp only [hdr, packHdr0, BitVec.toNat_ofNat, TAG_CIRCUIT]; omega
  have layer : hdr.toNat / 4096 % 16 = l % 16 := by
    simp only [hdr, packHdr0, BitVec.toNat_ofNat, TAG_CIRCUIT]; omega
  simp only [joinKey, queryTag_wireCircuit, w0, w1, BitVec.toNat_ofNat, kind, layer, true_and]

@[simp] theorem joinKey_wireH (l u a j : Nat) (x y : Node) :
    joinKey (wireH l u a j x y) = some (l % 16,u % 2^64) := by
  rw [wireH, joinKey_circuit, if_pos (by decide)]

theorem joinKey_none_of_tag {q : Query} (h : queryTag q ≠ TAG_CIRCUIT) : joinKey q = none := by
  simp only [joinKey, h, false_and, if_false]

def LeafFrame (q : Query) := queryTag q < 2 ∧ joinKey q = none

def TreeFrame (l u : Nat) (q : Query) := queryTag q < 2 ∧
  (joinKey q = none ∨ joinKey q = some (l % 16,u % 2^64))

theorem LeafFrame.tree {q : Query} (hq : LeafFrame q) (l u : Nat) : TreeFrame l u q :=
  ⟨hq.1, Or.inl hq.2⟩

private theorem frame_join (l u a j : Nat) (x y : Node) : TreeFrame l u (wireH l u a j x y) :=
  ⟨by rw [wireH, queryTag_wireCircuit]; decide, Or.inr (joinKey_wireH ..)⟩

private theorem frame_prf (bg : Bool) (l u a j : Nat) (s : BitVec 128) :
    LeafFrame (wirePrf bg l u a j s) :=
  ⟨by rw [queryTag_wirePrf]; decide, joinKey_none_of_tag (by rw [queryTag_wirePrf]; decide)⟩

private theorem frame_circuit (b : Nat) (hb : 1 ≤ b) (k l u a j s : Nat) (ns : List Node)
    (hk : k % 16 ≠ KIND_H_HT) : LeafFrame (wireCircuit b hb k l u a j s ns) :=
  ⟨by rw [queryTag_wireCircuit]; decide, by rw [joinKey_circuit, if_neg hk]⟩
theorem frames_bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      OnlyQueries LeafFrame
        (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_circuit _ _ _ _ _ _ _ _ _ (by decide))
    · intro ans; exact ih (start + 1) (bgsGuardRed ri depth start ans)

theorem frames_bgsGuardWithSave (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) :
    OnlyQueries LeafFrame
      (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) := by
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    exact onlyQueries_bind (frames_bgsGuardChainM _ _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some _ =>
    exact onlyQueries_bind (frames_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (frames_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem frames_bgsRound11LeavesM (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) :
    ∀ rem acc sv,
      OnlyQueries LeafFrame
        (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsRound11LeavesM]
  | succ rem ih =>
    intro acc sv
    unfold bgsRound11LeavesM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_prf ..)
    · intro _
      apply onlyQueries_bind (frames_bgsGuardWithSave _ _ _ _ _ _ _ _)
      intro _
      apply onlyQueries_bind (frames_bgsGuardWithSave _ _ _ _ _ _ _ _)
      intro _; exact ih _ _

theorem frames_bgsRoundGLLeavesM (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      OnlyQueries LeafFrame
        (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [bgsRoundGLLeavesM]
  | succ rem ih =>
    intro acc
    unfold bgsRoundGLLeavesM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_circuit _ _ _ _ _ _ _ _ _ (by decide))
    · intro _; exact ih _

theorem frames_bgsEdgeGuardListM (pos ri owner d cap : Nat) (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv,
      OnlyQueries LeafFrame
        (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) := by
  intro j cur
  induction cur generalizing j with
  | nil => intro _ _; simp [bgsEdgeGuardListM]
  | cons nd rest ih =>
    intro acc sv
    unfold bgsEdgeGuardListM
    exact onlyQueries_bind (frames_bgsGuardWithSave _ _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem frames_bgsNodeMergeListM (pos ri owner d : Nat) :
    ∀ p cur acc,
      OnlyQueries LeafFrame
        (bgsNodeMergeListM pos ri owner d p cur acc) := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro _; simp [bgsNodeMergeListM]
  | singleton _ => intro _; simp [bgsNodeMergeListM]
  | cons_cons l r rest ih =>
    intro acc
    unfold bgsNodeMergeListM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_circuit _ _ _ _ _ _ _ _ _ (by decide))
    · intro _; exact ih _ _

theorem frames_bgsClimbOwnerM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges,
      OnlyQueries LeafFrame
        (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsClimbOwnerM]
  | succ rem ih =>
    intro k cur edges
    unfold bgsClimbOwnerM
    exact onlyQueries_bind (frames_bgsEdgeGuardListM _ _ _ _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (frames_bgsNodeMergeListM _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem frames_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List Node)
    (activeLeaf : Option Nat) (digs : List Nat) :
    OnlyQueries LeafFrame
      (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs) := by
  unfold bgsBuildOwnerM
  dsimp only
  split_ifs
  · exact onlyQueries_bind (frames_bgsRound11LeavesM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (frames_bgsClimbOwnerM _ _ _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  · exact onlyQueries_bind (frames_bgsRoundGLLeavesM _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
        onlyQueries_bind (frames_bgsClimbOwnerM _ _ _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem frames_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    ∀ rem roots gd eds,
      OnlyQueries LeafFrame
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsBuildRoundOwnersM]
  | succ rem ih =>
    intro roots gd eds
    unfold bgsBuildRoundOwnersM
    exact onlyQueries_bind (frames_bgsBuildOwnerM _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem frames_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc,
      OnlyQueries LeafFrame
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro nextRoots edgesAcc
    unfold bgsBuildMiddleRoundsM
    exact onlyQueries_bind (frames_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ih _ _

theorem frames_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc,
      OnlyQueries LeafFrame (bgsMerklePairM pos k p cur acc) := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton _ => intro _; simp [bgsMerklePairM]
  | cons_cons l r rest ih =>
    intro acc
    unfold bgsMerklePairM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_circuit _ _ _ _ _ _ _ _ _ (by decide))
    · intro _; exact ih _ _

theorem frames_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth,
      OnlyQueries LeafFrame (bgsMerkleReduceM pos rem k idx cur auth) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro k idx cur auth
    unfold bgsMerkleReduceM
    exact onlyQueries_bind (frames_bgsMerklePairM _ _ _ _ _) fun _ => ih _ _ _ _

theorem frames_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OnlyQueries LeafFrame (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  exact onlyQueries_bind (frames_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (frames_bgsBuildMiddleRoundsM _ _ _ _ _) fun _ =>
      onlyQueries_bind (frames_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (frames_bgsMerkleReduceM _ _ _ _ _ _) fun _ =>
          onlyQueries_pure _ _

theorem frames_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      OnlyQueries LeafFrame (htChainM layer tree leaf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [htChainM]
  | succ steps ih =>
    intro start nd
    unfold htChainM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_circuit _ _ _ _ _ _ _ _ _ (by decide))
    · intro ans; exact ih (start + 1) (chainRed start ans)

theorem frames_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    OnlyQueries LeafFrame (htLeafOneChainM layer tree lf ch digs sd) := by
  unfold htLeafOneChainM
  cases digs with
  | none => exact onlyQueries_bind (frames_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | some _ =>
    exact onlyQueries_bind (frames_htChainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (frames_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem frames_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries LeafFrame
        (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc
    unfold htLeafPairsM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_prf ..)
    · intro _
      dsimp only
      split_ifs
      · exact onlyQueries_bind (frames_htLeafOneChainM _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (frames_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
      · exact onlyQueries_bind (frames_htLeafOneChainM _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (frames_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _

theorem frames_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    OnlyQueries LeafFrame (htLeafM skSeed layer tree lf digs) := by
  unfold htLeafM
  apply onlyQueries_bind (frames_htLeafPairsM _ _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind
  · exact (onlyQueries_hQuery ..).2 (frame_circuit _ _ _ _ _ _ _ _ _ (by decide))
  · intro _; exact onlyQueries_pure _ _

theorem frames_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : WotsDigits) :
    ∀ rem midsAcc,
      OnlyQueries LeafFrame
        (htLeafSkipPairsM skSeed layer tree lf nPairs digs rem midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [htLeafSkipPairsM]
  | succ rem ih =>
    intro midsAcc
    unfold htLeafSkipPairsM
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_prf ..)
    · intro _
      dsimp only
      split_ifs
      · exact onlyQueries_bind (frames_htChainM _ _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
            onlyQueries_bind (frames_htChainM _ _ _ _ _ _ _) fun _ =>
              onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
      · exact onlyQueries_bind (frames_htChainM _ _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
            onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (frames_htChainM _ _ _ _ _ _ _) fun _ =>
            onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _

theorem frames_htLeafSkipM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : WotsDigits) :
    OnlyQueries LeafFrame (htLeafSkipM skSeed layer tree lf digs) :=
  frames_htLeafSkipPairsM skSeed layer tree lf ((htL layer + 1) / 2) digs _ []

theorem frames_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries LeafFrame (htPadLeafM skSeed layer tree lf) := by
  unfold htPadLeafM
  apply onlyQueries_bind
  · exact (onlyQueries_hQuery ..).2 (frame_prf ..)
  · intro _; exact (onlyQueries_hQuery ..).2 (frame_circuit _ _ _ _ _ _ _ _ _ (by decide))

theorem frames_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node) :
    ∀ h base,
      OnlyQueries (TreeFrame layer tree)
        (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h base) := by
  intro h
  induction h with
  | zero =>
    intro base
    unfold htSubtreeM
    split_ifs
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_mono (P := LeafFrame) (fun _ h => h.tree layer tree) (frames_htLeafM _ _ _ _ _)) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_mono (P := LeafFrame) (fun _ h => h.tree layer tree) (frames_htLeafM _ _ _ _ _)) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_mono (P := LeafFrame) (fun _ h => h.tree layer tree) (frames_htPadLeafM _ _ _ _)) fun _ => onlyQueries_pure _ _
  | succ h ih =>
    intro base
    unfold htSubtreeM
    apply onlyQueries_bind (ih base)
    intro _
    apply onlyQueries_bind (ih (base + 2 ^ h))
    intro _
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_join ..)
    · intro _; split_ifs <;> exact onlyQueries_pure _ _

theorem frames_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries LeafFrame (buildL3LeavesM skSeed rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc
    unfold buildL3LeavesM
    dsimp only
    split_ifs
    · exact onlyQueries_bind (frames_htLeafM _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
    · exact onlyQueries_bind (frames_htPadLeafM _ _ _ _) fun _ => ih _

theorem frames_htMerklePairL3M (h : Nat) :
    ∀ idx cur acc, OnlyQueries (TreeFrame 3 0) (htMerklePairL3M h idx cur acc) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [htMerklePairL3M]
  | singleton _ => intro _; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro acc
    unfold htMerklePairL3M
    apply onlyQueries_bind
    · exact (onlyQueries_hQuery ..).2 (frame_join ..)
    · intro _; exact ih _ _

theorem frames_buildL3LevelsM :
    ∀ rem h cur acc, OnlyQueries (TreeFrame 3 0) (buildL3LevelsM rem h cur acc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro h cur acc
    unfold buildL3LevelsM
    exact onlyQueries_bind (frames_htMerklePairL3M _ _ _ _) fun _ => ih _ _ _


theorem frames_prefix (l u : Nat) (i : PadInputs l) (t : Nat) :
    ∀ n hn, OnlyQueries (TreeFrame l u) (padPrefixM l u i t n hn) := by
  intro n; induction n with
  | zero => intro _; exact onlyQueries_pure _ _
  | succ n ih =>
    intro hn
    exact onlyQueries_bind (ih _) fun _ =>
      onlyQueries_bind ((onlyQueries_hQuery ..).2 (frame_join ..)) fun _ => onlyQueries_pure _ _

attribute [local irreducible] padNonzeroM searchPadM buildL3LeavesM buildL3LevelsM buildL3HeapM

theorem frames_nonzero (l u : Nat) (i : PadInputs l) :
    ∀ n t, OnlyQueries (TreeFrame l u) (padNonzeroM l u i n t) := by
  intro n; induction n with
  | zero => intro t; rw [padNonzeroM_zero_eq]; exact onlyQueries_pure _ _
  | succ n ih =>
    intro t; rw [padNonzeroM_succ_eq]
    apply onlyQueries_bind (frames_prefix ..)
    intro path; split
    · exact onlyQueries_pure _ _
    · exact ih _

theorem frames_search (l u : Nat) (i : PadInputs l) :
    OnlyQueries (TreeFrame l u) (searchPadM l u i) := by
  rw [searchPadM_eq]
  split
  · exact onlyQueries_pure _ _
  · exact frames_nonzero ..

theorem frames_cap (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) :
    ∀ k b, OnlyQueries (TreeFrame l u) (htSubtreeCapM s l u f ds sib a k b) := by
  intro k; induction k with
  | zero =>
    intro b; exact onlyQueries_bind (frames_htSubtreeM ..) fun _ => onlyQueries_pure _ _
  | succ k ih =>
    intro b; unfold htSubtreeCapM
    apply onlyQueries_bind (ih b); rintro ⟨⟨_,_,_⟩,_⟩
    apply onlyQueries_bind (ih _); rintro ⟨⟨_,_,_⟩,_⟩
    apply onlyQueries_bind ((onlyQueries_hQuery ..).2 (frame_join ..))
    intro _; split_ifs <;> exact onlyQueries_pure _ _

theorem frames_ordinaryL3 (s : BitVec 128) : OnlyQueries (TreeFrame 3 0) (ordinaryL3HeapM s) := by
  unfold ordinaryL3HeapM
  apply onlyQueries_bind (onlyQueries_mono (P := LeafFrame) (fun _ h => h.tree 3 0)
    (frames_buildL3LeavesM s 512 []))
  intro leaves
  exact onlyQueries_bind (frames_buildL3LevelsM 8 0 leaves [leaves]) fun _ => onlyQueries_pure _ _

attribute [local irreducible] ordinaryL3HeapM

theorem frames_buildL3 (s : BitVec 128) (root : Bool) :
    OnlyQueries (TreeFrame 3 0) (buildL3HeapM s root) := by
  rw [buildL3HeapM_eq]
  apply onlyQueries_bind (frames_ordinaryL3 s)
  intro hp
  apply onlyQueries_bind (frames_search ..)
  rintro (_ | w)
  · exact onlyQueries_pure _ _
  · apply onlyQueries_bind
    · cases root with
      | false => exact onlyQueries_pure _ _
      | true => exact (onlyQueries_hQuery ..).2 (frame_join ..)
    · intro _; exact onlyQueries_pure _ _

private theorem leaf_tags {α : Type} {p : OracleComp HashSpec α} (h : OnlyQueries LeafFrame p) :
    OnlyQueries (fun q => queryTag q < 2) p := onlyQueries_mono (P := LeafFrame) (fun _ hq => hq.1) h

private theorem tree_tags {α : Type} {p : OracleComp HashSpec α} {l u : Nat} (h : OnlyQueries (TreeFrame l u) p) :
    OnlyQueries (fun q => queryTag q < 2) p := onlyQueries_mono (P := TreeFrame l u) (fun _ hq => hq.1) h

theorem onlyQueries_buildL3HeapM (s : BitVec 128) (root : Bool) :
    OnlyQueries (fun q => queryTag q < 2) (buildL3HeapM s root) :=
  tree_tags (frames_buildL3 s root)

theorem onlyQueries_searchPadM (l u : Nat) (i : PadInputs l) :
    OnlyQueries (fun q => queryTag q < 2) (searchPadM l u i) :=
  tree_tags (frames_search l u i)

theorem onlyQueries_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OnlyQueries (fun q => queryTag q < 2) (bgsSignFtsM skSeed gd) :=
  leaf_tags (frames_bgsSignFtsM ..)

theorem onlyQueries_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafM skSeed layer tree lf digs) :=
  leaf_tags (frames_htLeafM ..)

theorem onlyQueries_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries (fun q => queryTag q < 2) (htPadLeafM skSeed layer tree lf) :=
  leaf_tags (frames_htPadLeafM ..)

theorem onlyQueries_htLeafSkipM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafSkipM skSeed layer tree lf digs) :=
  leaf_tags (frames_htLeafSkipM ..)

theorem onlyQueries_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node) :
    ∀ h base,
      OnlyQueries (fun q => queryTag q < 2)
        (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h base) := fun h b => tree_tags (frames_htSubtreeM _ _ _ _ _ _ _ h b)

theorem onlyQueries_bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) := by
  intro steps start nd
  exact leaf_tags (frames_bgsGuardChainM pos ri owner depth nodeIdx steps start nd)

theorem onlyQueries_bgsGuardWithSave (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) := by
  exact leaf_tags (frames_bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd)

theorem onlyQueries_bgsRound11LeavesM (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) :
    ∀ rem acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) := by
  intro rem acc sv
  exact leaf_tags (frames_bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv)

theorem onlyQueries_bgsRoundGLLeavesM (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) := by
  intro rem acc
  exact leaf_tags (frames_bgsRoundGLLeavesM pos ri owner nextRoots rem acc)

theorem onlyQueries_bgsEdgeGuardListM (pos ri owner d cap : Nat) (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) := by
  intro j cur acc sv
  exact leaf_tags (frames_bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv)

theorem onlyQueries_bgsNodeMergeListM (pos ri owner d : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsNodeMergeListM pos ri owner d p cur acc) := by
  intro p cur acc
  exact leaf_tags (frames_bgsNodeMergeListM pos ri owner d p cur acc)

theorem onlyQueries_bgsClimbOwnerM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) := by
  intro rem k cur edges
  exact leaf_tags (frames_bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges)

theorem onlyQueries_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List Node)
    (activeLeaf : Option Nat) (digs : List Nat) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs) := by
  exact leaf_tags (frames_bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs)

theorem onlyQueries_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    ∀ rem roots gd eds,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := by
  intro rem roots gd eds
  exact leaf_tags (frames_bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds)

theorem onlyQueries_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := by
  intro rem nextRoots edgesAcc
  exact leaf_tags (frames_bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc)

theorem onlyQueries_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerklePairM pos k p cur acc) := by
  intro p cur acc
  exact leaf_tags (frames_bgsMerklePairM pos k p cur acc)

theorem onlyQueries_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerkleReduceM pos rem k idx cur auth) := by
  intro rem k idx cur auth
  exact leaf_tags (frames_bgsMerkleReduceM pos rem k idx cur auth)

theorem onlyQueries_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2) (htChainM layer tree leaf ch start steps nd) := by
  intro steps start nd
  exact leaf_tags (frames_htChainM layer tree leaf ch steps start nd)

theorem onlyQueries_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafOneChainM layer tree lf ch digs sd) := by
  exact leaf_tags (frames_htLeafOneChainM layer tree lf ch digs sd)

theorem onlyQueries_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) := by
  intro rem endsAcc midsAcc
  exact leaf_tags (frames_htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc)

theorem onlyQueries_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : WotsDigits) :
    ∀ rem midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafSkipPairsM skSeed layer tree lf nPairs digs rem midsAcc) := by
  intro rem midsAcc
  exact leaf_tags (frames_htLeafSkipPairsM skSeed layer tree lf nPairs digs rem midsAcc)

theorem onlyQueries_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LeavesM skSeed rem acc) := by
  intro rem acc
  exact leaf_tags (frames_buildL3LeavesM skSeed rem acc)

theorem onlyQueries_htMerklePairL3M (h : Nat) :
    ∀ idx cur acc, OnlyQueries (fun q => queryTag q < 2) (htMerklePairL3M h idx cur acc) := by
  intro idx cur acc
  exact tree_tags (frames_htMerklePairL3M h idx cur acc)

theorem onlyQueries_buildL3LevelsM :
    ∀ rem h cur acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LevelsM rem h cur acc) := by
  intro rem h cur acc
  exact tree_tags (frames_buildL3LevelsM rem h cur acc)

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
    compBlocks h (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) = cap := by
  unfold bgsGuardWithSave
  cases saveE with
  | none => rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_pure, Nat.add_zero]
  | some v =>
    have hv : v ≤ cap := hs v rfl
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_pure, Nat.add_zero]; omega

private theorem compBlocks_bgsRound11LeavesM (h : Hash) (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) {d2 : Nat} (hd2 : d2 ≤ capL 2) :
    ∀ rem acc sv,
      compBlocks h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) = 41 * rem ∧
      (evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv)).1.length =
        acc.length + 2 * rem := by
  intro rem
  induction rem with
  | zero => intro acc sv; simp [bgsRound11LeavesM]
  | succ rem ih =>
    intro acc sv
    have hs0 : ∀ v, (if activeLeaf = some (2 * (2 - (rem + 1))) then some d2 else none) = some v → v ≤ capL 2 := by
      intro v hv
      split at hv
      · exact Option.some.inj hv ▸ hd2
      · cases hv
    have hs1 : ∀ v, (if activeLeaf = some (2 * (2 - (rem + 1)) + 1) then some d2 else none) = some v → v ≤ capL 2 := by
      intro v hv
      split at hv
      · exact Option.some.inj hv ▸ hd2
      · cases hv
    constructor
    · rw [bgsRound11LeavesM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf,
        compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs0,
        compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs1, (ih _ _).1]
      change 1 + (20 + (20 + 41 * rem)) = 41 * (rem + 1); omega
    · rw [bgsRound11LeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
        (ih _ _).2, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsRoundGLLeavesM (h : Hash) (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      compBlocks h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) = rem ∧
      (evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [bgsRoundGLLeavesM]
  | succ rem ih =>
    intro acc
    constructor
    · rw [bgsRoundGLLeavesM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeafGL, (ih _).1]; omega
    · rw [bgsRoundGLLeavesM, evalWithAnswerFn_bind, (ih _).2, List.length_cons]; omega

private theorem compBlocks_bgsEdgeGuardListM (h : Hash) (pos ri owner d cap : Nat)
    (sibPos : Option Nat) {ed : Nat} (hed : ed ≤ cap) :
    ∀ j cur acc sv,
      compBlocks h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) = cur.length * cap ∧
      (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv)).1.length =
        acc.length + cur.length := by
  intro j cur
  induction cur generalizing j with
  | nil => intro acc sv; simp [bgsEdgeGuardListM]
  | cons nd rest ih =>
    intro acc sv
    have hs : ∀ v, (if sibPos = some j then some ed else none) = some v → v ≤ cap := by
      intro v hv; by_cases hc : sibPos = some j <;> simp [hc] at hv; exact hv ▸ hed
    constructor
    · rw [bgsEdgeGuardListM, compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs,
        (ih (j + 1) _ _).1, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · rw [bgsEdgeGuardListM, evalWithAnswerFn_bind, (ih (j + 1) _ _).2, List.length_cons,
        List.length_cons]; omega

private theorem compBlocks_bgsNodeMergeListM (h : Hash) (pos ri owner d : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsNodeMergeListM pos ri owner d p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner d p cur acc)).length = acc.length + cur.length / 2 := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc; simp [bgsNodeMergeListM]
  | singleton x => intro acc; simp [bgsNodeMergeListM]
  | cons_cons l r rest ih =>
    intro acc
    constructor
    · rw [bgsNodeMergeListM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, (ih (p + 1) _).1,
        List.length_cons, List.length_cons]; omega
    · rw [bgsNodeMergeListM, evalWithAnswerFn_bind, (ih (p + 1) _).2,
        List.length_cons, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsClimbOwnerM (h : Hash) (pos ri owner L : Nat)
    (activeLeaf : Option Nat) (digs : List Nat)
    (hdigs : ∀ d < L, digs.getD d 0 ≤ bgsRoundCap ri d) :
    ∀ rem k cur edges, k + rem = L → cur.length = 2 ^ rem →
      compBlocks h (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) =
        ∑ j ∈ Finset.range rem, (2 ^ (rem - j) * bgsRoundCap ri (rem - 1 - j) + 2 ^ (rem - 1 - j)) := by
  intro rem
  induction rem with
  | zero => intro k cur edges _ _; simp [bgsClimbOwnerM]
  | succ rem ih =>
    intro k cur edges hk hlen
    have hd : L - 1 - k = rem := by omega
    have hed : digs.getD (L - 1 - k) 0 ≤ bgsRoundCap ri (L - 1 - k) := hdigs _ (by omega)
    let edgeOut := (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
        (activeLeaf.map fun al => (al / 2 ^ k) ^^^ 1) (digs.getD (L - 1 - k) 0) 0 cur [] none)).1
    have hE := compBlocks_bgsEdgeGuardListM h pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
      (activeLeaf.map fun al => (al / 2 ^ k) ^^^ 1) hed 0 cur [] none
    have hELen : edgeOut.length = 2 ^ (rem + 1) := by
      rw [hE.2, List.length_nil, Nat.zero_add, hlen]
    have hM := compBlocks_bgsNodeMergeListM h pos ri owner (L - 1 - k) 0 edgeOut []
    have hMLen : (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner (L - 1 - k) 0 edgeOut [])).length = 2 ^ rem := by
      rw [hM.2, List.length_nil, Nat.zero_add, hELen, pow_succ]; omega
    rw [bgsClimbOwnerM, compBlocks_bind, hE.1, hlen, compBlocks_bind, hM.1, hELen,
      ih (k + 1) _ _ (by omega) hMLen, hd, Finset.sum_range_succ']
    have hdiv : 2 ^ (rem + 1) / 2 = 2 ^ rem := by rw [pow_succ]; omega
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, hdiv]
    have hsumEq : (∑ x ∈ Finset.range rem, (2 ^ (rem - x) * bgsRoundCap ri (rem - (x + 1)) + 2 ^ (rem - (x + 1)))) =
        ∑ j ∈ Finset.range rem, (2 ^ (rem - j) * bgsRoundCap ri (rem - 1 - j) + 2 ^ (rem - 1 - j)) := by
      apply Finset.sum_congr rfl; intro x _; simp only [Nat.sub_sub, Nat.add_comm]
    rw [hsumEq]
    omega

private def bgsOwnerBlocks (ri : Nat) : Nat :=
  if ri = 11 then 169 else if ri = 0 then 321 else 205

private theorem gd_roundDigits_le' (gd : GoodDigest) (ri : Nat) :
    ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by
  intro d hd
  by_cases h0 : ri = 0
  · subst h0; exact BgsCode.r0Digit_le gd.rk0 ⟨d, hd⟩
  · by_cases h11 : ri = 11
    · subst h11; exact BgsCode.rLDigit_le gd.rk11 ⟨d, by unfold bgsRoundL at hd; simp at hd; omega⟩
    · have hd4 : d < 4 := by unfold bgsRoundL at hd; simp [h11] at hd; exact hd
      unfold GoodDigest.roundDigits bgsRoundCap
      simp only [h0, h11, ↓reduceIte]
      by_cases hr : ri - 1 < 10
      · rw [dif_pos hr]; exact BgsCode.rMDigit_le (gd.rkM ⟨ri - 1, hr⟩) ⟨d, hd4⟩
      · rw [dif_neg hr]; simp

private theorem gd_round11_d2_le' (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 :=
  BgsCode.rLDigit_le gd.rk11 ⟨2, by decide⟩

private theorem compBlocks_bgsBuildOwnerM (h : Hash) (skSeed : BitVec 128) (pos ri owner : Nat)
    (nextRoots : List Node) (activeLeaf : Option Nat) (gd : GoodDigest) (_hri : ri < 12) :
    compBlocks h (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf (gd.roundDigits ri)) =
      bgsOwnerBlocks ri := by
  have hdigs : ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d :=
    gd_roundDigits_le' gd ri
  unfold bgsBuildOwnerM; dsimp only
  by_cases h11 : ri = 11
  · subst h11
    have hd2 : (gd.roundDigits 11).getD 2 0 ≤ capL 2 := gd_round11_d2_le' gd
    have hl := compBlocks_bgsRound11LeavesM h skSeed pos owner activeLeaf hd2 2 [] none
    have hlen : (evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf ((gd.roundDigits 11).getD 2 0) 2 [] none)).1.length = 2 ^ 2 := by
      rw [hl.2]; decide
    simp only [↓reduceIte, bgsRoundL]
    rw [compBlocks_bind, hl.1, compBlocks_bind,
      compBlocks_bgsClimbOwnerM h pos 11 owner 2 activeLeaf _ hdigs 2 0 _ [] (by decide) hlen,
      compBlocks_pure, Nat.add_zero]
    decide
  · have hl := compBlocks_bgsRoundGLLeavesM h pos ri owner nextRoots 16 []
    have hlen : (evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextRoots 16 [])).length = 2 ^ 4 := by
      rw [hl.2]; decide
    have hL4 : bgsRoundL ri = 4 := by simp [bgsRoundL, h11]
    have hdigs4 : ∀ d < 4, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by simpa [hL4] using hdigs
    simp only [h11, ↓reduceIte, bgsRoundL]
    rw [compBlocks_bind, hl.1, compBlocks_bind, compBlocks_pure, Nat.zero_add,
      evalWithAnswerFn_pure, compBlocks_bind,
      compBlocks_bgsClimbOwnerM h pos ri owner 4 activeLeaf _ hdigs4 4 0 _ [] (by decide) hlen,
      compBlocks_pure, Nat.add_zero]
    by_cases h0 : ri = 0
    · subst h0; decide
    · have hcap : ∀ d, bgsRoundCap ri d = capM d := fun d => by simp [bgsRoundCap, h0, h11]
      simp only [hcap, bgsOwnerBlocks, h11, h0, ↓reduceIte]
      decide

private theorem compBlocks_bgsBuildRoundOwnersM (h : Hash) (skSeed : BitVec 128)
    (pos ri nOwners openOwner targetLeaf : Nat) (nextRoots : List Node) (gd : GoodDigest) (hri : ri < 12) :
    ∀ rem roots g eds,
      compBlocks h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots
          (gd.roundDigits ri) rem roots g eds) = rem * bgsOwnerBlocks ri ∧
      (evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots
          (gd.roundDigits ri) rem roots g eds)).1.length = roots.length + rem := by
  intro rem
  induction rem with
  | zero => intro roots g eds; simp [bgsBuildRoundOwnersM]
  | succ rem ih =>
    intro roots g eds
    constructor
    · rw [bgsBuildRoundOwnersM, compBlocks_bind,
        compBlocks_bgsBuildOwnerM h skSeed pos ri _ nextRoots _ gd hri, (ih _ _ _).1,
        Nat.add_mul, Nat.one_mul]; omega
    · rw [bgsBuildRoundOwnersM, evalWithAnswerFn_bind, (ih _ _ _).2, List.length_cons]; omega

private theorem compBlocks_bgsBuildMiddleRoundsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc, rem ≤ 10 →
      compBlocks h (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) = rem * (256 * 205) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro nextRoots edgesAcc hrem
    have hri : rem + 1 < 12 := by omega
    have hcb := (compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat (rem + 1) 256 (gd.owner (rem + 1))
      (gd.leaf (rem + 1)) nextRoots gd hri 256 [] none []).1
    have hob : bgsOwnerBlocks (rem + 1) = 205 := by
      unfold bgsOwnerBlocks; rw [if_neg (by omega), if_neg (by omega)]
    rw [bgsBuildMiddleRoundsM, compBlocks_bind, hcb, hob, ih _ _ (by omega), Nat.add_mul, Nat.one_mul]
    omega

private theorem compBlocks_bgsMerklePairM (h : Hash) (pos k : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsMerklePairM pos k p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsMerklePairM pos k p cur acc)).length = acc.length + cur.length / 2 := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc; simp [bgsMerklePairM]
  | singleton x => intro acc; simp [bgsMerklePairM]
  | cons_cons l r rest ih =>
    intro acc
    constructor
    · rw [bgsMerklePairM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, (ih (p + 1) _).1,
        List.length_cons, List.length_cons]; omega
    · rw [bgsMerklePairM, evalWithAnswerFn_bind, (ih (p + 1) _).2,
        List.length_cons, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsMerkleReduceM (h : Hash) (pos : Nat) :
    ∀ rem k idx cur auth, cur.length = 2 ^ (rem + 1) →
      compBlocks h (bgsMerkleReduceM pos rem k idx cur auth) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro k idx cur auth hlen
    have hp := compBlocks_bgsMerklePairM h pos k 0 cur []
    have hlenNxt : (evalWithAnswerFn h (bgsMerklePairM pos k 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [hp.2, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [bgsMerkleReduceM, compBlocks_bind, hp.1, hlen, ih (k + 1) _ _ _ hlenNxt, pow_succ]
    have hge : 2 ≤ 2 ^ (rem + 1) := by
      have : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    omega

theorem compBlocks_bgsSignFtsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS := by
  unfold bgsSignFtsM
  rw [compBlocks_bind,
    (compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11)
      [] gd (by decide) 256 [] none []).1]
  rcases evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11)
      [] (gd.roundDigits 11) 256 [] none []) with ⟨roots11, _, eds11⟩
  dsimp only
  rw [compBlocks_bind, compBlocks_bgsBuildMiddleRoundsM h skSeed gd 10 roots11 eds11 le_rfl]
  rcases evalWithAnswerFn h (bgsBuildMiddleRoundsM skSeed gd 10 roots11 eds11) with ⟨roots1, _⟩
  dsimp only
  have hr0 := compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
    roots1 gd (by decide) 16 [] none []
  rw [compBlocks_bind, hr0.1]
  have hlen0 : (evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
      roots1 (gd.roundDigits 0) 16 [] none [])).1.length = 2 ^ (3 + 1) := by
    simpa using hr0.2
  rcases hres0 : evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
      roots1 (gd.roundDigits 0) 16 [] none []) with ⟨roots0, _, _⟩
  rw [hres0] at hlen0; dsimp only at hlen0 ⊢
  rw [compBlocks_bind, show BGS_U_LOG - 1 = 3 by decide,
    compBlocks_bgsMerkleReduceM h gd.posNat 3 0 gd.uInit.val roots0 [] hlen0,
    compBlocks_pure, Nat.add_zero]
  decide

/-! ### 3. Exact Block Counts for `htLeafM`, `htSubtreeM`, and `htLeafSkipM` -/

private theorem compBlocks_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat)
    (digs : Option WotsDigits) (sd : Node)
    (hv : ∀ v, digs = some v → wotsNat v ch ≤ htW layer - 1) :
    compBlocks h (htLeafOneChainM layer tree lf ch digs sd) = htW layer - 1 := by
  unfold htLeafOneChainM
  cases digs with
  | none => rw [compBlocks_bind, compBlocks_htChainM, compBlocks_pure, Nat.add_zero]
  | some v =>
    have hle := hv v rfl
    rw [compBlocks_bind, compBlocks_htChainM, compBlocks_bind, compBlocks_htChainM,
      compBlocks_pure, Nat.add_zero]; omega

private theorem compBlocks_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    ∀ rem endsAcc midsAcc,
      compBlocks h (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM, compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt]
    dsimp only
    by_cases hc0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
    by_cases hc1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind,
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc0),
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc1),
        ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind,
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc0),
        compBlocks_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind,
        compBlocks_htLeafOneChainM h layer tree lf _ digs _ (fun v hv' => hv v hv' _ hc1),
        compBlocks_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, compBlocks_bind, compBlocks_pure, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega

theorem compBlocks_htLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → wotsValidX layer v) :
    compBlocks h (htLeafM skSeed layer tree lf digs) = htLeafBlocks layer := by
  have hv' : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1 := by
    intro v hveq c hc
    have hc22 : c < 22 := lt_of_lt_of_le hc (htL_le_22 layer)
    have hlt := (hv v hveq).1.1 ⟨c, hc22⟩
    have hnat : wotsNat v c = (v ⟨c, hc22⟩).val := by simp [wotsNat, hc22]
    rw [hnat]; omega
  unfold htLeafM
  rw [compBlocks_bind, compBlocks_htLeafPairsM h skSeed layer tree lf _ digs hv',
    compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_pure, Nat.add_zero]
  rcases layer with _ | _ | _ | k <;> simp only [htL, htW, htLeafBlocks, WOTS_LEAF_BLOCKS] <;> decide

theorem compBlocks_htLeafSkipM_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat)
    (digs : WotsDigits) (hv : wotsValidX 3 digs) :
    compBlocks h (htLeafSkipM skSeed 3 tree lf digs) = htTreeCost 3 := by
  have hgo : ∀ rem midsAcc, rem ≤ 11 →
      compBlocks h (htLeafSkipPairsM skSeed 3 tree lf 11 digs rem midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := 11 - (rem - j)
          1 + (42 - wotsNat digs (2 * pair)) + (42 - wotsNat digs (2 * pair + 1)) := by
    intro rem
    induction rem with
    | zero => intro _ _; simp [htLeafSkipPairsM]
    | succ rem ih =>
      intro midsAcc hrem
      have hc0 : 2 * (11 - (rem + 1)) < htL 3 := by simp [htL]; omega
      have hc1 : 2 * (11 - (rem + 1)) + 1 < htL 3 := by simp [htL]; omega
      rw [htLeafSkipPairsM, compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt]
      dsimp only
      rw [if_pos hc0, compBlocks_bind, compBlocks_htChainM, compBlocks_bind, compBlocks_pure,
        Nat.zero_add, evalWithAnswerFn_pure, if_pos hc1, compBlocks_bind, compBlocks_htChainM,
        compBlocks_bind, compBlocks_pure, Nat.zero_add, evalWithAnswerFn_pure,
        ih _ (by omega), Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, htW]
      omega
  unfold htLeafSkipM
  rw [show (htL 3 + 1) / 2 = 11 by decide, hgo 11 [] le_rfl]
  have hlt : ∀ c < 22, wotsNat digs c ≤ 42 := fun c hc => by
    have hlt' := hv.1.1 ⟨c, hc⟩
    have hnat : wotsNat digs c = (digs ⟨c, hc⟩).val := by simp [wotsNat, hc]
    rw [hnat]; simp [htW] at hlt'; omega
  have hsplit : (∑ j ∈ Finset.range 11,
      (1 + (42 - wotsNat digs (2 * (11 - (11 - j)))) + (42 - wotsNat digs (2 * (11 - (11 - j)) + 1)))) =
      11 + 22 * 42 - ∑ c ∈ Finset.range 22, wotsNat digs c := by
    have hsum2 : ∑ c ∈ Finset.range 22, wotsNat digs c =
        ∑ j ∈ Finset.range 11, (wotsNat digs (2 * j) + wotsNat digs (2 * j + 1)) := by
      have aux : ∀ n, ∑ c ∈ Finset.range (2 * n), wotsNat digs c =
          ∑ j ∈ Finset.range n, (wotsNat digs (2 * j) + wotsNat digs (2 * j + 1)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih]; omega
      exact aux 11
    rw [hsum2]
    have haux : ∀ n ≤ 11, (∑ j ∈ Finset.range n, (1 + (42 - wotsNat digs (2 * j)) + (42 - wotsNat digs (2 * j + 1)))) +
        (∑ j ∈ Finset.range n, (wotsNat digs (2 * j) + wotsNat digs (2 * j + 1))) = 85 * n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h0 := hlt (2 * n) (by omega)
        have h1 := hlt (2 * n + 1) (by omega)
        have hi := ih (by omega)
        omega
    have hrew : (∑ j ∈ Finset.range 11,
        (1 + (42 - wotsNat digs (2 * (11 - (11 - j)))) + (42 - wotsNat digs (2 * (11 - (11 - j)) + 1)))) =
        ∑ j ∈ Finset.range 11, (1 + (42 - wotsNat digs (2 * j)) + (42 - wotsNat digs (2 * j + 1))) := by
      apply Finset.sum_congr rfl; intro j hj
      have hj11 : j < 11 := Finset.mem_range.mp hj
      rw [show 11 - (11 - j) = j by omega]
    rw [hrew]
    have h11 := haux 11 le_rfl
    omega
  rw [hsplit]
  have hV : ∑ c ∈ Finset.range 22, wotsNat digs c = 418 := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => wotsNat digs c) 22]
    have heq : (∑ i : Fin 22, wotsNat digs i.val) = wotsSum digs := by
      unfold wotsSum
      apply Finset.sum_congr rfl; intro i _
      simp [wotsNat, i.isLt]
    rw [heq]; exact hv.1.2.2
  rw [hV]; decide

private theorem compBlocks_htSubtreeM (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (digs : WotsDigits) (hv : wotsValidX layer digs) (precompSib : Nat) (precompNode : Node) :
    ∀ k base,
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode k base) =
        (∑ i ∈ Finset.range (2 ^ k),
          if base + i = precompSib then 0
          else if base + i < htN layer then htLeafBlocks layer
          else 7) + (2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro base
    rw [htSubtreeM]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.sub_self]
    by_cases h1 : base = precompSib
    · simp [h1]
    · by_cases h2 : base < htN layer
      · by_cases h3 : base = targetLf
        · rw [if_neg h1, if_pos h2, if_pos h3, if_neg h1, if_pos h2, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact compBlocks_htLeafM h skSeed layer tree base (some digs) (fun v hveq => by
            cases Option.some.inj hveq; exact hv)
        · rw [if_neg h1, if_pos h2, if_neg h3, if_neg h1, if_pos h2, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact compBlocks_htLeafM h skSeed layer tree base none (fun _ hc => by cases hc)
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, compBlocks_bind, compBlocks_htPadLeafM, compBlocks_pure, Nat.add_zero]
  | succ k ih =>
    intro base
    rw [htSubtreeM, compBlocks_bind, ih base, compBlocks_bind, ih (base + 2 ^ k),
      compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have hp : ∀ (a b c : Node × List Node × Option (List Node)),
        compBlocks h (if base ≤ targetLf ∧ targetLf < base + 2 * 2 ^ k then
          if targetLf < base + 2 ^ k then pure a else pure b else pure c) = 0 := by
      intro a b c; split_ifs <;> rfl
    rw [hp, Nat.add_zero]
    have hsplit : (∑ i ∈ Finset.range (2 ^ (k + 1)),
        if base + i = precompSib then 0 else if base + i < htN layer then htLeafBlocks layer else 7) =
        (∑ i ∈ Finset.range (2 ^ k),
          if base + i = precompSib then 0 else if base + i < htN layer then htLeafBlocks layer else 7) +
        (∑ i ∈ Finset.range (2 ^ k),
          if base + 2 ^ k + i = precompSib then 0 else if base + 2 ^ k + i < htN layer then htLeafBlocks layer else 7) := by
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Nat.add_assoc]
    rw [hsplit]
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

theorem compBlocks_htSubtreeM_pair (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (hly : layer < 3) (digs : WotsDigits) (hv : wotsValidX layer digs)
    (precompSib : Nat) (hsib : precompSib < htN layer) (precompNode : Node) :
    compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) 0) +
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) (2 ^ (htHeight layer - 1))) =
      htTreeCost layer := by
  rw [compBlocks_htSubtreeM h skSeed layer tree targetLf digs hv precompSib precompNode,
    compBlocks_htSubtreeM h skSeed layer tree targetLf digs hv precompSib precompNode]
  have hsumAll :
      (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
      (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 2 ^ (htHeight layer - 1) + i = precompSib then 0
        else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) =
      (htN layer - 1) * htLeafBlocks layer + (2 ^ htHeight layer - htN layer) * 7 := by
    have hpow : 2 ^ (htHeight layer - 1) + 2 ^ (htHeight layer - 1) = 2 ^ htHeight layer := by
      have hh : 1 ≤ htHeight layer := by
        have : layer = 0 ∨ layer = 1 ∨ layer = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hh]
    have hcombine :
        (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
          if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
        (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
          if 2 ^ (htHeight layer - 1) + i = precompSib then 0
          else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) =
        ∑ i ∈ Finset.range (2 ^ htHeight layer),
          if i = precompSib then 0 else if i < htN layer then htLeafBlocks layer else 7 := by
      rw [← hpow, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Nat.zero_add]
    rw [hcombine]
    have hnLe : htN layer ≤ 2 ^ htHeight layer := htN_le_pow layer
    have hsplitN : ∑ i ∈ Finset.range (2 ^ htHeight layer),
        (if i = precompSib then 0 else if i < htN layer then htLeafBlocks layer else 7) =
        (∑ i ∈ Finset.range (htN layer), if i = precompSib then 0 else htLeafBlocks layer) +
        (∑ _i ∈ Finset.range (2 ^ htHeight layer - htN layer), 7) := by
      conv_lhs => rw [← Nat.add_sub_of_le hnLe, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi
        have hlt : i < htN layer := Finset.mem_range.mp hi
        simp [hlt]
      · apply Finset.sum_congr rfl; intro i _
        have hge : ¬ (htN layer + i < htN layer) := by omega
        have hne : htN layer + i ≠ precompSib := by omega
        simp [hne, hge]
    rw [hsplitN, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsub1 : (∑ i ∈ Finset.range (htN layer), if i = precompSib then 0 else htLeafBlocks layer) +
        htLeafBlocks layer = htN layer * htLeafBlocks layer := by
      have hadd := Finset.add_sum_erase (Finset.range (htN layer))
        (fun i => if i = precompSib then 0 else htLeafBlocks layer) (Finset.mem_range.mpr hsib)
      simp only [↓reduceIte, zero_add] at hadd
      rw [← hadd]
      have hcongr : ∑ i ∈ (Finset.range (htN layer)).erase precompSib,
          (if i = precompSib then 0 else htLeafBlocks layer) =
          ∑ _i ∈ (Finset.range (htN layer)).erase precompSib, htLeafBlocks layer := by
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ precompSib := (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hsib),
        Finset.card_range, smul_eq_mul]
      have hpos : 1 ≤ htN layer := by omega
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    have h1 : (htN layer - 1) * htLeafBlocks layer + htLeafBlocks layer = htN layer * htLeafBlocks layer := by
      have hpos : 1 ≤ htN layer := by omega
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    omega
  have h1 : (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
      (2 ^ (htHeight layer - 1) - 1) +
      ((∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 2 ^ (htHeight layer - 1) + i = precompSib then 0
        else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) +
      (2 ^ (htHeight layer - 1) - 1)) =
      (htN layer - 1) * htLeafBlocks layer + (2 ^ htHeight layer - htN layer) * 7 +
        2 * (2 ^ (htHeight layer - 1) - 1) := by omega
  rw [h1]
  have hcases : layer = 0 ∨ layer = 1 ∨ layer = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-! ### 4. Path Coverage of `H_wots` Queries (`covL` & Injectivity) -/

/-- `q` is one of the layer-`l` `H_wots` search queries on the hypertree path of `pos`. -/
def covL (l pos : Nat) (q : Query) : Prop :=
  ∃ c ch1 ch2, c < 2 ^ 24 ∧ q = wireHWots l (htTree l pos) (htLeaf l pos) c ch1 ch2

theorem queryTag_of_covL {l pos : Nat} {q : Query} (hq : covL l pos q) : queryTag q = TAG_H_WOTS := by
  obtain ⟨c, ch1, ch2, _, rfl⟩ := hq
  exact queryTag_wireHWots _ _ _ _ _ _

theorem htMaxCtr_lt_pow24 (l : Nat) : htMaxCtr l < 2 ^ 24 := by
  rcases l with _ | _ | _ | k <;> simp [htMaxCtr]

theorem htTree_lt {l pos : Nat} (hpos : pos < 2 ^ 38) : htTree l pos < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hpos (by norm_num))

theorem htLeaf_lt {l pos : Nat} (hl : l < D_LAYERS) : htLeaf l pos < 4096 := by
  unfold htLeaf
  have h1 := Nat.mod_lt (pos / 2 ^ htBitOffset l) (by positivity : 0 < 2 ^ htHeight l)
  have h2 : 2 ^ htHeight l ≤ 1024 := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  omega

theorem prefix_eq_tree_leaf (l pos : Nat) :
    pos / 2 ^ htBitOffset l = htTree l pos * 2 ^ htHeight l + htLeaf l pos := by
  unfold htTree htLeaf
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod' _ _).symm

theorem covL_inj {l l' pos pos' : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < D_LAYERS)
    (hpos : pos < 2 ^ 38) (hpos' : pos' < 2 ^ 38) (h1 : covL l pos q) (h2 : covL l' pos' q) :
    l = l' ∧ pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l := by
  obtain ⟨c, a1, a2, hc, rfl⟩ := h1
  obtain ⟨c', b1, b2, hc', heq⟩ := h2
  have h16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
  have h16' : l' < 16 := lt_of_lt_of_le hl' (by unfold D_LAYERS; decide)
  obtain ⟨hll, htt, hlf, -⟩ := wireHWots_inj h16 h16' (htTree_lt hpos) (htTree_lt hpos')
    (htLeaf_lt hl) (htLeaf_lt hl') hc hc' heq
  subst hll
  refine ⟨rfl, ?_⟩
  rw [prefix_eq_tree_leaf, prefix_eq_tree_leaf, htt, hlf]

theorem covL_layer_ne {l l' pos : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < l)
    (hpos : pos < 2 ^ 38) (h1 : covL l pos q) (h2 : covL l' pos q) : False := by
  have := (covL_inj hl (lt_trans hl' hl) hpos hpos h1 h2).1
  omega

theorem prefix_mono {l l' pos pos' : Nat} (hll : l ≤ l') (hl' : l' < D_LAYERS)
    (h : pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l) :
    pos / 2 ^ htBitOffset l' = pos' / 2 ^ htBitOffset l' := by
  have hoff : htBitOffset l ≤ htBitOffset l' := by
    have hcases : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 := by unfold D_LAYERS at hl'; omega
    have hcl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> rcases hcl with rfl | rfl | rfl | rfl <;>
      first | omega | decide
  have hsplit : ∀ n, n / 2 ^ htBitOffset l' = n / 2 ^ htBitOffset l / 2 ^ (htBitOffset l' - htBitOffset l) := by
    intro n
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hoff]
  rw [hsplit pos, hsplit pos', h]

theorem ev_const_pc {α : Type} (m : ProbComp α) (c : ENNReal) :
    expectedValue m (fun _ => c) = c := by
  unfold expectedValue
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, show Pr[⊥ | m] = 0 by simp, tsub_zero, one_mul]


/-- A cache reachable on an ordinary run has a consistent deterministic trace.
Only addresses on that trace can have become occupied. -/
theorem trace_cover {α : Type} (oa : OracleComp HashSpec α) (c : RCache)
    (x : α × RCache) (hx : x ∈ support (roRun oa c)) :
    ∃ h : Hash, (∀ q u, c q = some u → h q = u) ∧ evalWithAnswerFn h oa = x.1 ∧
      ∀ q, c q = none → q ∉ queryTrace h oa → x.2 q = none := by
  classical
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at hx; subst x
    exact ⟨fun q => (c q).getD 0, fun q u hu => by simp [hu], rfl, fun _ hc _ => hc⟩
  | query_bind q k ih =>
    change x ∈ support (roRun (hQuery q >>= k) c) at hx
    rw [roRun_bind, support_bind] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨y, hy, hx'⟩ := hx
    obtain ⟨h, ha, he, hc⟩ := ih y.1 y.2 hx'
    rw [roRun_hQuery] at hy
    have hm := mem_support_ro q c y hy
    have hq : h q = y.1 := by
      apply ha; rcases hm with ⟨h1,h2⟩ | ⟨_,h2⟩
      · rwa [h2]
      · simp [h2, QueryCache.cacheQuery]
    refine ⟨h, ?_, ?_, ?_⟩
    · intro r u hu; apply ha
      rcases hm with ⟨_,h2⟩ | ⟨h0,h2⟩
      · rwa [h2]
      · have hne : r ≠ q := by rintro rfl; rw [h0] at hu; contradiction
        rwa [h2, QueryCache.cacheQuery_of_ne _ _ hne]
    · change evalWithAnswerFn h (k (h q)) = x.1; rwa [hq]
    · intro r hr hn
      change r ∉ q :: queryTrace h (k (h q)) at hn
      rw [hq, List.mem_cons, not_or] at hn
      refine hc r ?_ hn.2
      rcases hm with ⟨_,h2⟩ | ⟨_,h2⟩
      · rwa [h2]
      · rw [h2, QueryCache.cacheQuery_of_ne _ _ hn.1]; exact hr


/-! ### Deferred sampling at one physical tree

The ordinary build contributes one known operand per column. In a paid trial a
column can acquire one further operand even when an earlier column was a cache hit.
The next trial starts with these sets, rather than an independent oracle. -/

abbrev padCol (l u : Nat) (j : Fin (padJoins l)) (a b : Node) : Query :=
  wireH l u (padIndex l (padBase l + j.val) / 2) (padBase l + j.val) a b

abbrev inputCol {l : Nat} (u : Nat) (i : PadInputs l) (j : Fin (padJoins l)) (b : Node) :=
  padCol l u j (i.sibling j) b

private theorem padCol_bounds {l : Nat} (hl : l < 4) (z : Fin (padJoins l)) :
    padIndex l (padBase l + z.val) / 2 < 4096 ∧ padBase l + z.val < 32 := by
  have hH : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hz := z.isLt
  unfold padJoins at hz
  have hpow : 2^(htHeight l - (padBase l + z.val)) ≤ (2:Nat)^10 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold padIndex
  constructor <;> omega

private theorem padCol_site {l u k n : Nat} (hl : l < 4) (hu : u < 2^64)
    (j : Fin (padJoins l)) (hk : k < 32) (hn : n < 4096) {a b v w : Node}
    (he : padCol l u j a v = wireH l u n k b w) :
    padIndex l (padBase l + j.val) / 2 = n ∧ padBase l + j.val = k ∧ v = w := by
  obtain ⟨hi,hj⟩ := padCol_bounds hl j
  have h := wireCircuit_inj (k1 := KIND_H_HT) (k2 := KIND_H_HT) (s1 := 0) (s2 := 0)
    (b1 := 1) (b2 := 1) (ns1 := [a,v]) (ns2 := [b,w])
    (by decide) (by decide) (by omega : l < 16) (by omega : l < 16) hu hu hi hn hj hk
    (by decide) (by decide) rfl (by change 2 ≤ 24; decide) (by change 6 ≤ 8; decide) he
  obtain ⟨_,_,_,_,hi',hj',_,hp⟩ := h
  exact ⟨hi',hj',(List.cons.inj (List.cons.inj hp).2).1⟩

private theorem col_inj {l u : Nat} (hl : l < 4) (hu : u < 2^64)
    {j k : Fin (padJoins l)} {a b v w : Node}
    (he : padCol l u j a v = padCol l u k b w) : j = k ∧ v = w := by
  have bounds := padCol_bounds hl k
  obtain ⟨_,hj,hv⟩ := padCol_site hl hu j bounds.2 bounds.1 he
  exact ⟨Fin.ext (by omega),hv⟩

private abbrev tweaked {l : Nat} (i : PadInputs l) (t : Nat) : Node :=
  i.basePath ⟨0, Nat.zero_lt_succ _⟩ ^^^ BitVec.ofNat 129 t

private theorem tweak_inj {l : Nat} (i : PadInputs l) {s t : Nat}
    (hs : s < PAD_TRIALS) (ht : t < PAD_TRIALS) (e : tweaked i s = tweaked i t) : s = t := by
  have eq : BitVec.ofNat 129 s = BitVec.ofNat 129 t := by
    simpa [tweaked, ← BitVec.xor_assoc] using congrArg (fun x : Node =>
      i.basePath ⟨0, Nat.zero_lt_succ _⟩ ^^^ x) e
  have hn := congrArg BitVec.toNat eq
  have hR : PAD_TRIALS ≤ 2^129 := by decide
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hs.trans_le hR),
    Nat.mod_eq_of_lt (ht.trans_le hR)] using hn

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
    (x : α × RCache) (hx : x ∈ support (roRun p c)) : ScanClean u (inputs x.1) 1 x.2 := by
  classical
  obtain ⟨h,_,he,hc⟩ := trace_cover p c x hx
  have H := ht h
  dsimp only at H
  rw [he] at H
  constructor
  · intro j hj s hs hR
    apply hc _ (hf ..); intro hm
    have e := H j _ hm
    have ej : j.castSucc = ⟨0,Nat.zero_lt_succ _⟩ := Fin.ext hj
    rw [ej] at e
    have := tweak_inj (inputs x.1) (s := s) (t := 0) hR (by decide : 0 < PAD_TRIALS)
      (by simpa [tweaked] using e)
    omega
  · intro j
    exact ⟨{(inputs x.1).basePath j.castSucc}, by simp, fun b hb => hc _ (hf ..)
      (fun hm => hb (Finset.mem_singleton.mpr (H j b hm)))⟩

private abbrev prefixAt {l : Nat} (u : Nat) (i : PadInputs l) (t : Nat)
    (n : Nat) (hn : n ≤ padJoins l) := padPrefixM l u i t n hn

private theorem prefix_cost {l u t : Nat} {i : PadInputs l} (h : Hash) :
    ∀ n hn, compBlocks h (prefixAt u i t n hn) = n := by
  intro n; induction n with
  | zero => intro _; exact compBlocks_pure ..
  | succ n ih =>
    intro hn
    rw [prefixAt, padPrefixM, compBlocks_bind, ih, compBlocks_bind, compBlocks_hQuery,
        blocks_wireH, compBlocks_pure]

/-- An address visited in a prefix identifies the column and that column's
    unique operand on this particular execution. -/
private theorem prefix_mem {l u t : Nat} {i : PadInputs l} (hl : l < 4) (hu : u < 2^64)
    (h : Hash) (j : Fin (padJoins l)) (b : Node) :
    ∀ n hn, inputCol u i j b ∈ fixedQueries h (prefixAt u i t n hn) →
      j.val < n ∧ b = (evalWithAnswerFn h (prefixAt u i t j.val j.isLt.le)) (Fin.last j.val) := by
  intro n; induction n with
  | zero => intro _ hm; rw [prefixAt, padPrefixM, fixedQueries, queryTrace_pure] at hm; contradiction
  | succ n ih =>
    intro hn hm
    rw [prefixAt, padPrefixM, fixedQueries, queryTrace_bind, queryTrace_bind, queryTrace_hQuery,
      queryTrace_pure, List.append_nil, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | he
    · obtain ⟨hj,hb⟩ := ih _ hm; exact ⟨by omega,hb⟩
    · obtain ⟨hj,hb⟩ := col_inj hl hu (j := j) (k := ⟨n,hn⟩) he
      subst j; exact ⟨Nat.lt_succ_self n,hb⟩

private theorem clean_next {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c)
    (x) (hx : x ∈ support (roRun (prefixAt u i t (padJoins l) le_rfl) c)) :
    ScanClean u i (t+1) x.2 := by
  classical
  obtain ⟨h,_,_,hc⟩ := trace_cover _ _ _ hx
  constructor
  · intro j hj s hs hR
    apply hc _ (hi.first j hj s (by omega) hR)
    intro hm
    have e := (prefix_mem hl hu h j _ _ _ hm).2
    obtain ⟨j,hj'⟩ := j; dsimp only at hj; subst j
    change tweaked i s = tweaked i t at e
    have := tweak_inj i hR ht e; omega
  · intro j
    obtain ⟨S,hs,hS⟩ := hi.column j
    let v := (evalWithAnswerFn h (prefixAt u i t j.val j.isLt.le)) (Fin.last j.val)
    refine ⟨insert v S,(Finset.card_insert_le ..).trans (Nat.add_le_add_right hs 1),?_⟩
    intro b hb
    rw [Finset.mem_insert, not_or] at hb
    exact hc _ (hS b hb.2) fun hm => hb.1 (prefix_mem hl hu h j b _ _ hm).2

private theorem nat_ratio (a b : Nat) (hb : 0 < b) :
    (a : ENNReal) / (b : ENNReal) = ENNReal.ofReal ((a : ℝ) / (b : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The integer fibre count gives a strictly better maximum than the convenient
    atom used in the SPEC geometric bound (2^64 has remainder 120 modulo 136). -/
theorem merkle_fibre_bound_lt_padAtom :
    ((256 * ((2^64 / 136 + 1) * 2^64) : Nat) : ℝ) / ((2^256 : Nat) : ℝ) < padAtom := by
  norm_num [padAtom, MERKLE_RADIX, HI_A, LO_A]

/-- Uniform raw answers with an assigned Merkle label inject into the three
unused fields: eight bits, the upper-digit quotient by 136, and 64 bits. -/
private theorem pad_point (p : Node) :
    Pr[fun u : BitVec 256 => merkleNodeOf u = p | ($ᵗ BitVec 256 : ProbComp _)] ≤
      ENNReal.ofReal padAtom := by
  classical
  let code (u : {x : BitVec 256 // merkleNodeOf x = p}) :
      Fin 256 × Fin (2^64 / 136 + 1) × Fin (2^64) :=
    (⟨u.1.toNat / 2^120 % 256, Nat.mod_lt _ (by decide)⟩,
     ⟨u.1.toNat / 2^128 % 2^64 / 136, by omega⟩,
     ⟨u.1.toNat / 2^192, by have := u.1.isLt; omega⟩)
  have hin : Function.Injective code := by
    intro x y h; apply Subtype.ext; apply BitVec.toNat_injective
    have he0 := congrArg (fun v : Fin 256 × Fin (2^64/136+1) × Fin (2^64) => v.1.val) h
    have he1 := congrArg (fun v : Fin 256 × Fin (2^64/136+1) × Fin (2^64) => v.2.1.val) h
    have he2 := congrArg (fun v : Fin 256 × Fin (2^64/136+1) × Fin (2^64) => v.2.2.val) h
    dsimp only [code] at he0 he1 he2
    have hm := congrArg BitVec.toNat (x.2.trans y.2.symm)
    simp [merkleNodeOf_toNat, BitVec.extractLsb', Nat.shiftRight_eq_div_pow, HI_A] at hm
    -- Join the div/mod pieces of the raw answer in the same order as the injection.
    have pieces (n : Nat) :
        n = n % 2^120 + 2^120 * (n / 2^120 % 256 +
          256 * (n / 2^128 % 2^64 + 2^64 * (n / 2^192))) := by
      have h0 := Nat.mod_add_div n (2^120)
      have h1 := Nat.mod_add_div (n / 2^120) 256
      have h2 := Nat.mod_add_div (n / 2^128) (2^64)
      rw [Nat.div_div_eq_div_mul] at h1 h2
      omega
    have hpx := pieces x.1.toNat
    have hpy := pieces y.1.toNat
    have hmx := Nat.mod_add_div (x.1.toNat / 2^128 % 2^64) 136
    have hmy := Nat.mod_add_div (y.1.toNat / 2^128 % 2^64) 136
    omega
  have hc := Fintype.card_le_of_injective code hin
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  rw [probEvent_uniformSample, ← Fintype.card_subtype, Fintype.card_bitVec]
  calc _ ≤ ((256*((2^64/136+1)*2^64) : Nat) : ENNReal) / ((2^256 : Nat) : ENNReal) :=
              ENNReal.div_le_div_right (by exact_mod_cast hc) _
       _ ≤ _ := by
              rw [nat_ratio _ _ (by decide)]
              exact ENNReal.ofReal_le_ofReal merkle_fibre_bound_lt_padAtom.le

private theorem pad_seen (seen : Finset Node) :
    Pr[fun u : BitVec 256 => merkleNodeOf u ∈ seen | ($ᵗ BitVec 256 : ProbComp _)] ≤
      (seen.card : ENNReal) * ENNReal.ofReal padAtom := by
  classical
  induction seen using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    simp only [Finset.mem_insert, Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact (probEvent_or_le _ _ _).trans ((add_le_add (pad_point p) ih).trans_eq (add_comm _ _))


private theorem V_bind_fixed {α β : Type} (z : ENNReal) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) (c : RCache) (n : Nat) (hn : ∀ h, compBlocks h p = n) :
    V z (p >>= k) c = z^n * expectedValue (roRun p c) (fun x => V z (k x.1) x.2) := by
  rw [V_bind_eq]
  have hmap : roRun p c = (fun x => (x.1.1, x.2)) <$> roRun (countBlocks p) c := by
    conv_lhs => rw [← fst_countWith Query.blocks p]
    exact roRun_map ..
  rw [hmap, ev_map, ← ev_const_mul]
  apply expectedValue_congr_of_support; intro x hx
  obtain ⟨h, _, he⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
    (countBlocks p) c x.1).mpr ⟨x.2,hx⟩
  rw [← he, evalWithAnswerFn_countBlocks, hn]



private noncomputable def lowFrac (m : Nat) : ℝ := ((2^120 / m : Nat) : ℝ) / 2^120
private noncomputable def aliasStep : ℝ := ((PAD_TRIALS+1 : Nat) : ℝ) * padAtom

private theorem alias_nn : 0 ≤ aliasStep := by unfold aliasStep padAtom; positivity
private theorem ofReal_aliasStep : ENNReal.ofReal aliasStep =
    ((PAD_TRIALS+1 : Nat) : ENNReal) * ENNReal.ofReal padAtom := by
  unfold aliasStep
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg (PAD_TRIALS+1)), ENNReal.ofReal_natCast]

private theorem low_bounds {m : Nat} (hm : m = 161 ∨ m = 256) :
    0 ≤ lowFrac m ∧ lowFrac m ≤ 1 := by rcases hm with rfl | rfl <;> norm_num [lowFrac]

private def residueShift (v : Nat) := v / 256 % 2^64 % HI_A * 2^120
private def residueOffset (m w v : Nat) := (w % m + m - residueShift v % m) % m
private abbrev ResidueIndex (m : Nat) := Fin (2^136) × Fin (2^120 / m)

private def residueWord (m w : Nat) (x : ResidueIndex m) : BitVec 256 :=
  BitVec.ofNat 256 (2^120 * x.1.val + (m * x.2.val + residueOffset m w x.1.val))

private theorem packed_lt {b q r n : Nat} (hq : q < n) (hr : r < b) : b*q + r < b*n :=
  calc b*q + r < b*q + b := Nat.add_lt_add_left hr _
       _ = b*(q+1) := (Nat.mul_succ b q).symm
       _ ≤ b*n := Nat.mul_le_mul_left b hq

private theorem residueWord_fields {m : Nat} (hm : 0 < m) (w : Nat) (x : ResidueIndex m) :
    (residueWord m w x).toNat / 2^120 = x.1.val ∧
    (residueWord m w x).toNat % 2^120 = m * x.2.val + residueOffset m w x.1.val := by
  have hoff : residueOffset m w x.1.val < m := Nat.mod_lt _ hm
  have hlo : m * x.2.val + residueOffset m w x.1.val < 2^120 :=
    (packed_lt x.2.isLt hoff).trans_le (Nat.mul_div_le _ _)
  have hraw : 2^120 * x.1.val + (m * x.2.val + residueOffset m w x.1.val) < 2^256 :=
    (packed_lt x.1.isLt hlo).trans_eq (pow_add (2 : Nat) 120 136).symm
  rw [residueWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw]
  constructor
  · rw [Nat.mul_add_div (by positivity : 0 < (2 : Nat)^120), Nat.div_eq_of_lt hlo, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]

attribute [local irreducible] residueWord

private theorem div128_from_div120 (v : Nat) : v / 2^128 = v / 2^120 / 256 := by
  have h : (2 : Nat)^128 = 2^120 * 256 := pow_add (2 : Nat) 120 8
  exact (congrArg (fun d : Nat => v / d) h).trans (Nat.div_div_eq_div_mul ..).symm

private theorem offset_hits {m : Nat} (hm : 0 < m) (w s k : Nat) :
    (m*k + (w % m + m - s % m) % m + s) % m = w % m := by
  let d := w % m + m - s % m
  have hs : s % m < m := Nat.mod_lt _ hm
  have cancel : d + s % m = w % m + m := Nat.sub_add_cancel (by omega)
  calc (m*k + d % m + s) % m = (d % m + s) % m := by rw [Nat.add_assoc, Nat.mul_add_mod]
       _ = (d + s % m) % m := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
       _ = (w % m + m) % m := congrArg (fun a : Nat => a % m) cancel
       _ = w % m := by rw [Nat.add_mod_right, Nat.mod_mod]

-- Extract fields from a variable word. At the packed word below the kernel
-- only has to check an application of this result, never a shift or division.
private theorem merkleValue_fields (a : BitVec 256) :
    (merkleNodeOf a).toNat = a.toNat % 2^120 + residueShift (a.toNat / 2^120) := by
  have low : (a.extractLsb' 0 120).toNat = a.toNat % 2^120 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have high : (a.extractLsb' 128 64).toNat = (a.toNat / 2^120 / 256) % 2^64 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, div128_from_div120]
  exact (merkleNodeOf_toNat a).trans
    (congrArg₂ (fun lo hi : Nat => lo + hi % HI_A * 2^120) low high)

private theorem residue_hits_of_fields {m : Nat} (hm : 0 < m) (w v k : Nat) (a : BitVec 256)
    (fields : a.toNat / 2^120 = v ∧ a.toNat % 2^120 = m*k + residueOffset m w v) :
    (merkleNodeOf a).toNat % m = w % m := by
  have value : (merkleNodeOf a).toNat = m*k + residueOffset m w v + residueShift v :=
    (merkleValue_fields a).trans
      (congrArg₂ (fun lo hi : Nat => lo + residueShift hi) fields.2 fields.1)
  calc (merkleNodeOf a).toNat % m = (m*k + residueOffset m w v + residueShift v) % m :=
         congrArg (fun n : Nat => n % m) value
       _ = w % m := offset_hits hm w (residueShift v) k

private theorem residueWord_hits {m : Nat} (hm : 0 < m)
    (w : Nat) (x : ResidueIndex m) : (merkleNodeOf (residueWord m w x)).toNat % m = w % m :=
  residue_hits_of_fields hm w x.1.val x.2.val (residueWord m w x) (residueWord_fields hm w x)

private theorem residueWord_injective {m : Nat} (hm : 0 < m) (w : Nat) :
    Function.Injective (residueWord m w) := by
  intro x y e
  obtain ⟨xhi,xlo⟩ := residueWord_fields hm w x
  obtain ⟨yhi,ylo⟩ := residueWord_fields hm w y
  have hv := xhi.symm.trans ((congrArg (fun a : BitVec 256 => a.toNat / 2^120) e).trans yhi)
  have hk := xlo.symm.trans ((congrArg (fun a : BitVec 256 => a.toNat % 2^120) e).trans ylo)
  rw [hv] at hk
  exact Prod.ext (Fin.ext hv) (Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hk)))

-- The dimensions and predicate are variables here: no reduction of the finite
-- enumeration of words or of the product of index sets is needed.
private theorem uniform_mass_of_pairs {n A B : Nat} (P : BitVec n → Prop) [DecidablePred P]
    (f : Fin A × Fin B → {a : BitVec n // P a}) (hf : Function.Injective f) :
    ((A*B : Nat) : ENNReal) / ((2^n : Nat) : ENNReal) ≤
      Pr[P | ($ᵗ BitVec n : ProbComp (BitVec n))] := by
  have h : A*B ≤ Fintype.card {a : BitVec n // P a} := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  rw [probEvent_uniformSample, ← Fintype.card_subtype (p := P), card_bitVec_any]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr h) _

private theorem residue_ratio (k : Nat) : ENNReal.ofReal ((k : ℝ) / 2^120) =
    ((2^136*k : Nat) : ENNReal) / ((2^256 : Nat) : ENNReal) := by
  have h := nat_ratio k (2^120) (by positivity)
  have hlow : ((2^120 : Nat) : ℝ) = (2 : ℝ)^120 := by simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hlow] at h
  have hsize : (2 : Nat)^256 = 2^136 * 2^120 := pow_add _ 136 120
  have h0 : ((2^136 : Nat) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  calc _ = (k : ENNReal) / ((2^120 : Nat) : ENNReal) := h.symm
       _ = _ := by
         simp only [hsize, Nat.cast_mul]
         exact (ENNReal.mul_div_mul_left _ _ h0 (ENNReal.natCast_ne_top _)).symm

/-- Within each upper 136-bit word, choose the first appropriate residue in
    each complete block of m low words. No uniformity claim about the high digit. -/
private theorem residue_mass {m : Nat} (hm : m = 161 ∨ m = 256) (w : Nat) :
    ENNReal.ofReal (lowFrac m) ≤
      Pr[fun a : BitVec 256 => (merkleNodeOf a).toNat % m = w % m | ($ᵗ BitVec 256 : ProbComp _)] := by
  have hm0 : 0 < m := by rcases hm with rfl | rfl <;> decide
  let P (a : BitVec 256) := (merkleNodeOf a).toNat % m = w % m
  let code (x : ResidueIndex m) : {a : BitVec 256 // P a} :=
    ⟨residueWord m w x, residueWord_hits hm0 w x⟩
  have inj : Function.Injective code := fun _ _ he =>
    residueWord_injective hm0 w (congrArg Subtype.val he)
  exact (residue_ratio (2^120 / m)).le.trans
    (uniform_mass_of_pairs (A := 2^136) (B := 2^120 / m) P code inj)

private noncomputable def stale (q : Query) (c : RCache) : ENNReal := if c q = none then 0 else 1

private theorem stale_fresh {q : Query} {c : RCache} (hf : c q = none) : stale q c = 0 := if_pos hf
private theorem stale_cached {q : Query} {c : RCache} (hf : c q ≠ none) : stale q c = 1 := if_neg hf

private theorem stale_le_one (q : Query) (c : RCache) : stale q c ≤ 1 := by
  by_cases hf : c q = none
  · exact (stale_fresh hf).le.trans zero_le_one
  · exact (stale_cached hf).le

private noncomputable def endEV {l : Nat} (u : Nat) (i : PadInputs l) (t n : Nat)
    (hn : n ≤ padJoins l) (c : RCache) (f : Node → RCache → ENNReal) :=
  expectedValue (roRun (prefixAt u i t n hn) c) fun x => f (x.1 (Fin.last n)) x.2

private theorem endEV_step {l u t n : Nat} (i : PadInputs l) (hn : n+1 ≤ padJoins l)
    (c : RCache) (f : Node → RCache → ENNReal) :
    endEV u i t (n+1) hn c f =
      endEV u i t n (by omega) c fun b k =>
        expectedValue ((HashSpec.randomOracle (inputCol u i ⟨n,hn⟩ b)).run k)
          fun y => f (merkleNodeOf y.1) y.2 := by
  simp only [endEV, prefixAt, padPrefixM, roRun_bind, ev_bind, roRun_hQuery, roRun_pure,
    ev_pure, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private theorem endEV_future {l u t n : Nat} {i : PadInputs l} {hn : n ≤ padJoins l}
    (hl : l < 4) (hu : u < 2^64) {j : Fin (padJoins l)} (hj : n ≤ j.val) (b : Node)
    {c : RCache} (hc : c (inputCol u i j b) = none) {x}
    (hx : x ∈ support (roRun (prefixAt u i t n hn) c)) : x.2 (inputCol u i j b) = none := by
  obtain ⟨h,_,_,hkeep⟩ := trace_cover _ _ _ hx
  exact hkeep _ hc fun hm => (Nat.not_lt.mpr hj) (prefix_mem hl hu h j b n hn hm).1

/-- At depth j the chance of an already occupied operand is at most jδ.
    A cached previous column is allowed to lose with probability one. -/
private theorem stale_le {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c) :
    ∀ j (hj : j < padJoins l), endEV u i t j hj.le c (fun b k => stale (inputCol u i ⟨j,hj⟩ b) k) ≤
      ENNReal.ofReal ((j : ℝ)*aliasStep) := by
  intro j; induction j with
  | zero =>
    intro hj
    simp only [endEV, prefixAt, padPrefixM, roRun_pure, ev_pure, stale,
      hi.first ⟨0,hj⟩ rfl t le_rfl ht, if_pos, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, le_refl]
  | succ n ih =>
    intro hj
    let j : Fin (padJoins l) := ⟨n+1,hj⟩
    let j0 : Fin (padJoins l) := ⟨n,by omega⟩
    obtain ⟨S,hS,hfree⟩ := hi.column j
    rw [endEV_step]
    calc _ ≤ endEV u i t n j0.isLt.le c (fun b k => stale (inputCol u i j0 b) k + ENNReal.ofReal aliasStep) := by
            unfold endEV; apply expectedValue_mono_of_support; intro x hx
            let b := x.1 (Fin.last n)
            let q := inputCol u i j0 b
            change expectedValue ((HashSpec.randomOracle q).run x.2)
                (fun y => stale (inputCol u i j (merkleNodeOf y.1)) y.2) ≤
              stale q x.2 + ENNReal.ofReal aliasStep
            by_cases hf : x.2 q = none
            · rw [expectedValue_ro_fresh q x.2 hf, stale_fresh hf, zero_add]
              calc _ ≤ expectedValue ($ᵗ BitVec 256 : ProbComp _) (fun a => if merkleNodeOf a ∈ S then 1 else 0) := by
                      apply expectedValue_mono; intro a
                      change stale (inputCol u i j (merkleNodeOf a)) (x.2.cacheQuery q a) ≤
                        (if merkleNodeOf a ∈ S then 1 else 0)
                      by_cases hs : merkleNodeOf a ∈ S
                      · rw [if_pos hs]; exact stale_le_one _ _
                      · have hne : inputCol u i j (merkleNodeOf a) ≠ q := by
                          intro he
                          have hidx := congrArg Fin.val (col_inj hl hu (j := j) (k := j0) he).1
                          change n+1 = n at hidx
                          omega
                        have hkeep := endEV_future (j := j) hl hu (Nat.le_succ n)
                          (merkleNodeOf a) (hfree _ hs) hx
                        have hnew : (x.2.cacheQuery q a) (inputCol u i j (merkleNodeOf a)) = none :=
                          (QueryCache.cacheQuery_of_ne _ _ hne).trans hkeep
                        rw [if_neg hs]
                        exact (stale_fresh hnew).le
                   _ ≤ _ := by
                      have hcard : S.card ≤ PAD_TRIALS+1 := by omega
                      rw [expectedValue_ite_one, ofReal_aliasStep]
                      exact (pad_seen S).trans (mul_le_mul' (Nat.cast_le.mpr hcard) le_rfl)
            · rw [stale_cached hf]
              refine (show _ ≤ (1 : ENNReal) from expectedValue_le_of_support ?_).trans le_self_add
              intro y _; exact stale_le_one _ _
         _ ≤ _ := by
            unfold endEV; rw [expectedValue_add, ev_const_pc]
            have H := ih j0.isLt
            exact (add_le_add H le_rfl).trans_eq (by
              rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) alias_nn) alias_nn, Nat.cast_succ, add_mul, one_mul])

private theorem last_miss {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c)
    {n : Nat} (hn : n+1 ≤ padJoins l) {m : Nat} (hm : m = 161 ∨ m = 256) (w : Nat) :
    endEV u i t (n+1) hn c (fun b _ => if b.toNat % m ≠ w % m then 1 else 0) ≤
      ENNReal.ofReal (1 - (1 - (n:ℝ)*aliasStep)*lowFrac m) := by
  classical
  let j : Fin (padJoins l) := ⟨n,hn⟩
  have hr := low_bounds hm
  have hs : 0 ≤ 1-lowFrac m := sub_nonneg.mpr hr.2
  have addone : ENNReal.ofReal (1-lowFrac m) + ENNReal.ofReal (lowFrac m) = 1 := by
    rw [← ENNReal.ofReal_add hs hr.1, sub_add_cancel, ENNReal.ofReal_one]
  rw [endEV_step]
  calc _ ≤ endEV u i t n (by omega) c (fun b k => ENNReal.ofReal (1-lowFrac m) +
              stale (inputCol u i j b) k * ENNReal.ofReal (lowFrac m)) := by
          unfold endEV; apply expectedValue_mono; intro x
          let q := inputCol u i j (x.1 (Fin.last n))
          change expectedValue ((HashSpec.randomOracle q).run x.2)
              (fun y => if (merkleNodeOf y.1).toNat % m ≠ w % m then 1 else 0) ≤
            ENNReal.ofReal (1-lowFrac m) + stale q x.2 * ENNReal.ofReal (lowFrac m)
          by_cases hf : x.2 q = none
          · rw [expectedValue_ro_fresh q x.2 hf, stale_fresh hf, zero_mul, add_zero]
            change expectedValue ($ᵗ BitVec 256 : ProbComp _) (fun a =>
              if ¬ (merkleNodeOf a).toNat % m = w % m then 1 else 0) ≤ _
            rw [expectedValue_ite_one, probEvent_not_uniform (fun a => (merkleNodeOf a).toNat % m = w % m)]
            apply tsub_le_iff_right.mpr
            exact addone.ge.trans (add_le_add le_rfl (residue_mass hm w))
          · rw [stale_cached hf, one_mul, addone]
            apply expectedValue_le_of_support; intro y _
            change (if (merkleNodeOf y.1).toNat % m ≠ w % m then (1 : ENNReal) else 0) ≤ 1
            split <;> first | exact le_rfl | exact zero_le_one
       _ ≤ _ := by
          unfold endEV
          rw [expectedValue_add, ev_const_pc, expectedValue_mul_const]
          refine (add_le_add le_rfl (mul_le_mul' (stale_le hl hu ht hi n hn) le_rfl)).trans_eq ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) alias_nn),
              ← ENNReal.ofReal_add hs (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) alias_nn) hr.1)]
          congr 1; ring


noncomputable def exhaustion {α : Type} : PadResult α → ENNReal
  | .exhausted => 1
  | .found _ => 0

private theorem padHit_succ (j m : Nat) :
    padHit (j+1) m = (1 - (j : ℝ)*aliasStep)*lowFrac m := by
  have hpred : j+1-1 = j := by omega
  simp only [padHit, hpred, aliasStep, lowFrac, LO_A, mul_assoc]

private theorem trial_miss {l u t : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (ht : t < PAD_TRIALS) (hi : ScanClean u i t c)
    (hd : 0 < padJoins l) (hm : padMod l = 161 ∨ padMod l = 256) :
    expectedValue (roRun (prefixAt u i t (padJoins l) le_rfl) c)
      (fun x => if ¬ padAgrees l i x.1 = true then 1 else 0) ≤
      ENNReal.ofReal (1 - padHit (padJoins l) (padMod l)) := by
  have aux (n : Nat) (hn : n ≤ padJoins l) (hp : 0 < n) :
      endEV u i t n hn c (fun b _ => if b.toNat % padMod l ≠ i.left.toNat % padMod l then 1 else 0)
        ≤ ENNReal.ofReal (1 - padHit n (padMod l)) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact (last_miss hl hu ht hi hn hm i.left.toNat).trans_eq
      (congrArg (fun a : ℝ => ENNReal.ofReal (1-a)) (padHit_succ j (padMod l)).symm)
  simpa only [endEV, padAgrees, beq_iff_eq] using aux (padJoins l) le_rfl hd

private theorem scan_branch_bounds {α : Type} (b : Bool) (hit : α)
    (rest : OracleComp HashSpec (PadResult α)) (c : RCache) (z F : ENNReal) (G : ℝ)
    (hsum : 1 + ENNReal.ofReal (G-1) = ENNReal.ofReal G)
    (hrest : V z rest c ≤ ENNReal.ofReal G ∧
      expectedValue (roRun rest c) (fun y => exhaustion y.1) ≤ F) :
    let cont : OracleComp HashSpec (PadResult α) := if b then pure (.found hit) else rest
    let miss : ENNReal := if ¬ b = true then 1 else 0
    V z cont c ≤ 1 + miss * ENNReal.ofReal (G-1) ∧
      expectedValue (roRun cont c) (fun y => exhaustion y.1) ≤ miss * F := by
  dsimp only
  by_cases e : b = true
  · have he : ¬ (¬ b = true) := fun h => h e
    simpa only [if_pos e, if_neg he, V_pure, roRun_pure, ev_pure, exhaustion, zero_mul, add_zero]
      using (And.intro (le_refl (1 : ENNReal)) (le_refl (0 : ENNReal)))
  · simpa only [if_neg e, if_pos e, one_mul, hsum] using hrest

theorem scan_bounds {l u : Nat} (i : PadInputs l) (hl : l < 4) (hu : u < 2^64)
    (hd : 0 < padJoins l) (hm : padMod l = 161 ∨ padMod l = 256)
    (z : ENNReal) (G : ℝ) (hg : 1 ≤ G)
    (hp : padHit (padJoins l) (padMod l) ≤ 1)
    (hstep : z^padJoins l * ENNReal.ofReal (1+(1-padHit (padJoins l) (padMod l))*(G-1)) ≤ ENNReal.ofReal G) :
    ∀ n t, t+n ≤ PAD_TRIALS → ∀ c, ScanClean u i t c →
      V z (padNonzeroM l u i n t) c ≤ ENNReal.ofReal G ∧
      expectedValue (roRun (padNonzeroM l u i n t) c) (fun x => exhaustion x.1) ≤
        ENNReal.ofReal (1-padHit (padJoins l) (padMod l))^n := by
  classical
  let p := padHit (padJoins l) (padMod l)
  have h1G : 1 ≤ ENNReal.ofReal G := by simpa using ENNReal.ofReal_le_ofReal hg
  have sumG : 1 + ENNReal.ofReal (G-1) = ENNReal.ofReal G := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hg)]
    congr 1; ring
  intro n; induction n with
  | zero =>
    intro t _ c _
    rw [padNonzeroM_zero_eq, V_pure, roRun_pure, ev_pure, pow_zero]
    exact ⟨h1G,le_rfl⟩
  | succ n ih =>
    intro t hbound c hclean
    let tr := prefixAt u i t (padJoins l) le_rfl
    have ht : t < PAD_TRIALS := by omega
    have branches (x) (hx : x ∈ support (roRun tr c)) :=
      scan_branch_bounds (padAgrees l i x.1) (⟨t,x.1⟩ : PadSpine l)
        (padNonzeroM l u i n (t+1)) x.2 z (ENNReal.ofReal (1-p)^n) G sumG
        (ih (t+1) (by omega) x.2 (clean_next hl hu ht hclean x hx))
    have miss := trial_miss hl hu ht hclean hd hm
    rw [padNonzeroM_succ_eq]
    constructor
    · rw [V_bind_fixed z tr _ c _ (fun h => prefix_cost h _ _)]
      refine (mul_le_mul' le_rfl ?_).trans hstep
      calc _ ≤ expectedValue (roRun tr c) (fun x =>
                1 + (if ¬ padAgrees l i x.1 = true then 1 else 0) * ENNReal.ofReal (G-1)) := by
                exact expectedValue_mono_of_support fun x hx => (branches x hx).1
           _ ≤ 1 + ENNReal.ofReal (1-p)*ENNReal.ofReal (G-1) := by
                rw [expectedValue_add, ev_const_pc, expectedValue_mul_const]
                exact add_le_add le_rfl (mul_le_mul' miss le_rfl)
           _ = _ := by rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp), ← ENNReal.ofReal_one,
                        ← ENNReal.ofReal_add zero_le_one (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hg))]
    · rw [roRun_bind, ev_bind]
      calc _ ≤ expectedValue (roRun tr c) (fun x =>
                 (if ¬ padAgrees l i x.1 = true then 1 else 0) * ENNReal.ofReal (1-p)^n) := by
                exact expectedValue_mono_of_support fun x hx => (branches x hx).2
           _ ≤ _ := by rw [expectedValue_mul_const, pow_succ']; exact mul_le_mul' miss le_rfl

private theorem pad_fuel_fits : 1 + (PAD_TRIALS-1) ≤ PAD_TRIALS := by
  have h : 1 ≤ PAD_TRIALS := by change 1 ≤ 32768; omega
  exact ((Nat.add_comm 1 _).trans (Nat.sub_add_cancel h)).le

theorem search_bounds {l u : Nat} {i : PadInputs l} {c : RCache}
    (hl : l < 4) (hu : u < 2^64) (hi : ScanClean u i 1 c) (hd : 0 < padJoins l)
    (hm : padMod l = 161 ∨ padMod l = 256) (z : ENNReal) (G : ℝ) (hg : 1 ≤ G)
    (hp : padHit (padJoins l) (padMod l) ≤ 1)
    (hstep : z^padJoins l * ENNReal.ofReal (1+(1-padHit (padJoins l) (padMod l))*(G-1)) ≤ ENNReal.ofReal G) :
    V z (searchPadM l u i) c ≤ ENNReal.ofReal G ∧
      expectedValue (roRun (searchPadM l u i) c) (fun x => exhaustion x.1) ≤
        ENNReal.ofReal ((1-padHit (padJoins l) (padMod l))^(PAD_TRIALS-1)) := by
  rw [searchPadM_eq]
  split
  · rw [V_pure, roRun_pure, ev_pure]
    exact ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hg, zero_le⟩
  · rw [ENNReal.ofReal_pow (sub_nonneg.mpr hp)]
    exact scan_bounds i hl hu hd hm z G hg hp hstep (PAD_TRIALS-1) 1 pad_fuel_fits c hi

theorem geo_budget_step {z : ENNReal} {r p : ℝ} {d : Nat}
    (hz : z ≤ ENNReal.ofReal r) (hr : 0 ≤ r) (hp : p ≤ 1)
    (hg : 1 ≤ padFactor p r d) (hd : 0 < 1-(1-p)*r^d) :
    z^d * ENNReal.ofReal (1+(1-p)*(padFactor p r d-1)) ≤ ENNReal.ofReal (padFactor p r d) := by
  refine (mul_le_mul' (pow_le_pow_left' hz d) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  calc _ = r^d * (p+(1-p)*padFactor p r d) := by ring
       _ = _ := padFactor_step hd

abbrev heapInputs := Scheme.heapInputs

private theorem padIndex_right (l : Nat) (j : Fin (padJoins l)) :
    2 * (padIndex l (padBase l + j.val) / 2) + 1 = padIndex l (padBase l + j.val) := by
  have hj := j.isLt
  unfold padJoins at hj
  let e := htHeight l - (padBase l + j.val) - 1
  have he : htHeight l - (padBase l + j.val) = e + 1 := by dsimp only [e]; omega
  have hp : 0 < (2 : Nat)^e := by positivity
  unfold padIndex
  rw [he, pow_succ]
  omega

private theorem eval_heapInputs (h : Hash) (s : BitVec 128) :
    heapInputs (evalWithAnswerFn h (ordinaryL3HeapM s)) = ordinaryPadInputs h s 3 0 :=
  (congrArg Scheme.heapInputs (eval_ordinaryL3HeapM_heap h s)).trans (Scheme.heapInputs_ordinary h s)

theorem top_clean (seed : BitVec 128) (x) (hx : x ∈ support (roRun (ordinaryL3HeapM seed) ∅)) :
    ScanClean 0 (heapInputs x.1) 1 x.2 := by
  refine clean_of_ordinary (ordinaryL3HeapM seed) heapInputs ∅ (fun _ _ _ => rfl) ?_ x hx
  intro h
  let i := heapInputs (evalWithAnswerFn h (ordinaryL3HeapM seed))
  change ∀ j b, inputCol 0 i j b ∈ fixedQueries h (ordinaryL3HeapM seed) → b = i.basePath j.castSucc
  intro j b hq
  have inputs : i = ordinaryPadInputs h seed 3 0 := eval_heapInputs h seed
  rw [inputs] at hq ⊢
  have hb := ((fixedQueries_ordinarySpine h seed).1 j _ b hq).2
  rw [padIndex_right 3 j] at hb
  exact hb

theorem V_build_geometric {z : ENNReal} {r : ℝ} (hz : z ≤ ENNReal.ofReal r)
    (h1 : 1 ≤ z) (hr : 0 ≤ r) (hg : 1 ≤ padFactor (padHit 2 161) r 2)
    (hd : 0 < 1-(1-padHit 2 161)*r^2) (seed : BitVec 128) (root : Bool) :
    V z (buildL3HeapM seed root) ∅ ≤
      z^(392638 + if root then 1 else 0) * ENNReal.ofReal (padFactor (padHit 2 161) r 2) := by
  let G := padFactor (padHit 2 161) r 2
  let b : Nat := if root then 1 else 0
  rw [buildL3HeapM_eq]
  refine (V_bind_le z (ordinaryL3HeapM seed) _ ∅ (ENNReal.ofReal G * z^b) ?_).trans ?_
  · intro x hx
    have hp : padHit 2 161 ≤ 1 := by linarith [padHit_top_bounds.2]
    have H := search_bounds (by decide : 3 < 4) (by decide : 0 < 2^64) (top_clean seed x hx)
      (by decide) (Or.inl rfl) z G hg hp (geo_budget_step hz hr hp hg hd)
    refine (V_bind_le z _ _ x.2 (z^b) ?_).trans (mul_le_mul' H.1 le_rfl)
    rintro ⟨out,c'⟩ _
    apply V_of_compBlocks_le z h1
    intro h
    rw [← oracleCost_blocks, cost_finishL3]
    cases root with
    | false => exact le_rfl
    | true => cases out with
      | exhausted => exact Nat.zero_le _
      | found _ => exact le_rfl
  · have H := V_of_compBlocks_le z h1 (ordinaryL3HeapM seed) 392638
        (fun h => (compBlocks_ordinaryL3 h seed).le) ∅
    change _ ≤ z^(392638+b) * ENNReal.ofReal G
    calc _ ≤ z^392638 * (ENNReal.ofReal G * z^b) := mul_le_mul' H le_rfl
         _ = (z^392638 * z^b) * ENNReal.ofReal G :=
            (congrArg (fun v : ENNReal => z^392638 * v) (mul_comm (ENNReal.ofReal G) (z^b))).trans
              (mul_assoc _ _ _).symm
         _ = _ := congrArg (fun v : ENNReal => v * ENNReal.ofReal G) (pow_add z 392638 b).symm

theorem V_keygenIdeal_product (sk : SecretKey) : V zKeygen (keygenIdeal sk) ∅ ≤
    zKeygen^392639 * ENNReal.ofReal (padFactor (padHit 2 161) PadRow.Zk 2) := by
  unfold keygenIdeal
  refine (V_bind_le zKeygen _ _ ∅ 1 ?_).trans ?_
  · rintro ⟨out,c⟩ _; cases out with
    | exhausted => exact (V_pure ..).le
    | found p => rcases p with ⟨hp,v⟩; exact (V_pure ..).le
  · rw [mul_one]
    exact V_build_geometric zKeygen_le one_le_zKeygen (by unfold PadRow.Zk; positivity)
      one_le_padFactor_key padFactor_key_denom_pos (skSeedOf sk) true

theorem V_keygenIdeal_millionths (sk : SecretKey) :
    V zKeygen (keygenIdeal sk) ∅ ≤ ENNReal.ofReal (61439350445/1000000 : ℝ) := by
  refine (V_keygenIdeal_product sk).trans ((mul_le_mul' key_fixed_price le_rfl).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity :
    0 ≤ (BudgetWitnesses.KEY_FIXED_NUM : ℝ)/BudgetWitnesses.KEY_FIXED_DEN)]
  exact ENNReal.ofReal_le_ofReal PadRow.key_product_le

theorem V_keygenIdeal_le (sk : SecretKey) : V zKeygen (keygenIdeal sk) ∅ ≤ (2 : ENNReal)^16 :=
  (V_keygenIdeal_product sk).trans PadRow.key_fixed_factor_le

theorem search_blocks_le (h : Hash) (l u : Nat) (i : PadInputs l) :
    compBlocks h (searchPadM l u i) ≤ padJoins l * (PAD_TRIALS-1) := by
  rw [compBlocks_searchPadM]
  apply Nat.mul_le_mul_left
  have paid : ∀ n t, t+n ≤ PAD_TRIALS →
      padPaid (evalWithAnswerFn h (padNonzeroM l u i n t)) ≤ PAD_TRIALS-1 := by
    intro n; induction n with
    | zero => intro t _; rw [padNonzeroM_zero_eq, evalWithAnswerFn_pure]; exact le_rfl
    | succ n ih =>
      intro t hb
      rw [padNonzeroM_succ_eq, evalWithAnswerFn_bind]
      split
      · rw [evalWithAnswerFn_pure]; change t ≤ PAD_TRIALS-1; omega
      · exact ih _ (by omega)
  rw [searchPadM_eq]; split
  · rw [evalWithAnswerFn_pure]; exact Nat.zero_le _
  · exact paid (PAD_TRIALS-1) 1 pad_fuel_fits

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

private theorem eval_walkPair (h : Hash) (s : BitVec 128) (l u f : Nat) (ds : WotsDigits)
    (a : Node) : evalWithAnswerFn h (walkPair s l u f ds a) =
      (evalWithAnswerFn h (halfWalkM s l u f ds a 0),
       evalWithAnswerFn h (halfWalkM s l u f ds a (2^(htHeight l-1)))) := by
  have half : walkHalf = halfWalkM := rfl
  simp only [walkPair, half, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem walk_frames (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (a : Node) :
    OnlyQueries (TreeFrame l u) (walkPair s l u f ds a) := by
  have H b : OnlyQueries (TreeFrame l u) (walkHalf s l u f ds a b) := by
    unfold walkHalf; split
    · exact frames_cap ..
    · exact onlyQueries_bind (frames_htSubtreeM ..) fun _ => onlyQueries_pure _ _
  exact onlyQueries_bind (H 0) fun _ => onlyQueries_bind (H _) fun _ => onlyQueries_pure _ _

private abbrev CaptureAgrees {α : Type} (h : Hash) (p : OracleComp HashSpec (α × Captures))
    (q : OracleComp HashSpec α) : Prop :=
  (evalWithAnswerFn h p).1 = evalWithAnswerFn h q ∧ fixedQueries h p = fixedQueries h q

private theorem capture_bind {α β : Type} (h : Hash)
    {p : OracleComp HashSpec (α × Captures)} {q : OracleComp HashSpec α}
    {f : α × Captures → OracleComp HashSpec (β × Captures)} {g : α → OracleComp HashSpec β}
    (hp : CaptureAgrees h p q) (ht : ∀ x, CaptureAgrees h (f x) (g x.1)) :
    CaptureAgrees h (p >>= f) (q >>= g) := by
  have tail := ht (evalWithAnswerFn h p)
  constructor
  · simp only [evalWithAnswerFn_bind]
    exact tail.1.trans (congrArg (fun a => evalWithAnswerFn h (g a)) hp.1)
  · simp only [fixedQueries_bind]
    exact congrArg₂ List.append hp.2 (tail.2.trans (congrArg (fun a => fixedQueries h (g a)) hp.1))

private theorem capture_bind_same {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    {f : α → OracleComp HashSpec (β × Captures)} {g : α → OracleComp HashSpec β}
    (ht : ∀ x, CaptureAgrees h (f x) (g x)) : CaptureAgrees h (p >>= f) (p >>= g) := by
  have tail := ht (evalWithAnswerFn h p)
  constructor
  · simpa only [evalWithAnswerFn_bind] using tail.1
  · simp only [fixedQueries_bind]
    exact congrArg (fun qs => fixedQueries h p ++ qs) tail.2

private theorem capture_pure {α : Type} (h : Hash) (x : α) (cs : Captures) :
    CaptureAgrees h (pure (x,cs)) (pure x) := by
  constructor
  · simp only [evalWithAnswerFn_pure]
  · simp only [fixedQueries_pure]

/-- Capturing labels changes neither the ordinary output nor a single address.
    This trace equality also holds for a precomputed sibling supplied by a continuation. -/
private theorem capture_trace (h : Hash) (s : BitVec 128) (l u f : Nat) (ds : WotsDigits)
    (sib : Nat) (a : Node) : ∀ k b,
    (evalWithAnswerFn h (htSubtreeCapM s l u f ds sib a k b)).1 =
      evalWithAnswerFn h (htSubtreeM s l u f ds sib a k b) ∧
    fixedQueries h (htSubtreeCapM s l u f ds sib a k b) = fixedQueries h (htSubtreeM s l u f ds sib a k b) := by
  intro k; induction k with
  | zero =>
    intro b
    rw [htSubtreeCapM]
    constructor <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, fixedQueries, queryTrace_bind,
      queryTrace_pure, List.append_nil]
  | succ k ih =>
    intro b
    rw [htSubtreeCapM, htSubtreeM]
    apply capture_bind h (ih b)
    rintro ⟨⟨nx,ax,sx⟩,cx⟩
    apply capture_bind h (ih (b+2^k))
    rintro ⟨⟨ny,ay,sy⟩,cy⟩
    apply capture_bind_same h (hQuery (wireH l u (b / 2^(k+1)) k nx ny))
    intro raw
    by_cases inside : b ≤ f ∧ f < b + 2*2^k
    · by_cases left : f < b+2^k
      · simp only [if_pos inside, if_pos left] <;> exact capture_pure h _ _
      · simp only [if_pos inside, if_neg left] <;> exact capture_pure h _ _
    · simp only [if_neg inside] <;> exact capture_pure h _ _

theorem walk_cost (h : Hash) (s : BitVec 128) {l : Nat} (hl : l < 3) (u f : Nat)
    (ds : WotsDigits) (hv : wotsValidX l ds) (hs : f ^^^ 1 < htN l) (a : Node) :
    compBlocks h (walkPair s l u f ds a) = htTreeCost l := by
  have H b : compBlocks h (walkHalf s l u f ds a b) =
      compBlocks h (htSubtreeM s l u f ds (f ^^^ 1) a (htHeight l-1) b) := by
    unfold walkHalf; split
    · rw [compBlocks_eq_sum_queryTrace, compBlocks_eq_sum_queryTrace]
      exact congrArg (fun qs : List Query => (qs.map Query.blocks).sum)
        (capture_trace h s l u f ds (f ^^^ 1) a (htHeight l-1) b).2
    · rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
  rw [walkPair, compBlocks_bind, compBlocks_bind, compBlocks_pure, Nat.add_zero, H, H]
  exact compBlocks_htSubtreeM_pair h s l u f hl ds hv _ hs a

-- A cached bottom sibling need not be the ordinary one for every completion of
-- the current cache. Index nodes by the values produced by this particular walk.
private structure WalkData where
  seed : BitVec 128
  l : Nat
  u : Nat
  leaf : Nat
  digits : WotsDigits
  sibling : Node

private def WalkData.program (w : WalkData) (k idx : Nat) : OracleComp HashSpec WalkOut :=
  htSubtreeCapM w.seed w.l w.u w.leaf w.digits (w.leaf ^^^ 1) w.sibling k (idx * 2^k)

private def WalkData.label (w : WalkData) (h : Hash) (k idx : Nat) : Node :=
  (evalWithAnswerFn h (w.program k idx)).1.1

private theorem WalkData.observe_succ (w : WalkData) (h : Hash) (k idx : Nat) :
    let L := w.program k (2*idx)
    let R := w.program k (2*idx+1)
    let P := w.program (k+1) idx
    (evalWithAnswerFn h P).2 = (evalWithAnswerFn h L).2 ++ (evalWithAnswerFn h R).2 ++
      (if wantCapture w.l (k+1) idx then [((k+1,idx), w.label h (k+1) idx)] else []) ∧
    fixedQueries h P = fixedQueries h L ++ (fixedQueries h R ++
      [wireH w.l w.u idx k (w.label h k (2*idx)) (w.label h k (2*idx+1))]) := by
  let p := htSubtreeCapM w.seed w.l w.u w.leaf w.digits (w.leaf ^^^ 1) w.sibling
  let b := idx * 2^(k+1)
  have leftEq : p k b = w.program k (2*idx) :=
    congrArg (p k) (show b = (2*idx)*2^k by dsimp only [b]; rw [pow_succ]; ring)
  have rightEq : p k (b+2^k) = w.program k (2*idx+1) :=
    congrArg (p k) (show b+2^k = (2*idx+1)*2^k by dsimp only [b]; rw [pow_succ]; ring)
  have hi : b / 2^(k+1) = idx := Nat.mul_div_cancel _ (by positivity)
  have cap (nd : Node) : capturePadNode w.l (k+1) b nd =
      (if wantCapture w.l (k+1) idx then [((k+1,idx),nd)] else []) := by
    change (if wantCapture w.l (k+1) (b / 2^(k+1)) then [((k+1,b / 2^(k+1)),nd)] else []) = _
    rw [hi]
  dsimp only [p] at leftEq rightEq
  dsimp only [WalkData.label]
  rw [show w.program (k+1) idx =
    htSubtreeCapM w.seed w.l w.u w.leaf w.digits (w.leaf ^^^ 1) w.sibling (k+1) b from rfl,
    htSubtreeCapM]
  rcases hL : evalWithAnswerFn h (w.program k (2*idx)) with ⟨⟨nx,ax,sx⟩,cx⟩
  rcases hR : evalWithAnswerFn h (w.program k (2*idx+1)) with ⟨⟨ny,ay,sy⟩,cy⟩
  constructor <;>
    simp only [leftEq, rightEq, hL, hR, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
      fixedQueries_bind, fixedQueries_hQuery, cap, hi]
  all_goals
    by_cases inside : b ≤ w.leaf ∧ w.leaf < b+2*2^k
    · by_cases left : w.leaf < b+2^k
      · simp only [if_pos inside, if_pos left, evalWithAnswerFn_pure, fixedQueries_pure, cap, hi, List.append_nil]
      · simp only [if_pos inside, if_neg left, evalWithAnswerFn_pure, fixedQueries_pure, cap, hi, List.append_nil]
    · simp only [if_neg inside, evalWithAnswerFn_pure, fixedQueries_pure, cap, hi, List.append_nil]

private theorem WalkData.captures (w : WalkData) (h : Hash) : ∀ k idx,
    (evalWithAnswerFn h (w.program k idx)).2 = capturedAt (w.label h) (capturePlan w.l k idx) := by
  intro k
  induction k with
  | zero =>
    intro idx
    simp only [WalkData.program, htSubtreeCapM, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      capturePlan, capturedAt, List.map_nil]
  | succ k ih =>
    intro idx
    rw [(w.observe_succ h k idx).1, ih (2*idx), ih (2*idx+1)]
    conv_rhs => rw [capturePlan]
    by_cases hw : wantCapture w.l (k+1) idx <;>
      simp only [hw, ↓reduceIte, capturedAt, List.map_append, List.map_cons, List.map_nil]

private theorem mem_fixed_of_frame {α : Type} {P : Query → Prop} (h : Hash)
    (p : OracleComp HashSpec α) (hp : OnlyQueries P p) : ∀ q ∈ fixedQueries h p, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => rw [fixedQueries_pure]; intro _ hm; cases hm
  | query_bind q k ih =>
    change ∀ r ∈ q :: fixedQueries h (k (h q)), P r
    intro r hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact hp.1
    · exact ih (h q) (hp.2 (h q)) r ht

private theorem WalkData.leaf_frame (w : WalkData) (idx : Nat) : OnlyQueries LeafFrame (w.program 0 idx) := by
  rw [WalkData.program, htSubtreeCapM]
  refine onlyQueries_bind ?_ (fun _ => onlyQueries_pure _ _)
  rw [htSubtreeM]
  split_ifs
  · exact onlyQueries_pure _ _
  · apply onlyQueries_bind (frames_htLeafM ..); rintro ⟨_,_⟩; exact onlyQueries_pure _ _
  · apply onlyQueries_bind (frames_htLeafM ..); rintro ⟨_,_⟩; exact onlyQueries_pure _ _
  · exact onlyQueries_bind (frames_htPadLeafM ..) (fun _ => onlyQueries_pure _ _)

attribute [local irreducible] WalkData.program WalkData.label

private theorem WalkData.site (w : WalkData) (h : Hash) (hl : w.l < 4) (hu : w.u < 2^64)
    (j : Fin (padJoins w.l)) : ∀ k idx, k ≤ 10 → idx < 2^(10-k) → ∀ x b : Node,
      padCol w.l w.u j x b ∈ fixedQueries h (w.program k idx) →
      b = w.label h (padBase w.l+j.val) (padIndex w.l (padBase w.l+j.val)) := by
  intro k
  induction k with
  | zero =>
    intro idx _ _ x b hm
    have no := (mem_fixed_of_frame h _ (w.leaf_frame idx) _ hm).2
    rw [padCol, joinKey_wireH] at no
    cases no
  | succ k ih =>
    intro idx hk hidx x b hm
    have width : (2:Nat)^(10-k) = 2^(10-(k+1))*2 := by
      rw [show 10-k = (10-(k+1))+1 by omega, pow_succ]
    rw [(w.observe_succ h k idx).2] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih (2*idx) (by omega) (by omega) x b hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih (2*idx+1) (by omega) (by omega) x b hm
    have big : (2:Nat)^(10-(k+1)) ≤ 2^10 := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    obtain ⟨hi,hd,hb⟩ := padCol_site hl hu j (by omega : k < 32) (by omega : idx < 4096)
      (List.mem_singleton.mp hm)
    rw [← hi, ← hd, padIndex_right w.l j] at hb
    exact hb

private theorem lookup_labels (N : Nat → Nat → Node) (keys : List (Nat × Nat)) (d i : Nat)
    (hm : (d,i) ∈ keys) : (capturedAt N keys).lookup (d,i) = some (N d i) := by
  induction keys with
  | nil => cases hm
  | cons key keys ih =>
    change (match (d,i) == key with
      | true => some (N key.1 key.2)
      | false => (capturedAt N keys).lookup (d,i)) = some (N d i)
    by_cases he : (d,i) = key
    · subst key; rw [beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.mpr he]
      exact ih ((List.mem_cons.mp hm).resolve_left he)

private theorem WalkData.basePath (w : WalkData) (h : Hash) (en : padEnabled w.l = true)
    (j : Fin (padJoins w.l)) :
    let k := htHeight w.l-1
    let pair := (evalWithAnswerFn h (w.program k 0), evalWithAnswerFn h (w.program k 1))
    (walkInputs w.l pair).basePath j.castSucc =
      w.label h (padBase w.l+j.val) (padIndex w.l (padBase w.l+j.val)) := by
  let d := padBase w.l+j.val
  let k := htHeight w.l-1
  let i := padIndex w.l d
  have hj := j.isLt
  unfold padJoins at hj
  have hd : d < k := by dsimp only [k,d]; omega
  have step : htHeight w.l - d = k-d+1 := by dsimp only [k] at hd ⊢; omega
  have hi : i = 2^(k-d)*2-1 := by change 2^(htHeight w.l-d)-1 = _; rw [step,pow_succ]
  have width : 0 < (2:Nat)^(k-d) := by positivity
  have want : wantCapture w.l d i := ⟨en,Nat.le_add_right _ _,by dsimp only [k] at hd; omega,Or.inl rfl⟩
  have hm : (d,i) ∈ capturePlan w.l k 1 :=
    (mem_capturePlan w.l k 1 d i).mpr ⟨want,hd.le,Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  have found := lookup_labels (w.label h) (capturePlan w.l k 0 ++ capturePlan w.l k 1) d i
    (List.mem_append.mpr (Or.inr hm))
  have cat : capturedAt (w.label h) (capturePlan w.l k 0 ++ capturePlan w.l k 1) =
      capturedAt (w.label h) (capturePlan w.l k 0) ++ capturedAt (w.label h) (capturePlan w.l k 1) := by
    unfold capturedAt; rw [List.map_append]
  change (((evalWithAnswerFn h (w.program k 0)).2 ++ (evalWithAnswerFn h (w.program k 1)).2).lookup
    (d,i)).getD 0 = w.label h d i
  rw [w.captures h k 0, w.captures h k 1, ← cat, found, Option.getD_some]

theorem walk_clean (s : BitVec 128) {l u f : Nat} (hl : l < 2) (he : padEnabled l = true) (hu : u < 2^64)
    (hf : f < htN l) (ds : WotsDigits) (a : Node) (c : RCache)
    (hfree : ∀ q, joinKey q = some (l,u) → c q = none) (x)
    (hx : x ∈ support (roRun (walkPair s l u f ds a) c)) :
    ScanClean u (walkInputs l x.1) 1 x.2 := by
  let w : WalkData := ⟨s,l,u,f,ds,a⟩
  let k := htHeight l-1
  have half (idx : Nat) : walkHalf s l u f ds a (idx*2^k) = w.program k idx := by
    rw [walkHalf, if_pos he, WalkData.program]
  have L := half 0
  have R := half 1
  rw [Nat.zero_mul] at L
  rw [Nat.one_mul] at R
  have programs : walkPair s l u f ds a =
      (w.program k 0 >>= fun x => w.program k 1 >>= fun y => pure (x,y)) :=
    congrArg₂ (fun (p q : OracleComp HashSpec WalkOut) =>
      p >>= fun x => q >>= fun y => pure (x,y)) L R
  refine clean_of_ordinary (walkPair s l u f ds a) (walkInputs l) c ?_ ?_ x hx
  · intro j v w; apply hfree; rw [padCol, joinKey_wireH,
      Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt hu]
  · intro h
    let run := evalWithAnswerFn h (walkPair s l u f ds a)
    change ∀ j b, inputCol u (walkInputs l run) j b ∈ fixedQueries h (walkPair s l u f ds a) →
      b = (walkInputs l run).basePath j.castSucc
    intro j b hm
    have trace : fixedQueries h (walkPair s l u f ds a) =
        fixedQueries h (w.program k 0) ++ fixedQueries h (w.program k 1) := by
      simp only [programs, fixedQueries_bind, fixedQueries_pure, List.append_nil]
    have result : run =
        (evalWithAnswerFn h (w.program k 0), evalWithAnswerFn h (w.program k 1)) := by
      simp only [run, programs, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have ht : htHeight l = 10 := by interval_cases l <;> decide
    have hk : k = 9 := by dsimp only [k]; omega
    have pos : (1:Nat) < 2^(10-k) := by rw [hk]; decide
    have site := w.site h (by change l < 4; omega) hu j k
    rw [trace] at hm
    have hb : b = w.label h (padBase l+j.val) (padIndex l (padBase l+j.val)) := by
      rcases List.mem_append.mp hm with hL | hR
      · exact site 0 (by omega) (by omega) _ b hL
      · exact site 1 (by omega) pos _ b hR
    rw [result]
    exact hb.trans (w.basePath h he j).symm


/-! ### Finite cylinders for the structural event -/

private noncomputable def probeDigits (l : Nat) : {v : WotsDigits // wotsValidX l v} :=
  unrankWotsEquiv l ⟨0, nHtx_pos l⟩

attribute [local irreducible] probeDigits

/-- One full, ordinary input for a lower-tree probe. Leaf 0 is opened with a
    valid dummy codeword and its real sibling, so all captured nodes are ordinary. -/
noncomputable def lowerInputM (seed : BitVec 128) (l u : Nat) : OracleComp HashSpec (PadInputs l) := do
  let a ← htLeafM seed l u 1 none
  let x ← walkPair seed l u 0 (probeDigits l).1 (merkleNodeOf a.1)
  pure (walkInputs l x)

private theorem lowerInput_bind {α : Type} (s : BitVec 128) (l u : Nat)
    (next : PadInputs l → OracleComp HashSpec α) :
    (lowerInputM s l u >>= next) = (htLeafM s l u 1 none >>= fun a =>
      walkPair s l u 0 (probeDigits l).1 (merkleNodeOf a.1) >>= fun pair =>
        next (walkInputs l pair)) := by
  simp only [lowerInputM, bind_assoc, pure_bind]

noncomputable irreducible_def padProbe (seed : BitVec 128) (l u : Nat) : OracleComp HashSpec (PadResult (PadSpine l)) :=
  if h : l = 3 then (by subst l; exact ordinaryL3HeapM seed >>= fun hp => searchPadM 3 0 (heapInputs hp))
  else lowerInputM seed l u >>= searchPadM l u

private theorem eval_lowerInput (h : Hash) (s : BitVec 128) {l u : Nat} (hl : l < 2) (he : padEnabled l = true) (hu : u < 2^64) :
    evalWithAnswerFn h (lowerInputM s l u) = ordinaryPadInputs h s l u := by
  have h1 : 1 < htN l := by interval_cases l <;> decide
  have ha : merkleNodeOf (htLeafRaw h s l u 1) = htCanonAuth0 h s l u 0 := by
    change merkleNodeOf (htLeafRaw h s l u 1) = htTreeNode h s l u 0 1
    rw [htTreeNode, if_pos h1]
  have half (j : Nat) := eval_halfWalkM h s l u 0 (probeDigits l).1 j
    (probeDigits l).2 (by omega : 0 < htN l)
  have hL := half 0
  have hR := half 1
  rw [Nat.zero_mul] at hL
  rw [Nat.one_mul] at hR
  rw [lowerInputM, evalWithAnswerFn_bind, eval_htLeafM_spec h s l u 1 none (fun _ e => by cases e),
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_walkPair, ha, hL, hR]
  exact halfCaptures_inputs h s l u he

theorem padOutcome_enabled (h : Hash) (s : BitVec 128) (l u : Nat) (en : padEnabled l = true) :
    padOutcome h s l u = evalWithAnswerFn h (searchPadM l u (ordinaryPadInputs h s l u)) :=
  (eval_searchPadM_ordinary h s l u en).symm

theorem eval_padProbe (h : Hash) (s : BitVec 128) {l u : Nat} (hl : l < 4)
    (hen : padEnabled l = true) (hu : u < 2^64) (htop : l = 3 → u = 0) :
    evalWithAnswerFn h (padProbe s l u) = padOutcome h s l u := by
  by_cases h3 : l = 3
  · subst l; specialize htop rfl; subst u
    rw [padProbe_def, dif_pos rfl, evalWithAnswerFn_bind, eval_heapInputs h s]
    exact eval_searchPadM_ordinary h s 3 0 hen
  · have h2 : l < 2 := by
      have hne : l ≠ 2 := fun e => (by decide : padEnabled 2 ≠ true) (e ▸ hen)
      omega
    rw [padProbe_def, dif_neg h3, evalWithAnswerFn_bind, eval_lowerInput h s h2 hen hu]
    exact (padOutcome_enabled h s l u hen).symm

private theorem tail_at {l u : Nat} {i : PadInputs l} {c : RCache} (hl : l < 4)
    (hu : u < 2^64) (hen : padEnabled l = true) (hi : ScanClean u i 1 c) :
    expectedValue (roRun (searchPadM l u i) c) (fun x => exhaustion x.1) ≤
      ENNReal.ofReal ((1-padHit (padJoins l) (padMod l))^(PAD_TRIALS-1)) := by
  have hp : padHit (padJoins l) (padMod l) ≤ 1 := by
    have hne : l ≠ 2 := fun e => (by decide : padEnabled 2 ≠ true) (e ▸ hen)
    interval_cases l <;> first | exact padHit_top_bounds.2.le.trans (by norm_num)
                               | exact padHit_lower_bounds.2.le.trans (by norm_num) | contradiction
  exact (search_bounds hl hu hi (by interval_cases l <;> decide)
    (by interval_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    1 1 le_rfl hp (by rw [sub_self, mul_zero, add_zero, one_pow, one_mul])).2

theorem padProbe_tail (s : BitVec 128) {l u : Nat} (hl : l < 4) (hen : padEnabled l = true)
    (hu : u < 2^64) (htop : l = 3 → u = 0) :
    expectedValue (withRandomOracle (padProbe s l u)) exhaustion ≤
      ENNReal.ofReal ((1-padHit (padJoins l) (padMod l))^(PAD_TRIALS-1)) := by
  rw [withRandomOracle, StateT.run'_eq]
  change expectedValue (Prod.fst <$> roRun (padProbe s l u) ∅) _ ≤ _
  rw [ev_map]
  by_cases h3 : l = 3
  · subst l; specialize htop rfl; subst u
    rw [padProbe_def, dif_pos rfl, roRun_bind, ev_bind]
    exact expectedValue_le_of_support fun x hx => tail_at hl hu hen (top_clean s x hx)
  · have h2 : l < 2 := by
      have hne : l ≠ 2 := fun e => (by decide : padEnabled 2 ≠ true) (e ▸ hen)
      omega
    have hf : 0 < htN l := by interval_cases l <;> decide
    rw [padProbe_def, dif_neg h3, lowerInput_bind, roRun_bind, ev_bind]
    refine expectedValue_le_of_support fun a ha => ?_
    change expectedValue (roRun (walkPair s l u 0 (probeDigits l).1 (merkleNodeOf a.1.1) >>=
      fun pair => searchPadM l u (walkInputs l pair)) a.2) (fun y => exhaustion y.1) ≤ _
    rw [roRun_bind, ev_bind]
    refine expectedValue_le_of_support fun pair hx => ?_
    have hfree (q : Query) (hq : joinKey q = some (l,u)) : a.2 q = none := by
      have hn : ¬ LeafFrame q := by
        intro h
        have e := h.2.symm.trans hq
        cases e
      exact roRun_preserves_fresh (frames_htLeafM s l u 1 none) hn ∅ rfl a ha
    exact tail_at hl hu hen
      (walk_clean s h2 hen hu hf (probeDigits l).1 (merkleNodeOf a.1.1) a.2 hfree pair hx)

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

section

-- Infer the source set of mem_image while its element type is abstract.
-- The callers give the encoding function explicitly; no tuple is enumerated.
private theorem treeImage_mem {ι : Type} [Fintype ι] (f : ι → Nat) (u : Nat) :
    u ∈ Finset.univ.image f ↔ ∃ p : ι, f p = u := by
  classical
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

attribute [local irreducible] Finset.image Finset.univ

private theorem tree0Of_digest (gd : GoodDigest) :
    tree0Of (gd.lf1,gd.lf2,gd.lf3) = htTree 0 gd.posNat := by
  have h0 : gd.lf0.val < 992 := gd.lf0.isLt
  change gd.lf1.val + 1024*(gd.lf2.val + 512*gd.lf3.val) =
    (gd.lf0.val + gd.lf1.val * 2^10 + gd.lf2.val * 2^20 + gd.lf3.val * 2^29) / 1024
  omega

private theorem tree0Of_lt (p : Upper0) : tree0Of p < 2^64 := by
  have h1 : p.1.val < 992 := p.1.isLt
  have h2 : p.2.1.val < 512 := p.2.1.isLt
  have h3 : p.2.2.val < 416 := p.2.2.isLt
  unfold tree0Of
  omega

private theorem tree1Of_lt (p : Upper1) : tree1Of p < 2^64 := by
  have h2 : p.1.val < 512 := p.1.isLt
  have h3 : p.2.val < 416 := p.2.isLt
  unfold tree1Of
  omega

theorem mem_padTrees (gd : GoodDigest) {l : Nat} (hl : l < 4) (hen : padEnabled l = true) :
    htTree l gd.posNat ∈ padTrees l := by
  unfold padTrees; rw [if_pos hen]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  · exact (treeImage_mem tree0Of (htTree 0 gd.posNat)).mpr
      ⟨(gd.lf1,gd.lf2,gd.lf3), tree0Of_digest gd⟩
  · exact (treeImage_mem tree1Of (htTree 1 gd.posNat)).mpr
      ⟨(gd.lf2,gd.lf3), (gd_htTree_eq gd).2.2.symm⟩
  · exact False.elim ((by decide : padEnabled 2 ≠ true) hen)
  · exact Finset.mem_singleton.mpr (gd_htTree_eq gd).1

private theorem trees_prop {l u : Nat} (hl : l < 4) (hu : u ∈ padTrees l) :
    padEnabled l = true ∧ u < 2^64 ∧ (l = 3 → u = 0) := by
  unfold padTrees at hu
  split at hu
  next he =>
    refine ⟨he,?_⟩
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
    · obtain ⟨p,hp⟩ := (treeImage_mem tree0Of u).mp hu
      exact ⟨hp ▸ tree0Of_lt p, by intro h; cases h⟩
    · obtain ⟨p,hp⟩ := (treeImage_mem tree1Of u).mp hu
      exact ⟨hp ▸ tree1Of_lt p, by intro h; cases h⟩
    · exact False.elim ((by decide : padEnabled 2 ≠ true) he)
    · have := Finset.mem_singleton.mp hu; omega
  next => exact False.elim (Finset.notMem_empty _ hu)

end

private theorem card_padTrees (l : Nat) (hl : l < 4) : (padTrees l).card ≤ reachableEnabledTrees l := by
  have image_bound {ι : Type} [Fintype ι] (f : ι → Nat) : (Finset.univ.image f).card ≤ Fintype.card ι :=
    (Finset.card_image_le : (Finset.univ.image f).card ≤ (Finset.univ : Finset ι).card).trans_eq
      Finset.card_univ
  unfold padTrees reachableEnabledTrees
  by_cases en : padEnabled l = true
  · simp only [if_pos en]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
    · have n : Fintype.card Upper0 = htN 1 * htN 2 * htN 3 := by
        simp only [Upper0, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
      exact (image_bound tree0Of).trans n.le
    · have n : Fintype.card Upper1 = htN 2 * htN 3 := by
        simp only [Upper1, Fintype.card_prod, Fintype.card_fin]
      exact (image_bound tree1Of).trans n.le
    · exact Nat.zero_le _
    · exact (Finset.card_singleton (0 : Nat)).le
  · simp only [if_neg en, Finset.card_empty, le_refl]

noncomputable abbrev padFootprint (sk : SecretKey) (l u : Nat) : Finset Query :=
  footprint (padProbe (skSeedOf sk) l u)

noncomputable irreducible_def Q_pad (sk : SecretKey) : Finset Query :=
  (Finset.range D_LAYERS).biUnion fun l => (padTrees l).biUnion fun u => footprint (padProbe (skSeedOf sk) l u)

attribute [local irreducible] footprint padTrees

theorem footprint_padProbe {sk : SecretKey} {l u : Nat} (hl : l < D_LAYERS) (hu : u ∈ padTrees l) :
    footprint (padProbe (skSeedOf sk) l u) ⊆ Q_pad sk := by
  rw [Q_pad_def]; intro q hq
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_range.mpr hl,Finset.mem_biUnion.mpr ⟨u,hu,hq⟩⟩

/-- Pointwise cylinder statement for replay on larger domains or arbitrary completions. -/
theorem padGood_congr_on (sk : SecretKey) {h h' : Hash}
    (agree : ∀ q ∈ Q_pad sk, h q = h' q) : PadGood h sk ↔ PadGood h' sk := by
  have eq (gd : GoodDigest) (l : Fin D_LAYERS) (he : padEnabled l.val = true) :
      padOutcome h (skSeedOf sk) l.val (htTree l.val gd.posNat) =
      padOutcome h' (skSeedOf sk) l.val (htTree l.val gd.posNat) := by
    let u := htTree l.val gd.posNat
    have mem : u ∈ padTrees l.val := mem_padTrees gd l.isLt he
    obtain ⟨_,hu,h3⟩ := trees_prop l.isLt mem
    have cover := footprint_padProbe (sk := sk) l.isLt mem
    have same := eval_eq_of_footprint (padProbe (skSeedOf sk) l.val u) h h'
      (fun q hq => agree q (cover hq))
    exact (eval_padProbe h (skSeedOf sk) l.isLt he hu h3).symm.trans
      (same.trans (eval_padProbe h' (skSeedOf sk) l.isLt he hu h3))
  constructor
  · intro good gd l he; rw [← eq gd l he]; exact good gd l he
  · intro good gd l he; rw [eq gd l he]; exact good gd l he

open Classical in
private theorem finite_event_union {α ι : Type} [DecidableEq ι] (m : ProbComp α) (s : Finset ι)
    (P : ι → α → Prop) : Pr[fun a => ∃ i ∈ s, P i a | m] ≤ ∑ i ∈ s, Pr[P i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    calc _ ≤ Pr[fun a => P i a ∨ ∃ j ∈ s, P j a | m] := by
               apply probEvent_mono
               rintro a _ ⟨j,hj,hp⟩
               rcases Finset.mem_insert.mp hj with rfl | h
               · exact Or.inl hp
               · exact Or.inr ⟨j,h,hp⟩
         _ ≤ _ := (probEvent_or_le _ _ _).trans (add_le_add le_rfl ih)

-- Convert the combined natural count before distributing the lower tail.
-- Both tails are variables, so this algebra never evaluates their powers.
private theorem tree_union_cast (n0 n1 n3 : Nat) (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) :
    (n0 : ENNReal) * ENNReal.ofReal lo + (n1 : ENNReal) * ENNReal.ofReal lo +
      (n3 : ENNReal) * ENNReal.ofReal hi =
      ENNReal.ofReal ((n3 : ℝ) * hi + ((n0+n1 : Nat) : ℝ) * lo) := by
  have price (n : Nat) (r : ℝ) :
      ENNReal.ofReal ((n : ℝ) * r) = (n : ENNReal) * ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  have count : ((n0+n1 : Nat) : ENNReal) = (n0 : ENNReal) + (n1 : ENNReal) := Nat.cast_add n0 n1
  rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n3) hhi)
        (mul_nonneg (Nat.cast_nonneg (n0+n1)) hlo),
      price n3 hi, price (n0+n1) lo, count, add_mul]
  exact add_comm _ _

/-- Uniform on any finite extension of the structural cylinder. No per-message
    union and no products of success probabilities of different searches. -/
theorem prob_not_PadGood_le (sk : SecretKey) (D : Finset Query) (cover : Q_pad sk ⊆ D) :
    Pr[fun g => ¬ PadGood (extend D ∅ g) sk | tableDraw D] ≤ ENNReal.ofReal epsPad := by
  classical
  let M := tableDraw D
  let bad (l u : Nat) (g : D → BitVec 256) := padOutcome (extend D ∅ g) (skSeedOf sk) l u = .exhausted
  let f (l : Nat) := ENNReal.ofReal ((1-padHit (padJoins l) (padMod l))^(PAD_TRIALS-1))
  have single {l u} (hl : l < D_LAYERS) (hu : u ∈ padTrees l) : Pr[bad l u | M] ≤ f l := by
    obtain ⟨he,hbound,h3⟩ := trees_prop hl hu
    have H := padProbe_tail (skSeedOf sk) hl he hbound h3
    have sub := (footprint_padProbe (sk := sk) hl hu).trans cover
    rw [expectedValue_eager (padProbe (skSeedOf sk) l u) D sub exhaustion] at H
    rw [← expectedValue_ite_one]
    refine (expectedValue_mono M (fun g => ?_)).trans H
    change (if bad l u g then (1 : ENNReal) else 0) ≤
      exhaustion (evalWithAnswerFn (extend D ∅ g) (padProbe (skSeedOf sk) l u))
    rw [eval_padProbe (extend D ∅ g) (skSeedOf sk) hl he hbound h3]
    have I : (if bad l u g then (1 : ENNReal) else 0) =
        exhaustion (padOutcome (extend D ∅ g) (skSeedOf sk) l u) := by
      unfold bad
      generalize padOutcome (extend D ∅ g) (skSeedOf sk) l u = out
      cases out <;> simp only [exhaustion, ite_true, reduceCtorEq, ite_false]
    exact I.le
  have union₁ := finite_event_union M (Finset.range D_LAYERS) fun l g => ∃ u ∈ padTrees l, bad l u g
  refine (probEvent_mono fun g _ hg => ?_).trans (union₁.trans ?_)
  · by_contra hn
    apply hg
    intro gd l he
    have hm := mem_padTrees gd l.isLt he
    generalize hv : padOutcome (extend D ∅ g) (skSeedOf sk) l.val (htTree l.val gd.posNat) = out
    cases out with
    | exhausted => exact (hn ⟨l,Finset.mem_range.mpr l.isLt,_,hm,hv⟩).elim
    | found w => exact ⟨w,rfl⟩
  · calc _ ≤ ∑ l ∈ Finset.range D_LAYERS, (reachableEnabledTrees l : ENNReal)*f l := by
              apply Finset.sum_le_sum; intro l hl
              have h := Finset.mem_range.mp hl
              refine (finite_event_union M (padTrees l) (bad l)).trans ?_
              calc _ ≤ ∑ _u ∈ padTrees l, f l := Finset.sum_le_sum fun _ hu => single h hu
                   _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr; exact card_padTrees l h
         _ = _ := by
              rw [show D_LAYERS = 4 by decide]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f]
              rw [show reachableEnabledTrees 2 = 0 by decide, Nat.cast_zero, zero_mul, add_zero]
              simp only [show padJoins 0 = 4 by decide, show padJoins 1 = 4 by decide,
                show padJoins 3 = 2 by decide, show padMod 0 = 256 by decide,
                show padMod 1 = 256 by decide, show padMod 3 = 161 by decide]
              have hlo : 0 ≤ 1 - padHit 4 256 := by linarith only [padHit_lower_bounds.2]
              have hhi : 0 ≤ 1 - padHit 2 161 := by linarith only [padHit_top_bounds.2]
              unfold epsPad
              exact tree_union_cast (reachableEnabledTrees 0) (reachableEnabledTrees 1)
                (reachableEnabledTrees 3) _ _ (pow_nonneg hlo (PAD_TRIALS-1))
                (pow_nonneg hhi (PAD_TRIALS-1))

end ShrincsGolfCandidate.M167_2832.Budgets
