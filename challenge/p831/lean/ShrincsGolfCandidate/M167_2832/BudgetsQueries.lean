-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.BudgetsInfra

/-!
# `M167_2832` Budgets: Query Tags, Exact Block Counts, and Path Coverage (`BudgetsQueries.lean`)

Proves:
- `OnlyQueries (fun q => queryTag q < 2)` for `buildL3HeapM`, `bgsSignFtsM`, `htLeafM`, `htLeafSkipM`,
  `htPadLeafM`, `htSubtreeM`.
- Exact block counts for signing:
  - `compBlocks_bgsSignFtsM`: `= 573,470` (`BGS_SIGN_BLOCKS`)
  - `compBlocks_htLeafM`: `= htLeafBlocks ly` (`[941, 941, 1130, 941]`)
  - `compBlocks_htSubtreeM_pair`: `= htTreeCost ly` (`[933777, 933777, 577940]`)
  - `compBlocks_htLeafSkipM_3`: `= 517` (`htTreeCost 3`)
- `covL l pos q` (`H_wots` queries on layer `l` of `pos`) and `covL_inj`, `prefix_mono`.
- The two-join top scan's conditional hit probability, charged moment and exhaustion tail.
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

/-! ### 1. `OnlyQueries` Tag Lemmas (`queryTag q < 2` for all PRF / Circuit helpers) -/

theorem onlyQueries_bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsGuard, queryTag_wireCircuit]; decide
    · intro ans; exact ih (start + 1) (bgsGuardRed ri depth start ans)

theorem onlyQueries_bgsGuardWithSave (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) := by
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    exact onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some _ =>
    exact onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_bgsRound11LeavesM (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) :
    ∀ rem acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsRound11LeavesM]
  | succ rem ih =>
    intro acc sv
    unfold bgsRound11LeavesM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsPrf, queryTag_wirePrf]; decide
    · intro _
      apply onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _)
      intro _
      apply onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _)
      intro _; exact ih _ _

theorem onlyQueries_bgsRoundGLLeavesM (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [bgsRoundGLLeavesM]
  | succ rem ih =>
    intro acc
    unfold bgsRoundGLLeavesM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsLeafGL, queryTag_wireCircuit]; decide
    · intro _; exact ih _

theorem onlyQueries_bgsEdgeGuardListM (pos ri owner d cap : Nat) (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) := by
  intro j cur
  induction cur generalizing j with
  | nil => intro _ _; simp [bgsEdgeGuardListM]
  | cons nd rest ih =>
    intro acc sv
    unfold bgsEdgeGuardListM
    exact onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem onlyQueries_bgsNodeMergeListM (pos ri owner d : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsNodeMergeListM pos ri owner d p cur acc) := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro _; simp [bgsNodeMergeListM]
  | singleton _ => intro _; simp [bgsNodeMergeListM]
  | cons_cons l r rest ih =>
    intro acc
    unfold bgsNodeMergeListM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsNode, queryTag_wireCircuit]; decide
    · intro _; exact ih _ _

theorem onlyQueries_bgsClimbOwnerM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsClimbOwnerM]
  | succ rem ih =>
    intro k cur edges
    unfold bgsClimbOwnerM
    exact onlyQueries_bind (onlyQueries_bgsEdgeGuardListM _ _ _ _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsNodeMergeListM _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem onlyQueries_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List Node)
    (activeLeaf : Option Nat) (digs : List Nat) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs) := by
  unfold bgsBuildOwnerM
  dsimp only
  split_ifs
  · exact onlyQueries_bind (onlyQueries_bgsRound11LeavesM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsClimbOwnerM _ _ _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  · exact onlyQueries_bind (onlyQueries_bgsRoundGLLeavesM _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
        onlyQueries_bind (onlyQueries_bgsClimbOwnerM _ _ _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    ∀ rem roots gd eds,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsBuildRoundOwnersM]
  | succ rem ih =>
    intro roots gd eds
    unfold bgsBuildRoundOwnersM
    exact onlyQueries_bind (onlyQueries_bgsBuildOwnerM _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem onlyQueries_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro nextRoots edgesAcc
    unfold bgsBuildMiddleRoundsM
    exact onlyQueries_bind (onlyQueries_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ih _ _

theorem onlyQueries_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerklePairM pos k p cur acc) := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton _ => intro _; simp [bgsMerklePairM]
  | cons_cons l r rest ih =>
    intro acc
    unfold bgsMerklePairM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsMerkle, queryTag_wireCircuit]; decide
    · intro _; exact ih _ _

theorem onlyQueries_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerkleReduceM pos rem k idx cur auth) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro k idx cur auth
    unfold bgsMerkleReduceM
    exact onlyQueries_bind (onlyQueries_bgsMerklePairM _ _ _ _ _) fun _ => ih _ _ _ _

theorem onlyQueries_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OnlyQueries (fun q => queryTag q < 2) (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  exact onlyQueries_bind (onlyQueries_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (onlyQueries_bgsBuildMiddleRoundsM _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_bgsMerkleReduceM _ _ _ _ _ _) fun _ =>
          onlyQueries_pure _ _

theorem onlyQueries_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2) (htChainM layer tree leaf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [htChainM]
  | succ steps ih =>
    intro start nd
    unfold htChainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireF, queryTag_wireCircuit]; decide
    · intro ans; exact ih (start + 1) (chainRed start ans)

theorem onlyQueries_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafOneChainM layer tree lf ch digs sd) := by
  unfold htLeafOneChainM
  cases digs with
  | none => exact onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | some _ =>
    exact onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc
    unfold htLeafPairsM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
    · intro _
      dsimp only
      split_ifs
      · exact onlyQueries_bind (onlyQueries_htLeafOneChainM _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (onlyQueries_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
      · exact onlyQueries_bind (onlyQueries_htLeafOneChainM _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (onlyQueries_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _

theorem onlyQueries_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafM skSeed layer tree lf digs) := by
  unfold htLeafM
  apply onlyQueries_bind (onlyQueries_htLeafPairsM _ _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide
  · intro _; exact onlyQueries_pure _ _

theorem onlyQueries_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : WotsDigits) :
    ∀ rem midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafSkipPairsM skSeed layer tree lf nPairs digs rem midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [htLeafSkipPairsM]
  | succ rem ih =>
    intro midsAcc
    unfold htLeafSkipPairsM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
    · intro _
      dsimp only
      split_ifs
      · exact onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
            onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ =>
              onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
      · exact onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
            onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ =>
            onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
      · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
          onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _

theorem onlyQueries_htLeafSkipM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafSkipM skSeed layer tree lf digs) :=
  onlyQueries_htLeafSkipPairsM skSeed layer tree lf ((htL layer + 1) / 2) digs _ []

theorem onlyQueries_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries (fun q => queryTag q < 2) (htPadLeafM skSeed layer tree lf) := by
  unfold htPadLeafM
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
  · intro _; rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide

theorem onlyQueries_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node) :
    ∀ h base,
      OnlyQueries (fun q => queryTag q < 2)
        (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h base) := by
  intro h
  induction h with
  | zero =>
    intro base
    unfold htSubtreeM
    split_ifs
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_htPadLeafM _ _ _ _) fun _ => onlyQueries_pure _ _
  | succ h ih =>
    intro base
    unfold htSubtreeM
    apply onlyQueries_bind (ih base)
    intro _
    apply onlyQueries_bind (ih (base + 2 ^ h))
    intro _
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _; split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LeavesM skSeed rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc
    unfold buildL3LeavesM
    dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
    · exact onlyQueries_bind (onlyQueries_htPadLeafM _ _ _ _) fun _ => ih _

theorem onlyQueries_htMerklePairL3M (h : Nat) :
    ∀ idx cur acc, OnlyQueries (fun q => queryTag q < 2) (htMerklePairL3M h idx cur acc) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [htMerklePairL3M]
  | singleton _ => intro _; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro acc
    unfold htMerklePairL3M
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _; exact ih _ _

theorem onlyQueries_buildL3LevelsM :
    ∀ rem h cur acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LevelsM rem h cur acc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro h cur acc
    unfold buildL3LevelsM
    exact onlyQueries_bind (onlyQueries_htMerklePairL3M _ _ _ _) fun _ => ih _ _ _

private theorem onlyQueries_padJoin (idx k : Nat) (a b : Node) :
    OnlyQueries (fun q => queryTag q < 2) (hQuery (wireH 3 0 idx k a b)) := by
  rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide

theorem onlyQueries_searchL3NonzeroM (d a b : Node) (wanted : Nat) :
    ∀ n t, OnlyQueries (fun q => queryTag q < 2) (searchL3NonzeroM d a b wanted n t) := by
  intro n; induction n with
  | zero => intro t; exact onlyQueries_pure _ _
  | succ n ih =>
    intro t; rw [searchL3NonzeroM_succ_eq]
    refine onlyQueries_bind (onlyQueries_padJoin _ _ _ _) fun x =>
      onlyQueries_bind (onlyQueries_padJoin _ _ _ _) fun y => ?_
    split
    · exact onlyQueries_pure _ _
    · exact ih _

theorem onlyQueries_searchL3SpineM (hp : L3Heap) :
    OnlyQueries (fun q => queryTag q < 2) (searchL3SpineM hp) := by
  rw [searchL3SpineM_eq]; split
  · exact onlyQueries_pure _ _
  · exact onlyQueries_searchL3NonzeroM _ _ _ _ _ _

theorem onlyQueries_buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    OnlyQueries (fun q => queryTag q < 2) (buildL3HeapM skSeed computeRoot) := by
  unfold buildL3HeapM
  refine onlyQueries_bind (onlyQueries_buildL3LeavesM _ _ _) fun _ =>
    onlyQueries_bind (onlyQueries_buildL3LevelsM _ _ _ _) fun _ =>
    onlyQueries_bind (onlyQueries_searchL3SpineM _) fun r => ?_
  cases r with
  | exhausted => exact onlyQueries_pure _ _
  | found w =>
    refine onlyQueries_bind ?_ (fun _ => onlyQueries_pure _ _)
    cases computeRoot
    · exact onlyQueries_pure _ _
    · exact onlyQueries_padJoin ..

/-! ### Stopped top search in the shared random oracle -/

theorem onlyQueries_ordinaryL3BuildM (seed : BitVec 128) :
    OnlyQueries (fun q => queryTag q < 2) (ordinaryL3BuildM seed) :=
  onlyQueries_bind (onlyQueries_buildL3LeavesM _ _ _) fun _ =>
    onlyQueries_bind (onlyQueries_buildL3LevelsM _ _ _ _) fun _ => onlyQueries_pure _ _

/-- Local copy of the constant expectation (the library lemma is not imported here). -/
theorem ev_const_pc {α : Type} (m : ProbComp α) (c : ENNReal) :
    expectedValue m (fun _ => c) = c := by
  unfold expectedValue
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, show Pr[⊥ | m] = 0 by simp, tsub_zero, one_mul]

private theorem one_div_256_eq : (1/256 : ENNReal) = ENNReal.ofReal (1/256 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

private abbrev q6 (a d : Node) (s : Nat) := wireH 3 0 3 6 a (d ^^^ BitVec.ofNat 129 s)
private abbrev q7 (b x : Node) := wireH 3 0 1 7 b x

private def padTrial (d a b : Node) (t : Nat) : OracleComp HashSpec L3Spine := do
  let x ← hQuery (q6 a d t)
  let y ← hQuery (q7 b (merkleNodeOf x))
  pure ⟨t, d ^^^ BitVec.ofNat 129 t, merkleNodeOf x, merkleNodeOf y⟩

private theorem padTrial_succ (d a b : Node) (wanted fuel t : Nat) :
    searchL3NonzeroM d a b wanted (fuel+1) t =
      padTrial d a b t >>= fun w => if w.right.toNat % 256 = wanted then pure (.found w)
        else searchL3NonzeroM d a b wanted fuel (t+1) := by
  simp only [searchL3NonzeroM, padTrial, bind_assoc, pure_bind]

private theorem compBlocks_padTrial (h : Hash) (d a b : Node) (t : Nat) :
    compBlocks h (padTrial d a b t) = 2 := by
  simp only [padTrial, q6, q7, compBlocks_bind, compBlocks_hQuery, blocks_wireH, compBlocks_pure]

private theorem pad_word (i k : Nat) (a b : Node) (j : Nat) (hj : j < 8) :
    unpackWord (wireH 3 0 i k a b).2 j =
      (if j = 0 then packHdr0 TAG_CIRCUIT KIND_H_HT 3 i k 0 (hiMaskOf [a,b])
       else if j = 1 then 0 else nodesPayloadWord [a,b] (j-2)) := by
  unfold wireH wireCircuit
  rw [query_word _ _ _ (by simpa using hj)] <;> rfl

private theorem pad_right_inj (i k : Nat) (a : Node) :
    Function.Injective (wireH 3 0 i k a) := by
  intro x y e
  have hw := fun j (hj : j < 8) =>
    (pad_word i k a x j hj).symm.trans ((congrArg (fun q : Query => unpackWord q.2 j) e).trans
      (pad_word i k a y j hj))
  apply node_eq_of_parts
  · exact hw 4 (by decide)
  · exact hw 5 (by decide)
  · have h := congrArg BitVec.toNat (hw 0 (by decide))
    have hbit (b : Node) : nodeHiBit b ≤ 1 := by unfold nodeHiBit; split <;> decide
    have hax := hbit a; have hxx := hbit x; have hy := hbit y
    simp [packHdr0, hiMaskOf, TAG_CIRCUIT, KIND_H_HT, BitVec.toNat_ofNat, List.zipIdx_cons] at h
    omega

private theorem pad_ne (a d b x : Node) (s : Nat) : q6 a d s ≠ q7 b x := by
  intro e
  have h := congrArg (fun q : Query => (unpackWord q.2 0).toNat) e
  simp only [q6, q7, pad_word _ _ _ _ 0 (by decide), if_pos rfl, packHdr0, BitVec.toNat_ofNat] at h
  norm_num [TAG_CIRCUIT, KIND_H_HT] at h
  omega

private theorem tweak_inj (d : Node) {s t : Nat} (hs : s < TOP_TRIALS) (ht : t < TOP_TRIALS)
    (e : d ^^^ BitVec.ofNat 129 s = d ^^^ BitVec.ofNat 129 t) : s = t := by
  have h : BitVec.ofNat 129 s = BitVec.ofNat 129 t := by
    simpa [← BitVec.xor_assoc] using congrArg (fun x : Node => d ^^^ x) e
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h'; unfold TOP_TRIALS at hs ht; omega

/-- A cache reachable on an ordinary run has a consistent deterministic trace.
Only addresses on that trace can have become occupied. -/
private theorem trace_cover {α : Type} (oa : OracleComp HashSpec α) (c : RCache)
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

private structure PadInv (d a b : Node) (t : Nat) (seen : Finset Node) (c : RCache) : Prop where
  first : ∀ s, t ≤ s → s < TOP_TRIALS → c (q6 a d s) = none
  last : ∀ p, p ∉ seen → c (q7 b p) = none
  card : seen.card ≤ t

private theorem pad_start (seed : BitVec 128) (x : L3Heap × RCache)
    (hx : x ∈ support (roRun (ordinaryL3BuildM seed) ∅)) :
    PadInv ((x.1.level 6).getD 7 0) ((x.1.level 6).getD 6 0) ((x.1.level 7).getD 2 0)
      1 {((x.1.level 7).getD 3 0)} x.2 := by
  obtain ⟨h, _, hv, hc⟩ := trace_cover _ _ _ hx
  have H : (∀ v, wireH 3 0 3 6 (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 6).getD 6 0) v ∈
        queryTrace h (ordinaryL3BuildM seed) → v = (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 6).getD 7 0)) ∧
      (∀ v, q7 (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 7).getD 2 0) v ∈
        queryTrace h (ordinaryL3BuildM seed) → v = (((evalWithAnswerFn h (ordinaryL3BuildM seed)).level 7).getD 3 0)) :=
    ordinaryL3_trace_sites h seed
  rw [hv] at H
  constructor
  · intro s hs hR; apply hc _ rfl; intro hm
    have he := H.1 _ hm
    have ht := tweak_inj ((x.1.level 6).getD 7 0) (s := s) (t := 0) hR (by decide) (by simpa using he)
    omega
  · intro p hp; apply hc _ rfl; intro hm; exact hp (Finset.mem_singleton.mpr (H.2 _ hm))
  · simp

private theorem cache_keep {q : Query} {c : RCache} {v : BitVec 256 × RCache}
    (hv : v ∈ support ((HashSpec.randomOracle q).run c)) {r : Query} (hr : r ≠ q) :
    v.2 r = c r := by
  rcases mem_support_ro q c v hv with ⟨_,e⟩ | ⟨_,e⟩
  · rw [e]
  · rw [e, QueryCache.cacheQuery_of_ne] <;> assumption

private theorem pad_next {d a b : Node} {t : Nat} {seen : Finset Node} {c : RCache}
    (hi : PadInv d a b t seen c) (ht : t < TOP_TRIALS) (x : L3Spine × RCache)
    (hx : x ∈ support (roRun (padTrial d a b t) c)) :
    PadInv d a b (t+1) (insert x.1.parent seen) x.2 := by
  classical
  simp only [padTrial, roRun_bind, roRun_hQuery, support_bind, Set.mem_iUnion,
    exists_prop, roRun_pure, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨y, hy, v, hv, rfl⟩ := hx
  constructor
  · intro s hs hR
    rw [cache_keep hv (pad_ne _ _ _ _ _), cache_keep hy]
    · exact hi.first s (by omega) hR
    · intro he; have := tweak_inj d hR ht (pad_right_inj _ _ _ he); omega
  · intro p hp
    simp only [Finset.mem_insert, not_or] at hp
    rw [cache_keep hv (fun he => hp.1 (pad_right_inj _ _ _ he)), cache_keep hy (Ne.symm (pad_ne _ _ _ _ _))]
    exact hi.last p hp.2
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hi.card 1)

noncomputable def padP : ℝ := (padPN : ℝ) / padPD
private noncomputable def pointR : ℝ := (padPointN : ℝ) / padPointD

private theorem padP_bounds : 0 ≤ padP ∧ padP ≤ 1 := by
  norm_num [padP, padPN, padPD, padPointN, padPointD]

private theorem nat_ratio (a b : Nat) (hb : 0 < b) :
    (a : ENNReal) / (b : ENNReal) = ENNReal.ofReal ((a : ℝ) / (b : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Uniform raw answers with an assigned Merkle label inject into the three
unused fields: eight bits, the upper-digit quotient by 167, and 64 bits. -/
private theorem pad_point (p : Node) :
    Pr[fun u : BitVec 256 => merkleNodeOf u = p | ($ᵗ BitVec 256 : ProbComp _)] ≤
      ENNReal.ofReal pointR := by
  classical
  let code (u : {x : BitVec 256 // merkleNodeOf x = p}) :
      Fin 256 × Fin (2^64 / 167 + 1) × Fin (2^64) :=
    (⟨u.1.toNat / 2^120 % 256, Nat.mod_lt _ (by decide)⟩,
     ⟨u.1.toNat / 2^128 % 2^64 / 167, by omega⟩,
     ⟨u.1.toNat / 2^192, by have := u.1.isLt; omega⟩)
  have hin : Function.Injective code := by
    intro x y h; apply Subtype.ext; apply BitVec.toNat_injective
    have he0 := congrArg (fun v : Fin 256 × Fin (2^64/167+1) × Fin (2^64) => v.1.val) h
    have he1 := congrArg (fun v : Fin 256 × Fin (2^64/167+1) × Fin (2^64) => v.2.1.val) h
    have he2 := congrArg (fun v : Fin 256 × Fin (2^64/167+1) × Fin (2^64) => v.2.2.val) h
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
    have hmx := Nat.mod_add_div (x.1.toNat / 2^128 % 2^64) 167
    have hmy := Nat.mod_add_div (y.1.toNat / 2^128 % 2^64) 167
    omega
  have hc := Fintype.card_le_of_injective code hin
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  rw [probEvent_uniformSample, ← Fintype.card_subtype, Fintype.card_bitVec]
  calc _ ≤ ((256*((2^64/167+1)*2^64) : Nat) : ENNReal) / ((2^256 : Nat) : ENNReal) :=
              ENNReal.div_le_div_right (by exact_mod_cast hc) _
       _ ≤ _ := by
              rw [nat_ratio _ _ (by decide)]
              exact ENNReal.ofReal_le_ofReal (by norm_num [pointR, padPointN, padPointD])

private theorem pad_seen (seen : Finset Node) :
    Pr[fun u : BitVec 256 => merkleNodeOf u ∈ seen | ($ᵗ BitVec 256 : ProbComp _)] ≤
      (seen.card : ENNReal) * ENNReal.ofReal pointR := by
  classical
  induction seen using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    simp only [Finset.mem_insert, Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact (probEvent_or_le _ _ _).trans ((add_le_add (pad_point p) ih).trans_eq (add_comm _ _))

private theorem pad_byte (w : Nat) (hw : w < 256) :
    Pr[fun u : BitVec 256 => (merkleNodeOf u).toNat % 256 = w | ($ᵗ BitVec 256 : ProbComp _)] =
      1 / 256 := by
  classical
  have byte (x : BitVec 256) : (merkleNodeOf x).toNat % 256 = x.toNat % 256 := by
    simp [merkleNodeOf_toNat, BitVec.extractLsb', Nat.shiftRight_eq_div_pow] <;> omega
  simp_rw [byte]
  let e : {x : BitVec 256 // x.toNat % 256 = w} ≃ Fin (2^248) := {
    toFun := fun x => ⟨x.1.toNat / 256, by have := x.1.isLt; omega⟩
    invFun := fun k => ⟨BitVec.ofNat 256 (k.val * 256 + w), by
      have := k.isLt; rw [BitVec.toNat_ofNat]; omega⟩
    left_inv := fun x => by
      apply Subtype.ext; apply BitVec.toNat_injective
      have := x.2; have := x.1.isLt; simp only [BitVec.toNat_ofNat]; omega
    right_inv := fun k => by
      apply Fin.ext; have := k.isLt; simp only [BitVec.toNat_ofNat]; omega }
  rw [probEvent_uniformSample, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_fin, Fintype.card_bitVec]
  rw [nat_ratio (2^248) (2^256) (by decide), one_div_256_eq]
  congr 1; norm_num

private noncomputable def indE (P : Prop) [Decidable P] : ENNReal := if P then 1 else 0

/-- Bound the miss even conditional on the entire stopped prefix. A cached
second join is allowed to miss with probability one. Only its input, the fresh
first reduction, is counted against the old parent labels. -/
private theorem trial_miss {d a b : Node} {t w : Nat} {seen : Finset Node} {c : RCache}
    (hi : PadInv d a b t seen c) (ht : t < TOP_TRIALS) (hw : w < 256) :
    expectedValue (roRun (padTrial d a b t) c) (fun x => indE (x.1.right.toNat % 256 ≠ w)) ≤
      ENNReal.ofReal (1-padP) := by
  classical
  simp only [padTrial, roRun_bind, roRun_hQuery, ev_bind, roRun_pure, ev_pure]
  rw [expectedValue_ro_fresh _ _ (hi.first t le_rfl ht)]
  let unif := ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  have hbase : (255/256 : ENNReal) = ENNReal.ofReal (255/256 : ℝ) := nat_ratio 255 256 (by decide)
  have hbyte : (1/256 : ENNReal) = ENNReal.ofReal (1/256 : ℝ) := one_div_256_eq
  calc _ ≤ expectedValue unif (fun u => (255/256 : ENNReal) + indE (merkleNodeOf u ∈ seen) * (1/256)) := by
            apply expectedValue_mono; intro u
            by_cases hp : merkleNodeOf u ∈ seen
            · simp only [indE, hp, if_true, one_mul]
              have he : (255/256 : ENNReal) + 1/256 = 1 := by
                rw [hbase, hbyte, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
              rw [he]; apply expectedValue_le_of_support
              intro v _; split <;> simp
            · have hf : (c.cacheQuery (q6 a d t) u) (q7 b (merkleNodeOf u)) = none := by
                rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm (pad_ne _ _ _ _ _))]
                exact hi.last _ hp
              rw [expectedValue_ro_fresh _ _ hf]
              simp only [hp, indE, if_false, zero_mul, add_zero, expectedValue_ite_one]
              rw [probEvent_not_uniform, pad_byte w hw]
              apply tsub_le_iff_right.mpr
              rw [hbase, hbyte, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num
       _ ≤ (255/256 : ENNReal) + (32769 * ENNReal.ofReal pointR) * (1/256) := by
            rw [expectedValue_add, ev_const_pc unif (255/256 : ENNReal), expectedValue_mul_const]
            unfold indE
            rw [expectedValue_ite_one]
            have hc : seen.card ≤ 32769 := hi.card.trans (by unfold TOP_TRIALS at ht; omega)
            have hE : (seen.card : ENNReal) ≤ 32769 := by exact_mod_cast hc
            exact add_le_add le_rfl (mul_le_mul' ((pad_seen seen).trans (mul_le_mul' hE le_rfl)) le_rfl)
       _ = ENNReal.ofReal (1-padP) := by
            have hn : (32769 : ENNReal) = ENNReal.ofReal 32769 := by simp
            rw [hbase, hbyte, hn, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by unfold pointR; positivity),
              ← ENNReal.ofReal_add (by norm_num) (by unfold pointR; positivity)]
            congr 1 <;> norm_num [pointR, padP, padPointN, padPointD, padPN, padPD]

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

private noncomputable def exhaustE {α : Type} : PadResult α → ENNReal
  | .exhausted => 1
  | .found _ => 0

/-- Bellman bound for the actual finite scan. The first inequality prices
the last miss as two blocks. The second counts only exhaustion. -/
private theorem scan_bounds (d a b : Node) (w : Nat) (hw : w < 256)
    (z : ENNReal) (G : ℝ) (hg : 1 ≤ G)
    (hstep : z^2 * ENNReal.ofReal (1+(1-padP)*(G-1)) ≤ ENNReal.ofReal G) :
    ∀ fuel t, t+fuel ≤ TOP_TRIALS → ∀ seen c, PadInv d a b t seen c →
      V z (searchL3NonzeroM d a b w fuel t) c ≤ ENNReal.ofReal G ∧
      expectedValue (roRun (searchL3NonzeroM d a b w fuel t) c) (fun x => exhaustE x.1) ≤
        ENNReal.ofReal (1-padP)^fuel := by
  classical
  have hp0 := sub_nonneg.mpr padP_bounds.2
  have hG0 := sub_nonneg.mpr hg
  have h1G : 1 ≤ ENNReal.ofReal G := by simpa using ENNReal.ofReal_le_ofReal hg
  intro fuel; induction fuel with
  | zero =>
    intro t _ seen c hi
    simpa only [searchL3NonzeroM, V_pure, roRun_pure, ev_pure, exhaustE, pow_zero] using And.intro h1G le_rfl
  | succ n ih =>
    intro t hb seen c hi
    have ht : t < TOP_TRIALS := by omega
    let p := padTrial d a b t
    have hM := trial_miss hi ht hw
    have step (x : L3Spine × RCache) (hx : x ∈ support (roRun p c)) :=
      ih (t+1) (by omega) _ _ (pad_next hi ht x hx)
    simp only [padTrial_succ]
    constructor
    · rw [V_bind_fixed z p _ c 2 (fun h => compBlocks_padTrial h d a b t)]
      refine le_trans (mul_le_mul' le_rfl ?_) hstep
      calc _ ≤ expectedValue (roRun p c) (fun x =>
                  1 + indE (x.1.right.toNat % 256 ≠ w) * ENNReal.ofReal (G-1)) := by
                apply expectedValue_mono_of_support; intro x hx
                by_cases e : x.1.right.toNat % 256 = w
                · simp [e, indE]
                · simp only [e, if_false, ne_eq, not_false_eq_true, indE, if_true, one_mul]
                  have he : 1 + ENNReal.ofReal (G-1) = ENNReal.ofReal G := by
                    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hG0]; congr 1; ring
                  rw [he]; exact (step x hx).1
           _ ≤ 1 + ENNReal.ofReal (1-padP) * ENNReal.ofReal (G-1) := by
                rw [expectedValue_add, ev_const_pc (roRun p c) (1 : ENNReal), expectedValue_mul_const]
                exact add_le_add le_rfl (mul_le_mul' hM le_rfl)
           _ = _ := by rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_one,
                            ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hp0 hG0)]
    · rw [roRun_bind, ev_bind]
      calc _ ≤ expectedValue (roRun p c) (fun x =>
                  indE (x.1.right.toNat % 256 ≠ w) * ENNReal.ofReal (1-padP)^n) := by
                apply expectedValue_mono_of_support; intro x hx
                by_cases e : x.1.right.toNat % 256 = w
                · simp [e, indE, exhaustE]
                · simpa [e, indE] using (step x hx).2
           _ ≤ _ := by rw [expectedValue_mul_const, pow_succ']; exact mul_le_mul' hM le_rfl

/-- Exact geometric factor for join price u = z². The Bellman equation is
used as a supersolution on every finite prefix (the terminal payoff is 1). -/
noncomputable def padGeo (u : ℝ) : ℝ := padP*u / (1-(1-padP)*u)

private theorem one_le_padGeo {r : ℝ} (hr : 1 ≤ r)
    (hd : 0 < 1-(1-padP)*r^2) : 1 ≤ padGeo (r^2) := by
  unfold padGeo; apply (le_div_iff₀ hd).2
  nlinarith [sq_nonneg (r-1)]

private theorem geo_price {a g : Nat} (h : geoOK a g)
    (hd : 0 < 1-(1-padP)*(baseR a)^2) : padGeo ((baseR a)^2) ≤ priceR g := by
  unfold geoOK at h
  unfold padGeo; apply (div_le_iff₀ hd).2
  have hcast : ((a^2 * ((padPD - padPN)*g + padPN*priceDen) : Nat) : ℝ) ≤
      ((baseDen^2 * padPD*g : Nat) : ℝ) := by exact_mod_cast h
  norm_num [baseR, priceR, padP, baseDen, priceDen, padPD, padPN, padPointN, padPointD,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_add] at hcast ⊢
  nlinarith only [hcast]

private theorem geo_step {z : ENNReal} {r : ℝ} (hz : z ≤ ENNReal.ofReal r)
    (hr : 0 ≤ r) (hd : 0 < 1-(1-padP)*r^2) :
    z^2 * ENNReal.ofReal (1+(1-padP)*(padGeo (r^2)-1)) ≤ ENNReal.ofReal (padGeo (r^2)) := by
  have hG : padGeo (r^2) * (1-(1-padP)*r^2) = padP * r^2 := by
    unfold padGeo; exact div_mul_cancel₀ _ hd.ne'
  have he : r^2 * (1+(1-padP)*(padGeo (r^2)-1)) = padGeo (r^2) := by
    linear_combination (-1 : ℝ) * hG
  refine (mul_le_mul' (pow_le_pow_left' hz 2) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg _), he]

private theorem spine_bounds (seed : BitVec 128) (x : L3Heap × RCache)
    (hx : x ∈ support (roRun (ordinaryL3BuildM seed) ∅))
    (z : ENNReal) (G : ℝ) (hg : 1 ≤ G)
    (hstep : z^2 * ENNReal.ofReal (1+(1-padP)*(G-1)) ≤ ENNReal.ofReal G) :
    V z (searchL3SpineM x.1) x.2 ≤ ENNReal.ofReal G ∧
    expectedValue (roRun (searchL3SpineM x.1) x.2) (fun y => exhaustE y.1) ≤
        ENNReal.ofReal (1-padP)^(TOP_TRIALS-1) := by
  by_cases e : x.1.topRight.toNat % 256 = x.1.topLeft.toNat % 256
  · rw [searchL3SpineM_eq, if_pos e]
    simp only [V_pure, roRun_pure, ev_pure, exhaustE]
    exact ⟨by simpa using ENNReal.ofReal_le_ofReal hg, zero_le⟩
  · rw [searchL3SpineM_eq, if_neg e]
    exact scan_bounds _ _ _ _ (Nat.mod_lt _ (by decide)) z G hg hstep (TOP_TRIALS-1) 1
        (by decide) _ _ (pad_start seed x hx)

abbrev rootBlocks (root : Bool) : Nat := if root then 1 else 0

theorem compBlocks_finishL3_le (h : Hash) (hp : L3Heap) (root : Bool) (r : PadResult L3Spine) :
    compBlocks h (finishL3 hp root r) ≤ rootBlocks root := by
  rw [← oracleCost_blocks, cost_finishL3]
  cases root <;> cases r <;> simp [l3CommitCharge, rootBlocks]

/-- At the exact real base r (take z = ofReal r), the factor for both
programs is p r² / (1 - (1-p) r²). A larger rational r may be substituted. -/
theorem V_build_geometric {z : ENNReal} {r : ℝ} (hz : z ≤ ENNReal.ofReal r) (hz1 : 1 ≤ z)
    (hr : 1 ≤ r) (hd : 0 < 1-(1-padP)*r^2) (seed : BitVec 128) (root : Bool) :
    V z (buildL3HeapM seed root) ∅ ≤ z^(392638 + rootBlocks root) * ENNReal.ofReal (padGeo (r^2)) := by
  have h1 := one_le_padGeo hr hd
  rw [buildL3HeapM_eq]
  refine (V_bind_le z _ _ ∅ (ENNReal.ofReal (padGeo (r^2)) * z^(rootBlocks root)) ?_).trans ?_
  · intro x hx
    refine (V_bind_le z _ _ _ (z^(rootBlocks root)) ?_).trans ?_
    · intro y _
      exact V_of_compBlocks_le z hz1 _ _ (fun h => compBlocks_finishL3_le h x.1 root y.1) _
    · exact mul_le_mul' (spine_bounds seed x hx z _ h1 (geo_step hz (zero_le_one.trans hr) hd)).1 le_rfl
  · have hc := V_of_compBlocks_le z hz1 (ordinaryL3BuildM seed) 392638
        (fun h => (compBlocks_ordinaryL3 h seed).le) ∅
    rw [pow_add z 392638 (rootBlocks root)]
    exact (mul_le_mul' hc le_rfl).trans_eq (by ac_rfl)

theorem V_build_pilot {z : ENNReal} {a g : Nat} (hz : z ≤ ENNReal.ofReal (baseR a)) (hz1 : 1 ≤ z)
    (ha : 1 ≤ baseR a) (hd : 0 < 1-(1-padP)*(baseR a)^2) (hg : geoOK a g)
    (seed : BitVec 128) (root : Bool) :
    V z (buildL3HeapM seed root) ∅ ≤ z^(392638 + rootBlocks root) * ENNReal.ofReal (priceR g) :=
  (V_build_geometric hz hz1 ha hd seed root).trans (mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (geo_price hg hd)))

theorem V_keygenIdeal_pilot (sk : SecretKey) : V zKey (keygenIdeal sk) ∅ ≤ 61772 := by
  have hb := V_build_pilot zKey_base_le one_le_zKey (by norm_num [baseR, keyBaseN, baseDen])
    (by norm_num [baseR, keyBaseN, baseDen, padP, padPD, padPN, padPointN, padPointD])
    keyGeo_ok (skSeedOf sk) true
  rw [keygenIdeal_eq]
  refine (V_bind_le zKey _ _ ∅ 1 (fun x _ => by
    rcases x with ⟨r,c⟩; rcases r with _ | ⟨hp,raw⟩ <;> simp [keyOutput])).trans ?_
  rw [mul_one]
  refine hb.trans ((mul_le_mul' key_fixed_price le_rfl).trans ?_)
  rw [← ENNReal.ofReal_mul (by unfold priceR; positivity)]
  calc _ ≤ ENNReal.ofReal 61772 := ENNReal.ofReal_le_ofReal (by
         have hd : 0 < (priceDen : ℝ) := by norm_num [priceDen]
         have h : (keyFixedN : ℝ) * keyGeoN < 61772 * (priceDen : ℝ)^2 := by exact_mod_cast keyTotal_ok
         unfold priceR
         rw [div_mul_div_comm, ← pow_two]
         exact ((div_lt_iff₀ (pow_pos hd 2)).2 h).le)
       _ = _ := by simp

def padFound : PadResult L3Spine → Bool
  | .exhausted => false
  | .found _ => true

/-- The structural gate shared by every message and both signers: the ordinary build
followed by the stopped search (the same queries as the start of either program). -/
def padOK (seed : BitVec 128) : OracleComp HashSpec Bool :=
  ordinaryL3BuildM seed >>= fun hp => padFound <$> searchL3SpineM hp

theorem eval_padOK (h : Hash) (seed : BitVec 128) :
    evalWithAnswerFn h (padOK seed) = padFound (l3SearchResult h seed) := by
  unfold padOK
  rw [evalWithAnswerFn_bind, eval_ordinaryL3BuildM, evalWithAnswerFn_map, eval_searchL3SpineM_ordinary]

theorem onlyQueries_padOK (seed : BitVec 128) :
    OnlyQueries (fun q => queryTag q < 2) (padOK seed) :=
  onlyQueries_bind (onlyQueries_ordinaryL3BuildM seed) fun _ => by
    rw [map_eq_bind_pure_comp]
    exact onlyQueries_bind (onlyQueries_searchL3SpineM _) fun _ => onlyQueries_pure _ _

theorem prob_pad_exhausted (seed : BitVec 128) :
    Pr[= false | withRandomOracle (padOK seed)] ≤ ENNReal.ofReal ((1/2 : ℝ)^184) := by
  have htail : (1-padP)^(TOP_TRIALS-1) ≤ (1/2 : ℝ)^184 := by
    have hp : 1/257 ≤ padP := by norm_num [padP,padPN,padPD,padPointD,padPointN]
    have h178 : (256/257 : ℝ)^178 ≤ 1/2 := by norm_num
    calc _ ≤ (256/257 : ℝ)^(TOP_TRIALS-1) :=
            pow_le_pow_left₀ (sub_nonneg.mpr padP_bounds.2) (by linarith) _
         _ ≤ (256/257 : ℝ)^(178*184) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) padTail_ok.2.2
         _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h178 _
  have hz : (1 : ENNReal)^2 * ENNReal.ofReal (1 + (1-padP)*(1-1)) ≤ ENNReal.ofReal 1 := by simp
  rw [← probEvent_eq_eq_probOutput, ← expectedValue_ite_one,
    withRandomOracle, StateT.run'_eq]
  change expectedValue (Prod.fst <$> roRun (padOK seed) ∅) _ ≤ _
  unfold padOK
  rw [ev_map, roRun_bind, ev_bind]
  refine (expectedValue_le_of_support fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal htail)
  rw [roRun_map, ev_map]
  have hh := (spine_bounds seed x hx 1 1 le_rfl hz).2
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr padP_bounds.2)] at hh
  refine le_trans (expectedValue_mono _ fun y => ?_) hh
  rcases y with ⟨r, c'⟩
  cases r <;> simp [exhaustE, padFound]

/-! ### 2. Exact Block Counts for `bgsSignFtsM` and `signHtLayerM` -/

abbrev BGS_SIGN_BLOCKS : Nat := 573470

def htLeafBlocks : Nat → Nat
  | 2 => 1130
  | _ => 941

def htSibCost : Nat → Nat
  | 0 => 941
  | 1 => 941
  | 2 => 1130
  | _ => 0

def htTreeCost : Nat → Nat
  | 0 => 933777
  | 1 => 933777
  | 2 => 577940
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
  if ri = 11 then 157 else if ri = 0 then 209 else 207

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
      compBlocks h (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) = rem * (256 * 207) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro nextRoots edgesAcc hrem
    have hri : rem + 1 < 12 := by omega
    have hcb := (compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat (rem + 1) 256 (gd.owner (rem + 1))
      (gd.leaf (rem + 1)) nextRoots gd hri 256 [] none []).1
    have hob : bgsOwnerBlocks (rem + 1) = 207 := by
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

end ShrincsGolfCandidate.M167_2832.Budgets
