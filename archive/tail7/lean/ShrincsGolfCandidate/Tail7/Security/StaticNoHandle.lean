import ShrincsGolfCandidate.Tail7.Security.StaticSwap

/-!
# Tail7 security, package `Static` (part 2): `NoHandle` for the parent's sub-programs

`NoHandle` (every query on every answer path lacks the handle's header) for each piece of the parent's signer
and tree builder. The proofs follow the parent's `OnlyQueries` tag lemmas (`Bgs4/BudgetsQueries.lean`, section 1)
line by line, with the predicate `¬ HandleHdr` in place of a tag bound.

* The forest (`bgsSignFtsM` and below): BGS frames have kinds `3..6`, the BGS PRF has tag `1`.
* The hypertree leaves (`leafM`, `leafSkipM`, `padLeafM`, `sibLeafM`): PRF (tag `1`), `F` (kind `0`), WOTS leaf
  (kind `1`).
* Node frames: `treehashM` / `treeTopM` at a layer `≢ 3 (mod 16)`; `buildTreeCacheM` subtrees that do not contain
  the handle (all subtrees of height `≤ 5`; height `6` off node `7`; height `7` off node `3`; height `8` off
  node `1`).
* The signer's loops: `signHtLoopE` (merged layers `0..2` call `treeTopM`; layer `3` calls only `leafSkipM` and
  reads the cache) and `signTryLoopMemo` (message-hash frames, tag `3`; `H_wots` frames, tag `4`).
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind
  onlyQueries_mono onlyQueries_searchLoop)
open ShrincsGolfCandidate.Tail7

/-! ### The forest -/

theorem noHandle_bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, NoHandle (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact not_handleHdr_wireBgsGuard _ _ _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (guardRed depth start ans)

theorem noHandle_bgsGuardWithSave (pos layer owner depth nodeIdx cap : Nat) (saveE : Option Nat) (nd : Node) :
    NoHandle (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) := by
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    exact onlyQueries_bind (noHandle_bgsGuardChainM _ _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some _ =>
    exact onlyQueries_bind (noHandle_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (noHandle_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem noHandle_bgsLeafOneM (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    NoHandle (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) := by
  unfold bgsLeafOneM
  apply onlyQueries_bind (noHandle_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery]; exact not_handleHdr_wireBgsLeaf _ _ _ _ _ _ _
  · intro _; exact onlyQueries_pure _ _

theorem noHandle_bgsMergeEdgeM (pos layer owner height base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (left right : Node) (svL svR : List Node) :
    NoHandle (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR) := by
  unfold bgsMergeEdgeM
  apply onlyQueries_bind (noHandle_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind (noHandle_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery]; exact not_handleHdr_wireBgsNode _ _ _ _ _ _ _ _
  · intro _
    cases targetLeaf with
    | none => exact onlyQueries_pure _ _
    | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem noHandle_bgsOwnerSubtreeM (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    ∀ k base, NoHandle (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base) := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold bgsOwnerSubtreeM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact not_handleHdr_wireBgsPrf _ _ _ _ _ _
    · intro _
      apply onlyQueries_bind (noHandle_bgsLeafOneM _ _ _ _ _ _ _ _)
      intro _
      apply onlyQueries_bind (noHandle_bgsLeafOneM _ _ _ _ _ _ _ _)
      intro _
      exact noHandle_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _
  | succ k ih =>
    intro base
    unfold bgsOwnerSubtreeM
    apply onlyQueries_bind (ih (2 * base))
    intro _
    apply onlyQueries_bind (ih (2 * base + 1))
    intro _
    exact noHandle_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _

theorem noHandle_bgsOwnerTreeM (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    NoHandle (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) :=
  noHandle_bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw 5 0

theorem noHandle_bgsBuildLayerOwnersM (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat) :
    ∀ rem roots saved,
      NoHandle (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem roots saved) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    exact onlyQueries_bind (noHandle_bgsOwnerTreeM _ _ _ _ _ _ _) fun _ => ih _ _

theorem noHandle_bgsSignLayersM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rNext sigNodes, NoHandle (bgsSignLayersM skSeed gd rem rNext sigNodes) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsSignLayersM]
  | succ rem ih =>
    intro rNext sigNodes
    unfold bgsSignLayersM
    dsimp only
    exact onlyQueries_bind (noHandle_bgsBuildLayerOwnersM _ _ _ _ _ _ _ _ _ _ _) fun _ => ih _ _

theorem noHandle_bgsMerklePairM (pos h : Nat) :
    ∀ idx cur acc, NoHandle (bgsMerklePairM pos h idx cur acc) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton _ => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact not_handleHdr_wireBgsMerkle _ _ _ _ _ _
    · intro _; exact ih _ _

theorem noHandle_bgsMerkleReduceM (pos : Nat) :
    ∀ rem h idx cur auth, NoHandle (bgsMerkleReduceM pos rem h idx cur auth) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro h idx cur auth
    unfold bgsMerkleReduceM
    exact onlyQueries_bind (noHandle_bgsMerklePairM _ _ _ _ _) fun _ => ih _ _ _ _

theorem noHandle_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) : NoHandle (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  apply onlyQueries_bind (noHandle_bgsSignLayersM _ _ _ _ _)
  intro _
  apply onlyQueries_bind (noHandle_bgsMerkleReduceM _ _ _ _ _ _)
  intro _
  exact onlyQueries_pure _ _

/-! ### Hypertree leaves -/

theorem noHandle_chainM (layer tree leaf chain : Nat) :
    ∀ steps start nd, NoHandle (chainM layer tree leaf chain start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact not_handleHdr_wireF _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (chainRed start ans)

theorem noHandle_chainWithSave (layer tree leaf ci maxStep : Nat) (saveV : Option (Nat → Nat)) (s : Node) :
    NoHandle (chainWithSave layer tree leaf ci maxStep saveV s) := by
  unfold chainWithSave
  cases saveV with
  | none => exact onlyQueries_bind (noHandle_chainM _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some vf =>
    exact onlyQueries_bind (noHandle_chainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (noHandle_chainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem noHandle_leafM (skSeed : BitVec 128) (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) :
    NoHandle (leafM skSeed layer tree leaf saveV) := by
  unfold leafM
  dsimp only
  have hgo : ∀ pair rem ends saved,
      NoHandle (leafM.goPairs skSeed layer tree leaf saveV (htL layer) (htW layer - 1) pair rem ends saved) := by
    intro pair rem
    induction rem generalizing pair with
    | zero => intro _ _; simp [leafM.goPairs]
    | succ rem ih =>
      intro ends saved
      unfold leafM.goPairs
      apply onlyQueries_bind
      · rw [onlyQueries_hQuery]; exact not_handleHdr_wirePrfHt _ _ _ _ _
      · intro ans
        apply onlyQueries_bind (noHandle_chainWithSave _ _ _ _ _ _ _)
        intro r0
        rcases r0 with ⟨e0, sv0⟩
        by_cases hci : 2 * pair + 1 < htL layer
        · simp only [hci, ↓reduceIte]
          apply onlyQueries_bind (noHandle_chainWithSave _ _ _ _ _ _ _)
          intro r1
          rcases r1 with ⟨e1, sv1⟩
          exact ih _ _ _
        · simp only [hci, ↓reduceIte]
          exact ih _ _ _
  apply onlyQueries_bind (hgo 0 _ _ _)
  intro res
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery]; exact not_handleHdr_wireWotsLeaf _ _ _ _
  · intro _; exact onlyQueries_pure _ _

theorem noHandle_leafSkipM (skSeed : BitVec 128) (layer tree leaf : Nat) (vf : Nat → Nat) :
    NoHandle (leafSkipM skSeed layer tree leaf vf) := by
  unfold leafSkipM
  dsimp only
  have hgo : ∀ pair rem saved,
      NoHandle (leafSkipM.goPairs skSeed layer tree leaf vf (htL layer) (htW layer - 1) pair rem saved) := by
    intro pair rem
    induction rem generalizing pair with
    | zero => intro _; simp [leafSkipM.goPairs]
    | succ rem ih =>
      intro saved
      unfold leafSkipM.goPairs
      apply onlyQueries_bind
      · rw [onlyQueries_hQuery]; exact not_handleHdr_wirePrfHt _ _ _ _ _
      · intro ans
        apply onlyQueries_bind (noHandle_chainM _ _ _ _ _ _ _)
        intro m0
        by_cases hci : 2 * pair + 1 < htL layer
        · simp only [hci, ↓reduceIte]
          exact onlyQueries_bind (noHandle_chainM _ _ _ _ _ _ _) fun _ => ih _ _
        · simp only [hci, ↓reduceIte]
          exact ih _ _
  exact hgo 0 _ _

theorem noHandle_padLeafM (skSeed : BitVec 128) (layer tree leaf : Nat) :
    NoHandle (padLeafM skSeed layer tree leaf) := by
  unfold padLeafM
  refine onlyQueries_bind ?_ fun _ => ?_
  · rw [onlyQueries_hQuery]; exact not_handleHdr_wirePrfHt _ _ _ _ _
  · rw [onlyQueries_hQuery]; exact not_handleHdr_wireWotsLeaf _ _ _ _

theorem noHandle_sibLeafM (skSeed : BitVec 128) (layer tree leaf : Nat) :
    NoHandle (sibLeafM skSeed layer tree leaf) := by
  rw [sibLeafM_def]; exact noHandle_leafM _ _ _ _ _

/-! ### Node frames -/

/-- Off layer `3`, no node frame has the handle's header. -/
theorem noHandle_treehashM (skSeed : BitVec 128) {layer : Nat} (hl : layer % 16 ≠ 3) (tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    ∀ height base, NoHandle (treehashM skSeed layer tree targetLeaf saveV height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    split
    · exact onlyQueries_bind (noHandle_leafM _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
    · exact onlyQueries_bind (noHandle_padLeafM _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | succ height ih =>
    intro base
    unfold treehashM
    apply onlyQueries_bind (ih _)
    intro rL
    apply onlyQueries_bind (ih _)
    intro rR
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact not_handleHdr_wireH (fun hh => hl hh.1)
    · intro _
      cases targetLeaf with
      | none => exact onlyQueries_pure _ _
      | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem noHandle_treeTopM (skSeed : BitVec 128) {layer : Nat} (hl : layer % 16 ≠ 3) (tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    NoHandle (treeTopM skSeed layer tree targetLeaf saveV) := by
  unfold treeTopM
  apply onlyQueries_bind (noHandle_treehashM _ hl _ _ _ _ _)
  intro _
  apply onlyQueries_bind (noHandle_treehashM _ hl _ _ _ _ _)
  intro _
  cases targetLeaf with
  | none => exact onlyQueries_pure _ _
  | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem noHandle_buildTreeCacheM_zero (skSeed : BitVec 128) (layer tree base : Nat) :
    NoHandle (buildTreeCacheM skSeed layer tree 0 base) := by
  unfold buildTreeCacheM
  split_ifs
  · exact onlyQueries_bind (noHandle_leafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
  · exact onlyQueries_bind (noHandle_padLeafM _ _ _ _) fun _ => onlyQueries_pure _ _

/-- One level of the builder: both children, then the node query at height field `n`, node index `b`. -/
theorem noHandle_buildTreeCacheM_succ (skSeed : BitVec 128) (layer tree n b : Nat)
    (hL : NoHandle (buildTreeCacheM skSeed layer tree n (2 * b)))
    (hR : NoHandle (buildTreeCacheM skSeed layer tree n (2 * b + 1)))
    (hq : ¬ (layer % 16 = 3 ∧ b % 4096 = 7 ∧ n % 32 = 5)) :
    NoHandle (buildTreeCacheM skSeed layer tree (n + 1) b) := by
  unfold buildTreeCacheM
  refine onlyQueries_bind hL fun _ => onlyQueries_bind hR fun _ => onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
  rw [onlyQueries_hQuery]
  exact not_handleHdr_wireH hq

/-- Subtrees of height at most `5` (every node frame has height field `≤ 4`). -/
theorem noHandle_buildTreeCacheM_le5 (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ n b, n ≤ 5 → NoHandle (buildTreeCacheM skSeed layer tree n b) := by
  intro n
  induction n with
  | zero => intro b _; exact noHandle_buildTreeCacheM_zero _ _ _ _
  | succ n ih =>
    intro b hn
    exact noHandle_buildTreeCacheM_succ _ _ _ _ _ (ih _ (by omega)) (ih _ (by omega)) (by omega)

/-- Height `6` (root at height field `5`) at a node index other than `7`. -/
theorem noHandle_buildTreeCacheM_6 (skSeed : BitVec 128) (layer tree b : Nat) (hb : b % 4096 ≠ 7) :
    NoHandle (buildTreeCacheM skSeed layer tree 6 b) :=
  noHandle_buildTreeCacheM_succ skSeed layer tree 5 b (noHandle_buildTreeCacheM_le5 _ _ _ _ _ le_rfl)
    (noHandle_buildTreeCacheM_le5 _ _ _ _ _ le_rfl) (by omega)

/-- Height `7` at a node index other than `3` (mod `2048`): neither child is the handle's subtree. -/
theorem noHandle_buildTreeCacheM_7 (skSeed : BitVec 128) (layer tree b : Nat) (hb : b % 2048 ≠ 3) :
    NoHandle (buildTreeCacheM skSeed layer tree 7 b) :=
  noHandle_buildTreeCacheM_succ skSeed layer tree 6 b (noHandle_buildTreeCacheM_6 _ _ _ _ (by omega))
    (noHandle_buildTreeCacheM_6 _ _ _ _ (by omega)) (by omega)

/-- Height `8` at a node index other than `1` (mod `1024`). -/
theorem noHandle_buildTreeCacheM_8 (skSeed : BitVec 128) (layer tree b : Nat) (hb : b % 1024 ≠ 1) :
    NoHandle (buildTreeCacheM skSeed layer tree 8 b) :=
  noHandle_buildTreeCacheM_succ skSeed layer tree 7 b (noHandle_buildTreeCacheM_7 _ _ _ _ (by omega))
    (noHandle_buildTreeCacheM_7 _ _ _ _ (by omega)) (by omega)

/-! ### The signer's loops -/

theorem noHandle_sibNodeM (skSeed : BitVec 128) (l3Cache : MerkleTree) (layer tree sibLeaf : Nat) :
    NoHandle (sibNodeM skSeed l3Cache layer tree sibLeaf) := by
  unfold sibNodeM
  split_ifs
  · exact onlyQueries_bind (noHandle_sibLeafM _ _ _ _) fun _ => onlyQueries_pure _ _
  · exact onlyQueries_pure _ _

theorem htMerged_mod16 {layer : Nat} (h : htMerged layer = true) : layer % 16 ≠ 3 := by
  simp only [htMerged, decide_eq_true_eq] at h
  omega

/-- The signer's layer step: merged layers `0..2` build their tree (`treeTopM`, node frames off layer `3`);
    layer `3` computes only `leafSkipM` and reads its auth path from the cache. -/
theorem noHandle_htLayerSignM (skSeed : BitVec 128) (l3Cache : MerkleTree) (layer tree leaf : Nat)
    (vf : Nat → Nat) : NoHandle (htLayerSignM skSeed l3Cache layer tree leaf vf) := by
  unfold htLayerSignM
  split_ifs with hm
  · exact noHandle_treeTopM _ (htMerged_mod16 hm) _ _ _
  · exact onlyQueries_bind (noHandle_leafSkipM _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem noHandle_signHtLoopE (skSeed : BitVec 128) (l3Cache : MerkleTree) :
    ∀ rem remPos cur s1s oths auths ctrs,
      NoHandle (signHtLoopE skSeed l3Cache rem remPos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; simp [signHtLoopE]
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs
    unfold signHtLoopE
    dsimp only
    apply onlyQueries_bind (noHandle_sibNodeM _ _ _ _ _)
    intro _
    apply onlyQueries_bind (onlyQueries_searchLoop _ _ (fun _ => not_handleHdr_wireHWots _ _ _ _ _ _) _ _)
    intro found
    rcases found with _ | ⟨ctrL, vHt⟩
    · exact onlyQueries_pure _ _
    · dsimp only
      apply onlyQueries_bind (noHandle_htLayerSignM _ _ _ _ _ _)
      intro r
      rcases r with ⟨next, authL, chainsL⟩
      exact ih _ _ _ _ _ _

theorem noHandle_signTryLoopMemo (skSeed : BitVec 128) (r0 : RVal) (msg : Message) (l3Cache : MerkleTree) :
    ∀ fuel i m k, NoHandle (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; simp [signTryLoopMemo]
  | succ fuel ih =>
    intro i m k
    unfold signTryLoopMemo
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact not_handleHdr_wireHMsg _ _
    · intro ans
      split
      · exact ih _ _ _
      · rename_i gd _
        by_cases hs : memoSkip m gd.pos.toNat = true
        · rw [if_pos hs]
          exact ih _ _ _
        · rw [if_neg hs]
          apply onlyQueries_bind (noHandle_bgsSignFtsM _ _)
          intro r
          rcases r with ⟨children, fts⟩
          dsimp only
          apply onlyQueries_bind (noHandle_signHtLoopE _ _ _ _ _ _ _ _ _)
          intro htRes
          rcases htRes with l | res
          · dsimp only
            by_cases hk : k = REJ_CAP
            · rw [if_pos hk]
              exact onlyQueries_pure _ _
            · rw [if_neg hk]
              exact ih _ _ _
          · exact onlyQueries_pure _ _

end ShrincsGolfCandidate.Tail7.Security
