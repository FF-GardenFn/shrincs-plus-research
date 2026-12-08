import ShrincsGolfCandidate.Tail7.SchemeSwap

/-!
# Tail7 on the carry scheme: the programs under the swapped oracle

For a fixed oracle `h`, if Tail7's search stops at counter `c` (`winner h s = some c`), Tail7's key generation and
signer on `h` are the carry scheme's on `swapHash c h` (the signer up to the dropped byte). The `NoHandle` lemmas
for the forest, the hypertree leaves and the merged layers are derived from the earlier tail versions of this project
(`tail9/…/Tail7/Security/StaticNoHandle.lean`, Apache License 2.0) with the local `OnlyQ`; the carry scheme's own
pieces (`topTblM`, `htLayerSignG`, `signHtLoopEG`, `signTryLoopMemo` on a table, `signWithTable`) are new here.

* `TableSwap c h s`: under `swapHash c h` the carry table IS `searchedTable h s c`, as a function (`setSpine`
  writes exactly the indices the table resolves to the three spine nodes). OPEN: taken as a hypothesis here; the
  direct proof is in `SchemeSwapTable.lean` (work in progress: the kernel times out on it).
* `evalWithAnswerFn_keygenIdeal7_of_winner_swap` (the root hash of the canonical top tree under the swap),
  `evalWithAnswerFn_signIdeal7_of_winner_swap`; at `c = 0`: `evalWithAnswerFn_signIdeal7_of_winner_zero`.
-/

namespace ShrincsGolfCandidate.Tail7

/- A runaway evaluation must fail as a timeout, not exhaust the build host. -/
set_option maxHeartbeats 100000

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme

/- Kernel discipline: a failed match of two tree builds or two frames must never unfold them. -/
attribute [local irreducible] wireH canonTop topTableM topTblM treehashM
attribute [local simp] onlyQ_pure

theorem noHandle_bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, NoHandle (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireBgsGuard _ _ _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (guardRed depth start ans)

theorem noHandle_bgsGuardWithSave (pos layer owner depth nodeIdx cap : Nat) (saveE : Option Nat) (nd : Node) :
    NoHandle (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) := by
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    exact onlyQ_bind (noHandle_bgsGuardChainM _ _ _ _ _ _ _ _) (fun _ => onlyQ_pure _ _)
  | some _ =>
    exact onlyQ_bind (noHandle_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ =>
      onlyQ_bind (noHandle_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => onlyQ_pure _ _

theorem noHandle_bgsLeafOneM (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    NoHandle (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) := by
  unfold bgsLeafOneM
  apply onlyQ_bind (noHandle_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro r
  rcases r with ⟨gEnd, sv⟩
  cases rNext with
  | none => exact onlyQ_pure _ _
  | some rs =>
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireBgsLeaf _ _ _ _ _ _ _
    · intro _; exact onlyQ_pure _ _

theorem noHandle_bgsMergeEdgeM (pos layer owner height base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (left right : Node) (svL svR : List Node) :
    NoHandle (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR) := by
  unfold bgsMergeEdgeM
  apply onlyQ_bind (noHandle_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  apply onlyQ_bind (noHandle_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  apply onlyQ_bind
  · rw [onlyQ_hQuery]; exact not_handleHdr_wireBgsNode _ _ _ _ _ _ _ _
  · intro _
    cases targetLeaf with
    | none => exact onlyQ_pure _ _
    | some _ => dsimp only; split_ifs <;> exact onlyQ_pure _ _

theorem noHandle_bgsOwnerSubtreeM (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    ∀ k base, NoHandle (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base) := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold bgsOwnerSubtreeM
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireBgsPrf _ _ _ _ _ _
    · intro _
      apply onlyQ_bind (noHandle_bgsLeafOneM _ _ _ _ _ _ _ _)
      intro _
      apply onlyQ_bind (noHandle_bgsLeafOneM _ _ _ _ _ _ _ _)
      intro _
      exact noHandle_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _
  | succ k ih =>
    intro base
    unfold bgsOwnerSubtreeM
    apply onlyQ_bind (ih (2 * base))
    intro _
    apply onlyQ_bind (ih (2 * base + 1))
    intro _
    exact noHandle_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _

theorem noHandle_bgsOwnerTreeM (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    NoHandle (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) :=
  noHandle_bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw 4 0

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
    exact onlyQ_bind (noHandle_bgsOwnerTreeM _ _ _ _ _ _ _) fun _ => ih _ _

theorem noHandle_bgsSignLayersM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rNext sigNodes, NoHandle (bgsSignLayersM skSeed gd rem rNext sigNodes) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsSignLayersM]
  | succ rem ih =>
    intro rNext sigNodes
    unfold bgsSignLayersM
    dsimp only
    exact onlyQ_bind (noHandle_bgsBuildLayerOwnersM _ _ _ _ _ _ _ _ _ _ _) fun _ => ih _ _

theorem noHandle_bgsMerklePairM (pos h : Nat) :
    ∀ idx cur acc, NoHandle (bgsMerklePairM pos h idx cur acc) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton _ => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireBgsMerkle _ _ _ _ _ _
    · intro _; exact ih _ _

theorem noHandle_bgsMerkleReduceM (pos : Nat) :
    ∀ rem h idx cur auth, NoHandle (bgsMerkleReduceM pos rem h idx cur auth) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro h idx cur auth
    unfold bgsMerkleReduceM
    exact onlyQ_bind (noHandle_bgsMerklePairM _ _ _ _ _) fun _ => ih _ _ _ _

theorem noHandle_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) : NoHandle (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  apply onlyQ_bind (noHandle_bgsSignLayersM _ _ _ _ _)
  intro _
  apply onlyQ_bind (noHandle_bgsMerkleReduceM _ _ _ _ _ _)
  intro _
  exact onlyQ_pure _ _

/-! ### Hypertree leaves -/

theorem noHandle_chainM (layer tree leaf chain : Nat) :
    ∀ steps start nd, NoHandle (chainM layer tree leaf chain start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireF _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (chainRed start ans)

theorem noHandle_chainWithSave (layer tree leaf ci maxStep : Nat) (saveV : Option (Nat → Nat)) (s : Node) :
    NoHandle (chainWithSave layer tree leaf ci maxStep saveV s) := by
  unfold chainWithSave
  cases saveV with
  | none => exact onlyQ_bind (noHandle_chainM _ _ _ _ _ _ _) (fun _ => onlyQ_pure _ _)
  | some vf =>
    exact onlyQ_bind (noHandle_chainM _ _ _ _ _ _ _) fun _ =>
      onlyQ_bind (noHandle_chainM _ _ _ _ _ _ _) fun _ => onlyQ_pure _ _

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
      apply onlyQ_bind
      · rw [onlyQ_hQuery]; exact not_handleHdr_wirePrfHt _ _ _ _ _
      · intro ans
        apply onlyQ_bind (noHandle_chainWithSave _ _ _ _ _ _ _)
        intro r0
        rcases r0 with ⟨e0, sv0⟩
        by_cases hci : 2 * pair + 1 < htL layer
        · simp only [hci, ↓reduceIte]
          apply onlyQ_bind (noHandle_chainWithSave _ _ _ _ _ _ _)
          intro r1
          rcases r1 with ⟨e1, sv1⟩
          exact ih _ _ _
        · simp only [hci, ↓reduceIte]
          exact ih _ _ _
  apply onlyQ_bind (hgo 0 _ _ _)
  intro res
  apply onlyQ_bind
  · rw [onlyQ_hQuery]; exact not_handleHdr_wireWotsLeaf _ _ _ _
  · intro _; exact onlyQ_pure _ _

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
      apply onlyQ_bind
      · rw [onlyQ_hQuery]; exact not_handleHdr_wirePrfHt _ _ _ _ _
      · intro ans
        apply onlyQ_bind (noHandle_chainM _ _ _ _ _ _ _)
        intro m0
        by_cases hci : 2 * pair + 1 < htL layer
        · simp only [hci, ↓reduceIte]
          exact onlyQ_bind (noHandle_chainM _ _ _ _ _ _ _) fun _ => ih _ _
        · simp only [hci, ↓reduceIte]
          exact ih _ _
  exact hgo 0 _ _

theorem noHandle_padLeafM (skSeed : BitVec 128) (layer tree leaf : Nat) :
    NoHandle (padLeafM skSeed layer tree leaf) := by
  unfold padLeafM
  refine onlyQ_bind ?_ fun _ => ?_
  · rw [onlyQ_hQuery]; exact not_handleHdr_wirePrfHt _ _ _ _ _
  · rw [onlyQ_hQuery]; exact not_handleHdr_wireWotsLeaf _ _ _ _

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
    · exact onlyQ_bind (noHandle_leafM _ _ _ _ _) (fun _ => onlyQ_pure _ _)
    · exact onlyQ_bind (noHandle_padLeafM _ _ _ _) (fun _ => onlyQ_pure _ _)
  | succ height ih =>
    intro base
    unfold treehashM
    apply onlyQ_bind (ih _)
    intro rL
    apply onlyQ_bind (ih _)
    intro rR
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireH (fun hh => hl hh.1)
    · intro _
      cases targetLeaf with
      | none => exact onlyQ_pure _ _
      | some _ => dsimp only; split_ifs <;> exact onlyQ_pure _ _

theorem noHandle_treeTopM (skSeed : BitVec 128) {layer : Nat} (hl : layer % 16 ≠ 3) (tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    NoHandle (treeTopM skSeed layer tree targetLeaf saveV) := by
  unfold treeTopM
  apply onlyQ_bind (noHandle_treehashM _ hl _ _ _ _ _)
  intro _
  apply onlyQ_bind (noHandle_treehashM _ hl _ _ _ _ _)
  intro _
  cases targetLeaf with
  | none => exact onlyQ_pure _ _
  | some _ => dsimp only; split_ifs <;> exact onlyQ_pure _ _

/-! ### The carry signer after its table build -/

theorem htMerged_mod16 {layer : Nat} (h : htMerged layer = true) : layer % 16 ≠ 3 := by
  simp only [htMerged, decide_eq_true_eq] at h
  omega

theorem noHandle_searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (hin : ∀ c, ¬ HandleHdr (inputs c)) : ∀ fuel ctr, NoHandle (searchLoop inputs decode fuel ctr) := by
  intro fuel
  induction fuel with
  | zero => intro _; unfold searchLoop; exact onlyQ_pure _ _
  | succ fuel ih =>
    intro ctr
    unfold searchLoop
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact hin ctr
    · intro ans
      split
      · exact onlyQ_pure _ _
      · exact ih _

theorem noHandle_htLayerSignG (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (layer tree leaf : Nat)
    (vf : Nat → Nat) : NoHandle (htLayerSignG skSeed tbl layer tree leaf vf) := by
  unfold htLayerSignG
  split_ifs with hm
  · exact noHandle_treeTopM _ (htMerged_mod16 hm) _ _ _
  · exact onlyQ_bind (noHandle_leafSkipM _ _ _ _ _) fun _ => onlyQ_pure _ _

theorem noHandle_signHtLoopEG (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (tg : Nat → Nat) :
    ∀ rem remPos cur s1s oths auths ctrs,
      NoHandle (signHtLoopEG skSeed tbl tg rem remPos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; unfold signHtLoopEG; exact onlyQ_pure _ _
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs
    unfold signHtLoopEG
    dsimp only
    apply onlyQ_bind (noHandle_searchLoop _ _ (fun _ => not_handleHdr_wireHWots _ _ _ _ _ _) _ _)
    intro found
    rcases found with _ | ⟨ctrL, vHt⟩
    · exact onlyQ_pure _ _
    · dsimp only
      apply onlyQ_bind (noHandle_htLayerSignG _ _ _ _ _ _)
      intro r
      rcases r with ⟨next, authL, chainsL⟩
      exact ih _ _ _ _ _ _

theorem noHandle_signTryLoopMemo (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (r0 : RVal)
    (msg : Message) : ∀ fuel i m k, NoHandle (signTryLoopMemo skSeed tbl r0 msg fuel i m k) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; unfold signTryLoopMemo; exact onlyQ_pure _ _
  | succ fuel ih =>
    intro i m k
    unfold signTryLoopMemo
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireHMsg _ _
    · intro ans
      split
      · exact ih _ _ _
      · rename_i gd _
        by_cases hs : memoSkip m gd.pos.toNat = true
        · rw [if_pos hs]
          exact ih _ _ _
        · rw [if_neg hs]
          apply onlyQ_bind (noHandle_bgsSignFtsM _ _)
          intro r
          rcases r with ⟨children, fts⟩
          dsimp only
          apply onlyQ_bind (noHandle_signHtLoopEG _ _ _ _ _ _ _ _ _ _)
          intro htRes
          rcases htRes with l | res
          · dsimp only
            by_cases hk : k = REJ_CAP
            · rw [if_pos hk]
              exact onlyQ_pure _ _
            · rw [if_neg hk]
              exact ih _ _ _
          · exact onlyQ_pure _ _

/-- The carry signer's continuation never asks a handle-header query, whatever its table. -/
theorem noHandle_signWithTable (sk : SecretKey) (msg : Message) (rAns : BitVec 256) (tbl : TopTbl) :
    NoHandle (signWithTable sk msg rAns tbl) := by
  unfold signWithTable
  apply onlyQ_bind (noHandle_signTryLoopMemo _ _ _ _ _ _ _ _)
  intro res
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrsHt⟩
  · exact onlyQ_pure _ _
  · exact onlyQ_pure _ _

/-! ### The top table off the handle -/

/-- Every subtree of height `≤ 5`: its node frames have height field `≤ 4`. -/
theorem noHandle_topTblM_le5 (s : BitVec 128) : ∀ H base, H ≤ 5 → NoHandle (topTblM s H base) := by
  intro H
  induction H with
  | zero =>
    intro base _
    unfold topTblM
    split
    · exact onlyQ_bind (noHandle_leafM _ _ _ _ _) (fun _ => onlyQ_pure _ _)
    · exact onlyQ_bind (noHandle_padLeafM _ _ _ _) (fun _ => onlyQ_pure _ _)
  | succ H ih =>
    intro base hH
    unfold topTblM
    apply onlyQ_bind (ih _ (by omega))
    intro _
    apply onlyQ_bind (ih _ (by omega))
    intro _
    apply onlyQ_bind
    · rw [onlyQ_hQuery]; exact not_handleHdr_wireH (fun hh => by omega)
    · intro _; exact onlyQ_pure _ _

/-- Height `6` off node `7`. -/
theorem noHandle_topTblM_6 (s : BitVec 128) (base : Nat) (hb : base % 4096 ≠ 7) : NoHandle (topTblM s 6 base) := by
  show NoHandle (topTblM s (5 + 1) base)
  unfold topTblM
  apply onlyQ_bind (noHandle_topTblM_le5 s _ _ le_rfl)
  intro _
  apply onlyQ_bind (noHandle_topTblM_le5 s _ _ le_rfl)
  intro _
  apply onlyQ_bind
  · rw [onlyQ_hQuery]; exact not_handleHdr_wireH (fun hh => hb hh.2.1)
  · intro _; exact onlyQ_pure _ _

/-- Height `7` off node `3`. -/
theorem noHandle_topTblM_7 (s : BitVec 128) (base : Nat) (hb : base % 2048 ≠ 3) : NoHandle (topTblM s 7 base) := by
  show NoHandle (topTblM s (6 + 1) base)
  unfold topTblM
  apply onlyQ_bind (noHandle_topTblM_6 s _ (by omega))
  intro _
  apply onlyQ_bind (noHandle_topTblM_6 s _ (by omega))
  intro _
  apply onlyQ_bind
  · rw [onlyQ_hQuery]; exact not_handleHdr_wireH (fun hh => absurd hh.2.2 (by decide))
  · intro _; exact onlyQ_pure _ _

/-- Height `8` off node `1`. -/
theorem noHandle_topTblM_8 (s : BitVec 128) (base : Nat) (hb : base % 1024 ≠ 1) : NoHandle (topTblM s 8 base) := by
  show NoHandle (topTblM s (7 + 1) base)
  unfold topTblM
  apply onlyQ_bind (noHandle_topTblM_7 s _ (by omega))
  intro _
  apply onlyQ_bind (noHandle_topTblM_7 s _ (by omega))
  intro _
  apply onlyQ_bind
  · rw [onlyQ_hQuery]; exact not_handleHdr_wireH (fun hh => absurd hh.2.2 (by decide))
  · intro _; exact onlyQ_pure _ _

/-! ### The top table under the swap -/

/-- One level of the table build under any answer function. -/
theorem evalWithAnswerFn_topTblM_succ (g : Hash) (s : BitVec 128) (H base : Nat) :
    evalWithAnswerFn g (topTblM s (H + 1) base) =
      (g (wireH 3 0 base H (merkleNodeOf (evalWithAnswerFn g (topTblM s H (2 * base))).1)
          (merkleNodeOf (evalWithAnswerFn g (topTblM s H (2 * base + 1))).1)),
        fun k j => if k = H + 1 then g (wireH 3 0 base H (merkleNodeOf (evalWithAnswerFn g (topTblM s H (2 * base))).1)
            (merkleNodeOf (evalWithAnswerFn g (topTblM s H (2 * base + 1))).1))
          else if j / 2 ^ (H - k) = 2 * base then (evalWithAnswerFn g (topTblM s H (2 * base))).2 k j
          else (evalWithAnswerFn g (topTblM s H (2 * base + 1))).2 k j) := by
  conv_lhs => unfold topTblM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

/-- `evalWithAnswerFn_topTblM_succ` with the numerals given: the kernel must never compare two evaluations of
    different-looking tree builds (it would evaluate them). -/
theorem evalWithAnswerFn_topTblM_succ' (g : Hash) (s : BitVec 128) {H1 H base b0 b1 : Nat} (h1 : H1 = H + 1)
    (h0 : b0 = 2 * base) (hb1 : b1 = 2 * base + 1) :
    evalWithAnswerFn g (topTblM s H1 base) =
      (g (wireH 3 0 base H (merkleNodeOf (evalWithAnswerFn g (topTblM s H b0)).1)
          (merkleNodeOf (evalWithAnswerFn g (topTblM s H b1)).1)),
        fun k j => if k = H1 then g (wireH 3 0 base H (merkleNodeOf (evalWithAnswerFn g (topTblM s H b0)).1)
            (merkleNodeOf (evalWithAnswerFn g (topTblM s H b1)).1))
          else if j / 2 ^ (H - k) = b0 then (evalWithAnswerFn g (topTblM s H b0)).2 k j
          else (evalWithAnswerFn g (topTblM s H b1)).2 k j) := by
  subst h1 h0 hb1
  exact evalWithAnswerFn_topTblM_succ g s H base

/-- The table from its two halves. -/
theorem evalWithAnswerFn_topTableM_eq (g : Hash) (s : BitVec 128) :
    evalWithAnswerFn g (topTableM s) = fun k j =>
      if j / 2 ^ (8 - k) = 0 then (evalWithAnswerFn g (topTblM s 8 0)).2 k j
      else (evalWithAnswerFn g (topTblM s 8 1)).2 k j := by
  unfold topTableM
  rw [show htHeight 3 - 1 = 8 from rfl]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- The table under the swap, as a hypothesis (open: see `SchemeSwapTable.lean`): under `swapHash c h` the carry
    table is, as a function, the carry table under `h` with trial `c`'s three values written in. -/
def TableSwap (c : Nat) (h : Hash) (s : BitVec 128) : Prop :=
  evalWithAnswerFn (swapHash c h) (topTableM s) = searchedTable h s c

/-- A hit at counter `0` writes back the table's own values (given the table swap at `0`). -/
theorem searchedTable_zero {h : Hash} {s : BitVec 128} (hT : TableSwap 0 h s) :
    searchedTable h s 0 = evalWithAnswerFn h (topTableM s) := by
  unfold TableSwap at hT
  rw [← hT, swapHash_zero]

/-! ### The programs at the winner -/

/-- **Key generation.** At the winner `c`, Tail7's key on `h` is the root of the canonical top tree under
    `swapHash c h` (the root `keygenIdeal` hashes, on that oracle). -/
theorem evalWithAnswerFn_keygenIdeal7_of_winner_swap {h : Hash} {sk : SecretKey} {c : Nat}
    (hw : winner h (skSeedOf sk) = some c) (hT : TableSwap c h (skSeedOf sk)) :
    evalWithAnswerFn h (keygenIdeal7 sk) = some (pkRootOf (swapHash c h (wireH 3 0 0 8
      (merkleNodeOf (canonTop (swapHash c h) (skSeedOf sk) 8 0))
      (merkleNodeOf (canonTop (swapHash c h) (skSeedOf sk) 8 1))))) := by
  unfold TableSwap at hT
  have hc := topTable_canon (swapHash c h) (skSeedOf sk)
  have h80 : canonTop (swapHash c h) (skSeedOf sk) 8 0 = canonTop h (skSeedOf sk) 8 0 := by
    rw [← hc 8 0 (by decide) (by decide), hT]
    unfold searchedTable
    rw [setSpine_8_0, topTable_canon h _ 8 0 (by decide) (by decide)]
  have h81 : canonTop (swapHash c h) (skSeedOf sk) 8 1 =
      trialY h (canonSpine h (skSeedOf sk)).kl (canonSpine h (skSeedOf sk)).kr (canonSpine h (skSeedOf sk)).s6
        (canonSpine h (skSeedOf sk)).s7 c := by
    rw [← hc 8 1 (by decide) (by decide), hT, searchedTable_8_1]
  rw [evalWithAnswerFn_keygenIdeal7_of_winner hw, h80, h81,
    swapHash_wireH_of_not (l := 3) (i := 0) (ht := 8) (by decide)]
  rfl

/-- **Signing.** At the winner `c`, Tail7's signature on `h` is the carry signature on `swapHash c h` without its
    last byte. -/
theorem evalWithAnswerFn_signIdeal7_of_winner_swap {h : Hash} {sk : SecretKey} {c : Nat} (msg : Message)
    (hw : winner h (skSeedOf sk) = some c) (hT : TableSwap c h (skSeedOf sk)) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) =
      (evalWithAnswerFn (swapHash c h) (signIdeal (sk, msg))).map dropByte := by
  rw [evalWithAnswerFn_signIdeal7_of_winner msg hw, evalWithAnswerFn_signIdeal,
    hT, swapHash_of_not (not_handleHdr_wirePrfMsg _ _),
    evalWithAnswerFn_swapHash_of_noHandle (noHandle_signWithTable _ _ _ _)]

theorem evalWithAnswerFn_signIdeal7_of_winner_zero {h : Hash} {sk : SecretKey} (msg : Message)
    (hw : winner h (skSeedOf sk) = some 0) (hT : TableSwap 0 h (skSeedOf sk)) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) = (evalWithAnswerFn h (signIdeal (sk, msg))).map dropByte := by
  rw [evalWithAnswerFn_signIdeal7_of_winner_swap msg hw hT, swapHash_zero]

#print axioms searchedTable_zero
#print axioms evalWithAnswerFn_keygenIdeal7_of_winner_swap
#print axioms evalWithAnswerFn_signIdeal7_of_winner_swap
#print axioms evalWithAnswerFn_signIdeal7_of_winner_zero

end ShrincsGolfCandidate.Tail7
