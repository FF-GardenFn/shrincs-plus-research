import ShrincsGolfCandidate.Tail7.CompletenessTop
import ShrincsGolfCandidate.Tail7.Security.Complete

/-!
# Tail7: the completion restores a signature whose agreed bits are already right (`CompletionSpec`)

The completeness package (`Tail7/Completeness.lean`) reduces its open item to `CompletionSpec completeM`: if the
parent's verifier, stopped after the top layer's eight-sibling climb (`topCurM`), computes the on-path root child
`cur` on `t`, the pad bit of `t` is zero, and `t`'s bits `23088..23095` (its last byte) are
`f7 (merkleNodeOf cur)`, then the completion of `dropByte t` is `t`. On this parent (2,887 bytes, no pad bit)
`BIT_PAD = 23096` is one past the last bit, so the pad hypothesis holds of every `t`; it is kept for the shape.

* `verifyHtLoopCur_eq_pre`: the completeness package's stopped loop is this package's prefix `verifyHtPre`
  followed by reading the climb's value.
* `topCurM_fill7_eq_core`: `topCurM (m, fill7 s v)` is `completeCore m s` followed by reading the climb's value,
  for every `v` (the prefix does not read slot `39`'s raw bits `88..95`).
* `fill7_dropByte_top7`: a 2,887-byte signature is `fill7 (dropByte t) (top7 t)`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Tail7

/-- The stopped loop's top branch, against the prefix's. -/
theorem topStepCur (q : ParsedSig) {l : Nat} (hl : l = 3) (tree leaf : Nat) (auth0 : Node)
    (leafAns : BitVec 256) :
    (authClimbM l tree 0 leaf ((auth0 :: (htAuthOf q l).tail).take (htHeight l - 1)) leafAns >>=
        fun c => pure (some c)) =
      (authClimbM l tree 0 leaf ((auth0 :: (authPre q l).tail).take (htHeight l - 1)) leafAns >>=
        fun top => pure (some (⟨tree, leaf, top⟩ : TopCtx))) >>= fun r => pure (r.map TopCtx.cur) := by
  subst hl
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, he⟩ := exists_list9 (htAuthOf q 3) (length_htAuthOf q 3)
  have hpre : authPre q 3 = (htAuthOf q 3).take 8 := by unfold authPre; rw [if_neg (by decide)]; rfl
  rw [hpre, he]
  have ht1 : (auth0 :: [a0, a1, a2, a3, a4, a5, a6, a7, a8].tail).take (htHeight 3 - 1) =
      [auth0, a1, a2, a3, a4, a5, a6, a7] := rfl
  have ht2 : (auth0 :: ([a0, a1, a2, a3, a4, a5, a6, a7, a8].take 8).tail).take (htHeight 3 - 1) =
      [auth0, a1, a2, a3, a4, a5, a6, a7] := rfl
  rw [ht1, ht2, bind_assoc]
  refine bind_congr fun c => ?_
  simp

/-- The completeness package's stopped loop is the prefix followed by reading the climb's value. -/
theorem verifyHtLoopCur_eq_pre (q : ParsedSig) :
    ∀ rem remPos cur, rem ≤ D_LAYERS →
      Completeness.verifyHtLoopCur q rem remPos cur =
        verifyHtPre q rem remPos cur >>= fun r => pure (r.map TopCtx.cur) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [Completeness.verifyHtLoopCur, verifyHtPre, verifyHtPreA]
  | succ rem ih =>
    intro remPos cur hrem
    simp only [Completeness.verifyHtLoopCur, verifyHtPre, verifyHtPreA, bind_assoc]
    refine bind_congr fun wAns => ?_
    rcases hw : decodeHWotsCarry (D_LAYERS - (rem + 1)) wAns with _ | ⟨vHt, carry⟩
    · simp
    · simp only []
      rw [getD_authPre_zero]
      rcases ha : auth0Reconstruct (D_LAYERS - (rem + 1)) ((htAuthOf q (D_LAYERS - (rem + 1))).getD 0 0)
          carry with _ | auth0
      · simp
      · simp only [bind_assoc]
        refine bind_congr fun leafAns => ?_
        by_cases hm : htMerged (D_LAYERS - (rem + 1)) = true
        · rw [if_pos hm, if_pos hm, authPre_of_merged q hm, bind_assoc]
          refine bind_congr fun top => ?_
          exact ih _ _ (by omega)
        · rw [if_neg hm, if_neg hm]
          have hr0 : rem = 0 := by unfold htMerged D_LAYERS at hm; simp at hm; unfold D_LAYERS at hrem; omega
          subst hr0
          exact topStepCur q rfl _ _ _ _

/-- The parent's verifier stopped before the top root hash, on a completed signature, is the completion's
    prefix followed by reading the climb's value; the eight bits `v` are never read. -/
theorem topCurM_fill7_eq_core (m : Message) (s : Bytes S7_BYTES) (v : BitVec 8) :
    Completeness.topCurM (m, fill7 s v) = completeCore m s >>= fun r => pure (r.map fun x => x.2.cur) := by
  unfold Completeness.topCurM completeCore
  dsimp only
  rw [decodeSig_fill7]
  rcases hd : decodeSig (padByte s) with _ | p
  · simp
  · simp only [Option.map_some, bind_assoc, setM39_r]
    refine bind_congr fun hAns => ?_
    rcases hc : decodeHMsgCarry hAns with _ | ⟨gd, carryMsg⟩
    · simp
    · simp only []
      rw [setM39_merkle39, auth38Reconstruct_set7]
      rcases ha : auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with _ | a38
      · simp
      · simp only [Option.map_some, bind_assoc, withAuth38_setM39, bgsNodesOf_withAuth38]
        refine bind_congr fun children => ?_
        rw [verifyHtLoopCur_eq_pre _ _ _ _ le_rfl, verifyHtPre_withAuth38, verifyHtPre_withAuth38]
        refine bind_congr fun r => ?_
        rcases r with _ | t <;> simp

/-- A 2,887-byte signature is its first 2,886 bytes completed by its last byte, bits `23088..23095`. The pad
    hypothesis of the first version is kept for the shape; on this parent it is not needed (no pad bit). -/
theorem fill7_dropByte_top7 (t : Bytes S_BYTES) (_hpad : t.getLsbD BIT_PAD = false) :
    fill7 (dropByte t) (Completeness.top7 t) = t := by
  have hS7 : 8 * S7_BYTES = 23088 := rfl
  have hS : 8 * S_BYTES = 23096 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_fill7]
  split_ifs with h
  · rw [getLsbD_dropByte]
    simp [h]
  · unfold Completeness.top7
    rw [BitVec.getLsbD_extractLsb', show 23088 + (i - 8 * S7_BYTES) = i by omega]
    have h8 : i - 8 * S7_BYTES < 8 := by omega
    simp [h8]

/-- The completeness package's `CompletionSpec` (`Tail7/Completeness.lean`) for this package's completion, with
    its body written out so that this file imports only `CompletenessTop`; `CompletionSpec completeM` is this
    statement by unfolding, so the final assembly converts it by `id`. -/
theorem completionSpec_completeM :
    ∀ (h : Hash) (m : Message) (t : Bytes S_BYTES) (cur : BitVec 256),
      evalWithAnswerFn h (Completeness.topCurM (m, t)) = some cur → t.getLsbD BIT_PAD = false →
        Completeness.top7 t = f7 (merkleNodeOf cur) → evalWithAnswerFn h (completeM m (dropByte t)) = t := by
  intro h m t cur htop hpad hf
  have ht : fill7 (dropByte t) (Completeness.top7 t) = t := fill7_dropByte_top7 t hpad
  have htop' := htop
  rw [← ht, topCurM_fill7_eq_core, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at htop'
  change complete7 h m (dropByte t) = t
  rw [complete7_eq]
  rcases hr : evalWithAnswerFn h (completeCore m (dropByte t)) with _ | ⟨a38, tc⟩
  · rw [hr] at htop'
    simp at htop'
  · rw [hr] at htop'
    simp only [Option.map_some, Option.some.injEq] at htop'
    show fill7 (dropByte t) (f7 (merkleNodeOf tc.cur)) = t
    rw [htop', ← hf, ht]

#print axioms completionSpec_completeM

end ShrincsGolfCandidate.Tail7.Security
