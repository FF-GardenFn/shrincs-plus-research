import ShrincsGolfCandidate.Tail7.Codec7

/-!
# Tail7 on the carry scheme: the dropped byte does not reach the verifier

The Tail7 verifier copies the agreed field of `auth[3][8]` from the root child it computes, so the seven node bits
the 2,873-byte signature drops never matter. As programs (`OracleComp` terms, hence for every oracle, with the same
value, blocks and trace):

* `topBranch7_clear`: the top-layer branch on the cleared raw field is the branch on the full one;
* `verifyHtLoop7_clear`: the hypertree loop on `clearSig p` with the cleared raw field is the loop on `p`;
* `verifyIdeal7_dropByte`: on an encodable `p`, `verifyIdeal7 (msg, pk, dropByte (encodeSig p))` IS
  `verifyCore7 msg pk (wireOf p)`: the Tail7 verifier run on the carry encoding's wire view.
-/

namespace ShrincsGolfCandidate.Tail7

/- A runaway evaluation must fail as a timeout, not exhaust the build host. -/
set_option maxHeartbeats 100000

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1

/-- The top-layer branch reads only the first eight auth nodes and the node's bits outside the agreed field. -/
theorem topBranch7_clear {g r sq : Nat} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42) (ds : List Nat) (l tree leaf : Nat)
    {auth auth' : List Node} (hauth : auth'.take GC_LEVEL = auth.take GC_LEVEL) (leafAns : BitVec 256) :
    (match topRecomp ⟨g, r % 2 ^ 35, ds, sq⟩ with
      | none => (pure none : OracleComp HashSpec (Option (BitVec 256)))
      | some node => do
          let top ← topTail7 l tree leaf auth' node leafAns
          pure (some top)) =
    (match topRecomp ⟨g, r, ds, sq⟩ with
      | none => (pure none : OracleComp HashSpec (Option (BitVec 256)))
      | some node => do
          let top ← topTail7 l tree leaf auth node leafAns
          pure (some top)) := by
  cases hn : topRecomp ⟨g, r, ds, sq⟩ with
  | none =>
    have h' : topRecomp ⟨g, r % 2 ^ 35, ds, sq⟩ = none := by
      rw [topRecomp_eq_none_iff] at hn ⊢
      exact hn
    rw [h']
  | some n =>
    obtain ⟨n', h', hc⟩ := topRecomp_clear hg hr hn
    rw [h']
    simp only [topTail7, hauth, hc]

theorem take_htAuthOf_clearSig (p : ParsedSig) :
    (htAuthOf (clearSig p) 3).take GC_LEVEL = (htAuthOf p 3).take GC_LEVEL := by
  unfold clearSig
  rw [htAuthOf_topFillSig_three]
  unfold topSpliceAuth
  rw [show GC_LEVEL = 8 from rfl, List.take_append_of_le_length (le_of_eq (length_take_htAuthOf_three p).symm), List.take_take, Nat.min_self]

/-- The hypertree loop does not see the cleared bits. -/
theorem verifyHtLoop7_clear {g r sq : Nat} (hg : g < 2 ^ 16) (hr : r < 2 ^ 42) (p : ParsedSig) :
    ∀ rem remPos cur ds, verifyHtLoop7 (clearSig p) ⟨g, r % 2 ^ 35, sq⟩ rem remPos cur ds =
      verifyHtLoop7 p ⟨g, r, sq⟩ rem remPos cur ds := by
  have hct : (clearSig p).ctrsHt = p.ctrsHt := rfl
  have hs1 : ∀ l, htStep1Of (clearSig p) l = htStep1Of p l := fun _ => rfl
  have hos : ∀ l, htOthersOf (clearSig p) l = htOthersOf p l := fun _ => rfl
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro remPos cur ds
    simp only [verifyHtLoop7, hct, hs1, hos]
    refine congrArg (Bind.bind _) (funext fun res => ?_)
    rcases res with _ | ⟨vHt, d⟩
    · rfl
    · dsimp only
      refine congrArg (Bind.bind _) (funext fun leafAns => ?_)
      by_cases hm : htMerged (D_LAYERS - (rem + 1)) = true
      · have hl : D_LAYERS - (rem + 1) < 3 := by
          simp only [htMerged, decide_eq_true_eq] at hm
          exact hm
        have ha : htAuthOf (clearSig p) (D_LAYERS - (rem + 1)) = htAuthOf p (D_LAYERS - (rem + 1)) :=
          htAuthOf_topFillSig_of_lt3 hl p _
        rw [if_pos hm, if_pos hm]
        rw [ha]
        exact congrArg (Bind.bind _) (funext fun top => ih _ _ _)
      · have hl : D_LAYERS - (rem + 1) = 3 := by
          simp only [htMerged, decide_eq_true_eq] at hm
          unfold D_LAYERS at hm ⊢
          omega
        have hauth : (htAuthOf (clearSig p) (D_LAYERS - (rem + 1))).take GC_LEVEL =
            (htAuthOf p (D_LAYERS - (rem + 1))).take GC_LEVEL := by
          rw [hl]; exact take_htAuthOf_clearSig p
        rw [if_neg hm, if_neg hm]
        exact topBranch7_clear hg hr _ _ _ _ hauth _

/-- **The Tail7 verifier on a dropped encoding** is the Tail7 verifier core on the encoding's wire view. -/
theorem verifyIdeal7_dropByte (msg : Message) (pk : PublicKey) {p : ParsedSig} (hp : Encodable p) :
    verifyIdeal7 (msg, pk, dropByte (encodeSig p)) = verifyCore7 msg pk (wireOf p) := by
  have hr : (wireOf p).raw < 2 ^ 42 := Nat.mod_lt _ (by positivity)
  have hb : bgsNodesOf (clearSig p) = bgsNodesOf p := bgsNodesOf_topFillSig _ _
  have hrr : (clearSig p).r = p.r := rfl
  unfold verifyIdeal7
  dsimp only
  rw [decodeSigW_padByte_dropByte hp]
  dsimp only
  rw [show wireOf p = ⟨p, (wireOf p).raw, (wireOf p).sq⟩ from rfl]
  unfold verifyCore7 carryOfW
  dsimp only
  rw [hrr, hb]
  refine congrArg (Bind.bind _) (funext fun hAns => ?_)
  simp only [verifyHtLoop7_clear (sq := (wireOf p).sq) (gateC16_lt hAns) hr p]

#print axioms verifyHtLoop7_clear
#print axioms verifyIdeal7_dropByte

end ShrincsGolfCandidate.Tail7
