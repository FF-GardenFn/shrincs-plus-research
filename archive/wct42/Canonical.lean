import ShrincsGolfCandidate.CounterRank.CanonicalCore
import ShrincsGolfCandidate.CounterRank.ParentRoots
namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Budgets

theorem forest_parent42 (h : Hash) (seed : BitVec 128) (pos : BitVec 42) (coords : Fin 5 → Fin 512 × Fin WCT_M) :
    seedRoot42 h seed pos.toNat coords=canonHtCurRoot h seed 0 pos.toNat := by
  have hs : (evalWithAnswerFn h (signWctLoop seed pos.toNat coords WCT_K [] [])).1 =
      (List.range WCT_K).map fun j => canonWctRoot h seed j pos.toNat := by
    simpa using ParentRoots.evalWithAnswerFn_signWctLoop_roots h seed pos.toNat coords WCT_K [] [] (Nat.le_refl _)
  unfold seedRoot42
  rw [hs,ParentRoots.canonHtCurRoot_zero,ParentRoots.canonForestRoot_eq]

theorem tree_parent42 (h : Hash) (seed : BitVec 128) (l pos : Nat) (v : WotsDigits) :
    next42 h seed l pos v=canonHtCurRoot h seed (l+1) (pos/2^htHeight l) := by
  rw [ParentRoots.canonHtCurRoot_succ,ParentRoots.canonHtTreeRoot_eq]
  unfold next42
  apply ParentRoots.evalWithAnswerFn_treehashM_fst_eq_root
  intro ci hci
  simp only [Bool.false_eq_true,↓reduceIte] at hci ⊢
  simp only [hci,↓reduceDIte]
  have := (v ⟨ci,hci⟩).isLt
  simp only [HT_W]; omega

theorem canonical_good42 (h : Hash) (sk : SecretKey) (m : Message)
    (ft : ∃ c<ftsCap,(decodeHMsg (h (wireHMsg c (nonce42 h sk m) m))).isSome=true)
    (ht : ∀ i : HtPos, ∃ c<htCap i.1.val,
      (decodeWots (h (frame42 i.1.val i.2.val (canonHtCurRoot h (skSeedOf sk) i.1.val i.2.val) c))).isSome=true) :
    ∃ y x, evalWithAnswerFn h (signIdeal (sk,m))=some y ∧ pack y=some x :=
  sign_from_positions42 h sk m (canonHtCurRoot h (skSeedOf sk)) ft ht
    (forest_parent42 h (skSeedOf sk)) (tree_parent42 h (skSeedOf sk))
end ShrincsGolfCandidate.CounterRank
