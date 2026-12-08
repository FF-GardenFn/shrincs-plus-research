-- New file of the 2,831-byte entry (Apache 2.0); see the submission note.
import Mathlib.Tactic.IrreducibleDef
import ShrincsGolfCandidate.M167_2832.Scheme

/-! Shared observations of the pilot's actual stopped search. No additional
oracle calls are inserted in the heap build, signer, or verifier.

Proof discipline (the cause of the earlier out-of-memory builds): no proof here
asks Lean to *run* the heap build or the search. A `match` on an evaluated
program is never compared with a different `match` (that makes the kernel
reduce its scrutinee, i.e. evaluate the 392,638-block build with a symbolic
hash); the programs are first rewritten at the monadic level, where every
scrutinee is a bound variable, and observed results are named
(`ordinaryHeapEval`, `l3SearchResult`) before any case split. -/

namespace ShrincsGolfCandidate.M167_2832.Scheme

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire

/-! One-step unfolding equations at variable fuel, proved before the programs are
made irreducible below. -/

theorem searchL3NonzeroM_zero_eq (d left6 left7 : Node) (wanted t : Nat) :
    searchL3NonzeroM d left6 left7 wanted 0 t = pure .exhausted := rfl

theorem searchL3NonzeroM_succ_eq (d left6 left7 : Node) (wanted fuel t : Nat) :
    searchL3NonzeroM d left6 left7 wanted (fuel + 1) t =
      hQuery (wireH 3 0 3 6 left6 (d ^^^ BitVec.ofNat 129 t)) >>= fun a =>
      hQuery (wireH 3 0 1 7 left7 (merkleNodeOf a)) >>= fun b =>
      if (merkleNodeOf b).toNat % 256 = wanted then
        pure (.found ⟨t, d ^^^ BitVec.ofNat 129 t, merkleNodeOf a, merkleNodeOf b⟩)
      else searchL3NonzeroM d left6 left7 wanted fuel (t + 1) := rfl

theorem searchL3SpineM_eq (hp : L3Heap) :
    searchL3SpineM hp =
      if hp.topRight.toNat % 256 = hp.topLeft.toNat % 256 then
        pure (.found ⟨0, (hp.level 6).getD 7 0, (hp.level 7).getD 3 0, hp.topRight⟩)
      else searchL3NonzeroM ((hp.level 6).getD 7 0) ((hp.level 6).getD 6 0) ((hp.level 7).getD 2 0)
        (hp.topLeft.toNat % 256) (TOP_TRIALS - 1) 1 := rfl

attribute [local irreducible] buildL3LeavesM buildL3LevelsM htMerklePairL3M htLeafM htPadLeafM
  searchL3NonzeroM searchL3SpineM buildL3HeapM

/-- Values of the two fixed-address queries at a nonzero trial. -/
def l3Candidate (h : Hash) (d left6 left7 : Node) (t : Nat) : L3Spine :=
  ⟨t, d ^^^ BitVec.ofNat 129 t,
    merkleNodeOf (h (wireH 3 0 3 6 left6 (d ^^^ BitVec.ofNat 129 t))),
    merkleNodeOf (h (wireH 3 0 1 7 left7
      (merkleNodeOf (h (wireH 3 0 3 6 left6 (d ^^^ BitVec.ofNat 129 t))))))⟩

/-- One trial of the bounded scan, at a variable fuel. -/
theorem eval_searchL3NonzeroM_succ (h : Hash) (d left6 left7 : Node) (wanted fuel t : Nat) :
    evalWithAnswerFn h (searchL3NonzeroM d left6 left7 wanted (fuel + 1) t) =
      if (l3Candidate h d left6 left7 t).right.toNat % 256 = wanted then
        .found (l3Candidate h d left6 left7 t)
      else evalWithAnswerFn h (searchL3NonzeroM d left6 left7 wanted fuel (t + 1)) := by
  rw [searchL3NonzeroM_succ_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  -- The program's test and `l3Candidate`'s are the same proposition, written differently.
  by_cases hit : (l3Candidate h d left6 left7 t).right.toNat % 256 = wanted
  · have hit1 : (merkleNodeOf (h (wireH 3 0 1 7 left7 (merkleNodeOf (h (wireH 3 0 3 6 left6
        (d ^^^ BitVec.ofNat 129 t))))))).toNat % 256 = wanted := hit
    rw [if_pos hit1, if_pos hit, evalWithAnswerFn_pure]
    all_goals rfl
  · have hit1 : ¬ (merkleNodeOf (h (wireH 3 0 1 7 left7 (merkleNodeOf (h (wireH 3 0 3 6 left6
        (d ^^^ BitVec.ofNat 129 t))))))).toNat % 256 = wanted := hit
    rw [if_neg hit1, if_neg hit]

theorem eval_searchL3NonzeroM_zero (h : Hash) (d left6 left7 : Node) (wanted t : Nat) :
    evalWithAnswerFn h (searchL3NonzeroM d left6 left7 wanted 0 t) = .exhausted := by
  rw [searchL3NonzeroM_zero_eq, evalWithAnswerFn_pure]

theorem eval_searchL3NonzeroM_spec (h : Hash) (d left6 left7 : Node) (wanted : Nat) :
    ∀ fuel t, match evalWithAnswerFn h (searchL3NonzeroM d left6 left7 wanted fuel t) with
    | .exhausted => ∀ j, t ≤ j → j < t + fuel →
        (l3Candidate h d left6 left7 j).right.toNat % 256 ≠ wanted
    | .found w => t ≤ w.tweak ∧ w.tweak < t + fuel ∧
        w = l3Candidate h d left6 left7 w.tweak ∧ w.right.toNat % 256 = wanted ∧
        ∀ j, t ≤ j → j < w.tweak →
          (l3Candidate h d left6 left7 j).right.toNat % 256 ≠ wanted := by
  intro fuel
  induction fuel with
  | zero =>
    intro t
    rw [eval_searchL3NonzeroM_zero]
    intro j hj hj'
    omega
  | succ fuel ih =>
    intro t
    rw [eval_searchL3NonzeroM_succ]
    by_cases hit : (l3Candidate h d left6 left7 t).right.toNat % 256 = wanted
    · rw [if_pos hit]
      dsimp only
      have ht : (l3Candidate h d left6 left7 t).tweak = t := rfl
      rw [ht]
      exact ⟨le_rfl, by omega, rfl, hit, fun j hj hj' => by exfalso; omega⟩
    · rw [if_neg hit]
      have tail := ih (t + 1)
      revert tail
      cases evalWithAnswerFn h (searchL3NonzeroM d left6 left7 wanted fuel (t + 1)) with
      | exhausted =>
        intro tail
        dsimp only at tail ⊢
        intro j hlo hhi
        by_cases hj : j = t
        · subst hj; exact hit
        · exact tail j (by omega) (by omega)
      | found w =>
        intro tail
        dsimp only at tail ⊢
        obtain ⟨ha, hb, hw, hr, hm⟩ := tail
        refine ⟨by omega, by omega, hw, hr, ?_⟩
        intro j hlo hhi
        by_cases hj : j = t
        · subst hj; exact hit
        · exact hm j (by omega) hhi

/-- The ordinary heap build: leaves, then the eight joining levels. Requested by
the security and budget lanes; it is the first part of `buildL3HeapM`. -/
@[reducible] def ordinaryL3BuildM (seed : BitVec 128) : OracleComp HashSpec L3Heap := do
  let leaves ← buildL3LeavesM seed 512 []
  let levels ← buildL3LevelsM 8 0 leaves [leaves]
  pure ⟨levels⟩

/-- This observation ends before the first candidate is tested. It is an
`irreducible_def` on purpose: neither the elaborator nor the kernel can ever unfold it,
so no defeq check can start evaluating the 392,638-block build. Use `ordinaryHeapEval_def`. -/
irreducible_def ordinaryHeapEval (h : Hash) (seed : BitVec 128) : L3Heap :=
  ⟨evalWithAnswerFn h (buildL3LevelsM 8 0 (evalWithAnswerFn h (buildL3LeavesM seed 512 []))
    [evalWithAnswerFn h (buildL3LeavesM seed 512 [])])⟩

theorem eval_ordinaryL3BuildM (h : Hash) (seed : BitVec 128) :
    evalWithAnswerFn h (ordinaryL3BuildM seed) = ordinaryHeapEval h seed := by
  rw [ordinaryHeapEval_def]
  unfold ordinaryL3BuildM
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- The observed result of the stopped search for this seed (kernel-opaque, as above;
use `l3SearchResult_def` or `eval_searchL3SpineM_ordinary`). -/
irreducible_def l3SearchResult (h : Hash) (seed : BitVec 128) : PadResult L3Spine :=
  evalWithAnswerFn h (searchL3SpineM (ordinaryHeapEval h seed))

theorem eval_searchL3SpineM_ordinary (h : Hash) (seed : BitVec 128) :
    evalWithAnswerFn h (searchL3SpineM (ordinaryHeapEval h seed)) = l3SearchResult h seed := by
  rw [l3SearchResult_def]

/-- The part of `buildL3HeapM` after the search, as a function of the search result. -/
def finishL3 (ordinary : L3Heap) (root : Bool) :
    PadResult L3Spine → OracleComp HashSpec (PadResult (L3Heap × L3RootOutput root))
  | .exhausted => pure .exhausted
  | .found w => do
      let hp := ordinary.freeze w
      let r ← l3RootM hp root
      pure (.found (hp, r))

/-- `buildL3HeapM` as a composition of named stages (a monadic identity: every
`match` here is on a bound variable). -/
theorem buildL3HeapM_eq (seed : BitVec 128) (root : Bool) :
    buildL3HeapM seed root =
      ordinaryL3BuildM seed >>= fun ord => searchL3SpineM ord >>= finishL3 ord root := by
  unfold buildL3HeapM ordinaryL3BuildM
  simp only [bind_assoc, pure_bind]
  (try rfl)

theorem eval_buildL3HeapM (h : Hash) (seed : BitVec 128) (root : Bool) :
    evalWithAnswerFn h (buildL3HeapM seed root) =
      evalWithAnswerFn h (finishL3 (ordinaryHeapEval h seed) root (l3SearchResult h seed)) := by
  rw [buildL3HeapM_eq, evalWithAnswerFn_bind, eval_ordinaryL3BuildM, evalWithAnswerFn_bind,
    eval_searchL3SpineM_ordinary]

theorem eval_finishL3_exhausted (h : Hash) (ordinary : L3Heap) (root : Bool) :
    evalWithAnswerFn h (finishL3 ordinary root .exhausted) = .exhausted := by
  simp only [finishL3, evalWithAnswerFn_pure]

theorem eval_finishL3_found (h : Hash) (ordinary : L3Heap) (root : Bool) (w : L3Spine) :
    evalWithAnswerFn h (finishL3 ordinary root (.found w)) =
      .found (ordinary.freeze w, evalWithAnswerFn h (l3RootM (ordinary.freeze w) root)) := by
  simp only [finishL3, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- The tagged result of the real build, shared by keygen and signing. -/
theorem eval_buildL3HeapM_from_search (h : Hash) (seed : BitVec 128) (root : Bool) :
    evalWithAnswerFn h (buildL3HeapM seed root) =
      match l3SearchResult h seed with
      | .exhausted => .exhausted
      | .found w =>
          .found ((ordinaryHeapEval h seed).freeze w,
            evalWithAnswerFn h (l3RootM ((ordinaryHeapEval h seed).freeze w) root)) := by
  rw [eval_buildL3HeapM]
  cases l3SearchResult h seed with
  | exhausted => exact eval_finishL3_exhausted h _ root
  | found w => exact eval_finishL3_found h _ root w

/-- The part of `keygenIdeal` after the build. -/
def keyOutput : PadResult (L3Heap × L3RootOutput true) → OracleComp HashSpec (Option PublicKey)
  | .exhausted => pure none
  | .found (_, raw) => pure (some (pkRootOf raw))

theorem keygenIdeal_eq (sk : SecretKey) :
    keygenIdeal sk = buildL3HeapM (skSeedOf sk) true >>= keyOutput := by
  unfold keygenIdeal
  congr 1
  all_goals (funext r; rcases r with _ | ⟨hp, raw⟩ <;> rfl)

theorem eval_keyOutput_found (hp : L3Heap) (raw : L3RootOutput true) (h : Hash) :
    evalWithAnswerFn h (keyOutput (.found (hp, raw))) = some (pkRootOf raw) := rfl

/-- Trial zero reuses a paid-for value. Exhaustion visits every nonzero trial. -/
def l3NonzeroTrials : PadResult L3Spine → Nat
  | .exhausted => TOP_TRIALS - 1
  | .found w => w.tweak

def l3CommitCharge : PadResult L3Spine → Nat
  | .exhausted => 0
  | .found _ => 1

/-- The part of `withSigningHeap` after the build, as a function of the build result. -/
def signingFinish (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    PadResult (L3Heap × L3RootOutput false) → OracleComp HashSpec (PadResult (Option CompactSig))
  | .exhausted => pure .exhausted
  | .found (hp, _) => do
      let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let result ← run hp (rOfAns prfR)
      pure (.found result)

theorem withSigningHeap_eq (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    withSigningHeap sk msg run = buildL3HeapM (skSeedOf sk) false >>= signingFinish sk msg run := by
  unfold withSigningHeap
  congr 1
  all_goals (funext r; rcases r with _ | ⟨hp, u⟩ <;> rfl)

theorem eval_signingFinish_found (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) (hp : L3Heap) (u : L3RootOutput false) :
    evalWithAnswerFn h (signingFinish sk msg run (.found (hp, u))) =
      .found (evalWithAnswerFn h (run hp (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) := by
  simp only [signingFinish, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

/-- Scalar evaluation of the common signing preamble, including the no-salt branch. -/
theorem eval_signingPreamble (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    evalWithAnswerFn h (signingOutput <$> withSigningHeap sk msg run) =
      match evalWithAnswerFn h (buildL3HeapM (skSeedOf sk) false) with
      | .exhausted => none
      | .found (hp, _) => evalWithAnswerFn h (run hp (rOfAns (h (wirePrfMsg (skPrfOf sk) msg)))) := by
  rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, withSigningHeap_eq, evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (buildL3HeapM (skSeedOf sk) false) = r
  rcases r with _ | ⟨hp, u⟩
  · simp only [signingFinish, evalWithAnswerFn_pure, Function.comp_apply, signingOutput]
  · simp only [eval_signingFinish_found, Function.comp_apply, evalWithAnswerFn_pure,
      signingOutput]

/-- The same preamble read through the observed search result. -/
theorem eval_signingPreamble_search (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    evalWithAnswerFn h (signingOutput <$> withSigningHeap sk msg run) =
      match l3SearchResult h (skSeedOf sk) with
      | .exhausted => none
      | .found w => evalWithAnswerFn h (run ((ordinaryHeapEval h (skSeedOf sk)).freeze w)
          (rOfAns (h (wirePrfMsg (skPrfOf sk) msg)))) := by
  rw [eval_signingPreamble, eval_buildL3HeapM_from_search]
  cases l3SearchResult h (skSeedOf sk) with
  | exhausted => rfl
  | found w => rfl

end ShrincsGolfCandidate.M167_2832.Scheme
