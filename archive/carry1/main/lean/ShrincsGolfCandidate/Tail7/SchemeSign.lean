import ShrincsGolfCandidate.Tail7.SchemeEval

/-!
# Tail7 on the carry scheme: evaluation lemmas, part 2 (signing)

Part 2 of `SchemeLemmas.lean`; the overview is there.

Derived from the earlier tail versions of this project (`tail8/…/Tail7/SchemeLemmas.lean`, Apache License 2.0),
re-based on the carry scheme's top table (`topTableM`) instead of a tree cache.

- Bits: `getLsbD_copy7`, `f7_copy7`, `copy7_eq_self`, `f7_merkleNodeOf`; byte maps: `dropByte_padByte`,
  `padByte_injective`, `padByte_dropByte_iff`, `bytes_padByte`, `bytes_dropByte`.
- The table: `spineOf_setSpine`, `canonSpine` and `spineOf_topTable` (the carry table's spine is the canonical one),
  `canonTop_succ`, `trialAt_zero_canon` (trial `0` recomputes the table's three entries).
- The search under a fixed answer function: `evalWithAnswerFn_matchLoop` through `firstMatch`, with
  `firstMatch_eq_some_iff` / `firstMatch_eq_none_iff`; `winner h s` (the counter at which the search on the carry
  table stops), `winner_eq_some_iff`, `winner_eq_none_iff`; `searchedTable h s k` (the carry table with the three
  values of trial `k` written in), `evalWithAnswerFn_matchSearch_topTable`.
- Programs in terms of the carry scheme: `evalWithAnswerFn_keygenIdeal7` (root hash of `xL` and trial `k`'s right
  root child), `evalWithAnswerFn_signIdeal` (the carry signer is `PRF; topTableM; signWithTable`),
  `evalWithAnswerFn_signIdeal7` (the carry signer's continuation on `searchedTable h s k`, last byte dropped). The
  comparison with the carry programs under the swapped oracle is in `SchemeStatic.lean`.
- The verifier's top layer: `authClimbM_append`, `evalWithAnswerFn_topTail7` / `queryTrace_topTail7` (the carry
  climb on `topSpliceAuth auth (copy7 mid node)`).
- Costs: `compBlocks_topTableM` (`394,506`), `compBlocks_matchLoop` (`3` per executed trial, trial `0` included),
  `compBlocks_keygenIdeal7` (`394,506 + 3 · trials + [success]`; on a win at `k`: `KEYGEN_PAD_BLOCKS + 3 (k + 1)`),
  `compBlocks_verifyIdeal7_le` (`≤ 2,352`), `verify_blocks_le7` (`5024 · 2352 ≤ 4121 · 2873`).
-/

namespace ShrincsGolfCandidate.Tail7

/- A runaway evaluation must fail as a timeout, not exhaust the build host. -/
set_option maxHeartbeats 100000

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1 (TopCarry topRecomp)

/- Kernel discipline: a failed match of two tree builds or two frames must never unfold them (`rw`, `generalize`
and `exact` compare candidate subterms by definitional equality). -/
attribute [local irreducible] wireH canonTop topTableM topTblM treehashM signTryLoopMemo signTryLoop

/-! ### Signing under a fixed answer function -/

/-- The carry signer is its PRF query, its table build, and `signWithTable`. -/
theorem evalWithAnswerFn_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal (sk, msg)) =
      evalWithAnswerFn h (signWithTable sk msg (h (wirePrfMsg (skPrfOf sk) msg))
        (evalWithAnswerFn h (topTableM (skSeedOf sk)))) := by
  unfold signIdeal signWithTable
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  generalize evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) (evalWithAnswerFn h (topTableM (skSeedOf sk)))
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 MemoPR.empty 0) = res
  -- never compare the two continuations by `rfl`: a mismatch would unfold `encodeSig` (a 22,992-bit vector)
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrsHt⟩ <;> simp only [evalWithAnswerFn_pure]

/-- Tail7 signing: the carry signer's continuation on the searched table, the last byte dropped. -/
theorem evalWithAnswerFn_signIdeal7 (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) =
      match winner h (skSeedOf sk) with
      | none => none
      | some k => (evalWithAnswerFn h (signWithTable sk msg (h (wirePrfMsg (skPrfOf sk) msg))
          (searchedTable h (skSeedOf sk) k))).map dropByte := by
  unfold signIdeal7
  dsimp only
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_matchSearch_topTable]
  cases winner h (skSeedOf sk) with
  | none => rfl
  | some k => simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem evalWithAnswerFn_signIdeal7_of_winner {h : Hash} {sk : SecretKey} {k : Nat} (msg : Message)
    (hw : winner h (skSeedOf sk) = some k) :
    evalWithAnswerFn h (signIdeal7 (sk, msg)) =
      (evalWithAnswerFn h (signWithTable sk msg (h (wirePrfMsg (skPrfOf sk) msg))
        (searchedTable h (skSeedOf sk) k))).map dropByte := by
  rw [evalWithAnswerFn_signIdeal7, hw]

theorem evalWithAnswerFn_signIdeal7_of_winner_none {h : Hash} {sk : SecretKey} (msg : Message)
    (hw : winner h (skSeedOf sk) = none) : evalWithAnswerFn h (signIdeal7 (sk, msg)) = none := by
  rw [evalWithAnswerFn_signIdeal7, hw]



end ShrincsGolfCandidate.Tail7
