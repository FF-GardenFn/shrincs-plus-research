import ShrincsGolfCandidate.Tail7.SchemeCost

/-!
# Tail7 on the carry scheme: evaluation lemmas of the ideal programs

Derived from the earlier tail versions of this project (`tail8/…/Tail7/SchemeLemmas.lean`, Apache License 2.0),
re-based on the carry scheme's top table (`topTableM`) instead of a tree cache. The lemmas live in three parts,
`SchemeBase.lean`, `SchemeEval.lean`, `SchemeCost.lean` (split so that each builds on its own); this file is the
receipt.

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

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1 (TopCarry topRecomp)

/- Kernel discipline: a failed match of two tree builds or two frames must never unfold them (`rw`, `generalize`
and `exact` compare candidate subterms by definitional equality). -/
attribute [local irreducible] wireH canonTop topTableM topTblM treehashM signTryLoopMemo signTryLoop

/-! ### Axioms -/

#print axioms f7_copy7
#print axioms copy7_eq_self
#print axioms f7_merkleNodeOf
#print axioms padByte_dropByte_iff
#print axioms bytes_padByte
#print axioms bytes_dropByte
#print axioms spineOf_topTable
#print axioms evalWithAnswerFn_matchLoop
#print axioms winner_eq_some_iff
#print axioms winner_eq_none_iff
#print axioms evalWithAnswerFn_keygenIdeal7
#print axioms evalWithAnswerFn_signIdeal7
#print axioms evalWithAnswerFn_topTail7
#print axioms queryTrace_topTail7
#print axioms compBlocks_verifyIdeal7_le
#print axioms verify_blocks_le7
#print axioms compBlocks_topTableM
#print axioms compBlocks_keygenIdeal7
#print axioms compBlocks_keygenIdeal7_of_winner
#print axioms compBlocks_keygenIdeal7_le

end ShrincsGolfCandidate.Tail7
