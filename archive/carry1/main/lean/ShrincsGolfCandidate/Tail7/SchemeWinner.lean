import ShrincsGolfCandidate.Tail7.SchemeBase

/-!
# Tail7 on the carry scheme: evaluation lemmas, part 2a (the search on the table, the winner)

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

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Carry1 (TopCarry topRecomp)

/- Kernel discipline: a failed match of two tree builds or two frames must never unfold them (`rw`, `generalize`
and `exact` compare candidate subterms by definitional equality). -/
attribute [local irreducible] wireH canonTop topTableM topTblM treehashM signTryLoopMemo signTryLoop

/-! ### The search on a table -/

/-- The searched table under `h`: the table with the winning trial's three values written in; `none` at the cap. -/
def searchTbl (h : Hash) (tbl : TopTbl) : Option TopTbl :=
  (firstMatch h (spineOf tbl).kl (spineOf tbl).kr (spineOf tbl).s6 (spineOf tbl).s7 (spineOf tbl).xL SEARCH_CAP 0).map
    (fun k => setSpine (trialA h (spineOf tbl).kl (spineOf tbl).kr k) (trialB h (spineOf tbl).kl (spineOf tbl).kr
      (spineOf tbl).s6 k) (trialY h (spineOf tbl).kl (spineOf tbl).kr (spineOf tbl).s6 (spineOf tbl).s7 k) tbl)

theorem evalWithAnswerFn_matchSearch (h : Hash) (tbl : TopTbl) :
    evalWithAnswerFn h (matchSearch tbl) = searchTbl h tbl := by
  unfold matchSearch searchTbl
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_matchLoop]
  cases firstMatch h (spineOf tbl).kl (spineOf tbl).kr (spineOf tbl).s6 (spineOf tbl).s7 (spineOf tbl).xL
    SEARCH_CAP 0 <;> rfl

theorem compBlocks_matchSearch (h : Hash) (tbl : TopTbl) :
    compBlocks h (matchSearch tbl) =
      3 * trialCount h (spineOf tbl).kl (spineOf tbl).kr (spineOf tbl).s6 (spineOf tbl).s7 (spineOf tbl).xL
        SEARCH_CAP 0 := by
  unfold matchSearch
  simp only [compBlocks_bind, compBlocks_matchLoop]
  split <;> simp only [compBlocks_pure, Nat.add_zero]

/-! ### The winner on the carry table -/

/-- The counter at which the search on the carry signer's table stops under `h` for seed `s` (`none` at the cap). -/
def winner (h : Hash) (s : BitVec 128) : Option Nat :=
  firstMatch h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 (canonSpine h s).xL
    SEARCH_CAP 0

/-- The carry table with the three values of trial `k` written in. -/
def searchedTable (h : Hash) (s : BitVec 128) (k : Nat) : TopTbl :=
  setSpine (trialA h (canonSpine h s).kl (canonSpine h s).kr k)
    (trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 k)
    (trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 k)
    (evalWithAnswerFn h (topTableM s))

theorem searchTbl_topTable (h : Hash) (s : BitVec 128) :
    searchTbl h (evalWithAnswerFn h (topTableM s)) = (winner h s).map (searchedTable h s) := by
  unfold searchTbl winner searchedTable
  rw [spineOf_topTable]

theorem winner_eq_some_iff {h : Hash} {s : BitVec 128} {k : Nat} :
    winner h s = some k ↔ k < SEARCH_CAP ∧
      trialHit h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7
        (canonSpine h s).xL k ∧
      ∀ j, j < k → ¬ trialHit h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7
        (canonSpine h s).xL j := by
  unfold winner
  rw [firstMatch_eq_some_iff]
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    exact ⟨by omega, h3, fun j hj => h4 j (Nat.zero_le j) hj⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨Nat.zero_le k, by omega, h3, fun j _ hj => h4 j hj⟩

theorem winner_eq_none_iff {h : Hash} {s : BitVec 128} :
    winner h s = none ↔ ∀ j, j < SEARCH_CAP →
      ¬ trialHit h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7
        (canonSpine h s).xL j := by
  unfold winner
  rw [firstMatch_eq_none_iff]
  constructor
  · intro hall j hj; exact hall j (Nat.zero_le j) (by omega)
  · intro hall j _ hj; exact hall j (by omega)

theorem winner_lt_cap {h : Hash} {s : BitVec 128} {k : Nat} (hw : winner h s = some k) : k < SEARCH_CAP :=
  (winner_eq_some_iff.mp hw).1

theorem evalWithAnswerFn_matchSearch_topTable (h : Hash) (s : BitVec 128) :
    evalWithAnswerFn h (matchSearch (evalWithAnswerFn h (topTableM s))) = (winner h s).map (searchedTable h s) := by
  rw [evalWithAnswerFn_matchSearch, searchTbl_topTable]

/-- Spine reads of the searched table. -/
theorem searchedTable_8_0 (h : Hash) (s : BitVec 128) (k : Nat) :
    merkleNodeOf (searchedTable h s k 8 0) = (canonSpine h s).xL := by
  unfold searchedTable
  rw [setSpine_8_0, topTable_canon h s 8 0 (by decide) (by decide)]
  rfl

theorem searchedTable_8_1 (h : Hash) (s : BitVec 128) (k : Nat) :
    searchedTable h s k 8 1 =
      trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 k := by
  unfold searchedTable
  rw [setSpine_8_1]

/-- Trial `0` recomputes the table's own three entries. -/
theorem trialAt_zero_canon (h : Hash) (s : BitVec 128) :
    trialA h (canonSpine h s).kl (canonSpine h s).kr 0 = canonTop h s 6 7 ∧
    trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 0 = canonTop h s 7 3 ∧
    trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 0 =
      canonTop h s 8 1 := by
  have e67 := canonTop_succ h s 5 7
  have e73 := canonTop_succ h s 6 3
  have e81 := canonTop_succ h s 7 1
  simp only [Nat.reduceAdd, Nat.reduceMul] at e67 e73 e81
  have hA : trialA h (canonSpine h s).kl (canonSpine h s).kr 0 = canonTop h s 6 7 := e67.symm
  have hB : trialB h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 0 = canonTop h s 7 3 := by
    unfold trialB; rw [hA]; exact e73.symm
  have hY : trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6 (canonSpine h s).s7 0 =
      canonTop h s 8 1 := by
    unfold trialY; rw [hB]; exact e81.symm
  exact ⟨hA, hB, hY⟩


end ShrincsGolfCandidate.Tail7
