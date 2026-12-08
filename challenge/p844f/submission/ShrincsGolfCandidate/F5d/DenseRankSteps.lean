import ShrincsGolfCandidate.F5d.DenseRank

/-!
# F5d · dense layer labels: additions to the ranking package

FF-GardenFn's file of the same name (Apache 2.0; submissions 8e750bc8 and c25fe452), on the tree of submission
ecf9306b (`F5_2871`). It imports `ShrincsGolfCandidate.F5d.DenseRank` and changes nothing in it. Changed from
the template: only the literals of `splitLo_values` follow the target sums of this tree.

* `splitPrefix_le_of_lt`, `splitPrefix_lt_lo`: the bracket's `u` is the first `u` with `r < H u`, and
  `H u = 0` below `u₀` (for the routine's search over the table of prefixes).
* Evaluation with a precomputed list of rows (`cntTab`, `cntVia`): `unrankListFast`, `splitPrefixFast`,
  `rankOfFast`, each proved equal to the original (`cntVia_cntTab`), for test vectors and table bytes.
-/

namespace ShrincsGolfCandidate.F5d

open BigOperators
open ShrincsGolfCandidate.F5_2871.Digits

/-- `u₀` on the current target sums (`htTargetSum`): `s - b (w - 1)` = 444 - 420, 517 - 462, 610 - 561,
851 - 680. These literals follow the sums: when a sum changes, re-state them (here only). -/
theorem splitLo_values :
    splitLo ⟨0, by decide⟩ = 24 ∧ splitLo ⟨1, by decide⟩ = 55 ∧
    splitLo ⟨2, by decide⟩ = 49 ∧ splitLo ⟨3, by decide⟩ = 171 := by decide

/-- The bracket's `u` is the first `u` with `r < H u`: every earlier prefix is at most `r`. -/
theorem splitPrefix_le_of_lt (l : Fin 4) {r u u' : Nat} (h1 : splitBefore l u ≤ r) (hu : u' < u) :
    splitPrefix l u' ≤ r :=
  Nat.le_trans (psum_mono _ (show u' + 1 ≤ u by omega)) h1

/-- `H u = 0` below `u₀`. -/
theorem splitPrefix_lt_lo (l : Fin 4) {u : Nat} (hu : u < splitLo l) : splitPrefix l u = 0 := by
  have h := psum_mono (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l))
    (show u + 1 ≤ splitLo l by omega)
  have h0 : psum (splitTerm (cnt (htW l)) (denseA l) (denseB l) (htTargetSum l)) (splitLo l) = 0 :=
    split_psum_lo (htW l) (denseA l) (denseB l) (htTargetSum l)
  unfold splitPrefix
  omega

/-! ### Evaluation with a precomputed table (same values, proved equal)

`cnt w i j` recomputes rows `0 .. i` at every call. For evaluating `unrank` or the split prefixes in
compiled code (test vectors, table bytes), read the counts from `cntTab`, rows computed once;
`cntVia_cntTab` says the values are the same function. -/

theorem rowGet_cntRow (w i j : Nat) : rowGet (cntRow w i) j = cnt w i j := rfl

/-- Rows `0 .. n - 1` of the count table. -/
def cntTab (w n : Nat) : List (Array Nat) :=
  (List.range n).map (cntRow w)

/-- `cnt w` read from a list of rows where the list covers the row, recomputed otherwise. -/
def cntVia (T : List (Array Nat)) (w i j : Nat) : Nat :=
  if i < T.length then rowGet (T.getD i #[]) j else cnt w i j

theorem cntTab_getD (w n : Nat) {i : Nat} (h : i < n) : (cntTab w n).getD i #[] = cntRow w i := by
  simp [cntTab, h]

theorem cntVia_cntTab (w n : Nat) : cntVia (cntTab w n) w = cnt w := by
  funext i j
  unfold cntVia
  by_cases h : i < (cntTab w n).length
  · rw [if_pos h]
    exact congrArg (fun row => rowGet row j) (cntTab_getD w n (by simpa [cntTab] using h))
  · rw [if_neg h]

/-- `unrankList` evaluated through the table of rows `0 .. b`. -/
def unrankListFast (l : Fin 4) (r : Nat) : List Nat :=
  unrankWith (cntVia (cntTab (htW l) (denseB l + 1)) (htW l)) (htW l) (denseA l) (denseB l)
    (htTargetSum l) r

theorem unrankListFast_eq (l : Fin 4) (r : Nat) : unrankListFast l r = unrankList l r := by
  unfold unrankListFast unrankList
  rw [cntVia_cntTab]

/-- `splitPrefix` evaluated through the table of rows `0 .. b`. -/
def splitPrefixFast (l : Fin 4) (u : Nat) : Nat :=
  psum (splitTerm (cntVia (cntTab (htW l) (denseB l + 1)) (htW l)) (denseA l) (denseB l)
    (htTargetSum l)) (u + 1)

theorem splitPrefixFast_eq (l : Fin 4) (u : Nat) : splitPrefixFast l u = splitPrefix l u := by
  unfold splitPrefixFast splitPrefix
  rw [cntVia_cntTab]

/-- `rankOf` evaluated through the table of rows `0 .. b`. -/
def rankOfFast (l : Fin 4) (d : Fin (htL l) → Nat) : Nat :=
  rankWith (cntVia (cntTab (htW l) (denseB l + 1)) (htW l)) (denseA l) (denseB l) (htTargetSum l)
    (List.ofFn d)

theorem rankOfFast_eq (l : Fin 4) (d : Fin (htL l) → Nat) : rankOfFast l d = rankOf l d := by
  unfold rankOfFast rankOf
  rw [cntVia_cntTab]

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.splitPrefix_le_of_lt
#print axioms ShrincsGolfCandidate.F5d.splitPrefix_lt_lo
#print axioms ShrincsGolfCandidate.F5d.cntVia_cntTab
#print axioms ShrincsGolfCandidate.F5d.unrankListFast_eq
