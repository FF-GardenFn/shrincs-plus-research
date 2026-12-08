Working notes from the build of the F5 digit ranking and unranking functions; kept for their technical detail.

# f5 · ranking package (`F5d/DenseRank.lean`)

Contract: `SPEC.md` sections 2 and 3.
One file: `lean/ShrincsGolfCandidate/F5d/DenseRank.lean`, namespace `ShrincsGolfCandidate.F5d`, imports only
the leader's `ShrincsGolfCandidate.F5_2871.Digits` (which brings Mathlib).

## State

The ranking interface and its proofs build in two modules:
- `F5d/DenseRank.lean` (938 lines, used by the core and wire modules): the
  definitions, the five SPEC theorems, the counting and split-table theorems, the machine step lemmas and the
  word-size fits. The diagnostic overlay used `F5_OVERLAY=<dir> tools/vmbuild.sh f-rank ...`.
- `F5d/DenseRankSteps.lean` (imports DenseRank): later additions, namely `splitPrefix_le_of_lt`, `splitPrefix_lt_lo` and the evaluation section (`cntTab`,
  `cntVia`, `*Fast`).

Last build of both: `F5_OVERLAY=<scratch> tools/vmbuild.sh f-rank ShrincsGolfCandidate.F5d.DenseRank
ShrincsGolfCandidate.F5d.DenseRankSteps` gives `BUILD_EXIT=0 LOG=f-rank-20261206T043534.log`.
The overlay copies are byte-identical to the compiled files. Every `#print axioms` line (DenseRank 929 to
938, DenseRankSteps 91 to 94) shows only `propext, Classical.choice, Quot.sound`. No `sorry`, `admit`, `axiom`, `#eval`, `run_cmd`, `elab`, `macro`, `syntax`, `unsafe`,
`extern`, `implemented_by`, `native_decide`. No kernel evaluation of any table: the only `decide` calls
are on the layer constants (`denseA_values`, `htW l ^ denseB l < 2^63`, `layerCount l < 2^128`).

Order check outside Lean (`./work/f-rank/order_check.py`,
scratch; a literal Python mirror of the Lean
definitions, not the Lean code itself): for every `w ≤ 5`, `L ≤ 6` and every `s`, `unrank r` is exactly the
`r`-th tuple of the SPEC key order (26,214 tuples); on the four layers, keys strictly increase across both
sides of every split boundary, the first and last ranks and 200 random ranks.

## Ranking interface

```lean
def cnt (w i j : Nat) : Nat                          -- rowGet (cntRow w i) j; rows built once per call
def splitPrefix (l : Fin 4) (u : Nat) : Nat           -- H u = psum (splitTerm (cnt w) a b s) (u + 1)
def unrank (l : Fin 4) (r : Nat) : Fin (htL l) → Nat  -- fun c => (unrankList l r).getD c 0
def rankOf (l : Fin 4) (d : Fin (htL l) → Nat) : Nat  -- rankWith (cnt w) a b s (List.ofFn d)
theorem unrank_lt (l) {r} (hr : r < layerCount l) (c) : unrank l r c < htW l
theorem unrank_sum (l) {r} (hr : r < layerCount l) : ∑ c, unrank l r c = htTargetSum l
theorem rankOf_lt (l) {d} (hd : ∀ c, d c < htW l) (hs : ∑ c, d c = htTargetSum l) : rankOf l d < layerCount l
theorem rankOf_unrank (l) {r} (hr : r < layerCount l) : rankOf l (unrank l r) = r
theorem unrank_rankOf (l) {d} (hd : ∀ c, d c < htW l) (hs : ∑ c, d c = htTargetSum l) : unrank l (rankOf l d) = d
```

Layer constants: `denseA l = htL l / 2` (11, 11, 10, 10), `denseB l = htL l - denseA l` (12, 11, 11, 10),
`splitLo l` = u₀ (0, 43, 27, 128), `splitHi l` = u₁ (385, 451, 510, 680); `*_values` theorems by `decide`.

## Counts (item 1)

- `cnt_zero : cnt w 0 j = if j = 0 then 1 else 0`;
  `cnt_succ : cnt w (i+1) j = ∑ d ∈ range w, if d ≤ j then cnt w i (j - d) else 0` (the SPEC recursion);
  `cnt_eq_zero_of_lt : i * (w-1) < j → cnt w i j = 0`; `cnt_one`; `cnt_le_pow : cnt w i j ≤ w ^ i`.
- `cnt_eq_card w k s : cnt w k s = (univ.filter (fun f : Fin k → Fin w => ∑ i, (f i).val = s)).card`
  (the bijection step is the leader's own, copied from `Digits.lean`, credited in the header).
- `cnt_add : cnt w (a + b) s = ∑ j ∈ range (s+1), cnt w a j * cnt w b (s - j)` (convolution).
- Symmetry: not needed, not proved.

## Split table (item 2)

- `splitPrefix_hi l : splitPrefix l (splitHi l) = layerCount l` and `splitPrefix_top` (at `u = s`), through
  `cnt_layer : cnt (htW l) (denseA l + denseB l) (htTargetSum l) = layerCount l`, which is
  `cnt_eq_card` composed with the leader's `card_tuples_sum_eq_layerCount`. No second constant, no kernel
  computation.
- `splitBefore l u` = `H (u - 1)` with the SPEC's convention `H (u₀ - 1) = 0`:
  `splitPrefix_eq_splitBefore : splitPrefix l u = splitBefore l (u+1)` (rfl),
  `splitBefore_eq_splitPrefix : 0 < u → splitBefore l u = splitPrefix l (u-1)`,
  `splitBefore_lo : splitBefore l (splitLo l) = 0`, (DenseRankSteps) `splitPrefix_lt_lo : u < u₀ → splitPrefix l u = 0`,
  `splitPrefix_eq_add : u ≤ s → splitPrefix l u = splitBefore l u + cnt w a u * cnt w b (s - u)`,
  `splitPrefix_mono`, `splitPrefix_le_layerCount`.

## Step lemmas for the machine (item 5)

- Split search: `split_bracket_exists` (every `r < C` has `u₀ ≤ u ≤ u₁` with
  `splitBefore l u ≤ r < splitPrefix l u`), `split_bracket_unique` (that `u` is unique);
  in DenseRankSteps, `splitPrefix_le_of_lt` (every earlier prefix is `≤ r`, so it is the first `u` with
  `r < H u`).
- Division: `unrankList_of_bracket : splitBefore l u ≤ r → r < splitPrefix l u → u ≤ s ∧ unrankList l r =
  unrankAt (cnt w) w a b s u (r - splitBefore l u)` and `unrankAt_def` (left half of rank
  `q / cnt w b (s-u)` among sum `u`, then right half of rank `q % cnt w b (s-u)` among sum `s - u`).
- One digit of a half (generic in `w`, remaining length, remaining sum): `halfUnrank_one` (last digit =
  remaining sum), `halfUnrank_succ_succ` (rfl unfolding), `scan_succ` (one probe, rfl), `digitTerm_of_le`
  (`d ≤ t → digitTerm (cnt w) m t d = cnt w m (t - d)`), `digit_probe` (loop invariant
  `psum (digitTerm (cnt w) m t) d + r' < cnt w (m+1) t` gives `d < w ∧ d ≤ t`, so the probe reads a real table
  entry), `digit_scan_eq` and `halfUnrank_step` (the bracket `psum d ≤ r < psum (d+1)` gives the digit `d` and
  the next rank `r - psum d`). Generic: `scan_spec`, `scan_eq_of_bracket`, `psum_unique`.
- Word sizes: `cnt_lt_pow63 l (hi : i ≤ denseB l) j : cnt (htW l) i j < 2^63` (so `< 2^64`, `cnt_lt_pow64`;
  `denseA_le_denseB` covers the left half), `splitPrefix_lt_pow128`, `layerCount_lt_pow128`.

## Evaluation (for test vectors and table bytes)

`cnt` recomputes rows `0..i` at every call, and `unrank` calls it per probe, so direct evaluation is slow. Use the
`*Fast` forms in DenseRankSteps, proved equal: `unrankListFast_eq`, `splitPrefixFast_eq`, `rankOfFast_eq` (all by
`cntVia_cntTab : cntVia (cntTab w n) w = cnt w`; `cntTab w n` = rows `0..n-1` as a list computed once).
For table bytes, read rows directly: `cntRow w i` is an `Array` of size `i * (w-1) + 1` (`cntRow_size`) and
`rowGet_cntRow : rowGet (cntRow w i) j = cnt w i j` (rfl).

## Interpretations of the SPEC

1. `cnt` is defined by rows (`Array.ofFn` per row, `cntRow`), not by the naive recursion, so that it can be
   evaluated; the SPEC recursion is the theorem `cnt_succ` (and `cnt_zero`).
2. `H (u - 1)`: `splitBefore l u` is the exclusive prefix (left sums `< u`); for `u = u₀ = 0` (layer 0)
   `splitPrefix l (u₀ - 1)` in Nat would be `H 0 ≠ 0`, so the convention `H (u₀ - 1) = 0` is carried by
   `splitBefore`, not by `splitPrefix` at `u - 1`.
3. "Take the first `u` with `r < H u`": `unrank` scans `u = u₀, u₀+1, …` subtracting each block size (`scan`,
   fuel `s + 1 - u₀`). The binary search of the routine is related to it through the bracket lemmas above.
4. The digit search in a half has fuel `w` and a guarded count `digitTerm` (0 when `d > t`); on valid input
   neither the guard nor the fuel is reached (`digit_probe`). The last digit of a half is the remaining sum
   with no search (`halfUnrank_one`), as the SPEC says.
5. Out-of-range ranks: `unrank` is total; its value for `r ≥ layerCount l` is unspecified (whatever the scans
   return); `rankOf` of an invalid tuple likewise.

## What is left / possible follow-ups

- An optional order theorem would show that `rankOf` is monotone in the SPEC key. The definitions specify the order; only the Python mirror checks it explicitly.
