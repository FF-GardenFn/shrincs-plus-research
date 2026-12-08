Working notes from the build of the pilot scheme correctness and count proofs; kept for their technical detail.

# SchemeCounts and SchemeCorrect for the 2,831-byte pilot

## Cause of the out-of-memory builds

Bisection: `SchemeTopSearch.lean` (the earlier shared helper, imported by both SC
modules) alone was killed at 20 GiB. Its `eval_buildL3HeapM_from_search` used `change` to replace
`buildL3HeapM`'s own `match` on `evalWithAnswerFn h (searchL3SpineM ⟨lvls⟩)` by a different
`match` on `l3SearchResult h seed`. Two different matchers on the same scrutinee are only
defeq after reducing the scrutinee to a constructor, so Lean (elaborator and kernel) evaluated
the search on the program-form heap, i.e. ran the whole 392,638-block build (512 leaves,
~935 chain steps each) with a symbolic hash. `eval_signingPreamble` had the same shape (simp
iota on a `match` over `evalWithAnswerFn h (buildL3HeapM ...)`).

## Discipline used in the SC files

1. Never compare two different `match`es (or a `match` and a function) whose scrutinee is an
   evaluated program (`evalWithAnswerFn h (buildL3HeapM ..)`, `l3SearchResult h seed`,
   `canonL3Heap h seed`, ...). Programs are rewritten at the monadic level first
   (`buildL3HeapM_eq`, `withSigningHeap_eq`, `keygenIdeal_eq`), where every scrutinee is a bound
   variable; observed results get names and are split with `cases` (which only abstracts).
2. One-step unfolding equations of the search at variable fuel are proved by `rfl` before the
   programs are made `local irreducible`; every later step uses them.
3. Branching that is instantiated later is stated through named functions on `PadResult`
   (`finishL3`, `signingFinish`, `keyOutput`, `afterBuild`), not inline `match`.
4. The concrete bound `TOP_TRIALS - 1` only ever appears as an argument; all search facts are
   proved by induction on a variable fuel.

## Files

- `SchemeTopSearch.lean` (new, shared by both SC modules): stopped-search evaluation, build/keygen/
  signing preamble decompositions.
- `SchemeCounts.lean`, `SchemeCorrect.lean`: rewritten.

## Compilation results
- Bisection: `SchemeTopSearch` alone (draft) killed at 20 GiB (build-ts1). Rewritten (no `change` across
  matchers, monadic decompositions, one-step `rfl` equations at variable fuel): compiles (build-ts2 had
  only small errors; fixed).
- `SchemeCounts` (rewritten, oracleCost ledger in two modes): first build killed at 20 GiB (build-c1).
  Cause: `rfl` closing arithmetic goals `l3HeapBase m + 2 * l3NonzeroTrials R + ... = ...` where the
  two sides were not syntactically aligned; the kernel (which ignores `irreducible`) reduced
  `l3NonzeroTrials (l3SearchResult h seed)` to compare with a literal, i.e. ran the search on the
  program-form heap. Fix: (a) such goals closed only by rewriting to syntactic equality
  (`if_pos rfl`, `Nat.add_zero`, `l3HeapBase_true`), (b) `ordinaryHeapEval` and `l3SearchResult` made
  `irreducible_def` (Mathlib), so neither the elaborator nor the kernel can ever unfold them.
  Build c3: `SchemeCounts` BUILD_EXIT=0.
- `SchemeCorrect` rewritten around a general frozen-heap predicate `TopHeapOK` (stored labels `T`,
  ordinary leaves, joins honest except at the output (6,7)), with canonical instances.
- `SchemeCorrect` first build (r1): no memory kill; 5 errors, one of them `(kernel) deep recursion` in
  `eval_signHtLayerM_gen`. Moving the top-layer verification into its own lemma
  (`eval_verifyHtLayerM_top_gen`, everything stated with `gd.htLeafAt 3` rather than tactic `let`s)
  removed it. Other fixes: `match (generalizing := false)` in `eval_signHtLayerM_budget` (the hypothesis
  `he` was otherwise captured as a second discriminant); projections instead of `obtain` on a match-typed
  hypothesis (max recursion); the do-notation of `htLeafPairsM` nests the continuations inside the `if`s,
  so its trace lemma uses a shape-agnostic `repeat' first ...`; `wireCircuit_inj` needs `ns2` given before
  `rfl` is elaborated.
- r5: SchemeCounts + SchemeCorrect BUILD_EXIT=0. r6: added `eval_frozenTopPath`, `frozenTopRestore`.
  r7: axiom check (temporary module, retired to work/) = [propext, Classical.choice, Quot.sound].

## Decisions
- `canonL3Heap` keeps the accepted two-argument form for the budget proof; the security proof's
  three-argument heap is `frozenL3Heap h seed w` (see INTERFACE.md, interface differences).
- Cost statements branch through named functions (`afterBuild`, `onFound`) rather than inline `match`,
  so instantiating them never compares two matchers over an observed result.
- Verifier: exact per-exit costs (`VerifyExit`) not provided; the bound
  `cost_verifyIdeal_le m : ≤ 2298 + 4·price` (2,322 blocks / 2,302 calls) is.

## Open
- Optional statements from the earlier INTERFACE, outside the two NEEDS files:
  exact per-exit verifier costs, compact-decode uniqueness lemmas (`accepted_compact_decode`,
  `restoredOpening`, `compactOpening_unique`, `authTopRestore_quotient`),
  `queryTrace_signIdealWithFuel_sublist`.
