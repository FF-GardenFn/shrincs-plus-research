Working notes from the build of the budget proof's scheme interfaces; kept for their technical detail.

# Scheme interfaces used in the budget proof

The port uses the deterministic lemmas present in SchemePadFacts, SchemeCorrect, and SchemeCounts. No additional scheme declarations are assumed.

- The top input vector follows from `eval_ordinaryL3HeapM_heap` and `heapInputs_ordinary`. The first projection of `fixedQueries_ordinarySpine h seed` identifies both operands of an ordinary top join.
- For a lower probe with valid digits and the actual leaf-one sibling, `eval_halfWalkM` and `halfCaptures_inputs` identify its input vector. The lower part of `fixedQueries_ordinarySpine` requires a canonical sibling. The general budget theorem `walk_clean` permits any supplied sibling; its private tree induction uses the node labels and query operands produced by that execution.
- `searchPadM_eq`, `padNonzeroM_zero_eq`, and `padNonzeroM_succ_eq` expose only the free test or one step. Bounds on the scan are proved with variable fuel. The ordinary top cost and final root cost use `compBlocks_ordinaryL3` and `cost_finishL3` with `buildL3HeapM_eq`.
- `htLayerFailsAt_iff` characterizes a WOTS miss. `eval_signHtLayerM_spec` distinguishes WOTS misses, exhausted pads, and successful openings. `signHtLayerWith_eq` and `layerChoiceM_eq` expose the signing continuations; `eval_signMemoWithFuel_found` connects the successful top search to the retry loop.
- For an arbitrary completion of the structural table, ordinary heap agreement follows from its query tags. Congruence of `heapForResult` combines this with agreement of `padOutcome`, including exhaustion.

Finite-table, probability, cache, and budget bounds are proved in the BUD files.
