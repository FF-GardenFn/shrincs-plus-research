Working notes from the build of the 2,831-byte scheme proof interfaces; kept for their technical detail.

# Compiled scheme interfaces for the 2,831-byte pilot

Files (all in `ShrincsGolfCandidate.M167_2832`, namespace `...Scheme`):
- `SchemeTopSearch.lean` (new; imports `Scheme`, `Mathlib.Tactic.IrreducibleDef`): shared by both SC
  modules. `SchemeCounts` imports it; `SchemeCorrect` imports it and `SchemeCorrectBgs`.
- `SchemeCounts.lean`, `SchemeCorrect.lean`: rewritten.

Notation: `R := l3SearchResult h seed`, `T := l3NonzeroTrials R` (winning tweak, 32,767 on
exhaustion), `C := l3CommitCharge R` (1 iff found), `N k i := htTreeNode h seed 3 0 k i`.

## Avoiding kernel reduction

`ordinaryHeapEval` and `l3SearchResult` are `irreducible_def`s: neither Lean nor the kernel can unfold
them (use `ordinaryHeapEval_def`, `l3SearchResult_def`, `eval_searchL3SpineM_ordinary`,
`ordinaryHeapEval_eq`). Do not prove anything about `evalWithAnswerFn h (buildL3HeapM ...)` or
`evalWithAnswerFn h (searchL3SpineM ...)` by `rfl`/`change`/`show`/`decide` across two different
`match`es: that makes the kernel run the 392,638-block build and was the cause of the 20-44 GiB kills.
Split observed results with `cases`, and rewrite with the lemmas below.

## SchemeTopSearch (shared)

- `l3Candidate h d left6 left7 t : L3Spine`; `searchL3NonzeroM_zero_eq`, `searchL3NonzeroM_succ_eq`,
  `searchL3SpineM_eq` (one-step `rfl` unfoldings); `eval_searchL3NonzeroM_zero/_succ/_spec`.
- `@[reducible] def ordinaryL3BuildM seed : OC L3Heap` (leaves, then levels, `pure ⟨levels⟩`;
  the ordinary seed in the security and budget proofs).
- `irreducible_def ordinaryHeapEval h seed : L3Heap`; `eval_ordinaryL3BuildM : E (ordinaryL3BuildM seed) = ordinaryHeapEval h seed`.
- `irreducible_def l3SearchResult h seed := E (searchL3SpineM (ordinaryHeapEval h seed))`;
  `eval_searchL3SpineM_ordinary`.
- `finishL3`, `buildL3HeapM_eq`, `eval_buildL3HeapM`, `eval_finishL3_exhausted/_found`,
  `eval_buildL3HeapM_from_search : E (buildL3HeapM seed root) = match R with | .exhausted => .exhausted | .found w => .found ((ordinaryHeapEval h seed).freeze w, E (l3RootM ((ordinaryHeapEval h seed).freeze w) root))`.
- `keyOutput`, `keygenIdeal_eq`, `eval_keyOutput_found`; `l3NonzeroTrials`, `l3CommitCharge`.
- `signingFinish`, `withSigningHeap_eq`, `eval_signingFinish_found`, `eval_signingPreamble` (match on
  `E (buildL3HeapM (skSeedOf sk) false)`), `eval_signingPreamble_search` (match on `R`).

## SchemeCounts

Ledger: `queryPrice m n`, `oracleCost m h p` (`m = true`: blocks, `oracleCost_blocks : oracleCost true h p = compBlocks h p`;
`m = false`: one per call, `oracleCalls h p := oracleCost false h p`; repeats count).

Accepted statements kept unchanged: `compBlocks_htLeafOneChainM_none`, `compBlocks_htLeafPairsM_none`,
`compBlocks_htLeafM_none_3` (941), `compBlocks_htPadLeafM` (7), `compBlocks_bgsVerifyOwnerClimbM`,
`compBlocks_bgsVerifyRoundM_11/_mid/_0`, `compBlocks_bgsVerifyMerkleM`, `compBlocks_bgsVerifyFtsM` (541),
`compBlocks_htVerifyChainsM`, `compBlocks_htVerifyClimbM`.

Changed accepted statements (same names):
- `compBlocks_buildL3HeapM_false h s : compBlocks h (buildL3HeapM s false) = 392638 + 2 * T`.
- `compBlocks_buildL3HeapM_true h s : ... = 392638 + 2 * T + C`.
- `compBlocks_keygenIdeal h sk : ... = 392638 + 2 * T + C` (with `seed = skSeedOf sk`).
- `compBlocks_verifyHtLayerM_le h gd p (topCarry : Nat) ly hly l r : ≤ 1 + htV ly + WOTS_LEAF_BLOCKS + (if ly < 3 then htHeight ly - 1 else htHeight 3)`.
- `compBlocks_verifyIdeal_le h pk msg (sig : CompactSig) : compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS`.

New:
- `l3HeapBase m` (392,638 / 390,078), `l3HeapBase_true/_false`; `cost_ordinaryL3BuildM`;
  `compBlocks_ordinaryL3 h seed : compBlocks h (ordinaryL3BuildM seed) = 392638` (budget bound).
- `cost_searchL3SpineM m h hp : oracleCost m h (searchL3SpineM hp) = 2 * l3NonzeroTrials (E (searchL3SpineM hp))`.
- `cost_finishL3`, `cost_buildL3HeapM m h seed root : = l3HeapBase m + 2 * T + (if root then C else 0)`.
- `compBlocks_buildL3HeapM_floor h seed root : 392638 ≤ compBlocks h (buildL3HeapM seed root)` (security bound).
- `cost_keygenIdeal m h sk : = l3HeapBase m + 2 * T + C`; `oracleCalls_keygenIdeal : = 390078 + 2 * T + C`;
  `keygenIdeal_exhausted_cost (he : R = .exhausted) : blocks 458172 ∧ calls 455612`.
- `afterBuild tail : PadResult L3Spine → Nat` (0 on exhaustion, `1 + tail w` on `.found w`),
  `afterBuild_exhausted/_found`.
- `cost_signingPreamble m h sk msg run : oracleCost m h (signingOutput <$> withSigningHeap sk msg run) = l3HeapBase m + 2 * T + afterBuild (fun w => oracleCost m h (run ((ordinaryHeapEval h seed).freeze w) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))))) R`.
- `cost_signIdealWithFuel`, `cost_signIdealPlainWithFuel` (instances), `compBlocks_signIdeal`,
  `oracleCalls_signIdeal` (full fuel), `signIdealWithFuel_exhausted_cost (he) : blocks 458172 ∧ calls 455612`.
- `cost_verifyHtLayerM_le m ...` (either ledger), `cost_verifyIdeal_le m h pk msg sig : oracleCost m h (verifyIdeal pk msg sig) ≤ 2298 + 4 * queryPrice m WOTS_LEAF_BLOCKS`,
  `oracleCalls_verifyIdeal_le : ≤ 2302`.

## SchemeCorrect

Kept unchanged (accepted statements): helpers, `evalWithAnswerFn_searchLoop_some`,
`wotsValidX_ne_step1Idx`, `htChainVal`, `htSeedVal`, `htLeafEnd`, `htLeafMid`, `htLeafRaw`, `htPadLeafRaw`,
`htTreeNode`, `eval_htLeafM_spec`, `eval_htLeafSkipM_eq`, `l3LevelList`, `eval_htSubtreeM_spec`,
`htCanonCur`, `htCanonAuth0`, `htLayerFailsAt`, `htLayerFails3`, `htLayerFails2`, `gd_htTree_eq`,
`gd_htLeafAt_lt`, `htN_even`, `htN_le_pow_height`, `MemoSound`, `queryTrace` (+ `_pure/_hQuery/_bind`),
`compBlocks_eq_sum_queryTrace`, `eval_signTryLoopMemo_eq_plain`, `queryTrace_signTryLoopMemo_sublist`,
`compBlocks_signIdeal_le_plain`, `eval_signIdeal_eq_plain` (all at `Option CompactSig`).

Heap and search:
- `ordinaryL3Heap h seed := ⟨(List.range 9).map (l3LevelList h seed)⟩`, `ordinaryL3Heap_level_getD`,
  `ordinaryHeapEval_eq : ordinaryHeapEval h seed = ordinaryL3Heap h seed`, `eval_ordinaryL3BuildM_heap`.
- `topCandidate h seed t := l3Candidate h (N 6 7) (N 6 6) (N 7 2) t`, `topCandidate_zero`.
- `l3SearchResult_spec h seed : match R with | .exhausted => ∀ t < TOP_TRIALS, (topCandidate h seed t).right.toNat % 256 ≠ (N 8 0).toNat % 256 | .found w => w.tweak < TOP_TRIALS ∧ w = topCandidate h seed w.tweak ∧ (hit at w.tweak) ∧ ∀ j < w.tweak, ¬hit j`.
- `winner_labels (hw : R = .found w)`: interval/parent/right as hash equations on the ordinary siblings.
- `frozenL3Heap h seed w := (ordinaryL3Heap h seed).freeze w` (ANY spine), `frozenL3Heap_level_getD`,
  `frozenL3Heap_topLeft`, `frozenL3Heap_topRight`.
- `canonL3Heap h seed : L3Heap := canonOfSearch h seed R` (accepted arity: the frozen heap of the winner;
  the ordinary heap on exhaustion, which no program returns), `canonL3Heap_of_found/_of_exhausted`,
  `canonL3Heap_eq_build` (budget proof), `canonL3Heap_level_getD : ... = frozenL3Node h seed k idx`,
  `canonL3Heap_topLeft/_topRight/_topSib`.
- `frozenL3Node h seed k i := searchNode h seed R k i`, `frozenL3Node_of_found`, `frozenL3Node_ordinary`,
  `frozenL3Node_leaf`, `frozenL3Node_inMerkle`, `frozenL3Node_parent` (every join below the halves except
  the output at (6,7)), `frozenHalves_agree (hs : R ≠ .exhausted)`.
- `htRoot3Raw h seed := h (wireH 3 0 0 8 (frozenL3Node h seed 8 0) (frozenL3Node h seed 8 1))`,
  `canonRootOutput`, `eval_buildL3HeapM_spec : E (buildL3HeapM s b) = match R with | .exhausted => .exhausted | .found _ => .found (canonL3Heap h s, canonRootOutput h s b)`,
  `eval_keygenIdeal : E (keygenIdeal sk) = match R with | .exhausted => none | .found _ => some (pkRootOf (htRoot3Raw h (skSeedOf sk)))`,
  `eval_buildL3HeapM_false_search`, `eval_keygenIdeal_search` (security proof).

Signing and verification:
- `structure TopHeapOK h seed hp T` (level/leaf/join/merkle), `canon_topHeapOK`, `ordinary_topHeapOK`.
- `eval_signHtLayerM_gen h seed hp T hT gd hly l r` (any such heap): as accepted, plus in the verifier
  clause the premise `ly = 3 → p.authTopRem = clearTopQuotient (authTopStrip (hp.topSib gd.lf3.val)).1 ∧ hp.topLeft.toNat % 256 = hp.topRight.toNat % 256`;
  the verifier is called with carry `(authTopStrip (hp.topSib gd.lf3.val)).2`; top output
  `some ((0,0), h (wireH 3 0 0 8 hp.topLeft hp.topRight))`.
- `eval_signHtLayerM_spec` (canonical; premise `... ∧ R ≠ .exhausted`; top output `htRoot3Raw`).
- `eval_signHtLayerM_fail_gen` (any heap with ordinary leaf row) and `eval_signHtLayerM_budget` (budget proof).
- `eval_signAttemptM_gen` (success clause: `decodeHMsgTarget ... = some gd → halves agree → verifyIdeal (pkRootOf (h (wireH 3 0 0 8 hp.topLeft hp.topRight))) msg sig = true`),
  `eval_signAttemptM_spec` (canonical: `decodeHMsgTarget ... = some gd → R ≠ .exhausted → E (verifyIdeal (pkRootOf (htRoot3Raw h s)) msg sig) = true`).
- `signAttemptM_layers_gen`, `signAttemptM_found_layers`, `signAttemptM_failed_layer` (security proof,
  on `frozenL3Heap h seed w`).
- `onFound`, `onFound_exhausted/_found`, `eval_signingPreamble_canon`, `signIdealWithFuel_exhausted`.
- `honest_correct h sk msg (sig : CompactSig) (hs : E (signIdeal sk msg) = some sig) : ∃ pk, E (keygenIdeal sk) = some pk ∧ E (verifyIdeal pk msg sig) = true`;
  `honest_correct_of_keygen`.
- Trace: `fixedQueries` (abbrev of `queryTrace`), `ordinaryL3_trace_sites` (budget proof),
  `ordinaryL3_spine_queries` (security proof).
- Frozen top facts: `eval_frozenTopPath h seed (hlf : lf < htN 3) lastRaw` (every live leaf's path through
  the canonical frozen heap climbs to `frozenL3Node h seed 8 (lf / 256)`), `frozenTopRestore h seed
  (hs : R ≠ .exhausted) (hlf : lf < 512)` (late restoration from the byte-cleared quotient and the residue
  returns `(canonL3Heap h seed).topSib lf`).

## Interface differences

1. The security interface requires `canonL3Heap (h) (seed) (w : L3Spine)`. The budget interface requires
   `canonL3Heap h seed` (two arguments, `canonL3Heap_eq_build`), which is also the accepted arity. Kept the
   two-argument `canonL3Heap`; the security proof's three-argument heap is `frozenL3Heap h seed w`
   (same definition, `(ordinaryL3Heap h seed).freeze w`). Every security statement written with
   `canonL3Heap h seed w` is provided verbatim with `frozenL3Heap h seed w`: `frozenL3Heap_level_getD`,
   `frozenL3Heap_topLeft`, `frozenL3Heap_topRight`, `eval_buildL3HeapM_false_search`,
   `eval_keygenIdeal_search`, `signAttemptM_found_layers`, `signAttemptM_failed_layer`.
2. `eval_keygenIdeal_search`: the leading `let seed := skSeedOf sk` is written out
   (`skSeedOf sk` in place of `seed`); same proposition.
3. `fixedQueries` is an `abbrev` for `queryTrace`; `ordinaryL3BuildM` is a
   `@[reducible] def` in `SchemeTopSearch`; the budget proof permits a reducible alias on either side.
4. `l3SearchResult` and `ordinaryHeapEval` are `irreducible_def`s (kernel-opaque); unfold through
   `l3SearchResult_def`, `ordinaryHeapEval_def` (generated), or the evaluation lemmas.
5. The earlier INTERFACE described inline-`match` cost statements and an exact
   cost per verifier exit (`VerifyExit`, `verifyExit`, `passedHtGates`, `verifyIdeal_late_range_cost`).
   Provided instead: `afterBuild`-based cost statements, and the bound `cost_verifyIdeal_le`
   (`≤ 2298 + 4·price`, i.e. 2,322 blocks / 2,302 calls on every path). Not provided:
   `VerifyExit` exact costs, `frozenTop_order`/`frozenTopQuotient`/`eval_frozenTopOpening` (their content is
   inside `eval_verifyHtLayerM_top_gen`, `eval_frozenTopPath`, `frozenTopRestore`), `accepted_compact_decode`,
   `restoredOpening`, `compactOpening_unique`, `authTopRestore_quotient`,
   `queryTrace_signIdealWithFuel_sublist`.

## Validation

Compiled with the accepted toolchain: `SchemeCounts` and `SchemeCorrect` (and the new
`SchemeTopSearch`) BUILD_EXIT=0; no `sorry`, no new axiom, no `native_decide`; a temporary module
(retired scratch file `SCAxiomCheck.lean`) printed `[propext, Classical.choice, Quot.sound]` for a theorem
depending on 32 of the statements above, including `honest_correct`, `compBlocks_verifyIdeal_le`,
`compBlocks_keygenIdeal`, `cost_signingPreamble`, the security and budget statements and the trace facts.
