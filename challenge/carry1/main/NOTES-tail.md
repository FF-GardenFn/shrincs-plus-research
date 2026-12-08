Working notes from the build of the seven-bit tail on Carry1; kept for their technical detail.

# Tail on the carry scheme (2,874 → 2,873 bytes): ideal layer

The tail on Carry1 is unfinished and was superseded by the merged 2,871-byte design. Its ideal modules are under `lean/ShrincsGolfCandidate/Tail7/`.
Build: `CARRY_OVERLAY=carry1/main/lean carry1/tools/vmbuild.sh c-tail ShrincsGolfCandidate.Tail7.<M>`.

## Builds
- Receipts `Tail7.SchemeLemmas Tail7.SchemeStatic Tail7.Verify7`: BUILD_EXIT=0,
  `c-tail-20261206T034507.log`; independent rebuild 2,736 jobs, exit 0. No `sorry`; the
  `#print axioms` lines shown are `[propext, Classical.choice, Quot.sound]`.
- `Tail7.SchemeSwapTable` (WIP, imported by nothing): BUILD_EXIT=1, `c-tail-20261206T035533.log`,
  one kernel timeout (below).
- Five SchemeLemmas builds died with EXIT 143 (30G cap) before the kernel rules below
  were applied; `…T033812.log` is the swap-table proof at maxHeartbeats 1000000, also killed by the cap.

## Files (import order)
- `Scheme.lean`: definitions.
- `SchemeBase → SchemeWinner → SchemeEval → SchemeSign → SchemeCost → SchemeLemmas` (receipt; SchemeLemmas holds
  only the `#print axioms`).
- `SchemeSwap` (swapQ, swapHash, HandleHdr, word1/setWord1, OnlyQ = local copy of the leader's OnlyQueries, NoHandle;
  ported from tail9 `Security/Weight.lean` + `StaticSwap.lean`) → `SchemeStatic` (NoHandle of the carry signer and of
  the table off the handle, `TableSwap`, the `_of_winner_swap` lemmas under `TableSwap`).
- `Codec7` → `Verify7` (the dropped byte).
- `SchemeSwapTable` (WIP, does not build; header gives the failing point).

## Definitions (Scheme.lean)
- `S7_BYTES = 2873`, `SEARCH_CAP = 12288`, `sizes7`, `C7_LIMIT = 574600`.
- `f7 x = x.extractLsb' 51 7` (node bits 51..57 = raw bits 35..41 of `auth[3][8]` = signature bits 22984..22990),
  `mask7 = BitVec.ofNat 129 127 <<< 51`, `copy7 src dst = (dst &&& ~~~mask7) ||| (src &&& mask7)`.
- `dropByte t = t.setWidth (8 * S7_BYTES)`, `padByte s = s.setWidth (8 * S_BYTES)`.
- Table coordinates (`topTableM`: `tbl k j`, height `k`, global index `j`): `spineOf tbl = ⟨mno (tbl 5 14),
  mno (tbl 5 15), mno (tbl 6 6), mno (tbl 7 2), mno (tbl 8 0)⟩` (kl, kr, s6, s7, xL).
- `setSpine a b y tbl k j = if k = 6 ∧ 7 ≤ j then a else if k = 7 ∧ 3 ≤ j then b else if k = 8 ∧ 1 ≤ j then y
  else tbl k j` (the indices topTableM's table resolves to the spine nodes (6,7), (7,3), (8,1)).
- `matchLoop kl kr s6 s7 xL fuel c`: queries `wireH 3 c 7 5 kl kr`, `wireH 3 0 3 6 s6 (mno a)`,
  `wireH 3 0 1 7 s7 (mno b)`, stops when `f7 (mno y) = f7 xL`; trial 0 re-queries the table's own three frames
  (3 blocks per trial INCLUDING trial 0).
- `matchSearch`, `keygenIdeal7` (topTableM, search, `wireH 3 0 0 8 (mno (tbl 8 0)) (mno (tbl 8 1))`),
  `signWithTable sk msg rAns tbl` (the carry signer after its table build), `signIdeal7` (PRF, topTableM, search,
  signWithTable, `.map dropByte`), `topTail7` (8 climb levels, then `copy7 (mno mid) node`, then the root hash),
  `verifyHtLoop7`, `verifyCore7`, `verifyIdeal7` (padByte, then the carry decode), `idealProgram7`.

## Proved (all built)
- Search: `evalWithAnswerFn_matchLoop : eval h (matchLoop kl kr s6 s7 xL fuel c) = (firstMatch h kl kr s6 s7 xL fuel
  c).map (trialAt h kl kr s6 s7)`; `firstMatch_eq_some_iff`, `firstMatch_eq_none_iff`, `trialCount_of_some/_none`.
- `canonSpine h s := ⟨mno (canonTop h s 5 14), …, mno (canonTop h s 8 0)⟩`; `spineOf_topTable : spineOf (eval h
  (topTableM s)) = canonSpine h s`; `canonTop_succ`; `trialAt_zero_canon` (trial 0 = canonTop (6,7), (7,3), (8,1)).
- `winner h s := firstMatch h (canonSpine h s).kl … (canonSpine h s).xL SEARCH_CAP 0`;
  `winner_eq_some_iff : winner h s = some k ↔ k < SEARCH_CAP ∧ trialHit … k ∧ ∀ j < k, ¬ trialHit … j`;
  `winner_eq_none_iff`; `searchedTable h s k := setSpine (trialA …) (trialB …) (trialY …) (eval h (topTableM s))`;
  `evalWithAnswerFn_matchSearch_topTable : eval h (matchSearch (eval h (topTableM s))) = (winner h s).map
  (searchedTable h s)`.
- Key generation: `evalWithAnswerFn_keygenIdeal7 : eval h (keygenIdeal7 sk) = (winner h s).map (fun k => pkRootOf
  (h (wireH 3 0 0 8 (canonSpine h s).xL (mno (trialY h … k)))))`, `_of_winner`, `_of_winner_none`.
- Signing: `evalWithAnswerFn_signIdeal : eval h (signIdeal (sk,msg)) = eval h (signWithTable sk msg (h (wirePrfMsg
  (skPrfOf sk) msg)) (eval h (topTableM (skSeedOf sk))))`; `evalWithAnswerFn_signIdeal7_of_winner : winner = some k →
  eval h (signIdeal7 (sk,msg)) = (eval h (signWithTable sk msg (h prf) (searchedTable h s k))).map dropByte`, `_none`.
- Verifier top layer: `evalWithAnswerFn_topTail7` / `queryTrace_topTail7` (the carry climb on
  `topSpliceAuth auth (copy7 (mno (topMid …)) node)`), `compBlocks_topTail7`.
- Blocks: `compBlocks_topTableM = KEYGEN_PAD_BLOCKS - 1` (394,506); `compBlocks_matchLoop = 3 * trialCount`;
  `compBlocks_keygenIdeal7_of_winner : = KEYGEN_PAD_BLOCKS + 3 * (k + 1)`; `_of_winner_none : = KEYGEN_PAD_BLOCKS - 1
  + 3 * SEARCH_CAP`; `compBlocks_keygenIdeal7_le : ≤ KEYGEN_PAD_BLOCKS + 3 * SEARCH_CAP`;
  `compBlocks_verifyIdeal7_le : ≤ VERIFY_MAX_BLOCKS` (2,352); `verify_blocks_le7 : 5024 * 2352 ≤ 4121 * 2873`.
- Bytes: `dropByte_padByte`, `padByte_injective`, `padByte_dropByte_iff`, `bytes_padByte`, `bytes_dropByte`;
  bits: `f7_copy7`, `copy7_eq_self (hf : f7 dst = f7 src)`, `copy7_congr_src`, `f7_merkleNodeOf`.
- Dropped byte (Codec7, Verify7): `clear7 w = ofNat (w % 2^35 + 2^42 (w / 2^42))`, `clearSig p = topFillSig p (clear7
  (p.merkle 40))`; `padByte_dropByte_encodeSig : padByte (dropByte (encodeSig p)) = encodeSig (clearSig p)`;
  `encodable_clearSig`; `decodeSigW_padByte_dropByte (hp : Encodable p) : decodeSigW (padByte (dropByte (encodeSig
  p))) = some ⟨clearSig p, (wireOf p).raw % 2^35, (wireOf p).sq⟩`; `topRecomp_clear`, `copy7_topRecomp_clear`;
  `verifyHtLoop7_clear` and `verifyIdeal7_dropByte (hp : Encodable p) : verifyIdeal7 (msg, pk, dropByte (encodeSig
  p)) = verifyCore7 msg pk (wireOf p)` (equality of programs: value, blocks, trace).
- Swap (SchemeSwap, SchemeStatic): `swapHash_zero`, `swapQ_swapQ`, `swapHash_wireH_zero/_self/_of_not`,
  `evalWithAnswerFn_swapHash_of_noHandle`; `noHandle_signWithTable` (any table), `noHandle_topTblM_le5/_6/_7/_8`;
  `def TableSwap c h s := eval (swapHash c h) (topTableM s) = searchedTable h s c`;
  `evalWithAnswerFn_signIdeal7_of_winner_swap (hw) (hT : TableSwap c h s) : eval h (signIdeal7 (sk,msg)) = (eval
  (swapHash c h) (signIdeal (sk,msg))).map dropByte`; `evalWithAnswerFn_keygenIdeal7_of_winner_swap (hw) (hT) :
  eval h (keygenIdeal7 sk) = some (pkRootOf (swapHash c h (wireH 3 0 0 8 (mno (canonTop (swapHash c h) s 8 0))
  (mno (canonTop (swapHash c h) s 8 1)))))`; `searchedTable_zero (hT0)`, `_of_winner_zero (hT0)`.
  (Stated through `canonTop`, not `keygenIdeal`: a direct `eval h (keygenIdeal sk) = …` lemma timed out in the kernel
  because the kernel compared `keygenIdeal sk` with its unfolded bind and evaluated the height-9 tree.)

## Open item 1: `TableSwap` (SchemeSwapTable.lean, does not build)
- Approach: `tableShape L A B6 K14 K15 a b y` = the table as a pure function of its left half, the three subtrees off
  the right spine and the three spine answers; `tableShape_setSpine` (pure if-then-else, passes the kernel);
  `evalWithAnswerFn_topTableM_shape : eval g (topTableM s) = tableShape (eval g (topTblM s 8 0)) (eval g (topTblM s 7
  2)) (eval g (topTblM s 6 6)) (eval g (topTblM s 5 14)) (eval g (topTblM s 5 15)) (spineA g s) (spineB g s) (spineY
  g s)`; under the swap the five subtrees are unchanged (NoHandle) and the spine answers become the trials
  (`spineA/B/Y_swapHash`, pass the kernel); `tableSwap` is then rewrites and `tableShape_setSpine`.
- Failing point: `evalWithAnswerFn_topTableM_shape` (line 127): `(kernel) deterministic timeout` at maxHeartbeats
  100000 (the elaborator accepts it). Its three level lemmas `eval_topTblM_8_1/_7_3/_6_7` pass the kernel, so the
  timeout is in the composition: the `rw` by `evalWithAnswerFn_topTableM_eq` and the level lemmas, `unfold spineY
  spineB`, the six `generalize`s, or the closing `simp only [tableShape] <;> rfl`. Reason (diagnosis, not
  confirmed): somewhere the kernel compares two different-looking terms whose common subterm is a concrete tree
  evaluation (or a `wireH` frame on concrete arguments) and unfolds it.
- Proposed proof decomposition: one `theorem` per step of that proof (as was done for the levels), each with the heavy evaluations
  already generalized in its statement, i.e. state the composition for variables `L A B6 K14 K15 : BitVec 256 ×
  TopTbl` and a variable `g`, and only at the end instantiate with the evaluations by `exact`.
- Once it builds: `tableSwap` gives the unconditional `…_swap'` lemmas at the end of the file.

## Open item 2: completeness
- The argument requires a core lemma exposing the honest verifier's on-path root child (state before the top root
  hash): in `Bgs4/Scheme.lean` beside `honest_correct` (or as a `signHtLoop_spec`-style conjunct), on the honest run
  the climb `authClimbM 3 0 0 leaf ((htAuthOf p 3).take GC_LEVEL) leafAns` returns `canonTop h seed GC_LEVEL
  (topLeaf / 2^GC_LEVEL)`. With it: `TableSwap` + `verifyIdeal7_dropByte` + `copy7_eq_self` (the winner's hit gives
  `f7` agreement of the two root children) + the core's `honest_correct` at `swapHash c h`.
- Also needed: NoHandle of the verifier (top leaf < 418 at layer 3, so the climb never queries `wireH 3 _ 7 5`).
- Key-generation budget `E[2^(16N/395263)] ≤ 2^16`: open; requires the probability framework for the budget proofs.

## Dependence on the lower trees
Only these read the lower signer and must be redone if `signHtLoopEG` / `signTryLoopMemo` change shape:
`noHandle_signHtLoopEG`, `noHandle_signTryLoopMemo`, `noHandle_signWithTable` (SchemeStatic) and
`evalWithAnswerFn_signIdeal` (SchemeSign). Nothing about the top tree, the search, the slot-40 codec or the
verifier's top layer reads the layer counters or their radices.

## Kernel discipline (every 143 / kernel timeout here traced to one of these)
- `attribute [local irreducible] wireH canonTop topTableM topTblM treehashM` (+ `signTryLoopMemo signTryLoop`) in each
  file: a failed `rw`/`generalize` candidate must not unfold a tree build.
- Kernel comparisons between `evalWithAnswerFn g X` and `evalWithAnswerFn g Y` can time out for different-looking concrete X, Y
  (`keygenIdeal sk` vs its bind; `topTblM s (7+1) 1` vs `topTblM s 8 1`). Stating the lemmas for variables avoids this comparison
  (`evalWithAnswerFn_topTblM_succ'` takes the numerals through equations).
- Comparing two signer continuations by `rfl` unfolds `encodeSig` on a mismatch; simp reduces the matchers directly.
- `set_option maxHeartbeats 100000` at the top of heavy files: a runaway becomes an error, not an OOM kill.
