Working notes from the build of the 2,822-byte key generation proof interfaces; kept for their technical detail.

# Dependencies of the key generation proof

The proof takes no explicit hypothesis. Z1KgFacts.lean and SgIdealInv.lean prove every scheme fact it uses from the definitions built in `p824/lean2822/`.

1. **SgIdealInv sections needed for signing.** This tree's SgIdealInv.lean has live sections 1-5 (4 rewritten,
   4b new) and NOT live sections 6 (`idealInv_signHtLayerM` and its ten private helpers) and 7 (parsed signer:
   `signAttemptParsedM`, `signTryLoopParsed`, `signIdealParsed`, `signAttemptM_eq_map_parsed`,
   `signTryLoopMemo_eq_map_parsed`, `signIdeal_eq_map_parsed`, `idealInv_signAttemptParsedM`,
   `idealInv_signTryLoopParsed`, `idealInv_signIdealParsed`); exact list in NOTES.md. In this tree SgAttemptStep,
   SgTrialCommon, SgTrialLoop and SignProof use them and do not build without their 2,822-byte versions.
   Signing reuses from this file: `buildL3HeapOrdM`,
   `buildL3HeapOrdM_false`, `buildL3HeapM_eq_ord`, `idealInv_buildL3HeapM` (PadResult form), the freeze lemmas,
   `idealInv_searchPadM3`; and from Z1TopSearch the generic `search_spec` / `SearchCode` (an SG instance needs
   `searchCode_SG` with SG's PCs and the same word layout).

2. **Refines.lean keygen cases.** The live Refines uses `some <$> keygenIdeal`, `compBlocks_keygenIdeal` and
   `(keygen_execSim sk).hashCalls_eq h` with the live relation. Use instead: `| keygen => exact keygen_output h
   input` (no `evalWithAnswerFn_map`), `exact keygen_compressions h input` (or `keygen_compBlocks`), and for
   `calls_dom` the live proof without `calls_map` (`(keygen_execSim sk).hashCalls_eq h` still exists, or
   `keygen_calls h sk : hashCalls h (submission.run .keygen sk) = hashCalls h (keygenIdeal sk)`),
   `exact keygen_cycles h input`. Names unchanged:
   `keygen_execSim keygen_output keygen_compressions keygen_cycles` (Refines line 27 of the live file).

3. **Possible duplicates in Z1KgFacts.lean** (namespace `Machine.Z1KgFacts`, layer 3 and tree 0 only). If SchemeCorrect
   exports the general lemma, these become one-line corollaries or are redundant:
   - `padNonzeroM_zero3`, `padNonzeroM_succ3` (SC: `padNonzeroM_zero_eq`, `padNonzeroM_succ_eq`);
   - `searchPadM_eq3` (the free baseline test, then `padNonzeroM 3 0 i (PAD_TRIALS - 1) 1`; the evaluation
     equation for `searchPadM`), `searchPadM_l3` (the same on a heap through `l3PadInputs`);
   - `padPrefixM_three` (one nonzero trial = `trialIdeal`, two joins; `fixedQueries_searchPadM` covers the trace);
   - `padAgrees_iff` (agreement modulo 161 at layer 3);
   - `padJoins_three`, `padBase_three`, `padEnabled_three` (`by decide`);
   - `l3PadInputs hp := PadInputs.ofNodes 3 (fun k j => (hp.level k).getD j 0)` is the inputs exactly as the scheme's
     `buildL3HeapM` reads them (`ordinaryPadInputs h seed 3 0` is the pure evaluated version; not the same object).
   Specific to keygen: `trialIdeal`, `prefixPath`, `topNonzeroM` (+ `_zero`, `_succ`), `padNonzeroM_eq_top`,
   `spine_path0/1/2`, `pI0..pI2`, `pS0`, `pS1`.
   If the scheme proofs define the same short names in namespace `Scheme` (e.g. `padJoins_three`), a file that opens
   both `Scheme` and `Machine.Z1KgFacts` gets an ambiguous identifier unless one name is qualified or renamed.

4. **Block counts.** The machine proof does not depend on the scheme ledger: `keygen_compressions`/`keygen_calls` equal the actual ideal run,
   and `keygen_ledger` gives the stopped ledger numerically (`392638 + 2n + [found]`, `390078 + 2n + [found]`,
   n ≤ 32767, n = 32767 on exhaustion; n existential, not named as `padPaid`). The budget proof uses `compBlocks_keygenIdeal` in the
   SPEC §4 form (with `padPaid`) from SchemeCounts.

5. **Image binding.** The keygen image is the port design (patch at old word 1, `0x1004: jal zero, 0x16e8`;
   64-word tail; `build_l3_heap` untouched), not SPEC §7's 0x1684/0x1008 hooks; recorded in IM-INTERFACE §5-6.
   This proof uses `codeAt_KG_kg_start`, `codeAt_KG_kg_tail`, `htLeafCode_KG` and the KG search words at
   0x16f0..0x17e8 (`searchCode_KG`).
