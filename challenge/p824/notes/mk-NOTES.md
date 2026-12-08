Working notes from the build of the 2,822-byte key generation machine proof; kept for their technical detail.

# Key generation machine proof on the 2,822-byte definitions

## Build and source checks

Tree: the untouched 2,825-byte entry (`submission`) + the 26 compiled
2,822 files of `p824/lean2822/` (checked byte for byte with `cmp`, all identical) + the five key generation files. No other
file of the tree differs from the live entry.

Build 1, with the recovered files unchanged:
`vmbuild.sh mk ShrincsGolfCandidate.M167_2832.Machine.KeygenProof ShrincsGolfCandidate.M167_2832.Machine.AutoLayout`
-> **`BUILD_EXIT=0`** (2747 jobs, log `mk-20261207T134130.log`, local tail `b01.log`). This compiles Z1KgFacts, SgIdealInv, L3HeapLeaves/L3HeapLevels (live, against this
SgIdealInv), L3HeapProof, Z1TopSearch, KeygenProof, Images, the three layouts and AutoLayout.
Build 2 (adds `SgIdealInv.buildL3HeapOrdM_false`, same two targets): **`BUILD_EXIT=0`** (2747 jobs,
`mk-20261207T134803.log`, local tail `b02.log`).

Source check of the five files: no `sorry`, `admit`, `axiom`, `native_decide`, `#eval`, `run_cmd`, `initialize`,
`implemented_by`, `extern`. The only tree-wide hit for `sorry` is a doc comment in the live PairDPSummary.lean.
These module builds do not establish a clean build of the full certificate.

## Key generation files (all under ShrincsGolfCandidate/M167_2832/Machine/)

| File | Content |
|---|---|
| Z1KgFacts.lean (new, 149 lines) | keygen-only scheme facts on the scheme's `searchPadM 3 0` (list in NEEDS.md 3) |
| SgIdealInv.lean (770 lines) | sections 1-5 of the live file, heap section 4 rewritten, new 4b; live sections 6 and 7 CUT (below) |
| L3HeapProof.lean (516 lines) | live proof; the simulated ideal renamed `buildL3HeapM` -> `SgIdealInv.buildL3HeapOrdM` (3 lines) |
| Z1TopSearch.lean (new, 1109 lines) | machine spec of the appended search: `res161_spec`, `callRes_spec`, `trial_spec`, `step_spec`/`loop_spec` (variable fuel), `search_spec`, `searchCode_KG` |
| KeygenProof.lean (684 lines) | `keygen_execSim` and the exports |

## What is proved

- `Z1TopSearch.search_spec` (generic over `SearchCode image sPC hmmPC hnmPC comPC rPC`; keygen instance
  `searchCode_KG : SearchCode keygenImage 0x16f0 0x1090 0x105c 0x1788 0x17c8`): from `search` with
  `L3HeapInMem s hp ∧ L3HeapInMerkle hp`, simulates `searchPadM 3 0 (l3PadInputs hp)` in `SEARCH_MAX_STEPS =
  29 + 97·32767 + 6` steps; exhausted: pc `sPC+144`, t0 = 1, ordinary heap, cost exactly (29+97·32767 steps,
  53+373·32767 cycles, 65534 blocks, 65534 calls); found w: pc `comPC+24`, `L3HeapInMem u (hp.freeze w)`,
  `L3HeapInMerkle (hp.freeze w)`, `w.tweak < 32768`, cost exactly (t = 0: 27/51/0/0; t ≥ 1: 97t+32 steps,
  373t+56 cycles, 2t blocks, 2t calls). Frame: `RegsPreserved callerClob`, `MemEqOutside searchRange`,
  x14 = x17 = 0, x28 = 0x50000. The loop is proved by induction on a variable fuel (`loop_spec`) and instantiated
  at 32767; the ideal loop is read as `Z1KgFacts.topNonzeroM` (= `padNonzeroM 3 0` by `padNonzeroM_eq_top`).
- `res161_spec`: 8 steps / 20 cycles, t0 = (2^64·a1 + a0) mod 161, clobbers x5..x7 (`two64_mod161`, `res161_val`).
- `KeygenProof.keygen_execSim sk : ExecSim R (execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
  (keygenIdeal sk)` with `R e pk blks calls :=` cycles ≤ KG_MAX_CYCLES (86,485,737; SPEC §7 allocation
  107,033,466) ∧ cycles < CYCLE_LIMIT ∧ compressions = blks ∧ (∃ n ≤ 32767, (pk = none → n = 32767) ∧
  blks = 392638 + 2n + [pk.isSome] ∧ calls = 390078 + 2n + [pk.isSome]) ∧ (pk = none → exit = failure) ∧
  (∀ p, pk = some p → exit = success ∧ readOutput … .keygen e.state = p). keygenIdeal has the scheme's type
  (`SecretKey → OC (Option PublicKey)`) without a separate definition.
- Exports (SPEC §8 MK/MV paragraph): `keygen_output h sk : (evalWithAnswerFn h (submission.run .keygen sk)).output
  = evalWithAnswerFn h (keygenIdeal sk)` (strict Option, no `some <$>`); `keygen_compressions`, `keygen_compBlocks`
  (both `= compBlocks h (keygenIdeal sk)`), `keygen_calls` (`hashCalls h (submission.run .keygen sk) = hashCalls h
  (keygenIdeal sk)`), `keygen_termination` (`exit ≠ unfinished ∧ (exit = success ↔ (eval keygenIdeal).isSome)`);
  also `keygen_ledger` (the stopped ledger above, numeric, n existential), `keygen_cycles` (< CYCLE_LIMIT),
  `keygen_cycles_le` (≤ KG_MAX_CYCLES), `keygen_bounded`, `keygenIdeal_bounded`, `keygenIdeal_eq_ord`
  (ordinary build without root, search, final query on the frozen halves only on success).
- `L3HeapProof.buildL3Heap_spec`: unchanged machine statement and proof, ideal `SgIdealInv.buildL3HeapOrdM`.
- SgIdealInv section 4/4b: `buildL3HeapOrdM` (the live builder body: leaves, levels, optional ORDINARY root),
  `idealInv_buildL3HeapOrdM`, `buildL3HeapOrdM_false` (= `ordinaryL3HeapM s >>= fun hp => pure (hp, none)`),
  `buildL3HeapM_eq_ord` (the scheme's `buildL3HeapM` = ordinary build, `searchPadM 3 0`, freeze,
  `l3RootM`), `idealInv_buildL3HeapM` (PadResult form: `.exhausted => True | .found res => L3HeapInMerkle res.1`),
  `padLookup_67/_73/_81/_other`, `L3Heap.freeze_levels_length/_level/_level_length/_getD/_getD_eq`,
  `L3HeapInMerkle.freeze`, `inMerkle_xor_small` (live Merkle digit < 136), `PadSpine3InRange`,
  `idealInv_searchPadM3`.

## SgIdealInv.lean: sections needed only for signing

Base: the live file (1,114 lines). Sections 1, 2, 3 and 5 are the live text unchanged (diff-checked); section 4's
`idealInv_buildL3HeapM` is restated for the PadResult builder and section 4b is new (above). CUT, i.e. absent
from this tree's file:

- live section 6 `idealInv_signHtLayerM` (live lines 584-908): `wotsValidX_ne_step1Idx`, `idealInv_htChainM_step1`,
  `idealInv_htChainM_chain`, `idealInv_htChainM_pref`, `cons_mids_inv`, `idealInv_htLeafPairsM_some`,
  `idealInv_htLeafSkipPairsM`, `idealInv_htSubtreeM`, `idealInv_searchLoop`, `splitStep1Chain_inv` (all private) and
  `idealInv_signHtLayerM`;
- live section 7, parsed signer (live lines 909-1114): `signAttemptParsedM`, `signTryLoopParsed`, `signIdealParsed`,
  `signAttemptM_eq_map_parsed`, `signTryLoopMemo_eq_map_parsed`, `signIdeal_eq_map_parsed`,
  `idealInv_signAttemptParsedM`, `idealInv_signTryLoopParsed`, `idealInv_signIdealParsed`.

Users of the cut names in this tree (they do not compile here and are outside the keygen build): SgAttemptStep,
SgTrialCommon, SgTrialLoop, SignProof. Kept: everything L3HeapLeaves, L3HeapLevels, L3HeapProof, Z1TopSearch
and KeygenProof import (sections 1-5, 4b).

## Elaboration failures and remedies

- The scheme's `searchPadM` is a free baseline test then `padNonzeroM … (PAD_TRIALS - 1) 1`; `padPrefixM` is
  dependent-typed recursion: Z1KgFacts unfolds it once (`padPrefixM_three`, with a `first` of three tactic routes)
  and everything else goes through `padNonzeroM_succ3` / `topNonzeroM_succ`.
- `inMerkle_xor_small` must use the live Merkle digit bound 136 (the pilot's 167 is wrong here).
- The vmbuild.sh log line `find: Failed to restore initial working directory` is harmless.
- The local log holds only the last lines; warnings are on the remote log.

## Build results

| Build | Change | Result |
|---|---|---|
| b01 | none (recovered files) | BUILD_EXIT=0, mk-20261207T134130 |
| b02 | `buildL3HeapOrdM_false` added to SgIdealInv | BUILD_EXIT=0, mk-20261207T134803 |

The notes on the 2,824 definitions and the separate 2,824 and 2,822 image builds are superseded.
Neither the separate tree nor the earlier machine sources (keygen.S, search.S, commit.S, res161.S, build.py, check.py, link*.py)
are in this directory; only the pilot's `p831/machine/keygen.S` is in the repository. The keygen program is unchanged and is
bound in the images: its words are `Z1Words.kgPatch` / `kgTail` in Z1BuildWords.lean (2,024 bytes; zero key t = 10,
pk a1e6d982b8b63fd228185be2b9b1d400, 392,659 blocks).
