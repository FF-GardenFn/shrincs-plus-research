Working notes from the build of the pilot key generation and signing proofs; kept for their technical detail.

# Machine proofs for key generation and signing

## Both targets compile in the working tree

`vmbuild.sh mk Machine.KeygenProof Machine.SignProof Machine.Images` -> `BUILD_EXIT=0` (log
mk-20261207T051039). No `sorry`, `admit`, `axiom`, `native_decide`, `#eval`, `run_cmd` in any edited or new file
(grep). Only the existing `shrincs_block` command is used. These targets alone do not constitute a clean build of the full certificate.

One local deviation (NEEDS.md 1): `Images.verifyImage` is the ACCEPTED verify image in this build so that the
accepted `LayoutVerify` elaborates. With the pilot verify line, `Machine.Images` alone was built and is
successful (sizes 1920/10636/7420, A = 19976, `admission`). KeygenProof/SignProof never mention `verifyImage`.

## What is proved

- `PilotSearch.search_spec` (generic over `SearchCode`, instances `searchCode_KG` at 0x16bc, `searchCode_SG` at
  0x34bc): from `search` with `L3HeapInMem s hp ∧ L3HeapInMerkle hp`, simulates `Scheme.searchL3SpineM hp`;
  frame `RegsPreserved callerClob`, `MemEqOutside [(0x1000,0x1060),(0x50060,0x50070),(0x500e0,0x500f0),
  (0x501e0,0x501e8)]`, `t3 = 0x50000`, `a4 = a7 = 0`; exhausted: pc `sPC+124`, `t0 = 1`, ordinary heap,
  cost exactly (8+89·32767 steps, 8+353·32767 cycles, 65534 blocks, 65534 calls); found w: pc `comPC+24`,
  `L3HeapInMem u (hp.freeze w)`, `L3HeapInMerkle (hp.freeze w)`, `w.tweak < 32768`, cost exactly
  (t=0: 6/6/0/0; t≥1: 89t+11 steps, 353t+11 cycles, 2t blocks, 2t calls). Matches MACHINE.md's interface.
- `PilotCompact.compact_spec` + `readBuffer_compact`: 3+4·266 steps/cycles, only t0..t2 and words
  [0xa50,0xb60), `readBuffer t 80 2831 = compactWide (readBuffer s 80 2832)`.
- `KeygenProof.keygen_execSim` (pilot `keygenIdeal : Option PublicKey`): relation
  `e.cycles ≤ 85830354 ∧ e.cycles < CYCLE_LIMIT ∧ e.compressions = blks ∧
   (∃ n ≤ 32767, (pk = none → n = 32767) ∧ blks = 392638 + 2n + [pk.isSome] ∧ calls = 390078 + 2n + [pk.isSome]) ∧
   (pk = none → exit = failure) ∧ (∀ p, pk = some p → exit = success ∧ readOutput = p)`.
  Exports: `keygen_output` (= `evalWithAnswerFn h (keygenIdeal sk)`, no `some`), `keygen_compressions` /
  `keygen_compBlocks` (= `compBlocks h (keygenIdeal sk)`), `keygen_calls` (= `hashCalls h (keygenIdeal sk)`),
  `keygen_ledger` (the numeric stopped ledger), `keygen_cycles` (< CYCLE_LIMIT), `keygen_cycles_le` (≤ 85,830,354),
  `keygen_bounded`, `keygen_termination` (exit ≠ unfinished ∧ (success ↔ result.isSome)), `keygenIdeal_bounded`,
  `keygenIdeal_eq` (ordinary build, search, frozen final query).
- `SignProof.sign_execSim` (pilot `signIdeal : Option CompactSig`): accepted relation with the compact readback
  (`readOutput … .sign e.state = sig`, 2831 bytes). Internal bound: cycles ≤ 3 + BL3_MAX_CYCLES + (353·32767+11)
  + 1 + SG_REST_CYCLES (+1 HALT) = 50,463,232,419 ≤ MACHINE.md's 50,463,232,424. Exports unchanged in form:
  `sign_output`, `sign_compBlocks`, `sign_cycles`, `sign_bounded`, `sign_termination`; plus `signIdealParsed_eq`.
  Exhaustion halts with failure at 0x12c4 before any salt query; success runs the accepted setup and loop on the
  frozen heap (`sign_rest`, the accepted body with terminal budget 46074 steps / 56074 cycles = accepted + 1069).

## Decisions / statement differences vs MACHINE.md

- `L3HeapProof.buildL3Heap_spec` simulates `SgIdealInv.buildL3HeapOrdM` (the accepted builder's body, unchanged);
  `SgIdealInv.buildL3HeapM_eq_ord` is the bridge to the pilot `Scheme.buildL3HeapM`.
- `SgIdealInv.signIdealParsed` returns `Option ParsedSig` (exhaustion -> `none`, as `signingOutput` does);
  `signIdeal_eq_map_parsed` uses `encodeCompactSig`. `idealInv_buildL3HeapM` now states
  `match r with | .exhausted => True | .found res => L3HeapInMerkle res.1` (pilot result type).
- Frozen-heap lemmas in SgIdealInv: `L3Heap.freeze_getD_eq`, `L3HeapInMerkle.freeze`, `inMerkle_xor_small`,
  `idealInv_searchL3SpineM`.
- `HtSignProof.signAttemptM_eq_bind_signHtAllM` now ends in `encodeCompactSig` (no other user).
- SgPackSigCommon / PackSigProof: the nine width guards `8 * S_BYTES` -> `8 * WIDE_BYTES` (packer is Wide).
- Keygen ExecSim relation uses two implications instead of a `match` (wrapper proofs simpler); sign keeps `match`.
- `KEYGEN_CALLS` (old fixed 390,079) is removed from KeygenProof; nothing else used it.

## Refinement and image dependencies

- `Machine/Refines.lean`: `output_refines`/`comp_refines`/`calls_dom` must drop the `some <$>` for
  keygen (use `keygen_output`, `keygen_compressions`, `keygen_calls` directly; `compBlocks_keygenIdeal` is gone).
- Images.verifyImage requires the pilot binding (NEEDS.md 1).
