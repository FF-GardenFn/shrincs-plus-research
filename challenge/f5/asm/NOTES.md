Working notes from the build of the F5 assembly images and tests; kept for their technical detail.

# F5 assembly and interpreter checks

The interpreter tests cover the three images of the accepted base (F5_2871, S = 2,871, organizer master de9b7034946b). The routine map identifies the code affected by the dense decoder.
The scratch directory held the f5run binary, D3 cache and snapshots.

## State: D1..D7 done (commands and last lines in README.md)

1. `python3 -B extract.py` -> images/ + labels.json.
2. `python3 -B build.py --check` -> CHECK OK (src/ is the source now; `disasm.py` refuses to overwrite it).
3. `python3 -B test_f5.py` (16.5 s fresh; `--reuse` 6.5 s) -> ALL F5 TESTS PASSED. Writes the cache the next three
   need. `--code-dir DIR` swaps in another verify image (used by plant_f5.py).
4. `python3 -B f5format.py` (13 s) -> F5FORMAT SELF-TESTS PASSED (self-tests + RAM checks via --snap).
5. `python3 -B plant_f5.py` (1.3 s) -> ALL 13 PLANTED DEFECTS CAUGHT.
6. `python3 -B mapdata.py` (13 s) -> MAPDATA DONE; refills the BEGIN/END sections of MAP.md.

## Reproducing the image comparisons

- Sources: `src/f5_verify.s` / `src/f5_sign.s` (rv.py syntax). `python3 -B build.py` produces `build/f5_*.code`. To test an
  edited verify image: `python3 -B test_f5.py --reuse --code-dir build` (the reference audit checks verdict, exact
  blocks and digest requests of 972 runs). An edited sign image: `python3 -B test_f5.py --sign-dir build --code-dir build` (the
  cache is keyed by the keygen and sign images, so `--reuse` re-signs when they change).
- f5format.ref_verify specifies the hypertree half of the verifier, including its wire format, carry and counter semantics.
- Snapshot points used by f5format are given as label + word offset with the expected instruction text; they break
  loudly when code moves.

## Interpreter conventions (also in README D2)

- Layout = claim.json (sk 0, pk 32, msg 48, sig 80); data base 0xfffcb0 (sign, verify), 2^24 (keygen).
- f5run charges 1 cycle for a failing decoded load/store, EBREAK, bad HASH args, unknown syscall (Riscv.lean);
  FENCE.I fails; SHA-256 stands in for H; --max-cycles C+1 in the tests.

## Results

- Verify word 369 (sign 396) `bltu t1, t6, wed_fail` is redundant (equivalent mutant; D3 passes without it).
- Sign 67..405 == verify 40..378 byte for byte.
- Verify stopping points: 0 (tail), 1 (gate), 456 / 859 / 1,284 / 1,783 (layer 0..3 digest), 2,349 (pk).
- Sign blocks = SIGN_DET_COMPS 3,403,900 + salt-walk trials + digest trials, exactly (key 0, msg 0).

## Not done

- No Python BGS verifier (the reference takes the machine's BGS root); keygen not mapped; RAM maps are from honest
  runs only.

## Dense step (2,870 bytes): E1..E6 done

Tools: `dense_ref.py`, `f5dformat.py`, `tables.py`, `build_f5d.py`, `test_f5d.py` (25.7 s; writes
`cache_f5d.json` in the scratch dir), `unit_dense.py`, `footprint_f5d.py`, `plant_f5d.py` (17 s; reuses the cache),
`emit_lean.py` and `--check`. README "Dense step" has the last lines; LAYOUT.md the layout, patch list, footprint.

- Sources: `src/f5d_{sign,verify}.s` were derived once from the leader's src by a scratch script (lines marked
  `PATCH: why (was ...)`). `src/f5d_dense.s` is appended by build_f5d.py.
  `src/f5d_rodata.s` is WRITTEN by tables.py (from `src/f5_rodata.s`).
- Layout: data base 0xfc6930 = tables 230,264 + pad 8 + stack room 4,096 (`tables.STACK_ROOM`; it was 256 first) + legacy 848 at
  0xfffcb0. Shims set sp = 0xfffcb0 at entry (sign words 0, 341..344; verify words 0, 314..316).
- dense_eval register use: t0 row/count base, t2 stride, a3 rank, a4 sum, a5 length - 1, a7 digit pointer, t3 link of
  the half (jal t3), a0 = b << 32 | (s - u) and a6 = right rank kept across the left half. No RAM scratch.
- Cycle bound per valid call: 692 + 12 ceil(log2 m) + 12 (L - 2) + 6 s (counted from the code; the count of
  dn_split is 17 + the division's setup 1); rejected <= 46.
- emit_lean's mirror block must track F5d/DenseRank.lean; `--check` fails when its text drifts (it did once: psum).
- Not done: Lean build of the emitted files; a Python BGS verifier; keygen map.
- Concurrent tests using the default scratch directory produced NUL bytes in `unit.meas`. With
  `--work <private dir>` (test_f5d then plant_f5d), ALL 29 CAUGHT. The `--work` option isolates the test files.
- Stack room 4,096: data base 0xfc6930, A 482,968; LAYOUT.md sections 1-3 are now generated
  (build_f5d.py fills images/data/patches, footprint_f5d.py fills facts/footprint), so no hand-written address can go
  stale. See LAYOUT.md sections 3 (addresses), 4 (every patched word with
  why), 5 (dense_eval contract and cycle bound); the routine's source with comments is src/f5d_dense.s; the shims and
  codec patches are the `PATCH:` lines of src/f5d_{sign,verify}.s; register roles above.
- Images.lean uses STRUCTURAL proofs (the build reached 13.7 GB with `decide +kernel`
  on the whole data list). Tables now use `ShrincsGolfCandidate.F5d.cnt / splitPrefix / denseB / splitLo / splitHi`
  directly (no mirror). Only literal-list lengths are decided by the kernel; everything about `denseData` goes through
  `length_flatMap_const` and omega (README E6 lists the chain). emit_lean.py’s TABLES / TAIL templates generate the proofs; `--check` tests the output. A `getElem_flatMap_const` index lemma was considered. Base.lean depends on Images’ `denseU` and `rodataBytes_length`.
- Both Lean files build (Images BUILD_EXIT=0, 297 s for the module; AutoLayout
  BUILD_EXIT=0, 9.3 s). Rules learnt: no `show`/`rfl` whose defeq check sees `denseData.length` in Nat arithmetic, no
  `omega` over `rodataBytes.length`; use `rw` with the length lemmas (it closes literal arithmetic by itself).
  Build command (only for these two modules, one at a time): `cd CH/f5 && tools/vmbuild.sh f-asm ShrincsGolfCandidate.F5_2871.Machine.Images`.
- Images builds in ~14 s (was 297 s): the two totals by `simp only` (rw/generalize with the four
  layer-length facts cost ~140 s each, isolated by stubbing proofs one at a time); no omega left. Lines:
  Images BUILD_EXIT=0 LOG=f-asm-20261206T053133.log; AutoLayout BUILD_EXIT=0 LOG=f-asm-20261206T053146.log.
  emit_lean.py generates the Lean source used for these measurements.
- The pinned Images.lean (f5/pins, rw-totals version, sha256 99a8ed63...) used 22 GB / 300 s.
  The overlay copy (sha256 5bf0d4c6..., simp-only totals) compiles in 8.8 s
  (lake line, log f-asm-20261206T053133). Same 56 declarations, statements and bytes; only the two total proofs
  differ. VmHWM was unavailable for the overlay measurement. The earlier F5_NO_PINS hint was incorrect.
- With the revised Images.lean and AutoLayout.lean pinned, the rebuild took 8.0 s for Images and
  9.3 s, log flead-20261206T053252). See LAYOUT.md (sections 3-6), src/f5d_*.s (PATCH lines), images/f5d_layout.json.
  Changes to the two Lean files require emit_lean.py, `--check`, one host build and re-pinning.
  Before/after of the slow proof:
    before (about 140 s each): `rw [denseTables, List.length_append, List.length_append, List.length_append,
      denseLayerBlock_length_0, denseLayerBlock_length_1, denseLayerBlock_length_2, denseLayerBlock_length_3]`
      and `rw [denseData, List.length_append, List.length_append, List.length_replicate, denseTables_length,
      rodataBytes_length]` (generalize + omega in place of the last rewrites: just as slow);
    after (under a second): `simp only [denseTables, List.length_append, denseLayerBlock_length_0, ..._3]` and
      `simp only [denseData, List.length_append, List.length_replicate, denseTables_length, rodataBytes_length]`.
- F5d/DenseAt.lean builds its table lookup against these declarations and requires their existing statements:
  denseCountRow, denseCountBlock, denseSplitBlock,
  denseLayerBlock, denseTables (= B0 ++ B1 ++ B2 ++ B3), denseData, the length lemmas, denseLayerBlock_length_0..3,
  image_sign/verify, signImage_data/verifyImage_data, dataBase_sign/verify. No getElem_flatMap_const lemma is required.
  Kernel cost: any kernel comparison of two different terms that both hold the data (e.g.
  `(submission.image .sign).data` vs `denseData`, or `@List.length Byte` vs `@List.length (BitVec 8)` of it) costs
  ~130 s; state such facts over a variable list T with T.length = 230264 and instantiate once (f5/NOTES-mbase.md,
  "Kernel cost").
