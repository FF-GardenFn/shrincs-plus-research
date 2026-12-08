Working notes from the build of the F5 machine refinement and certificate; kept for their technical detail.

# Machine refinement and certificate

Paths: `CH` = `challenge`, `F` = the leader's
`submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = the overlay
`CH/f5/lean/ShrincsGolfCandidate`.

Files: `O/F5_2871/Machine/CommonHelpers.lean`, `O/F5_2871/Machine/SignProof.lean`,
`O/F5_2871/Machine/VerifyProof.lean`, `O/F5_2871/Certificate.lean`, `CH/f5/lean/Solution.lean`, `CH/f5/claim.json`. `KeygenProof.lean` builds unchanged: not in the overlay.
The scratch overlay combines the shared overlay, pins and selected drafts; stand-ins were kept only in scratch.

## Build result

All three stages built. Every file listed above builds in the shared overlay with no `sorry` anywhere in
the overlay or the pins (grep). Top theorem `Certificate.certificate : ShrincsGolf.Certificate submission 574000`
depends on axioms [propext, Classical.choice, Quot.sound].

## CommonHelpers.lean (patched)

Header paragraph; the proofs of two theorems; statements unchanged.

| Leader theorem | Leader proof | Now |
|---|---|---|
| `CommonSub.rodataAt_initial_sign` (`F:168`) | folds `initialState` by `rfl` (false for the dense data) | `Base.rodataAt_initialState_sign sk msg` |
| `CommonSub.rodataAt_initial_verify` (`F:180`) | same | `Base.rodataAt_initialState_verify msg pk raw` |

## VerifyProof.lean (patched)

- Entry: `F5d.verify_entry_shim s0 hs0_pc` (4 steps, 4 cycles: `jal ra, 0x14e8`, the shim, `jal zero,
  unpack_sig`) gives `s0a` with pc `0x16ac`, `ra = 0x1004`, `sp = DATA_BASE`, memory of `s0`; `unpackSig_spec s0a`.
- `verify_init_mem` (private) restated: the leader's `s0.getReg .x2 = DATA_BASE` conjunct dropped, `F5d.DenseAt s0`
  added (from `F5d.denseAt_initial_verify`); its fold is `Base.initialState_verify_eq`; the pc is proved by
  `rw [hfold, MachineState.pc_setReg, pc_writeBytesAsWords ×4]`.
- `DenseAt` carried beside `RodataAt` (`DenseAt.of_memEq`, `of_getMem_eq`) to `htVerify_spec`'s new `hdense`.
- Constants (old -> new): `verify_execSim`'s `exec.cycles ≤ 574200 -> 574000`; `verify_cycles` `≤ 574200 -> 574000`;
  internal pre-halt bound `574199 -> 573999`; step fuel `130000 -> 145000`; sub-fuels after the H_MSG hash
  `90000 -> 105000`, after `bgs_verify` `60010 -> 75010` (`htVerify_spec` fuel 75000). The cycle sum is the leader's
  components (unpack 40000, decode 6000, bgs 86000, ht 365000, small blocks, one hash) plus the 4-cycle entry.
- `verify_output`, `verify_calls`, `verify_compressions`, `verify_bounded`: the leader's statements.

## SignProof.lean (patched)

- Entry: `F5d.sign_entry_shim s0 hs0_pc` (5 steps: `jal zero, 0x1554`, `lui sp; addi sp; lui t0`,
  `jal zero, 0x1004`) gives `s0s` at `0x1004` with `sp = DATA_BASE`, `t0 = 0x1000`, memory of `s0`.
- The leader's first block `sgBlkPrf = [0..20]` from `0x1000` becomes `[1..20]` (`(SG_CODE_start.drop 1).take 20`),
  run by `symRunAux {} sgBlkPrf 0x1004 26 sgPrfInit` with `sgPrfInit` = the initial symbolic state with
  `x5 := .c 0x1000` (so every address in it is the leader's constant), proved by `symRunAux_sound` and
  `sgPrfInit_toState` (private: a state with `t0 = 0x1000` at `pc` is `sgPrfInit` read at it). `sgIndepPrf` retired.
- `sign_init_mem` (private) restated as `verify_init_mem` (no sp conjunct, plus `DenseAt`); its memory facts for
  `s0` are moved to `s0s` (`hprf0s`, `hm0s`, …) through the shim's memory equality.
- `DenseAt` carried to `htSign_spec`'s new `hdense`.
- Exported statements (`sign_output`, `sign_compressions`, `sign_calls`, `sign_cycles`, `sign_bounded`,
  `sign_execSim`): the leader's.

## Certificate.lean (patched), Solution.lean, claim.json

- Certificate: `574200 -> 574000` in `f5_verificationCycles` and `certificate`; header. Proof text the leader's.
- Solution.lean (`CH/f5/lean/Solution.lean`): `signature_bytes ... = 2870`, `algorithm_bytes ... = 482968` (Images'
  `algorithm_bytes`), `certificate ... 574000`, `layout_offsets` the leader's. Each proof is
  `rw [show submission = Images.submission from rfl]; exact …` instead of the leader's `unfold submission; exact …`:
  with the dense data the `unfold` form cost 114 s of kernel time in `algorithm_bytes` (it evaluated the image
  sizes), and a term-mode `exact` hit the elaborator's recursion limit; the `rw` form is under a second.
- claim.json: `{"S":2870,"C":574000,"A":482968,"layout":{"message":48,"secret_key":0,"public_key":32,"signature":80}}`
  (103 bytes).

## Kernel cost of folding the initial state

The leader's `rw [hs0_eq]; change sD.pc = …; simp only [sD, sC, sB, sA, pc_writeBytesAsWords]; rfl` (the `set` names
unfolded by `simp only`) cost 127-136 s of kernel time per use with the dense data, even with the final `rfl`
replaced by `sorry`. Rewriting `initialState_verify_eq` (or `_sign_eq`) directly, then `MachineState.pc_setReg` and
`pc_writeBytesAsWords`, costs nothing. `change … through setReg` is replaced by `MachineState.getMem_setReg`.

## Unchanged leader files: build results

| File | Result | Log |
|---|---|---|
| CommonHelpers (patched), UnrankProof, DecodeHMsgProof, KeygenProof | build | `f-mtop-20261206T055759.log` (BUILD_EXIT=0) |
| all nine of the list (base-module check) | build | `f-mbase-20261206T063617.log` |

## Build record

| Overlay | Target | Result | Log |
|---|---|---|---|
| shared | CommonHelpers, UnrankProof, DecodeHMsgProof, KeygenProof | BUILD_EXIT=0 | `f-mtop-20261206T055759.log` |
| scratch (shared + draft) | VerifyProof | BUILD_EXIT=0 | `f-mtop-20261206T064805.log` |
| shared | VerifyProof | BUILD_EXIT=0, module 164 s | `f-mtop-20261206T065401.log` |
| scratch probes (profiler, bisection) | copies of VerifyProof | cause: the initial-pc proof | `-074010`, `-074606`, `-074939`, `-075012`, `-075320`, `-075604` |
| shared | VerifyProof | BUILD_EXIT=0, module 37 s | `f-mtop-20261206T075656.log` |
| scratch (shared + draft) | SignProof | BUILD_EXIT=0, module 26 s | `f-mtop-20261206T080328.log` |
| scratch (shared + axiom probes) | Certificate, probes | BUILD_EXIT=0; axioms below | `f-mtop-20261206T080428.log` |
| scratch probe | Solution text (namespace renamed), `rw` proofs | BUILD_EXIT=0, all under 1 s, axioms clean | `f-mtop-20261206T081047.log` |
| shared | SignProof, Certificate | BUILD_EXIT=0 (3,601 jobs) | `f-mtop-20261206T081105.log` |
| shared | `Solution` | unknown target on the build host (its lakefile has no `lean_lib Solution`; the verifier adds one) | `f-mtop-20261206T081114.log` |
| scratch probe | copy of Certificate | BUILD_EXIT=0, no declaration over 1 s; `certificate` axioms clean | `f-mtop-20261206T081131.log` |

Axioms (`#print axioms`, scratch probes over files identical to the shared ones): `Certificate.certificate`,
`f5_verificationCycles`, `f5_termination`, `sign_execSim`, `sign_output`, `sign_compressions`, `sign_calls`,
`sign_cycles`, `sign_bounded`, `keygen_execSim`, `verify_execSim`, `verify_output`, `verify_calls`,
`verify_compressions`, `verify_cycles`, `verify_bounded`, and the Solution text's four exports: each
[propext, Classical.choice, Quot.sound].
