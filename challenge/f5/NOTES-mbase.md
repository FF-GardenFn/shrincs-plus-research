Working notes from the build of the F5 dense image loader and memory invariants; kept for their technical detail.

# Dense image loading in `Machine/Base.lean` and `F5d/DenseAt.lean`

Paths: `CH` = `challenge`, `F` = the leader's
`submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = the overlay
`CH/f5/lean/ShrincsGolfCandidate`.

Files: `O/F5_2871/Machine/Base.lean` (patched copy of `F/Machine/Base.lean`),
`O/F5d/DenseAt.lean` (dense table invariant).

## State

- Milestones 1 and 2 built (no `sorry` was ever in the shared overlay). Both files pinned; shared build `BUILD_EXIT=0` `f-mbase-20261206T055804.log`, replaying the
  compile of `f-mbase-20261206T054359.log` (scratch copy identical to the shared files; DenseAt compiled in 309 s).
- Milestone 3: the downstream modules were also checked against the lighter Base (table below).
- Kernel-cost changes in both files (statements unchanged; proofs of
  `initialState_{sign,verify}_eq`, `RodataAt.of_writeBytesAsWords_denseData` (now through the new
  `RodataAt.of_writeBytesAsWords_legacy`) and of DenseAt's loader and window lemmas rewritten for kernel cost; DenseAt
  gains a header paragraph, `loader_word`, `DenseList.le_length_append`, `DenseList.add_le_length_append` and
  `#print axioms` lines and the entry shims). Base recompiles in about 35 s (previously 488 to 494 s at 21 to 22 GB),
  and DenseAt in about 5 s (previously 306 to 309 s). The earlier prebuilt tree used Base and DenseAt at sha256 522fed6a; the revised tree uses the lighter modules.
- Draft arithmetic for `denseEval_spec`: `F5d/DenseEvalMath.lean` (namespace `ShrincsGolfCandidate.F5d.DenseEvalMath`, imports only
  `Machine.Images`): `search_start`, `search_bracket`, `search_subtrahend(_zero)`, `block_bounds`, `digits_eq`,
  `halves_length`, `digit_left`, `digit_right`, `extractDigitC_eq_getD`, `rank_lt`; scratch build `BUILD_EXIT=0`
  (`f-mbase-20261206T065055.log`), axioms clean. The draft stayed in the scratch overlay: `denseEval_spec` was fully proved (`f-mdec-20261206T071334.log`).
  Remaining applications of the loader and entry lemmas: `sign_init_mem` / `verify_init_mem`. The table shape was kept without an extra index lemma; the shims exist.

## What changed in Base (against `F/Machine/Base.lean`)

1. Header: one paragraph saying what changed (derived from the leader's file, Apache 2.0).
2. `htParamField` (the 16 words of each `HT_PARAMS` row at `DATA_BASE + 128 l`): fields 4 to 9 now hold the dense
   decoder's words, LAYOUT.md section 4:

   | Field | Offset | Leader | Now |
   |---|---|---|---|
   | 4 | +32 | `htLLo l` | `(F5d.denseT l * layerCount l) % 2^64` (T·C low) |
   | 5 | +40 | `htLHiC l` | `(F5d.denseT l * layerCount l) / 2^64` (T·C high) |
   | 6 | +48 | `htLimLo l` | `denseCountBase l` (0xfc6930, 0xfd2bf0, 0xfdef00, 0xfee000) |
   | 7 | +56 | `htLimHiC l` | `denseSplitBase l` (0xfd13d0, 0xfdd570, 0xfec1c0, 0xffca18) |
   | 8 | +64 | `htR l` | `8 * (denseU l + 1)` (count row stride: 3360, 3616, 4496, 5448) |
   | 9 | +72 | `htQ1 l` | `F5d.splitLo l + 2^32 * (F5d.splitHi l + 1 - F5d.splitLo l)` (`u0 | m << 32`) |
   | 11 | +88 | `htP l` (13, 14, 13, 11) | `htP l` (15, 16, 15, 14: `DigitsCarry`, no text change here) |

   Fields 0 to 3, 10, 12 to 15 are the leader's. `checkHtParams` (kernel decision on the 848 legacy bytes),
   `rodataWord_htParam` and `RodataAt.htParam` keep the leader's text and statements. New definitions
   `denseCountBase`, `denseSplitBase : Fin 4 → Nat` (Base namespace).
3. New loader section at the end of section 4 ("Dense images: the loader"):
   - `IMAGE_DATA_BASE_toNat`;
   - `getMem_writeBytesAsWords_word` (general: the aligned word at `base + 8k` of a loader-written byte list is
     `bytesToWordLE ((bs.drop (8k)).take 8)`);
   - `denseData_getElem?_rodata` (byte `234368 + i` of the data is legacy byte `i`);
   - `RodataAt.of_writeBytesAsWords_denseData` (the loader's write puts the legacy bytes at `DATA_BASE`);
   - `initialState_sign_eq`, `initialState_verify_eq`, `initialState_keygen_eq` (the loader, restated: data
     `denseData` at `IMAGE_DATA_BASE`, `sp = IMAGE_DATA_BASE`; keygen unchanged), proved through Images'
     `dataBase_sign/verify/keygen`, never by evaluating the data;
   - `initialState_sign_sp`, `initialState_verify_sp` (`sp = IMAGE_DATA_BASE = 0xfc6930` at entry);
   - `rodataAt_initialState_sign`, `rodataAt_initialState_verify`.

## Leader lemmas that assumed "sp = data base = 0xfffcb0", and their restatement

| Leader lemma (file:line in `F/Machine`) | What it assumed | Restated as |
|---|---|---|
| `CommonSub.rodataAt_initial_sign` (`CommonHelpers.lean:168`) | `initialState = ... writeBytesAsWords DATA_BASE rodataBytes ... setReg .x2 DATA_BASE` by `rfl` | `Base.rodataAt_initialState_sign` (via `initialState_sign_eq`) |
| `CommonSub.rodataAt_initial_verify` (`CommonHelpers.lean:180`) | same | `Base.rodataAt_initialState_verify` |
| `SignProof.sign_init_mem` (`SignProof.lean:382`, private) | the same `rfl` fold; `s0.getReg .x2 = DATA_BASE` | `initialState_sign_eq` (fold), `initialState_sign_sp` (`sp = IMAGE_DATA_BASE` at pc 0x1000); `sp = DATA_BASE` holds only after the entry shim (pc 0x1004) |
| `VerifyProof.verify_init_mem` (`VerifyProof.lean:153`, private) | same | `initialState_verify_eq`, `initialState_verify_sp`; `sp = DATA_BASE` from the shim on (entry of `unpack_sig`, ra = 0x1004) |
| `KeygenProof` (`KeygenProof.lean:1416`) | keygen data `[]`, sp = 2^24 | unchanged; `initialState_keygen_eq` if wanted |
| routine specs with `hsp : s.getReg .x2 = DATA_BASE` (`BgsSignProof:2808`, `BgsVerifyProof:2560`, `HtSignProof:1586`, `HtVerifyProof:2272`, `PackSigNodes:1571`, `PackSigProof:979`, `UnpackSigProof:1510`, `UnpackSigTail:758`) | sp at routine entry | unchanged and still true: after the shim the leader's code runs with `sp = DATA_BASE` |

Proved in `F5d/DenseAt.lean`: `sign_entry_shim (s) (hpc : s.pc = 0x1000#64) : ∃ t, Steps signImage s 5 5 t ∧
t.pc = 0x1004#64 ∧ t.getReg .x2 = DATA_BASE ∧ t.getReg .x5 = 0x1000#64 ∧ RegsPreserved [.x2, .x5] s t ∧
∀ a, t.getMem a = s.getMem a` and `verify_entry_shim (s) (hpc) : ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = 0x16ac#64 ∧
t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a`
(cycles equal steps: no multiply). Combined with `initialState_sign_sp` / `_verify_sp` and the pc of `initialState`
(0x1000), they replace the leader's `s0.getReg .x2 = DATA_BASE` at the point the leader's code takes over. Note for
the proofs: closed `BitVec` values such as `signExtend` of a `lui` are settled by `decide`; `rfl` on them hits the
elaborator's recursion limit.

The entry shims (LAYOUT.md section 3): sign word 0 `jal zero, 0x1554`; `lui sp, 0x1000; addi sp, sp, -848;
lui t0, 0x1; jal zero, 0x1004`, so at pc 0x1004 the state is the leader's state after its word 0 (t0 = 0x1000) with
`sp = DATA_BASE`. Verify word 0 `jal ra, 0x14e8`; `lui sp, 0x1000; addi sp, sp, -848; jal zero, unpack_sig`, so at
`unpack_sig` ra = 0x1004 and `sp = DATA_BASE`, as in the leader after its word 0.

## `F5d/DenseAt.lean` (namespace `ShrincsGolfCandidate.F5d`)

See the file's header. Public: `DenseAt`, `denseU_values`, `denseCountBase_ge`, `denseCount_end`,
`denseSplit_end`, `denseSplitLo_le_splitHi`, `countAddr_bounds`, `splitAddr_bounds`, `DenseAt.of_getMem_eq`,
`DenseAt.of_memEq`, `DenseAt.setReg`, `DenseAt.setPC`, `DenseAt.writeBytesAsWords_below`,
`denseAt_writeBytesAsWords_denseData`, `denseAt_initial_sign`, `denseAt_initial_verify`.

Milestone-2 machinery (same file): `DenseList.{take_append_le, drop_append_le, drop_append_ge,
take_drop_append_left, take_drop_append_right, flatMap_range_window}` (generic list windows; checked first with the
local core-only Lean, same version 4.33.1, which is handy for lemma names);
`denseLeBytes_getElem?`, `denseLeBytes_window_getElem?`, `bytesToWordLE_leBytes_window` (little-endian reassembly);
`denseLayerOff` (0, 49856, 99792, 161488), `dense_fin4_cases`, `denseLayer_facts` (the only decisions, on layer
constants), `denseTables_window` (via four private per-layer lemmas on Images' `denseTables = B0 ++ B1 ++ B2 ++ B3`),
`denseCountBlock_window`, `denseSplitBlock_window`, `denseTables_word`.

Pitfalls met: a `congr 1` (and any `rfl`/`show` whose defeq check reaches `denseData` or its length) makes the
elaborator evaluate the 230,264-byte list (maximum recursion depth); state the list equality separately and `rw` it.
The leader's `CommonHelpers.rodataAt_initial_sign/_verify` fold of `initialState` by `rfl` fails the same way.

## Kernel cost of proofs over the dense data

Measured with `set_option trace.profiler true` and `trace.profiler.threshold 3000` in a scratch `DenseAt` (the
`[Kernel] typechecking declarations` lines name each slow theorem; the build output shows them because the lines
carry the file path `F5d/`). Base's own lemmas were timed as copies ("probes") inside the scratch `DenseAt`.

| Theorem | Kernel time | Cause |
|---|---|---|
| `denseTables_window_2`, `_3` (first text) | 54 s, 105 s | `omega` side goals over closed block lengths with `(denseLayerBlock k).length = <numeral>` in context |
| `denseTables_word` (first and second text) | 130 s, 132 s | stated and proved for `denseData` directly: a conversion between two different closed terms holding the data |
| `RodataAt.of_writeBytesAsWords_denseData` (Base, pinned version) | 122 s (probe), 134 s (probe without `omega`) | same |
| `initialState_sign_eq` (Base, as pinned) | 149 s (probe) | its `rfl` compared `(submission.image .sign).data` with `denseData` (a projection against a constant): the kernel unfolds `denseData` and walks the list |
| `initialState_verify_eq` (Base, as pinned) | not timed, same text | same |

Rule: the kernel settles a comparison of two DIFFERENT closed terms that contain the data (`denseData`,
`denseTables`, a block, their lengths, `Riscv.dataBase signImage`) by evaluating it, one to two minutes each. So:
(1) state loader facts over a variable list `T` with `T.length = 230264` and instantiate once with
`denseTables` / `denseTables_length` (`loader_word`, `RodataAt.of_writeBytesAsWords_legacy`); (2) in an `rfl` over
`initialState`, write the data exactly as the unfolding has it, `(submission.image .sign).data` and
`Riscv.dataBase (submission.image .sign)`, then `rw [image_sign, signImage_data, dataBase_sign]`; (3) never run
`omega`/`decide` with a closed length of the data in the goal or in the context; turn numerals into lengths (or
back) only with `rw ... at`; (4) a hypothesis whose type mentions `@List.length Byte denseData` passed where
`@List.length (BitVec 8) denseData` is expected made the elaborator evaluate the list (maximum recursion): pass an
inline `by` block instead, elaborated against the expected type. With these, `DenseAt` compiles in seconds (was
309 s) and the three Base theorems drop out of the slow list.

## Milestone 3: the leader's machine files, unchanged, against the new Base

The dependency checks used the pinned Base, DenseAt, Images and AutoLayout, together with the overlay’s
`Machine/CommonHelpers.lean`, `Machine/WotsEvalProof.lean`, `Machine/HtVerifyProof.lean`. Each target was tested separately.

| File | Result | Log (``) |
|---|---|---|
| `CommonHelpers` (the leader's text, scratch overlay with only that file swapped back) | **fails**: `CommonHelpers.lean:172:86` and `:185:51`, maximum recursion depth: the `rfl` fold of `initialState` with `DATA_BASE`/`rodataBytes` in `rodataAt_initial_sign` / `rodataAt_initial_verify` (false now; the elaborator tries to evaluate the data). The overlay's patched copy (proofs replaced by `Base.rodataAt_initialState_sign/_verify`, statements kept) builds, 3.6 s | `f-mbase-20261206T060524.log` (leader's), `f-mbase-20261206T055841.log` (patched) |
| `UnrankProof` | builds unchanged (13 s) | `f-mbase-20261206T055854.log` |
| `DecodeHMsgProof` | builds unchanged (22 s) | `f-mbase-20261206T055918.log` |
| `KeygenProof` | builds unchanged (one unreachable-tactic warning, the leader's) | `f-mbase-20261206T055949.log` |
| `BgsVerifyProof` | builds unchanged (48 s; `SigCodecHelpers` unchanged too) | `f-mbase-20261206T060030.log` |
| `CommonSub` | builds unchanged (2.8 s), over the overlay's `WotsEvalProof`, which still has a `sorry` at `:160` | `f-mbase-20261206T060156.log` |
| `BgsBuildOwnerProof` | builds unchanged (80 s) | `f-mbase-20261206T060214.log` |
| `BgsSignProof` | builds unchanged | `f-mbase-20261206T060343.log` |
| `WotsLeafSignProof` | builds unchanged (27 s) | `f-mbase-20261206T060434.log` |

The four files under `CommonSub` (`CommonSub`, `BgsBuildOwnerProof`, `BgsSignProof`, `WotsLeafSignProof`) inherit
`sorryAx` from the overlay's `WotsEvalProof` stub wherever they use it; their own text elaborated without error.

## Build record

| Overlay | Target | Result | Log |
|---|---|---|---|
| repository | `Machine.Base` | `BUILD_EXIT=143` while compiling `Machine.Images` (the generated file's kernel decisions then evaluated the 230,264-byte list) | `f-mbase-20261206T044411.log` |
| repository | `Machine.Images` | `BUILD_EXIT=1`: maximum recursion depth, `Images.lean:581` to `:638` | `f-mbase-20261206T044857.log` |
| scratch (shared files + DenseAt with the milestone-2 proof) | `Machine.Base`, `F5d.DenseAt` | `BUILD_EXIT=1`: Base clean; DenseAt only `:330` (`congr 1` evaluating `denseData`) | `f-mbase-20261206T050537.log` |
| scratch (fixed) | same | none: script syntax error at line 46; no module result | (none) |
| scratch, identical to the shared files | `Machine.Base`, `F5d.DenseAt` | **`BUILD_EXIT=0`**; DenseAt compiled in 309 s | `f-mbase-20261206T054359.log` |
| repository (Base, DenseAt pinned) | `Machine.Base`, `F5d.DenseAt` | **`BUILD_EXIT=0`** (replayed) | `f-mbase-20261206T055804.log` |
| repository / scratch | milestone 3 | table above | above |
| scratch (profiler) | `F5d.DenseAt` with probes | kernel times, section "Kernel cost" | `f-mbase-20261206T060713.log`, `...061611.log`, `...062341.log`, `...063357.log` |
| scratch (Base and DenseAt with the cost fixes) | `Machine.Base` | **`BUILD_EXIT=0`**, whole build 42 s (Base recompiled) | `f-mbase-20261206T063450.log` |
| same | `Machine.Base`, `F5d.DenseAt` | **`BUILD_EXIT=0`**, 11 s; axioms of the `#print axioms` lines: `propext, Classical.choice, Quot.sound` | `f-mbase-20261206T063541.log` |
| repository (revised sources with the earlier pins) | `Machine.Base`, `F5d.DenseAt` | **`BUILD_EXIT=0`** | `f-mbase-20261206T063607.log` |
| repository | the nine milestone-3 files in one run | **`BUILD_EXIT=0`** (3,413 jobs, 3 min 40 s; `WotsEvalProof` stub `sorry` at `:160` as before) | `f-mbase-20261206T063617.log` |
| scratch | `F5d.DenseAt` with the entry shims | first `BUILD_EXIT=1` (`rfl` on closed `BitVec` values: recursion limit), then **`BUILD_EXIT=0`**; `#print axioms` of both shims: `propext, Classical.choice, Quot.sound` | `f-mbase-20261206T064350.log`, `...064513.log`, `...064537.log` |
| repository (DenseAt with the shims copied in) | `Machine.Base`, `F5d.DenseAt` | **`BUILD_EXIT=0`** | `f-mbase-20261206T064554.log` |

