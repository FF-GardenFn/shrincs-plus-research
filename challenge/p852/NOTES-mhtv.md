Working notes from the build of the 2,852-byte hypertree verification proof; kept for their technical detail.

# Hypertree verification at p852: `Machine/HtVerifyProof.lean`, `Machine/GcVerify.lean`

`CH` = `challenge`, `N` = the 2,854-byte base
(`submission/ShrincsGolfCandidate/F5_2871`), overlay `CH/p852/lean/ShrincsGolfCandidate`.
`HtVerifyProof.lean` incorporates both overlapping changes from the three-way merge. Related notes: `CH/f5/NOTES-mhtv.md`.

## Cycle slack

N's proved components as `VerifyProof` composes them (true path): unpack 40,000, decodeHMsg 6,000, bgsVerify 86,000,
htVerify 365,000, checkHMsg 16, gcHook 11, hmsg hash 130, start block 25, 10 jumps/branches: **497,192**. N proves
570,799 before the halt. For `C = 570,400` (internal ≤ 570,399): **73,207 cycles of slack** with htVerify at 365,000.
The htVerify sum is `4·5,170 + Σ denseEvalCycles + 164·1,828`; the decoder formula on the new parameters gives
(4,088 / 4,088 / 4,760 / 6,032 by independent arithmetic) and 339,440 + 28 = 339,468 ≤ 365,000.

## Changes against N's `HtVerifyProof.lean`

The earlier change (see `CH/f5/NOTES-mhtv.md`: `DenseAt` hypothesis, decoder call through `wotsEvalCode_VF`,
per-layer `2290 + denseEvalSteps l` / `5120 + denseEvalCycles l`, `htVerify_denseAt`), plus for the sums 508, 508:
`hashCalls_htVerifyIdeal` layer counts 428 / 428 / 481 / 536 (N: 429 / 429 / 481 / 536; equal to the
`Spec.verifyCallsF`, literals), `hvLayersBlocks_4 = 1893` (N 1895), `htVerify_spec` blocks ≤ 1893 (N 1895), fuel and steps
80000 (N 60000; `hvLayersSteps_4 ≤ 79000`, own sum about 75,784 + 28), cycles ≤ 365000 (N's; `hvLayersCycles_4 ≤
360000`, N's). The counts and block sums are computed in the proofs from `htVerifyChains` and `htH` (`rfl`, `decide`);
only the statement numerals name them.

## `GcVerify.lean`

N's file uses `VF_CODE_gc_hook` at 0x22a4, `VF_CODE_gc_cstub` at 0x22d0, targets 0x12c0, 0x1968, 0x19ac, memory
0x1060 and 0x3600. No change is expected if the stubs retain N's addresses (dense_eval appended after them).
The address checks use `CH/p852/asm/LAYOUT.md` and the generated `AutoLayout.lean`. N's `Gc*` files make
no use of `initialState`, `dataBase` or the loader's sp; `DATA_BASE` and the 848 legacy bytes unchanged.

Bounds for the top-level proof: htVerify_spec fuel and steps 80000, cycles 365000, blocks 1893, `hdense` after `hro`.

## Build record

| Configuration | Target | Result | Log |
|---|---|---|---|
| `Digits`/`Images`/`AutoLayout`, `Base`/`DenseAt`, `WotsEvalProof`/`DenseEvalProof`, `CommonHelpers` | `HtVerifyProof`, `GcVerify` | `BUILD_EXIT=1` in `DenseRankSteps` (`splitLo_values` still 45, 45 for sum 507); `GcVerify` built (N's file, unchanged) | `f-mhtv-20261206T110334.log` |
| With `splitLo_values` 46, 46 in an isolated copy | same | `BUILD_EXIT=1` in `DenseEvalProof` (omega) | `f-mhtv-20261206T110745.log` |
| `WotsEvalProof` with `denseEval_spec` stubbed for this check (no `DenseEvalProof`) | `HtVerifyProof`, `GcVerify` | **`BUILD_EXIT=0`**, 3,411 jobs; `sorryAx` only from that scratch stub | `f-mhtv-20261206T110858.log` |

| `HtVerifyProof.lean`, sha256 2a5ea894…3fcb07; final `WotsEvalProof`/`DenseEvalProof`, no stand-in | `HtVerifyProof`, `GcVerify` | **`BUILD_EXIT=0`**, 3,412 jobs; **`htVerify_spec` depends on axioms: [propext, Classical.choice, Quot.sound]** | `f-mhtv-20261206T113343.log` |

Decoder values in the tested p852 `WotsEvalProof`: `denseEvalCycles` 4,088 / 4,088 / 4,760 / 6,032, `denseEvalSteps`
4,070 / 4,070 / 4,742 / 6,014: the numbers used above.

## Left

- `GcVerify.lean`: N's file builds unchanged on the assembled layout (gc stubs, `VF_CODE_ht_verify` identical to N's). Not
  in the overlay (no change).
- `HtVerifyProof.lean` compiled cleanly (above). A change to the sums would affect
  the two 428 literals in `hashCalls_htVerifyIdeal` and `Spec`, and the 1893 block
  bound.
