Working notes from the build of the 2,852-byte hypertree signing proof; kept for their technical detail.

# Signer layer loop and gate-carry signing at 2,852 bytes

Earlier notes: `../f5/NOTES-mhts.md`. `N` = `submission/
ShrincsGolfCandidate/F5_2871`.

## State

`HtTreeSignProof`, `HtSignProof`, `GcL3Proof`, `GcHtSign` in `p852/lean/…/Machine/` match the compiled sources.
Build targets: HtTreeSignProof, HtSignProof, GcTbProof,
GcGxProof, GcL3Proof, GcHtSign: `BUILD_EXIT=0`, 3,422 jobs, `f-mhts-20261206T113354.log`.
`htSignG_spec`, `htSignL3_spec`: axioms `[propext, Classical.choice, Quot.sound]`. `GcTbProof`, `GcGxProof`,
`GcSignDefs`: N's, unchanged. `htSignG_spec` takes `(hdense : F5d.DenseAt s)` after `hro`, before `htbl`; the frame
checks use `DENSE_LO` / `DENSE_HI` (Base). An earlier build (`f-mhts-20261206T110400.log`) stopped upstream in
`DenseRankSteps` from a mixed scratch overlay, not in these files.

## Files

| File | Change against `N` |
|---|---|
| `Machine/HtTreeSignProof.lean` | `carryClear_rv64`: `htP_le_14` -> `htP_le_16`, `2^14` -> `2^16`; header |
| `Machine/HtSignProof.lean` | merge resolved (N's public names, N's removal of `htSign_spec`); `ht_grind_spec` + `F5d.DenseAt s`, budget `60 * rem + denseEvalSteps l`, `c.steps ≤ 60 * (res.1 - acc) + denseEvalSteps l`, `c.cycles ≤ 200 * (res.1 - acc) + denseEvalCycles l` (N: 230 / 830); `hsLayerMaxSteps l = wotsLeafSteps l + 60 * cap + denseEvalSteps l + htTreeSteps l + 100`, `hsLayerMaxCycles l = wotsLeafCycles l + 200 * cap + denseEvalCycles l + htTreeCycles l + 100`; `ht_layer_spec` + `(hdense : F5d.DenseAt s)` after `hro`; new public `hsLayerMemRanges_dense`, `htSignMemRanges_dense` |
| `Machine/GcL3Proof.lean` | `l3_grind_spec` as `ht_grind_spec`; `L3_MAX_STEPS` 964,728,950 -> 251,705,270, `L3_MAX_CYCLES` 3,481,504,700 -> 839,101,180 (`wotsLeaf 3 + 60/200 * 2^22 + 8000 + 500/800`), `l3_dense_le` (`denseEval* 3 ≤ 8000`), `l3_max_*_ge` restated; `l3_main`, `htSignL3_spec` + `(hdense : F5d.DenseAt s)` after `hro`; `l3_carry` cites `htP_le_16` |
| `Machine/GcHtSign.lean` | `htSignG_spec` + `(hdense : F5d.DenseAt s)` after `hro` (before `htbl`), threaded to layers 0..2 and layer 3 |

`HT_SIGN_MAX_STEPS = 8,500,000,000`, `HT_SIGN_MAX_CYCLES = 28,000,000,000` (N's) kept. Proved four-layer sums + 200
(Python on the definitions, decoder values 4070/4070/4742/6014 steps, 4088/4088/4760/6032 cycles): N 6,112,235,714
steps / 22,243,027,785 cycles; now 1,655,806,610 / 5,727,974,753.

## Open

No open issue for 2,852. The corresponding 2,851 changes are in `../p851/NOTES-mhts.md`.
