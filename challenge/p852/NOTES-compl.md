Working notes from the build of the 2,852-byte completeness and budget bounds; kept for their technical detail.

# Target sums and budgets on the 2,854-byte base (target 2,852)

`N` = `submission/ShrincsGolfCandidate/F5_2871`.

## Sums gate (layers 0 and 1: 507 to 508; `htP` kept at N's values)

| Layer | `(L, w, S)` | `layerCount` | `⌊10^9 · 8qC / 2^256⌋` | max `failExponent` | min `momentExtra` |
|---|---|---|---|---|---|
| 0, 1 at 507 (N) | (22, 43, 507) | 4391900675915921943754191796140348 (independent count = N's) | 20650 | 249 | 1675 |
| 0, 1 at 508 | (22, 43, 508) | 4334582276418487762772776163631932 | 20381 | 246 (246.66) | 1701 |

The count is a dynamic program over the digits, checked by inclusion and exclusion; the same method gives
exactly N's `minAccept`, `failExponent` and `momentExtra` on N's sums.

Changes against `N` for 508/508:

| File | Change |
|---|---|
| `Digits.lean` | `htTargetSum` 507, 507 to 508, 508; `layerCount` layers 0 and 1; `htVerifyChains_values` 417 to 416; header lines |
| `Completeness.lean` | `minAccept` 20650 to 20381 (layers 0, 1); `failExponent` 249 to 246; header (`failExponent`, margins 212, 222 to 209, 219) |
| `Budgets.lean` | `momentExtra` 1675 to 1701 (layers 0, 1) in the definition and in the two literal copies in `totalMoment_bound`; header (MGF 62,023 to 62,300) |

Union bound: layer 0 needs `37 + 131 = 168 ≤ 246`, layer 1 `27 + 131 = 158 ≤ 246`. Total moment
`1.2613 · 1.1701² · 1.1391 · 1.1151 · 2^14 · 1.7335 = 62,299.4 < 65,536`.

Fallbacks (numbers only, not built): every one passes after the same kind of retune.

| Sums | `minAccept` | `failExponent` | `momentExtra` | MGF |
|---|---|---|---|---|
| 507, 507, 622, 836 | 20650, 20650, 24253, 27606 | 249, 249, 183, 167 | 1675, 1675, 1391, 1202 | 62,306.5 |
| 508, 507, 623, 834 | 20381, 20650, 23885, 28706 | 246, 249, 180, 173 | 1701, 1675, 1416, 1151 | 62,297.4 |
| 507, 507, 624, 834 | 20650, 20650, 23518, 28706 | 249, 249, 177, 173 | 1675, 1675, 1441, 1151 | 62,295.1 |

## Where the sums meet the rest of the tree (N, by grep)

- Non-machine, generic in the sums (no edit expected): `CarryFacts.lean:50` (`htTargetSum l < htL l * (htW l - 1)`
  by `decide`, 508 < 924), `SecFinalTransfer.lean:391, :414`, `DigitsCarry.lean`.
- `Spec.lean`: `VERIFY_COMPS = 2341` and its docstring `1 + 445 + 434 + 434 + 486 + 541`; at 508/508 the
  layer terms are 433, 433: total 2,339. `SIGN_DET_COMPS`, `KEYGEN_COMPS`, `TABLE_COMPS`: no sum in them.
- Machine: `Machine/Base.lean:2207` `htParamField l 10 = htTargetSum l`, checked against the image data by
  `checkHtParams` (`:2214`, `decide +kernel`): the data word `16 * l + 10` of the parameter rows must read 508 for
  layers 0 and 1. `Machine/HtVerifyProof.lean:2015` `hvLayersBlocks_4 = 1895` (`= 2·434 + 486 + 541`; becomes 1893);
  `:2016-2017` steps `≤ 58000`, cycles `≤ 360000` (looser with fewer chains); per-layer costs `:1559-1574` symbolic in
  `htVerifyChains`. `Machine/VerifyProof.lean:338-340, :382, :617-618, :677, :684`: `VERIFY_COMPS` and the cycle
  literals 570800 / 570799 (to 570400 / 570399 at 2,852 bytes). `Machine/WotsEvalProof.lean:372, :678-815`: the old
  decoder reads the sum from data field 10 (replaced by the dense routine; its tables `n i j`, `H u` depend on `S`).
  `Certificate.lean:9, :11, :56, :66` and `Solution.lean:25`: 570800.

## Build record

| Configuration | Target | Result |
|---|---|---|
| Three changed files on `N` | `Digits` | `BUILD_EXIT=0`, `f-compl-20261206T104907.log` |
| Three changed files on `N` | `Budgets` (with `Completeness`) | `BUILD_EXIT=0`, `f-compl-20261206T112558.log`, 3,488 jobs: **the sums gate passes in Lean** |
| Two budget files with Spec at 2,852 | `Completeness`, `Budgets` | `BUILD_EXIT=0`, `f-compl-20261206T112737.log`, 3,491 jobs, no `sorry` |

`Completeness.lean` and `Budgets.lean` were combined with the identical `Digits.lean` used for the sums check.

## State

| File | Against `N` |
|---|---|
| `Digits.lean` | sums 508, 508; `layerCount` layers 0, 1; `htVerifyChains_values` 416; header lines. No derivation line in this version; a comment change to `Digits` triggers a rebuild of nearly all dependents |
| `Completeness.lean` | `minAccept` 20381, `failExponent` 246 (layers 0, 1); derivation header |
| `Budgets.lean` | `momentExtra` 1701 (layers 0, 1; definition and `totalMoment_bound`); `VERIFY_MAX_COMPS` 2339; `4121 * 2852` in `verify_comps_le_limit`; comments 2,852 / 570,400; derivation header |

Statements: all `N`'s. For `Certificate.lean`: `570800` to `570400` at `:56`, `:66` (the `le_rfl` at `:64`
and `:71` need it); `Solution.lean:25`. `VERIFY_COMPS ≤ VERIFY_MAX_COMPS` is `2339 ≤ 2339`.

Source headers on all three files (pattern "Derived from submission 23aece34's file of the same name
(Apache 2.0). Changed for the dense layer labels: ..."; `Digits` docstring: S 508, 508, 622, 834; V 416, 416, 470,
526; P = 15 on every layer). Build with those headers: `BUILD_EXIT=0`,
`f-compl-20261206T113000.log`, 3,491 jobs.

## Cost of one more verifier compression (signing moment; base 508, 508, 622, 834, MGF 62,299.4)

| Step | `minAccept`, `failExponent`, `momentExtra` of the changed layer | MGF |
|---|---|---|
| layer 2 to 623 | 23885, 180, 1416 | 62,436.1 (+136.7) |
| layer 3 to 835 | 28152, 170, 1176 | 62,439.1 (+139.7) |
| layer 0 or 1 to 509 | 20109, 243, 1728 | 62,443.1 (+143.8) |
| layer 2 to 624 (two steps) | 23518, 177, 1441 | 62,572.9 (+273.5) |
| layer 2 to 625 | 23151, 175, 1467 | (third step on layer 2) |

Changing the base counter caps changes the fail-exponent margins.
