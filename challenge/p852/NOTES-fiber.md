Working notes from the build of the 2,852-byte digest gate and fiber counts; kept for their technical detail.

# Digest fibers on the 2,854-byte base (target 2,852)

Files: `lean/ShrincsGolfCandidate/F5d/DenseGate.lean`, `F5d/DenseFiber.lean`.

## Gate and fiber results

- `DenseGate`: `denseP = 15, 15, 15, 15`, so `T = 2^15` on every layer. `denseP_values` is restated. New:
  `denseP_eq (l) : denseP l = 15` and `denseT_eq (l) : denseT l = 2 ^ 15`. Every other name and statement is as
  the earlier names (`../f5/NOTES-fiber.md` lists them, and lists the names used by `DigitsCarry`).
  `denseP_le_16` and `denseP_ge_14` still hold.
- `DenseFiber`: only the header changed. Every statement goes through `denseP`, `denseT`, `layerCount` and
  the gate.
- Builds:
  - Against `N`'s `Digits` (sums 507, 507, 622, 834): `BUILD_EXIT=0 LOG=f-fiber-20261206T104825.log`.
  - Against a scratch copy of `N`'s `Digits` with sums 508 on layers 0 and 1, `layerCount` 0 and 1 =
    `4334582276418487762772776163631932`, and `htVerifyChains` 0 and 1 = 416. `Digits` itself re-decides
    (`inclExclCount_eq_layerCount`). `BUILD_EXIT=0 LOG=f-fiber-20261206T104908.log`. That test
    used the modified `Digits` in isolation.
- Python check (dynamic programming over digit sums):
  - `N`'s literals for 507, 622 and 834 match.
  - `T*C / 2^125` is 3.383 (507), 3.339 (508), 3.974 (layer 2) and 4.703 (layer 3), all inside (1, 5).
  - `2^110 < C` on every layer.
- Nothing moved in `N` that this package uses: `Requests` is identical to `O`'s. `QUINT_PAIR_0`, `QUINT_PAIR_NZ`
  and `card_bv64_pair_quint` are unchanged. `N`'s `DigitsCarry` bounds are the same shapes:
  `layerCount l * (8 * QUINT_PAIR_NZ)` and `layerCount l * (8 * QUINT_PAIR_0)`.

## Dependence on the sums

The gate proof for the revised `Digits` needs no edit: it is `fin_cases` plus `decide`.
