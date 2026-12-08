Working notes from the build of the dense rank and unranking proofs; kept for their technical detail.

# p852: `F5d/DenseRank.lean` and `F5d/DenseRankSteps.lean`

`../f5/NOTES-rank.md` describes the interface, step lemmas and interpretations.

## Build results

- Both files build against `N` (sums 507, 507, 622, 834) and are in `lean/ShrincsGolfCandidate/F5d/`:
  `BUILD_EXIT=0 LOG=f-rank-20261206T104928.log`. No `sorry`; every `#print axioms` line is
  `propext, Classical.choice, Quot.sound`.
- Built in a scratch overlay against a scratch copy of `N`'s `Digits` at 508, 508, 622, 834: `BUILD_EXIT=0
  LOG=f-rank-20261206T105038.log`. `DenseRank.lean` itself needs no edit at 508.

## Changed against the earlier version (`../f5/lean/.../F5d/`)

- No definition and no statement used by dependent modules changed (`cnt`, `splitPrefix`, `splitBefore`, `unrank`,
  `rankOf`, the five SPEC theorems, step lemmas, `cnt_lt_pow63`, `cnt_lt_pow64`, `layerCount_lt_pow128`,
  `splitPrefix_lt_pow128`).
- Literals: `denseB_values` 11, 11, 11, 10; `splitHi_values` 462, 462, 520, 680 (same at 507 and 508).
- `cnt_lt_pow63`: new proof. `w^b < 2^63` fails on layer 2 (`53^11 > 2^63`); new `cnt_succ_le_pow : cnt w (k+1) s ≤
  w ^ k` and `htW_pow_pred_denseB_lt : htW l ^ (denseB l - 1) < 2^63`. `htW_pow_denseB_lt` removed (unused).
- `splitLo_values` in `DenseRankSteps.lean` depends on the sums: 46, 46, 50, 154 when
  `f-compl` supplies `Digits` at 508 (`BUILD_EXIT=0 LOG=f-rank-20261206T111146.log`).

- The sources with revised comments compiled against `N`'s own
  `Digits`: `BUILD_EXIT=0 LOG=f-rank-20261206T105714.log`.

## Source and build configuration

- `DenseRank.lean` contains the rank definitions. The isolated build used `P852_OVERLAY=<dir>`;
  `DenseRankSteps.lean` contains the additional lemmas. The `.lean` source identifies submission 23aece34 (F5_2871 tree).
- Unpacking does not restore a base file absent from the overlay. A changed `Digits.lean` therefore persists across builds
  unless the configuration explicitly includes `N`'s `Digits.lean` or the version from `f-compl`.

## Completeness

`C(22, 43, 508) = 4334582276418487762772776163631932`; `htVerifyChains_values` on layers 0 and 1 becomes 416.
