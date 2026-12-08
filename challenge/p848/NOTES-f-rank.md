Working notes from the build of the 2,848-byte dense rank proofs; kept for their technical detail.

# Dense rank proofs for p848 on 496 (source checks only)

- Changed against the published p852 `F5d/DenseRank{,Steps}.lean` (496 does not touch `F5d/`; its `Digits` keeps every name used: `htL`, `htW`, `htTargetSum`, `layerCount`, `card_tuples_sum_eq_layerCount`, `htW_pos`): headers name submission ecf9306b; `denseB_values` 12, 11, 11, 10; `splitHi_values` 385, 451, 500, 680; `DenseRankSteps.splitLo_values` 26, 43, 38, 167. Every definition and every other statement is generic and unchanged; the width `denseP` does not enter these files.
- Checked in python (not built): `K`'s `layerCount` literals equal the exact counts (recursion and inclusion-exclusion); every per-layer `decide` holds on `K`'s values (`htW l ^ (denseB l - 1) < 2^63`: 36^11, 42^10, 51^10, 69^9; `layerCount l < 2^128`; the `_values` literals). Machine figures (tables 227,936 bytes; depths 9, 9, 9, 10; the gate allows 15 / 15-16 / 15-16 / 14-15 only).
- No failure is expected in these two files. The likely exception is a `_values` literal if the target sums differ from 446, 494, 588, 847 in the build.
- Freeze (widths 14, 15, 15, 14): these files do not depend on the widths and require no change. T·C words used to cross-check the frozen widths (layer 0 at P14: hi 0x2a22b9dacc9ccef6, lo 0x554a0ff8785a0000, 10.534·2^122, every valid word heavy).
