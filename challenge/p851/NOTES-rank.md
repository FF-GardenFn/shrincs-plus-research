Working notes from the build of the 2,851-byte dense rank proofs; kept for their technical detail.

# Dense rank proofs for p851 on 483

- Changed against the published 2,852 files (`p852/lean/.../F5d/DenseRank{,Steps}.lean`; 483 does not touch `F5d/`): headers name submission 5e052658; `DenseRankSteps.splitLo_values` = 45, 46, 52, 154 (sums 507, 508, 624, 834). `DenseRank.lean` needs nothing else: `(L, w)` and `(a, b)` = (11,11), (11,11), (10,11), (10,10) are `N`'s; `splitHi_values` 462, 462, 520, 680 unchanged (`min(624, 520) = 520`); `htW_pow_pred_denseB_lt` unchanged; `layerCount_lt_pow128` and `cnt_layer` follow `Digits` by re-decide and by `card_tuples_sum_eq_layerCount`.
- The source check assumed that 483's `Digits.lean` keeps `card_tuples_sum_eq_layerCount` and `htW_pos` with the same statements (its diff touches only the layer-2 sum, the layer-2 `layerCount` literal, the counter caps and `htVerifyChains_values`, so it should); checked on paper: `C(21,53,624)` = 483's literal 5001817157536097219516724728244780, `C(22,43,508)` = 4334582276418487762772776163631932.
- No failure was expected in `F5d/DenseRank*`. The possible exceptions were `splitLo_values` (if the target sums differ from 507, 508, 624, 834) or `layerCount_lt_pow128` (if a literal in `Digits` is wrong).
- Built on master 76f70a6ac409 with `Digits` at 507, 508, 624, 834, files exactly as prepared: `BUILD_EXIT=0 LOG=f-rank-20261206T130136.log`; 17 axiom lines, all `propext, Classical.choice, Quot.sound`.
