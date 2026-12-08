Working notes from the build of the 2,848-byte completeness and budget bounds; kept for their technical detail.

# Completeness and budgets at 2,848 bytes on submission ecf9306b (source checks only)

1. Changed against K's text (`ShrincsGolfCandidate/F5_2871/`): `Budgets` the proof literal `change 5024 * n ≤ 4121 * 2848` in `verify_comps_le_limit` (`VERIFY_MAX_COMPS` stays 2336), comments 2,848 / 569,600 / 2,336 (K's stale 2,341 and 570,800 comments corrected), header; `Completeness` header only (title 2,848); `Digits` comments only: header, and the layer lines made true for K (l, w, V, S of K; P = 14, 15, 15, 14 as frozen). Every constant is K's: independent recomputation reproduces K's `layerCount` (4), `minAccept` (18369, 14580, 14901, 25205), the largest allowed `failExponent` (222, 176, 180, 152 against 168, 158, 148, 137) and `momentExtra` (minimal 1923, 2549, 2481, 1332; K's one higher, valid); MGF 64,444.6.
2. Only compilation remains unchecked; the literal `4121 * 2848` needs `SIG_BYTES = 2848`. The dense modules use only `Digits`' `layerCount`, `htL`, `htW`, `htW_pos`, `htTargetSum`, `card_tuples_sum_eq_layerCount`, `QUINT_PAIR_0`, `QUINT_PAIR_NZ`, `card_bv64_pair_quint` (K's form: `Fin 35`, `(w2 % 35 + 16 * (w3 % 35)) % 35`, split at `t.val < 11`); nothing from `Completeness` or `Budgets`.
3. No failure is expected in these three files. The possible exception is the `change` line if `Spec`'s `SIG_BYTES` is not 2848 when they are built.

For a later 2,847 (cap 2,335: one target-sum step), on K's caps, minimal `momentExtra` for the stepped layer, K's
values elsewhere (MGF base 64,444.6): layer 3 to 848 is cheapest (C 4592047366272910363342669882107540, `minAccept`
24676, `failExponent` 149 against 137, `momentExtra` 1364, MGF 64,620.9); layer 0 to 447 (18053, 218, 1963,
64,655.4); layer 1 to 495 (14389, 174, 2592, 64,660.3); layer 2 to 589 (14699, 177, 2524, 64,661.5). Dense gate holds
for each (above `11·2^122`).
