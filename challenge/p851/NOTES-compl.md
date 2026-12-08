Working notes from the build of the 2,851-byte completeness and budget bounds; kept for their technical detail.

# Completeness and budgets at 2,851 bytes on submission 5e052658 (483, organizer master 76f70a6ac409)

1. Changed against 483's text (`prep/ShrincsGolfCandidate/F5_2871/`): `Digits` layer 1 sum 508, `layerCount[1]` 4334582276418487762772776163631932, `htVerifyChains_values[1]` 416, header (P = 15 on every layer); `Completeness` `minAccept[1]` 20381, `failExponent[1]` 169 (needs 158), header margins `[134, 142, 134, 133]`; `Budgets` `momentExtra[1]` 1701 in the definition and both `totalMoment_bound` literals, `VERIFY_MAX_COMPS` 2338, `4121 * 2851`, comments 2,851 / 570,200, MGF 64,954. Statements are 483's (with its new `loNodeC_valid`, `loNodeM_valid` hypotheses). Independent recomputation matches the port map's section 3 in every figure (483's literals, the four candidate steps, MGF 64,953.3, 2,338 compressions).
2. The source check left only the question of whether the three files compile against 483's tree with the changed modules; every literal re-decides by the same kernel computations that passed in the 2,852 build (same layer-1 count and constants).
3. No failure was expected in these three files. The possible exception was `totalMoment_bound`'s `hcast` rewrite chain (unchanged in structure). The alternative constants were also calculated: layer 0 to 508 (169 against 168) or layer 3 to 835 (28152, 138, 1176).

Builds on the combined sources (`CH/p851/lean`, files as prepared, no change): `Digits` `BUILD_EXIT=0`,
`f-compl-20261206T125920.log`; `Completeness` and `Budgets` `BUILD_EXIT=0`,
`f-compl-20261206T125954.log` (3,492 jobs, no `sorry`).
