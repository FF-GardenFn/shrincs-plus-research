Working notes from the build of the 2,852-byte digest and parameter definitions; kept for their technical detail.

# `DigitsCarry.lean` and `Spec.lean` on the 2,854-byte base (target 2,852)

Earlier notes (statements, retired names, method): `../f5/NOTES-core.md`.

## Build and definitions

Both files in `lean/ShrincsGolfCandidate/F5_2871/` compiled against the ported
`F5d/DenseGate`, `DenseFiber`, `DenseRank` on `N`'s `Digits` (sums 507):
`BUILD_EXIT=0 LOG=f-core-20261206T105111.log`. `#print axioms` for `acceptC_inj` and the three
counting lemmas: `propext, Classical.choice, Quot.sound`.

- `DigitsCarry.lean`: the earlier file, `htP` = 15, 15, 15, 15 (`htP_le_16` holds), header names master
  `895cd3c650af`. Every statement is unchanged; no new or changed statement.
- `Spec.lean`: `N`'s file plus: `SIG_BYTES 2852`, `MID_BYTES 169` (1,352 of 1,360 middle bits),
  `REM_MID_BITS 8`, `TOP_BITS 225` (8 + 129 + 23 + 23 + 20 + 22), `tail_limit_lt` re-proved
  (`5^178 < 2^415`, `5^178 * 2^225 < 2^640`), `VERIFY_COMPS 2339` (1 + 445 + 433 + 433 + 486 + 541; `N`'s 2341
  fails `verify_comps_le_budget` at 2852), `verifyCallsF` per-layer counts 429, 429 -> 428, 428 (layers 0 and 1),
  header docstrings. The last three follow from target sums 508, 508 (module group `f-compl`, file `Digits`); nothing in `Spec`
  proves them against `Digits` (the machine and security files do).

## Dependent proofs

- Retired names still used in `N`: `Machine/GcL3Proof.lean:305` (`htP_le_14` -> `htP_le_16`, new in `N`);
  `Wire.lean:288,394` (`htP_le_14`); `CarryFacts.lean:65-70` (`acceptC_inj` restated: `exact acceptC_inj l t hp hq heq`);
  `Machine/HtTreeSignProof.lean:426`; `Machine/Base.lean:2202-2208` and `Machine/WotsEvalProof.lean` (rectangle names).
  `GateCarry`, `Extraction`, `FoldScan`, `Completeness`, `Budgets` and the `Sec*`/`Security`/`Salt*` files use none.
- The bound `w^b < 2^63` is false on layer 2 (`53^11 > 2^63`); the largest half count is `7.19e16` there
  (0.78% of `2^63`). State count bounds on the actual counts.

## Dependence on the sums

Changing the sums in `f-compl` changes `VERIFY_COMPS` and the two `verifyCallsF` literals. Neither file has another outstanding change.
