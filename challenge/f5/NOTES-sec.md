Working notes from the build of the F5 dense decoder security proof; kept for their technical detail.

# Security of the dense decoder

Paths: `CH` = `challenge`,
`F` = the leader's `submission/ShrincsGolfCandidate/F5_2871` (read only),
`O` = our overlay `CH/f5/lean/ShrincsGolfCandidate/F5_2871`. Build: from `CH/f5`,
`tools/vmbuild.sh f-sec ShrincsGolfCandidate.F5_2871.<Module>`.

**State: done.** The chain builds on the real overlay through `SecFinish` (`f5_security`),
`BUILD_EXIT=0`, `f-sec-20261206T050238.log`; one leader file patched (`SecFinishMid`, one proof
line); axioms `[propext, Classical.choice, Quot.sound]`. Details: sections 2, 4, 5.

Note on the target: `f5_security` is declared in `F/SecFinish.lean:1906`, not in `Security.lean` (which holds the
key/coverage rate lemmas and is imported by `SecFinishBase`). `Certificate.lean:74` consumes it.

## 1 · Import map (from `^import` lines of `F`; leader file names, `F5_2871.` prefix dropped)

Topological order of the closure of `SecFinish` (Occ* omitted: 54 files, all reached only through `BgsCode`
and `BgsCover -> OccComplete`). Column "needs" = which of DigitsCarry / Spec / Wire / CarryFacts the module
reaches, directly or through imports.

| # | Module | Direct imports (F5_2871 only) | Needs |
|---|---|---|---|
| 1 | Requests | none | none |
| 2 | Digits | none | none |
| 3 | BlindCore | Requests, Digits | none |
| 4 | SecTransfer | none | none |
| 5 | DigitsCarry | Digits, Requests (overlay: + F5d.DenseGate, DenseFiber, DenseRank) | (is one) |
| 6 | BgsCode | Requests, OccOwner | none |
| 7 | Spec | Requests, Digits, DigitsCarry, BgsCode | DigitsCarry |
| 8 | SecCodec | Spec | DigitsCarry, Spec |
| 9 | Rates | Requests | none |
| 10 | SecBlindGame | BlindCore, SecTransfer, SecCodec, Rates | DigitsCarry, Spec |
| 11 | Wire | Spec | DigitsCarry, Spec |
| 12 | CarryFacts | Wire | DigitsCarry, Spec, Wire |
| 13 | BgsCover | OccComplete, Rates | none |
| 14 | Extraction | SecBlindGame, CarryFacts, BgsCover | all four |
| 15 | SecFinalTransfer | SecBlindGame, Extraction | all four |
| 16 | SaltTape | Spec | DigitsCarry, Spec |
| 17 | SecAdvanceBase | SaltTape, SecCodec, BlindCore, Rates | DigitsCarry, Spec |
| 18 | SaltCharge | BgsCode, Rates | none |
| 19 | FoldScan | SaltTape, SaltCharge | DigitsCarry, Spec |
| 20 | SaltLedger | SecAdvanceBase, FoldScan | DigitsCarry, Spec |
| 21 | SecAdvance | SaltLedger | DigitsCarry, Spec |
| 22 | SecPlantedTransfer | SecFinalTransfer, Extraction, SecAdvance, Wire | all four |
| 23 | SaltPrefix | SecPlantedTransfer | all four |
| 24 | SecCoverage | BgsCover, BlindCore, SecAdvance | DigitsCarry, Spec |
| 25 | Security | CarryFacts, SecTransfer, SecAdvance, SecCoverage | all four |
| 26 | SecFinishBase | Security, SecPlantedTransfer | all four |
| 27 | SecCarryHit | Extraction, Wire, SecAdvance, SecTransfer, SecCoverage | all four |
| 28 | SecCarryWidth | SecBlindGame, SecCarryHit | all four |
| 29 | SecCarrySites | SecCarryWidth | all four |
| 30 | SecFinishMid | SaltPrefix, SecFinishBase, SecCarrySites | all four |
| 31 | SecFinishTail | SecFinishMid | all four |
| 32 | SecFinishInv | SecFinishTail | all four |
| 33 | SecCarryEarly | SecCarrySites | all four |
| 34 | SecFinishTransfer | SecFinishInv, SecCarryEarly | all four |
| 35 | SecFinishWots | SecFinishTransfer | all four |
| 36 | SecFinishBgs | SecFinishWots | all four |
| 37 | SecFinish (`f5_security`) | SecFinishBgs | all four |

Not in the chain: `Completeness`, `Budgets` (import `CarryFacts`), `Certificate` (imports `SecFinish`,
`Budgets` and the machine proofs), `Machine/*`.

## 2 · Per file: built unchanged / patched

Uses of the decoder's names in the leader's security files (counts of occurrences; none of the retired names
`htR`, `htQ1`, `carryPrefix`, `carryDigit`, `htLHiC`, `htLimHiC`, `htL_eq`, `htP_le_14`, nor `htP` itself, occurs
in any of them): Extraction (extractDigitC 15, payloadC 6, wotsValidC 4, wotsAcceptC 4, carryClear 4, carryTarget
3, carrySplice 2, extractDigitC_le_max, extractDigitC_lt, validC_payload_lt, wots_incomparableC, wots_pos_chainC 1
each); SecFinalTransfer (extractDigitC 5, wotsValidC 4, payloadC, carryTarget, verify_steps_sumC); SecFinish
(extractDigitC 6, wotsValidC 5, payloadC 3, carryTarget 3, extractDigitC_lt, wots_pos_chainC); SecCarrySites
(wotsAcceptAns 3, extractDigitC 2, extractDigitC_lt 2, wotsValidC, carryClear, carryTarget); SecCarryWidth
(carryTarget, extractDigitC, payloadC, wotsValidC); SecFinishMid (extractDigitC 2, carryClear, carryTarget);
SecFinishTail (wotsAcceptAns 15, carryTarget, extractDigitC_lt); SecFinishTransfer (wotsAcceptAns 8, carryTarget
5); SecFinishInv (wotsAcceptAns, wotsAcceptC); SecFinishWots (wotsAcceptAns 2); SecCarryHit, SecPlantedTransfer
(wotsAcceptAns 1). `SIG_BYTES` appears only symbolically; no literal 2871 in any security file. The only
kernel-evaluated decision on the decoder is `SecCarrySites.lean:38` (`receiptZeroInvalid`, `decide +kernel`).

| File | State | Note |
|---|---|---|
| SecFinishMid | **patched**, 1 proof line + 6 header lines | `signLayer_at` (`:596`): `\| none => rfl` → `\| none => exact (rfl : (none : Option (HtLayerSig l × BitVec 256)) = none)`. Why: "(kernel) deep recursion detected" at `:596:8`. Bisected on the scratch overlay (`f-sec-20261206T043636.log`, `f-sec-20261206T044248.log`): the four sub-steps (`good`, `wots`, `target_eq`, the final structure `rfl`) pass the kernel alone; cut-off copies pass up to `rw [target_eq, ctr]` and fail from `cases found … \| none => rfl` on. The kernel checks `none >>= F = none >>= G` by comparing the arguments `F`, `G` first (same head `bind`); `F` and `G` are not definitionally equal (oracle chains vs table lookups), and with the ranking decoder the attempt reduces `extractDigitC` → `wotsValidC` → `Nat` order on `BitVec.toNat` of an opaque hash, which overflows. Typing the `rfl` as `none = none` makes the kernel reduce each side to `none`. Same proof, no new argument. |
| DigitsCarry, Spec, Wire, CarryFacts, F5d/* | overlay dependencies | built |
| SecCodec, SecBlindGame, Extraction, SecFinalTransfer, SaltTape, SecAdvanceBase, FoldScan, SaltLedger, SecAdvance, SecPlantedTransfer, SaltPrefix, SecCoverage, Security, SecFinishBase, SecCarryHit, SecCarryWidth, SecCarrySites, SecFinishTail, SecFinishInv, SecCarryEarly, SecFinishTransfer, SecFinishWots, SecFinishBgs, SecFinish | **built unchanged** (recompiled against the new DigitsCarry/Spec/Wire/CarryFacts) | `receiptZeroInvalid`'s `decide +kernel` passes unchanged on the new decoder |
| Requests, Digits, BlindCore, SecTransfer, BgsCode, Rates, BgsCover, SaltCharge, Occ* | unchanged and not dependent on any overlay file (replayed from the base tree) | |

Every public statement in the chain is the leader's; the only edit is the one proof line above.

Possible cause identified by bisection: with the ranking decoder, ANY kernel definitional check
that compares a term containing `extractDigitC l (merkleWords (h q)).1 (merkleWords (h q)).2 c` (or `wotsValidC`,
`wotsAcceptAns` on a hash) against a term that is not syntactically the same can now reduce into `Nat` arithmetic on
`BitVec.toNat` of the hash and overflow the kernel stack, where the leader's decoder got stuck at once (its first
test was `c.val < htL l - 1` on a bound variable). The machine proofs (`HtSignProof`, `HtVerifyProof`,
`WotsEvalProof`) and `Completeness` may meet the same; the repair pattern is to state the reduced form explicitly
(a typed `rfl`, `show`, or a rewrite) so the kernel never compares the two continuations.

## 3 · The three checks, from the source

### (a) Where the security proof charges the layer digest

The charge is the point mass of one fixed `merkleWords` pair:

- `F/SecCarryHit.lean:97` `wots_digest_collisionC`: the event is "some counter `c` found by the grind on the updated
  oracle has `reqWotsDigest … c … ≠ q` and `merkleWords ans = merkleWords (h (reqWotsDigest … c …))`". The proof
  (`:105-134`) replaces the updated oracle by the test with the varied query `q` removed (`omitQuery`: `false` on
  `wire c = q`), so the counter `ctr` that the grind stops on does not depend on `ans`; the event then implies
  `merkleWords ans = merkleWords (h (wire ctr))`, ONE pair fixed before `ans` is drawn, and is bounded at `:130` by
  `Rates.uniform_merkleWords (merkleWords (h (wire ctr)))` (`F/Rates.lean:518`: `Pr[merkleWords v = x] ≤
  merkleMass` for any fixed `x : Node`) then `Rates.merkleMass_le_rHi` (`:454`), with
  `merkleMass = 8 * (q128 + 1) * unitRisk` (`:444`) and `rHi = (8 * 2^128 + 45) * baseUnit` (`:445`).
  The acceptance test `wotsAcceptAns l ans t` enters only as the predicate the grind evaluates; no bound on its
  probability or on the number of accepting answers is used.
- `_honest` (`:136`) is the same bound after `htTargetF_kind9` (`:91`) shows the target does not move on a kind-9
  query; `wots_fresh_chargeC` (`:165`) lifts it to a fresh query inside a word sample (`≤ Rates.rHi`);
  `SecFinishTail.lean:834` `wots_fresh_charge` re-exports it; `SecFinishTransfer.lean:1636` applies it; the per-query
  rate is `SecFinishTail.lean:814` `wotsRate q = if tagOf q = 0 ∧ kindOf q = 9 then Rates.rHi else 0`, summed over
  the observed trace by `SecFinishWots.lean:821` `observedWots_charge`.
- The same pattern (fixed pair, `uniform_merkleWords`, `merkleMass_le_rHi`) is repeated in
  `F/SecPlantedTransfer.lean:425` `wots_digest_collision` (`:458`).
- `SecFinishInv.lean:1178` `wotsCollision_impossible_on_grind_prefix` uses only that equal pairs give equal tests
  (`congrArg (fun n : Node => wotsAcceptC l n.1 n.2 target) collision`, `:1193`).

No step uses the number of labels or the rectangle: a scan of every non-machine `F` file for `layerCount`,
`card_wotsAcceptAns_ge/le`, `card_wotsAcceptC_eq_layerCount`, `htP`, `htR`, `htQ1`, `carryPrefix`, `carryDigit`,
`htLHiC`, `htLimHiC`, `htL_eq`, `htP_le_14` finds them only in `DigitsCarry`, `Digits`, and `Completeness` (`:665`,
`:680`, the lower bound for completeness). None occurs in any `Sec*`, `Extraction`, `Security`, `Salt*` or
`FoldScan` file. The security files use the decoder only through `wotsValidC`, `payloadC`, `extractDigitC`,
`wotsAcceptC/Ans`, `carryTarget/Clear/Splice` and the kept lemmas `validC_payload_lt`, `extractDigitC_lt`,
`extractDigitC_le_max`, `carryTarget_carrySplice`, `carrySplice_carryClear`, `carryClear_carrySplice`,
`wots_incomparableC`, `wots_pos_chainC`, `verify_steps_sumC` (counts per file in section 2).

### (b) What the proof needs from "the all-zero answer is invalid"

- `F/SecCarrySites.lean:37` `receiptZeroInvalid (l) : receiptValid l 0 = false`, where
  `receiptValid l ans = wotsValidC l (merkleWords ans).1 (merkleWords ans).2` (`:17`). Leader proof:
  `fin_cases l <;> decide +kernel`.
- `:40` `receiptDigit_zero : receiptDigit l 0 c = htW l` (invalid answers get digit `w`).
- `:247` `preMerkleSites d l := layerOpens d l 0`: the sites the simulator exposes before the grind
  (`earlySites`, `:248`; `preparedLayer`, `openLayer`). With every digit `w`, the chain part of `layerOpens`
  is `List.range' w (w - w) = []`, so only the authentication path and climb sites (Merkle sites) are opened.
- `F/SecCarryEarly.lean:22` `preMerkle_shape` (every pre-grind site is an `xmssAt`), `:36` `preMerkle_no_chain`
  (no `chainAt` site is in it), used at `SecFinishBgs.lean:2257` to rule out a WOTS chain site being in the
  pre-opened set (`GrindSite`'s last case, `:1957`), and `SecFinishInv.lean:868` (`earlySites_wotsClosed`, the use at `:871`).
- The new decoder gives it: `merkleWords 0` flattens to `X = 0` and validity needs `1 ≤ X`
  (`F5d.denseValid_merkleWords_zero`, `F5d/DenseFiber.lean:251`; `wotsValidC_zero` for the pair `(0, 0)`,
  `O/DigitsCarry.lean:94`). In the leader the zero answer was invalid for a different reason (the derived last
  digit `S - 0 = S ≥ w`).

### (c) No Occ* file depends on anything touched

Read literally ("no Occ* file in the import closure of a touched file"), this does not hold, and did not in the
leader: `SecFinishMid` (and every file of the chain from `Spec` on) imports Occ* files through
`Spec -> BgsCode -> OccOwner` and `Extraction -> BgsCover -> OccComplete`. What SPEC §6 needs is the other
direction, which holds:

Computed from the `^import` lines of all 54 `F/Occ*.lean`: the union of their import closures holds, besides Occ*
files, only `BgsCode` and `Requests` (and the organizer's `ShrincsGolf`). No Occ* file imports, directly or through
imports, `DigitsCarry`, `Spec`, `Wire`, `CarryFacts`, `Completeness`, `Budgets`, `Extraction`, `Security`, any
`Sec*` or `Salt*` file, `FoldScan`, `BlindCore`, `Rates` or `BgsCover`. So no Occ* file is rebuilt or changed by
anything in the overlay (no overlay file is an Occ* file, `BgsCode` or `Requests`; the overlay's `Machine/*` files
are not imported by any Occ* file either). The security chain imports the 54 Occ* files unchanged.

## 4 · Build record

| Target | Result | Log on the host |
|---|---|---|
| SecCoverage, SecBlindGame | `BUILD_EXIT=1`: stopped in `DigitsCarry.lean:240` (unknown `F5d.unrank_lt`): `DenseRank` lacked the SPEC §3 theorems | `f-sec-20261206T042546.log` |
| CarryFacts | `BUILD_EXIT=1`: `F5d/DenseRank.lean:786:49` omega | `f-sec-20261206T042640.log` |
| CarryFacts, SCRATCH overlay (see below) | `BUILD_EXIT=0` (Wire, CarryFacts built; sorryAx from the scratch DenseRank only) | `f-sec-20261206T042726.log` |
| SecFinish, SCRATCH | `BUILD_EXIT=1`: one error, `SecFinishMid.lean:596:8` (kernel) deep recursion (`signLayer_at`); every module not importing SecFinishMid built | `f-sec-20261206T042817.log` |
| SecFinishMid, SCRATCH + probes | `BUILD_EXIT=1`: probes `good`, `wots`, `target_eq`, final `rfl` pass; original and probe-assembled copy fail | `f-sec-20261206T043636.log` |
| SecFinishMid, SCRATCH + cut-off copies | `BUILD_EXIT=1`: copies cut before `unfold`, after the first `change`, after `rw [target_eq, ctr]` pass; from `cases found … \| none => rfl` on they fail | `f-sec-20261206T044248.log` |
| **SecFinish, real overlay** (patched SecFinishMid; DenseRank = the pinned version, identical to the overlay's) | **`BUILD_EXIT=0`**, 3,478 jobs, DigitsCarry rebuilt and the whole chain after it; no `sorry` | `f-sec-20261206T045416.log` |
| F5d.FsecAxioms (SCRATCH copy of the real overlay + one print file) | `BUILD_EXIT=0`; prints the axioms line in section 5 | `f-sec-20261206T050211.log` |
| **all 29 chain modules named as targets, real overlay** (DigitsCarry … SecFinish in section 1 order) | **`BUILD_EXIT=0`**, 3,478 jobs | `f-sec-20261206T050238.log` |

The compiled overlay (sha256, first 16 hex): DigitsCarry `b4784fef5e89fabf`, Spec `11603d689e17dbf0`, Wire
`ae1a9a04d19f0969`, CarryFacts `d8f9f4cc8885e05e`, SecFinishMid `8d2022fe84105597`, DenseGate `401d8e921af4a79c`,
DenseFiber `7da7f0fd9d84c3f9`, DenseRank `17fde387abff4418` (= the pin), DenseRankSteps `20ddb297d32793c9`.
These source hashes identify the inputs to the build command in section 6.

Diagnostic builds with incomplete ranking proofs used a SCRATCH overlay: `F5d/DenseRank.lean` was supplied through `F5_OVERLAY` =
a directory outside the repository: a copy of the shared overlay in
which `DenseRank` is cut after its definitions and the five SPEC §3 theorems are stated with `sorry`. That copy is
never in the shared overlay; every `sorryAx` in a SCRATCH build comes from it. Only builds of the real overlay count
as evidence.

The bisection used a separate copy of `F5_2871/SecFinishMid.lean`; the axiom check used `F5d/` with `FsecAxioms.lean`. Neither diagnostic copy is in the shared overlay.

## 5 · Axioms

Axiom check (`F5d/FsecAxioms.lean` in a scratch copy of the overlay: `import ...SecFinish` and one
`#print axioms`):

    info: ShrincsGolfCandidate/F5d/FsecAxioms.lean:6:0: 'ShrincsGolfCandidate.F5_2871.SecFinish.f5_security' depends on axioms: [propext, Classical.choice, Quot.sound]

## 6 · Scope of the security build

- Done: the chain builds on the real overlay up to `SecFinish.f5_security`, every statement kept, one proof line
  patched (`SecFinishMid`). Check, from `CH/f5`:
  `tools/vmbuild.sh f-sec ShrincsGolfCandidate.F5_2871.SecFinish` (or the 29 targets of section 1).
- The separate targets are `Certificate` (imports `Budgets` and the machine proofs) and `Solution`.
- To redo when DigitsCarry, Spec, Wire, CarryFacts or DenseRank change: rerun the command above. If a kernel
  "deep recursion" appears in a security file, see the hazard note in section 2.
