Working notes from the build of the F5 completeness and budget proofs; kept for their technical detail.

# Completeness and Budgets at 2,870 bytes

Design: `SPEC.md` §6 item 1; the study
`../radical/d4-f5dense.md` §1 ("Completeness inequality", "Signing-moment inequality") and §4 package 4a. Paths:
`F` = the leader's `submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = our
overlay `lean/ShrincsGolfCandidate/F5_2871`.

## State

| File | State |
|---|---|
| `O/Completeness.lean` | **not in the overlay**: the leader's file builds unchanged against the overlay (`BUILD_EXIT=0`) |
| `O/Budgets.lean` | written: one literal in one proof, comments, two `#print axioms` lines; builds (`BUILD_EXIT=0`) |

Both builds use the overlay with `DigitsCarry`, `Spec`, `Wire`, `CarryFacts`,
`DenseRank`, `DenseGate` and `DenseFiber`, with no `sorry` in any of them:
`f5_completeness` and `f5_compressionBudgets` depend on `propext, Classical.choice, Quot.sound` only. Their
statements are the leader's, character for character (Completeness is the leader's file; the Budgets diff is
listed below).

## What changed

### `Completeness.lean`: nothing

Every use of a changed name, read in `F/Completeness.lean`:

| Line | Use | Why it still holds |
|---|---|---|
| `:536-538` | `Target (some l) = Fin (2 ^ htP l)` | `htP` is now 15, 16, 15, 14; the type widens with it, no text changes |
| `:568` | `wotsSearch … (t : Fin (2 ^ htP l))` | same |
| `:581-583` | `wotsFor` builds the target `⟨carryTarget l (xmssNodeMF …), carryTarget_lt l _⟩` | `carryTarget_lt` keeps its statement (`O/DigitsCarry.lean:133`) |
| `:521-526` | `htTarget_layer_eq` unfolds `htTargetF` | `htTargetF` is the leader's text (`O/Spec.lean:456`) |
| `:665` | `acceptCountLow (some l) = layerCount l * (8 * QUINT_PAIR_NZ)` | `layerCount`, `QUINT_PAIR_NZ` are in the leader's `Digits.lean`, untouched |
| `:680` | `card_wotsAcceptAns_ge l t.val t.isLt` | same statement (`O/DigitsCarry.lean:439`) |
| `:698-701` | `(2^256 - acceptCountLow k) * 10^9 ≤ (10^9 - minAccept k) * 2^256` by `decide` | no input moved |
| `:854-860` | `findWotsCtr_eq`, `rfl` between `findWotsCtrF … (htTargetF …)` and `(wotsFor …).ctr h` | `findWotsCtrF` is the leader's text (`O/Spec.lean:476`) |

No literal moves: `minAccept` stays `[10355; 22114, 12757, 22152, 45459]`, `failExponent` stays
`[501; 267, 308, 167, 137]`, the counter caps (`htCtrCap`, `FTS_MAX_CTR`) are the leader's.

### `Budgets.lean`: one proof literal

| Where (`O/Budgets.lean`) | Old | New |
|---|---|---|
| `verify_comps_le_limit`, `:67` (leader `:61`) | `change 5024 * n ≤ 4121 * 2871` | `change 5024 * n ≤ 4121 * 2870` |
| header `:4-21` | `S = 2,871 B`, `4121 * 2871`, `574,200 = 2871 * 200` | derivation line added; `S = 2,870 B`, `4121 * 2870`, `574,000 = 2870 * 200` |
| comments `:42, :44, :51, :54, :59, :77` | 2,871 and 574,200 | 2,870 and 574,000 |
| end `:547-548` | (none) | `#print axioms` of `f5_completeness` and `f5_compressionBudgets` (the overlay's other files carry such lines too; remove before a release if the submission rules want none) |

Statements: every statement is the leader's. `VERIFY_MAX_CYCLES` is still `SIG_BYTES * VERIFICATION_CYCLES_PER_BYTE`
(its value follows `SIG_BYTES`: 574,200 to 574,000, without a text change). `VERIFY_MAX_COMPS` stays `2354`:
`⌊4121 * 2870 / 5024⌋ = ⌊11,827,270 / 5,024⌋ = 2,354` (`5024 * 2354 = 11,826,496 ≤ 11,827,270`; `2,355` would not
fit). `f5_completeness` (re-export), `f5_compressionBudgets`, `fixed_point_bound`, `totalMoment_bound` unchanged.

Literals that moved, all files of this package: `2871 → 2870` once in a proof (above). `574200 → 574000` only in
comments (the definition follows `SIG_BYTES`). No width literal appears in either file.

## Which fact comes from which lemma

- Lower bound on accepting 256-bit answers, per layer and per target (`card_accepts_ge`, `F/Completeness.lean:672`):
  `card_wotsAcceptAns_ge` (`O/DigitsCarry.lean:439`, the leader's proof text) ← `card_wotsAcceptC_eq_layerCount`
  (`O/DigitsCarry.lean:277`) ← `F5d.card_denseAccept_eq_layerCount` (`F5d/DenseFiber.lean`; exactly `C` accepted
  pairs for every label `t < T`, namely `X = 1 + t + T r`), and the fiber sizes `card_merkleWords_fiber` (the
  leader's proof, via `validC_hi_lt` ← `F5d.flat_lt_of_valid` ← `F5d.dense_gate`) and `card_loNodeM_eq` (leader).
  `DenseFiber`'s own `card_denseAcceptAns_ge` states the same bound and is not used on this path.
- Target in range (`wotsFor`): `carryTarget_lt` (`O/DigitsCarry.lean:133`).
- The FTS (message) search: `card_hmsgAccept` (`F/BgsCode.lean`), untouched.
- The upper bound `card_wotsAcceptAns_le` is used by no file of the leader's tree outside `DigitsCarry.lean`
  (grep of `submission/`).

## The study's two claims, checked against the source

**(a) Completeness consumes only the lower bound of the accepting-answer count and one target per position.
CONFIRMED.** `card_accepts_ge` (`F/Completeness.lean:672-680`) is the only place a WOTS count enters, and it uses
`card_wotsAcceptAns_ge` only. From it `badProbability_le` (`:689`) bounds the rejection probability of one uniform
answer for a fixed `t : Target k`; `search_tail` (`:738`) applies it to `s.target` of one `Search`. The target of
the search at a position is a single value fixed by the non-grind table: `wotsFor h sk l t` (`:579-583`) builds it
from `carryTarget l (xmssNodeMF h …)`, and `wotsFor_merge` (`:621-628`) shows it depends only on the `nonGrind`
table `f`, while the trials are drawn from `g` (`conditional_failure`, `:786-848`). `fixed_search_union` (`:777`)
takes a union over the positions `Fin (layerPositions l)` only (`2^37, 2^27, 2^17, 2^8`), not over labels. Since the
lower bound holds for every `t < 2 ^ htP l`, the wider label changes nothing.

**(b) The signing moment certificate's inputs do not involve the label width. CONFIRMED.** `fixed_point_bound`
(`F/Budgets.lean:149`) reads `stepBase`, `badRate k` (from `minAccept`) and `momentExtra`; `scan_moment` (`:163`)
uses `badProbability_le k t` for an arbitrary `t`, again the lower bound only; `totalMoment_bound` (`:415`) reads
`momentExtra` and `detMoment_bound` (`SIGN_DET_COMPS = 3,403,900`, `BUDGET_SIGN = 3,744,996`); `step_rpow_le` reads
`BUDGET_SIGN`. `signCompBoundF` (`O/Spec.lean:1341`) is the leader's text: `SIGN_DET_COMPS` plus the search
steps; no decoder operation is a hash. `htP`, `denseP`, `denseT` occur nowhere in `Budgets.lean`. What the machine
proof must still show is `F5CompressionBounds` (the sign image's compressions `≤ signCompBoundF`), an input of
`f5_compressionBudgets`, not part of this package.

Independent re-check (Python, exact integers): for each layer `⌊10^9 · 8qC / 2^256⌋` equals `minAccept`
(22114, 12757, 22152, 45459; FTS 10355); `trials · p₀ / ln 2` is 267.63, 308.78, 167.56, 137.54 (FTS 501.27) against
`failExponent`; the five fixed-point inequalities hold; `2^14 · 1.4570 · ∏(1 + extra) = 62,105.126… < 65,536`; for
every label the new exact count `8 (qC + 2^(125-P) − [t = T-1])` lies in `[8qC, 8(q+1)C]`.

## Build record

Build command: `tools/vmbuild.sh f-compl …` from `f5/`.

| Overlay | Target | Result |
|---|---|---|
| real | `Completeness` | `BUILD_EXIT=1`, `f-compl-20261206T042556.log`: stopped in `DigitsCarry` (`F5d.unrank_lt`, `unrank_sum`, `rankOf_unrank` not yet in `DenseRank`) |
| real | `Completeness` | `BUILD_EXIT=1`, `f-compl-20261206T042644.log`: stopped in `F5d/DenseRank.lean:786:49` (`omega`) |
| **scratch** (outside the repository: the real overlay with `F5d/DenseRank.lean` cut to its definitions plus the five SPEC §3 statements proved by `sorry`) | `Budgets` | `BUILD_EXIT=0`, `f-compl-20261206T042856.log`, 3,490 jobs: `Wire` and `CarryFacts`, the unchanged base `Completeness`, and `Budgets` all compile. Not the real build: every `sorryAx` there comes from the scratch file. The same run shows `card_wotsAcceptAns_ge` free of `sorryAx` (it rests on `DenseFiber`, not on `DenseRank`) |
| real | `Completeness` | `BUILD_EXIT=0`, `f-compl-20261206T043058.log`, 3,489 jobs; no `sorryAx` in the output; the five rank theorems on `propext, Classical.choice, Quot.sound` |
| real | `Budgets` | `BUILD_EXIT=0`, `f-compl-20261206T043155.log`, 3,490 jobs |
| real | `Completeness` and `Budgets` | `BUILD_EXIT=0`, `f-compl-20261206T043217.log`, 3,490 jobs; `Budgets.lean:547` `f5_completeness` and `:548` `f5_compressionBudgets` depend on axioms `[propext, Classical.choice, Quot.sound]` |

The last row is the build of record.

## References in Certificate.lean (outside this build)

`F/Certificate.lean`, by grep:

| Line | Text | Effect |
|---|---|---|
| `:9, :11` | `S = 2,871 B`, `C = 574,200`, `Certificate Images.submission 574200` | comments; to 2,870 and 574,000 |
| `:56` | `theorem f5_verificationCycles : submission.VerificationCycles 574200` | must become `574000` (and the machine's `verify_cycles` must prove `≤ 574000`) |
| `:64` | `verify_cycles_lt_limit le_rfl f5_verificationCycles h inp` | `le_rfl : C ≤ VERIFY_MAX_CYCLES` needs `C = 574000` once `SIG_BYTES = 2870`: fails while `:56` says 574200 |
| `:66` | `theorem certificate : ShrincsGolf.Certificate submission 574200` | to `574000` |
| `:71` | `verification_cycle_limit f5Layout f5Images le_rfl` | same `le_rfl` on `VERIFY_MAX_CYCLES`; fine once `:66` says 574000 |
| `:72-73` | `verification_compression_limit_of_bound (… (verify_compressions …).trans (by decide))` | unchanged: `VERIFY_COMPS = 2349 ≤ VERIFY_MAX_COMPS = 2354` |
| `:36-37, :68-69` | `F5CompressionBounds`, `f5_completeness`, `f5_compressionBudgets` | same names and statements |

No name defined in `Completeness` or `Budgets` was renamed or restated.

## What is left

The completeness and budget proofs use the following definitions and lemmas from `DigitsCarry`, `Spec`, `Wire`,
`CarryFacts` and `DenseRank`: `htP`, `carryTarget`, `carryTarget_lt`,
`card_wotsAcceptAns_ge`, `wotsAcceptAns`, `htTargetF`, `findWotsCtrF`, `signCompBoundF`, `SIG_BYTES`,
`SIGN_DET_COMPS`, `KEYGEN_COMPS`, `f5Sub`. Downstream, `Certificate.lean` needs `574200 → 574000` at `:56` and `:66`
(table above): `Certificate` uses the machine theorem `verify_cycles`.
