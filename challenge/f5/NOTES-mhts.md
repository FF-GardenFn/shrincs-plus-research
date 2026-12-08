Working notes from the build of the F5 signer’s hypertree routines; kept for their technical detail.

# Hypertree signing with the dense decoder: `ht_sign`, counter search and tree construction

Paths: `CH` = `challenge`, `F` = the leader's
`submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = the overlay
`CH/f5/lean/ShrincsGolfCandidate`.

Files: `O/F5_2871/Machine/HtSignProof.lean`, `O/F5_2871/Machine/HtTreeSignProof.lean`
(patched copies of the leader's), `O/F5_2871/Machine/WotsLeafSignProof.lean` only if the leader's fails to build
(not expected: it uses none of the changed names, no table field, no decoder).
The test overlay `ov2` used the pins, both hypertree modules and `WotsEvalProof.lean`. The unused configuration `ov` contained a stand-in for the decoder.

## State

**Done.** Both patched files build in the pinned overlay with the proved
decoder (no stub anywhere below): `BUILD_EXIT=0`, `f-mhts-20261206T074721.log`.
`#print axioms htSign_spec`: `[propext, Classical.choice, Quot.sound]` (scratch copy of the same files plus one print
file, `f-mhts-20261206T073958.log`). `WotsLeafSignProof.lean` builds unchanged (not in the overlay).
Shared copies (sha256): HtSignProof `0926415cbd4f8582…`, HtTreeSignProof `29fb3983e932fc5f…`.

## What changed for these routines (and what did not)

- `SG_CODE_ht_sign` (sign words [1277, 1473)), `wots_leaf_sign` and the hash helpers are the leader's word for word
  (LAYOUT.md section 4 patches no word in them). The only code change they meet is behind the `jal` at ht_sign word
  79 (sign word 1356) into `wots_eval_digest` (0x1550), whose first word now jumps to `dense_eval` (0x2704).
- The ht_sign row fields read here: 0 (`htH`), 1 (`htN`), 11 (`htP`, now 15, 16, 15, 14: the target mask at ht_sign
  words 41..49 and the clear at words 121..123 take it with no code change), 12, 13, 15; WotsLeafSignProof reads 2, 3,
  14. None of the changed fields 4..9.
- Retired DigitsCarry names in the three files: only `htP_le_14`, at `F/Machine/HtTreeSignProof.lean:426` (and the
  `2 ^ 14` bound beside it, :428). `htR`, `htQ1`, `htLHiC`, `htLimHiC`, `carryDigit`, `carryPrefix`, `htL_eq` do not
  occur in any of the three (grep of the leader's files).

## HtTreeSignProof.lean (patched)

One proof, `carryClear_rv64`: `htP_le_14 l` -> `htP_le_16 l`, `2 ^ 14` -> `2 ^ 16`. Header paragraph added. Every
statement is the leader's.

## HtSignProof.lean (patched)

| Leader | Now |
|---|---|
| `ht_grind_spec` (`F:691`): hypotheses end `HBufWotsDigReady s ta claim → RodataAt s →`; SimRun bound `230 * rem`; `c.steps ≤ 230 * (res.1 - acc)`, `c.cycles ≤ 830 * (res.1 - acc)` | adds `F5d.DenseAt s →` after `RodataAt s`; bound `60 * rem + denseEvalSteps l`; `c.steps ≤ 60 * (res.1 - acc) + denseEvalSteps l`, `c.cycles ≤ 200 * (res.1 - acc) + denseEvalCycles l`; the rest (results, frame, match on the found counter, `WotsDigInMem`) the leader's |
| `hsLayerMaxSteps l = wotsLeafSteps l + 230 * htCtrCap l + htTreeSteps l + 100` (`F:948`) | `wotsLeafSteps l + 60 * htCtrCap l + denseEvalSteps l + htTreeSteps l + 100` |
| `hsLayerMaxCycles l = wotsLeafCycles l + 830 * htCtrCap l + htTreeCycles l + 100` (`F:951`) | `wotsLeafCycles l + 200 * htCtrCap l + denseEvalCycles l + htTreeCycles l + 100` |
| `ht_layer_spec` (`F:954`) | adds `(hdense : F5d.DenseAt s)` after `hro`; conclusion the leader's |
| `htSign_spec` (`F:1583`) | adds `(hdense : F5d.DenseAt s)` after `hro`; conclusion the leader's, word for word (bounds `HT_SIGN_MAX_STEPS = 8,500,000,000`, `HT_SIGN_MAX_CYCLES = 28,000,000,000` kept) |
| (new) | `htSignMemRanges_dense : ∀ rng ∈ htSignMemRanges, rng.2 ≤ 0xfc6930 ∨ 0xffeca8 ≤ rng.1` (public), so the caller gets `F5d.DenseAt t` by `hdense.of_memEq hmem htSignMemRanges_dense`; private `hsLayerMemRanges_dense` |

Per trial: the leader's overhead around the decoder call is 20 steps and 150 cycles (9 + ecall + 3 + jal + branch +
2 + 2 words; 130 cycles the hash). A rejected trial: the decoder takes at most `denseRejectSteps = 37` steps and
`denseRejectCycles = 46` cycles, so at most 56 steps / 194 cycles with the cap-exhausted exit: charged 60 / 200. The
winning trial: 15 + `st`, 144 + `cyc` with `st ≤ denseEvalSteps l`, `cyc ≤ denseEvalCycles l`: inside one trial's
charge plus `denseEvalSteps l` / `denseEvalCycles l`, added once per layer (also when no counter is found: an over-
charge by one decode, kept for a simpler statement).

Sums (Python over the definitions; `decide` checks them against the caps in `ht_layers_steps_le`/`_cycles_le`):

| | leader | now |
|---|---|---|
| per layer steps | 1,954,679,890 / 3,886,495,130 / 1,221,922,866 / 492,284,410 | 528,620,078 / 1,034,372,396 / 330,637,804 / 135,774,428 |
| per layer cycles | 7,107,269,360 / 14,085,906,500 / 4,446,225,920 / 1,800,222,740 | 1,822,449,886 / 3,516,264,424 / 1,143,216,076 / 479,022,856 |
| four layers + 200, steps | 7,555,382,496 (cap 8,500,000,000) | 2,029,404,906 (same cap) |
| four layers + 200, cycles | 27,439,624,720 (cap 28,000,000,000) | 6,960,953,442 (same cap) |

`Σ htCtrCap = 32,505,856`. The caps `HT_SIGN_MAX_*` are kept so `SignProof` needs no change in its sums;
the certificate needs only the signer below 2^36.

## Decoder interface (`WotsEvalProof.lean`)

`wotsEvalDigest_spec wotsEvalCode_SG s hro hdense hpc l true target htgt ans ha0 ha1 ha2 hm0 hm1 hm2 hm3`, destructured
`⟨st, cyc, t, st ≤ denseEvalSteps l, cyc ≤ denseEvalCycles l, Steps, pc, a0, a1, digits, regs, MemEqOutside
[(0x1500, 0x1600)], acc = false → st ≤ denseRejectSteps ∧ cyc ≤ denseRejectCycles⟩` (`CH/f5/NOTES-mdec.md`).
`denseEvalSteps` = 3548, 3986, 4538, 5858; `denseEvalCycles` = 3566, 4004, 4556, 5876; reject 37 / 46.

## Build record

| Overlay | Target | Result | Log |
|---|---|---|---|
| scratch `ov2` (pinned overlay with a decoder stub) | HtTreeSignProof, HtSignProof | `BUILD_EXIT=0` (the only `sorry` warning: `WotsEvalProof.lean:160`) | `f-mhts-20261206T055607.log` |
| scratch `ov3` (all pins, decoder proved) + `F5d/FmhtsAxioms.lean` (print file, scratch only) | WotsLeafSignProof, HtTreeSignProof, HtSignProof, F5d.FmhtsAxioms | `BUILD_EXIT=0`, 3,416 jobs; `htSign_spec`, `evalWithAnswerFn_htSignIdeal`, `htSignIdeal_bounded`, `ht_tree_spec`: `[propext, Classical.choice, Quot.sound]`; `htSignMemRanges_dense`: `[propext]` | `f-mhts-20261206T073958.log` |
| **shared overlay with pins** | WotsLeafSignProof, HtTreeSignProof, HtSignProof | **`BUILD_EXIT=0`**, 3,415 jobs; no `sorry`; one linter warning in the leader's own `hsLayerMemRanges_disj_base` (`HtSignProof.lean:1590`, "this tactic is never executed"; that proof is the leader's text, unchanged) | `f-mhts-20261206T074721.log` |

## Reproduction

The two files are pinned. The target depends on `WotsEvalProof`, `Base`, `DenseAt` and their transitive inputs. Build command from `CH/f5`:
`tools/vmbuild.sh f-mhts ShrincsGolfCandidate.F5_2871.Machine.HtSignProof`.

