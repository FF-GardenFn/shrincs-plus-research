Working notes from the build of the Carry1 signer refinement; kept for their technical detail.

# Machine package M3 (the signer's flow): state per file

Build tree: `m-sign`. Base: the accepted 2,881 leader's `Bgs4/Machine/` files, patched in the overlay
`carry1/main/lean/ShrincsGolfCandidate/Bgs4/Machine/` (each patched file's header says it is derived from the leader,
Apache License 2.0).

**Everything below builds with no hypothesis left**: `vmbuild.sh m-sign ShrincsGolfCandidate.Bgs4.Machine.SignProof`
-> `BUILD_EXIT=0 LOG=m-sign-20261206T032322.log` (2,773 jobs; it compiles M1's `UnrankWots`,
`TablesAndCtrs`, `Base` and M2's `SigMem`, `SigCodec`, `SigPack`, `SignFinal`, `SignPackGen` as they stand in the
overlay). `#print axioms SignProof.sign_output`: `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`axiom` in the overlay.

## Top-level statements (`SignProof.lean`)

```lean
theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output = evalWithAnswerFn h (PublicScheme.publicProgram .sign input)
theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions = compBlocks h (PublicScheme.publicProgram .sign input)
theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤ Security.FiniteTable.calls h (submission.run .sign input)
theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT
theorem sign_cycles_le' : SIGN_CYCLES TTAB_CYCLES HT_CYCLES_G HT_FAIL_CYCLES_G FINAL_CYCLES ≤ 35234330000   -- < 2^36
```
Leader: `SIGN_CYCLES = 68,367,254,706`. Constants: `HT_STEPS_G = 455,521,684`, `HT_CYCLES_G = 1,675,900,772`
(`GcHtIface.ht_steps_eq`, `ht_cycles_eq`; leader 2,345,494,331 / 3,884,780,363).

## Files

| File | State |
|---|---|
| `SignTargets.lean` (new) | `nodeSplit_spec` (26 words, ≤ 671 steps / 689 cycles), `htsel_spec` (17 / 17), `tsetup_spec` + `tsetupTail`, `sdec_spec` (miss ≤ 57 / 75, hit ≤ 62 + 4,985 / 80 + 4,985), `TgAt`, `TgtAt`, `HtKeepAt`, `GrpSpecs` and its instance `grpSpecs` (from M1: `divmod128_64_spec`, `checkHwotsCarry_spec`, `wotsUnrank_spec_sign`, `HtRankParamsAt`, `WotsDpTableAt`), `SimRun.bind_var` |
| `GcTable.lean`, `GcTableCore.lean`, `GcTableProof.lean` | `ttab` is now called from `tsetup` (sign word 1786, pc `0x2be8`, `tsCallWord`) with `sp = TT_SP = SEL_BASE - 16`, returning to `0x2bec`; GcTableCore is the leader's proof with the constants substituted; `TtParamsAt` (three `HT_PARAMS[3]` fields) replaces `HtParamsTableAt` |
| `SignStart.lean` | word 1 `jal cinit`: `CinitSpec` and its discharge `cinitSpec` (M1's `TablesAndCtrs.cinit_spec_sign` with the leader's `bgsBuildDp_spec`); `SignStatic G` (+ `grp : G.Tab s`, `ht : HtKeepAt s`); `StaticFree` excludes `TG` and `[0x40000, 0x60000)`; `StaticFreeT` (without `TG`) for `tsetup`; `TgAt.of_memEqOutside`; `start2_spec` carries `TgAt` |
| `SignHt.lean` | word 227 `jal htsel`, 278 `jal sdec`, 290 `nop`; `hwTrial`, `hwSearch` (budget `SEARCH_STEPS f = 73 f + 4990`, `SEARCH_CYCLES f = 220 f + 4990`), `hwOk` (17 / 17), `htLayerG`, `htLoopG`, `ht_specG` against `signHtLoopEG skSeed tbl (layerTgt tbl pos)`; footprints `hwMem`/`htMem` include `sdec`'s 112-byte stack use, `htMemE` adds `TGT` |
| `GcHtIface.lean`, `SignTrial.lean`, `SignLoop.lean` | `HtSpecHyp G` with `TgAt`; `KeepRegion` includes `TG`; `LoopInv` carries `TgAt` |
| `SignBgs.lean` | unchanged (the leader's file builds as is) |
| `SignProofG.lean` | `tsetup` in the budget (`TSETUP_STEPS`/`TSETUP_CYCLES`); `topStripSig`; `FinalGen` in M2's shape (`∃ t k c, Steps … k c t ∧ k ≤ FK ∧ c ≤ FC ∧ …`, `HtKeepAt s`, counters `ctrs.getD l 0 % htWireRadix l` = the full counter) |
| `SignProof.lean` | `finalGen`, `encHyp` from M2 (`final_halts`, `final_spec`, `Steps.det`, `encodable_of_signTryLoopMemo`); `signSpecs` hypothesis-free; the four theorems above |

## Hypotheses still open

None. The signer refinement discharges `DivmodSpec`, `CheckSpec`, `UnrankSpec`, `CinitSpec`, `FinalGen` and `EncHyp`
using M1 and M2 in `SignTargets.grpSpecs`, `SignStart.cinitSpec`,
`SignProof.finalGen` and `SignProof.encHyp`. These four declarations depend on those interface statements.

## Exported facts

- `SignTargets.TgAt s tbl`: `TG[j]` (`0x2e00 + 40 j`) holds `nodeDigit l (merkleNodeOf (tbl 8 j))`, `l < 4`.
- `SignTargets.nodeSplit_spec`: out[l] = `nodeDigit l x` (`l < 4`), out[4] = `topSq x` (`topSq_eq_nodeDigit_four` on
  `x < 69 · 2^121`); M2 has its own exact-cost version in `SigCodec`.
- `SignStart.SignStatic G` now has eight fields (`grp` last); `HtKeepAt` is definitionally M1's `HtParamsKeepAt`.
