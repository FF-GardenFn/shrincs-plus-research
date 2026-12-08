Working notes from the build of the F5 hypertree verifier; kept for their technical detail.
# Hypertree verification: `ht_verify` on the dense images (`Machine/HtVerifyProof.lean`)

Paths: `CH` = `challenge`, `F` = the leader's
`submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = the overlay
`CH/f5/lean/ShrincsGolfCandidate`.

File: `O/F5_2871/Machine/HtVerifyProof.lean` (patched copy of
`F/Machine/HtVerifyProof.lean`). The scratch overlay applied the pins to the shared overlay, then added the working copy.

## State

- **Done and built**: `O/F5_2871/Machine/HtVerifyProof.lean` is in the shared overlay (sha256
  `39259ed9…ce986`) and builds from it, `BUILD_EXIT=0`. No `sorry`, `admit`, `axiom`, `#eval`, `run_cmd`,
  `native_decide` in the file; no local stub.
- The proof uses `wotsEvalDigest_spec` (`O/F5_2871/Machine/WotsEvalProof.lean`). With the proved decoder,
  `#print axioms htVerify_spec` gives `[propext, Classical.choice, Quot.sound]` in both the scratch and pinned overlays.

## What changed against `F/Machine/HtVerifyProof.lean`

The code of `ht_verify` (`VF_CODE_ht_verify`, verify words 968..1192) is the leader's word for word (checked: the
new `AutoLayout.lean` list is identical; LAYOUT.md section 4 patches no verify word in that range). So every block,
loop and the splice keep the leader's proofs. Changes:

1. Header paragraph (derivation, Apache 2.0, what changed); `import ShrincsGolfCandidate.F5d.DenseAt`.
2. The decoder call (layer word 65, `jal` to 0x14e4): `wotsEvalDigest_spec wotsEvalCode_VF s6 hro6 hdense6 ...`
   (was `codeAt_VF_wots_eval_digest`, no tables hypothesis). `hdense6` comes from `hdense` by `DenseAt.of_memEq`
   over `hashBufRange` (the digest hash write), exactly as the leader's `hro6`. The decoder's write range is the
   leader's `[(0x1500, 0x1600)]`; its last conjunct (the reject bound) is not used.
3. Costs, per layer (`hv_layer_spec`): steps `2290 + denseEvalSteps l + 26 * htVerifyChains l` (was
   `2500 + 26 * …`), cycles `5120 + denseEvalCycles l + (34 + ORACLE_QUERY_RISCV_CYCLES) * htVerifyChains l` (was
   `5800 + …`): the leader's constants minus its decoder bound (210 steps, 680 cycles) plus the new one. Inner fuel
   `2240 + denseEvalSteps l + …` (was 2450). One bound for both branches (a rejected word costs at most 37 / 46,
   below `denseEvalSteps l` / `denseEvalCycles l`).
4. `hvLayersSteps` per layer `2340 + denseEvalSteps l + 26 * chains` (was 2550 + …), `hvLayersCycles` per layer
   `5170 + denseEvalCycles l + 164 * chains` (was 5850 + …); `hvLayersBlocks` unchanged.
   `hvLayersSteps_4 : hvLayersSteps 4 0 = 74844` (was `≤ 58000`), `hvLayersCycles_4 : hvLayersCycles 4 0 = 338638`
   (was `≤ 360000`), `hvLayersBlocks_4 : = 1894` (unchanged).
5. `F5d.DenseAt` threaded: hypothesis of `hv_layer_spec`, `hv_layers_spec` (after `RodataAt s`), `htVerify_spec`;
   carried across a layer by `hvWork_denseAt` (ranges `hvWorkRange`, all below 0xfc6930) and across the prologue by
   `DenseAt.of_memEq` (stack frame [0xfffc40, 0xfffcb0), above 0xffeca8).
6. New public lemma `htVerify_denseAt` (below).

Retired DigitsCarry names (`htR`, `htQ1`, `htLHiC`, `htLimHiC`, `carryDigit`, `carryPrefix`, `htL_eq`,
`htP_le_14`): **no use in the leader's `HtVerifyProof.lean`** (scan of the file for each bare name; it uses `htP` once,
`hv_xmss_loop_spec`'s hypothesis `payload < 2 ^ htP l`, discharged by the kept `validC_payload_lt`). Nothing to
replace. `htLLo`, `htLHi` (leader's `Digits.lean`, unchanged) are still used in `sigWots_narr` and the WOTS loop.

## Exported statements

```lean
theorem htVerify_spec (pos : Nat) (hpos_lt : pos < BGS_POS) (pk : PublicKey)
    (claim : BitVec 256) (sig : Sig) (s : MachineState)
    (hpc : s.pc = VF_HV_BASE) (hsp : s.getReg .x2 = DATA_BASE)
    (hro : RodataAt s) (hdense : F5d.DenseAt s)
    (hpos : s.getMem ADDR_POS = BitVec.ofNat 64 pos) (hsig : SigInMem s sig)
    (hpk0 : s.getMem 0x20#64 = (unpackNode16 pk).1) (hpk8 : s.getMem 0x28#64 = (unpackNode16 pk).2)
    (hcl0 : s.getMem ADDR_CLAIM = claim.extractLsb' 0 64)
    (hcl8 : s.getMem (ADDR_CLAIM + 8#64) = claim.extractLsb' 64 64)
    (hcl16 : s.getMem (ADDR_CLAIM + 16#64) = claim.extractLsb' 128 64)
    (hcl24 : s.getMem (ADDR_CLAIM + 24#64) = claim.extractLsb' 192 64) :
    SimRun verifyImage s (htVerifyIdeal pos pk claim sig) 75000
      (fun t ok cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        RegsPreserved htVerifyClob s t ∧
        MemEqOutside htVerifyMemRanges s t ∧
        cost.steps ≤ 75000 ∧
        cost.cycles ≤ 365000 ∧
        cost.blocks ≤ 1894)

theorem htVerify_denseAt {s t : MachineState} (h : F5d.DenseAt s)
    (hm : MemEqOutside htVerifyMemRanges s t) : F5d.DenseAt t
```

Against the leader: one new hypothesis `hdense` (after `hro`), fuel and step bound 75000 (was 60000). Cycle bound
365000 and block bound 1894 are the leader's (still proved: the proof's own sum is 14 + 338638 + 14 = 338666 cycles;
74844 + 28 = 74872 steps). `htVerifyClob`, `htVerifyMemRanges` and the ideal side (`htVerifyIdeal`,
`evalWithAnswerFn_htVerifyIdeal`, `hashCalls_htVerifyIdeal`, `htVerifyIdeal_bounded`) are unchanged statements.

## Build record

| Overlay | Target | Result | Log |
|---|---|---|---|
| scratch (overlay with pins) | `Machine.HtVerifyProof` | `BUILD_EXIT=0`, 3,409 jobs; axioms of `htVerify_spec`: `…, sorryAx, Classical.choice, Quot.sound` (the `sorryAx` is the stub `denseEval_spec`) | `f-mhtv-20261206T055504.log` |
| **shared** (pins applied, `Base.lean` pinned) | `Machine.HtVerifyProof` | `BUILD_EXIT=0`, 3,409 jobs; same axioms line | `f-mhtv-20261206T055704.log` |
| scratch; Base and DenseAt pinned, verifier identical to its pin, with the proved `WotsEvalProof.lean` and `F5d/DenseEvalProof.lean` (no `sorry`) | `Machine.HtVerifyProof` | `BUILD_EXIT=0`, 3,410 jobs, `HtVerifyProof` 36 s; **`htVerify_spec` depends on axioms: [propext, Classical.choice, Quot.sound]** | `f-mhtv-20261206T071509.log` |
| shared (pins applied; the `WotsEvalProof.lean` pin contains the stub) | `Machine.HtVerifyProof` | `BUILD_EXIT=0`, 3,409 jobs; axioms show `sorryAx` from the pinned stub only | `f-mhtv-20261206T071731.log` |

| **shared**, pins for the proved decoder (`WotsEvalProof.lean` 097a9c25…813e and `F5d/DenseEvalProof.lean` efc7c1f6…d52e; verifier identical to its pin, 39259ed9…ce986) | `Machine.HtVerifyProof` | `BUILD_EXIT=0`, 3,410 jobs; **`htVerify_spec` depends on axioms: [propext, Classical.choice, Quot.sound]** | `f-mhtv-20261206T071856.log` |
