Working notes from the build of the Carry1 verifier refinement; kept for their technical detail.

# Carry1 machine package M4 (the verifier's flow): state and statements

Files (overlay `carry1/main/lean/ShrincsGolfCandidate/Bgs4/Machine/`): `VerCarry.lean`
(new), `VerTree.lean`, `VerHtLoop.lean`, `BgsVerify.lean`, `VerifyProof.lean` (patched copies of the 2,881
leader's). Built in the tree `m-verify` with `CARRY_OVERLAY=carry1/main/lean carry1/tools/vmbuild.sh m-verify
<module>`.

## Design point

The splice hook fires on node 171 (layer 3, auth level 0: after the layer-3 leaf hash, before any climb hash),
not on node 179: the ideal `verifyHtLoop` rejects `q >= 69 * 2^63` before `authClimbM`, so the machine must issue
no climb hash before the check (a node-179 hook issued 8 and made `verify_compressions` false). `flows.py`,
`Images.lean`, `AutoLayout.lean` regenerated (rsn179 words 0 and 38: `li t0, 171`, `li a0, 171`).

## VerCarry.lean: DONE (BUILD_EXIT=0, m-verify-20261206T022930.log)

- `rsn179Code` (40 words) = `AutoLayout.VR_CODE_rsn179` (rfl), `codeAt_rsn179`; `RSN_HOOK = 171`, `TOP_IDX = 179`.
- `rsn179_other_spec`: `a0 = idx ≠ 171`, `idx < N_NARR`, `NarrAt s idx nd` ⇒ `Steps 9 9`, returns with `nd` in
  `a4..a6`, memory unchanged, `RegsPreserved readSigNodeClob`.
- `rsn179_splice_spec`: `a0 = 171`, `DIGV = d0..d3` (`< T_l`, literal addresses `0x2ec0..0x2ed8`),
  `getByte 0x49b2 = sq < 64`, `NarrAt s 179 (ofNat 129 (g + 2^16 r))` (`g < 2^16`, `r < 2^42`), `NarrAt s 171 nd` ⇒
  `match topRecomp ⟨g, r, [d0, d1, d2, d3], sq⟩ with | none => Steps 29 44 to ver_fail, memory unchanged
  | some node => Steps 47 62, returns with nd in a4..a6, NarrAt t 179 node, memory changed only at narrW 179 0/8,
  RegsPreserved rsnSpliceClob`.
- Arithmetic: `rsnQ`, `topPiecesQ_four`, `rsn_carry`, `rsn_t1`, `rsn_cmp`, `rsn_word_lo0/lo1`, `rsn_hiBit(0)`.

## VerTree.lean: patched leader statements DONE (BUILD_EXIT=0, m-verify-20261206T023502.log)

- Literals: `verifyTopCode` words 1, 316, 317; `htVerTreeCode` word 78 (`jal rsn179`). `verifyTopCode_eq`,
  `htVerTreeCode_eq` rfl against the new `AutoLayout`.
- `vtAuth_iter` takes its sibling read as a hypothesis (`kR cR W Inv hInv hread`); `vtRead_other` discharges it for
  an ordinary node; `vtAuth_store` (31 steps), `vtAuth_loop` (67 / 199 per level, hypothesis "no read is node 171").
- `htVerTree_spec`: the leader's statement plus `hhook : ∀ i < height, ab + i ≠ RSN_HOOK` (true for layers 0..2);
  `htVerTreeMaxSteps/Cycles`: auth level 65 → 67 steps, 197 → 199 cycles.
- OPEN: the layer-3 statement with the hook (`htVerTreeTop_*`), addressed below.

## VerCarry.lean: `vdec_spec` DONE (BUILD_EXIT=0, m-verify-20261206T024853.log)

`vdec_spec l hl ans U s hpc hgp ha0 hsp_lo hsp_hi hsp_al hchk hunr`: from `VR_PC_vdec` with `gp = a0 = l`, returns
to `ra` (`sp`, `ra` restored) in at most `16 + 44 + U` steps and `16 + 62 + U` cycles; `RegsPreserved vdecClob`;
`MemEqOutside [(0x1300, 0x1318), (0x2ec0 + 8l, 0x2ec8 + 8l), (sp - 112, sp)]`; `decodePairC l ans = none` ⇒
`a0 = 0`; `= some (v, d)` ⇒ `a0 = 1`, `a1 = step1Idx l v`, `DIGV[l] = d`, `DIGITS` = `wotsNat v`.
HYPOTHESES (from M1’s `UnrankWots`/`TablesAndCtrs`): `hchk` = M1's `checkHwotsCarry_spec`
(+ `decodePairC_eq_some_iff`, `decodePairC_isSome_iff_ok`; its preconditions `HtRankParamsAt`, `HOUT = ans` hold on
any state agreeing with `s` outside the `ra` slot), `hunr` = M1's `wotsUnrank_spec_verify` (`WotsDpTableAt`,
`SpWotsUnrankOk`, rank fields; DIGITS in `wotsNat` form: one byte lemma). `#print axioms` of
`rsn179_other_spec`, `rsn179_splice_spec`, `vdec_spec`, `htVerTree_spec`, `storeChild_spec`: [propext,
Classical.choice, Quot.sound].

## Cycle budget (projection written before VerifyProof; the proved figures are in the VerifyProof section)

Leader `VERIFY_CYCLES_MAX = 480,536`. Deltas, each from a stated bound: `cinit` +63,042 (M1 `CINIT_CYCLES`, on top of
`bgs_build_dp`'s 11,103 the leader already counts); HT probes: per layer `49 + 130 + 3 + (16 + 62 + U_l)` with
`U = 4,985 / 4,192` (M1 `wotsUnrankMaxCycles`) = 5,245 / 4,452, i.e. 19,394 against the leader's 4 x 2,214 = 8,856:
+10,538; `ht_ver_tree` per read +2 (37 reads): +74; splice +53 (layer 3); `unpack_sig` + (M2 `US_CYCLES` - 37,931),
measured about +660. Projected bound about 554,900; margin to 574,800 about 19,900 (ESTIMATE until composed).

## VerTree.lean: layer 3 with the splice DONE (BUILD_EXIT=0, m-verify-20261206T030119.log)

- `htVerTree_head`: prologue + chains + leaf hash (the leader's phases A to C) as one `SimRun` ending at word 74,
  with the registers, the saved stack slots, `RegsPreserved` and the memory frame the later phases need.
- `htVerTreeTop_none (hrec : topRecomp ⟨g, r, [d0..d3], sq⟩ = none)`: `SimRun s (verifyLeafM 3 … >>= fun _ =>
  pure none)`, ends at `ver_fail`; bound head + 34 steps / + 49 cycles (no climb hash issued).
- `htVerTreeTop_some (hrec : … = some node) (hAlen : A.length = 9) (hA8 : A.getD 8 0 = node)
  (hAmem : ∀ i < 8, NarrAt s (171 + i) (A.getD i 0))`: `SimRun s (verifyLeafM 3 … >>= fun la => authClimbM 3 tree 0
  leaf A la)`, returns to `ra` with `HoutAt t root`, `RegsPreserved htVerTreeClob`, `MemEqOutside (htVerTreeMem sp ++
  [(0x4660, 0x4670)])`; bound head + 641 + 5 steps, head + 1844 + 5 cycles (= the leader's form at 67 / 199 per level
  plus 38 / 53 for the splice). At the call site `A = topSpliceAuth (htAuthOf p 3) node`.
- Common hypotheses of both: DIGV `d0..d3` at `0x2ec0..0x2ed8`, `getByte 0x49b2 = sq`, `NarrAt s 179 (ofNat 129
  (g + 2^16 r))`, `sp ≥ 0x6000`, and the leader's layer facts.
- `#print axioms htVerTreeTop_some / htVerTreeTop_none / htVerTree_head`: [propext, Classical.choice, Quot.sound]
  (log m-verify-20261206T030205.log; the print lines are not left in the file).

## VerHtLoop.lean: DONE (BUILD_EXIT=0, m-verify-20261206T034945.log)

Leader lines 1-240 and 262-669 kept (the retry stub words 340..349 and the leader's `resolveHWots` loop dropped);
imports only `VerTree` (no `TablesAndCtrs`: the invariant reads the fields it needs directly).
- Invariant: `HtLayerParamsAt` (HT_PARAMS +0, +8, +16, +72, +104 only: the fields `cinit` keeps; the counter radix is
  never a literal, it is `htMaxCtr l` through the hypothesis `hctrs`), `NarrExcept p` (NARR = `narrNodeOf p i` for
  `i ≠ 179`), `CtrsHtAt`; `HtInv`, `HtInvFrom p l`; frames `*.of_memEqOutside`, `HtInvFrom.resolve`.
- `CarryAt cin ds s`: `NarrAt s 179 (ofNat 129 (gate + 2^16 raw))`, `getByte 0x49b2 = sq`, `DIGV[j] = ds[j]`;
  frame lemmas `CarryAt.of_memEqOutside`, `.of_memEq`.
- `VdecContract sp VInv`: `vdec_spec`'s conclusion at `U = vdecU l` (`4985` for l < 2, else `4192`), for states with
  `HoutAt u ans` and `VInv u` (`VInv` closed under `MemEqOutside (verHtMem sp)`). Discharged in VerifyProof from
  `vdec_spec` + M1's `checkHwotsCarry_spec` / `wotsUnrank_spec_verify`.
- `htProbe_spec` (frame + `H_wots` + `vdec`: `53 + (60 + vdecU l)` steps, `182 + (78 + vdecU l)` cycles).
- `verHtLoop_spec p cin sp … hvdec hVInv hctrs hcg hcr hcs : ∀ rem l remPos cur ds s, 1 ≤ rem → l + rem = 4 →
  ds.length = l → (∀ j < l, ds[j] < htDigitRadix j) → remPos < 2^37 → pc = ver_ht_loop → sp, gp = l, tp = remPos →
  ChildAt s cur → HtInvFrom p l s → CarryAt cin ds s → VInv s → SimRun verifyImage s (verifyHtLoop p cin rem remPos
  cur ds) (htLoopMaxSteps rem l) (steps ≤ htLoopMaxSteps rem l ∧ cycles ≤ htLoopMaxCycles rem l ∧ none ⇒ pc =
  ver_fail | some r ⇒ pc = word 329, HoutAt t r, MemEqOutside (verHtMem sp) s t, sp kept)`.
- Bounds: `htLayerMaxSteps l = (53 + (60 + vdecU l)) + 11 + htVerTreeMaxSteps (htL l) (htHeight l) (htV l) + (38 at
  l = 3)`, cycles `(182 + (78 + vdecU l)) + 11 + htVerTreeMaxCycles … + (53 at l = 3)`; the layer-3 arithmetic is in
  two small lemmas `htTop_steps_le`, `htTop_cycles_le` (an `omega` inside the big proof timed out).
- `verHt_spec` (word 264 `li gp, 0` entry, then the loop; `CarryAt cin [] s`, `HtInv p s`, `VInv s`) and
  `htLoopMax_four : htLoopMaxSteps 4 0 = 74923 ∧ htLoopMaxCycles 4 0 = 327210` (by `decide`) added at the end.

## BgsVerify.lean: NO PATCH NEEDED (the leader's file builds against the patched VerTree: BUILD_EXIT=0,
m-verify-20261206T035259.log). It is not in the overlay.

## VerifyProof.lean: DONE (BUILD_EXIT=0, m-verify-20261206T041831.log)

Patched copy of the leader's. Structure (top to bottom): `initialState_verify_zeroGrp` (DP regions zero at start),
`vrCallCinit` (word 1 `0x2bc010ef`), the leader's `GcBits` gate lemmas restated (GcBits itself is not imported: its
`gcSplice` lemmas unfold the old `InGC`), `nodeLo0_top_or` / `nodeLo1_top_eq` / `nodeHiBit_top_eq`, `vgate_spec`
(NARR[179] `raw · 2^16` → `gateC16 + 2^16 · raw`), `verify_phase_pk` (InputsIntact now inside the `some` branch),
`VdecInv` (= `HtRankParamsAt ∧ WotsDpTableAt 0 ∧ WotsDpTableAt 1`), `vdec_chk` / `vdec_unr` (M1's callee specs in
`vdec_spec`'s form), `vdecContract_init : VdecContract SP_INIT VdecInv`, `PostInv p n sq s` (NarrSigAt of
`topFillSig p n`, HtLayerParamsAt, CtrsHtAt, `HIDIG[178] = sq`, VdecInv) with its frame, `verify_tail`
(BGS + `verHt_spec` + PK; ideal with `bgsNodesOf p` via `bgsNodesOf_topFillSig`), `verify_phase2_chk`,
`verify_phase2` (vgate), `verify_phase1` (ideal `verifyCore msg pk ⟨p, raw, sq⟩`), `verify_simRun_aux` (init_tables,
`cinit_spec_verify` with `bgsBuildDp_spec` as callee, `unpackSig_spec` with `CtrRadixAt` from `HtParamsKeepAt`,
pad check, case on `decodeSig`), entry, execSim, certificate theorems (`verify_cycles : VerificationCycles
C_LIMIT`). Counter range: `ctrsHt_lt` from `decodeSig_encodable` (`htWireRadix = htMaxCtr`), no machine check.
Bounds: TAIL 103,287 steps / 441,506 cycles; `VERIFY_STEPS_MAX = 200,549`, `VERIFY_CYCLES_MAX = 554,903`
(margin 19,897 under `C_LIMIT = 574,800`).

## M4: verifier refinement complete

All five verifier files build (last: `vmbuild.sh m-verify ShrincsGolfCandidate.Bgs4.Machine.VerifyProof`,
BUILD_EXIT=0, m-verify-20261206T041831.log, 2,746 jobs, no `sorry`). `#print axioms` (temporary
lines, removed; logs 041603, 041630, 041452, 041725, 041658, 041524) of `verify_output`, `verify_compressions`,
`verify_calls`, `verify_cycles`, `verify_compressionLimit`, `verify_termination`: `[propext, Classical.choice,
Quot.sound]` each. No open hypothesis: `vdec_spec`'s two callee hypotheses are discharged in VerifyProof from M1's
`checkHwotsCarry_spec` / `wotsUnrank_spec_verify`; `cinit` from M1's `cinit_spec_verify` (with `bgsBuildDp_spec`);
the unpack from M2's `unpackSig_spec`; the counter range from `decodeSig_encodable`.

If the counter radix changes: only `htRadix` in `Params.lean` moves; these files use
`htMaxCtr l` / `htWireRadix l` by name (hypothesis `hctrs`, M2's `CtrRadixAt`), never a literal. What would move is
M2's `US_STEPS` / `US_CYCLES` (unpack cost) and the constants `VERIFY_STEPS_MAX` / `VERIFY_CYCLES_MAX` built from
them in `verify_simRun_aux` (the `omega` steps name the numbers).
