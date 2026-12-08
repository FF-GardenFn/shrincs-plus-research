Working notes from the build of the F5 dense decoder routine; kept for their technical detail.

# Proof of `dense_eval` (`Machine/WotsEvalProof.lean`)

Paths: `CH` = `challenge`, `F` = the leader's
`submission/ShrincsGolfCandidate/F5_2871` (read only), `O` = the overlay
`CH/f5/lean/ShrincsGolfCandidate`.

Files: `O/F5_2871/Machine/WotsEvalProof.lean` (patched copy of
`F/Machine/WotsEvalProof.lean`), `O/F5d/DenseEvalProof.lean` (loop lemmas).

## State

- DONE: no stub left. `Machine/WotsEvalProof.lean` (248 lines) imports `F5d/DenseEvalProof.lean`
  (2,485 lines) and proves `denseEval_spec` and `wotsEvalDigest_spec` with the unchanged statements below.
  Both targets built in the shared overlay: `BUILD_EXIT=0`,
  `f-mdec-20261206T071334.log`; `#print axioms wotsEvalDigest_spec`: `[propext,
  Classical.choice, Quot.sound]`; `#print axioms F5d.DenseEval.dn_main`: the same. No `sorry`, `admit`,
  `axiom`, `#eval`, `run_cmd`, `native_decide`, `macro`, `elab`, `syntax` in either file (grep).
- Built source sha256: `WotsEvalProof.lean` 097a9c257fc524e4560c914e6387f141de4977a0fa611e036d7678fa4978813e;
  `DenseEvalProof.lean` efc7c1f630b547a76967dd61f64389f1706e41387a78f0f2891f134aefd7d52e.
- Costs proved (exact block counts; `k = denseSearchDepth l`): accepted word `st + 1 ≤ 674 + 12 k + 12 (L - 2) +
  6 s` steps and `cyc + 1 ≤ 692 + …` cycles (3,548 / 3,986 / 4,538 / 5,858 and 3,566 / 4,004 / 4,556 / 5,876),
  rejected word `≤ 37` steps and `≤ 46` cycles, entry jump included, as LAYOUT.md section 5 says.

## File layout (`F5d/DenseEvalProof.lean`, namespace `ShrincsGolfCandidate.F5d.DenseEval`)

- Blocks: `dnBlk i n = (CODE_dense_eval.drop i).take n`; one `shrincs_block dnSymXX` per basic block (word
  ranges in the file); `dnCode` gives the `CodeAt` of a block. Branch blocks: `E_eval_ite` then `pc_branch`
  (the condition read as a proposition). Register values are stated over `BitVec.ofNat`; memory reads either
  exact (`getMem (ofNat row + K#64)`, row fields by `rowField`) or by value of the address (`getMem_of_toNat`).
- Loops: `dn_bs_loop` (binary search; invariant: every prefix below `lo` at most `r`, `r < H[hi]`; cost `12 j + 1`
  when `hi - lo < 2^j`), `dn_div_round`/`dn_div_loop` (64-round restoring division; invariant
  `Q = A·2^(e+1) + L`, registers `L·2^(63-e) + A/Dv` and `A % Dv`), `dn_probe_loop` (one digit; `digit_probe`,
  bracket `psum d ≤ r0 < psum (d+1)`), `dn_pos_loop` (a half's positions; `halfUnrank_step`, `halfUnrank_one`),
  `dn_half` (entry and positions).
- Main: `dn_mid` (67 → return: split, `n(b, s-u)`, division, both halves via `jal t3`/`jalr zero, 0(t3)`),
  `dn_back` (33 → `dn_mid`: rank words, search, bracket via `split_bracket`/`splitBefore_lo`/`splitBefore_eq_splitPrefix`,
  `unrankList_of_bracket`), `dn_main` (0 → everything; validity `1 ≤ X ≤ T·C` read as `Y < T·C` with
  `Y = (X + 2^128 - 1) % 2^128`).

## Kernel behavior on the decoder proofs

1. `simp only [E.eval, ...]` on a goal holding the `ite` of a branch block leaves the `Decidable` instance on the
   unreduced condition (dsimp does not visit instance arguments): `split_ifs`, `rw [if_pos]` then fail with "not
   type-correct". Cure: `simp only [blk.res]`, then `rw [E_eval_ite]` (a `rfl` lemma that builds the `ite` with
   its own instance), then a lemma on `if c = true then … else …` (`pc_branch`).
2. Kernel "deep recursion" came from `omega` on goals with `BitVec.toNat_shiftLeft` of `BitVec.ofNat 64 ↑l` and
   from `omega` on wrap-around sums with constants near `2^64` (`x + 0xff…f8`). Cures: rewrite to `BitVec.ofNat`
   of a sum first (`bv_ofNat_shl`, `bv_ofNat_add`, `bv_add_neg_one`, `bv_ofNat_add_neg8/16` proved with
   `-BitVec.ofNat 64 8 = 0xff…f8 := rfl`), then `omega` on plain naturals. Such a build also ran 11 minutes.
3. `RegsPreserved.trans` nested twice needs the middle list explicit (`(c := …)`), else `decide` meets a
   metavariable. `rp_then`, `rp_setPC` keep chains short.
4. A lemma that does not use `hcode` must sit outside a `variable (hcode) include hcode` section.

## Exported statements

```lean
-- unchanged text
def WotsDigInMem (s : MachineState) (l : Fin 4) (lo hi : Word) : Prop :=
  ∀ c : Fin (htL l),
    s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) = BitVec.ofNat 64 (extractDigitC l lo hi c)
def wotsEvalClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

-- new: the code hypothesis (replaces `CodeAt image base CODE_wots_eval_digest`)
def WotsEvalCode (image : Image) (base : Word) : Prop :=
  ∃ dbase : Word, CodeAt image dbase CODE_dense_eval ∧
    ∀ s : MachineState, s.pc = base → Steps image s 1 1 (s.setPC dbase)
theorem wotsEvalCode_SG : WotsEvalCode signImage SG_PC_wots_eval_digest     -- 0x1550
theorem wotsEvalCode_VF : WotsEvalCode verifyImage VF_PC_wots_eval_digest   -- 0x14e4

-- new: costs
def denseSearchDepth : Fin 4 → Nat                        -- 9, 9, 9, 10
def denseEvalCycles (l : Fin 4) : Nat := 692 + 12 * denseSearchDepth l + 12 * (htL l - 2) + 6 * htTargetSum l
def denseEvalSteps  (l : Fin 4) : Nat := 674 + 12 * denseSearchDepth l + 12 * (htL l - 2) + 6 * htTargetSum l
def denseRejectCycles : Nat := 46
def denseRejectSteps : Nat := 37
theorem denseEvalCycles_values : denseEvalCycles 0 = 3566 ∧ denseEvalCycles 1 = 4004 ∧ denseEvalCycles 2 = 4556 ∧ denseEvalCycles 3 = 5876
theorem denseEvalSteps_values  : denseEvalSteps 0 = 3548 ∧ denseEvalSteps 1 = 3986 ∧ denseEvalSteps 2 = 4538 ∧ denseEvalSteps 3 = 5858
theorem denseEvalCycles_le (l) : denseEvalCycles l ≤ 5876
theorem denseEvalSteps_le (l) : denseEvalSteps l ≤ 5858
theorem denseReject_le (l) : denseRejectSteps ≤ denseEvalSteps l ∧ denseRejectCycles ≤ denseEvalCycles l

-- restated leader theorem (old: `(hcode : CodeAt image base CODE_wots_eval_digest)`, no `hdense`,
-- `st ≤ 210 ∧ cyc ≤ 680`, no last conjunct)
theorem wotsEvalDigest_spec {image : Image} {base : Word}
    (hcode : WotsEvalCode image base) (s : MachineState)
    (hro : RodataAt s) (hdense : F5d.DenseAt s) (hpc : s.pc = base) (l : Fin 4)
    (checkTarget : Bool) (target : Nat) (htgt : target < 2 ^ 64) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    let w := merkleWords ans
    let acc := if checkTarget then wotsAcceptC l w.1 w.2 target else wotsValidC l w.1 w.2
    ∃ st cyc t,
      st ≤ denseEvalSteps l ∧ cyc ≤ denseEvalCycles l ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
      t.getReg .x11 = (if acc then BitVec.ofNat 64 (payloadC l w.1 w.2) else 0#64) ∧
      (acc = true → WotsDigInMem t l w.1 w.2) ∧
      RegsPreserved wotsEvalClob s t ∧
      MemEqOutside [(0x1500, 0x1600)] s t ∧
      (acc = false → st ≤ denseRejectSteps ∧ cyc ≤ denseRejectCycles)
```

For a caller: replace `codeAt_SG_wots_eval_digest` by `wotsEvalCode_SG` (`codeAt_VF_…` by `wotsEvalCode_VF`),
insert the `DenseAt` argument after `RodataAt`, and add one name at the end of the destructuring pattern.
`DenseAt` after the call: `hdense.of_memEq hmemW (by simp; decide)`-style, the range `(0x1500, 0x1600)` lies below
`0xfc6930`.

`denseEval_spec` (the routine entered at `dbase`) has the same hypotheses with `CodeAt image dbase CODE_dense_eval`
and conclusions with `st + 1 ≤ …`, `cyc + 1 ≤ …` (the entry jump is the `+ 1`).

## Costs (counted on the code, LAYOUT.md section 5)

| Part | words | cycles (max) |
|---|---|---|
| entry `jal zero` | 1 | 1 |
| merkleWords, X - 1, layer row (words 0 to 21; three `remu`) | 22 | 31 |
| range check (22 to 25) | ≤ 4 | 4 |
| label, signer compare (26 to 32) | ≤ 7 | 7 |
| rank shift, search set-up (33 to 43) | 11 | 11 |
| binary search: per probe (44 to 57) and exit | ≤ 12 k + 1 | `k = denseSearchDepth l` |
| subtract `H[k-1]` (58 to 66) | ≤ 9 | 9 |
| split, `n(b, s-u)` (67 to 81; one `mul`) | 15 | 18 |
| division (82 to 90), 64 rounds | ≤ 9 each | 576 |
| before the left half (91 to 97) | 7 | 7 |
| a half of length `n`: entry (108 to 110, one `mul`), `n - 1` digits at `12 + 6 d`, last 4 | | `10 + 12 (n-1) + 6 Σ` |
| between the halves (98 to 102), end (103, 104) | 7 | 7 |
| reject: entry + 22 words + ≤ 4 + ≤ 7 + fail (105 to 107) | ≤ 37 steps | ≤ 46 |

## Build record

| Overlay | Target | Result | Log |
|---|---|---|---|
| shared | `Machine.WotsEvalProof` (stub) | `BUILD_EXIT=0`, one `sorry` warning (`denseEval_spec`, line 160) | `f-mdec-20261206T055409.log` |
| scratch | `F5d.DenseEvalProof` (blocks of the loops, the loops) | `BUILD_EXIT=0` | `f-mdec-20261206T061602.log` |
| scratch | `F5d.DenseEvalProof` (head and tail blocks) | `BUILD_EXIT=1` five times: kernel deep recursion in `dn_B0`, located in `b0_x5`/`b0_x6` (omega on shifted `↑l`), see lessons | `f-mdec-20261206T0625*`, `…0632*`, `…0637*`, `…0641*`, `…0645*` |
| scratch | `F5d.DenseEvalProof` (all blocks) | `BUILD_EXIT=0` | `f-mdec-20261206T065834.log` |
| scratch | `F5d.DenseEvalProof` (with `dn_mid`, `dn_back`, `dn_main`) | `BUILD_EXIT=0` | `f-mdec-20261206T071125.log` |
| scratch | `F5d.DenseEvalProof` + `Machine.WotsEvalProof` (stub removed) | `BUILD_EXIT=0`; axioms `[propext, Classical.choice, Quot.sound]` | `f-mdec-20261206T071213.log` |
| shared (pins applied) | same two targets | `BUILD_EXIT=0` | `f-mdec-20261206T071308.log` |
| shared (pins applied) | same two targets, header text of `DenseEvalProof` updated | `BUILD_EXIT=0`; axioms as above | `f-mdec-20261206T071334.log` |
| scratch (shared file + `profiler true`, threshold 400 ms) | `F5d.DenseEvalProof` | `BUILD_EXIT=0`, 40 s wall for the round trip; type checking 16.6 s, typeclass inference 19.4 s, blocked 10.1 s; no declaration above 0.4 s | `f-mdec-20261206T071527.log` |
