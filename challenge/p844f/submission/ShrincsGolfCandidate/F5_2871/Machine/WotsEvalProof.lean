import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.F5d.DenseAt
import ShrincsGolfCandidate.F5d.DenseRankSteps
import ShrincsGolfCandidate.F5d.DenseEvalProof

/-!
# The layer digest decoder on the dense images (`wots_eval_digest` -> `dense_eval`)

Derived from submission ecd2db1d's file of the same name (Apache 2.0), which is FF-GardenFn's file (submissions
8e750bc8 and c25fe452) ported to the tree of submission ecf9306b.

* The old two-rectangle body is gone: the first word of the old routine is now `jal zero, dense_eval`, and
  `dense_eval` (`CODE_dense_eval`, 157 words appended to both images) decodes the digest as one number
  `X = merkleWords` flattened, valid iff `1 ≤ X ≤ T·C`, label `(X - 1) mod T`, digits by unranking
  `(X - 1) / T` (`F5d.unrank`).
* `WotsDigInMem` and `wotsEvalClob` keep the original text.
* The code hypothesis is `WotsEvalCode image base` (the entry word jumps, in one step and one cycle and with
  nothing else changed, to `CODE_dense_eval`); `wotsEvalCode_SG`, `wotsEvalCode_VF` discharge it for the two
  images at the original entry addresses.
* `wotsEvalDigest_spec` keeps the original interface and conclusions, adds the hypothesis `F5d.DenseAt s`
  (the tables), and replaces the original bound `st ≤ 210 ∧ cyc ≤ 680` by `denseEvalSteps l`,
  `denseEvalCycles l` (7,427 / 8,429 / 9,711 / 13,077 steps; 7,445 / 8,447 / 9,729 / 13,095 cycles) with, as a
  last conjunct, the reject bound (38 steps, 47 cycles) when the word is not accepted.

Changed from submission ecd2db1d: charge the folded reads in each layer's decoder bound, including the entry jump and return.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.CommonSub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 5: `wots_eval_digest` (entry word) and `dense_eval` (`CODE_dense_eval`, 157 insns)
    ============================================================================ -/

/-- Decoded WOTS+C digits for layer `l` stored in `ADDR_WOTS_DIG[0..htL l - 1]`. -/
def WotsDigInMem (s : MachineState) (l : Fin 4) (lo hi : Word) : Prop :=
  ∀ c : Fin (htL l),
    s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) = BitVec.ofNat 64 (extractDigitC l lo hi c)

def wotsEvalClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-! ### Costs (counted on the code of `CODE_dense_eval`)

Accepted word: the entry jump, the 23 words of `merkleWords` (radix-35 symbol) and `X - 1`, at most 4 of the range check, at most
7 of the label, 11 of the shift and the search set-up, at most 12 a probe of the binary search over the `m`
split prefixes (`denseSearchDepth l` probes, `m ≤ 2 ^ denseSearchDepth l`) and its exit, at most 9 of the
subtraction, 23 of the split and folded divisor read, 64 rounds of at most 9 of the division, 7 before the left half, 5 between the
halves, 2 at the end; a half of length `n` costs `10 + 20 (n - 1) + 14 Σ` (cycles; `Σ` the digits except its
last). The `mul`/`remu` words cost 4 cycles: 18 cycles more than steps on an accepted word, 9 on a rejected
one. -/

/-- Search depth bounds for the 362, 408, 462 and 510 logical split prefixes.
The last layer retains the bound of ten probes. -/
def denseSearchDepth : Fin 4 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 10

/-- Cycles of `wots_eval_digest` on an accepted word (entry jump and return included). -/
def denseEvalCycles (l : Fin 4) : Nat :=
  701 + 12 * denseSearchDepth l + 20 * (htL l - 2) + 14 * htTargetSum l

/-- Steps of `wots_eval_digest` on an accepted word (entry jump and return included). -/
def denseEvalSteps (l : Fin 4) : Nat :=
  683 + 12 * denseSearchDepth l + 20 * (htL l - 2) + 14 * htTargetSum l

/-- Cycles of `wots_eval_digest` on a word that is not accepted. -/
def denseRejectCycles : Nat := 47

/-- Steps of `wots_eval_digest` on a word that is not accepted. -/
def denseRejectSteps : Nat := 38

theorem denseEvalCycles_values :
    denseEvalCycles 0 = 7445 ∧ denseEvalCycles 1 = 8447 ∧ denseEvalCycles 2 = 9729 ∧
      denseEvalCycles 3 = 13095 := by decide

theorem denseEvalSteps_values :
    denseEvalSteps 0 = 7427 ∧ denseEvalSteps 1 = 8429 ∧ denseEvalSteps 2 = 9711 ∧
      denseEvalSteps 3 = 13077 := by decide

theorem denseEvalCycles_le (l : Fin 4) : denseEvalCycles l ≤ 13095 := by
  fin_cases l <;> decide

theorem denseEvalSteps_le (l : Fin 4) : denseEvalSteps l ≤ 13077 := by
  fin_cases l <;> decide

theorem denseReject_le (l : Fin 4) :
    denseRejectSteps ≤ denseEvalSteps l ∧ denseRejectCycles ≤ denseEvalCycles l := by
  fin_cases l <;> decide

/-- `m ≤ 2 ^ denseSearchDepth l`: the binary search needs at most `denseSearchDepth l` probes. -/
theorem denseSearchDepth_spec (l : Fin 4) :
    F5d.splitHi l + 1 - F5d.splitLo l ≤ 2 ^ denseSearchDepth l := by
  fin_cases l <;> decide

/-! ### The code: the entry word jumps to `CODE_dense_eval` -/

/-- The decoder's code at `base`: the entry word takes one step and one cycle to the start `dbase` of
`CODE_dense_eval` and changes nothing else. -/
def WotsEvalCode (image : Image) (base : Word) : Prop :=
  ∃ dbase : Word, CodeAt image dbase CODE_dense_eval ∧
    ∀ s : MachineState, s.pc = base → Steps image s 1 1 (s.setPC dbase)

private def wedEntrySG : List (BitVec 32) := SG_CODE_wots_eval_digest.take 1
private def wedEntryVF : List (BitVec 32) := VF_CODE_wots_eval_digest.take 1

shrincs_block wedSymEntrySG := symRun {} wedEntrySG 0x1000#64 2
shrincs_block wedSymEntryVF := symRun {} wedEntryVF 0x1000#64 2

private theorem wedIndepEntrySG : allPcIndep wedEntrySG = true := by decide
private theorem wedIndepEntryVF : allPcIndep wedEntryVF = true := by decide

private theorem toState_init_eq (s : MachineState) (p : Word) :
    SymState.init.toState s p = s.setPC p := by
  rw [← SymState.toState_setPC SymState.init s s.pc p, SymState.init_toState]

theorem wotsEvalCode_SG : WotsEvalCode signImage SG_PC_wots_eval_digest := by
  refine ⟨SG_PC_dense_eval, codeAt_SG_dense_eval, fun s hpc => ?_⟩
  have hsub : CodeAt signImage SG_PC_wots_eval_digest wedEntrySG := by
    simpa [wedEntrySG] using CodeAt.sub codeAt_SG_wots_eval_digest 0 1 (by decide)
  have h := symRun_reloc wedSymEntrySG wedIndepEntrySG hsub s hpc
    (by simp [Result.obligs, wedSymEntrySG.res, Oblig.all])
  have hst : wedSymEntrySG.res.st = SymState.init := rfl
  have hpc' : wedSymEntrySG.res.pc.eval s + (SG_PC_wots_eval_digest - 0x1000#64) = SG_PC_dense_eval := by
    simp only [wedSymEntrySG.res, E.eval]; decide
  rw [hst, hpc', toState_init_eq] at h
  exact h

theorem wotsEvalCode_VF : WotsEvalCode verifyImage VF_PC_wots_eval_digest := by
  refine ⟨VF_PC_dense_eval, codeAt_VF_dense_eval, fun s hpc => ?_⟩
  have hsub : CodeAt verifyImage VF_PC_wots_eval_digest wedEntryVF := by
    simpa [wedEntryVF] using CodeAt.sub codeAt_VF_wots_eval_digest 0 1 (by decide)
  have h := symRun_reloc wedSymEntryVF wedIndepEntryVF hsub s hpc
    (by simp [Result.obligs, wedSymEntryVF.res, Oblig.all])
  have hst : wedSymEntryVF.res.st = SymState.init := rfl
  have hpc' : wedSymEntryVF.res.pc.eval s + (VF_PC_wots_eval_digest - 0x1000#64) = VF_PC_dense_eval := by
    simp only [wedSymEntryVF.res, E.eval]; decide
  rw [hst, hpc', toState_init_eq] at h
  exact h

/-! ### `dense_eval` -/

/-- Full specification of `dense_eval` (`CODE_dense_eval`, 157 insns), entered at its first word. The cost
counts everything up to and including the return, not the entry jump. The proof is the routine's, block by block
and loop by loop, in module `F5d.DenseEvalProof` (`F5d.DenseEval.dn_main`). -/
theorem denseEval_spec {image : Image} {dbase : Word}
    (hcode : CodeAt image dbase CODE_dense_eval) (s : MachineState)
    (hro : RodataAt s) (hdense : F5d.DenseAt s) (hpc : s.pc = dbase) (l : Fin 4)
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
      st + 1 ≤ denseEvalSteps l ∧ cyc + 1 ≤ denseEvalCycles l ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
      t.getReg .x11 = (if acc then BitVec.ofNat 64 (payloadC l w.1 w.2) else 0#64) ∧
      (acc = true → WotsDigInMem t l w.1 w.2) ∧
      RegsPreserved wotsEvalClob s t ∧
      MemEqOutside [(0x1500, 0x1600)] s t ∧
      (acc = false → st + 1 ≤ denseRejectSteps ∧ cyc + 1 ≤ denseRejectCycles) := by
  intro w acc
  obtain ⟨st, cyc, t, hst, htpc, htreg, htmem, hacc1, hacc0⟩ :=
    F5d.DenseEval.dn_main hcode s hro hdense (by rw [hpc]; simp) l checkTarget target htgt ans
      (denseSearchDepth l) (denseSearchDepth_spec l) ha0 ha1 ha2 hm0 hm1 hm2 hm3
  cases hA : acc
  · obtain ⟨h1, h2, h10, h11⟩ := hacc0 hA
    refine ⟨st, cyc, t, ?_, ?_, hst, htpc, h10, h11, fun h => absurd h (by decide), htreg, htmem,
      fun _ => ⟨?_, ?_⟩⟩
    · unfold denseEvalSteps; omega
    · unfold denseEvalCycles; omega
    · unfold denseRejectSteps; omega
    · unfold denseRejectCycles; omega
  · obtain ⟨h1, h2, h10, h11, hdig⟩ := hacc1 hA
    refine ⟨st, cyc, t, ?_, ?_, hst, htpc, h10, h11, fun _ c => ?_, htreg, htmem,
      fun h => absurd h (by decide)⟩
    · unfold denseEvalSteps; omega
    · unfold denseEvalCycles; omega
    · rw [show ADDR_WOTS_DIG = BitVec.ofNat 64 0x1500 from rfl, bv_ofNat_add]
      exact hdig c

/-- Full specification of `wots_eval_digest` on the dense images: the original interface and conclusions, the
tables as a hypothesis (`F5d.DenseAt s`), the new cost (`denseEvalSteps l`, `denseEvalCycles l`), and, last,
the cost of a word that is not accepted (`denseRejectSteps`, `denseRejectCycles`). -/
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
      (acc = false → st ≤ denseRejectSteps ∧ cyc ≤ denseRejectCycles) := by
  intro w acc
  obtain ⟨dbase, hdcode, hjump⟩ := hcode
  have hj := hjump s hpc
  set s1 := s.setPC dbase with hs1
  have hro1 : RodataAt s1 := hro.setPC dbase
  have hdense1 : F5d.DenseAt s1 := hdense.setPC dbase
  have hreg1 : ∀ r, s1.getReg r = s.getReg r := fun _ => MachineState.getReg_setPC
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  obtain ⟨st, cyc, t, hst_le, hcyc_le, hsteps, htpc, ht10, ht11, htdig, htreg, htmem, htrej⟩ :=
    denseEval_spec hdcode s1 hro1 hdense1 rfl l checkTarget target htgt ans
      (by rw [hreg1]; exact ha0) (by rw [hreg1]; exact ha1) (by rw [hreg1]; exact ha2)
      (by rw [hmem1]; exact hm0) (by rw [hmem1]; exact hm1) (by rw [hmem1]; exact hm2)
      (by rw [hmem1]; exact hm3)
  refine ⟨1 + st, 1 + cyc, t, by omega, by omega, hj.trans hsteps, by rw [htpc, hreg1], ht10, ht11, htdig,
    fun r hr => by rw [htreg r hr, hreg1], fun a ha => by rw [htmem a ha, hmem1],
    fun h => ⟨by have := (htrej h).1; omega, by have := (htrej h).2; omega⟩⟩

end ShrincsGolfCandidate.F5_2871.Machine.CommonSub

#print axioms ShrincsGolfCandidate.F5_2871.Machine.CommonSub.wotsEvalDigest_spec
