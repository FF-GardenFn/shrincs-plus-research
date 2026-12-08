import ShrincsGolfCandidate.Enum15.Full.Match15.Fetch
import ShrincsGolfCandidate.Enum15.Full.Match15.Steps
import Init.Data.BitVec.Lemmas
namespace ShrincsGolfCandidate.Enum15.Full.Match15
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

def matchMask : Word := 0x7fff0000#64

/-- Word restored by the actual OR instruction at 0x2a88. -/
def restoreField (short opened : Word) : Word := short ||| (opened &&& matchMask)

theorem recover_matched_word (sibling opened : Word)
    (matched : opened &&& matchMask = sibling &&& matchMask) :
    restoreField (sibling &&& ~~~matchMask) opened = sibling := by
  unfold restoreField
  rw [matched, ← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]

private theorem return_to_call (t : MachineState) (ra : t.getReg .x1 = 0x243c#64) :
    ordinaryStep t (.base (.JALR .x0 .x1 0#12)) = some (t.setPC 0x243c#64) := by
  change some (t.setPC ((t.getReg .x1 + signExtend12 0#12) &&& ~~~1#64)) = _
  rw [ra]
  have ea : ((0x243c#64 + signExtend12 0#12) &&& ~~~1#64) = 0x243c#64 := by decide +kernel
  rw [ea]

/-- Full register and memory projection for the call, including the replaced ADDI. -/
def restorePost (s t : MachineState) (val : Word) : Prop :=
  t.pc = 0x243c#64 ∧ t.mem = s.mem ∧ t.getReg .x1 = 0x243c#64 ∧
  t.getReg .x5 = s.getReg .x19 + signExtend12 0xfff#12 ∧ t.getReg .x14 = val ∧
  ∀ r, r ≠ Reg.x1 → r ≠ Reg.x5 → r ≠ Reg.x14 → t.getReg r = s.getReg r

theorem before_top (data : List Byte) (s : MachineState) (pc : s.pc = 0x2438#64)
    (hl : s.getReg .x9 ≠ 3#64) :
    ∃ t, Steps (verifyImage data) s 5 5 t ∧ restorePost s t (s.getReg .x14) := by
  let t1 := (s.setReg .x1 0x243c#64).setPC 0x2a70#64
  have v0 : ordinaryStep s (.base (.JAL .x1 1592#21)) = some t1 := by
    change some ((s.setReg .x1 (s.pc+4)).setPC (s.pc+signExtend21 1592#21)) = _
    rw [pc]; rfl
  let t2 := (t1.setReg .x5 3#64).setPC 0x2a74#64
  have v1 : ordinaryStep t1 (.base (.ADDI .x5 .x0 3#12)) = some t2 := rfl
  let t3 := t2.setPC 0x2a8c#64
  have b2 : (t2.getReg .x9 != t2.getReg .x5) = true := by
    change (s.getReg .x9 != 3#64) = _
    simp [hl]
  have v2 : ordinaryStep t2 (.base (.BNE .x9 .x5 24#13)) = some t3 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, b2]
    rfl
  let t4 := (t3.setReg .x5 (s.getReg .x19 + signExtend12 0xfff#12)).setPC 0x2a90#64
  have v3 : ordinaryStep t3 (.base (.ADDI .x5 .x19 0xfff#12)) = some t4 := rfl
  let t5 := t4.setPC 0x243c#64
  have v4 : ordinaryStep t4 (.base (.JALR .x0 .x1 0#12)) = some t5 := return_to_call t4 rfl
  refine ⟨t5, (Steps.step (fetch_2438 data s pc) v0 (Steps.step (fetch_2a70 data t1 rfl) v1 (Steps.step (fetch_2a74 data t2 rfl) v2 (Steps.step (fetch_2a8c data t3 rfl) v3 (Steps.step (fetch_2a90 data t4 rfl) v4 (Steps.refl _)))))), rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h1 h5 h14
  have k1 (z : MachineState) (v : Word) : (z.setReg .x1 v).getReg r = z.getReg r :=
    MachineState.getReg_setReg_ne z .x1 r v (Ne.symm h1)
  have k5 (z : MachineState) (v : Word) : (z.setReg .x5 v).getReg r = z.getReg r :=
    MachineState.getReg_setReg_ne z .x5 r v (Ne.symm h5)
  simp only [t5, t4, t3, t2, t1, MachineState.getReg_setPC, k1, k5]

theorem before_last (data : List Byte) (s : MachineState) (pc : s.pc = 0x2438#64)
    (hl : s.getReg .x9 = 3#64) (hh : s.getReg .x22 ≠ 8#64) :
    ∃ t, Steps (verifyImage data) s 7 7 t ∧ restorePost s t (s.getReg .x14) := by
  let t1 := (s.setReg .x1 0x243c#64).setPC 0x2a70#64
  have v0 : ordinaryStep s (.base (.JAL .x1 1592#21)) = some t1 := by
    change some ((s.setReg .x1 (s.pc+4)).setPC (s.pc+signExtend21 1592#21)) = _
    rw [pc]; rfl
  let t2 := (t1.setReg .x5 3#64).setPC 0x2a74#64
  have v1 : ordinaryStep t1 (.base (.ADDI .x5 .x0 3#12)) = some t2 := rfl
  let t3 := t2.setPC 0x2a78#64
  have b2 : (t2.getReg .x9 != t2.getReg .x5) = false := by
    change (s.getReg .x9 != 3#64) = _
    simp [hl]
  have v2 : ordinaryStep t2 (.base (.BNE .x9 .x5 24#13)) = some t3 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, b2]
    rfl
  let t4 := (t3.setReg .x5 8#64).setPC 0x2a7c#64
  have v3 : ordinaryStep t3 (.base (.ADDI .x5 .x0 8#12)) = some t4 := rfl
  let t5 := t4.setPC 0x2a8c#64
  have b4 : (t4.getReg .x22 != t4.getReg .x5) = true := by
    change (s.getReg .x22 != 8#64) = _
    simp [hh]
  have v4 : ordinaryStep t4 (.base (.BNE .x22 .x5 16#13)) = some t5 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, b4]
    rfl
  let t6 := (t5.setReg .x5 (s.getReg .x19 + signExtend12 0xfff#12)).setPC 0x2a90#64
  have v5 : ordinaryStep t5 (.base (.ADDI .x5 .x19 0xfff#12)) = some t6 := rfl
  let t7 := t6.setPC 0x243c#64
  have v6 : ordinaryStep t6 (.base (.JALR .x0 .x1 0#12)) = some t7 := return_to_call t6 rfl
  refine ⟨t7, (Steps.step (fetch_2438 data s pc) v0 (Steps.step (fetch_2a70 data t1 rfl) v1 (Steps.step (fetch_2a74 data t2 rfl) v2 (Steps.step (fetch_2a78 data t3 rfl) v3 (Steps.step (fetch_2a7c data t4 rfl) v4 (Steps.step (fetch_2a8c data t5 rfl) v5 (Steps.step (fetch_2a90 data t6 rfl) v6 (Steps.refl _)))))))), rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h1 h5 h14
  have k1 (z : MachineState) (v : Word) : (z.setReg .x1 v).getReg r = z.getReg r :=
    MachineState.getReg_setReg_ne z .x1 r v (Ne.symm h1)
  have k5 (z : MachineState) (v : Word) : (z.setReg .x5 v).getReg r = z.getReg r :=
    MachineState.getReg_setReg_ne z .x5 r v (Ne.symm h5)
  simp only [t7, t6, t5, t4, t3, t2, t1, MachineState.getReg_setPC, k1, k5]

theorem at_last (data : List Byte) (s : MachineState) (pc : s.pc = 0x2438#64)
    (hl : s.getReg .x9 = 3#64) (hh : s.getReg .x22 = 8#64) :
    ∃ t, Steps (verifyImage data) s 10 10 t ∧ restorePost s t (restoreField (s.getReg .x14) (s.getReg .x28)) := by
  let t1 := (s.setReg .x1 0x243c#64).setPC 0x2a70#64
  have v0 : ordinaryStep s (.base (.JAL .x1 1592#21)) = some t1 := by
    change some ((s.setReg .x1 (s.pc+4)).setPC (s.pc+signExtend21 1592#21)) = _
    rw [pc]; rfl
  let t2 := (t1.setReg .x5 3#64).setPC 0x2a74#64
  have v1 : ordinaryStep t1 (.base (.ADDI .x5 .x0 3#12)) = some t2 := rfl
  let t3 := t2.setPC 0x2a78#64
  have b2 : (t2.getReg .x9 != t2.getReg .x5) = false := by
    change (s.getReg .x9 != 3#64) = _
    simp [hl]
  have v2 : ordinaryStep t2 (.base (.BNE .x9 .x5 24#13)) = some t3 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, b2]
    rfl
  let t4 := (t3.setReg .x5 8#64).setPC 0x2a7c#64
  have v3 : ordinaryStep t3 (.base (.ADDI .x5 .x0 8#12)) = some t4 := rfl
  let t5 := t4.setPC 0x2a80#64
  have b4 : (t4.getReg .x22 != t4.getReg .x5) = false := by
    change (s.getReg .x22 != 8#64) = _
    simp [hh]
  have v4 : ordinaryStep t4 (.base (.BNE .x22 .x5 16#13)) = some t5 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, b4]
    rfl
  let t6 := (t5.setReg .x5 matchMask).setPC 0x2a84#64
  have v5 : ordinaryStep t5 (.base (.LUI .x5 0x7fff0#20)) = some t6 := rfl
  let t7 := (t6.setReg .x5 (s.getReg .x28 &&& matchMask)).setPC 0x2a88#64
  have v6 : ordinaryStep t6 (.base (.AND .x5 .x28 .x5)) = some t7 := rfl
  let t8 := (t7.setReg .x14 (restoreField (s.getReg .x14) (s.getReg .x28))).setPC 0x2a8c#64
  have v7 : ordinaryStep t7 (.base (.OR .x14 .x14 .x5)) = some t8 := rfl
  let t9 := (t8.setReg .x5 (s.getReg .x19 + signExtend12 0xfff#12)).setPC 0x2a90#64
  have v8 : ordinaryStep t8 (.base (.ADDI .x5 .x19 0xfff#12)) = some t9 := rfl
  let t10 := t9.setPC 0x243c#64
  have v9 : ordinaryStep t9 (.base (.JALR .x0 .x1 0#12)) = some t10 := return_to_call t9 rfl
  refine ⟨t10, (Steps.step (fetch_2438 data s pc) v0 (Steps.step (fetch_2a70 data t1 rfl) v1 (Steps.step (fetch_2a74 data t2 rfl) v2 (Steps.step (fetch_2a78 data t3 rfl) v3 (Steps.step (fetch_2a7c data t4 rfl) v4 (Steps.step (fetch_2a80 data t5 rfl) v5 (Steps.step (fetch_2a84 data t6 rfl) v6 (Steps.step (fetch_2a88 data t7 rfl) v7 (Steps.step (fetch_2a8c data t8 rfl) v8 (Steps.step (fetch_2a90 data t9 rfl) v9 (Steps.refl _))))))))))), rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r h1 h5 h14
  have k1 (z : MachineState) (v : Word) : (z.setReg .x1 v).getReg r = z.getReg r :=
    MachineState.getReg_setReg_ne z .x1 r v (Ne.symm h1)
  have k5 (z : MachineState) (v : Word) : (z.setReg .x5 v).getReg r = z.getReg r :=
    MachineState.getReg_setReg_ne z .x5 r v (Ne.symm h5)
  have k14 (z : MachineState) (v : Word) : (z.setReg .x14 v).getReg r = z.getReg r :=
    MachineState.getReg_setReg_ne z .x14 r v (Ne.symm h14)
  simp only [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, MachineState.getReg_setPC, k1, k5, k14]

/-- Under the signer's shared-label condition, the real register contains the genuine sibling. -/
theorem terminal_exact (data : List Byte) (s : MachineState) (sibling : Word)
    (pc : s.pc = 0x2438#64) (hl : s.getReg .x9 = 3#64) (hh : s.getReg .x22 = 8#64)
    (cleared : s.getReg .x14 = sibling &&& ~~~matchMask)
    (matched : s.getReg .x28 &&& matchMask = sibling &&& matchMask) :
    ∃ t, Steps (verifyImage data) s 10 10 t ∧ restorePost s t sibling := by
  obtain ⟨t, steps, post⟩ := at_last data s pc hl hh
  rw [cleared, recover_matched_word _ _ matched] at post
  exact ⟨t, steps, post⟩

end ShrincsGolfCandidate.Enum15.Full.Match15
