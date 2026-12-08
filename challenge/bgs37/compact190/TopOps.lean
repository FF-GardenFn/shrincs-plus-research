import ShrincsGolfCandidate.BgsCompact190.Steps

namespace ShrincsGolfCandidate.BgsCompact190
open RiscvZkvm.Rv64 ShrincsGolf.Riscv
set_option maxRecDepth 8192

/-- Top parameter row: 0x2c00 + 3*128, digit sum at word offset 24. -/
def tableAddress : Word := 0x2d98#64
def wroteTop (s : MachineState) (next : Word) : MachineState :=
  ((s.setReg .x6 577#64).setMem tableAddress 577#64).setPC next

theorem wrote_sum (s : MachineState) (pc : Word) :
    (wroteTop s pc).getMem tableAddress = 577#64 := by
  simp only [wroteTop,MachineState.getMem_setPC,MachineState.getMem_setMem_eq]
theorem wrote_only_sum (s : MachineState) (pc a : Word) (h : a ≠ tableAddress) :
    (wroteTop s pc).getMem a = s.getMem a := by
  simp only [wroteTop,MachineState.getMem_setPC,MachineState.getMem_setMem_ne h,MachineState.getMem_setReg]

theorem store_core {im : Image} (s : MachineState) (base : s.getReg .x5=0x3000#64)
    (first : fetch im s=some (.base (.ADDI .x6 .x0 577#12)))
    (second : ∀ t : MachineState, t.pc=s.pc+4 → fetch im t=some (.base (.SD .x5 .x6 0xd98#12))) :
    Steps im s 2 2 (wroteTop s ((s.pc+4)+4)) := by
  let t := (s.setReg .x6 577#64).setPC (s.pc+4)
  have h1 : ordinaryStep s (.base (.ADDI .x6 .x0 577#12))=some t := rfl
  have a : t.getReg .x5 + signExtend12 0xd98#12=tableAddress := by
    change s.getReg .x5 + signExtend12 0xd98#12=tableAddress
    rw [base]; rfl
  have v : accessValid tableAddress 8=true := by decide
  have h2 : ordinaryStep t (.base (.SD .x5 .x6 0xd98#12))=some (wroteTop s ((s.pc+4)+4)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,a,v,if_true,execInstrBr]
    rfl
  exact Steps.step first h1 (Steps.step (second t rfl) h2 (Steps.refl _))

theorem read_core {im : Image} (s : MachineState) (row : s.getReg .x5=0x2d80#64)
    (val : s.getMem tableAddress=577#64)
    (word : fetch im s=some (.base (.LD .x13 .x5 24#12))) :
    Steps im s 1 1 ((s.setReg .x13 577#64).setPC (s.pc+4)) := by
  have a : s.getReg .x5 + signExtend12 24#12=tableAddress := by rw [row]; rfl
  have v : accessValid tableAddress 8=true := by decide
  have h : ordinaryStep s (.base (.LD .x13 .x5 24#12))=some ((s.setReg .x13 577#64).setPC (s.pc+4)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,a,v,if_true,execInstrBr,val]
  exact Steps.step word h (Steps.refl _)

def returned (s : MachineState) (v : Word) : MachineState :=
  (s.setReg .x10 v).setPC ((s.getReg .x1 + signExtend12 0#12) &&& ~~~1#64)

/-- Last BNE of decode_wots; the two 3-instruction exits change only the result and PC.
At this boundary x29 is the caller's accumulated digit sum; x13 is the expected sum. -/
theorem gate_core {im : Image} (s : MachineState)
    (branch : fetch im s=some (.base (.BNE .x29 .x13 12#13)))
    (loadOne : ∀ t : MachineState, t.pc=s.pc+4 → fetch im t=some (.base (.ADDI .x10 .x0 1#12)))
    (oneRet : ∀ t : MachineState, t.pc=(s.pc+4)+4 → fetch im t=some (.base (.JALR .x0 .x1 0#12)))
    (loadZero : ∀ t : MachineState, t.pc=s.pc+signExtend13 12#13 → fetch im t=some (.base (.ADDI .x10 .x0 0#12)))
    (zeroRet : ∀ t : MachineState, t.pc=(s.pc+signExtend13 12#13)+4 → fetch im t=some (.base (.JALR .x0 .x1 0#12))) :
    Steps im s 3 3 (returned s (if s.getReg .x29=s.getReg .x13 then 1 else 0)) := by
  by_cases eq : s.getReg .x29=s.getReg .x13
  · rw [if_pos eq]
    let u := s.setPC (s.pc+4)
    let t := (u.setReg .x10 1).setPC (u.pc+4)
    have hb : ordinaryStep s (.base (.BNE .x29 .x13 12#13))=some u := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,u]
    have hl : ordinaryStep u (.base (.ADDI .x10 .x0 1#12))=some t := rfl
    have hr : ordinaryStep t (.base (.JALR .x0 .x1 0#12))=some (returned s 1) := rfl
    exact Steps.step branch hb (Steps.step (loadOne u rfl) hl (Steps.step (oneRet t rfl) hr (Steps.refl _)))
  · rw [if_neg eq]
    let u := s.setPC (s.pc+signExtend13 12#13)
    let t := (u.setReg .x10 0).setPC (u.pc+4)
    have hb : ordinaryStep s (.base (.BNE .x29 .x13 12#13))=some u := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,u]
    have hl : ordinaryStep u (.base (.ADDI .x10 .x0 0#12))=some t := rfl
    have hr : ordinaryStep t (.base (.JALR .x0 .x1 0#12))=some (returned s 0) := rfl
    exact Steps.step branch hb (Steps.step (loadZero u rfl) hl (Steps.step (zeroRet t rfl) hr (Steps.refl _)))

end ShrincsGolfCandidate.BgsCompact190
