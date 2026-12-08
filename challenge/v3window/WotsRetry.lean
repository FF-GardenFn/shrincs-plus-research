import ShrincsGolfCandidate.V3Window.RetryCore
import ShrincsGolfCandidate.V3Window.WotsFetch
namespace ShrincsGolfCandidate.V3Window
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
def wotsT1 (s : MachineState) := (s.setReg .x13 (fuelAfter s)).setPC 10376#64
def wotsT2 (s : MachineState) := (wotsT1 s).setPC 10380#64
def wotsT3 (s : MachineState) := ((wotsT2 s).setReg .x6 (s.getMem 8192#64)).setPC 10384#64
def wotsT4 (s : MachineState) := ((wotsT3 s).setReg .x6 (s.getMem 8192#64 + s.getReg .x14)).setPC 10388#64
def wotsT5 (s : MachineState) := ((wotsT4 s).setMem 8192#64 (s.getMem 8192#64 + s.getReg .x14)).setPC 10392#64
def wotsT6 (s : MachineState) := (wotsT5 s).setPC 10308#64
private theorem start (s : MachineState) (p : s.pc=10372#64) :
  ordinaryStep s (.base (.ADDI .x13 .x13 4095#12))=some (wotsT1 s) := by
  change some ((s.setReg .x13 (fuelAfter s)).setPC (s.pc+4))=_; rw [p]; rfl
theorem wots_exhausted (s : MachineState) (p : s.pc=10372#64) (last : s.getReg .x13=1#64) :
    Steps verify s 2 2 ((wotsT1 s).setPC 10396#64) := by
  have h : fuelAfter s=0#64 := by unfold fuelAfter; rw [last]; decide
  have br : ordinaryStep (wotsT1 s) (.base (.BEQ .x13 .x0 20#13))=some ((wotsT1 s).setPC 10396#64) := by
    change some (if decide (fuelAfter s = 0#64) then (wotsT1 s).setPC (10376#64+signExtend13 20#13) else (wotsT1 s).setPC (10376#64+4))=_
    simp only [decide_eq_true_eq,if_pos h] <;> rfl
  refine Steps.step (wots_at1569 s p) (start s p) (k := 1) (c := 1) ?_
  refine Steps.step (wots_at1570 (wotsT1 s) rfl) br (k := 0) (c := 0) ?_
  exact Steps.refl _
theorem wots_retry (s : MachineState) (p : s.pc=10372#64) (base : s.getReg .x10=8192#64) (more : fuelAfter s ≠ 0#64) :
    Steps verify s 6 6 (wotsT6 s) := by
  have br : ordinaryStep (wotsT1 s) (.base (.BEQ .x13 .x0 20#13))=some (wotsT2 s) := by
    change some (if decide (fuelAfter s = 0#64) then (wotsT1 s).setPC (10376#64+signExtend13 20#13) else (wotsT1 s).setPC (10376#64+4))=_
    simp only [decide_eq_true_eq,if_neg more] <;> rfl
  have ld : ordinaryStep (wotsT2 s) (.base (.LD .x6 .x10 0#12))=some (wotsT3 s) := by
    apply (readHeader (wotsT2 s) (by exact base)).trans; rfl
  have aa : ordinaryStep (wotsT3 s) (.base (.ADD .x6 .x6 .x14))=some (wotsT4 s) := rfl
  have sd : ordinaryStep (wotsT4 s) (.base (.SD .x10 .x6 0#12))=some (wotsT5 s) := by
    apply (writeHeader (wotsT4 s) (by exact base)).trans; rfl
  have jj : ordinaryStep (wotsT5 s) (.base (.JAL .x0 2097068#21))=some (wotsT6 s) := by
    change some ((wotsT5 s).setPC (10392#64+signExtend21 2097068#21))=_
    rw [show 10392#64+signExtend21 2097068#21=10308#64 by decide]; rfl
  refine Steps.step (wots_at1569 s p) (start s p) (k := 5) (c := 5) ?_
  refine Steps.step (wots_at1570 (wotsT1 s) rfl) br (k := 4) (c := 4) ?_
  refine Steps.step (wots_at1571 (wotsT2 s) rfl) ld (k := 3) (c := 3) ?_
  refine Steps.step (wots_at1572 (wotsT3 s) rfl) aa (k := 2) (c := 2) ?_
  refine Steps.step (wots_at1573 (wotsT4 s) rfl) sd (k := 1) (c := 1) ?_
  refine Steps.step (wots_at1574 (wotsT5 s) rfl) jj (k := 0) (c := 0) ?_
  exact Steps.refl _
theorem wots_next_header (s : MachineState) (increment : s.getReg .x14=16777216#64) :
    (wotsT6 s).getMem 8192#64 = s.getMem 8192#64 + 16777216#64 := by
  simp only [wotsT6,wotsT5,MachineState.getMem_setPC,MachineState.getMem_setMem_eq,increment]
theorem wots_frame (s : MachineState) (x : Word) (hx : x ≠ 8192#64) : (wotsT6 s).getMem x=s.getMem x := by
  simp only [wotsT6,wotsT5,wotsT4,wotsT3,wotsT2,wotsT1,MachineState.getMem_setPC,MachineState.getMem_setMem_ne hx,MachineState.getMem_setReg]

end ShrincsGolfCandidate.V3Window
