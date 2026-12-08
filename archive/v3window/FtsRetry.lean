import ShrincsGolfCandidate.V3Window.RetryCore
import ShrincsGolfCandidate.V3Window.FtsFetch
namespace ShrincsGolfCandidate.V3Window
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
def ftsT1 (s : MachineState) := (s.setReg .x13 (fuelAfter s)).setPC 9700#64
def ftsT2 (s : MachineState) := (ftsT1 s).setPC 9704#64
def ftsT3 (s : MachineState) := ((ftsT2 s).setReg .x6 (s.getMem 8192#64)).setPC 9708#64
def ftsT4 (s : MachineState) := ((ftsT3 s).setReg .x6 (s.getMem 8192#64 + s.getReg .x14)).setPC 9712#64
def ftsT5 (s : MachineState) := ((ftsT4 s).setMem 8192#64 (s.getMem 8192#64 + s.getReg .x14)).setPC 9716#64
def ftsT6 (s : MachineState) := (ftsT5 s).setPC 9628#64
private theorem start (s : MachineState) (p : s.pc=9696#64) :
  ordinaryStep s (.base (.ADDI .x13 .x13 4095#12))=some (ftsT1 s) := by
  change some ((s.setReg .x13 (fuelAfter s)).setPC (s.pc+4))=_; rw [p]; rfl
theorem fts_exhausted (s : MachineState) (p : s.pc=9696#64) (last : s.getReg .x13=1#64) :
    Steps verify s 2 2 ((ftsT1 s).setPC 9720#64) := by
  have h : fuelAfter s=0#64 := by unfold fuelAfter; rw [last]; decide
  have br : ordinaryStep (ftsT1 s) (.base (.BEQ .x13 .x0 20#13))=some ((ftsT1 s).setPC 9720#64) := by
    change some (if decide (fuelAfter s = 0#64) then (ftsT1 s).setPC (9700#64+signExtend13 20#13) else (ftsT1 s).setPC (9700#64+4))=_
    simp only [decide_eq_true_eq,if_pos h] <;> rfl
  refine Steps.step (fts_at1400 s p) (start s p) (k := 1) (c := 1) ?_
  refine Steps.step (fts_at1401 (ftsT1 s) rfl) br (k := 0) (c := 0) ?_
  exact Steps.refl _
theorem fts_retry (s : MachineState) (p : s.pc=9696#64) (base : s.getReg .x10=8192#64) (more : fuelAfter s ≠ 0#64) :
    Steps verify s 6 6 (ftsT6 s) := by
  have br : ordinaryStep (ftsT1 s) (.base (.BEQ .x13 .x0 20#13))=some (ftsT2 s) := by
    change some (if decide (fuelAfter s = 0#64) then (ftsT1 s).setPC (9700#64+signExtend13 20#13) else (ftsT1 s).setPC (9700#64+4))=_
    simp only [decide_eq_true_eq,if_neg more] <;> rfl
  have ld : ordinaryStep (ftsT2 s) (.base (.LD .x6 .x10 0#12))=some (ftsT3 s) := by
    apply (readHeader (ftsT2 s) (by exact base)).trans; rfl
  have aa : ordinaryStep (ftsT3 s) (.base (.ADD .x6 .x6 .x14))=some (ftsT4 s) := rfl
  have sd : ordinaryStep (ftsT4 s) (.base (.SD .x10 .x6 0#12))=some (ftsT5 s) := by
    apply (writeHeader (ftsT4 s) (by exact base)).trans; rfl
  have jj : ordinaryStep (ftsT5 s) (.base (.JAL .x0 2097064#21))=some (ftsT6 s) := by
    change some ((ftsT5 s).setPC (9716#64+signExtend21 2097064#21))=_
    rw [show 9716#64+signExtend21 2097064#21=9628#64 by decide]; rfl
  refine Steps.step (fts_at1400 s p) (start s p) (k := 5) (c := 5) ?_
  refine Steps.step (fts_at1401 (ftsT1 s) rfl) br (k := 4) (c := 4) ?_
  refine Steps.step (fts_at1402 (ftsT2 s) rfl) ld (k := 3) (c := 3) ?_
  refine Steps.step (fts_at1403 (ftsT3 s) rfl) aa (k := 2) (c := 2) ?_
  refine Steps.step (fts_at1404 (ftsT4 s) rfl) sd (k := 1) (c := 1) ?_
  refine Steps.step (fts_at1405 (ftsT5 s) rfl) jj (k := 0) (c := 0) ?_
  exact Steps.refl _
theorem fts_next_header (s : MachineState) (increment : s.getReg .x14=256#64) :
    (ftsT6 s).getMem 8192#64 = s.getMem 8192#64 + 256#64 := by
  simp only [ftsT6,ftsT5,MachineState.getMem_setPC,MachineState.getMem_setMem_eq,increment]
theorem fts_frame (s : MachineState) (x : Word) (hx : x ≠ 8192#64) : (ftsT6 s).getMem x=s.getMem x := by
  simp only [ftsT6,ftsT5,ftsT4,ftsT3,ftsT2,ftsT1,MachineState.getMem_setPC,MachineState.getMem_setMem_ne hx,MachineState.getMem_setReg]

end ShrincsGolfCandidate.V3Window
