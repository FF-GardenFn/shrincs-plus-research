import ShrincsGolfCandidate.Window42.RetryMessageWords
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
namespace MessageUpdate

def t9 (t : MachineState) := (t.setReg .x30 1#64).setPC 6800#64

theorem h8 (t : MachineState) (pc0 : t.pc=6796#64) : ordinaryStep t (.base (.ADDI .x30 .x0 1#12))=some (t9 t) := by
    change some ((t.setReg .x30 1#64).setPC (t.pc+4))=_
    rw [pc0] <;> rfl


def t10 (t : MachineState) := ((t9 t).setReg .x30 (1#64 <<< 32)).setPC 6804#64

theorem h9 (t : MachineState) : ordinaryStep (t9 t) (.base (.SLLI .x30 .x30 32#6))=some (t10 t) := by
    rfl


def t11 (t : MachineState) := ((t10 t).setReg .x28 ((t.getReg .x28) + (1#64 <<< 32))).setPC 6808#64

theorem h10 (t : MachineState) : ordinaryStep (t10 t) (.base (.ADD .x28 .x28 .x30))=some (t11 t) := by
    rfl


def t12 (t : MachineState) := ((t11 t).setMem 4096#64 ((t.getReg .x28) + (1#64 <<< 32))).setPC 6812#64

theorem h11 (t : MachineState) (base : t.getReg .x7=4096#64) : ordinaryStep (t11 t) (.base (.SD .x7 .x28 0#12))=some (t12 t) := by
    apply (store_at_header (t11 t) .x7 (by exact base)).trans
    rfl


def t13 (t : MachineState) := ((t12 t)).setPC 4184#64

theorem h12 (t : MachineState) : ordinaryStep (t12 t) (.base (.JAL .x0 2094524#21))=some (t13 t) := by
    change some ((t12 t).setPC (6812#64+signExtend21 2094524#21))=_
    rw [show 6812#64+signExtend21 2094524#21=4184#64 by decide] <;> rfl


theorem outPC (t : MachineState) : (t13 t).pc=4184#64 := rfl

theorem outMem (t : MachineState) (a : Word) : (t13 t).getMem a=
    if a=4096#64 then t.getReg .x28 + (1#64 <<< 32) else t.getMem a := by
  by_cases same : a=4096#64
  · subst a; simp only [if_true,t13,t12,MachineState.getMem_setPC,MachineState.getMem_setMem_eq]
  · simp only [if_neg same,t13,t12,t11,t10,t9,MachineState.getMem_setPC,MachineState.getMem_setMem_ne same,MachineState.getMem_setReg]

end MessageUpdate

open MessageUpdate

theorem messageSuffix (t : MachineState) (pc0 : t.pc=6796#64) (base : t.getReg .x7=4096#64) :
    Steps verify t 5 5 (MessageUpdate.t13 t) := by
  refine Steps.step (fetch675 t pc0) (MessageUpdate.h8 t pc0) (k := 4) (c := 4) ?_
  refine Steps.step (fetch676 (t9 t) rfl) (MessageUpdate.h9 t) (k := 3) (c := 3) ?_
  refine Steps.step (fetch677 (t10 t) rfl) (MessageUpdate.h10 t) (k := 2) (c := 2) ?_
  refine Steps.step (fetch678 (t11 t) rfl) (MessageUpdate.h11 t base) (k := 1) (c := 1) ?_
  refine Steps.step (fetch679 (t12 t) rfl) (MessageUpdate.h12 t) (k := 0) (c := 0) ?_
  exact Steps.refl _

end ShrincsGolfCandidate.Window42.Retry
