import ShrincsGolfCandidate.V3Window.Steps
namespace ShrincsGolfCandidate.V3Window
open RiscvZkvm.Rv64 ShrincsGolf.Riscv

def fuelAfter (s : MachineState) : Word := s.getReg .x13 + signExtend12 4095#12

theorem readHeader (s : MachineState) (base : s.getReg .x10 = 8192#64) :
    ordinaryStep s (.base (.LD .x6 .x10 0#12)) =
      some ((s.setReg .x6 (s.getMem 8192#64)).setPC (s.pc+4)) := by
  have a : s.getReg .x10 + signExtend12 0#12 = 8192#64 := by rw [base]; rfl
  have v : accessValid 8192#64 8 = true := by decide
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,a,v,if_true,execInstrBr]

theorem writeHeader (s : MachineState) (base : s.getReg .x10 = 8192#64) :
    ordinaryStep s (.base (.SD .x10 .x6 0#12)) =
      some ((s.setMem 8192#64 (s.getReg .x6)).setPC (s.pc+4)) := by
  have a : s.getReg .x10 + signExtend12 0#12 = 8192#64 := by rw [base]; rfl
  have v : accessValid 8192#64 8 = true := by decide
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,a,v,if_true,execInstrBr]

end ShrincsGolfCandidate.V3Window
