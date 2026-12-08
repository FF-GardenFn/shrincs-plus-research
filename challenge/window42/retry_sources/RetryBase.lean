import ShrincsGolfCandidate.Wct5.Machine.Rv
import ShrincsGolfCandidate.Window42.Images
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def header (s : MachineState) : Word := s.getMem 4096#64
def low (s : MachineState) (k : Nat) : Word := ((header s) >>> k) &&& 7#64
def inspected (s : MachineState) (br : Reg) (k : Nat) : MachineState :=
  let t := (s.setReg br 4096#64).setReg .x28 (header s)
  let u := (t.setReg .x29 ((header s) >>> k)).setReg .x29 (low s k)
  u.setReg .x30 7#64
def incremented (s : MachineState) (br : Reg) (k : Nat) : MachineState :=
  let inc := (1#64 <<< k)
  let w := header s + inc
  let t := ((inspected s br k).setReg .x30 1#64).setReg .x30 inc
  (t.setReg .x28 w).setMem 4096#64 w
def writeNext (s : MachineState) (k : Nat) : MachineState :=
  let inc := (1#64 <<< k)
  let w := s.getReg .x28 + inc
  let t := (s.setReg .x30 1#64).setReg .x30 inc
  (t.setReg .x28 w).setMem 4096#64 w
theorem overwritePC (s : MachineState) (a b : Word) : (s.setPC a).setPC b=s.setPC b := rfl
theorem commuteReg (s : MachineState) (a : Word) (r : Reg) (v : Word) :
    (s.setPC a).setReg r v=(s.setReg r v).setPC a := by cases r <;> rfl
theorem commuteMem (s : MachineState) (p a v : Word) :
    (s.setPC p).setMem a v=(s.setMem a v).setPC p := rfl
theorem write_inspected (s : MachineState) (br : Reg) (k : Nat) (p q : Word) :
    (writeNext ((inspected s br k).setPC p) k).setPC q=(incremented s br k).setPC q := by
  have original : (inspected s br k).getReg .x28=header s := rfl
  simp only [writeNext,incremented,MachineState.getReg_setPC,original,commuteReg,commuteMem,overwritePC]
theorem store_at_header (s : MachineState) (br : Reg) (base : s.getReg br=4096#64) :
    ordinaryStep s (.base (.SD br .x28 0#12))=
      some ((s.setMem 4096#64 (s.getReg .x28)).setPC (s.pc+4)) := by
  have addr : s.getReg br + signExtend12 0#12=4096#64 := by rw [base]; rfl
  have valid : accessValid 4096#64 8=true := by decide
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr,valid,if_true,execInstrBr]
theorem validHeader : accessValid 4096#64 8=true := by decide
theorem appendSteps {im : Image} {s t u : MachineState} {n c k d : Nat}
    (a : Steps im s n c t) (b : Steps im t k d u) : Steps im s (n+k) (c+d) u := by
  induction a with
  | refl => simpa only [Nat.zero_add] using b
  | step hf hs _ ih =>
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.step hf hs (ih b)


theorem incremented_header (s : MachineState) (br : Reg) (k : Nat) :
    (incremented s br k).getMem 4096#64 = header s + (1#64 <<< k) := by
  unfold incremented
  exact MachineState.getMem_setMem_eq
theorem incremented_other_memory (s : MachineState) (br : Reg) (k : Nat) (a : Word) (h : a≠4096#64) :
    (incremented s br k).getMem a=s.getMem a := by
  simp [incremented,inspected,MachineState.getMem_setMem_ne h]
theorem inspect_preserves_memory (s : MachineState) (br : Reg) (k : Nat) (a : Word) :
    (inspected s br k).getMem a=s.getMem a := by simp [inspected]


end ShrincsGolfCandidate.Window42.Retry
