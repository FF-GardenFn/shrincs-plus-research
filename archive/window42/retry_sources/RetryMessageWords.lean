import ShrincsGolfCandidate.Window42.RetryBase
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem fetch29 (s : MachineState) (atPC : s.pc=4212#64) :
    fetch verify s=some (.base (.JAL .x0 2552#21)) := by unfold fetch; rw [atPC]; rfl

theorem fetch667 (s : MachineState) (atPC : s.pc=6764#64) :
    fetch verify s=some (.base (.BEQ .x10 .x0 8#13)) := by unfold fetch; rw [atPC]; rfl

theorem fetch668 (s : MachineState) (atPC : s.pc=6768#64) :
    fetch verify s=some (.base (.JAL .x0 2094600#21)) := by unfold fetch; rw [atPC]; rfl

theorem fetch669 (s : MachineState) (atPC : s.pc=6772#64) :
    fetch verify s=some (.base (.LUI .x7 1#20)) := by unfold fetch; rw [atPC]; rfl

theorem fetch670 (s : MachineState) (atPC : s.pc=6776#64) :
    fetch verify s=some (.base (.LD .x28 .x7 0#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch671 (s : MachineState) (atPC : s.pc=6780#64) :
    fetch verify s=some (.base (.SRLI .x29 .x28 32#6)) := by unfold fetch; rw [atPC]; rfl

theorem fetch672 (s : MachineState) (atPC : s.pc=6784#64) :
    fetch verify s=some (.base (.ANDI .x29 .x29 7#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch673 (s : MachineState) (atPC : s.pc=6788#64) :
    fetch verify s=some (.base (.ADDI .x30 .x0 7#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch674 (s : MachineState) (atPC : s.pc=6792#64) :
    fetch verify s=some (.base (.BEQ .x29 .x30 6212#13)) := by unfold fetch; rw [atPC]; rfl

theorem fetch675 (s : MachineState) (atPC : s.pc=6796#64) :
    fetch verify s=some (.base (.ADDI .x30 .x0 1#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch676 (s : MachineState) (atPC : s.pc=6800#64) :
    fetch verify s=some (.base (.SLLI .x30 .x30 32#6)) := by unfold fetch; rw [atPC]; rfl

theorem fetch677 (s : MachineState) (atPC : s.pc=6804#64) :
    fetch verify s=some (.base (.ADD .x28 .x28 .x30)) := by unfold fetch; rw [atPC]; rfl

theorem fetch678 (s : MachineState) (atPC : s.pc=6808#64) :
    fetch verify s=some (.base (.SD .x7 .x28 0#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch679 (s : MachineState) (atPC : s.pc=6812#64) :
    fetch verify s=some (.base (.JAL .x0 2094524#21)) := by unfold fetch; rw [atPC]; rfl

end ShrincsGolfCandidate.Window42.Retry
