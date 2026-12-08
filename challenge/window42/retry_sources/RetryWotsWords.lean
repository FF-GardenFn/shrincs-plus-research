import ShrincsGolfCandidate.Window42.RetryBase
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem fetch161 (s : MachineState) (atPC : s.pc=4740#64) :
    fetch verify s=some (.base (.JAL .x0 2076#21)) := by unfold fetch; rw [atPC]; rfl

theorem fetch680 (s : MachineState) (atPC : s.pc=6816#64) :
    fetch verify s=some (.base (.BEQ .x10 .x0 8#13)) := by unfold fetch; rw [atPC]; rfl

theorem fetch681 (s : MachineState) (atPC : s.pc=6820#64) :
    fetch verify s=some (.base (.JAL .x0 2095076#21)) := by unfold fetch; rw [atPC]; rfl

theorem fetch682 (s : MachineState) (atPC : s.pc=6824#64) :
    fetch verify s=some (.base (.LUI .x6 1#20)) := by unfold fetch; rw [atPC]; rfl

theorem fetch683 (s : MachineState) (atPC : s.pc=6828#64) :
    fetch verify s=some (.base (.LD .x28 .x6 0#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch684 (s : MachineState) (atPC : s.pc=6832#64) :
    fetch verify s=some (.base (.SRLI .x29 .x28 24#6)) := by unfold fetch; rw [atPC]; rfl

theorem fetch685 (s : MachineState) (atPC : s.pc=6836#64) :
    fetch verify s=some (.base (.ANDI .x29 .x29 7#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch686 (s : MachineState) (atPC : s.pc=6840#64) :
    fetch verify s=some (.base (.ADDI .x30 .x0 7#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch687 (s : MachineState) (atPC : s.pc=6844#64) :
    fetch verify s=some (.base (.BEQ .x29 .x30 6160#13)) := by unfold fetch; rw [atPC]; rfl

theorem fetch688 (s : MachineState) (atPC : s.pc=6848#64) :
    fetch verify s=some (.base (.ADDI .x30 .x0 1#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch689 (s : MachineState) (atPC : s.pc=6852#64) :
    fetch verify s=some (.base (.SLLI .x30 .x30 24#6)) := by unfold fetch; rw [atPC]; rfl

theorem fetch690 (s : MachineState) (atPC : s.pc=6856#64) :
    fetch verify s=some (.base (.ADD .x28 .x28 .x30)) := by unfold fetch; rw [atPC]; rfl

theorem fetch691 (s : MachineState) (atPC : s.pc=6860#64) :
    fetch verify s=some (.base (.SD .x6 .x28 0#12)) := by unfold fetch; rw [atPC]; rfl

theorem fetch692 (s : MachineState) (atPC : s.pc=6864#64) :
    fetch verify s=some (.base (.JAL .x0 2095000#21)) := by unfold fetch; rw [atPC]; rfl

end ShrincsGolfCandidate.Window42.Retry
