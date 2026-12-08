import ShrincsGolfCandidate.Window42.RetryMessageSuffix
import ShrincsGolfCandidate.Window42.RetryMessagePrefix
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem message_retry (s : MachineState) (atPC : s.pc=4212#64) (failed : s.getReg .x10 = 0#64) (bucket : low s 32 ≠ 7#64) :
    Steps verify s 13 13 (MessageUpdate.t13 ((inspected s .x7 32).setPC 6796#64)) := by
  exact appendSteps (messagePrefix s atPC failed bucket) (messageSuffix ((inspected s .x7 32).setPC 6796#64) rfl rfl)


theorem message_retry_header (s : MachineState) (a : Word) :
    (MessageUpdate.t13 ((inspected s .x7 32).setPC 6796#64)).getMem a=
      (if a=4096#64 then header s + (1#64 <<< 32) else s.getMem a) := by
  rw [MessageUpdate.outMem]
  simp only [MachineState.getMem_setPC,inspect_preserves_memory,MachineState.getReg_setPC]
  rfl
end ShrincsGolfCandidate.Window42.Retry
