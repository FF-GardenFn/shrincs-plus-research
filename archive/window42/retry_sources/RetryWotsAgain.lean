import ShrincsGolfCandidate.Window42.RetryWotsSuffix
import ShrincsGolfCandidate.Window42.RetryWotsPrefix
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem wots_retry (s : MachineState) (atPC : s.pc=4740#64) (failed : s.getReg .x10 = 0#64) (bucket : low s 24 ≠ 7#64) :
    Steps verify s 13 13 (WotsUpdate.t13 ((inspected s .x6 24).setPC 6848#64)) := by
  exact appendSteps (wotsPrefix s atPC failed bucket) (wotsSuffix ((inspected s .x6 24).setPC 6848#64) rfl rfl)


theorem wots_retry_header (s : MachineState) (a : Word) :
    (WotsUpdate.t13 ((inspected s .x6 24).setPC 6848#64)).getMem a=
      (if a=4096#64 then header s + (1#64 <<< 24) else s.getMem a) := by
  rw [WotsUpdate.outMem]
  simp only [MachineState.getMem_setPC,inspect_preserves_memory,MachineState.getReg_setPC]
  rfl
end ShrincsGolfCandidate.Window42.Retry
