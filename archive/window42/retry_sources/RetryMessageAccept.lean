import ShrincsGolfCandidate.Window42.RetryMessageWords
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem message_accept (s : MachineState) (atPC : s.pc=4212#64) (passed : s.getReg .x10 ≠ 0#64) :
    Steps verify s 3 3 (s.setPC 4216#64) := by
  let t1 := (s).setPC 6764#64
  have h0 : ordinaryStep s (.base (.JAL .x0 2552#21))=some t1 := by
    change some (s.setPC (s.pc+2552#64))=_
    rw [atPC]; rfl
  let t2 := (t1).setPC 6768#64
  have h1 : ordinaryStep t1 (.base (.BEQ .x10 .x0 8#13))=some t2 := by
    change some (if decide (s.getReg .x10 = 0#64) then t1.setPC (6764#64+signExtend13 8#13) else t1.setPC (6764#64+4#64))=_
    have target : 6764#64+4#64=6768#64 := by decide
    simp only [decide_eq_true_eq,if_neg passed,target] <;> rfl
  let t3 := (t2).setPC 4216#64
  have h2 : ordinaryStep t2 (.base (.JAL .x0 2094600#21))=some t3 := by
    change some (t2.setPC (6768#64+signExtend21 2094600#21))=_
    rw [show 6768#64+signExtend21 2094600#21=4216#64 by decide] <;> rfl
  refine Steps.step (fetch29 s atPC) h0 (k := 2) (c := 2) ?_
  refine Steps.step (fetch667 t1 rfl) h1 (k := 1) (c := 1) ?_
  refine Steps.step (fetch668 t2 rfl) h2 (k := 0) (c := 0) ?_
  exact Steps.refl _

end ShrincsGolfCandidate.Window42.Retry
