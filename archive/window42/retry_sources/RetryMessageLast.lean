import ShrincsGolfCandidate.Window42.RetryMessageWords
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem message_last (s : MachineState) (atPC : s.pc=4212#64) (failed : s.getReg .x10 = 0#64) (bucket : low s 32 = 7#64) :
    Steps verify s 8 8 ((inspected s .x7 32).setPC 4812#64) := by
  let t1 := (s).setPC 6764#64
  have h0 : ordinaryStep s (.base (.JAL .x0 2552#21))=some t1 := by
    change some (s.setPC (s.pc+2552#64))=_
    rw [atPC]; rfl
  let t2 := (t1).setPC 6772#64
  have h1 : ordinaryStep t1 (.base (.BEQ .x10 .x0 8#13))=some t2 := by
    change some (if decide (s.getReg .x10 = 0#64) then t1.setPC (6764#64+signExtend13 8#13) else t1.setPC (6764#64+4#64))=_
    have target : 6764#64+signExtend13 8#13=6772#64 := by decide
    simp only [decide_eq_true_eq,if_pos failed,target] <;> rfl
  let t3 := (t2.setReg .x7 4096#64).setPC 6776#64
  have h2 : ordinaryStep t2 (.base (.LUI .x7 1#20))=some t3 := by
    rfl
  let t4 := (t3.setReg .x28 (header s)).setPC 6780#64
  have h3 : ordinaryStep t3 (.base (.LD .x28 .x7 0#12))=some t4 := by
    change (if accessValid 4096#64 8 then some t4 else none)=_
    rw [validHeader]; rfl
  let t5 := (t4.setReg .x29 ((header s) >>> 32)).setPC 6784#64
  have h4 : ordinaryStep t4 (.base (.SRLI .x29 .x28 32#6))=some t5 := by
    rfl
  let t6 := (t5.setReg .x29 (low s 32)).setPC 6788#64
  have h5 : ordinaryStep t5 (.base (.ANDI .x29 .x29 7#12))=some t6 := by
    rfl
  let t7 := (t6.setReg .x30 7#64).setPC 6792#64
  have h6 : ordinaryStep t6 (.base (.ADDI .x30 .x0 7#12))=some t7 := by
    rfl
  let t8 := (t7).setPC 4812#64
  have h7 : ordinaryStep t7 (.base (.BEQ .x29 .x30 6212#13))=some t8 := by
    change some (if decide (low s 32 = 7#64) then t7.setPC (6792#64+signExtend13 6212#13) else t7.setPC (6792#64+4#64))=_
    have target : 6792#64+signExtend13 6212#13=4812#64 := by decide
    simp only [decide_eq_true_eq,if_pos bucket,target] <;> rfl
  refine Steps.step (fetch29 s atPC) h0 (k := 7) (c := 7) ?_
  refine Steps.step (fetch667 t1 rfl) h1 (k := 6) (c := 6) ?_
  refine Steps.step (fetch669 t2 rfl) h2 (k := 5) (c := 5) ?_
  refine Steps.step (fetch670 t3 rfl) h3 (k := 4) (c := 4) ?_
  refine Steps.step (fetch671 t4 rfl) h4 (k := 3) (c := 3) ?_
  refine Steps.step (fetch672 t5 rfl) h5 (k := 2) (c := 2) ?_
  refine Steps.step (fetch673 t6 rfl) h6 (k := 1) (c := 1) ?_
  refine Steps.step (fetch674 t7 rfl) h7 (k := 0) (c := 0) ?_
  exact Steps.refl _

end ShrincsGolfCandidate.Window42.Retry
