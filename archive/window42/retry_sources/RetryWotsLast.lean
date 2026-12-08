import ShrincsGolfCandidate.Window42.RetryWotsWords
namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Window42
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem wots_last (s : MachineState) (atPC : s.pc=4740#64) (failed : s.getReg .x10 = 0#64) (bucket : low s 24 = 7#64) :
    Steps verify s 8 8 ((inspected s .x6 24).setPC 4812#64) := by
  let t1 := (s).setPC 6816#64
  have h0 : ordinaryStep s (.base (.JAL .x0 2076#21))=some t1 := by
    change some (s.setPC (s.pc+2076#64))=_
    rw [atPC]; rfl
  let t2 := (t1).setPC 6824#64
  have h1 : ordinaryStep t1 (.base (.BEQ .x10 .x0 8#13))=some t2 := by
    change some (if decide (s.getReg .x10 = 0#64) then t1.setPC (6816#64+signExtend13 8#13) else t1.setPC (6816#64+4#64))=_
    have target : 6816#64+signExtend13 8#13=6824#64 := by decide
    simp only [decide_eq_true_eq,if_pos failed,target] <;> rfl
  let t3 := (t2.setReg .x6 4096#64).setPC 6828#64
  have h2 : ordinaryStep t2 (.base (.LUI .x6 1#20))=some t3 := by
    rfl
  let t4 := (t3.setReg .x28 (header s)).setPC 6832#64
  have h3 : ordinaryStep t3 (.base (.LD .x28 .x6 0#12))=some t4 := by
    change (if accessValid 4096#64 8 then some t4 else none)=_
    rw [validHeader]; rfl
  let t5 := (t4.setReg .x29 ((header s) >>> 24)).setPC 6836#64
  have h4 : ordinaryStep t4 (.base (.SRLI .x29 .x28 24#6))=some t5 := by
    rfl
  let t6 := (t5.setReg .x29 (low s 24)).setPC 6840#64
  have h5 : ordinaryStep t5 (.base (.ANDI .x29 .x29 7#12))=some t6 := by
    rfl
  let t7 := (t6.setReg .x30 7#64).setPC 6844#64
  have h6 : ordinaryStep t6 (.base (.ADDI .x30 .x0 7#12))=some t7 := by
    rfl
  let t8 := (t7).setPC 4812#64
  have h7 : ordinaryStep t7 (.base (.BEQ .x29 .x30 6160#13))=some t8 := by
    change some (if decide (low s 24 = 7#64) then t7.setPC (6844#64+signExtend13 6160#13) else t7.setPC (6844#64+4#64))=_
    have target : 6844#64+signExtend13 6160#13=4812#64 := by decide
    simp only [decide_eq_true_eq,if_pos bucket,target] <;> rfl
  refine Steps.step (fetch161 s atPC) h0 (k := 7) (c := 7) ?_
  refine Steps.step (fetch680 t1 rfl) h1 (k := 6) (c := 6) ?_
  refine Steps.step (fetch682 t2 rfl) h2 (k := 5) (c := 5) ?_
  refine Steps.step (fetch683 t3 rfl) h3 (k := 4) (c := 4) ?_
  refine Steps.step (fetch684 t4 rfl) h4 (k := 3) (c := 3) ?_
  refine Steps.step (fetch685 t5 rfl) h5 (k := 2) (c := 2) ?_
  refine Steps.step (fetch686 t6 rfl) h6 (k := 1) (c := 1) ?_
  refine Steps.step (fetch687 t7 rfl) h7 (k := 0) (c := 0) ?_
  exact Steps.refl _

end ShrincsGolfCandidate.Window42.Retry
