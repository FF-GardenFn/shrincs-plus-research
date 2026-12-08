import ShrincsGolfCandidate.Enum15.Full.Match15.TerminalFetch
import ShrincsGolfCandidate.Enum15.Full.Match15.Restore
namespace ShrincsGolfCandidate.Enum15.Full.Match15
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

theorem append_steps {im : Image} {s t u : MachineState} {n c j k : Nat}
    (a : Steps im s n c t) (b : Steps im t j k u) : Steps im s (n+j) (c+k) u := by
  induction a with
  | refl => simpa using b
  | step hf hs _ ih =>
    simpa only [Nat.add_assoc, Nat.add_right_comm _ 1 j] using Steps.step hf hs (ih b)

structure ReadExit (s t : MachineState) : Prop where
  pc : t.pc=0x2438#64
  mem : t.mem=s.mem
  low : t.getReg .x14=s.getMem 0x4680#64
  high : t.getReg .x15=s.getMem 0x4688#64
  ext : t.getReg .x16=s.getMem 0x4690#64
  openLow : t.getReg .x28=s.getReg .x14
  openHigh : t.getReg .x29=s.getReg .x15
  openExt : t.getReg .x30=s.getReg .x16
  layer : t.getReg .x9=s.getReg .x9
  height : t.getReg .x22=s.getReg .x22
  total : t.getReg .x19=s.getReg .x19
  tree : t.getReg .x18=s.getReg .x18
  side : t.getReg .x23=s.getReg .x23

/-- 141 fixed entries + 31 earlier Merkle slots + top height 8 = node 180.
All three loads are valid for any memory contents. -/
theorem read_terminal (d : List Byte) (s : MachineState) (pc : s.pc=0x2424#64)
    (start : s.getReg .x8=172#64) (h : s.getReg .x22=8#64) :
    ∃ t, Steps (verifyImage d) s 12 12 t ∧ ReadExit s t := by
  let t1 := (s.setReg .x28 (s.getReg .x14)).setPC 0x2428#64
  have h0 : ordinaryStep s (.base (.ADDI .x28 .x14 0#12))=some t1 := by
    change some ((s.setReg .x28 (s.getReg .x14+signExtend12 0#12)).setPC (s.pc+4))=_
    have e : signExtend12 0#12=0#64 := rfl
    rw [e, BitVec.add_zero, pc];rfl
  let t2 := (t1.setReg .x29 (s.getReg .x15)).setPC 0x242c#64
  have h1 : ordinaryStep t1 (.base (.ADDI .x29 .x15 0#12))=some t2 := by
    change some ((t1.setReg .x29 (s.getReg .x15+signExtend12 0#12)).setPC (t1.pc+4))=_
    have e : signExtend12 0#12=0#64 := rfl
    rw [e, BitVec.add_zero];rfl
  let t3 := (t2.setReg .x30 (s.getReg .x16)).setPC 0x2430#64
  have h2 : ordinaryStep t2 (.base (.ADDI .x30 .x16 0#12))=some t3 := by
    change some ((t2.setReg .x30 (s.getReg .x16+signExtend12 0#12)).setPC (t2.pc+4))=_
    have e : signExtend12 0#12=0#64 := rfl
    rw [e, BitVec.add_zero];rfl
  let t4 := (t3.setReg .x10 180#64).setPC 0x2434#64
  have h3 : ordinaryStep t3 (.base (.ADD .x10 .x8 .x22))=some t4 := by
    change some ((t3.setReg .x10 (s.getReg .x8+s.getReg .x22)).setPC (t3.pc+4))=_
    rw [start,h]; rfl
  let t5 := (t4.setReg .x1 0x2438#64).setPC 0x22e0#64
  have h4 : ordinaryStep t4 (.base (.JAL .x1 2096812#21))=some t5 := by
    change some ((t4.setReg .x1 0x2438#64).setPC (0x2434#64+signExtend21 2096812#21))=_
    have target : 0x2434#64+signExtend21 2096812#21=0x22e0#64 := by decide +kernel
    rw [target]
  let t6 := (t5.setReg .x5 0x1680#64).setPC 0x22e4#64
  have h5 : ordinaryStep t5 (.base (.SLLI .x5 .x10 5#6))=some t6 := rfl
  let t7 := (t6.setReg .x6 0x3000#64).setPC 0x22e8#64
  have h6 : ordinaryStep t6 (.base (.LUI .x6 3#20))=some t7 := rfl
  let t8 := (t7.setReg .x5 0x4680#64).setPC 0x22ec#64
  have h7 : ordinaryStep t7 (.base (.ADD .x5 .x5 .x6))=some t8 := rfl
  let t9 := (t8.setReg .x14 (s.getMem 0x4680#64)).setPC 0x22f0#64
  have ad0 : t8.getReg .x5 + signExtend12 0#12 = 0x4680#64 := by
    change 0x4680#64+signExtend12 0#12=_; decide +kernel
  have ok0 : accessValid 0x4680#64 8=true := by decide +kernel
  have h8 : ordinaryStep t8 (.base (.LD .x14 .x5 0#12))=some t9 := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ad0,ok0,if_true,execInstrBr]
    rfl
  let t10 := (t9.setReg .x15 (s.getMem 0x4688#64)).setPC 0x22f4#64
  have ad1 : t9.getReg .x5 + signExtend12 8#12 = 0x4688#64 := by
    change 0x4680#64+signExtend12 8#12=_; decide +kernel
  have ok1 : accessValid 0x4688#64 8=true := by decide +kernel
  have h9 : ordinaryStep t9 (.base (.LD .x15 .x5 8#12))=some t10 := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ad1,ok1,if_true,execInstrBr]
    rfl
  let t11 := (t10.setReg .x16 (s.getMem 0x4690#64)).setPC 0x22f8#64
  have ad2 : t10.getReg .x5 + signExtend12 16#12 = 0x4690#64 := by
    change 0x4680#64+signExtend12 16#12=_; decide +kernel
  have ok2 : accessValid 0x4690#64 8=true := by decide +kernel
  have h10 : ordinaryStep t10 (.base (.LD .x16 .x5 16#12))=some t11 := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ad2,ok2,if_true,execInstrBr]
    rfl
  let t12 := t11.setPC 0x2438#64
  have h11 : ordinaryStep t11 (.base (.JALR .x0 .x1 0#12))=some t12 := by
    change some (t11.setPC ((0x2438#64 + signExtend12 0#12) &&& ~~~1#64))=_
    have e : ((0x2438#64+signExtend12 0#12) &&& ~~~1#64)=0x2438#64 := by decide +kernel
    rw [e]
  exact ⟨t12, (Steps.step (word2424 d s pc) h0 (Steps.step (word2428 d t1 rfl) h1 (Steps.step (word242c d t2 rfl) h2 (Steps.step (word2430 d t3 rfl) h3 (Steps.step (word2434 d t4 rfl) h4 (Steps.step (word22e0 d t5 rfl) h5 (Steps.step (word22e4 d t6 rfl) h6 (Steps.step (word22e8 d t7 rfl) h7 (Steps.step (word22ec d t8 rfl) h8 (Steps.step (word22f0 d t9 rfl) h9 (Steps.step (word22f4 d t10 rfl) h10 (Steps.step (word22f8 d t11 rfl) h11 (Steps.refl _))))))))))))), ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Compose the 12 real reader steps with the actual ten-step matched return. -/
theorem reader_to_recovery (d : List Byte) (s : MachineState) (sib : Word)
    (pc : s.pc=0x2424#64) (start : s.getReg .x8=172#64) (h : s.getReg .x22=8#64)
    (l : s.getReg .x9=3#64)
    (clear : s.getMem 0x4680#64=sib &&& ~~~matchMask)
    (matchH : s.getReg .x14 &&& matchMask=sib &&& matchMask) :
    ∃ u, Steps (verifyImage d) s 22 22 u ∧ u.pc=0x243c#64 ∧ u.getReg .x14=sib ∧ u.mem=s.mem := by
  obtain ⟨t,st,rd⟩:=read_terminal d s pc start h
  obtain ⟨u,su,post⟩:=terminal_exact d t sib rd.pc (rd.layer.trans l) (rd.height.trans h)
    (rd.low.trans clear) (by rw [rd.openLow];exact matchH)
  exact ⟨u,append_steps st su,post.1,post.2.2.2.2.1,post.2.1.trans rd.mem⟩
end ShrincsGolfCandidate.Enum15.Full.Match15
