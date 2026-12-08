import ShrincsGolfCandidate.Enum15.Full.Gate16.ProbeIndex
import ShrincsGolfCandidate.Enum15.Full.Gate16.ProbeMachine
import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

theorem join_steps {im : Image} {s t u : MachineState} {a b k c : Nat}
    (left : Steps im s a b t) (right : Steps im t k c u) : Steps im s (a+k) (b+c) u := by
  induction left with
  | refl => simpa using right
  | step hf hs _ ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.step hf hs (ih right)

def kept (s t : MachineState) : Prop :=
  t.mem=s.mem ∧ t.getReg .x19=s.getReg .x19 ∧ t.getReg .x23=s.getReg .x23 ∧ t.getReg .x24=s.getReg .x24

def latchAt (s : MachineState) (low high : Nat) : Prop :=
  s.pc=0x2844#64 ∧ s.getReg .x20=ix low ∧ s.getReg .x26=ix high ∧ s.getReg .x25=ix high

theorem upper_edge (d : List Byte) (s : MachineState) (l m : Nat)
    (pc : s.pc=0x283c#64) (ll : s.getReg .x20=ix l) (mm : s.getReg .x26=ix m) (lh : l≤524) :
    ∃ t, Steps (verifyImage d) s 2 2 t ∧ latchAt t l m ∧ kept s t := by
  let a := (s.setReg .x20 (ix l)).setPC 0x2840#64
  let t := (a.setReg .x25 (ix m)).setPC 0x2844#64
  have h1 : ordinaryStep s (.base (.ADDIW .x20 .x20 0#12))=some a := by
    change some ((s.setReg .x20 (((s.getReg .x20).truncate 32 + 0#32).signExtend 64)).setPC (s.pc+4))=_
    rw [ll,BitVec.add_zero,narrow_ix,sext_ix _ (by omega),pc];rfl
  have h2 : ordinaryStep a (.base (.ADDI .x25 .x26 0#12))=some t := by
    change some ((a.setReg .x25 (s.getReg .x26+0#64)).setPC 0x2844#64)=_
    rw [mm,BitVec.add_zero]
  exact ⟨t,Steps.step (fetch283c d s pc) h1 (Steps.step (fetch2840 d a rfl) h2 (Steps.refl _)),
      ⟨rfl,rfl,mm,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

theorem lower_edge (d : List Byte) (s : MachineState) (l h : Nat) (ord : l<h) (cap : h≤524)
    (pc : s.pc=0x286c#64) (z : s.getReg .x1=0#64) (ll : s.getReg .x20=ix l)
    (half : s.getReg .x27=ix ((h-l)/2)) (hh : s.getReg .x25=ix h) :
    ∃ t, Steps (verifyImage d) s 7 7 t ∧ latchAt t (mid l h+1) h ∧ kept s t := by
  let a := (s.setReg .x20 (ix (mid l h))).setPC 0x2870#64
  let b := (a.setReg .x20 (ix (mid l h+1))).setPC 0x2874#64
  let c := b.setPC 0x2878#64
  let e := (c.setReg .x26 (ix h)).setPC 0x287c#64
  let f := e.setPC 0x283c#64
  have h1 : ordinaryStep s (.base (.ADD .x20 .x27 .x20))=some a := by
    change some ((s.setReg .x20 (s.getReg .x27+s.getReg .x20)).setPC (s.pc+4))=_
    rw [ll,half,BitVec.ofNat_add_ofNat,Nat.add_comm ((h-l)/2) l,pc];rfl
  have h2 : ordinaryStep a (.base (.ADDI .x20 .x20 1#12))=some b := by
    change some ((a.setReg .x20 (ix (mid l h)+ix 1)).setPC 0x2874#64)=_
    rw [BitVec.ofNat_add_ofNat]
  have h3 : ordinaryStep b (.base (.BNE .x1 .x0 0x1fc8#13))=some c := by
    have zz : (b.getReg .x1 != b.getReg .x0)=false := by change (s.getReg .x1 != 0#64)=_;rw [z];rfl
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,zz,if_true,Bool.false_eq_true,if_false];rfl
  have h4 : ordinaryStep c (.base (.ADDI .x26 .x25 0#12))=some e := by
    change some ((c.setReg .x26 (s.getReg .x25+0#64)).setPC 0x287c#64)=_
    rw [hh,BitVec.add_zero]
  have h5 : ordinaryStep e (.base (.JAL .x0 0x1fffc0#21))=some f := by
    have epc : e.pc=0x287c#64 := rfl
    have target : 0x287c#64 + signExtend21 0x1fffc0#21=0x283c#64 := by decide +kernel
    change some (e.setPC (e.pc+signExtend21 0x1fffc0#21))=some f
    rw [epc,target]
  have first : Steps (verifyImage d) s 5 5 f :=
    Steps.step (fetch286c d s pc) h1 (Steps.step (fetch2870 d a rfl) h2
    (Steps.step (fetch2874 d b rfl) h3 (Steps.step (fetch2878 d c rfl) h4
    (Steps.step (fetch287c d e rfl) h5 (Steps.refl _)))))
  obtain ⟨t,tail,lat,hmem,hr,ht,hl⟩ := upper_edge d f (mid l h+1) h rfl rfl rfl (by unfold mid;omega)
  exact ⟨t,join_steps first tail,lat,⟨hmem,hr,ht,hl⟩⟩

theorem ix_int (n : Nat) (hn : n≤525) : (ix n).toInt=(n:Int) := by
  have q : (ix n).toNat=n := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [q];omega),q]

def nextPC (l h : Nat) : Word := if l<h then 0x2848#64 else 0x270c#64

theorem latch_step (d : List Byte) (s : MachineState) (l h : Nat)
    (st : latchAt s l h) (ord : l≤h) (cap : h≤524) :
    Steps (verifyImage d) s 1 1 (s.setPC (nextPC l h)) := by
  obtain ⟨pc,lo,hi,_⟩ := st
  have ht : (s.getReg .x20).slt (s.getReg .x26) ↔ l<h := by
    rw [BitVec.slt_iff_toInt_lt,lo,hi,ix_int _ (by omega),ix_int _ (by omega)];omega
  refine Steps.step (fetch2844 d s pc) ?_ (Steps.refl _)
  by_cases cmp : l<h
  · have b := ht.mpr cmp
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,b,nextPC,if_pos cmp,if_true,not_true_eq_false,if_false,pc] <;> rfl
  · have b : ¬(s.getReg .x20).slt (s.getReg .x26) := fun hs => cmp (ht.mp hs)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nextPC,b,if_neg cmp,if_true,pc] <;> rfl

end ShrincsGolfCandidate.Enum15.Full.Gate16
