import ShrincsGolfCandidate.Enum15.Full.Gate16.Fetch
import ShrincsGolfCandidate.Enum15.Full.Gate16.Steps
import Init.Data.BitVec.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv

abbrev ix (n : Nat) : Word := BitVec.ofNat 64 n
abbrev ix32 (n : Nat) := BitVec.ofNat 32 n

theorem narrow_ix (n : Nat) : (ix n).truncate 32=ix32 n :=
  BitVec.setWidth_ofNat_of_le (by decide) _

theorem sext_ix (n : Nat) (hn : n≤525) : (ix32 n).signExtend 64=ix n := by
  have h : n<2^32 := by omega
  have hm : (ix32 n).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp only [ix32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) h

theorem half32 (n : Nat) (hn : n≤524) : ((ix n).truncate 32 >>> 1).signExtend 64=ix (n/2) := by
  have small : n<2^32 := by omega
  have small' : n/2<2^32 := by omega
  have h : ix32 n >>> 1=ix32 (n/2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ix32,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small'] <;> rfl
  rw [narrow_ix,h];exact sext_ix _ (by omega)

theorem stride16 (n : Nat) (hn : n≤524) : ix n <<< 4=ix (16*n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ix,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n<2^64 by omega)]
  rw [Nat.mul_comm n] <;> rfl

def mid (l h : Nat) := l+(h-l)/2

/-- Five actual instructions compute a valid table offset from any live ordinary search
interval. The bound includes all intermediate signed-word operations in both real profiles. -/
theorem midpoint_address (d : List Byte) (s : MachineState) (row : Word) (l h : Nat)
    (pc : s.pc=0x2848#64) (hr : s.getReg .x19=row)
    (ll : s.getReg .x20=ix l) (hh : s.getReg .x25=ix h) (ord : l<h) (cap : h≤524) :
    ∃ t, Steps (verifyImage d) s 5 5 t ∧ t.pc=0x285c#64 ∧
      t.getReg .x1=row+ix (16*mid l h) ∧ t.getReg .x26=ix (mid l h) ∧
      t.getReg .x27=ix ((h-l)/2) ∧ t.getReg .x20=ix l ∧ t.getReg .x25=ix h ∧
      t.getReg .x19=row ∧ t.getReg .x23=s.getReg .x23 ∧ t.getReg .x24=s.getReg .x24 ∧ t.mem=s.mem ∧
      l≤mid l h ∧ mid l h<h := by
  have ml : l≤mid l h := by unfold mid;omega
  have mh : mid l h<h := by unfold mid;omega
  let s1 := (s.setReg .x14 (ix (h-l))).setPC 0x284c#64
  let s2 := (s1.setReg .x27 (ix ((h-l)/2))).setPC 0x2850#64
  let s3 := (s2.setReg .x26 (ix (mid l h))).setPC 0x2854#64
  let s4 := (s3.setReg .x1 (ix (16*mid l h))).setPC 0x2858#64
  let t := (s4.setReg .x1 (row+ix (16*mid l h))).setPC 0x285c#64
  have h1 : ordinaryStep s (.base (.SUB .x14 .x25 .x20))=some s1 := by
    change some ((s.setReg .x14 (s.getReg .x25-s.getReg .x20)).setPC (s.pc+4))=_
    rw [hh,ll,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),pc];rfl
  have h2 : ordinaryStep s1 (.base (.SRLIW .x27 .x14 1#5))=some s2 := by
    change some ((s1.setReg .x27 (((ix (h-l)).truncate 32 >>> (1:Nat)).signExtend 64)).setPC 0x2850#64)=_
    rw [half32 _ (by omega)]
  have h3 : ordinaryStep s2 (.word .add .x26 .x27 .x20)=some s3 := by
    change some ((s2.setReg .x26 ((((ix ((h-l)/2)).truncate 32)+((s.getReg .x20).truncate 32)).signExtend 64)).setPC 0x2854#64)=_
    rw [ll,narrow_ix,narrow_ix,BitVec.ofNat_add_ofNat,Nat.add_comm ((h-l)/2) l,sext_ix _ (by unfold mid at mh;omega)] <;> rfl
  have h4 : ordinaryStep s3 (.base (.SLLI .x1 .x26 4#6))=some s4 := by
    change some ((s3.setReg .x1 ((ix (mid l h)) <<< (4:Nat))).setPC 0x2858#64)=_
    rw [stride16 _ (by omega)]
  have h5 : ordinaryStep s4 (.base (.ADD .x1 .x19 .x1))=some t := by
    change some ((s4.setReg .x1 (s.getReg .x19+ix (16*mid l h))).setPC 0x285c#64)=_
    rw [hr]
  refine ⟨t,?_,rfl,rfl,rfl,rfl,ll,hh,hr,rfl,rfl,rfl,ml,mh⟩
  exact Steps.step (fetch2848 d s pc) h1 (Steps.step (fetch284c d s1 rfl) h2
    (Steps.step (fetch2850 d s2 rfl) h3 (Steps.step (fetch2854 d s3 rfl) h4
    (Steps.step (fetch2858 d s4 rfl) h5 (Steps.refl _)))))

end ShrincsGolfCandidate.Enum15.Full.Gate16
