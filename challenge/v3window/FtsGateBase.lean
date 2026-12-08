import ShrincsGolfCandidate.V3Window.Steps
import Init.Data.BitVec.Lemmas

namespace ShrincsGolfCandidate.V3Window
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv

/-- Registers installed before the public message digest is requested. The four
tests use words 0, 2, and 3 of the 256-bit answer; word 0 is tested twice. -/
structure FtsConstants (s : MachineState) : Prop where
  response : s.getReg .x12=8736#64
  threshold : s.getReg .x16=152000#64
  leaf : s.getReg .x17=384#64
  codeA : s.getReg .x18=3407010204160000#64
  codeB : s.getReg .x19=1404722793600000#64

def fField0 (s : MachineState) := (s.getMem 8736#64).toNat % 2^32
def fField1 (s : MachineState) := (s.getMem 8736#64).toNat / 2^32 % 512
def fField2 (s : MachineState) := (s.getMem 8752#64).toNat % 2^52
def fField3 (s : MachineState) := (s.getMem 8760#64).toNat % 2^51

def ftsFieldsOK (s : MachineState) : Prop :=
  fField0 s<152000 ∧ fField1 s<384 ∧ fField2 s<7640^4 ∧ fField3 s<7640^3*3150

theorem lowWordBits (x : Word) (n k : Nat) (width : k+n=64) :
    ((x <<< n) >>> n).toNat=x.toNat % 2^k := by
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have span : (2 : Nat)^64=2^k*2^n := by rw [←width,Nat.pow_add]
  rw [span,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem ftsIndexBits (x : Word) : ((x >>> (32 : Nat)) &&& 511#64).toNat=x.toNat/2^32%512 := by
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 9

theorem gateRead (s : MachineState) (rd : Reg) (imm : BitVec 12) (addr : Word)
    (address : s.getReg .x12 + signExtend12 imm=addr) (ok : accessValid addr 8=true) :
    ordinaryStep s (.base (.LD rd .x12 imm))=some ((s.setReg rd (s.getMem addr)).setPC (s.pc+4)) := by
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,address,ok,if_true,execInstrBr]

theorem gateBranchLT (s : MachineState) (rs : Reg) (imm : BitVec 13)
    (lt : (s.getReg .x7).toNat < (s.getReg rs).toNat) :
    ordinaryStep s (.base (.BGEU .x7 rs imm))=some (s.setPC (s.pc+4)) := by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,BitVec.ult,lt]

theorem gateBranchGE (s : MachineState) (rs : Reg) (imm : BitVec 13)
    (ge : ¬(s.getReg .x7).toNat < (s.getReg rs).toNat) :
    ordinaryStep s (.base (.BGEU .x7 rs imm))=some (s.setPC (s.pc+signExtend13 imm)) := by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,BitVec.ult,ge]

end ShrincsGolfCandidate.V3Window
