import ShrincsGolfCandidate.SeedStream.DigitFetch
import ShrincsGolfCandidate.SeedStream.Steps

namespace ShrincsGolfCandidate.SeedStream
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 8192

abbrev lo (s : MachineState) := s.getReg .x6
abbrev hi (s : MachineState) := s.getReg .x7
abbrev acc (s : MachineState) := s.getReg .x8
abbrev radix (s : MachineState) := s.getReg .x16
def qlo (s : MachineState) := rv64_divu (lo s) (radix s)
def qhi (s : MachineState) := rv64_divu (hi s) (radix s)
def rlo (s : MachineState) := rv64_remu (lo s) (radix s)
def rhi (s : MachineState) := rv64_remu (hi s) (radix s)
def more (s : MachineState) : Bool := ((qlo s ||| qhi s) != 0#64)

def d1 (s : MachineState) := (s.setReg .x9 (rlo s)).setPC 10796#64
def d2 (s : MachineState) := ((d1 s).setReg .x8 (acc s+rlo s)).setPC 10800#64
def d3 (s : MachineState) := ((d2 s).setReg .x6 (qlo s)).setPC 10804#64
def d4 (s : MachineState) := ((d3 s).setReg .x9 (rhi s)).setPC 10808#64
def d5 (s : MachineState) := ((d4 s).setReg .x8 (acc s+rlo s+rhi s)).setPC 10812#64
def d6 (s : MachineState) := ((d5 s).setReg .x7 (qhi s)).setPC 10816#64
def d7 (s : MachineState) := ((d6 s).setReg .x9 (qlo s ||| qhi s)).setPC 10820#64
def nextDigit (s : MachineState) := (d7 s).setPC (if more s then 10792#64 else 10824#64)

theorem digit_round (s : MachineState) (p : s.pc=10792#64) : Steps verify s 8 20 (nextDigit s) := by
  have one : ordinaryStep s (.base (.REMU .x9 .x6 .x16))=some (d1 s) := by
    change some ((s.setReg .x9 (rlo s)).setPC (s.pc+4))=_
    rw [p]; rfl
  have br : ordinaryStep (d7 s) (.base (.BNE .x9 .x0 8164#13))=some (nextDigit s) := by
    change some (if more s then (d7 s).setPC (10820#64+signExtend13 8164#13) else (d7 s).setPC (10820#64+4))=_
    unfold nextDigit
    cases eq : more s <;> rfl
  refine Steps.step (digit_fetch_1674 s p) one (k:=7) (c:=16) ?_
  refine Steps.step (digit_fetch_1675 (d1 s) rfl) (by rfl) (k:=6) (c:=15) ?_
  refine Steps.step (digit_fetch_1676 (d2 s) rfl) (by rfl) (k:=5) (c:=11) ?_
  refine Steps.step (digit_fetch_1677 (d3 s) rfl) (by rfl) (k:=4) (c:=7) ?_
  refine Steps.step (digit_fetch_1678 (d4 s) rfl) (by rfl) (k:=3) (c:=6) ?_
  refine Steps.step (digit_fetch_1679 (d5 s) rfl) (by rfl) (k:=2) (c:=2) ?_
  refine Steps.step (digit_fetch_1680 (d6 s) rfl) (by rfl) (k:=1) (c:=1) ?_
  refine Steps.step (digit_fetch_1681 (d7 s) rfl) br (k:=0) (c:=0) ?_
  exact Steps.refl _

theorem digit_after (s : MachineState) :
    lo (nextDigit s)=qlo s ∧ hi (nextDigit s)=qhi s ∧ radix (nextDigit s)=radix s ∧
    acc (nextDigit s)=acc s+rlo s+rhi s ∧ (nextDigit s).getReg .x17=s.getReg .x17 ∧
    (∀ a, (nextDigit s).getMem a=s.getMem a) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem digit_branch (s : MachineState) : (nextDigit s).pc =
    (if more s then 10792#64 else 10824#64) := rfl

theorem digit_done_iff (s : MachineState) : more s = false ↔ qlo s=0#64 ∧ qhi s=0#64 := by
  simp [more,BitVec.or_eq_zero_iff]

theorem digit_quotients (s : MachineState) (nz : radix s ≠ 0#64) :
    (qlo s).toNat=(lo s).toNat/(radix s).toNat ∧ (qhi s).toNat=(hi s).toNat/(radix s).toNat := by
  simp [qlo,qhi,rv64_divu,nz,BitVec.toNat_udiv]

theorem digit_remainders (s : MachineState) (nz : radix s ≠ 0#64) :
    (rlo s).toNat=(lo s).toNat%(radix s).toNat ∧ (rhi s).toNat=(hi s).toNat%(radix s).toNat := by
  simp [rlo,rhi,rv64_remu,nz,BitVec.toNat_umod]

end ShrincsGolfCandidate.SeedStream
