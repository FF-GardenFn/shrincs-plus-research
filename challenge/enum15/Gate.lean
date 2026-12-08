import ShrincsGolfCandidate.Enum15.GateFetch
import ShrincsGolfCandidate.Enum15.Steps
import Init.Data.BitVec.Lemmas

namespace ShrincsGolfCandidate.Enum15
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def carryReg (s : MachineState) : Word := (s.getReg .x11 <<< 49) >>> 49
def b1 (s : MachineState) := (s.setReg .x14 (s.getReg .x11 <<< 49)).setPC 0x1128#64
def b2 (s : MachineState) := ((b1 s).setReg .x15 32768#64).setPC 0x112c#64
def b3 (s : MachineState) := ((b2 s).setReg .x14 (carryReg s)).setPC 0x1130#64
def b4 (s : MachineState) := (b3 s).setPC 0x1134#64
def b5 (s : MachineState) := (b4 s).setPC 0x1138#64
def b6 (s : MachineState) := ((b5 s).setReg .x10 0#64).setPC 0x113c#64
def missResult (s : MachineState) := (b6 s).setPC ((s.getReg .x1) &&& ~~~1#64)

theorem carry_is_low15 (s : MachineState) : carryReg s = ((s.getReg .x11).setWidth 15).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [carryReg,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem gate_chain {im : Image} {s t u : MachineState} {n c k d : Nat}
    (p : Steps im s n c t) (q : Steps im t k d u) : Steps im s (n+k) (c+d) u := by
  induction p with
  | refl => simpa only [Nat.zero_add] using q
  | step f h _ ih =>
    simpa only [Nat.succ_add,Nat.add_succ,Nat.add_assoc,Nat.add_zero] using Steps.step f h (ih q)

theorem gate_prefix (data : List Byte) (s : MachineState) (p : s.pc=0x1124#64) :
    Steps (component data) s 3 3 (b3 s) := by
  have one : ordinaryStep s (.base (.SLLI .x14 .x11 49#6))=some (b1 s) := by
    change some ((s.setReg .x14 (s.getReg .x11 <<< 49)).setPC (s.pc+4))=_
    rw [p];rfl
  refine Steps.step (gate_fetch_73 data s p) one (k:=2) (c:=2) ?_
  refine Steps.step (gate_fetch_74 data (b1 s) rfl) (by rfl) (k:=1) (c:=1) ?_
  exact Steps.step (gate_fetch_75 data (b2 s) rfl) (by rfl) (Steps.refl _)

theorem target_public (data : List Byte) (s : MachineState) (p : s.pc=0x1124#64)
    (publicMode : s.getReg .x12=32768#64) :
    Steps (component data) s 4 4 ((b3 s).setPC 0x1140#64) := by
  apply gate_chain (gate_prefix data s p) (k:=1) (d:=1)
  have br : ordinaryStep (b3 s) (.base (.BEQ .x12 .x15 16#13))=some ((b3 s).setPC 0x1140#64) := by
    change some (if s.getReg .x12 == 32768#64 then _ else _)=_
    rw [publicMode];rfl
  exact Steps.step (gate_fetch_76 data (b3 s) rfl) br (Steps.refl _)

theorem fixed_prefix (data : List Byte) (s : MachineState) (p : s.pc=0x1124#64)
    (fixed : s.getReg .x12 ≠ 32768#64) : Steps (component data) s 4 4 (b4 s) := by
  apply gate_chain (gate_prefix data s p) (k:=1) (d:=1)
  have br : ordinaryStep (b3 s) (.base (.BEQ .x12 .x15 16#13))=some (b4 s) := by
    change some (if s.getReg .x12 == 32768#64 then _ else _)=_
    simp only [beq_iff_eq,if_neg fixed];rfl
  exact Steps.step (gate_fetch_76 data (b3 s) rfl) br (Steps.refl _)

theorem target_match (data : List Byte) (s : MachineState) (p : s.pc=0x1124#64)
    (fixed : s.getReg .x12 ≠ 32768#64) (hit : s.getReg .x12=carryReg s) :
    Steps (component data) s 5 5 ((b4 s).setPC 0x1140#64) := by
  apply gate_chain (fixed_prefix data s p fixed) (k:=1) (d:=1)
  have br : ordinaryStep (b4 s) (.base (.BEQ .x12 .x14 12#13))=some ((b4 s).setPC 0x1140#64) := by
    change some (if s.getReg .x12 == carryReg s then _ else _)=_
    simp only [beq_iff_eq,if_pos hit];rfl
  exact Steps.step (gate_fetch_77 data (b4 s) rfl) br (Steps.refl _)

theorem target_miss (data : List Byte) (s : MachineState) (p : s.pc=0x1124#64)
    (fixed : s.getReg .x12 ≠ 32768#64) (miss : s.getReg .x12 ≠ carryReg s) :
    Steps (component data) s 7 7 (missResult s) ∧ (missResult s).getReg .x10=0#64 ∧
    (missResult s).pc=(s.getReg .x1 &&& ~~~1#64) ∧ (∀ a,(missResult s).getMem a=s.getMem a) := by
  refine ⟨?_,rfl,rfl,fun _=>rfl⟩
  apply gate_chain (fixed_prefix data s p fixed) (k:=3) (d:=3)
  have br : ordinaryStep (b4 s) (.base (.BEQ .x12 .x14 12#13))=some (b5 s) := by
    change some (if s.getReg .x12 == carryReg s then _ else _)=_
    simp only [beq_iff_eq,if_neg miss];rfl
  refine Steps.step (gate_fetch_77 data (b4 s) rfl) br (k:=2) (c:=2) ?_
  refine Steps.step (gate_fetch_78 data (b5 s) rfl) (by rfl) (k:=1) (c:=1) ?_
  have ret : ordinaryStep (b6 s) (.base (.JALR .x0 .x1 0#12))=some (missResult s) := by
    change some (((b6 s).setReg .x0 _).setPC ((s.getReg .x1+0#64) &&& ~~~1#64))=_
    rw [BitVec.add_zero];rfl
  exact Steps.step (gate_fetch_79 data (b6 s) rfl) ret (Steps.refl _)

end ShrincsGolfCandidate.Enum15
