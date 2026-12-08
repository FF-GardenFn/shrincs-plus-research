import ShrincsGolfCandidate.BgsCompact190.RankPrefix

namespace ShrincsGolfCandidate.BgsCompact190.RankGate
open RiscvZkvm.Rv64 ShrincsGolf.Riscv
set_option maxRecDepth 8192

private theorem join {im : Image} {s t u : MachineState} {k c m d : Nat}
    (p : Steps im s k c t) (q : Steps im t m d u) : Steps im s (k+m) (c+d) u := by
  induction p with
  | refl => simpa only [Nat.zero_add] using q
  | step hf hs _ ih =>
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.step hf hs (ih q)

def legal (s : MachineState) := (t12 s).setPC 7448#64
def bad0 (s : MachineState) := (t12 s).setPC 7952#64
def bad1 (s : MachineState) := ((bad0 s).setReg .x5 1#64).setPC 7956#64
def stopped (s : MachineState) := ((bad1 s).setReg .x10 1#64).setPC 7960#64

theorem fits_steps (s : MachineState) (pc : s.pc=4096#64) (h : (regRank s).toNat<120528) :
    Steps verify s 13 13 (legal s) := by
  have yes : BitVec.ult (regRank s) 120528#64 = true := by
    change decide ((regRank s).toNat<120528)=true; simp [h]
  have hb : ordinaryStep (t12 s) (.base (.BGEU .x19 .x29 508#13))=some (legal s) := by
    change some (if ¬BitVec.ult (regRank s) 120528#64 then (t12 s).setPC (7444#64+signExtend13 508#13)
      else (t12 s).setPC (7444#64+4#64))=_
    rw [yes]; rfl
  exact join (read_prefix s pc) (Steps.step (at837 _ rfl) hb (Steps.refl _))

theorem bad_steps (s : MachineState) (pc : s.pc=4096#64) (h : 120528≤(regRank s).toNat) :
    Steps verify s 15 15 (stopped s) := by
  have no : BitVec.ult (regRank s) 120528#64 = false := by
    change decide ((regRank s).toNat<120528)=false; simp [Nat.not_lt.mpr h]
  have hb : ordinaryStep (t12 s) (.base (.BGEU .x19 .x29 508#13))=some (bad0 s) := by
    change some (if ¬BitVec.ult (regRank s) 120528#64 then (t12 s).setPC (7444#64+signExtend13 508#13)
      else (t12 s).setPC (7444#64+4#64))=_
    rw [no]; rfl
  have h1 : ordinaryStep (bad0 s) (.base (.ADDI .x5 .x0 1#12))=some (bad1 s) := rfl
  have h2 : ordinaryStep (bad1 s) (.base (.ADDI .x10 .x0 1#12))=some (stopped s) := rfl
  exact join (read_prefix s pc) (Steps.step (at837 _ rfl) hb
    (Steps.step (at964 _ rfl) h1 (Steps.step (at965 _ rfl) h2 (Steps.refl _))))

/-- Weakest wire-loading assumptions used here: three bytes at their actual ABI addresses.
All remaining RAM, input bytes, stack and incoming registers are arbitrary. -/
structure LastBytes (s : MachineState) (x : Short) : Prop where
  a : s.getByte 3058#64 = x.extractLsb' 23824 8
  b : s.getByte 3059#64 = x.extractLsb' 23832 8
  c : s.getByte 3060#64 = x.extractLsb' 23840 8

theorem from_wire (s : MachineState) (x : Short) (mem : LastBytes s x) :
    regRank s = (smallFields.to x).1.zeroExtend 64 := by
  unfold regRank; rw [mem.a,mem.b,mem.c]; exact rank_of_three_bytes x

theorem nat_from_wire (s : MachineState) (x : Short) (mem : LastBytes s x) :
    (regRank s).toNat = (smallFields.to x).1.toNat := by
  rw [from_wire s x mem]
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (smallFields.to x).1.isLt (by decide))

theorem legal_wire (s : MachineState) (x : Short) (mem : LastBytes s x) (pc : s.pc=4096#64)
    (good : (smallFields.to x).1.toNat<120528) :
    Steps verify s 13 13 (legal s) ∧ (legal s).pc=7448#64 ∧
    (legal s).getReg .x19=(smallFields.to x).1.zeroExtend 64 ∧
    ∀ a, (legal s).getMem a=s.getMem a := by
  refine ⟨fits_steps s pc (by rw [nat_from_wire s x mem]; exact good),rfl,?_,fun _ => rfl⟩
  exact from_wire s x mem

theorem rejected_wire (s : MachineState) (x : Short) (mem : LastBytes s x) (pc : s.pc=4096#64)
    (bad : 120528≤(smallFields.to x).1.toNat) :
    Steps verify s 15 15 (stopped s) ∧ fetch verify (stopped s)=some (.base .ECALL) ∧
      (stopped s).getReg .x5=1#64 ∧ (stopped s).getReg .x10=1#64 ∧
      ∀ a, (stopped s).getMem a=s.getMem a := by
  exact ⟨bad_steps s pc (by rw [nat_from_wire s x mem]; exact bad),at966 _ rfl,rfl,rfl,fun _ => rfl⟩

end ShrincsGolfCandidate.BgsCompact190.RankGate
