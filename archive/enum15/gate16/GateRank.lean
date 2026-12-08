import ShrincsGolfCandidate.Enum15.Full.Gate16.PathrankBelowLo
import ShrincsGolfCandidate.Enum15.Full.Gate16.PathrankAtLeastLo
import ShrincsGolfCandidate.Enum15.Full.Gate16.PathrankBelowHi
import ShrincsGolfCandidate.Enum15.Full.Gate16.PathrankAboveHi
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv

def ordinaryPC (s : MachineState) : Word :=
  if wide (s.getReg .x31) (s.getReg .x10) < wide (s.getReg .x25) (s.getReg .x24)
  then 0x2818#64 else 0x27d4#64

/-- The signer's residual rank is compared to the mass of all ordinary buckets. The
three instructions take the same number of cycles whether or not the high limbs agree. -/
theorem rank_branch (d : List Byte) (s : MachineState) (pc : s.pc=0x27c8#64) :
    ∃ t, Steps (verifyImage d) s 3 3 t ∧ t.pc=ordinaryPC s ∧ t.mem=s.mem ∧
      ∀ r : Reg, r≠.x26 → t.getReg r=s.getReg r := by
  by_cases eq : s.getReg .x31=s.getReg .x25
  · by_cases lt : (s.getReg .x10).toNat<(s.getReg .x24).toNat
    · have first : rankBelowLo27c8Guard s=true := by simp [rankBelowLo27c8Guard,eq]
      have cmp : rankBelowLo2814Guard s=false := by simp [rankBelowLo2814Guard,rankBelowLo2810V,flagLT,BitVec.ult,lt]
      have test : wide (s.getReg .x31) (s.getReg .x10)<wide (s.getReg .x25) (s.getReg .x24) := by
        exact (wide_lt ..).mpr (Or.inr ⟨eq.symm,lt⟩)
      refine ⟨rankBelowLoEnd s,rankBelowLo_steps d s pc first cmp,?_,rfl,?_⟩
      · unfold ordinaryPC;rw [if_pos test];rfl
      · intro r h;cases r <;> first | rfl | contradiction
    · have first : rankAtLeastLo27c8Guard s=true := by simp [rankAtLeastLo27c8Guard,eq]
      have cmp : rankAtLeastLo2814Guard s=true := by simp [rankAtLeastLo2814Guard,rankAtLeastLo2810V,flagLT,BitVec.ult,lt]
      have test : ¬wide (s.getReg .x31) (s.getReg .x10)<wide (s.getReg .x25) (s.getReg .x24) := by
        rw [wide_lt];simp [eq,lt]
      refine ⟨rankAtLeastLoEnd s,rankAtLeastLo_steps d s pc first cmp,?_,rfl,?_⟩
      · unfold ordinaryPC;rw [if_neg test];rfl
      · intro r h;cases r <;> first | rfl | contradiction
  · by_cases lt : (s.getReg .x31).toNat<(s.getReg .x25).toNat
    · have first : rankBelowHi27c8Guard s=false := by simp [rankBelowHi27c8Guard,eq]
      have cmp : rankBelowHi27d0Guard s=true := by simp [rankBelowHi27d0Guard,rankBelowHi27ccV,flagLT,BitVec.ult,lt]
      have test : wide (s.getReg .x31) (s.getReg .x10)<wide (s.getReg .x25) (s.getReg .x24) := by
        exact (wide_lt ..).mpr (Or.inl lt)
      refine ⟨rankBelowHiEnd s,rankBelowHi_steps d s pc first cmp,?_,rfl,?_⟩
      · unfold ordinaryPC;rw [if_pos test];rfl
      · intro r h;cases r <;> first | rfl | contradiction
    · have first : rankAboveHi27c8Guard s=false := by simp [rankAboveHi27c8Guard,eq]
      have cmp : rankAboveHi27d0Guard s=false := by simp [rankAboveHi27d0Guard,rankAboveHi27ccV,flagLT,BitVec.ult,lt]
      have test : ¬wide (s.getReg .x31) (s.getReg .x10)<wide (s.getReg .x25) (s.getReg .x24) := by
        rw [wide_lt];simp [lt,Ne.symm eq]
      refine ⟨rankAboveHiEnd s,rankAboveHi_steps d s pc first cmp,?_,rfl,?_⟩
      · unfold ordinaryPC;rw [if_neg test];rfl
      · intro r h;cases r <;> first | rfl | contradiction
end ShrincsGolfCandidate.Enum15.Full.Gate16
