import ShrincsGolfCandidate.Enum15.Full.Gate16.Paths
import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv

/-- Little-endian unsigned interpretation of the two consecutive LD results. -/
def wide (hi lo : Word) : Nat := hi.toNat * 18446744073709551616 + lo.toNat

theorem wide_lt (th tl hi lo : Word) :
    wide th tl < wide hi lo ↔ th.toNat < hi.toNat ∨ (hi=th ∧ tl.toNat < lo.toNat) := by
  have h1 := tl.isLt; have h2 := lo.isLt
  change tl.toNat < 18446744073709551616 at h1
  change lo.toNat < 18446744073709551616 at h2
  have hor : hi=th ↔ hi.toNat=th.toNat := ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
  rw [hor];unfold wide; omega

/-- From the address of a valid cell, the actual verifier chooses exactly the strict threshold
branch. This includes equality on both limbs. No hash or memory write occurs. -/
theorem compare_prefix_cell (d : List Byte) (s : MachineState) (addr hi lo th tl : Word)
    (pc : s.pc=0x285c#64) (ha : s.getReg .x1=addr)
    (ht : s.getReg .x24=th) (hl : s.getReg .x23=tl)
    (vh : accessValid (addr+8) 8=true) (vl : accessValid addr 8=true)
    (mh : s.getMem (addr+8)=hi) (ml : s.getMem addr=lo) :
    ∃ t k, Steps (verifyImage d) s k k t ∧ k≤7 ∧ probeFrame s t ∧
      (if wide th tl < wide hi lo then t.pc=0x283c#64 ∧ t.getReg .x1=1#64
       else t.pc=0x286c#64 ∧ t.getReg .x1=0#64 ∧ k≤5) := by
  by_cases he : hi=th
  · by_cases lc : tl.toNat<lo.toNat
    · obtain ⟨t,z,a,b,f⟩ := tieAbove d s addr hi lo th tl pc ha ht hl vh vl mh ml ⟨he,lc⟩
      refine ⟨t,7,z,by decide,f,?_⟩
      rw [if_pos ((wide_lt ..).2 (Or.inr ⟨he,lc⟩))];exact ⟨a,b⟩
    · obtain ⟨t,z,a,b,f⟩ := tieAtOrBelow d s addr hi lo th tl pc ha ht hl vh vl mh ml ⟨he,by omega⟩
      have hn : ¬wide th tl<wide hi lo := by rw [wide_lt];simp [he,lc]
      refine ⟨t,5,z,by decide,f,?_⟩;rw [if_neg hn];exact ⟨a,b,by decide⟩
  · by_cases hc : th.toNat<hi.toNat
    · obtain ⟨t,z,a,b,f⟩ := highAbove d s addr hi lo th tl pc ha ht hl vh vl mh ml hc
      refine ⟨t,5,z,by decide,f,?_⟩;rw [if_pos ((wide_lt ..).2 (Or.inl hc))];exact ⟨a,b⟩
    · have ne : hi.toNat ≠ th.toNat := fun e => he (BitVec.eq_of_toNat_eq e)
      obtain ⟨t,z,a,b,f⟩ := highBelow d s addr hi lo th tl pc ha ht hl vh vl mh ml (by omega)
      have hn : ¬wide th tl<wide hi lo := by rw [wide_lt];simp [he,hc]
      refine ⟨t,4,z,by decide,f,?_⟩;rw [if_neg hn];exact ⟨a,b,by decide⟩
end ShrincsGolfCandidate.Enum15.Full.Gate16
