import ShrincsGolfCandidate.Enum15.Full.Gate16.ProbeLoop
import Init.Data.BitVec.Lemmas
import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
abbrev radix64 : Nat := 18446744073709551616

def flagLT (a b : Word) : Word := if a.ult b then 1#64 else 0#64
def minusHi (ah al bh bl : Word) : Word := ah-bh-flagLT al bl
def plusHi (ah al bh bl : Word) : Word := ah+bh+flagLT (al+bl) al

theorem limb_bound (x : Word) : x.toNat<radix64 := x.isLt

theorem minus_wide (ah al bh bl : Word) (le : wide bh bl ≤ wide ah al) :
    wide (minusHi ah al bh bl) (al-bl)=wide ah al-wide bh bl := by
  have a := limb_bound ah;have b := limb_bound al;have c := limb_bound bh;have d := limb_bound bl
  dsimp only [radix64] at a b c d
  unfold wide at le ⊢
  by_cases borrow : al.toNat<bl.toNat
  · have f : flagLT al bl=1#64 := by simp [flagLT,BitVec.ult,borrow]
    have high : bh.toNat<ah.toNat := by omega
    unfold minusHi;rw [f]
    simp only [BitVec.toNat_sub]
    change (((2^64-1+(2^64-bh.toNat+ah.toNat)%2^64)%2^64)*18446744073709551616 + (2^64-bl.toNat+al.toNat)%2^64)=_
    omega
  · have f : flagLT al bl=0#64 := by simp [flagLT,BitVec.ult,borrow]
    have high : bh.toNat≤ah.toNat := by omega
    unfold minusHi;rw [f,BitVec.sub_zero]
    simp only [BitVec.toNat_sub]
    omega

theorem plus_wide_mod (ah al bh bl : Word) :
    wide (plusHi ah al bh bl) (al+bl)=(wide ah al + wide bh bl) % (radix64*radix64) := by
  have a := limb_bound ah;have b := limb_bound al;have c := limb_bound bh;have d := limb_bound bl
  have lh : (al+bl).toNat=(al.toNat+bl.toNat)%radix64 := rfl
  dsimp only [radix64] at a b c d lh ⊢
  have one : (1#64).toNat=1 := rfl
  unfold wide plusHi
  by_cases carry : (al+bl).toNat<al.toNat
  · have flg : flagLT (al+bl) al=1#64 := by simp only [flagLT,BitVec.ult,decide_eq_true_eq,if_pos carry]
    rw [flg];simp only [BitVec.toNat_add,one]
    omega
  · have flg : flagLT (al+bl) al=0#64 := by simp only [flagLT,BitVec.ult,decide_eq_true_eq,if_neg carry]
    rw [flg,BitVec.add_zero];simp only [BitVec.toNat_add]
    omega

theorem threshold_wide (ah al rh rl : Word) (live : wide rh rl < wide ah al) :
    wide (plusHi ah al (~~~rh) (~~~rl)) (al + ~~~rl) = wide ah al - 1 - wide rh rl := by
  rw [plus_wide_mod]
  have b0 := limb_bound ah;have b1 := limb_bound al;have b2 := limb_bound rh;have b3 := limb_bound rl
  dsimp only [radix64] at b0 b1 b2 b3 ⊢
  unfold wide at live ⊢
  simp only [BitVec.toNat_not]
  omega

theorem wide_injective {ah al bh bl : Word} (h : wide ah al=wide bh bl) : ah=bh ∧ al=bl := by
  have a := limb_bound al;have b := limb_bound bl;dsimp only [radix64] at a b;unfold wide at h
  exact ⟨BitVec.eq_of_toNat_eq (by omega),BitVec.eq_of_toNat_eq (by omega)⟩

end ShrincsGolfCandidate.Enum15.Full.Gate16
