import ShrincsGolfCandidate.Window42.RetryBase
import Init.Omega

namespace ShrincsGolfCandidate.Window42.Retry
open RiscvZkvm.Rv64

theorem low_nat (s : MachineState) (k : Nat) :
    (low s k).toNat=((header s).toNat/2^k)%8 := by
  unfold low
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

/-- All bits below and above the three-bit field are preserved, including at the maximum
64-bit header. The guard is the exact guard used by the fetched RV branch. -/
theorem message_bounded_increment (s : MachineState) (more : low s 32 ≠ 7#64) :
    let a := (header s).toNat
    let b := (header s + (1#64 <<< 32)).toNat
    b % 4294967296 = a % 4294967296 ∧ b / 34359738368 = a / 34359738368 ∧
      (b / 4294967296) % 8 = (a / 4294967296) % 8 + 1 := by
  have bad : (low s 32).toNat ≠ 7 := fun e => more (BitVec.eq_of_toNat_eq e)
  rw [low_nat] at bad
  have fit := (header s).isLt
  let a := (header s).toNat
  change a < 18446744073709551616 at fit
  change (a / 4294967296) % 8 ≠ 7 at bad
  change (((header s + (1#64 <<< 32)).toNat) % 4294967296 = a % 4294967296) ∧ _
  rw [BitVec.toNat_add]
  change (a+4294967296)%18446744073709551616%4294967296=a%4294967296 ∧
    (a+4294967296)%18446744073709551616/34359738368=a/34359738368 ∧
    ((a+4294967296)%18446744073709551616/4294967296)%8=(a/4294967296)%8+1
  omega

theorem wots_bounded_increment (s : MachineState) (more : low s 24 ≠ 7#64) :
    let a := (header s).toNat
    let b := (header s + (1#64 <<< 24)).toNat
    b % 16777216 = a % 16777216 ∧ b / 134217728 = a / 134217728 ∧
      (b / 16777216) % 8 = (a / 16777216) % 8 + 1 := by
  have bad : (low s 24).toNat ≠ 7 := fun e => more (BitVec.eq_of_toNat_eq e)
  rw [low_nat] at bad
  have fit := (header s).isLt
  let a := (header s).toNat
  change a < 18446744073709551616 at fit
  change (a / 16777216) % 8 ≠ 7 at bad
  change (((header s + (1#64 <<< 24)).toNat) % 16777216 = a % 16777216) ∧ _
  rw [BitVec.toNat_add]
  change (a+16777216)%18446744073709551616%16777216=a%16777216 ∧
    (a+16777216)%18446744073709551616/134217728=a/134217728 ∧
    ((a+16777216)%18446744073709551616/16777216)%8=(a/16777216)%8+1
  omega

end ShrincsGolfCandidate.Window42.Retry
