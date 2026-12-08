prelude
import Concentration

namespace FixedSumCoverage
def U : Nat := 2^128
set_option maxRecDepth 4096
/- Exact integer checks for the alternative concentration proof. Bounds on
   actual game events and the independence condition are not assumed here. -/
theorem dose_mean : 16*204956838785 < 3*2^40 := by decide
theorem dose_log_two :
    24*200^4 + 24*139*200^3 + 12*139^2*200^2 + 4*139^3*200 + 139^4 > 2*24*200^4 := by decide
theorem dose_differences :
    2*B^2*200 > 145*139*80^2*2^40*(4^8-3^8)^2 := by decide
theorem dose_bins :
    6*B < 65536*denom 5 ∧ B^32 * 2^181 < (denom 7)^32 * fact 32 ∧
    B*2^134 < denom 22 := by decide
theorem dose_volume : 4*(B+5*(65536*6^8+32*21^8)) < 5*B := by decide
theorem dose_union : 3+2^(145-134) < 2^(145-133) := by decide

/-- Clear denominators by 32 U². Class counts and a reserved honest query may
    depend on the realized transcript; the inequality holds pointwise. A proof
    that each real event actually earns its stated class rate is still needed. -/
theorem combined_charge (privateCalls digests nodes hidden Q : Nat)
    (hh : hidden≤nodes) (paid : privateCalls+digests+nodes+1≤Q) :
    32*privateCalls+(40*U)*digests+(32*U)*(nodes+hidden)+U ≤ (64*U)*Q := by
  have priv : 32*privateCalls ≤ (64*U)*privateCalls := Nat.mul_le_mul_right privateCalls (by decide)
  have dig : (40*U)*digests ≤ (64*U)*digests := Nat.mul_le_mul_right digests (by decide)
  have nd1 := Nat.mul_le_mul_left (32*U) (Nat.add_le_add_left hh nodes)
  have nd2 : (32*U)*(nodes+nodes)=(64*U)*nodes := by
    rw [Nat.mul_add,←Nat.add_mul]
    rfl
  have nd : (32*U)*(nodes+hidden) ≤ (64*U)*nodes := nd2 ▸ nd1
  have one : U ≤ (64*U)*1 := by decide
  have together := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add priv dig) nd) one
  rw [←Nat.mul_add,←Nat.mul_add,←Nat.mul_add] at together
  exact Nat.le_trans together (Nat.mul_le_mul_left (64*U) paid)

end FixedSumCoverage
#print axioms FixedSumCoverage.dose_mean
#print axioms FixedSumCoverage.dose_log_two
#print axioms FixedSumCoverage.dose_differences
#print axioms FixedSumCoverage.dose_bins
#print axioms FixedSumCoverage.dose_volume
#print axioms FixedSumCoverage.dose_union
#print axioms FixedSumCoverage.combined_charge
