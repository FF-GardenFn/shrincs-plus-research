import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals7

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck7
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals7

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_58 : WeightOK 16 58 (p.getD 58 0) = true := by decide +kernel
theorem a_58 : WeightOK 2 58 (a.getD 58 0) = true := by decide +kernel
theorem eL_58 : f5TermLOK 58 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_58 : f5TermGOK 58 (endsG.getD 0 0) = true := by decide +kernel
private def kG_58 : Nat → Bool := fun i => f5FastKG 58 i p rowG_58 colG_58
private theorem ckG_58_0 : rangeCheck 0 10 kG_58 = true := by decide +kernel
private theorem ckG_58_1 : rangeCheck 10 10 kG_58 = true := by decide +kernel
private theorem ckG_58_2 : rangeCheck 20 10 kG_58 = true := by decide +kernel
private theorem ckG_58_3 : rangeCheck 30 10 kG_58 = true := by decide +kernel
private theorem ckG_58_4 : rangeCheck 40 10 kG_58 = true := by decide +kernel
private theorem ckG_58_5 : rangeCheck 50 9 kG_58 = true := by decide +kernel
private theorem ckG_58_m_20 : rangeCheck 0 20 kG_58 = true := concatenate 0 10 10 ckG_58_0 ckG_58_1
private theorem ckG_58_m_30 : rangeCheck 0 30 kG_58 = true := concatenate 0 20 10 ckG_58_m_20 ckG_58_2
private theorem ckG_58_m_40 : rangeCheck 0 40 kG_58 = true := concatenate 0 30 10 ckG_58_m_30 ckG_58_3
private theorem ckG_58_m_50 : rangeCheck 0 50 kG_58 = true := concatenate 0 40 10 ckG_58_m_40 ckG_58_4
private theorem ckG_58_m_59 : rangeCheck 0 59 kG_58 = true := concatenate 0 50 9 ckG_58_m_50 ckG_58_5
theorem kG_58_ok : ∀ i ≤ 58, f5FastKG 58 i p rowG_58 colG_58 = true :=
  fun i hi => checked_range ckG_58_m_59 (by omega) (by omega)
private def kGL_58 : Nat → Bool := fun i => f5FastKGL false 58 i p rowGL_58 colGL_58
private theorem ckGL_58_0 : rangeCheck 0 10 kGL_58 = true := by decide +kernel
private theorem ckGL_58_1 : rangeCheck 10 10 kGL_58 = true := by decide +kernel
private theorem ckGL_58_2 : rangeCheck 20 10 kGL_58 = true := by decide +kernel
private theorem ckGL_58_3 : rangeCheck 30 10 kGL_58 = true := by decide +kernel
private theorem ckGL_58_4 : rangeCheck 40 10 kGL_58 = true := by decide +kernel
private theorem ckGL_58_5 : rangeCheck 50 9 kGL_58 = true := by decide +kernel
private theorem ckGL_58_m_20 : rangeCheck 0 20 kGL_58 = true := concatenate 0 10 10 ckGL_58_0 ckGL_58_1
private theorem ckGL_58_m_30 : rangeCheck 0 30 kGL_58 = true := concatenate 0 20 10 ckGL_58_m_20 ckGL_58_2
private theorem ckGL_58_m_40 : rangeCheck 0 40 kGL_58 = true := concatenate 0 30 10 ckGL_58_m_30 ckGL_58_3
private theorem ckGL_58_m_50 : rangeCheck 0 50 kGL_58 = true := concatenate 0 40 10 ckGL_58_m_40 ckGL_58_4
private theorem ckGL_58_m_59 : rangeCheck 0 59 kGL_58 = true := concatenate 0 50 9 ckGL_58_m_50 ckGL_58_5
theorem kGL_58_ok : ∀ i ≤ 58, f5FastKGL false 58 i p rowGL_58 colGL_58 = true :=
  fun i hi => checked_range ckGL_58_m_59 (by omega) (by omega)
private def k0_58 : Nat → Bool := fun i => f5FastKGL true 58 i p row0_58 col0_58
private theorem ck0_58_0 : rangeCheck 0 10 k0_58 = true := by decide +kernel
private theorem ck0_58_1 : rangeCheck 10 10 k0_58 = true := by decide +kernel
private theorem ck0_58_2 : rangeCheck 20 10 k0_58 = true := by decide +kernel
private theorem ck0_58_3 : rangeCheck 30 10 k0_58 = true := by decide +kernel
private theorem ck0_58_4 : rangeCheck 40 10 k0_58 = true := by decide +kernel
private theorem ck0_58_5 : rangeCheck 50 9 k0_58 = true := by decide +kernel
private theorem ck0_58_m_20 : rangeCheck 0 20 k0_58 = true := concatenate 0 10 10 ck0_58_0 ck0_58_1
private theorem ck0_58_m_30 : rangeCheck 0 30 k0_58 = true := concatenate 0 20 10 ck0_58_m_20 ck0_58_2
private theorem ck0_58_m_40 : rangeCheck 0 40 k0_58 = true := concatenate 0 30 10 ck0_58_m_30 ck0_58_3
private theorem ck0_58_m_50 : rangeCheck 0 50 k0_58 = true := concatenate 0 40 10 ck0_58_m_40 ck0_58_4
private theorem ck0_58_m_59 : rangeCheck 0 59 k0_58 = true := concatenate 0 50 9 ck0_58_m_50 ck0_58_5
theorem k0_58_ok : ∀ i ≤ 58, f5FastKGL true 58 i p row0_58 col0_58 = true :=
  fun i hi => checked_range ck0_58_m_59 (by omega) (by omega)
theorem p_59 : WeightOK 16 59 (p.getD 59 0) = true := by decide +kernel
theorem a_59 : WeightOK 2 59 (a.getD 59 0) = true := by decide +kernel
theorem eL_59 : f5TermLOK 59 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_59 : f5TermGOK 59 (endsG.getD 0 0) = true := by decide +kernel
private def kG_59 : Nat → Bool := fun i => f5FastKG 59 i p rowG_59 colG_59
private theorem ckG_59_0 : rangeCheck 0 10 kG_59 = true := by decide +kernel
private theorem ckG_59_1 : rangeCheck 10 10 kG_59 = true := by decide +kernel
private theorem ckG_59_2 : rangeCheck 20 10 kG_59 = true := by decide +kernel
private theorem ckG_59_3 : rangeCheck 30 10 kG_59 = true := by decide +kernel
private theorem ckG_59_4 : rangeCheck 40 10 kG_59 = true := by decide +kernel
private theorem ckG_59_5 : rangeCheck 50 10 kG_59 = true := by decide +kernel
private theorem ckG_59_m_20 : rangeCheck 0 20 kG_59 = true := concatenate 0 10 10 ckG_59_0 ckG_59_1
private theorem ckG_59_m_30 : rangeCheck 0 30 kG_59 = true := concatenate 0 20 10 ckG_59_m_20 ckG_59_2
private theorem ckG_59_m_40 : rangeCheck 0 40 kG_59 = true := concatenate 0 30 10 ckG_59_m_30 ckG_59_3
private theorem ckG_59_m_50 : rangeCheck 0 50 kG_59 = true := concatenate 0 40 10 ckG_59_m_40 ckG_59_4
private theorem ckG_59_m_60 : rangeCheck 0 60 kG_59 = true := concatenate 0 50 10 ckG_59_m_50 ckG_59_5
theorem kG_59_ok : ∀ i ≤ 59, f5FastKG 59 i p rowG_59 colG_59 = true :=
  fun i hi => checked_range ckG_59_m_60 (by omega) (by omega)
private def kGL_59 : Nat → Bool := fun i => f5FastKGL false 59 i p rowGL_59 colGL_59
private theorem ckGL_59_0 : rangeCheck 0 10 kGL_59 = true := by decide +kernel
private theorem ckGL_59_1 : rangeCheck 10 10 kGL_59 = true := by decide +kernel
private theorem ckGL_59_2 : rangeCheck 20 10 kGL_59 = true := by decide +kernel
private theorem ckGL_59_3 : rangeCheck 30 10 kGL_59 = true := by decide +kernel
private theorem ckGL_59_4 : rangeCheck 40 10 kGL_59 = true := by decide +kernel
private theorem ckGL_59_5 : rangeCheck 50 10 kGL_59 = true := by decide +kernel
private theorem ckGL_59_m_20 : rangeCheck 0 20 kGL_59 = true := concatenate 0 10 10 ckGL_59_0 ckGL_59_1
private theorem ckGL_59_m_30 : rangeCheck 0 30 kGL_59 = true := concatenate 0 20 10 ckGL_59_m_20 ckGL_59_2
private theorem ckGL_59_m_40 : rangeCheck 0 40 kGL_59 = true := concatenate 0 30 10 ckGL_59_m_30 ckGL_59_3
private theorem ckGL_59_m_50 : rangeCheck 0 50 kGL_59 = true := concatenate 0 40 10 ckGL_59_m_40 ckGL_59_4
private theorem ckGL_59_m_60 : rangeCheck 0 60 kGL_59 = true := concatenate 0 50 10 ckGL_59_m_50 ckGL_59_5
theorem kGL_59_ok : ∀ i ≤ 59, f5FastKGL false 59 i p rowGL_59 colGL_59 = true :=
  fun i hi => checked_range ckGL_59_m_60 (by omega) (by omega)
private def k0_59 : Nat → Bool := fun i => f5FastKGL true 59 i p row0_59 col0_59
private theorem ck0_59_0 : rangeCheck 0 10 k0_59 = true := by decide +kernel
private theorem ck0_59_1 : rangeCheck 10 10 k0_59 = true := by decide +kernel
private theorem ck0_59_2 : rangeCheck 20 10 k0_59 = true := by decide +kernel
private theorem ck0_59_3 : rangeCheck 30 10 k0_59 = true := by decide +kernel
private theorem ck0_59_4 : rangeCheck 40 10 k0_59 = true := by decide +kernel
private theorem ck0_59_5 : rangeCheck 50 10 k0_59 = true := by decide +kernel
private theorem ck0_59_m_20 : rangeCheck 0 20 k0_59 = true := concatenate 0 10 10 ck0_59_0 ck0_59_1
private theorem ck0_59_m_30 : rangeCheck 0 30 k0_59 = true := concatenate 0 20 10 ck0_59_m_20 ck0_59_2
private theorem ck0_59_m_40 : rangeCheck 0 40 k0_59 = true := concatenate 0 30 10 ck0_59_m_30 ck0_59_3
private theorem ck0_59_m_50 : rangeCheck 0 50 k0_59 = true := concatenate 0 40 10 ck0_59_m_40 ck0_59_4
private theorem ck0_59_m_60 : rangeCheck 0 60 k0_59 = true := concatenate 0 50 10 ck0_59_m_50 ck0_59_5
theorem k0_59_ok : ∀ i ≤ 59, f5FastKGL true 59 i p row0_59 col0_59 = true :=
  fun i hi => checked_range ck0_59_m_60 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck7
