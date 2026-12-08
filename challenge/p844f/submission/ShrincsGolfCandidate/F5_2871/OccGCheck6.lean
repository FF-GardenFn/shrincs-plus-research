import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals6

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck6
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals6

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_55 : WeightOK 16 55 (p.getD 55 0) = true := by decide +kernel
theorem a_55 : WeightOK 2 55 (a.getD 55 0) = true := by decide +kernel
theorem eL_55 : f5TermLOK 55 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_55 : f5TermGOK 55 (endsG.getD 0 0) = true := by decide +kernel
private def kG_55 : Nat → Bool := fun i => f5FastKG 55 i p rowG_55 colG_55
private theorem ckG_55_0 : rangeCheck 0 10 kG_55 = true := by decide +kernel
private theorem ckG_55_1 : rangeCheck 10 10 kG_55 = true := by decide +kernel
private theorem ckG_55_2 : rangeCheck 20 10 kG_55 = true := by decide +kernel
private theorem ckG_55_3 : rangeCheck 30 10 kG_55 = true := by decide +kernel
private theorem ckG_55_4 : rangeCheck 40 10 kG_55 = true := by decide +kernel
private theorem ckG_55_5 : rangeCheck 50 6 kG_55 = true := by decide +kernel
private theorem ckG_55_m_20 : rangeCheck 0 20 kG_55 = true := concatenate 0 10 10 ckG_55_0 ckG_55_1
private theorem ckG_55_m_30 : rangeCheck 0 30 kG_55 = true := concatenate 0 20 10 ckG_55_m_20 ckG_55_2
private theorem ckG_55_m_40 : rangeCheck 0 40 kG_55 = true := concatenate 0 30 10 ckG_55_m_30 ckG_55_3
private theorem ckG_55_m_50 : rangeCheck 0 50 kG_55 = true := concatenate 0 40 10 ckG_55_m_40 ckG_55_4
private theorem ckG_55_m_56 : rangeCheck 0 56 kG_55 = true := concatenate 0 50 6 ckG_55_m_50 ckG_55_5
theorem kG_55_ok : ∀ i ≤ 55, f5FastKG 55 i p rowG_55 colG_55 = true :=
  fun i hi => checked_range ckG_55_m_56 (by omega) (by omega)
private def kGL_55 : Nat → Bool := fun i => f5FastKGL false 55 i p rowGL_55 colGL_55
private theorem ckGL_55_0 : rangeCheck 0 10 kGL_55 = true := by decide +kernel
private theorem ckGL_55_1 : rangeCheck 10 10 kGL_55 = true := by decide +kernel
private theorem ckGL_55_2 : rangeCheck 20 10 kGL_55 = true := by decide +kernel
private theorem ckGL_55_3 : rangeCheck 30 10 kGL_55 = true := by decide +kernel
private theorem ckGL_55_4 : rangeCheck 40 10 kGL_55 = true := by decide +kernel
private theorem ckGL_55_5 : rangeCheck 50 6 kGL_55 = true := by decide +kernel
private theorem ckGL_55_m_20 : rangeCheck 0 20 kGL_55 = true := concatenate 0 10 10 ckGL_55_0 ckGL_55_1
private theorem ckGL_55_m_30 : rangeCheck 0 30 kGL_55 = true := concatenate 0 20 10 ckGL_55_m_20 ckGL_55_2
private theorem ckGL_55_m_40 : rangeCheck 0 40 kGL_55 = true := concatenate 0 30 10 ckGL_55_m_30 ckGL_55_3
private theorem ckGL_55_m_50 : rangeCheck 0 50 kGL_55 = true := concatenate 0 40 10 ckGL_55_m_40 ckGL_55_4
private theorem ckGL_55_m_56 : rangeCheck 0 56 kGL_55 = true := concatenate 0 50 6 ckGL_55_m_50 ckGL_55_5
theorem kGL_55_ok : ∀ i ≤ 55, f5FastKGL false 55 i p rowGL_55 colGL_55 = true :=
  fun i hi => checked_range ckGL_55_m_56 (by omega) (by omega)
private def k0_55 : Nat → Bool := fun i => f5FastKGL true 55 i p row0_55 col0_55
private theorem ck0_55_0 : rangeCheck 0 10 k0_55 = true := by decide +kernel
private theorem ck0_55_1 : rangeCheck 10 10 k0_55 = true := by decide +kernel
private theorem ck0_55_2 : rangeCheck 20 10 k0_55 = true := by decide +kernel
private theorem ck0_55_3 : rangeCheck 30 10 k0_55 = true := by decide +kernel
private theorem ck0_55_4 : rangeCheck 40 10 k0_55 = true := by decide +kernel
private theorem ck0_55_5 : rangeCheck 50 6 k0_55 = true := by decide +kernel
private theorem ck0_55_m_20 : rangeCheck 0 20 k0_55 = true := concatenate 0 10 10 ck0_55_0 ck0_55_1
private theorem ck0_55_m_30 : rangeCheck 0 30 k0_55 = true := concatenate 0 20 10 ck0_55_m_20 ck0_55_2
private theorem ck0_55_m_40 : rangeCheck 0 40 k0_55 = true := concatenate 0 30 10 ck0_55_m_30 ck0_55_3
private theorem ck0_55_m_50 : rangeCheck 0 50 k0_55 = true := concatenate 0 40 10 ck0_55_m_40 ck0_55_4
private theorem ck0_55_m_56 : rangeCheck 0 56 k0_55 = true := concatenate 0 50 6 ck0_55_m_50 ck0_55_5
theorem k0_55_ok : ∀ i ≤ 55, f5FastKGL true 55 i p row0_55 col0_55 = true :=
  fun i hi => checked_range ck0_55_m_56 (by omega) (by omega)
theorem p_56 : WeightOK 16 56 (p.getD 56 0) = true := by decide +kernel
theorem a_56 : WeightOK 2 56 (a.getD 56 0) = true := by decide +kernel
theorem eL_56 : f5TermLOK 56 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_56 : f5TermGOK 56 (endsG.getD 0 0) = true := by decide +kernel
private def kG_56 : Nat → Bool := fun i => f5FastKG 56 i p rowG_56 colG_56
private theorem ckG_56_0 : rangeCheck 0 10 kG_56 = true := by decide +kernel
private theorem ckG_56_1 : rangeCheck 10 10 kG_56 = true := by decide +kernel
private theorem ckG_56_2 : rangeCheck 20 10 kG_56 = true := by decide +kernel
private theorem ckG_56_3 : rangeCheck 30 10 kG_56 = true := by decide +kernel
private theorem ckG_56_4 : rangeCheck 40 10 kG_56 = true := by decide +kernel
private theorem ckG_56_5 : rangeCheck 50 7 kG_56 = true := by decide +kernel
private theorem ckG_56_m_20 : rangeCheck 0 20 kG_56 = true := concatenate 0 10 10 ckG_56_0 ckG_56_1
private theorem ckG_56_m_30 : rangeCheck 0 30 kG_56 = true := concatenate 0 20 10 ckG_56_m_20 ckG_56_2
private theorem ckG_56_m_40 : rangeCheck 0 40 kG_56 = true := concatenate 0 30 10 ckG_56_m_30 ckG_56_3
private theorem ckG_56_m_50 : rangeCheck 0 50 kG_56 = true := concatenate 0 40 10 ckG_56_m_40 ckG_56_4
private theorem ckG_56_m_57 : rangeCheck 0 57 kG_56 = true := concatenate 0 50 7 ckG_56_m_50 ckG_56_5
theorem kG_56_ok : ∀ i ≤ 56, f5FastKG 56 i p rowG_56 colG_56 = true :=
  fun i hi => checked_range ckG_56_m_57 (by omega) (by omega)
private def kGL_56 : Nat → Bool := fun i => f5FastKGL false 56 i p rowGL_56 colGL_56
private theorem ckGL_56_0 : rangeCheck 0 10 kGL_56 = true := by decide +kernel
private theorem ckGL_56_1 : rangeCheck 10 10 kGL_56 = true := by decide +kernel
private theorem ckGL_56_2 : rangeCheck 20 10 kGL_56 = true := by decide +kernel
private theorem ckGL_56_3 : rangeCheck 30 10 kGL_56 = true := by decide +kernel
private theorem ckGL_56_4 : rangeCheck 40 10 kGL_56 = true := by decide +kernel
private theorem ckGL_56_5 : rangeCheck 50 7 kGL_56 = true := by decide +kernel
private theorem ckGL_56_m_20 : rangeCheck 0 20 kGL_56 = true := concatenate 0 10 10 ckGL_56_0 ckGL_56_1
private theorem ckGL_56_m_30 : rangeCheck 0 30 kGL_56 = true := concatenate 0 20 10 ckGL_56_m_20 ckGL_56_2
private theorem ckGL_56_m_40 : rangeCheck 0 40 kGL_56 = true := concatenate 0 30 10 ckGL_56_m_30 ckGL_56_3
private theorem ckGL_56_m_50 : rangeCheck 0 50 kGL_56 = true := concatenate 0 40 10 ckGL_56_m_40 ckGL_56_4
private theorem ckGL_56_m_57 : rangeCheck 0 57 kGL_56 = true := concatenate 0 50 7 ckGL_56_m_50 ckGL_56_5
theorem kGL_56_ok : ∀ i ≤ 56, f5FastKGL false 56 i p rowGL_56 colGL_56 = true :=
  fun i hi => checked_range ckGL_56_m_57 (by omega) (by omega)
private def k0_56 : Nat → Bool := fun i => f5FastKGL true 56 i p row0_56 col0_56
private theorem ck0_56_0 : rangeCheck 0 10 k0_56 = true := by decide +kernel
private theorem ck0_56_1 : rangeCheck 10 10 k0_56 = true := by decide +kernel
private theorem ck0_56_2 : rangeCheck 20 10 k0_56 = true := by decide +kernel
private theorem ck0_56_3 : rangeCheck 30 10 k0_56 = true := by decide +kernel
private theorem ck0_56_4 : rangeCheck 40 10 k0_56 = true := by decide +kernel
private theorem ck0_56_5 : rangeCheck 50 7 k0_56 = true := by decide +kernel
private theorem ck0_56_m_20 : rangeCheck 0 20 k0_56 = true := concatenate 0 10 10 ck0_56_0 ck0_56_1
private theorem ck0_56_m_30 : rangeCheck 0 30 k0_56 = true := concatenate 0 20 10 ck0_56_m_20 ck0_56_2
private theorem ck0_56_m_40 : rangeCheck 0 40 k0_56 = true := concatenate 0 30 10 ck0_56_m_30 ck0_56_3
private theorem ck0_56_m_50 : rangeCheck 0 50 k0_56 = true := concatenate 0 40 10 ck0_56_m_40 ck0_56_4
private theorem ck0_56_m_57 : rangeCheck 0 57 k0_56 = true := concatenate 0 50 7 ck0_56_m_50 ck0_56_5
theorem k0_56_ok : ∀ i ≤ 56, f5FastKGL true 56 i p row0_56 col0_56 = true :=
  fun i hi => checked_range ck0_56_m_57 (by omega) (by omega)
theorem p_57 : WeightOK 16 57 (p.getD 57 0) = true := by decide +kernel
theorem a_57 : WeightOK 2 57 (a.getD 57 0) = true := by decide +kernel
theorem eL_57 : f5TermLOK 57 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_57 : f5TermGOK 57 (endsG.getD 0 0) = true := by decide +kernel
private def kG_57 : Nat → Bool := fun i => f5FastKG 57 i p rowG_57 colG_57
private theorem ckG_57_0 : rangeCheck 0 10 kG_57 = true := by decide +kernel
private theorem ckG_57_1 : rangeCheck 10 10 kG_57 = true := by decide +kernel
private theorem ckG_57_2 : rangeCheck 20 10 kG_57 = true := by decide +kernel
private theorem ckG_57_3 : rangeCheck 30 10 kG_57 = true := by decide +kernel
private theorem ckG_57_4 : rangeCheck 40 10 kG_57 = true := by decide +kernel
private theorem ckG_57_5 : rangeCheck 50 8 kG_57 = true := by decide +kernel
private theorem ckG_57_m_20 : rangeCheck 0 20 kG_57 = true := concatenate 0 10 10 ckG_57_0 ckG_57_1
private theorem ckG_57_m_30 : rangeCheck 0 30 kG_57 = true := concatenate 0 20 10 ckG_57_m_20 ckG_57_2
private theorem ckG_57_m_40 : rangeCheck 0 40 kG_57 = true := concatenate 0 30 10 ckG_57_m_30 ckG_57_3
private theorem ckG_57_m_50 : rangeCheck 0 50 kG_57 = true := concatenate 0 40 10 ckG_57_m_40 ckG_57_4
private theorem ckG_57_m_58 : rangeCheck 0 58 kG_57 = true := concatenate 0 50 8 ckG_57_m_50 ckG_57_5
theorem kG_57_ok : ∀ i ≤ 57, f5FastKG 57 i p rowG_57 colG_57 = true :=
  fun i hi => checked_range ckG_57_m_58 (by omega) (by omega)
private def kGL_57 : Nat → Bool := fun i => f5FastKGL false 57 i p rowGL_57 colGL_57
private theorem ckGL_57_0 : rangeCheck 0 10 kGL_57 = true := by decide +kernel
private theorem ckGL_57_1 : rangeCheck 10 10 kGL_57 = true := by decide +kernel
private theorem ckGL_57_2 : rangeCheck 20 10 kGL_57 = true := by decide +kernel
private theorem ckGL_57_3 : rangeCheck 30 10 kGL_57 = true := by decide +kernel
private theorem ckGL_57_4 : rangeCheck 40 10 kGL_57 = true := by decide +kernel
private theorem ckGL_57_5 : rangeCheck 50 8 kGL_57 = true := by decide +kernel
private theorem ckGL_57_m_20 : rangeCheck 0 20 kGL_57 = true := concatenate 0 10 10 ckGL_57_0 ckGL_57_1
private theorem ckGL_57_m_30 : rangeCheck 0 30 kGL_57 = true := concatenate 0 20 10 ckGL_57_m_20 ckGL_57_2
private theorem ckGL_57_m_40 : rangeCheck 0 40 kGL_57 = true := concatenate 0 30 10 ckGL_57_m_30 ckGL_57_3
private theorem ckGL_57_m_50 : rangeCheck 0 50 kGL_57 = true := concatenate 0 40 10 ckGL_57_m_40 ckGL_57_4
private theorem ckGL_57_m_58 : rangeCheck 0 58 kGL_57 = true := concatenate 0 50 8 ckGL_57_m_50 ckGL_57_5
theorem kGL_57_ok : ∀ i ≤ 57, f5FastKGL false 57 i p rowGL_57 colGL_57 = true :=
  fun i hi => checked_range ckGL_57_m_58 (by omega) (by omega)
private def k0_57 : Nat → Bool := fun i => f5FastKGL true 57 i p row0_57 col0_57
private theorem ck0_57_0 : rangeCheck 0 10 k0_57 = true := by decide +kernel
private theorem ck0_57_1 : rangeCheck 10 10 k0_57 = true := by decide +kernel
private theorem ck0_57_2 : rangeCheck 20 10 k0_57 = true := by decide +kernel
private theorem ck0_57_3 : rangeCheck 30 10 k0_57 = true := by decide +kernel
private theorem ck0_57_4 : rangeCheck 40 10 k0_57 = true := by decide +kernel
private theorem ck0_57_5 : rangeCheck 50 8 k0_57 = true := by decide +kernel
private theorem ck0_57_m_20 : rangeCheck 0 20 k0_57 = true := concatenate 0 10 10 ck0_57_0 ck0_57_1
private theorem ck0_57_m_30 : rangeCheck 0 30 k0_57 = true := concatenate 0 20 10 ck0_57_m_20 ck0_57_2
private theorem ck0_57_m_40 : rangeCheck 0 40 k0_57 = true := concatenate 0 30 10 ck0_57_m_30 ck0_57_3
private theorem ck0_57_m_50 : rangeCheck 0 50 k0_57 = true := concatenate 0 40 10 ck0_57_m_40 ck0_57_4
private theorem ck0_57_m_58 : rangeCheck 0 58 k0_57 = true := concatenate 0 50 8 ck0_57_m_50 ck0_57_5
theorem k0_57_ok : ∀ i ≤ 57, f5FastKGL true 57 i p row0_57 col0_57 = true :=
  fun i hi => checked_range ck0_57_m_58 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck6
