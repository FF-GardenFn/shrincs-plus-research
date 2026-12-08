import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals11

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck11
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals11

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_66 : WeightOK 16 66 (p.getD 66 0) = true := by decide +kernel
theorem a_66 : WeightOK 2 66 (a.getD 66 0) = true := by decide +kernel
theorem eL_66 : f5TermLOK 66 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_66 : f5TermGOK 66 (endsG.getD 0 0) = true := by decide +kernel
private def kG_66 : Nat → Bool := fun i => f5FastKG 66 i p rowG_66 colG_66
private theorem ckG_66_0 : rangeCheck 0 10 kG_66 = true := by decide +kernel
private theorem ckG_66_1 : rangeCheck 10 10 kG_66 = true := by decide +kernel
private theorem ckG_66_2 : rangeCheck 20 10 kG_66 = true := by decide +kernel
private theorem ckG_66_3 : rangeCheck 30 10 kG_66 = true := by decide +kernel
private theorem ckG_66_4 : rangeCheck 40 10 kG_66 = true := by decide +kernel
private theorem ckG_66_5 : rangeCheck 50 10 kG_66 = true := by decide +kernel
private theorem ckG_66_6 : rangeCheck 60 7 kG_66 = true := by decide +kernel
private theorem ckG_66_m_20 : rangeCheck 0 20 kG_66 = true := concatenate 0 10 10 ckG_66_0 ckG_66_1
private theorem ckG_66_m_30 : rangeCheck 0 30 kG_66 = true := concatenate 0 20 10 ckG_66_m_20 ckG_66_2
private theorem ckG_66_m_40 : rangeCheck 0 40 kG_66 = true := concatenate 0 30 10 ckG_66_m_30 ckG_66_3
private theorem ckG_66_m_50 : rangeCheck 0 50 kG_66 = true := concatenate 0 40 10 ckG_66_m_40 ckG_66_4
private theorem ckG_66_m_60 : rangeCheck 0 60 kG_66 = true := concatenate 0 50 10 ckG_66_m_50 ckG_66_5
private theorem ckG_66_m_67 : rangeCheck 0 67 kG_66 = true := concatenate 0 60 7 ckG_66_m_60 ckG_66_6
theorem kG_66_ok : ∀ i ≤ 66, f5FastKG 66 i p rowG_66 colG_66 = true :=
  fun i hi => checked_range ckG_66_m_67 (by omega) (by omega)
private def kGL_66 : Nat → Bool := fun i => f5FastKGL false 66 i p rowGL_66 colGL_66
private theorem ckGL_66_0 : rangeCheck 0 10 kGL_66 = true := by decide +kernel
private theorem ckGL_66_1 : rangeCheck 10 10 kGL_66 = true := by decide +kernel
private theorem ckGL_66_2 : rangeCheck 20 10 kGL_66 = true := by decide +kernel
private theorem ckGL_66_3 : rangeCheck 30 10 kGL_66 = true := by decide +kernel
private theorem ckGL_66_4 : rangeCheck 40 10 kGL_66 = true := by decide +kernel
private theorem ckGL_66_5 : rangeCheck 50 10 kGL_66 = true := by decide +kernel
private theorem ckGL_66_6 : rangeCheck 60 7 kGL_66 = true := by decide +kernel
private theorem ckGL_66_m_20 : rangeCheck 0 20 kGL_66 = true := concatenate 0 10 10 ckGL_66_0 ckGL_66_1
private theorem ckGL_66_m_30 : rangeCheck 0 30 kGL_66 = true := concatenate 0 20 10 ckGL_66_m_20 ckGL_66_2
private theorem ckGL_66_m_40 : rangeCheck 0 40 kGL_66 = true := concatenate 0 30 10 ckGL_66_m_30 ckGL_66_3
private theorem ckGL_66_m_50 : rangeCheck 0 50 kGL_66 = true := concatenate 0 40 10 ckGL_66_m_40 ckGL_66_4
private theorem ckGL_66_m_60 : rangeCheck 0 60 kGL_66 = true := concatenate 0 50 10 ckGL_66_m_50 ckGL_66_5
private theorem ckGL_66_m_67 : rangeCheck 0 67 kGL_66 = true := concatenate 0 60 7 ckGL_66_m_60 ckGL_66_6
theorem kGL_66_ok : ∀ i ≤ 66, f5FastKGL false 66 i p rowGL_66 colGL_66 = true :=
  fun i hi => checked_range ckGL_66_m_67 (by omega) (by omega)
private def k0_66 : Nat → Bool := fun i => f5FastKGL true 66 i p row0_66 col0_66
private theorem ck0_66_0 : rangeCheck 0 10 k0_66 = true := by decide +kernel
private theorem ck0_66_1 : rangeCheck 10 10 k0_66 = true := by decide +kernel
private theorem ck0_66_2 : rangeCheck 20 10 k0_66 = true := by decide +kernel
private theorem ck0_66_3 : rangeCheck 30 10 k0_66 = true := by decide +kernel
private theorem ck0_66_4 : rangeCheck 40 10 k0_66 = true := by decide +kernel
private theorem ck0_66_5 : rangeCheck 50 10 k0_66 = true := by decide +kernel
private theorem ck0_66_6 : rangeCheck 60 7 k0_66 = true := by decide +kernel
private theorem ck0_66_m_20 : rangeCheck 0 20 k0_66 = true := concatenate 0 10 10 ck0_66_0 ck0_66_1
private theorem ck0_66_m_30 : rangeCheck 0 30 k0_66 = true := concatenate 0 20 10 ck0_66_m_20 ck0_66_2
private theorem ck0_66_m_40 : rangeCheck 0 40 k0_66 = true := concatenate 0 30 10 ck0_66_m_30 ck0_66_3
private theorem ck0_66_m_50 : rangeCheck 0 50 k0_66 = true := concatenate 0 40 10 ck0_66_m_40 ck0_66_4
private theorem ck0_66_m_60 : rangeCheck 0 60 k0_66 = true := concatenate 0 50 10 ck0_66_m_50 ck0_66_5
private theorem ck0_66_m_67 : rangeCheck 0 67 k0_66 = true := concatenate 0 60 7 ck0_66_m_60 ck0_66_6
theorem k0_66_ok : ∀ i ≤ 66, f5FastKGL true 66 i p row0_66 col0_66 = true :=
  fun i hi => checked_range ck0_66_m_67 (by omega) (by omega)
theorem p_67 : WeightOK 16 67 (p.getD 67 0) = true := by decide +kernel
theorem a_67 : WeightOK 2 67 (a.getD 67 0) = true := by decide +kernel
theorem eL_67 : f5TermLOK 67 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_67 : f5TermGOK 67 (endsG.getD 0 0) = true := by decide +kernel
private def kG_67 : Nat → Bool := fun i => f5FastKG 67 i p rowG_67 colG_67
private theorem ckG_67_0 : rangeCheck 0 10 kG_67 = true := by decide +kernel
private theorem ckG_67_1 : rangeCheck 10 10 kG_67 = true := by decide +kernel
private theorem ckG_67_2 : rangeCheck 20 10 kG_67 = true := by decide +kernel
private theorem ckG_67_3 : rangeCheck 30 10 kG_67 = true := by decide +kernel
private theorem ckG_67_4 : rangeCheck 40 10 kG_67 = true := by decide +kernel
private theorem ckG_67_5 : rangeCheck 50 10 kG_67 = true := by decide +kernel
private theorem ckG_67_6 : rangeCheck 60 8 kG_67 = true := by decide +kernel
private theorem ckG_67_m_20 : rangeCheck 0 20 kG_67 = true := concatenate 0 10 10 ckG_67_0 ckG_67_1
private theorem ckG_67_m_30 : rangeCheck 0 30 kG_67 = true := concatenate 0 20 10 ckG_67_m_20 ckG_67_2
private theorem ckG_67_m_40 : rangeCheck 0 40 kG_67 = true := concatenate 0 30 10 ckG_67_m_30 ckG_67_3
private theorem ckG_67_m_50 : rangeCheck 0 50 kG_67 = true := concatenate 0 40 10 ckG_67_m_40 ckG_67_4
private theorem ckG_67_m_60 : rangeCheck 0 60 kG_67 = true := concatenate 0 50 10 ckG_67_m_50 ckG_67_5
private theorem ckG_67_m_68 : rangeCheck 0 68 kG_67 = true := concatenate 0 60 8 ckG_67_m_60 ckG_67_6
theorem kG_67_ok : ∀ i ≤ 67, f5FastKG 67 i p rowG_67 colG_67 = true :=
  fun i hi => checked_range ckG_67_m_68 (by omega) (by omega)
private def kGL_67 : Nat → Bool := fun i => f5FastKGL false 67 i p rowGL_67 colGL_67
private theorem ckGL_67_0 : rangeCheck 0 10 kGL_67 = true := by decide +kernel
private theorem ckGL_67_1 : rangeCheck 10 10 kGL_67 = true := by decide +kernel
private theorem ckGL_67_2 : rangeCheck 20 10 kGL_67 = true := by decide +kernel
private theorem ckGL_67_3 : rangeCheck 30 10 kGL_67 = true := by decide +kernel
private theorem ckGL_67_4 : rangeCheck 40 10 kGL_67 = true := by decide +kernel
private theorem ckGL_67_5 : rangeCheck 50 10 kGL_67 = true := by decide +kernel
private theorem ckGL_67_6 : rangeCheck 60 8 kGL_67 = true := by decide +kernel
private theorem ckGL_67_m_20 : rangeCheck 0 20 kGL_67 = true := concatenate 0 10 10 ckGL_67_0 ckGL_67_1
private theorem ckGL_67_m_30 : rangeCheck 0 30 kGL_67 = true := concatenate 0 20 10 ckGL_67_m_20 ckGL_67_2
private theorem ckGL_67_m_40 : rangeCheck 0 40 kGL_67 = true := concatenate 0 30 10 ckGL_67_m_30 ckGL_67_3
private theorem ckGL_67_m_50 : rangeCheck 0 50 kGL_67 = true := concatenate 0 40 10 ckGL_67_m_40 ckGL_67_4
private theorem ckGL_67_m_60 : rangeCheck 0 60 kGL_67 = true := concatenate 0 50 10 ckGL_67_m_50 ckGL_67_5
private theorem ckGL_67_m_68 : rangeCheck 0 68 kGL_67 = true := concatenate 0 60 8 ckGL_67_m_60 ckGL_67_6
theorem kGL_67_ok : ∀ i ≤ 67, f5FastKGL false 67 i p rowGL_67 colGL_67 = true :=
  fun i hi => checked_range ckGL_67_m_68 (by omega) (by omega)
private def k0_67 : Nat → Bool := fun i => f5FastKGL true 67 i p row0_67 col0_67
private theorem ck0_67_0 : rangeCheck 0 10 k0_67 = true := by decide +kernel
private theorem ck0_67_1 : rangeCheck 10 10 k0_67 = true := by decide +kernel
private theorem ck0_67_2 : rangeCheck 20 10 k0_67 = true := by decide +kernel
private theorem ck0_67_3 : rangeCheck 30 10 k0_67 = true := by decide +kernel
private theorem ck0_67_4 : rangeCheck 40 10 k0_67 = true := by decide +kernel
private theorem ck0_67_5 : rangeCheck 50 10 k0_67 = true := by decide +kernel
private theorem ck0_67_6 : rangeCheck 60 8 k0_67 = true := by decide +kernel
private theorem ck0_67_m_20 : rangeCheck 0 20 k0_67 = true := concatenate 0 10 10 ck0_67_0 ck0_67_1
private theorem ck0_67_m_30 : rangeCheck 0 30 k0_67 = true := concatenate 0 20 10 ck0_67_m_20 ck0_67_2
private theorem ck0_67_m_40 : rangeCheck 0 40 k0_67 = true := concatenate 0 30 10 ck0_67_m_30 ck0_67_3
private theorem ck0_67_m_50 : rangeCheck 0 50 k0_67 = true := concatenate 0 40 10 ck0_67_m_40 ck0_67_4
private theorem ck0_67_m_60 : rangeCheck 0 60 k0_67 = true := concatenate 0 50 10 ck0_67_m_50 ck0_67_5
private theorem ck0_67_m_68 : rangeCheck 0 68 k0_67 = true := concatenate 0 60 8 ck0_67_m_60 ck0_67_6
theorem k0_67_ok : ∀ i ≤ 67, f5FastKGL true 67 i p row0_67 col0_67 = true :=
  fun i hi => checked_range ck0_67_m_68 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck11
