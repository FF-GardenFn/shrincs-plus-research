import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals10

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck10
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals10

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_64 : WeightOK 16 64 (p.getD 64 0) = true := by decide +kernel
theorem a_64 : WeightOK 2 64 (a.getD 64 0) = true := by decide +kernel
theorem eL_64 : f5TermLOK 64 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_64 : f5TermGOK 64 (endsG.getD 0 0) = true := by decide +kernel
private def kG_64 : Nat → Bool := fun i => f5FastKG 64 i p rowG_64 colG_64
private theorem ckG_64_0 : rangeCheck 0 10 kG_64 = true := by decide +kernel
private theorem ckG_64_1 : rangeCheck 10 10 kG_64 = true := by decide +kernel
private theorem ckG_64_2 : rangeCheck 20 10 kG_64 = true := by decide +kernel
private theorem ckG_64_3 : rangeCheck 30 10 kG_64 = true := by decide +kernel
private theorem ckG_64_4 : rangeCheck 40 10 kG_64 = true := by decide +kernel
private theorem ckG_64_5 : rangeCheck 50 10 kG_64 = true := by decide +kernel
private theorem ckG_64_6 : rangeCheck 60 5 kG_64 = true := by decide +kernel
private theorem ckG_64_m_20 : rangeCheck 0 20 kG_64 = true := concatenate 0 10 10 ckG_64_0 ckG_64_1
private theorem ckG_64_m_30 : rangeCheck 0 30 kG_64 = true := concatenate 0 20 10 ckG_64_m_20 ckG_64_2
private theorem ckG_64_m_40 : rangeCheck 0 40 kG_64 = true := concatenate 0 30 10 ckG_64_m_30 ckG_64_3
private theorem ckG_64_m_50 : rangeCheck 0 50 kG_64 = true := concatenate 0 40 10 ckG_64_m_40 ckG_64_4
private theorem ckG_64_m_60 : rangeCheck 0 60 kG_64 = true := concatenate 0 50 10 ckG_64_m_50 ckG_64_5
private theorem ckG_64_m_65 : rangeCheck 0 65 kG_64 = true := concatenate 0 60 5 ckG_64_m_60 ckG_64_6
theorem kG_64_ok : ∀ i ≤ 64, f5FastKG 64 i p rowG_64 colG_64 = true :=
  fun i hi => checked_range ckG_64_m_65 (by omega) (by omega)
private def kGL_64 : Nat → Bool := fun i => f5FastKGL false 64 i p rowGL_64 colGL_64
private theorem ckGL_64_0 : rangeCheck 0 10 kGL_64 = true := by decide +kernel
private theorem ckGL_64_1 : rangeCheck 10 10 kGL_64 = true := by decide +kernel
private theorem ckGL_64_2 : rangeCheck 20 10 kGL_64 = true := by decide +kernel
private theorem ckGL_64_3 : rangeCheck 30 10 kGL_64 = true := by decide +kernel
private theorem ckGL_64_4 : rangeCheck 40 10 kGL_64 = true := by decide +kernel
private theorem ckGL_64_5 : rangeCheck 50 10 kGL_64 = true := by decide +kernel
private theorem ckGL_64_6 : rangeCheck 60 5 kGL_64 = true := by decide +kernel
private theorem ckGL_64_m_20 : rangeCheck 0 20 kGL_64 = true := concatenate 0 10 10 ckGL_64_0 ckGL_64_1
private theorem ckGL_64_m_30 : rangeCheck 0 30 kGL_64 = true := concatenate 0 20 10 ckGL_64_m_20 ckGL_64_2
private theorem ckGL_64_m_40 : rangeCheck 0 40 kGL_64 = true := concatenate 0 30 10 ckGL_64_m_30 ckGL_64_3
private theorem ckGL_64_m_50 : rangeCheck 0 50 kGL_64 = true := concatenate 0 40 10 ckGL_64_m_40 ckGL_64_4
private theorem ckGL_64_m_60 : rangeCheck 0 60 kGL_64 = true := concatenate 0 50 10 ckGL_64_m_50 ckGL_64_5
private theorem ckGL_64_m_65 : rangeCheck 0 65 kGL_64 = true := concatenate 0 60 5 ckGL_64_m_60 ckGL_64_6
theorem kGL_64_ok : ∀ i ≤ 64, f5FastKGL false 64 i p rowGL_64 colGL_64 = true :=
  fun i hi => checked_range ckGL_64_m_65 (by omega) (by omega)
private def k0_64 : Nat → Bool := fun i => f5FastKGL true 64 i p row0_64 col0_64
private theorem ck0_64_0 : rangeCheck 0 10 k0_64 = true := by decide +kernel
private theorem ck0_64_1 : rangeCheck 10 10 k0_64 = true := by decide +kernel
private theorem ck0_64_2 : rangeCheck 20 10 k0_64 = true := by decide +kernel
private theorem ck0_64_3 : rangeCheck 30 10 k0_64 = true := by decide +kernel
private theorem ck0_64_4 : rangeCheck 40 10 k0_64 = true := by decide +kernel
private theorem ck0_64_5 : rangeCheck 50 10 k0_64 = true := by decide +kernel
private theorem ck0_64_6 : rangeCheck 60 5 k0_64 = true := by decide +kernel
private theorem ck0_64_m_20 : rangeCheck 0 20 k0_64 = true := concatenate 0 10 10 ck0_64_0 ck0_64_1
private theorem ck0_64_m_30 : rangeCheck 0 30 k0_64 = true := concatenate 0 20 10 ck0_64_m_20 ck0_64_2
private theorem ck0_64_m_40 : rangeCheck 0 40 k0_64 = true := concatenate 0 30 10 ck0_64_m_30 ck0_64_3
private theorem ck0_64_m_50 : rangeCheck 0 50 k0_64 = true := concatenate 0 40 10 ck0_64_m_40 ck0_64_4
private theorem ck0_64_m_60 : rangeCheck 0 60 k0_64 = true := concatenate 0 50 10 ck0_64_m_50 ck0_64_5
private theorem ck0_64_m_65 : rangeCheck 0 65 k0_64 = true := concatenate 0 60 5 ck0_64_m_60 ck0_64_6
theorem k0_64_ok : ∀ i ≤ 64, f5FastKGL true 64 i p row0_64 col0_64 = true :=
  fun i hi => checked_range ck0_64_m_65 (by omega) (by omega)
theorem p_65 : WeightOK 16 65 (p.getD 65 0) = true := by decide +kernel
theorem a_65 : WeightOK 2 65 (a.getD 65 0) = true := by decide +kernel
theorem eL_65 : f5TermLOK 65 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_65 : f5TermGOK 65 (endsG.getD 0 0) = true := by decide +kernel
private def kG_65 : Nat → Bool := fun i => f5FastKG 65 i p rowG_65 colG_65
private theorem ckG_65_0 : rangeCheck 0 10 kG_65 = true := by decide +kernel
private theorem ckG_65_1 : rangeCheck 10 10 kG_65 = true := by decide +kernel
private theorem ckG_65_2 : rangeCheck 20 10 kG_65 = true := by decide +kernel
private theorem ckG_65_3 : rangeCheck 30 10 kG_65 = true := by decide +kernel
private theorem ckG_65_4 : rangeCheck 40 10 kG_65 = true := by decide +kernel
private theorem ckG_65_5 : rangeCheck 50 10 kG_65 = true := by decide +kernel
private theorem ckG_65_6 : rangeCheck 60 6 kG_65 = true := by decide +kernel
private theorem ckG_65_m_20 : rangeCheck 0 20 kG_65 = true := concatenate 0 10 10 ckG_65_0 ckG_65_1
private theorem ckG_65_m_30 : rangeCheck 0 30 kG_65 = true := concatenate 0 20 10 ckG_65_m_20 ckG_65_2
private theorem ckG_65_m_40 : rangeCheck 0 40 kG_65 = true := concatenate 0 30 10 ckG_65_m_30 ckG_65_3
private theorem ckG_65_m_50 : rangeCheck 0 50 kG_65 = true := concatenate 0 40 10 ckG_65_m_40 ckG_65_4
private theorem ckG_65_m_60 : rangeCheck 0 60 kG_65 = true := concatenate 0 50 10 ckG_65_m_50 ckG_65_5
private theorem ckG_65_m_66 : rangeCheck 0 66 kG_65 = true := concatenate 0 60 6 ckG_65_m_60 ckG_65_6
theorem kG_65_ok : ∀ i ≤ 65, f5FastKG 65 i p rowG_65 colG_65 = true :=
  fun i hi => checked_range ckG_65_m_66 (by omega) (by omega)
private def kGL_65 : Nat → Bool := fun i => f5FastKGL false 65 i p rowGL_65 colGL_65
private theorem ckGL_65_0 : rangeCheck 0 10 kGL_65 = true := by decide +kernel
private theorem ckGL_65_1 : rangeCheck 10 10 kGL_65 = true := by decide +kernel
private theorem ckGL_65_2 : rangeCheck 20 10 kGL_65 = true := by decide +kernel
private theorem ckGL_65_3 : rangeCheck 30 10 kGL_65 = true := by decide +kernel
private theorem ckGL_65_4 : rangeCheck 40 10 kGL_65 = true := by decide +kernel
private theorem ckGL_65_5 : rangeCheck 50 10 kGL_65 = true := by decide +kernel
private theorem ckGL_65_6 : rangeCheck 60 6 kGL_65 = true := by decide +kernel
private theorem ckGL_65_m_20 : rangeCheck 0 20 kGL_65 = true := concatenate 0 10 10 ckGL_65_0 ckGL_65_1
private theorem ckGL_65_m_30 : rangeCheck 0 30 kGL_65 = true := concatenate 0 20 10 ckGL_65_m_20 ckGL_65_2
private theorem ckGL_65_m_40 : rangeCheck 0 40 kGL_65 = true := concatenate 0 30 10 ckGL_65_m_30 ckGL_65_3
private theorem ckGL_65_m_50 : rangeCheck 0 50 kGL_65 = true := concatenate 0 40 10 ckGL_65_m_40 ckGL_65_4
private theorem ckGL_65_m_60 : rangeCheck 0 60 kGL_65 = true := concatenate 0 50 10 ckGL_65_m_50 ckGL_65_5
private theorem ckGL_65_m_66 : rangeCheck 0 66 kGL_65 = true := concatenate 0 60 6 ckGL_65_m_60 ckGL_65_6
theorem kGL_65_ok : ∀ i ≤ 65, f5FastKGL false 65 i p rowGL_65 colGL_65 = true :=
  fun i hi => checked_range ckGL_65_m_66 (by omega) (by omega)
private def k0_65 : Nat → Bool := fun i => f5FastKGL true 65 i p row0_65 col0_65
private theorem ck0_65_0 : rangeCheck 0 10 k0_65 = true := by decide +kernel
private theorem ck0_65_1 : rangeCheck 10 10 k0_65 = true := by decide +kernel
private theorem ck0_65_2 : rangeCheck 20 10 k0_65 = true := by decide +kernel
private theorem ck0_65_3 : rangeCheck 30 10 k0_65 = true := by decide +kernel
private theorem ck0_65_4 : rangeCheck 40 10 k0_65 = true := by decide +kernel
private theorem ck0_65_5 : rangeCheck 50 10 k0_65 = true := by decide +kernel
private theorem ck0_65_6 : rangeCheck 60 6 k0_65 = true := by decide +kernel
private theorem ck0_65_m_20 : rangeCheck 0 20 k0_65 = true := concatenate 0 10 10 ck0_65_0 ck0_65_1
private theorem ck0_65_m_30 : rangeCheck 0 30 k0_65 = true := concatenate 0 20 10 ck0_65_m_20 ck0_65_2
private theorem ck0_65_m_40 : rangeCheck 0 40 k0_65 = true := concatenate 0 30 10 ck0_65_m_30 ck0_65_3
private theorem ck0_65_m_50 : rangeCheck 0 50 k0_65 = true := concatenate 0 40 10 ck0_65_m_40 ck0_65_4
private theorem ck0_65_m_60 : rangeCheck 0 60 k0_65 = true := concatenate 0 50 10 ck0_65_m_50 ck0_65_5
private theorem ck0_65_m_66 : rangeCheck 0 66 k0_65 = true := concatenate 0 60 6 ck0_65_m_60 ck0_65_6
theorem k0_65_ok : ∀ i ≤ 65, f5FastKGL true 65 i p row0_65 col0_65 = true :=
  fun i hi => checked_range ck0_65_m_66 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck10
