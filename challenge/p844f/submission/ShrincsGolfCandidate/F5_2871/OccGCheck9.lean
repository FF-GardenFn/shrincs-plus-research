import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals9

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck9
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals9

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_62 : WeightOK 16 62 (p.getD 62 0) = true := by decide +kernel
theorem a_62 : WeightOK 2 62 (a.getD 62 0) = true := by decide +kernel
theorem eL_62 : f5TermLOK 62 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_62 : f5TermGOK 62 (endsG.getD 0 0) = true := by decide +kernel
private def kG_62 : Nat → Bool := fun i => f5FastKG 62 i p rowG_62 colG_62
private theorem ckG_62_0 : rangeCheck 0 10 kG_62 = true := by decide +kernel
private theorem ckG_62_1 : rangeCheck 10 10 kG_62 = true := by decide +kernel
private theorem ckG_62_2 : rangeCheck 20 10 kG_62 = true := by decide +kernel
private theorem ckG_62_3 : rangeCheck 30 10 kG_62 = true := by decide +kernel
private theorem ckG_62_4 : rangeCheck 40 10 kG_62 = true := by decide +kernel
private theorem ckG_62_5 : rangeCheck 50 10 kG_62 = true := by decide +kernel
private theorem ckG_62_6 : rangeCheck 60 3 kG_62 = true := by decide +kernel
private theorem ckG_62_m_20 : rangeCheck 0 20 kG_62 = true := concatenate 0 10 10 ckG_62_0 ckG_62_1
private theorem ckG_62_m_30 : rangeCheck 0 30 kG_62 = true := concatenate 0 20 10 ckG_62_m_20 ckG_62_2
private theorem ckG_62_m_40 : rangeCheck 0 40 kG_62 = true := concatenate 0 30 10 ckG_62_m_30 ckG_62_3
private theorem ckG_62_m_50 : rangeCheck 0 50 kG_62 = true := concatenate 0 40 10 ckG_62_m_40 ckG_62_4
private theorem ckG_62_m_60 : rangeCheck 0 60 kG_62 = true := concatenate 0 50 10 ckG_62_m_50 ckG_62_5
private theorem ckG_62_m_63 : rangeCheck 0 63 kG_62 = true := concatenate 0 60 3 ckG_62_m_60 ckG_62_6
theorem kG_62_ok : ∀ i ≤ 62, f5FastKG 62 i p rowG_62 colG_62 = true :=
  fun i hi => checked_range ckG_62_m_63 (by omega) (by omega)
private def kGL_62 : Nat → Bool := fun i => f5FastKGL false 62 i p rowGL_62 colGL_62
private theorem ckGL_62_0 : rangeCheck 0 10 kGL_62 = true := by decide +kernel
private theorem ckGL_62_1 : rangeCheck 10 10 kGL_62 = true := by decide +kernel
private theorem ckGL_62_2 : rangeCheck 20 10 kGL_62 = true := by decide +kernel
private theorem ckGL_62_3 : rangeCheck 30 10 kGL_62 = true := by decide +kernel
private theorem ckGL_62_4 : rangeCheck 40 10 kGL_62 = true := by decide +kernel
private theorem ckGL_62_5 : rangeCheck 50 10 kGL_62 = true := by decide +kernel
private theorem ckGL_62_6 : rangeCheck 60 3 kGL_62 = true := by decide +kernel
private theorem ckGL_62_m_20 : rangeCheck 0 20 kGL_62 = true := concatenate 0 10 10 ckGL_62_0 ckGL_62_1
private theorem ckGL_62_m_30 : rangeCheck 0 30 kGL_62 = true := concatenate 0 20 10 ckGL_62_m_20 ckGL_62_2
private theorem ckGL_62_m_40 : rangeCheck 0 40 kGL_62 = true := concatenate 0 30 10 ckGL_62_m_30 ckGL_62_3
private theorem ckGL_62_m_50 : rangeCheck 0 50 kGL_62 = true := concatenate 0 40 10 ckGL_62_m_40 ckGL_62_4
private theorem ckGL_62_m_60 : rangeCheck 0 60 kGL_62 = true := concatenate 0 50 10 ckGL_62_m_50 ckGL_62_5
private theorem ckGL_62_m_63 : rangeCheck 0 63 kGL_62 = true := concatenate 0 60 3 ckGL_62_m_60 ckGL_62_6
theorem kGL_62_ok : ∀ i ≤ 62, f5FastKGL false 62 i p rowGL_62 colGL_62 = true :=
  fun i hi => checked_range ckGL_62_m_63 (by omega) (by omega)
private def k0_62 : Nat → Bool := fun i => f5FastKGL true 62 i p row0_62 col0_62
private theorem ck0_62_0 : rangeCheck 0 10 k0_62 = true := by decide +kernel
private theorem ck0_62_1 : rangeCheck 10 10 k0_62 = true := by decide +kernel
private theorem ck0_62_2 : rangeCheck 20 10 k0_62 = true := by decide +kernel
private theorem ck0_62_3 : rangeCheck 30 10 k0_62 = true := by decide +kernel
private theorem ck0_62_4 : rangeCheck 40 10 k0_62 = true := by decide +kernel
private theorem ck0_62_5 : rangeCheck 50 10 k0_62 = true := by decide +kernel
private theorem ck0_62_6 : rangeCheck 60 3 k0_62 = true := by decide +kernel
private theorem ck0_62_m_20 : rangeCheck 0 20 k0_62 = true := concatenate 0 10 10 ck0_62_0 ck0_62_1
private theorem ck0_62_m_30 : rangeCheck 0 30 k0_62 = true := concatenate 0 20 10 ck0_62_m_20 ck0_62_2
private theorem ck0_62_m_40 : rangeCheck 0 40 k0_62 = true := concatenate 0 30 10 ck0_62_m_30 ck0_62_3
private theorem ck0_62_m_50 : rangeCheck 0 50 k0_62 = true := concatenate 0 40 10 ck0_62_m_40 ck0_62_4
private theorem ck0_62_m_60 : rangeCheck 0 60 k0_62 = true := concatenate 0 50 10 ck0_62_m_50 ck0_62_5
private theorem ck0_62_m_63 : rangeCheck 0 63 k0_62 = true := concatenate 0 60 3 ck0_62_m_60 ck0_62_6
theorem k0_62_ok : ∀ i ≤ 62, f5FastKGL true 62 i p row0_62 col0_62 = true :=
  fun i hi => checked_range ck0_62_m_63 (by omega) (by omega)
theorem p_63 : WeightOK 16 63 (p.getD 63 0) = true := by decide +kernel
theorem a_63 : WeightOK 2 63 (a.getD 63 0) = true := by decide +kernel
theorem eL_63 : f5TermLOK 63 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_63 : f5TermGOK 63 (endsG.getD 0 0) = true := by decide +kernel
private def kG_63 : Nat → Bool := fun i => f5FastKG 63 i p rowG_63 colG_63
private theorem ckG_63_0 : rangeCheck 0 10 kG_63 = true := by decide +kernel
private theorem ckG_63_1 : rangeCheck 10 10 kG_63 = true := by decide +kernel
private theorem ckG_63_2 : rangeCheck 20 10 kG_63 = true := by decide +kernel
private theorem ckG_63_3 : rangeCheck 30 10 kG_63 = true := by decide +kernel
private theorem ckG_63_4 : rangeCheck 40 10 kG_63 = true := by decide +kernel
private theorem ckG_63_5 : rangeCheck 50 10 kG_63 = true := by decide +kernel
private theorem ckG_63_6 : rangeCheck 60 4 kG_63 = true := by decide +kernel
private theorem ckG_63_m_20 : rangeCheck 0 20 kG_63 = true := concatenate 0 10 10 ckG_63_0 ckG_63_1
private theorem ckG_63_m_30 : rangeCheck 0 30 kG_63 = true := concatenate 0 20 10 ckG_63_m_20 ckG_63_2
private theorem ckG_63_m_40 : rangeCheck 0 40 kG_63 = true := concatenate 0 30 10 ckG_63_m_30 ckG_63_3
private theorem ckG_63_m_50 : rangeCheck 0 50 kG_63 = true := concatenate 0 40 10 ckG_63_m_40 ckG_63_4
private theorem ckG_63_m_60 : rangeCheck 0 60 kG_63 = true := concatenate 0 50 10 ckG_63_m_50 ckG_63_5
private theorem ckG_63_m_64 : rangeCheck 0 64 kG_63 = true := concatenate 0 60 4 ckG_63_m_60 ckG_63_6
theorem kG_63_ok : ∀ i ≤ 63, f5FastKG 63 i p rowG_63 colG_63 = true :=
  fun i hi => checked_range ckG_63_m_64 (by omega) (by omega)
private def kGL_63 : Nat → Bool := fun i => f5FastKGL false 63 i p rowGL_63 colGL_63
private theorem ckGL_63_0 : rangeCheck 0 10 kGL_63 = true := by decide +kernel
private theorem ckGL_63_1 : rangeCheck 10 10 kGL_63 = true := by decide +kernel
private theorem ckGL_63_2 : rangeCheck 20 10 kGL_63 = true := by decide +kernel
private theorem ckGL_63_3 : rangeCheck 30 10 kGL_63 = true := by decide +kernel
private theorem ckGL_63_4 : rangeCheck 40 10 kGL_63 = true := by decide +kernel
private theorem ckGL_63_5 : rangeCheck 50 10 kGL_63 = true := by decide +kernel
private theorem ckGL_63_6 : rangeCheck 60 4 kGL_63 = true := by decide +kernel
private theorem ckGL_63_m_20 : rangeCheck 0 20 kGL_63 = true := concatenate 0 10 10 ckGL_63_0 ckGL_63_1
private theorem ckGL_63_m_30 : rangeCheck 0 30 kGL_63 = true := concatenate 0 20 10 ckGL_63_m_20 ckGL_63_2
private theorem ckGL_63_m_40 : rangeCheck 0 40 kGL_63 = true := concatenate 0 30 10 ckGL_63_m_30 ckGL_63_3
private theorem ckGL_63_m_50 : rangeCheck 0 50 kGL_63 = true := concatenate 0 40 10 ckGL_63_m_40 ckGL_63_4
private theorem ckGL_63_m_60 : rangeCheck 0 60 kGL_63 = true := concatenate 0 50 10 ckGL_63_m_50 ckGL_63_5
private theorem ckGL_63_m_64 : rangeCheck 0 64 kGL_63 = true := concatenate 0 60 4 ckGL_63_m_60 ckGL_63_6
theorem kGL_63_ok : ∀ i ≤ 63, f5FastKGL false 63 i p rowGL_63 colGL_63 = true :=
  fun i hi => checked_range ckGL_63_m_64 (by omega) (by omega)
private def k0_63 : Nat → Bool := fun i => f5FastKGL true 63 i p row0_63 col0_63
private theorem ck0_63_0 : rangeCheck 0 10 k0_63 = true := by decide +kernel
private theorem ck0_63_1 : rangeCheck 10 10 k0_63 = true := by decide +kernel
private theorem ck0_63_2 : rangeCheck 20 10 k0_63 = true := by decide +kernel
private theorem ck0_63_3 : rangeCheck 30 10 k0_63 = true := by decide +kernel
private theorem ck0_63_4 : rangeCheck 40 10 k0_63 = true := by decide +kernel
private theorem ck0_63_5 : rangeCheck 50 10 k0_63 = true := by decide +kernel
private theorem ck0_63_6 : rangeCheck 60 4 k0_63 = true := by decide +kernel
private theorem ck0_63_m_20 : rangeCheck 0 20 k0_63 = true := concatenate 0 10 10 ck0_63_0 ck0_63_1
private theorem ck0_63_m_30 : rangeCheck 0 30 k0_63 = true := concatenate 0 20 10 ck0_63_m_20 ck0_63_2
private theorem ck0_63_m_40 : rangeCheck 0 40 k0_63 = true := concatenate 0 30 10 ck0_63_m_30 ck0_63_3
private theorem ck0_63_m_50 : rangeCheck 0 50 k0_63 = true := concatenate 0 40 10 ck0_63_m_40 ck0_63_4
private theorem ck0_63_m_60 : rangeCheck 0 60 k0_63 = true := concatenate 0 50 10 ck0_63_m_50 ck0_63_5
private theorem ck0_63_m_64 : rangeCheck 0 64 k0_63 = true := concatenate 0 60 4 ck0_63_m_60 ck0_63_6
theorem k0_63_ok : ∀ i ≤ 63, f5FastKGL true 63 i p row0_63 col0_63 = true :=
  fun i hi => checked_range ck0_63_m_64 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck9
