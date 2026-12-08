import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals8

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck8
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals8

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_60 : WeightOK 16 60 (p.getD 60 0) = true := by decide +kernel
theorem a_60 : WeightOK 2 60 (a.getD 60 0) = true := by decide +kernel
theorem eL_60 : f5TermLOK 60 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_60 : f5TermGOK 60 (endsG.getD 0 0) = true := by decide +kernel
private def kG_60 : Nat → Bool := fun i => f5FastKG 60 i p rowG_60 colG_60
private theorem ckG_60_0 : rangeCheck 0 10 kG_60 = true := by decide +kernel
private theorem ckG_60_1 : rangeCheck 10 10 kG_60 = true := by decide +kernel
private theorem ckG_60_2 : rangeCheck 20 10 kG_60 = true := by decide +kernel
private theorem ckG_60_3 : rangeCheck 30 10 kG_60 = true := by decide +kernel
private theorem ckG_60_4 : rangeCheck 40 10 kG_60 = true := by decide +kernel
private theorem ckG_60_5 : rangeCheck 50 10 kG_60 = true := by decide +kernel
private theorem ckG_60_6 : rangeCheck 60 1 kG_60 = true := by decide +kernel
private theorem ckG_60_m_20 : rangeCheck 0 20 kG_60 = true := concatenate 0 10 10 ckG_60_0 ckG_60_1
private theorem ckG_60_m_30 : rangeCheck 0 30 kG_60 = true := concatenate 0 20 10 ckG_60_m_20 ckG_60_2
private theorem ckG_60_m_40 : rangeCheck 0 40 kG_60 = true := concatenate 0 30 10 ckG_60_m_30 ckG_60_3
private theorem ckG_60_m_50 : rangeCheck 0 50 kG_60 = true := concatenate 0 40 10 ckG_60_m_40 ckG_60_4
private theorem ckG_60_m_60 : rangeCheck 0 60 kG_60 = true := concatenate 0 50 10 ckG_60_m_50 ckG_60_5
private theorem ckG_60_m_61 : rangeCheck 0 61 kG_60 = true := concatenate 0 60 1 ckG_60_m_60 ckG_60_6
theorem kG_60_ok : ∀ i ≤ 60, f5FastKG 60 i p rowG_60 colG_60 = true :=
  fun i hi => checked_range ckG_60_m_61 (by omega) (by omega)
private def kGL_60 : Nat → Bool := fun i => f5FastKGL false 60 i p rowGL_60 colGL_60
private theorem ckGL_60_0 : rangeCheck 0 10 kGL_60 = true := by decide +kernel
private theorem ckGL_60_1 : rangeCheck 10 10 kGL_60 = true := by decide +kernel
private theorem ckGL_60_2 : rangeCheck 20 10 kGL_60 = true := by decide +kernel
private theorem ckGL_60_3 : rangeCheck 30 10 kGL_60 = true := by decide +kernel
private theorem ckGL_60_4 : rangeCheck 40 10 kGL_60 = true := by decide +kernel
private theorem ckGL_60_5 : rangeCheck 50 10 kGL_60 = true := by decide +kernel
private theorem ckGL_60_6 : rangeCheck 60 1 kGL_60 = true := by decide +kernel
private theorem ckGL_60_m_20 : rangeCheck 0 20 kGL_60 = true := concatenate 0 10 10 ckGL_60_0 ckGL_60_1
private theorem ckGL_60_m_30 : rangeCheck 0 30 kGL_60 = true := concatenate 0 20 10 ckGL_60_m_20 ckGL_60_2
private theorem ckGL_60_m_40 : rangeCheck 0 40 kGL_60 = true := concatenate 0 30 10 ckGL_60_m_30 ckGL_60_3
private theorem ckGL_60_m_50 : rangeCheck 0 50 kGL_60 = true := concatenate 0 40 10 ckGL_60_m_40 ckGL_60_4
private theorem ckGL_60_m_60 : rangeCheck 0 60 kGL_60 = true := concatenate 0 50 10 ckGL_60_m_50 ckGL_60_5
private theorem ckGL_60_m_61 : rangeCheck 0 61 kGL_60 = true := concatenate 0 60 1 ckGL_60_m_60 ckGL_60_6
theorem kGL_60_ok : ∀ i ≤ 60, f5FastKGL false 60 i p rowGL_60 colGL_60 = true :=
  fun i hi => checked_range ckGL_60_m_61 (by omega) (by omega)
private def k0_60 : Nat → Bool := fun i => f5FastKGL true 60 i p row0_60 col0_60
private theorem ck0_60_0 : rangeCheck 0 10 k0_60 = true := by decide +kernel
private theorem ck0_60_1 : rangeCheck 10 10 k0_60 = true := by decide +kernel
private theorem ck0_60_2 : rangeCheck 20 10 k0_60 = true := by decide +kernel
private theorem ck0_60_3 : rangeCheck 30 10 k0_60 = true := by decide +kernel
private theorem ck0_60_4 : rangeCheck 40 10 k0_60 = true := by decide +kernel
private theorem ck0_60_5 : rangeCheck 50 10 k0_60 = true := by decide +kernel
private theorem ck0_60_6 : rangeCheck 60 1 k0_60 = true := by decide +kernel
private theorem ck0_60_m_20 : rangeCheck 0 20 k0_60 = true := concatenate 0 10 10 ck0_60_0 ck0_60_1
private theorem ck0_60_m_30 : rangeCheck 0 30 k0_60 = true := concatenate 0 20 10 ck0_60_m_20 ck0_60_2
private theorem ck0_60_m_40 : rangeCheck 0 40 k0_60 = true := concatenate 0 30 10 ck0_60_m_30 ck0_60_3
private theorem ck0_60_m_50 : rangeCheck 0 50 k0_60 = true := concatenate 0 40 10 ck0_60_m_40 ck0_60_4
private theorem ck0_60_m_60 : rangeCheck 0 60 k0_60 = true := concatenate 0 50 10 ck0_60_m_50 ck0_60_5
private theorem ck0_60_m_61 : rangeCheck 0 61 k0_60 = true := concatenate 0 60 1 ck0_60_m_60 ck0_60_6
theorem k0_60_ok : ∀ i ≤ 60, f5FastKGL true 60 i p row0_60 col0_60 = true :=
  fun i hi => checked_range ck0_60_m_61 (by omega) (by omega)
theorem p_61 : WeightOK 16 61 (p.getD 61 0) = true := by decide +kernel
theorem a_61 : WeightOK 2 61 (a.getD 61 0) = true := by decide +kernel
theorem eL_61 : f5TermLOK 61 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_61 : f5TermGOK 61 (endsG.getD 0 0) = true := by decide +kernel
private def kG_61 : Nat → Bool := fun i => f5FastKG 61 i p rowG_61 colG_61
private theorem ckG_61_0 : rangeCheck 0 10 kG_61 = true := by decide +kernel
private theorem ckG_61_1 : rangeCheck 10 10 kG_61 = true := by decide +kernel
private theorem ckG_61_2 : rangeCheck 20 10 kG_61 = true := by decide +kernel
private theorem ckG_61_3 : rangeCheck 30 10 kG_61 = true := by decide +kernel
private theorem ckG_61_4 : rangeCheck 40 10 kG_61 = true := by decide +kernel
private theorem ckG_61_5 : rangeCheck 50 10 kG_61 = true := by decide +kernel
private theorem ckG_61_6 : rangeCheck 60 2 kG_61 = true := by decide +kernel
private theorem ckG_61_m_20 : rangeCheck 0 20 kG_61 = true := concatenate 0 10 10 ckG_61_0 ckG_61_1
private theorem ckG_61_m_30 : rangeCheck 0 30 kG_61 = true := concatenate 0 20 10 ckG_61_m_20 ckG_61_2
private theorem ckG_61_m_40 : rangeCheck 0 40 kG_61 = true := concatenate 0 30 10 ckG_61_m_30 ckG_61_3
private theorem ckG_61_m_50 : rangeCheck 0 50 kG_61 = true := concatenate 0 40 10 ckG_61_m_40 ckG_61_4
private theorem ckG_61_m_60 : rangeCheck 0 60 kG_61 = true := concatenate 0 50 10 ckG_61_m_50 ckG_61_5
private theorem ckG_61_m_62 : rangeCheck 0 62 kG_61 = true := concatenate 0 60 2 ckG_61_m_60 ckG_61_6
theorem kG_61_ok : ∀ i ≤ 61, f5FastKG 61 i p rowG_61 colG_61 = true :=
  fun i hi => checked_range ckG_61_m_62 (by omega) (by omega)
private def kGL_61 : Nat → Bool := fun i => f5FastKGL false 61 i p rowGL_61 colGL_61
private theorem ckGL_61_0 : rangeCheck 0 10 kGL_61 = true := by decide +kernel
private theorem ckGL_61_1 : rangeCheck 10 10 kGL_61 = true := by decide +kernel
private theorem ckGL_61_2 : rangeCheck 20 10 kGL_61 = true := by decide +kernel
private theorem ckGL_61_3 : rangeCheck 30 10 kGL_61 = true := by decide +kernel
private theorem ckGL_61_4 : rangeCheck 40 10 kGL_61 = true := by decide +kernel
private theorem ckGL_61_5 : rangeCheck 50 10 kGL_61 = true := by decide +kernel
private theorem ckGL_61_6 : rangeCheck 60 2 kGL_61 = true := by decide +kernel
private theorem ckGL_61_m_20 : rangeCheck 0 20 kGL_61 = true := concatenate 0 10 10 ckGL_61_0 ckGL_61_1
private theorem ckGL_61_m_30 : rangeCheck 0 30 kGL_61 = true := concatenate 0 20 10 ckGL_61_m_20 ckGL_61_2
private theorem ckGL_61_m_40 : rangeCheck 0 40 kGL_61 = true := concatenate 0 30 10 ckGL_61_m_30 ckGL_61_3
private theorem ckGL_61_m_50 : rangeCheck 0 50 kGL_61 = true := concatenate 0 40 10 ckGL_61_m_40 ckGL_61_4
private theorem ckGL_61_m_60 : rangeCheck 0 60 kGL_61 = true := concatenate 0 50 10 ckGL_61_m_50 ckGL_61_5
private theorem ckGL_61_m_62 : rangeCheck 0 62 kGL_61 = true := concatenate 0 60 2 ckGL_61_m_60 ckGL_61_6
theorem kGL_61_ok : ∀ i ≤ 61, f5FastKGL false 61 i p rowGL_61 colGL_61 = true :=
  fun i hi => checked_range ckGL_61_m_62 (by omega) (by omega)
private def k0_61 : Nat → Bool := fun i => f5FastKGL true 61 i p row0_61 col0_61
private theorem ck0_61_0 : rangeCheck 0 10 k0_61 = true := by decide +kernel
private theorem ck0_61_1 : rangeCheck 10 10 k0_61 = true := by decide +kernel
private theorem ck0_61_2 : rangeCheck 20 10 k0_61 = true := by decide +kernel
private theorem ck0_61_3 : rangeCheck 30 10 k0_61 = true := by decide +kernel
private theorem ck0_61_4 : rangeCheck 40 10 k0_61 = true := by decide +kernel
private theorem ck0_61_5 : rangeCheck 50 10 k0_61 = true := by decide +kernel
private theorem ck0_61_6 : rangeCheck 60 2 k0_61 = true := by decide +kernel
private theorem ck0_61_m_20 : rangeCheck 0 20 k0_61 = true := concatenate 0 10 10 ck0_61_0 ck0_61_1
private theorem ck0_61_m_30 : rangeCheck 0 30 k0_61 = true := concatenate 0 20 10 ck0_61_m_20 ck0_61_2
private theorem ck0_61_m_40 : rangeCheck 0 40 k0_61 = true := concatenate 0 30 10 ck0_61_m_30 ck0_61_3
private theorem ck0_61_m_50 : rangeCheck 0 50 k0_61 = true := concatenate 0 40 10 ck0_61_m_40 ck0_61_4
private theorem ck0_61_m_60 : rangeCheck 0 60 k0_61 = true := concatenate 0 50 10 ck0_61_m_50 ck0_61_5
private theorem ck0_61_m_62 : rangeCheck 0 62 k0_61 = true := concatenate 0 60 2 ck0_61_m_60 ck0_61_6
theorem k0_61_ok : ∀ i ≤ 61, f5FastKGL true 61 i p row0_61 col0_61 = true :=
  fun i hi => checked_range ck0_61_m_62 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck8
