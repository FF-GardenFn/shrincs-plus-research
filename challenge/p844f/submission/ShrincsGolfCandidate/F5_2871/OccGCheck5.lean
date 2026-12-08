import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals5

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck5
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals5

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_52 : WeightOK 16 52 (p.getD 52 0) = true := by decide +kernel
theorem a_52 : WeightOK 2 52 (a.getD 52 0) = true := by decide +kernel
theorem eL_52 : f5TermLOK 52 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_52 : f5TermGOK 52 (endsG.getD 0 0) = true := by decide +kernel
private def kG_52 : Nat → Bool := fun i => f5FastKG 52 i p rowG_52 colG_52
private theorem ckG_52_0 : rangeCheck 0 10 kG_52 = true := by decide +kernel
private theorem ckG_52_1 : rangeCheck 10 10 kG_52 = true := by decide +kernel
private theorem ckG_52_2 : rangeCheck 20 10 kG_52 = true := by decide +kernel
private theorem ckG_52_3 : rangeCheck 30 10 kG_52 = true := by decide +kernel
private theorem ckG_52_4 : rangeCheck 40 10 kG_52 = true := by decide +kernel
private theorem ckG_52_5 : rangeCheck 50 3 kG_52 = true := by decide +kernel
private theorem ckG_52_m_20 : rangeCheck 0 20 kG_52 = true := concatenate 0 10 10 ckG_52_0 ckG_52_1
private theorem ckG_52_m_30 : rangeCheck 0 30 kG_52 = true := concatenate 0 20 10 ckG_52_m_20 ckG_52_2
private theorem ckG_52_m_40 : rangeCheck 0 40 kG_52 = true := concatenate 0 30 10 ckG_52_m_30 ckG_52_3
private theorem ckG_52_m_50 : rangeCheck 0 50 kG_52 = true := concatenate 0 40 10 ckG_52_m_40 ckG_52_4
private theorem ckG_52_m_53 : rangeCheck 0 53 kG_52 = true := concatenate 0 50 3 ckG_52_m_50 ckG_52_5
theorem kG_52_ok : ∀ i ≤ 52, f5FastKG 52 i p rowG_52 colG_52 = true :=
  fun i hi => checked_range ckG_52_m_53 (by omega) (by omega)
private def kGL_52 : Nat → Bool := fun i => f5FastKGL false 52 i p rowGL_52 colGL_52
private theorem ckGL_52_0 : rangeCheck 0 10 kGL_52 = true := by decide +kernel
private theorem ckGL_52_1 : rangeCheck 10 10 kGL_52 = true := by decide +kernel
private theorem ckGL_52_2 : rangeCheck 20 10 kGL_52 = true := by decide +kernel
private theorem ckGL_52_3 : rangeCheck 30 10 kGL_52 = true := by decide +kernel
private theorem ckGL_52_4 : rangeCheck 40 10 kGL_52 = true := by decide +kernel
private theorem ckGL_52_5 : rangeCheck 50 3 kGL_52 = true := by decide +kernel
private theorem ckGL_52_m_20 : rangeCheck 0 20 kGL_52 = true := concatenate 0 10 10 ckGL_52_0 ckGL_52_1
private theorem ckGL_52_m_30 : rangeCheck 0 30 kGL_52 = true := concatenate 0 20 10 ckGL_52_m_20 ckGL_52_2
private theorem ckGL_52_m_40 : rangeCheck 0 40 kGL_52 = true := concatenate 0 30 10 ckGL_52_m_30 ckGL_52_3
private theorem ckGL_52_m_50 : rangeCheck 0 50 kGL_52 = true := concatenate 0 40 10 ckGL_52_m_40 ckGL_52_4
private theorem ckGL_52_m_53 : rangeCheck 0 53 kGL_52 = true := concatenate 0 50 3 ckGL_52_m_50 ckGL_52_5
theorem kGL_52_ok : ∀ i ≤ 52, f5FastKGL false 52 i p rowGL_52 colGL_52 = true :=
  fun i hi => checked_range ckGL_52_m_53 (by omega) (by omega)
private def k0_52 : Nat → Bool := fun i => f5FastKGL true 52 i p row0_52 col0_52
private theorem ck0_52_0 : rangeCheck 0 10 k0_52 = true := by decide +kernel
private theorem ck0_52_1 : rangeCheck 10 10 k0_52 = true := by decide +kernel
private theorem ck0_52_2 : rangeCheck 20 10 k0_52 = true := by decide +kernel
private theorem ck0_52_3 : rangeCheck 30 10 k0_52 = true := by decide +kernel
private theorem ck0_52_4 : rangeCheck 40 10 k0_52 = true := by decide +kernel
private theorem ck0_52_5 : rangeCheck 50 3 k0_52 = true := by decide +kernel
private theorem ck0_52_m_20 : rangeCheck 0 20 k0_52 = true := concatenate 0 10 10 ck0_52_0 ck0_52_1
private theorem ck0_52_m_30 : rangeCheck 0 30 k0_52 = true := concatenate 0 20 10 ck0_52_m_20 ck0_52_2
private theorem ck0_52_m_40 : rangeCheck 0 40 k0_52 = true := concatenate 0 30 10 ck0_52_m_30 ck0_52_3
private theorem ck0_52_m_50 : rangeCheck 0 50 k0_52 = true := concatenate 0 40 10 ck0_52_m_40 ck0_52_4
private theorem ck0_52_m_53 : rangeCheck 0 53 k0_52 = true := concatenate 0 50 3 ck0_52_m_50 ck0_52_5
theorem k0_52_ok : ∀ i ≤ 52, f5FastKGL true 52 i p row0_52 col0_52 = true :=
  fun i hi => checked_range ck0_52_m_53 (by omega) (by omega)
theorem p_53 : WeightOK 16 53 (p.getD 53 0) = true := by decide +kernel
theorem a_53 : WeightOK 2 53 (a.getD 53 0) = true := by decide +kernel
theorem eL_53 : f5TermLOK 53 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_53 : f5TermGOK 53 (endsG.getD 0 0) = true := by decide +kernel
private def kG_53 : Nat → Bool := fun i => f5FastKG 53 i p rowG_53 colG_53
private theorem ckG_53_0 : rangeCheck 0 10 kG_53 = true := by decide +kernel
private theorem ckG_53_1 : rangeCheck 10 10 kG_53 = true := by decide +kernel
private theorem ckG_53_2 : rangeCheck 20 10 kG_53 = true := by decide +kernel
private theorem ckG_53_3 : rangeCheck 30 10 kG_53 = true := by decide +kernel
private theorem ckG_53_4 : rangeCheck 40 10 kG_53 = true := by decide +kernel
private theorem ckG_53_5 : rangeCheck 50 4 kG_53 = true := by decide +kernel
private theorem ckG_53_m_20 : rangeCheck 0 20 kG_53 = true := concatenate 0 10 10 ckG_53_0 ckG_53_1
private theorem ckG_53_m_30 : rangeCheck 0 30 kG_53 = true := concatenate 0 20 10 ckG_53_m_20 ckG_53_2
private theorem ckG_53_m_40 : rangeCheck 0 40 kG_53 = true := concatenate 0 30 10 ckG_53_m_30 ckG_53_3
private theorem ckG_53_m_50 : rangeCheck 0 50 kG_53 = true := concatenate 0 40 10 ckG_53_m_40 ckG_53_4
private theorem ckG_53_m_54 : rangeCheck 0 54 kG_53 = true := concatenate 0 50 4 ckG_53_m_50 ckG_53_5
theorem kG_53_ok : ∀ i ≤ 53, f5FastKG 53 i p rowG_53 colG_53 = true :=
  fun i hi => checked_range ckG_53_m_54 (by omega) (by omega)
private def kGL_53 : Nat → Bool := fun i => f5FastKGL false 53 i p rowGL_53 colGL_53
private theorem ckGL_53_0 : rangeCheck 0 10 kGL_53 = true := by decide +kernel
private theorem ckGL_53_1 : rangeCheck 10 10 kGL_53 = true := by decide +kernel
private theorem ckGL_53_2 : rangeCheck 20 10 kGL_53 = true := by decide +kernel
private theorem ckGL_53_3 : rangeCheck 30 10 kGL_53 = true := by decide +kernel
private theorem ckGL_53_4 : rangeCheck 40 10 kGL_53 = true := by decide +kernel
private theorem ckGL_53_5 : rangeCheck 50 4 kGL_53 = true := by decide +kernel
private theorem ckGL_53_m_20 : rangeCheck 0 20 kGL_53 = true := concatenate 0 10 10 ckGL_53_0 ckGL_53_1
private theorem ckGL_53_m_30 : rangeCheck 0 30 kGL_53 = true := concatenate 0 20 10 ckGL_53_m_20 ckGL_53_2
private theorem ckGL_53_m_40 : rangeCheck 0 40 kGL_53 = true := concatenate 0 30 10 ckGL_53_m_30 ckGL_53_3
private theorem ckGL_53_m_50 : rangeCheck 0 50 kGL_53 = true := concatenate 0 40 10 ckGL_53_m_40 ckGL_53_4
private theorem ckGL_53_m_54 : rangeCheck 0 54 kGL_53 = true := concatenate 0 50 4 ckGL_53_m_50 ckGL_53_5
theorem kGL_53_ok : ∀ i ≤ 53, f5FastKGL false 53 i p rowGL_53 colGL_53 = true :=
  fun i hi => checked_range ckGL_53_m_54 (by omega) (by omega)
private def k0_53 : Nat → Bool := fun i => f5FastKGL true 53 i p row0_53 col0_53
private theorem ck0_53_0 : rangeCheck 0 10 k0_53 = true := by decide +kernel
private theorem ck0_53_1 : rangeCheck 10 10 k0_53 = true := by decide +kernel
private theorem ck0_53_2 : rangeCheck 20 10 k0_53 = true := by decide +kernel
private theorem ck0_53_3 : rangeCheck 30 10 k0_53 = true := by decide +kernel
private theorem ck0_53_4 : rangeCheck 40 10 k0_53 = true := by decide +kernel
private theorem ck0_53_5 : rangeCheck 50 4 k0_53 = true := by decide +kernel
private theorem ck0_53_m_20 : rangeCheck 0 20 k0_53 = true := concatenate 0 10 10 ck0_53_0 ck0_53_1
private theorem ck0_53_m_30 : rangeCheck 0 30 k0_53 = true := concatenate 0 20 10 ck0_53_m_20 ck0_53_2
private theorem ck0_53_m_40 : rangeCheck 0 40 k0_53 = true := concatenate 0 30 10 ck0_53_m_30 ck0_53_3
private theorem ck0_53_m_50 : rangeCheck 0 50 k0_53 = true := concatenate 0 40 10 ck0_53_m_40 ck0_53_4
private theorem ck0_53_m_54 : rangeCheck 0 54 k0_53 = true := concatenate 0 50 4 ck0_53_m_50 ck0_53_5
theorem k0_53_ok : ∀ i ≤ 53, f5FastKGL true 53 i p row0_53 col0_53 = true :=
  fun i hi => checked_range ck0_53_m_54 (by omega) (by omega)
theorem p_54 : WeightOK 16 54 (p.getD 54 0) = true := by decide +kernel
theorem a_54 : WeightOK 2 54 (a.getD 54 0) = true := by decide +kernel
theorem eL_54 : f5TermLOK 54 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_54 : f5TermGOK 54 (endsG.getD 0 0) = true := by decide +kernel
private def kG_54 : Nat → Bool := fun i => f5FastKG 54 i p rowG_54 colG_54
private theorem ckG_54_0 : rangeCheck 0 10 kG_54 = true := by decide +kernel
private theorem ckG_54_1 : rangeCheck 10 10 kG_54 = true := by decide +kernel
private theorem ckG_54_2 : rangeCheck 20 10 kG_54 = true := by decide +kernel
private theorem ckG_54_3 : rangeCheck 30 10 kG_54 = true := by decide +kernel
private theorem ckG_54_4 : rangeCheck 40 10 kG_54 = true := by decide +kernel
private theorem ckG_54_5 : rangeCheck 50 5 kG_54 = true := by decide +kernel
private theorem ckG_54_m_20 : rangeCheck 0 20 kG_54 = true := concatenate 0 10 10 ckG_54_0 ckG_54_1
private theorem ckG_54_m_30 : rangeCheck 0 30 kG_54 = true := concatenate 0 20 10 ckG_54_m_20 ckG_54_2
private theorem ckG_54_m_40 : rangeCheck 0 40 kG_54 = true := concatenate 0 30 10 ckG_54_m_30 ckG_54_3
private theorem ckG_54_m_50 : rangeCheck 0 50 kG_54 = true := concatenate 0 40 10 ckG_54_m_40 ckG_54_4
private theorem ckG_54_m_55 : rangeCheck 0 55 kG_54 = true := concatenate 0 50 5 ckG_54_m_50 ckG_54_5
theorem kG_54_ok : ∀ i ≤ 54, f5FastKG 54 i p rowG_54 colG_54 = true :=
  fun i hi => checked_range ckG_54_m_55 (by omega) (by omega)
private def kGL_54 : Nat → Bool := fun i => f5FastKGL false 54 i p rowGL_54 colGL_54
private theorem ckGL_54_0 : rangeCheck 0 10 kGL_54 = true := by decide +kernel
private theorem ckGL_54_1 : rangeCheck 10 10 kGL_54 = true := by decide +kernel
private theorem ckGL_54_2 : rangeCheck 20 10 kGL_54 = true := by decide +kernel
private theorem ckGL_54_3 : rangeCheck 30 10 kGL_54 = true := by decide +kernel
private theorem ckGL_54_4 : rangeCheck 40 10 kGL_54 = true := by decide +kernel
private theorem ckGL_54_5 : rangeCheck 50 5 kGL_54 = true := by decide +kernel
private theorem ckGL_54_m_20 : rangeCheck 0 20 kGL_54 = true := concatenate 0 10 10 ckGL_54_0 ckGL_54_1
private theorem ckGL_54_m_30 : rangeCheck 0 30 kGL_54 = true := concatenate 0 20 10 ckGL_54_m_20 ckGL_54_2
private theorem ckGL_54_m_40 : rangeCheck 0 40 kGL_54 = true := concatenate 0 30 10 ckGL_54_m_30 ckGL_54_3
private theorem ckGL_54_m_50 : rangeCheck 0 50 kGL_54 = true := concatenate 0 40 10 ckGL_54_m_40 ckGL_54_4
private theorem ckGL_54_m_55 : rangeCheck 0 55 kGL_54 = true := concatenate 0 50 5 ckGL_54_m_50 ckGL_54_5
theorem kGL_54_ok : ∀ i ≤ 54, f5FastKGL false 54 i p rowGL_54 colGL_54 = true :=
  fun i hi => checked_range ckGL_54_m_55 (by omega) (by omega)
private def k0_54 : Nat → Bool := fun i => f5FastKGL true 54 i p row0_54 col0_54
private theorem ck0_54_0 : rangeCheck 0 10 k0_54 = true := by decide +kernel
private theorem ck0_54_1 : rangeCheck 10 10 k0_54 = true := by decide +kernel
private theorem ck0_54_2 : rangeCheck 20 10 k0_54 = true := by decide +kernel
private theorem ck0_54_3 : rangeCheck 30 10 k0_54 = true := by decide +kernel
private theorem ck0_54_4 : rangeCheck 40 10 k0_54 = true := by decide +kernel
private theorem ck0_54_5 : rangeCheck 50 5 k0_54 = true := by decide +kernel
private theorem ck0_54_m_20 : rangeCheck 0 20 k0_54 = true := concatenate 0 10 10 ck0_54_0 ck0_54_1
private theorem ck0_54_m_30 : rangeCheck 0 30 k0_54 = true := concatenate 0 20 10 ck0_54_m_20 ck0_54_2
private theorem ck0_54_m_40 : rangeCheck 0 40 k0_54 = true := concatenate 0 30 10 ck0_54_m_30 ck0_54_3
private theorem ck0_54_m_50 : rangeCheck 0 50 k0_54 = true := concatenate 0 40 10 ck0_54_m_40 ck0_54_4
private theorem ck0_54_m_55 : rangeCheck 0 55 k0_54 = true := concatenate 0 50 5 ck0_54_m_50 ck0_54_5
theorem k0_54_ok : ∀ i ≤ 54, f5FastKGL true 54 i p row0_54 col0_54 = true :=
  fun i hi => checked_range ck0_54_m_55 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck5
