import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals3

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck3
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_43 : WeightOK 16 43 (p.getD 43 0) = true := by decide +kernel
theorem a_43 : WeightOK 2 43 (a.getD 43 0) = true := by decide +kernel
theorem eL_43 : f5TermLOK 43 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_43 : f5TermGOK 43 (endsG.getD 0 0) = true := by decide +kernel
private def kG_43 : Nat → Bool := fun i => f5FastKG 43 i p rowG_43 colG_43
private theorem ckG_43_0 : rangeCheck 0 10 kG_43 = true := by decide +kernel
private theorem ckG_43_1 : rangeCheck 10 10 kG_43 = true := by decide +kernel
private theorem ckG_43_2 : rangeCheck 20 10 kG_43 = true := by decide +kernel
private theorem ckG_43_3 : rangeCheck 30 10 kG_43 = true := by decide +kernel
private theorem ckG_43_4 : rangeCheck 40 4 kG_43 = true := by decide +kernel
private theorem ckG_43_m_20 : rangeCheck 0 20 kG_43 = true := concatenate 0 10 10 ckG_43_0 ckG_43_1
private theorem ckG_43_m_30 : rangeCheck 0 30 kG_43 = true := concatenate 0 20 10 ckG_43_m_20 ckG_43_2
private theorem ckG_43_m_40 : rangeCheck 0 40 kG_43 = true := concatenate 0 30 10 ckG_43_m_30 ckG_43_3
private theorem ckG_43_m_44 : rangeCheck 0 44 kG_43 = true := concatenate 0 40 4 ckG_43_m_40 ckG_43_4
theorem kG_43_ok : ∀ i ≤ 43, f5FastKG 43 i p rowG_43 colG_43 = true :=
  fun i hi => checked_range ckG_43_m_44 (by omega) (by omega)
private def kGL_43 : Nat → Bool := fun i => f5FastKGL false 43 i p rowGL_43 colGL_43
private theorem ckGL_43_0 : rangeCheck 0 10 kGL_43 = true := by decide +kernel
private theorem ckGL_43_1 : rangeCheck 10 10 kGL_43 = true := by decide +kernel
private theorem ckGL_43_2 : rangeCheck 20 10 kGL_43 = true := by decide +kernel
private theorem ckGL_43_3 : rangeCheck 30 10 kGL_43 = true := by decide +kernel
private theorem ckGL_43_4 : rangeCheck 40 4 kGL_43 = true := by decide +kernel
private theorem ckGL_43_m_20 : rangeCheck 0 20 kGL_43 = true := concatenate 0 10 10 ckGL_43_0 ckGL_43_1
private theorem ckGL_43_m_30 : rangeCheck 0 30 kGL_43 = true := concatenate 0 20 10 ckGL_43_m_20 ckGL_43_2
private theorem ckGL_43_m_40 : rangeCheck 0 40 kGL_43 = true := concatenate 0 30 10 ckGL_43_m_30 ckGL_43_3
private theorem ckGL_43_m_44 : rangeCheck 0 44 kGL_43 = true := concatenate 0 40 4 ckGL_43_m_40 ckGL_43_4
theorem kGL_43_ok : ∀ i ≤ 43, f5FastKGL false 43 i p rowGL_43 colGL_43 = true :=
  fun i hi => checked_range ckGL_43_m_44 (by omega) (by omega)
private def k0_43 : Nat → Bool := fun i => f5FastKGL true 43 i p row0_43 col0_43
private theorem ck0_43_0 : rangeCheck 0 10 k0_43 = true := by decide +kernel
private theorem ck0_43_1 : rangeCheck 10 10 k0_43 = true := by decide +kernel
private theorem ck0_43_2 : rangeCheck 20 10 k0_43 = true := by decide +kernel
private theorem ck0_43_3 : rangeCheck 30 10 k0_43 = true := by decide +kernel
private theorem ck0_43_4 : rangeCheck 40 4 k0_43 = true := by decide +kernel
private theorem ck0_43_m_20 : rangeCheck 0 20 k0_43 = true := concatenate 0 10 10 ck0_43_0 ck0_43_1
private theorem ck0_43_m_30 : rangeCheck 0 30 k0_43 = true := concatenate 0 20 10 ck0_43_m_20 ck0_43_2
private theorem ck0_43_m_40 : rangeCheck 0 40 k0_43 = true := concatenate 0 30 10 ck0_43_m_30 ck0_43_3
private theorem ck0_43_m_44 : rangeCheck 0 44 k0_43 = true := concatenate 0 40 4 ck0_43_m_40 ck0_43_4
theorem k0_43_ok : ∀ i ≤ 43, f5FastKGL true 43 i p row0_43 col0_43 = true :=
  fun i hi => checked_range ck0_43_m_44 (by omega) (by omega)
theorem p_44 : WeightOK 16 44 (p.getD 44 0) = true := by decide +kernel
theorem a_44 : WeightOK 2 44 (a.getD 44 0) = true := by decide +kernel
theorem eL_44 : f5TermLOK 44 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_44 : f5TermGOK 44 (endsG.getD 0 0) = true := by decide +kernel
private def kG_44 : Nat → Bool := fun i => f5FastKG 44 i p rowG_44 colG_44
private theorem ckG_44_0 : rangeCheck 0 10 kG_44 = true := by decide +kernel
private theorem ckG_44_1 : rangeCheck 10 10 kG_44 = true := by decide +kernel
private theorem ckG_44_2 : rangeCheck 20 10 kG_44 = true := by decide +kernel
private theorem ckG_44_3 : rangeCheck 30 10 kG_44 = true := by decide +kernel
private theorem ckG_44_4 : rangeCheck 40 5 kG_44 = true := by decide +kernel
private theorem ckG_44_m_20 : rangeCheck 0 20 kG_44 = true := concatenate 0 10 10 ckG_44_0 ckG_44_1
private theorem ckG_44_m_30 : rangeCheck 0 30 kG_44 = true := concatenate 0 20 10 ckG_44_m_20 ckG_44_2
private theorem ckG_44_m_40 : rangeCheck 0 40 kG_44 = true := concatenate 0 30 10 ckG_44_m_30 ckG_44_3
private theorem ckG_44_m_45 : rangeCheck 0 45 kG_44 = true := concatenate 0 40 5 ckG_44_m_40 ckG_44_4
theorem kG_44_ok : ∀ i ≤ 44, f5FastKG 44 i p rowG_44 colG_44 = true :=
  fun i hi => checked_range ckG_44_m_45 (by omega) (by omega)
private def kGL_44 : Nat → Bool := fun i => f5FastKGL false 44 i p rowGL_44 colGL_44
private theorem ckGL_44_0 : rangeCheck 0 10 kGL_44 = true := by decide +kernel
private theorem ckGL_44_1 : rangeCheck 10 10 kGL_44 = true := by decide +kernel
private theorem ckGL_44_2 : rangeCheck 20 10 kGL_44 = true := by decide +kernel
private theorem ckGL_44_3 : rangeCheck 30 10 kGL_44 = true := by decide +kernel
private theorem ckGL_44_4 : rangeCheck 40 5 kGL_44 = true := by decide +kernel
private theorem ckGL_44_m_20 : rangeCheck 0 20 kGL_44 = true := concatenate 0 10 10 ckGL_44_0 ckGL_44_1
private theorem ckGL_44_m_30 : rangeCheck 0 30 kGL_44 = true := concatenate 0 20 10 ckGL_44_m_20 ckGL_44_2
private theorem ckGL_44_m_40 : rangeCheck 0 40 kGL_44 = true := concatenate 0 30 10 ckGL_44_m_30 ckGL_44_3
private theorem ckGL_44_m_45 : rangeCheck 0 45 kGL_44 = true := concatenate 0 40 5 ckGL_44_m_40 ckGL_44_4
theorem kGL_44_ok : ∀ i ≤ 44, f5FastKGL false 44 i p rowGL_44 colGL_44 = true :=
  fun i hi => checked_range ckGL_44_m_45 (by omega) (by omega)
private def k0_44 : Nat → Bool := fun i => f5FastKGL true 44 i p row0_44 col0_44
private theorem ck0_44_0 : rangeCheck 0 10 k0_44 = true := by decide +kernel
private theorem ck0_44_1 : rangeCheck 10 10 k0_44 = true := by decide +kernel
private theorem ck0_44_2 : rangeCheck 20 10 k0_44 = true := by decide +kernel
private theorem ck0_44_3 : rangeCheck 30 10 k0_44 = true := by decide +kernel
private theorem ck0_44_4 : rangeCheck 40 5 k0_44 = true := by decide +kernel
private theorem ck0_44_m_20 : rangeCheck 0 20 k0_44 = true := concatenate 0 10 10 ck0_44_0 ck0_44_1
private theorem ck0_44_m_30 : rangeCheck 0 30 k0_44 = true := concatenate 0 20 10 ck0_44_m_20 ck0_44_2
private theorem ck0_44_m_40 : rangeCheck 0 40 k0_44 = true := concatenate 0 30 10 ck0_44_m_30 ck0_44_3
private theorem ck0_44_m_45 : rangeCheck 0 45 k0_44 = true := concatenate 0 40 5 ck0_44_m_40 ck0_44_4
theorem k0_44_ok : ∀ i ≤ 44, f5FastKGL true 44 i p row0_44 col0_44 = true :=
  fun i hi => checked_range ck0_44_m_45 (by omega) (by omega)
theorem p_45 : WeightOK 16 45 (p.getD 45 0) = true := by decide +kernel
theorem a_45 : WeightOK 2 45 (a.getD 45 0) = true := by decide +kernel
theorem eL_45 : f5TermLOK 45 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_45 : f5TermGOK 45 (endsG.getD 0 0) = true := by decide +kernel
private def kG_45 : Nat → Bool := fun i => f5FastKG 45 i p rowG_45 colG_45
private theorem ckG_45_0 : rangeCheck 0 10 kG_45 = true := by decide +kernel
private theorem ckG_45_1 : rangeCheck 10 10 kG_45 = true := by decide +kernel
private theorem ckG_45_2 : rangeCheck 20 10 kG_45 = true := by decide +kernel
private theorem ckG_45_3 : rangeCheck 30 10 kG_45 = true := by decide +kernel
private theorem ckG_45_4 : rangeCheck 40 6 kG_45 = true := by decide +kernel
private theorem ckG_45_m_20 : rangeCheck 0 20 kG_45 = true := concatenate 0 10 10 ckG_45_0 ckG_45_1
private theorem ckG_45_m_30 : rangeCheck 0 30 kG_45 = true := concatenate 0 20 10 ckG_45_m_20 ckG_45_2
private theorem ckG_45_m_40 : rangeCheck 0 40 kG_45 = true := concatenate 0 30 10 ckG_45_m_30 ckG_45_3
private theorem ckG_45_m_46 : rangeCheck 0 46 kG_45 = true := concatenate 0 40 6 ckG_45_m_40 ckG_45_4
theorem kG_45_ok : ∀ i ≤ 45, f5FastKG 45 i p rowG_45 colG_45 = true :=
  fun i hi => checked_range ckG_45_m_46 (by omega) (by omega)
private def kGL_45 : Nat → Bool := fun i => f5FastKGL false 45 i p rowGL_45 colGL_45
private theorem ckGL_45_0 : rangeCheck 0 10 kGL_45 = true := by decide +kernel
private theorem ckGL_45_1 : rangeCheck 10 10 kGL_45 = true := by decide +kernel
private theorem ckGL_45_2 : rangeCheck 20 10 kGL_45 = true := by decide +kernel
private theorem ckGL_45_3 : rangeCheck 30 10 kGL_45 = true := by decide +kernel
private theorem ckGL_45_4 : rangeCheck 40 6 kGL_45 = true := by decide +kernel
private theorem ckGL_45_m_20 : rangeCheck 0 20 kGL_45 = true := concatenate 0 10 10 ckGL_45_0 ckGL_45_1
private theorem ckGL_45_m_30 : rangeCheck 0 30 kGL_45 = true := concatenate 0 20 10 ckGL_45_m_20 ckGL_45_2
private theorem ckGL_45_m_40 : rangeCheck 0 40 kGL_45 = true := concatenate 0 30 10 ckGL_45_m_30 ckGL_45_3
private theorem ckGL_45_m_46 : rangeCheck 0 46 kGL_45 = true := concatenate 0 40 6 ckGL_45_m_40 ckGL_45_4
theorem kGL_45_ok : ∀ i ≤ 45, f5FastKGL false 45 i p rowGL_45 colGL_45 = true :=
  fun i hi => checked_range ckGL_45_m_46 (by omega) (by omega)
private def k0_45 : Nat → Bool := fun i => f5FastKGL true 45 i p row0_45 col0_45
private theorem ck0_45_0 : rangeCheck 0 10 k0_45 = true := by decide +kernel
private theorem ck0_45_1 : rangeCheck 10 10 k0_45 = true := by decide +kernel
private theorem ck0_45_2 : rangeCheck 20 10 k0_45 = true := by decide +kernel
private theorem ck0_45_3 : rangeCheck 30 10 k0_45 = true := by decide +kernel
private theorem ck0_45_4 : rangeCheck 40 6 k0_45 = true := by decide +kernel
private theorem ck0_45_m_20 : rangeCheck 0 20 k0_45 = true := concatenate 0 10 10 ck0_45_0 ck0_45_1
private theorem ck0_45_m_30 : rangeCheck 0 30 k0_45 = true := concatenate 0 20 10 ck0_45_m_20 ck0_45_2
private theorem ck0_45_m_40 : rangeCheck 0 40 k0_45 = true := concatenate 0 30 10 ck0_45_m_30 ck0_45_3
private theorem ck0_45_m_46 : rangeCheck 0 46 k0_45 = true := concatenate 0 40 6 ck0_45_m_40 ck0_45_4
theorem k0_45_ok : ∀ i ≤ 45, f5FastKGL true 45 i p row0_45 col0_45 = true :=
  fun i hi => checked_range ck0_45_m_46 (by omega) (by omega)
theorem p_46 : WeightOK 16 46 (p.getD 46 0) = true := by decide +kernel
theorem a_46 : WeightOK 2 46 (a.getD 46 0) = true := by decide +kernel
theorem eL_46 : f5TermLOK 46 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_46 : f5TermGOK 46 (endsG.getD 0 0) = true := by decide +kernel
private def kG_46 : Nat → Bool := fun i => f5FastKG 46 i p rowG_46 colG_46
private theorem ckG_46_0 : rangeCheck 0 10 kG_46 = true := by decide +kernel
private theorem ckG_46_1 : rangeCheck 10 10 kG_46 = true := by decide +kernel
private theorem ckG_46_2 : rangeCheck 20 10 kG_46 = true := by decide +kernel
private theorem ckG_46_3 : rangeCheck 30 10 kG_46 = true := by decide +kernel
private theorem ckG_46_4 : rangeCheck 40 7 kG_46 = true := by decide +kernel
private theorem ckG_46_m_20 : rangeCheck 0 20 kG_46 = true := concatenate 0 10 10 ckG_46_0 ckG_46_1
private theorem ckG_46_m_30 : rangeCheck 0 30 kG_46 = true := concatenate 0 20 10 ckG_46_m_20 ckG_46_2
private theorem ckG_46_m_40 : rangeCheck 0 40 kG_46 = true := concatenate 0 30 10 ckG_46_m_30 ckG_46_3
private theorem ckG_46_m_47 : rangeCheck 0 47 kG_46 = true := concatenate 0 40 7 ckG_46_m_40 ckG_46_4
theorem kG_46_ok : ∀ i ≤ 46, f5FastKG 46 i p rowG_46 colG_46 = true :=
  fun i hi => checked_range ckG_46_m_47 (by omega) (by omega)
private def kGL_46 : Nat → Bool := fun i => f5FastKGL false 46 i p rowGL_46 colGL_46
private theorem ckGL_46_0 : rangeCheck 0 10 kGL_46 = true := by decide +kernel
private theorem ckGL_46_1 : rangeCheck 10 10 kGL_46 = true := by decide +kernel
private theorem ckGL_46_2 : rangeCheck 20 10 kGL_46 = true := by decide +kernel
private theorem ckGL_46_3 : rangeCheck 30 10 kGL_46 = true := by decide +kernel
private theorem ckGL_46_4 : rangeCheck 40 7 kGL_46 = true := by decide +kernel
private theorem ckGL_46_m_20 : rangeCheck 0 20 kGL_46 = true := concatenate 0 10 10 ckGL_46_0 ckGL_46_1
private theorem ckGL_46_m_30 : rangeCheck 0 30 kGL_46 = true := concatenate 0 20 10 ckGL_46_m_20 ckGL_46_2
private theorem ckGL_46_m_40 : rangeCheck 0 40 kGL_46 = true := concatenate 0 30 10 ckGL_46_m_30 ckGL_46_3
private theorem ckGL_46_m_47 : rangeCheck 0 47 kGL_46 = true := concatenate 0 40 7 ckGL_46_m_40 ckGL_46_4
theorem kGL_46_ok : ∀ i ≤ 46, f5FastKGL false 46 i p rowGL_46 colGL_46 = true :=
  fun i hi => checked_range ckGL_46_m_47 (by omega) (by omega)
private def k0_46 : Nat → Bool := fun i => f5FastKGL true 46 i p row0_46 col0_46
private theorem ck0_46_0 : rangeCheck 0 10 k0_46 = true := by decide +kernel
private theorem ck0_46_1 : rangeCheck 10 10 k0_46 = true := by decide +kernel
private theorem ck0_46_2 : rangeCheck 20 10 k0_46 = true := by decide +kernel
private theorem ck0_46_3 : rangeCheck 30 10 k0_46 = true := by decide +kernel
private theorem ck0_46_4 : rangeCheck 40 7 k0_46 = true := by decide +kernel
private theorem ck0_46_m_20 : rangeCheck 0 20 k0_46 = true := concatenate 0 10 10 ck0_46_0 ck0_46_1
private theorem ck0_46_m_30 : rangeCheck 0 30 k0_46 = true := concatenate 0 20 10 ck0_46_m_20 ck0_46_2
private theorem ck0_46_m_40 : rangeCheck 0 40 k0_46 = true := concatenate 0 30 10 ck0_46_m_30 ck0_46_3
private theorem ck0_46_m_47 : rangeCheck 0 47 k0_46 = true := concatenate 0 40 7 ck0_46_m_40 ck0_46_4
theorem k0_46_ok : ∀ i ≤ 46, f5FastKGL true 46 i p row0_46 col0_46 = true :=
  fun i hi => checked_range ck0_46_m_47 (by omega) (by omega)
theorem p_47 : WeightOK 16 47 (p.getD 47 0) = true := by decide +kernel
theorem a_47 : WeightOK 2 47 (a.getD 47 0) = true := by decide +kernel
theorem eL_47 : f5TermLOK 47 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_47 : f5TermGOK 47 (endsG.getD 0 0) = true := by decide +kernel
private def kG_47 : Nat → Bool := fun i => f5FastKG 47 i p rowG_47 colG_47
private theorem ckG_47_0 : rangeCheck 0 10 kG_47 = true := by decide +kernel
private theorem ckG_47_1 : rangeCheck 10 10 kG_47 = true := by decide +kernel
private theorem ckG_47_2 : rangeCheck 20 10 kG_47 = true := by decide +kernel
private theorem ckG_47_3 : rangeCheck 30 10 kG_47 = true := by decide +kernel
private theorem ckG_47_4 : rangeCheck 40 8 kG_47 = true := by decide +kernel
private theorem ckG_47_m_20 : rangeCheck 0 20 kG_47 = true := concatenate 0 10 10 ckG_47_0 ckG_47_1
private theorem ckG_47_m_30 : rangeCheck 0 30 kG_47 = true := concatenate 0 20 10 ckG_47_m_20 ckG_47_2
private theorem ckG_47_m_40 : rangeCheck 0 40 kG_47 = true := concatenate 0 30 10 ckG_47_m_30 ckG_47_3
private theorem ckG_47_m_48 : rangeCheck 0 48 kG_47 = true := concatenate 0 40 8 ckG_47_m_40 ckG_47_4
theorem kG_47_ok : ∀ i ≤ 47, f5FastKG 47 i p rowG_47 colG_47 = true :=
  fun i hi => checked_range ckG_47_m_48 (by omega) (by omega)
private def kGL_47 : Nat → Bool := fun i => f5FastKGL false 47 i p rowGL_47 colGL_47
private theorem ckGL_47_0 : rangeCheck 0 10 kGL_47 = true := by decide +kernel
private theorem ckGL_47_1 : rangeCheck 10 10 kGL_47 = true := by decide +kernel
private theorem ckGL_47_2 : rangeCheck 20 10 kGL_47 = true := by decide +kernel
private theorem ckGL_47_3 : rangeCheck 30 10 kGL_47 = true := by decide +kernel
private theorem ckGL_47_4 : rangeCheck 40 8 kGL_47 = true := by decide +kernel
private theorem ckGL_47_m_20 : rangeCheck 0 20 kGL_47 = true := concatenate 0 10 10 ckGL_47_0 ckGL_47_1
private theorem ckGL_47_m_30 : rangeCheck 0 30 kGL_47 = true := concatenate 0 20 10 ckGL_47_m_20 ckGL_47_2
private theorem ckGL_47_m_40 : rangeCheck 0 40 kGL_47 = true := concatenate 0 30 10 ckGL_47_m_30 ckGL_47_3
private theorem ckGL_47_m_48 : rangeCheck 0 48 kGL_47 = true := concatenate 0 40 8 ckGL_47_m_40 ckGL_47_4
theorem kGL_47_ok : ∀ i ≤ 47, f5FastKGL false 47 i p rowGL_47 colGL_47 = true :=
  fun i hi => checked_range ckGL_47_m_48 (by omega) (by omega)
private def k0_47 : Nat → Bool := fun i => f5FastKGL true 47 i p row0_47 col0_47
private theorem ck0_47_0 : rangeCheck 0 10 k0_47 = true := by decide +kernel
private theorem ck0_47_1 : rangeCheck 10 10 k0_47 = true := by decide +kernel
private theorem ck0_47_2 : rangeCheck 20 10 k0_47 = true := by decide +kernel
private theorem ck0_47_3 : rangeCheck 30 10 k0_47 = true := by decide +kernel
private theorem ck0_47_4 : rangeCheck 40 8 k0_47 = true := by decide +kernel
private theorem ck0_47_m_20 : rangeCheck 0 20 k0_47 = true := concatenate 0 10 10 ck0_47_0 ck0_47_1
private theorem ck0_47_m_30 : rangeCheck 0 30 k0_47 = true := concatenate 0 20 10 ck0_47_m_20 ck0_47_2
private theorem ck0_47_m_40 : rangeCheck 0 40 k0_47 = true := concatenate 0 30 10 ck0_47_m_30 ck0_47_3
private theorem ck0_47_m_48 : rangeCheck 0 48 k0_47 = true := concatenate 0 40 8 ck0_47_m_40 ck0_47_4
theorem k0_47_ok : ∀ i ≤ 47, f5FastKGL true 47 i p row0_47 col0_47 = true :=
  fun i hi => checked_range ck0_47_m_48 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck3
