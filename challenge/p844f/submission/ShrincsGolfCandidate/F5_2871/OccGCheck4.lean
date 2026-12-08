import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals4

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck4
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals4

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_48 : WeightOK 16 48 (p.getD 48 0) = true := by decide +kernel
theorem a_48 : WeightOK 2 48 (a.getD 48 0) = true := by decide +kernel
theorem eL_48 : f5TermLOK 48 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_48 : f5TermGOK 48 (endsG.getD 0 0) = true := by decide +kernel
private def kG_48 : Nat → Bool := fun i => f5FastKG 48 i p rowG_48 colG_48
private theorem ckG_48_0 : rangeCheck 0 10 kG_48 = true := by decide +kernel
private theorem ckG_48_1 : rangeCheck 10 10 kG_48 = true := by decide +kernel
private theorem ckG_48_2 : rangeCheck 20 10 kG_48 = true := by decide +kernel
private theorem ckG_48_3 : rangeCheck 30 10 kG_48 = true := by decide +kernel
private theorem ckG_48_4 : rangeCheck 40 9 kG_48 = true := by decide +kernel
private theorem ckG_48_m_20 : rangeCheck 0 20 kG_48 = true := concatenate 0 10 10 ckG_48_0 ckG_48_1
private theorem ckG_48_m_30 : rangeCheck 0 30 kG_48 = true := concatenate 0 20 10 ckG_48_m_20 ckG_48_2
private theorem ckG_48_m_40 : rangeCheck 0 40 kG_48 = true := concatenate 0 30 10 ckG_48_m_30 ckG_48_3
private theorem ckG_48_m_49 : rangeCheck 0 49 kG_48 = true := concatenate 0 40 9 ckG_48_m_40 ckG_48_4
theorem kG_48_ok : ∀ i ≤ 48, f5FastKG 48 i p rowG_48 colG_48 = true :=
  fun i hi => checked_range ckG_48_m_49 (by omega) (by omega)
private def kGL_48 : Nat → Bool := fun i => f5FastKGL false 48 i p rowGL_48 colGL_48
private theorem ckGL_48_0 : rangeCheck 0 10 kGL_48 = true := by decide +kernel
private theorem ckGL_48_1 : rangeCheck 10 10 kGL_48 = true := by decide +kernel
private theorem ckGL_48_2 : rangeCheck 20 10 kGL_48 = true := by decide +kernel
private theorem ckGL_48_3 : rangeCheck 30 10 kGL_48 = true := by decide +kernel
private theorem ckGL_48_4 : rangeCheck 40 9 kGL_48 = true := by decide +kernel
private theorem ckGL_48_m_20 : rangeCheck 0 20 kGL_48 = true := concatenate 0 10 10 ckGL_48_0 ckGL_48_1
private theorem ckGL_48_m_30 : rangeCheck 0 30 kGL_48 = true := concatenate 0 20 10 ckGL_48_m_20 ckGL_48_2
private theorem ckGL_48_m_40 : rangeCheck 0 40 kGL_48 = true := concatenate 0 30 10 ckGL_48_m_30 ckGL_48_3
private theorem ckGL_48_m_49 : rangeCheck 0 49 kGL_48 = true := concatenate 0 40 9 ckGL_48_m_40 ckGL_48_4
theorem kGL_48_ok : ∀ i ≤ 48, f5FastKGL false 48 i p rowGL_48 colGL_48 = true :=
  fun i hi => checked_range ckGL_48_m_49 (by omega) (by omega)
private def k0_48 : Nat → Bool := fun i => f5FastKGL true 48 i p row0_48 col0_48
private theorem ck0_48_0 : rangeCheck 0 10 k0_48 = true := by decide +kernel
private theorem ck0_48_1 : rangeCheck 10 10 k0_48 = true := by decide +kernel
private theorem ck0_48_2 : rangeCheck 20 10 k0_48 = true := by decide +kernel
private theorem ck0_48_3 : rangeCheck 30 10 k0_48 = true := by decide +kernel
private theorem ck0_48_4 : rangeCheck 40 9 k0_48 = true := by decide +kernel
private theorem ck0_48_m_20 : rangeCheck 0 20 k0_48 = true := concatenate 0 10 10 ck0_48_0 ck0_48_1
private theorem ck0_48_m_30 : rangeCheck 0 30 k0_48 = true := concatenate 0 20 10 ck0_48_m_20 ck0_48_2
private theorem ck0_48_m_40 : rangeCheck 0 40 k0_48 = true := concatenate 0 30 10 ck0_48_m_30 ck0_48_3
private theorem ck0_48_m_49 : rangeCheck 0 49 k0_48 = true := concatenate 0 40 9 ck0_48_m_40 ck0_48_4
theorem k0_48_ok : ∀ i ≤ 48, f5FastKGL true 48 i p row0_48 col0_48 = true :=
  fun i hi => checked_range ck0_48_m_49 (by omega) (by omega)
theorem p_49 : WeightOK 16 49 (p.getD 49 0) = true := by decide +kernel
theorem a_49 : WeightOK 2 49 (a.getD 49 0) = true := by decide +kernel
theorem eL_49 : f5TermLOK 49 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_49 : f5TermGOK 49 (endsG.getD 0 0) = true := by decide +kernel
private def kG_49 : Nat → Bool := fun i => f5FastKG 49 i p rowG_49 colG_49
private theorem ckG_49_0 : rangeCheck 0 10 kG_49 = true := by decide +kernel
private theorem ckG_49_1 : rangeCheck 10 10 kG_49 = true := by decide +kernel
private theorem ckG_49_2 : rangeCheck 20 10 kG_49 = true := by decide +kernel
private theorem ckG_49_3 : rangeCheck 30 10 kG_49 = true := by decide +kernel
private theorem ckG_49_4 : rangeCheck 40 10 kG_49 = true := by decide +kernel
private theorem ckG_49_m_20 : rangeCheck 0 20 kG_49 = true := concatenate 0 10 10 ckG_49_0 ckG_49_1
private theorem ckG_49_m_30 : rangeCheck 0 30 kG_49 = true := concatenate 0 20 10 ckG_49_m_20 ckG_49_2
private theorem ckG_49_m_40 : rangeCheck 0 40 kG_49 = true := concatenate 0 30 10 ckG_49_m_30 ckG_49_3
private theorem ckG_49_m_50 : rangeCheck 0 50 kG_49 = true := concatenate 0 40 10 ckG_49_m_40 ckG_49_4
theorem kG_49_ok : ∀ i ≤ 49, f5FastKG 49 i p rowG_49 colG_49 = true :=
  fun i hi => checked_range ckG_49_m_50 (by omega) (by omega)
private def kGL_49 : Nat → Bool := fun i => f5FastKGL false 49 i p rowGL_49 colGL_49
private theorem ckGL_49_0 : rangeCheck 0 10 kGL_49 = true := by decide +kernel
private theorem ckGL_49_1 : rangeCheck 10 10 kGL_49 = true := by decide +kernel
private theorem ckGL_49_2 : rangeCheck 20 10 kGL_49 = true := by decide +kernel
private theorem ckGL_49_3 : rangeCheck 30 10 kGL_49 = true := by decide +kernel
private theorem ckGL_49_4 : rangeCheck 40 10 kGL_49 = true := by decide +kernel
private theorem ckGL_49_m_20 : rangeCheck 0 20 kGL_49 = true := concatenate 0 10 10 ckGL_49_0 ckGL_49_1
private theorem ckGL_49_m_30 : rangeCheck 0 30 kGL_49 = true := concatenate 0 20 10 ckGL_49_m_20 ckGL_49_2
private theorem ckGL_49_m_40 : rangeCheck 0 40 kGL_49 = true := concatenate 0 30 10 ckGL_49_m_30 ckGL_49_3
private theorem ckGL_49_m_50 : rangeCheck 0 50 kGL_49 = true := concatenate 0 40 10 ckGL_49_m_40 ckGL_49_4
theorem kGL_49_ok : ∀ i ≤ 49, f5FastKGL false 49 i p rowGL_49 colGL_49 = true :=
  fun i hi => checked_range ckGL_49_m_50 (by omega) (by omega)
private def k0_49 : Nat → Bool := fun i => f5FastKGL true 49 i p row0_49 col0_49
private theorem ck0_49_0 : rangeCheck 0 10 k0_49 = true := by decide +kernel
private theorem ck0_49_1 : rangeCheck 10 10 k0_49 = true := by decide +kernel
private theorem ck0_49_2 : rangeCheck 20 10 k0_49 = true := by decide +kernel
private theorem ck0_49_3 : rangeCheck 30 10 k0_49 = true := by decide +kernel
private theorem ck0_49_4 : rangeCheck 40 10 k0_49 = true := by decide +kernel
private theorem ck0_49_m_20 : rangeCheck 0 20 k0_49 = true := concatenate 0 10 10 ck0_49_0 ck0_49_1
private theorem ck0_49_m_30 : rangeCheck 0 30 k0_49 = true := concatenate 0 20 10 ck0_49_m_20 ck0_49_2
private theorem ck0_49_m_40 : rangeCheck 0 40 k0_49 = true := concatenate 0 30 10 ck0_49_m_30 ck0_49_3
private theorem ck0_49_m_50 : rangeCheck 0 50 k0_49 = true := concatenate 0 40 10 ck0_49_m_40 ck0_49_4
theorem k0_49_ok : ∀ i ≤ 49, f5FastKGL true 49 i p row0_49 col0_49 = true :=
  fun i hi => checked_range ck0_49_m_50 (by omega) (by omega)
theorem p_50 : WeightOK 16 50 (p.getD 50 0) = true := by decide +kernel
theorem a_50 : WeightOK 2 50 (a.getD 50 0) = true := by decide +kernel
theorem eL_50 : f5TermLOK 50 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_50 : f5TermGOK 50 (endsG.getD 0 0) = true := by decide +kernel
private def kG_50 : Nat → Bool := fun i => f5FastKG 50 i p rowG_50 colG_50
private theorem ckG_50_0 : rangeCheck 0 10 kG_50 = true := by decide +kernel
private theorem ckG_50_1 : rangeCheck 10 10 kG_50 = true := by decide +kernel
private theorem ckG_50_2 : rangeCheck 20 10 kG_50 = true := by decide +kernel
private theorem ckG_50_3 : rangeCheck 30 10 kG_50 = true := by decide +kernel
private theorem ckG_50_4 : rangeCheck 40 10 kG_50 = true := by decide +kernel
private theorem ckG_50_5 : rangeCheck 50 1 kG_50 = true := by decide +kernel
private theorem ckG_50_m_20 : rangeCheck 0 20 kG_50 = true := concatenate 0 10 10 ckG_50_0 ckG_50_1
private theorem ckG_50_m_30 : rangeCheck 0 30 kG_50 = true := concatenate 0 20 10 ckG_50_m_20 ckG_50_2
private theorem ckG_50_m_40 : rangeCheck 0 40 kG_50 = true := concatenate 0 30 10 ckG_50_m_30 ckG_50_3
private theorem ckG_50_m_50 : rangeCheck 0 50 kG_50 = true := concatenate 0 40 10 ckG_50_m_40 ckG_50_4
private theorem ckG_50_m_51 : rangeCheck 0 51 kG_50 = true := concatenate 0 50 1 ckG_50_m_50 ckG_50_5
theorem kG_50_ok : ∀ i ≤ 50, f5FastKG 50 i p rowG_50 colG_50 = true :=
  fun i hi => checked_range ckG_50_m_51 (by omega) (by omega)
private def kGL_50 : Nat → Bool := fun i => f5FastKGL false 50 i p rowGL_50 colGL_50
private theorem ckGL_50_0 : rangeCheck 0 10 kGL_50 = true := by decide +kernel
private theorem ckGL_50_1 : rangeCheck 10 10 kGL_50 = true := by decide +kernel
private theorem ckGL_50_2 : rangeCheck 20 10 kGL_50 = true := by decide +kernel
private theorem ckGL_50_3 : rangeCheck 30 10 kGL_50 = true := by decide +kernel
private theorem ckGL_50_4 : rangeCheck 40 10 kGL_50 = true := by decide +kernel
private theorem ckGL_50_5 : rangeCheck 50 1 kGL_50 = true := by decide +kernel
private theorem ckGL_50_m_20 : rangeCheck 0 20 kGL_50 = true := concatenate 0 10 10 ckGL_50_0 ckGL_50_1
private theorem ckGL_50_m_30 : rangeCheck 0 30 kGL_50 = true := concatenate 0 20 10 ckGL_50_m_20 ckGL_50_2
private theorem ckGL_50_m_40 : rangeCheck 0 40 kGL_50 = true := concatenate 0 30 10 ckGL_50_m_30 ckGL_50_3
private theorem ckGL_50_m_50 : rangeCheck 0 50 kGL_50 = true := concatenate 0 40 10 ckGL_50_m_40 ckGL_50_4
private theorem ckGL_50_m_51 : rangeCheck 0 51 kGL_50 = true := concatenate 0 50 1 ckGL_50_m_50 ckGL_50_5
theorem kGL_50_ok : ∀ i ≤ 50, f5FastKGL false 50 i p rowGL_50 colGL_50 = true :=
  fun i hi => checked_range ckGL_50_m_51 (by omega) (by omega)
private def k0_50 : Nat → Bool := fun i => f5FastKGL true 50 i p row0_50 col0_50
private theorem ck0_50_0 : rangeCheck 0 10 k0_50 = true := by decide +kernel
private theorem ck0_50_1 : rangeCheck 10 10 k0_50 = true := by decide +kernel
private theorem ck0_50_2 : rangeCheck 20 10 k0_50 = true := by decide +kernel
private theorem ck0_50_3 : rangeCheck 30 10 k0_50 = true := by decide +kernel
private theorem ck0_50_4 : rangeCheck 40 10 k0_50 = true := by decide +kernel
private theorem ck0_50_5 : rangeCheck 50 1 k0_50 = true := by decide +kernel
private theorem ck0_50_m_20 : rangeCheck 0 20 k0_50 = true := concatenate 0 10 10 ck0_50_0 ck0_50_1
private theorem ck0_50_m_30 : rangeCheck 0 30 k0_50 = true := concatenate 0 20 10 ck0_50_m_20 ck0_50_2
private theorem ck0_50_m_40 : rangeCheck 0 40 k0_50 = true := concatenate 0 30 10 ck0_50_m_30 ck0_50_3
private theorem ck0_50_m_50 : rangeCheck 0 50 k0_50 = true := concatenate 0 40 10 ck0_50_m_40 ck0_50_4
private theorem ck0_50_m_51 : rangeCheck 0 51 k0_50 = true := concatenate 0 50 1 ck0_50_m_50 ck0_50_5
theorem k0_50_ok : ∀ i ≤ 50, f5FastKGL true 50 i p row0_50 col0_50 = true :=
  fun i hi => checked_range ck0_50_m_51 (by omega) (by omega)
theorem p_51 : WeightOK 16 51 (p.getD 51 0) = true := by decide +kernel
theorem a_51 : WeightOK 2 51 (a.getD 51 0) = true := by decide +kernel
theorem eL_51 : f5TermLOK 51 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_51 : f5TermGOK 51 (endsG.getD 0 0) = true := by decide +kernel
private def kG_51 : Nat → Bool := fun i => f5FastKG 51 i p rowG_51 colG_51
private theorem ckG_51_0 : rangeCheck 0 10 kG_51 = true := by decide +kernel
private theorem ckG_51_1 : rangeCheck 10 10 kG_51 = true := by decide +kernel
private theorem ckG_51_2 : rangeCheck 20 10 kG_51 = true := by decide +kernel
private theorem ckG_51_3 : rangeCheck 30 10 kG_51 = true := by decide +kernel
private theorem ckG_51_4 : rangeCheck 40 10 kG_51 = true := by decide +kernel
private theorem ckG_51_5 : rangeCheck 50 2 kG_51 = true := by decide +kernel
private theorem ckG_51_m_20 : rangeCheck 0 20 kG_51 = true := concatenate 0 10 10 ckG_51_0 ckG_51_1
private theorem ckG_51_m_30 : rangeCheck 0 30 kG_51 = true := concatenate 0 20 10 ckG_51_m_20 ckG_51_2
private theorem ckG_51_m_40 : rangeCheck 0 40 kG_51 = true := concatenate 0 30 10 ckG_51_m_30 ckG_51_3
private theorem ckG_51_m_50 : rangeCheck 0 50 kG_51 = true := concatenate 0 40 10 ckG_51_m_40 ckG_51_4
private theorem ckG_51_m_52 : rangeCheck 0 52 kG_51 = true := concatenate 0 50 2 ckG_51_m_50 ckG_51_5
theorem kG_51_ok : ∀ i ≤ 51, f5FastKG 51 i p rowG_51 colG_51 = true :=
  fun i hi => checked_range ckG_51_m_52 (by omega) (by omega)
private def kGL_51 : Nat → Bool := fun i => f5FastKGL false 51 i p rowGL_51 colGL_51
private theorem ckGL_51_0 : rangeCheck 0 10 kGL_51 = true := by decide +kernel
private theorem ckGL_51_1 : rangeCheck 10 10 kGL_51 = true := by decide +kernel
private theorem ckGL_51_2 : rangeCheck 20 10 kGL_51 = true := by decide +kernel
private theorem ckGL_51_3 : rangeCheck 30 10 kGL_51 = true := by decide +kernel
private theorem ckGL_51_4 : rangeCheck 40 10 kGL_51 = true := by decide +kernel
private theorem ckGL_51_5 : rangeCheck 50 2 kGL_51 = true := by decide +kernel
private theorem ckGL_51_m_20 : rangeCheck 0 20 kGL_51 = true := concatenate 0 10 10 ckGL_51_0 ckGL_51_1
private theorem ckGL_51_m_30 : rangeCheck 0 30 kGL_51 = true := concatenate 0 20 10 ckGL_51_m_20 ckGL_51_2
private theorem ckGL_51_m_40 : rangeCheck 0 40 kGL_51 = true := concatenate 0 30 10 ckGL_51_m_30 ckGL_51_3
private theorem ckGL_51_m_50 : rangeCheck 0 50 kGL_51 = true := concatenate 0 40 10 ckGL_51_m_40 ckGL_51_4
private theorem ckGL_51_m_52 : rangeCheck 0 52 kGL_51 = true := concatenate 0 50 2 ckGL_51_m_50 ckGL_51_5
theorem kGL_51_ok : ∀ i ≤ 51, f5FastKGL false 51 i p rowGL_51 colGL_51 = true :=
  fun i hi => checked_range ckGL_51_m_52 (by omega) (by omega)
private def k0_51 : Nat → Bool := fun i => f5FastKGL true 51 i p row0_51 col0_51
private theorem ck0_51_0 : rangeCheck 0 10 k0_51 = true := by decide +kernel
private theorem ck0_51_1 : rangeCheck 10 10 k0_51 = true := by decide +kernel
private theorem ck0_51_2 : rangeCheck 20 10 k0_51 = true := by decide +kernel
private theorem ck0_51_3 : rangeCheck 30 10 k0_51 = true := by decide +kernel
private theorem ck0_51_4 : rangeCheck 40 10 k0_51 = true := by decide +kernel
private theorem ck0_51_5 : rangeCheck 50 2 k0_51 = true := by decide +kernel
private theorem ck0_51_m_20 : rangeCheck 0 20 k0_51 = true := concatenate 0 10 10 ck0_51_0 ck0_51_1
private theorem ck0_51_m_30 : rangeCheck 0 30 k0_51 = true := concatenate 0 20 10 ck0_51_m_20 ck0_51_2
private theorem ck0_51_m_40 : rangeCheck 0 40 k0_51 = true := concatenate 0 30 10 ck0_51_m_30 ck0_51_3
private theorem ck0_51_m_50 : rangeCheck 0 50 k0_51 = true := concatenate 0 40 10 ck0_51_m_40 ck0_51_4
private theorem ck0_51_m_52 : rangeCheck 0 52 k0_51 = true := concatenate 0 50 2 ck0_51_m_50 ck0_51_5
theorem k0_51_ok : ∀ i ≤ 51, f5FastKGL true 51 i p row0_51 col0_51 = true :=
  fun i hi => checked_range ck0_51_m_52 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck4
