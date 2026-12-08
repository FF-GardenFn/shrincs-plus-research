import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals2

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck2
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals2

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_37 : WeightOK 16 37 (p.getD 37 0) = true := by decide +kernel
theorem a_37 : WeightOK 2 37 (a.getD 37 0) = true := by decide +kernel
theorem eL_37 : f5TermLOK 37 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_37 : f5TermGOK 37 (endsG.getD 0 0) = true := by decide +kernel
private def kG_37 : Nat → Bool := fun i => f5FastKG 37 i p rowG_37 colG_37
private theorem ckG_37_0 : rangeCheck 0 10 kG_37 = true := by decide +kernel
private theorem ckG_37_1 : rangeCheck 10 10 kG_37 = true := by decide +kernel
private theorem ckG_37_2 : rangeCheck 20 10 kG_37 = true := by decide +kernel
private theorem ckG_37_3 : rangeCheck 30 8 kG_37 = true := by decide +kernel
private theorem ckG_37_m_20 : rangeCheck 0 20 kG_37 = true := concatenate 0 10 10 ckG_37_0 ckG_37_1
private theorem ckG_37_m_30 : rangeCheck 0 30 kG_37 = true := concatenate 0 20 10 ckG_37_m_20 ckG_37_2
private theorem ckG_37_m_38 : rangeCheck 0 38 kG_37 = true := concatenate 0 30 8 ckG_37_m_30 ckG_37_3
theorem kG_37_ok : ∀ i ≤ 37, f5FastKG 37 i p rowG_37 colG_37 = true :=
  fun i hi => checked_range ckG_37_m_38 (by omega) (by omega)
private def kGL_37 : Nat → Bool := fun i => f5FastKGL false 37 i p rowGL_37 colGL_37
private theorem ckGL_37_0 : rangeCheck 0 10 kGL_37 = true := by decide +kernel
private theorem ckGL_37_1 : rangeCheck 10 10 kGL_37 = true := by decide +kernel
private theorem ckGL_37_2 : rangeCheck 20 10 kGL_37 = true := by decide +kernel
private theorem ckGL_37_3 : rangeCheck 30 8 kGL_37 = true := by decide +kernel
private theorem ckGL_37_m_20 : rangeCheck 0 20 kGL_37 = true := concatenate 0 10 10 ckGL_37_0 ckGL_37_1
private theorem ckGL_37_m_30 : rangeCheck 0 30 kGL_37 = true := concatenate 0 20 10 ckGL_37_m_20 ckGL_37_2
private theorem ckGL_37_m_38 : rangeCheck 0 38 kGL_37 = true := concatenate 0 30 8 ckGL_37_m_30 ckGL_37_3
theorem kGL_37_ok : ∀ i ≤ 37, f5FastKGL false 37 i p rowGL_37 colGL_37 = true :=
  fun i hi => checked_range ckGL_37_m_38 (by omega) (by omega)
private def k0_37 : Nat → Bool := fun i => f5FastKGL true 37 i p row0_37 col0_37
private theorem ck0_37_0 : rangeCheck 0 10 k0_37 = true := by decide +kernel
private theorem ck0_37_1 : rangeCheck 10 10 k0_37 = true := by decide +kernel
private theorem ck0_37_2 : rangeCheck 20 10 k0_37 = true := by decide +kernel
private theorem ck0_37_3 : rangeCheck 30 8 k0_37 = true := by decide +kernel
private theorem ck0_37_m_20 : rangeCheck 0 20 k0_37 = true := concatenate 0 10 10 ck0_37_0 ck0_37_1
private theorem ck0_37_m_30 : rangeCheck 0 30 k0_37 = true := concatenate 0 20 10 ck0_37_m_20 ck0_37_2
private theorem ck0_37_m_38 : rangeCheck 0 38 k0_37 = true := concatenate 0 30 8 ck0_37_m_30 ck0_37_3
theorem k0_37_ok : ∀ i ≤ 37, f5FastKGL true 37 i p row0_37 col0_37 = true :=
  fun i hi => checked_range ck0_37_m_38 (by omega) (by omega)
theorem p_38 : WeightOK 16 38 (p.getD 38 0) = true := by decide +kernel
theorem a_38 : WeightOK 2 38 (a.getD 38 0) = true := by decide +kernel
theorem eL_38 : f5TermLOK 38 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_38 : f5TermGOK 38 (endsG.getD 0 0) = true := by decide +kernel
private def kG_38 : Nat → Bool := fun i => f5FastKG 38 i p rowG_38 colG_38
private theorem ckG_38_0 : rangeCheck 0 10 kG_38 = true := by decide +kernel
private theorem ckG_38_1 : rangeCheck 10 10 kG_38 = true := by decide +kernel
private theorem ckG_38_2 : rangeCheck 20 10 kG_38 = true := by decide +kernel
private theorem ckG_38_3 : rangeCheck 30 9 kG_38 = true := by decide +kernel
private theorem ckG_38_m_20 : rangeCheck 0 20 kG_38 = true := concatenate 0 10 10 ckG_38_0 ckG_38_1
private theorem ckG_38_m_30 : rangeCheck 0 30 kG_38 = true := concatenate 0 20 10 ckG_38_m_20 ckG_38_2
private theorem ckG_38_m_39 : rangeCheck 0 39 kG_38 = true := concatenate 0 30 9 ckG_38_m_30 ckG_38_3
theorem kG_38_ok : ∀ i ≤ 38, f5FastKG 38 i p rowG_38 colG_38 = true :=
  fun i hi => checked_range ckG_38_m_39 (by omega) (by omega)
private def kGL_38 : Nat → Bool := fun i => f5FastKGL false 38 i p rowGL_38 colGL_38
private theorem ckGL_38_0 : rangeCheck 0 10 kGL_38 = true := by decide +kernel
private theorem ckGL_38_1 : rangeCheck 10 10 kGL_38 = true := by decide +kernel
private theorem ckGL_38_2 : rangeCheck 20 10 kGL_38 = true := by decide +kernel
private theorem ckGL_38_3 : rangeCheck 30 9 kGL_38 = true := by decide +kernel
private theorem ckGL_38_m_20 : rangeCheck 0 20 kGL_38 = true := concatenate 0 10 10 ckGL_38_0 ckGL_38_1
private theorem ckGL_38_m_30 : rangeCheck 0 30 kGL_38 = true := concatenate 0 20 10 ckGL_38_m_20 ckGL_38_2
private theorem ckGL_38_m_39 : rangeCheck 0 39 kGL_38 = true := concatenate 0 30 9 ckGL_38_m_30 ckGL_38_3
theorem kGL_38_ok : ∀ i ≤ 38, f5FastKGL false 38 i p rowGL_38 colGL_38 = true :=
  fun i hi => checked_range ckGL_38_m_39 (by omega) (by omega)
private def k0_38 : Nat → Bool := fun i => f5FastKGL true 38 i p row0_38 col0_38
private theorem ck0_38_0 : rangeCheck 0 10 k0_38 = true := by decide +kernel
private theorem ck0_38_1 : rangeCheck 10 10 k0_38 = true := by decide +kernel
private theorem ck0_38_2 : rangeCheck 20 10 k0_38 = true := by decide +kernel
private theorem ck0_38_3 : rangeCheck 30 9 k0_38 = true := by decide +kernel
private theorem ck0_38_m_20 : rangeCheck 0 20 k0_38 = true := concatenate 0 10 10 ck0_38_0 ck0_38_1
private theorem ck0_38_m_30 : rangeCheck 0 30 k0_38 = true := concatenate 0 20 10 ck0_38_m_20 ck0_38_2
private theorem ck0_38_m_39 : rangeCheck 0 39 k0_38 = true := concatenate 0 30 9 ck0_38_m_30 ck0_38_3
theorem k0_38_ok : ∀ i ≤ 38, f5FastKGL true 38 i p row0_38 col0_38 = true :=
  fun i hi => checked_range ck0_38_m_39 (by omega) (by omega)
theorem p_39 : WeightOK 16 39 (p.getD 39 0) = true := by decide +kernel
theorem a_39 : WeightOK 2 39 (a.getD 39 0) = true := by decide +kernel
theorem eL_39 : f5TermLOK 39 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_39 : f5TermGOK 39 (endsG.getD 0 0) = true := by decide +kernel
private def kG_39 : Nat → Bool := fun i => f5FastKG 39 i p rowG_39 colG_39
private theorem ckG_39_0 : rangeCheck 0 10 kG_39 = true := by decide +kernel
private theorem ckG_39_1 : rangeCheck 10 10 kG_39 = true := by decide +kernel
private theorem ckG_39_2 : rangeCheck 20 10 kG_39 = true := by decide +kernel
private theorem ckG_39_3 : rangeCheck 30 10 kG_39 = true := by decide +kernel
private theorem ckG_39_m_20 : rangeCheck 0 20 kG_39 = true := concatenate 0 10 10 ckG_39_0 ckG_39_1
private theorem ckG_39_m_30 : rangeCheck 0 30 kG_39 = true := concatenate 0 20 10 ckG_39_m_20 ckG_39_2
private theorem ckG_39_m_40 : rangeCheck 0 40 kG_39 = true := concatenate 0 30 10 ckG_39_m_30 ckG_39_3
theorem kG_39_ok : ∀ i ≤ 39, f5FastKG 39 i p rowG_39 colG_39 = true :=
  fun i hi => checked_range ckG_39_m_40 (by omega) (by omega)
private def kGL_39 : Nat → Bool := fun i => f5FastKGL false 39 i p rowGL_39 colGL_39
private theorem ckGL_39_0 : rangeCheck 0 10 kGL_39 = true := by decide +kernel
private theorem ckGL_39_1 : rangeCheck 10 10 kGL_39 = true := by decide +kernel
private theorem ckGL_39_2 : rangeCheck 20 10 kGL_39 = true := by decide +kernel
private theorem ckGL_39_3 : rangeCheck 30 10 kGL_39 = true := by decide +kernel
private theorem ckGL_39_m_20 : rangeCheck 0 20 kGL_39 = true := concatenate 0 10 10 ckGL_39_0 ckGL_39_1
private theorem ckGL_39_m_30 : rangeCheck 0 30 kGL_39 = true := concatenate 0 20 10 ckGL_39_m_20 ckGL_39_2
private theorem ckGL_39_m_40 : rangeCheck 0 40 kGL_39 = true := concatenate 0 30 10 ckGL_39_m_30 ckGL_39_3
theorem kGL_39_ok : ∀ i ≤ 39, f5FastKGL false 39 i p rowGL_39 colGL_39 = true :=
  fun i hi => checked_range ckGL_39_m_40 (by omega) (by omega)
private def k0_39 : Nat → Bool := fun i => f5FastKGL true 39 i p row0_39 col0_39
private theorem ck0_39_0 : rangeCheck 0 10 k0_39 = true := by decide +kernel
private theorem ck0_39_1 : rangeCheck 10 10 k0_39 = true := by decide +kernel
private theorem ck0_39_2 : rangeCheck 20 10 k0_39 = true := by decide +kernel
private theorem ck0_39_3 : rangeCheck 30 10 k0_39 = true := by decide +kernel
private theorem ck0_39_m_20 : rangeCheck 0 20 k0_39 = true := concatenate 0 10 10 ck0_39_0 ck0_39_1
private theorem ck0_39_m_30 : rangeCheck 0 30 k0_39 = true := concatenate 0 20 10 ck0_39_m_20 ck0_39_2
private theorem ck0_39_m_40 : rangeCheck 0 40 k0_39 = true := concatenate 0 30 10 ck0_39_m_30 ck0_39_3
theorem k0_39_ok : ∀ i ≤ 39, f5FastKGL true 39 i p row0_39 col0_39 = true :=
  fun i hi => checked_range ck0_39_m_40 (by omega) (by omega)
theorem p_40 : WeightOK 16 40 (p.getD 40 0) = true := by decide +kernel
theorem a_40 : WeightOK 2 40 (a.getD 40 0) = true := by decide +kernel
theorem eL_40 : f5TermLOK 40 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_40 : f5TermGOK 40 (endsG.getD 0 0) = true := by decide +kernel
private def kG_40 : Nat → Bool := fun i => f5FastKG 40 i p rowG_40 colG_40
private theorem ckG_40_0 : rangeCheck 0 10 kG_40 = true := by decide +kernel
private theorem ckG_40_1 : rangeCheck 10 10 kG_40 = true := by decide +kernel
private theorem ckG_40_2 : rangeCheck 20 10 kG_40 = true := by decide +kernel
private theorem ckG_40_3 : rangeCheck 30 10 kG_40 = true := by decide +kernel
private theorem ckG_40_4 : rangeCheck 40 1 kG_40 = true := by decide +kernel
private theorem ckG_40_m_20 : rangeCheck 0 20 kG_40 = true := concatenate 0 10 10 ckG_40_0 ckG_40_1
private theorem ckG_40_m_30 : rangeCheck 0 30 kG_40 = true := concatenate 0 20 10 ckG_40_m_20 ckG_40_2
private theorem ckG_40_m_40 : rangeCheck 0 40 kG_40 = true := concatenate 0 30 10 ckG_40_m_30 ckG_40_3
private theorem ckG_40_m_41 : rangeCheck 0 41 kG_40 = true := concatenate 0 40 1 ckG_40_m_40 ckG_40_4
theorem kG_40_ok : ∀ i ≤ 40, f5FastKG 40 i p rowG_40 colG_40 = true :=
  fun i hi => checked_range ckG_40_m_41 (by omega) (by omega)
private def kGL_40 : Nat → Bool := fun i => f5FastKGL false 40 i p rowGL_40 colGL_40
private theorem ckGL_40_0 : rangeCheck 0 10 kGL_40 = true := by decide +kernel
private theorem ckGL_40_1 : rangeCheck 10 10 kGL_40 = true := by decide +kernel
private theorem ckGL_40_2 : rangeCheck 20 10 kGL_40 = true := by decide +kernel
private theorem ckGL_40_3 : rangeCheck 30 10 kGL_40 = true := by decide +kernel
private theorem ckGL_40_4 : rangeCheck 40 1 kGL_40 = true := by decide +kernel
private theorem ckGL_40_m_20 : rangeCheck 0 20 kGL_40 = true := concatenate 0 10 10 ckGL_40_0 ckGL_40_1
private theorem ckGL_40_m_30 : rangeCheck 0 30 kGL_40 = true := concatenate 0 20 10 ckGL_40_m_20 ckGL_40_2
private theorem ckGL_40_m_40 : rangeCheck 0 40 kGL_40 = true := concatenate 0 30 10 ckGL_40_m_30 ckGL_40_3
private theorem ckGL_40_m_41 : rangeCheck 0 41 kGL_40 = true := concatenate 0 40 1 ckGL_40_m_40 ckGL_40_4
theorem kGL_40_ok : ∀ i ≤ 40, f5FastKGL false 40 i p rowGL_40 colGL_40 = true :=
  fun i hi => checked_range ckGL_40_m_41 (by omega) (by omega)
private def k0_40 : Nat → Bool := fun i => f5FastKGL true 40 i p row0_40 col0_40
private theorem ck0_40_0 : rangeCheck 0 10 k0_40 = true := by decide +kernel
private theorem ck0_40_1 : rangeCheck 10 10 k0_40 = true := by decide +kernel
private theorem ck0_40_2 : rangeCheck 20 10 k0_40 = true := by decide +kernel
private theorem ck0_40_3 : rangeCheck 30 10 k0_40 = true := by decide +kernel
private theorem ck0_40_4 : rangeCheck 40 1 k0_40 = true := by decide +kernel
private theorem ck0_40_m_20 : rangeCheck 0 20 k0_40 = true := concatenate 0 10 10 ck0_40_0 ck0_40_1
private theorem ck0_40_m_30 : rangeCheck 0 30 k0_40 = true := concatenate 0 20 10 ck0_40_m_20 ck0_40_2
private theorem ck0_40_m_40 : rangeCheck 0 40 k0_40 = true := concatenate 0 30 10 ck0_40_m_30 ck0_40_3
private theorem ck0_40_m_41 : rangeCheck 0 41 k0_40 = true := concatenate 0 40 1 ck0_40_m_40 ck0_40_4
theorem k0_40_ok : ∀ i ≤ 40, f5FastKGL true 40 i p row0_40 col0_40 = true :=
  fun i hi => checked_range ck0_40_m_41 (by omega) (by omega)
theorem p_41 : WeightOK 16 41 (p.getD 41 0) = true := by decide +kernel
theorem a_41 : WeightOK 2 41 (a.getD 41 0) = true := by decide +kernel
theorem eL_41 : f5TermLOK 41 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_41 : f5TermGOK 41 (endsG.getD 0 0) = true := by decide +kernel
private def kG_41 : Nat → Bool := fun i => f5FastKG 41 i p rowG_41 colG_41
private theorem ckG_41_0 : rangeCheck 0 10 kG_41 = true := by decide +kernel
private theorem ckG_41_1 : rangeCheck 10 10 kG_41 = true := by decide +kernel
private theorem ckG_41_2 : rangeCheck 20 10 kG_41 = true := by decide +kernel
private theorem ckG_41_3 : rangeCheck 30 10 kG_41 = true := by decide +kernel
private theorem ckG_41_4 : rangeCheck 40 2 kG_41 = true := by decide +kernel
private theorem ckG_41_m_20 : rangeCheck 0 20 kG_41 = true := concatenate 0 10 10 ckG_41_0 ckG_41_1
private theorem ckG_41_m_30 : rangeCheck 0 30 kG_41 = true := concatenate 0 20 10 ckG_41_m_20 ckG_41_2
private theorem ckG_41_m_40 : rangeCheck 0 40 kG_41 = true := concatenate 0 30 10 ckG_41_m_30 ckG_41_3
private theorem ckG_41_m_42 : rangeCheck 0 42 kG_41 = true := concatenate 0 40 2 ckG_41_m_40 ckG_41_4
theorem kG_41_ok : ∀ i ≤ 41, f5FastKG 41 i p rowG_41 colG_41 = true :=
  fun i hi => checked_range ckG_41_m_42 (by omega) (by omega)
private def kGL_41 : Nat → Bool := fun i => f5FastKGL false 41 i p rowGL_41 colGL_41
private theorem ckGL_41_0 : rangeCheck 0 10 kGL_41 = true := by decide +kernel
private theorem ckGL_41_1 : rangeCheck 10 10 kGL_41 = true := by decide +kernel
private theorem ckGL_41_2 : rangeCheck 20 10 kGL_41 = true := by decide +kernel
private theorem ckGL_41_3 : rangeCheck 30 10 kGL_41 = true := by decide +kernel
private theorem ckGL_41_4 : rangeCheck 40 2 kGL_41 = true := by decide +kernel
private theorem ckGL_41_m_20 : rangeCheck 0 20 kGL_41 = true := concatenate 0 10 10 ckGL_41_0 ckGL_41_1
private theorem ckGL_41_m_30 : rangeCheck 0 30 kGL_41 = true := concatenate 0 20 10 ckGL_41_m_20 ckGL_41_2
private theorem ckGL_41_m_40 : rangeCheck 0 40 kGL_41 = true := concatenate 0 30 10 ckGL_41_m_30 ckGL_41_3
private theorem ckGL_41_m_42 : rangeCheck 0 42 kGL_41 = true := concatenate 0 40 2 ckGL_41_m_40 ckGL_41_4
theorem kGL_41_ok : ∀ i ≤ 41, f5FastKGL false 41 i p rowGL_41 colGL_41 = true :=
  fun i hi => checked_range ckGL_41_m_42 (by omega) (by omega)
private def k0_41 : Nat → Bool := fun i => f5FastKGL true 41 i p row0_41 col0_41
private theorem ck0_41_0 : rangeCheck 0 10 k0_41 = true := by decide +kernel
private theorem ck0_41_1 : rangeCheck 10 10 k0_41 = true := by decide +kernel
private theorem ck0_41_2 : rangeCheck 20 10 k0_41 = true := by decide +kernel
private theorem ck0_41_3 : rangeCheck 30 10 k0_41 = true := by decide +kernel
private theorem ck0_41_4 : rangeCheck 40 2 k0_41 = true := by decide +kernel
private theorem ck0_41_m_20 : rangeCheck 0 20 k0_41 = true := concatenate 0 10 10 ck0_41_0 ck0_41_1
private theorem ck0_41_m_30 : rangeCheck 0 30 k0_41 = true := concatenate 0 20 10 ck0_41_m_20 ck0_41_2
private theorem ck0_41_m_40 : rangeCheck 0 40 k0_41 = true := concatenate 0 30 10 ck0_41_m_30 ck0_41_3
private theorem ck0_41_m_42 : rangeCheck 0 42 k0_41 = true := concatenate 0 40 2 ck0_41_m_40 ck0_41_4
theorem k0_41_ok : ∀ i ≤ 41, f5FastKGL true 41 i p row0_41 col0_41 = true :=
  fun i hi => checked_range ck0_41_m_42 (by omega) (by omega)
theorem p_42 : WeightOK 16 42 (p.getD 42 0) = true := by decide +kernel
theorem a_42 : WeightOK 2 42 (a.getD 42 0) = true := by decide +kernel
theorem eL_42 : f5TermLOK 42 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_42 : f5TermGOK 42 (endsG.getD 0 0) = true := by decide +kernel
private def kG_42 : Nat → Bool := fun i => f5FastKG 42 i p rowG_42 colG_42
private theorem ckG_42_0 : rangeCheck 0 10 kG_42 = true := by decide +kernel
private theorem ckG_42_1 : rangeCheck 10 10 kG_42 = true := by decide +kernel
private theorem ckG_42_2 : rangeCheck 20 10 kG_42 = true := by decide +kernel
private theorem ckG_42_3 : rangeCheck 30 10 kG_42 = true := by decide +kernel
private theorem ckG_42_4 : rangeCheck 40 3 kG_42 = true := by decide +kernel
private theorem ckG_42_m_20 : rangeCheck 0 20 kG_42 = true := concatenate 0 10 10 ckG_42_0 ckG_42_1
private theorem ckG_42_m_30 : rangeCheck 0 30 kG_42 = true := concatenate 0 20 10 ckG_42_m_20 ckG_42_2
private theorem ckG_42_m_40 : rangeCheck 0 40 kG_42 = true := concatenate 0 30 10 ckG_42_m_30 ckG_42_3
private theorem ckG_42_m_43 : rangeCheck 0 43 kG_42 = true := concatenate 0 40 3 ckG_42_m_40 ckG_42_4
theorem kG_42_ok : ∀ i ≤ 42, f5FastKG 42 i p rowG_42 colG_42 = true :=
  fun i hi => checked_range ckG_42_m_43 (by omega) (by omega)
private def kGL_42 : Nat → Bool := fun i => f5FastKGL false 42 i p rowGL_42 colGL_42
private theorem ckGL_42_0 : rangeCheck 0 10 kGL_42 = true := by decide +kernel
private theorem ckGL_42_1 : rangeCheck 10 10 kGL_42 = true := by decide +kernel
private theorem ckGL_42_2 : rangeCheck 20 10 kGL_42 = true := by decide +kernel
private theorem ckGL_42_3 : rangeCheck 30 10 kGL_42 = true := by decide +kernel
private theorem ckGL_42_4 : rangeCheck 40 3 kGL_42 = true := by decide +kernel
private theorem ckGL_42_m_20 : rangeCheck 0 20 kGL_42 = true := concatenate 0 10 10 ckGL_42_0 ckGL_42_1
private theorem ckGL_42_m_30 : rangeCheck 0 30 kGL_42 = true := concatenate 0 20 10 ckGL_42_m_20 ckGL_42_2
private theorem ckGL_42_m_40 : rangeCheck 0 40 kGL_42 = true := concatenate 0 30 10 ckGL_42_m_30 ckGL_42_3
private theorem ckGL_42_m_43 : rangeCheck 0 43 kGL_42 = true := concatenate 0 40 3 ckGL_42_m_40 ckGL_42_4
theorem kGL_42_ok : ∀ i ≤ 42, f5FastKGL false 42 i p rowGL_42 colGL_42 = true :=
  fun i hi => checked_range ckGL_42_m_43 (by omega) (by omega)
private def k0_42 : Nat → Bool := fun i => f5FastKGL true 42 i p row0_42 col0_42
private theorem ck0_42_0 : rangeCheck 0 10 k0_42 = true := by decide +kernel
private theorem ck0_42_1 : rangeCheck 10 10 k0_42 = true := by decide +kernel
private theorem ck0_42_2 : rangeCheck 20 10 k0_42 = true := by decide +kernel
private theorem ck0_42_3 : rangeCheck 30 10 k0_42 = true := by decide +kernel
private theorem ck0_42_4 : rangeCheck 40 3 k0_42 = true := by decide +kernel
private theorem ck0_42_m_20 : rangeCheck 0 20 k0_42 = true := concatenate 0 10 10 ck0_42_0 ck0_42_1
private theorem ck0_42_m_30 : rangeCheck 0 30 k0_42 = true := concatenate 0 20 10 ck0_42_m_20 ck0_42_2
private theorem ck0_42_m_40 : rangeCheck 0 40 k0_42 = true := concatenate 0 30 10 ck0_42_m_30 ck0_42_3
private theorem ck0_42_m_43 : rangeCheck 0 43 k0_42 = true := concatenate 0 40 3 ck0_42_m_40 ck0_42_4
theorem k0_42_ok : ∀ i ≤ 42, f5FastKGL true 42 i p row0_42 col0_42 = true :=
  fun i hi => checked_range ck0_42_m_43 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck2
