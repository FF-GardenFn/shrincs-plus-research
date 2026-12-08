import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals1

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck1
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals1

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_29 : WeightOK 16 29 (p.getD 29 0) = true := by decide +kernel
theorem a_29 : WeightOK 2 29 (a.getD 29 0) = true := by decide +kernel
theorem eL_29 : f5TermLOK 29 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_29 : f5TermGOK 29 (endsG.getD 0 0) = true := by decide +kernel
private def kG_29 : Nat → Bool := fun i => f5FastKG 29 i p rowG_29 colG_29
private theorem ckG_29_0 : rangeCheck 0 10 kG_29 = true := by decide +kernel
private theorem ckG_29_1 : rangeCheck 10 10 kG_29 = true := by decide +kernel
private theorem ckG_29_2 : rangeCheck 20 10 kG_29 = true := by decide +kernel
private theorem ckG_29_m_20 : rangeCheck 0 20 kG_29 = true := concatenate 0 10 10 ckG_29_0 ckG_29_1
private theorem ckG_29_m_30 : rangeCheck 0 30 kG_29 = true := concatenate 0 20 10 ckG_29_m_20 ckG_29_2
theorem kG_29_ok : ∀ i ≤ 29, f5FastKG 29 i p rowG_29 colG_29 = true :=
  fun i hi => checked_range ckG_29_m_30 (by omega) (by omega)
private def kGL_29 : Nat → Bool := fun i => f5FastKGL false 29 i p rowGL_29 colGL_29
private theorem ckGL_29_0 : rangeCheck 0 10 kGL_29 = true := by decide +kernel
private theorem ckGL_29_1 : rangeCheck 10 10 kGL_29 = true := by decide +kernel
private theorem ckGL_29_2 : rangeCheck 20 10 kGL_29 = true := by decide +kernel
private theorem ckGL_29_m_20 : rangeCheck 0 20 kGL_29 = true := concatenate 0 10 10 ckGL_29_0 ckGL_29_1
private theorem ckGL_29_m_30 : rangeCheck 0 30 kGL_29 = true := concatenate 0 20 10 ckGL_29_m_20 ckGL_29_2
theorem kGL_29_ok : ∀ i ≤ 29, f5FastKGL false 29 i p rowGL_29 colGL_29 = true :=
  fun i hi => checked_range ckGL_29_m_30 (by omega) (by omega)
private def k0_29 : Nat → Bool := fun i => f5FastKGL true 29 i p row0_29 col0_29
private theorem ck0_29_0 : rangeCheck 0 10 k0_29 = true := by decide +kernel
private theorem ck0_29_1 : rangeCheck 10 10 k0_29 = true := by decide +kernel
private theorem ck0_29_2 : rangeCheck 20 10 k0_29 = true := by decide +kernel
private theorem ck0_29_m_20 : rangeCheck 0 20 k0_29 = true := concatenate 0 10 10 ck0_29_0 ck0_29_1
private theorem ck0_29_m_30 : rangeCheck 0 30 k0_29 = true := concatenate 0 20 10 ck0_29_m_20 ck0_29_2
theorem k0_29_ok : ∀ i ≤ 29, f5FastKGL true 29 i p row0_29 col0_29 = true :=
  fun i hi => checked_range ck0_29_m_30 (by omega) (by omega)
theorem p_30 : WeightOK 16 30 (p.getD 30 0) = true := by decide +kernel
theorem a_30 : WeightOK 2 30 (a.getD 30 0) = true := by decide +kernel
theorem eL_30 : f5TermLOK 30 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_30 : f5TermGOK 30 (endsG.getD 0 0) = true := by decide +kernel
private def kG_30 : Nat → Bool := fun i => f5FastKG 30 i p rowG_30 colG_30
private theorem ckG_30_0 : rangeCheck 0 10 kG_30 = true := by decide +kernel
private theorem ckG_30_1 : rangeCheck 10 10 kG_30 = true := by decide +kernel
private theorem ckG_30_2 : rangeCheck 20 10 kG_30 = true := by decide +kernel
private theorem ckG_30_3 : rangeCheck 30 1 kG_30 = true := by decide +kernel
private theorem ckG_30_m_20 : rangeCheck 0 20 kG_30 = true := concatenate 0 10 10 ckG_30_0 ckG_30_1
private theorem ckG_30_m_30 : rangeCheck 0 30 kG_30 = true := concatenate 0 20 10 ckG_30_m_20 ckG_30_2
private theorem ckG_30_m_31 : rangeCheck 0 31 kG_30 = true := concatenate 0 30 1 ckG_30_m_30 ckG_30_3
theorem kG_30_ok : ∀ i ≤ 30, f5FastKG 30 i p rowG_30 colG_30 = true :=
  fun i hi => checked_range ckG_30_m_31 (by omega) (by omega)
private def kGL_30 : Nat → Bool := fun i => f5FastKGL false 30 i p rowGL_30 colGL_30
private theorem ckGL_30_0 : rangeCheck 0 10 kGL_30 = true := by decide +kernel
private theorem ckGL_30_1 : rangeCheck 10 10 kGL_30 = true := by decide +kernel
private theorem ckGL_30_2 : rangeCheck 20 10 kGL_30 = true := by decide +kernel
private theorem ckGL_30_3 : rangeCheck 30 1 kGL_30 = true := by decide +kernel
private theorem ckGL_30_m_20 : rangeCheck 0 20 kGL_30 = true := concatenate 0 10 10 ckGL_30_0 ckGL_30_1
private theorem ckGL_30_m_30 : rangeCheck 0 30 kGL_30 = true := concatenate 0 20 10 ckGL_30_m_20 ckGL_30_2
private theorem ckGL_30_m_31 : rangeCheck 0 31 kGL_30 = true := concatenate 0 30 1 ckGL_30_m_30 ckGL_30_3
theorem kGL_30_ok : ∀ i ≤ 30, f5FastKGL false 30 i p rowGL_30 colGL_30 = true :=
  fun i hi => checked_range ckGL_30_m_31 (by omega) (by omega)
private def k0_30 : Nat → Bool := fun i => f5FastKGL true 30 i p row0_30 col0_30
private theorem ck0_30_0 : rangeCheck 0 10 k0_30 = true := by decide +kernel
private theorem ck0_30_1 : rangeCheck 10 10 k0_30 = true := by decide +kernel
private theorem ck0_30_2 : rangeCheck 20 10 k0_30 = true := by decide +kernel
private theorem ck0_30_3 : rangeCheck 30 1 k0_30 = true := by decide +kernel
private theorem ck0_30_m_20 : rangeCheck 0 20 k0_30 = true := concatenate 0 10 10 ck0_30_0 ck0_30_1
private theorem ck0_30_m_30 : rangeCheck 0 30 k0_30 = true := concatenate 0 20 10 ck0_30_m_20 ck0_30_2
private theorem ck0_30_m_31 : rangeCheck 0 31 k0_30 = true := concatenate 0 30 1 ck0_30_m_30 ck0_30_3
theorem k0_30_ok : ∀ i ≤ 30, f5FastKGL true 30 i p row0_30 col0_30 = true :=
  fun i hi => checked_range ck0_30_m_31 (by omega) (by omega)
theorem p_31 : WeightOK 16 31 (p.getD 31 0) = true := by decide +kernel
theorem a_31 : WeightOK 2 31 (a.getD 31 0) = true := by decide +kernel
theorem eL_31 : f5TermLOK 31 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_31 : f5TermGOK 31 (endsG.getD 0 0) = true := by decide +kernel
private def kG_31 : Nat → Bool := fun i => f5FastKG 31 i p rowG_31 colG_31
private theorem ckG_31_0 : rangeCheck 0 10 kG_31 = true := by decide +kernel
private theorem ckG_31_1 : rangeCheck 10 10 kG_31 = true := by decide +kernel
private theorem ckG_31_2 : rangeCheck 20 10 kG_31 = true := by decide +kernel
private theorem ckG_31_3 : rangeCheck 30 2 kG_31 = true := by decide +kernel
private theorem ckG_31_m_20 : rangeCheck 0 20 kG_31 = true := concatenate 0 10 10 ckG_31_0 ckG_31_1
private theorem ckG_31_m_30 : rangeCheck 0 30 kG_31 = true := concatenate 0 20 10 ckG_31_m_20 ckG_31_2
private theorem ckG_31_m_32 : rangeCheck 0 32 kG_31 = true := concatenate 0 30 2 ckG_31_m_30 ckG_31_3
theorem kG_31_ok : ∀ i ≤ 31, f5FastKG 31 i p rowG_31 colG_31 = true :=
  fun i hi => checked_range ckG_31_m_32 (by omega) (by omega)
private def kGL_31 : Nat → Bool := fun i => f5FastKGL false 31 i p rowGL_31 colGL_31
private theorem ckGL_31_0 : rangeCheck 0 10 kGL_31 = true := by decide +kernel
private theorem ckGL_31_1 : rangeCheck 10 10 kGL_31 = true := by decide +kernel
private theorem ckGL_31_2 : rangeCheck 20 10 kGL_31 = true := by decide +kernel
private theorem ckGL_31_3 : rangeCheck 30 2 kGL_31 = true := by decide +kernel
private theorem ckGL_31_m_20 : rangeCheck 0 20 kGL_31 = true := concatenate 0 10 10 ckGL_31_0 ckGL_31_1
private theorem ckGL_31_m_30 : rangeCheck 0 30 kGL_31 = true := concatenate 0 20 10 ckGL_31_m_20 ckGL_31_2
private theorem ckGL_31_m_32 : rangeCheck 0 32 kGL_31 = true := concatenate 0 30 2 ckGL_31_m_30 ckGL_31_3
theorem kGL_31_ok : ∀ i ≤ 31, f5FastKGL false 31 i p rowGL_31 colGL_31 = true :=
  fun i hi => checked_range ckGL_31_m_32 (by omega) (by omega)
private def k0_31 : Nat → Bool := fun i => f5FastKGL true 31 i p row0_31 col0_31
private theorem ck0_31_0 : rangeCheck 0 10 k0_31 = true := by decide +kernel
private theorem ck0_31_1 : rangeCheck 10 10 k0_31 = true := by decide +kernel
private theorem ck0_31_2 : rangeCheck 20 10 k0_31 = true := by decide +kernel
private theorem ck0_31_3 : rangeCheck 30 2 k0_31 = true := by decide +kernel
private theorem ck0_31_m_20 : rangeCheck 0 20 k0_31 = true := concatenate 0 10 10 ck0_31_0 ck0_31_1
private theorem ck0_31_m_30 : rangeCheck 0 30 k0_31 = true := concatenate 0 20 10 ck0_31_m_20 ck0_31_2
private theorem ck0_31_m_32 : rangeCheck 0 32 k0_31 = true := concatenate 0 30 2 ck0_31_m_30 ck0_31_3
theorem k0_31_ok : ∀ i ≤ 31, f5FastKGL true 31 i p row0_31 col0_31 = true :=
  fun i hi => checked_range ck0_31_m_32 (by omega) (by omega)
theorem p_32 : WeightOK 16 32 (p.getD 32 0) = true := by decide +kernel
theorem a_32 : WeightOK 2 32 (a.getD 32 0) = true := by decide +kernel
theorem eL_32 : f5TermLOK 32 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_32 : f5TermGOK 32 (endsG.getD 0 0) = true := by decide +kernel
private def kG_32 : Nat → Bool := fun i => f5FastKG 32 i p rowG_32 colG_32
private theorem ckG_32_0 : rangeCheck 0 10 kG_32 = true := by decide +kernel
private theorem ckG_32_1 : rangeCheck 10 10 kG_32 = true := by decide +kernel
private theorem ckG_32_2 : rangeCheck 20 10 kG_32 = true := by decide +kernel
private theorem ckG_32_3 : rangeCheck 30 3 kG_32 = true := by decide +kernel
private theorem ckG_32_m_20 : rangeCheck 0 20 kG_32 = true := concatenate 0 10 10 ckG_32_0 ckG_32_1
private theorem ckG_32_m_30 : rangeCheck 0 30 kG_32 = true := concatenate 0 20 10 ckG_32_m_20 ckG_32_2
private theorem ckG_32_m_33 : rangeCheck 0 33 kG_32 = true := concatenate 0 30 3 ckG_32_m_30 ckG_32_3
theorem kG_32_ok : ∀ i ≤ 32, f5FastKG 32 i p rowG_32 colG_32 = true :=
  fun i hi => checked_range ckG_32_m_33 (by omega) (by omega)
private def kGL_32 : Nat → Bool := fun i => f5FastKGL false 32 i p rowGL_32 colGL_32
private theorem ckGL_32_0 : rangeCheck 0 10 kGL_32 = true := by decide +kernel
private theorem ckGL_32_1 : rangeCheck 10 10 kGL_32 = true := by decide +kernel
private theorem ckGL_32_2 : rangeCheck 20 10 kGL_32 = true := by decide +kernel
private theorem ckGL_32_3 : rangeCheck 30 3 kGL_32 = true := by decide +kernel
private theorem ckGL_32_m_20 : rangeCheck 0 20 kGL_32 = true := concatenate 0 10 10 ckGL_32_0 ckGL_32_1
private theorem ckGL_32_m_30 : rangeCheck 0 30 kGL_32 = true := concatenate 0 20 10 ckGL_32_m_20 ckGL_32_2
private theorem ckGL_32_m_33 : rangeCheck 0 33 kGL_32 = true := concatenate 0 30 3 ckGL_32_m_30 ckGL_32_3
theorem kGL_32_ok : ∀ i ≤ 32, f5FastKGL false 32 i p rowGL_32 colGL_32 = true :=
  fun i hi => checked_range ckGL_32_m_33 (by omega) (by omega)
private def k0_32 : Nat → Bool := fun i => f5FastKGL true 32 i p row0_32 col0_32
private theorem ck0_32_0 : rangeCheck 0 10 k0_32 = true := by decide +kernel
private theorem ck0_32_1 : rangeCheck 10 10 k0_32 = true := by decide +kernel
private theorem ck0_32_2 : rangeCheck 20 10 k0_32 = true := by decide +kernel
private theorem ck0_32_3 : rangeCheck 30 3 k0_32 = true := by decide +kernel
private theorem ck0_32_m_20 : rangeCheck 0 20 k0_32 = true := concatenate 0 10 10 ck0_32_0 ck0_32_1
private theorem ck0_32_m_30 : rangeCheck 0 30 k0_32 = true := concatenate 0 20 10 ck0_32_m_20 ck0_32_2
private theorem ck0_32_m_33 : rangeCheck 0 33 k0_32 = true := concatenate 0 30 3 ck0_32_m_30 ck0_32_3
theorem k0_32_ok : ∀ i ≤ 32, f5FastKGL true 32 i p row0_32 col0_32 = true :=
  fun i hi => checked_range ck0_32_m_33 (by omega) (by omega)
theorem p_33 : WeightOK 16 33 (p.getD 33 0) = true := by decide +kernel
theorem a_33 : WeightOK 2 33 (a.getD 33 0) = true := by decide +kernel
theorem eL_33 : f5TermLOK 33 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_33 : f5TermGOK 33 (endsG.getD 0 0) = true := by decide +kernel
private def kG_33 : Nat → Bool := fun i => f5FastKG 33 i p rowG_33 colG_33
private theorem ckG_33_0 : rangeCheck 0 10 kG_33 = true := by decide +kernel
private theorem ckG_33_1 : rangeCheck 10 10 kG_33 = true := by decide +kernel
private theorem ckG_33_2 : rangeCheck 20 10 kG_33 = true := by decide +kernel
private theorem ckG_33_3 : rangeCheck 30 4 kG_33 = true := by decide +kernel
private theorem ckG_33_m_20 : rangeCheck 0 20 kG_33 = true := concatenate 0 10 10 ckG_33_0 ckG_33_1
private theorem ckG_33_m_30 : rangeCheck 0 30 kG_33 = true := concatenate 0 20 10 ckG_33_m_20 ckG_33_2
private theorem ckG_33_m_34 : rangeCheck 0 34 kG_33 = true := concatenate 0 30 4 ckG_33_m_30 ckG_33_3
theorem kG_33_ok : ∀ i ≤ 33, f5FastKG 33 i p rowG_33 colG_33 = true :=
  fun i hi => checked_range ckG_33_m_34 (by omega) (by omega)
private def kGL_33 : Nat → Bool := fun i => f5FastKGL false 33 i p rowGL_33 colGL_33
private theorem ckGL_33_0 : rangeCheck 0 10 kGL_33 = true := by decide +kernel
private theorem ckGL_33_1 : rangeCheck 10 10 kGL_33 = true := by decide +kernel
private theorem ckGL_33_2 : rangeCheck 20 10 kGL_33 = true := by decide +kernel
private theorem ckGL_33_3 : rangeCheck 30 4 kGL_33 = true := by decide +kernel
private theorem ckGL_33_m_20 : rangeCheck 0 20 kGL_33 = true := concatenate 0 10 10 ckGL_33_0 ckGL_33_1
private theorem ckGL_33_m_30 : rangeCheck 0 30 kGL_33 = true := concatenate 0 20 10 ckGL_33_m_20 ckGL_33_2
private theorem ckGL_33_m_34 : rangeCheck 0 34 kGL_33 = true := concatenate 0 30 4 ckGL_33_m_30 ckGL_33_3
theorem kGL_33_ok : ∀ i ≤ 33, f5FastKGL false 33 i p rowGL_33 colGL_33 = true :=
  fun i hi => checked_range ckGL_33_m_34 (by omega) (by omega)
private def k0_33 : Nat → Bool := fun i => f5FastKGL true 33 i p row0_33 col0_33
private theorem ck0_33_0 : rangeCheck 0 10 k0_33 = true := by decide +kernel
private theorem ck0_33_1 : rangeCheck 10 10 k0_33 = true := by decide +kernel
private theorem ck0_33_2 : rangeCheck 20 10 k0_33 = true := by decide +kernel
private theorem ck0_33_3 : rangeCheck 30 4 k0_33 = true := by decide +kernel
private theorem ck0_33_m_20 : rangeCheck 0 20 k0_33 = true := concatenate 0 10 10 ck0_33_0 ck0_33_1
private theorem ck0_33_m_30 : rangeCheck 0 30 k0_33 = true := concatenate 0 20 10 ck0_33_m_20 ck0_33_2
private theorem ck0_33_m_34 : rangeCheck 0 34 k0_33 = true := concatenate 0 30 4 ck0_33_m_30 ck0_33_3
theorem k0_33_ok : ∀ i ≤ 33, f5FastKGL true 33 i p row0_33 col0_33 = true :=
  fun i hi => checked_range ck0_33_m_34 (by omega) (by omega)
theorem p_34 : WeightOK 16 34 (p.getD 34 0) = true := by decide +kernel
theorem a_34 : WeightOK 2 34 (a.getD 34 0) = true := by decide +kernel
theorem eL_34 : f5TermLOK 34 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_34 : f5TermGOK 34 (endsG.getD 0 0) = true := by decide +kernel
private def kG_34 : Nat → Bool := fun i => f5FastKG 34 i p rowG_34 colG_34
private theorem ckG_34_0 : rangeCheck 0 10 kG_34 = true := by decide +kernel
private theorem ckG_34_1 : rangeCheck 10 10 kG_34 = true := by decide +kernel
private theorem ckG_34_2 : rangeCheck 20 10 kG_34 = true := by decide +kernel
private theorem ckG_34_3 : rangeCheck 30 5 kG_34 = true := by decide +kernel
private theorem ckG_34_m_20 : rangeCheck 0 20 kG_34 = true := concatenate 0 10 10 ckG_34_0 ckG_34_1
private theorem ckG_34_m_30 : rangeCheck 0 30 kG_34 = true := concatenate 0 20 10 ckG_34_m_20 ckG_34_2
private theorem ckG_34_m_35 : rangeCheck 0 35 kG_34 = true := concatenate 0 30 5 ckG_34_m_30 ckG_34_3
theorem kG_34_ok : ∀ i ≤ 34, f5FastKG 34 i p rowG_34 colG_34 = true :=
  fun i hi => checked_range ckG_34_m_35 (by omega) (by omega)
private def kGL_34 : Nat → Bool := fun i => f5FastKGL false 34 i p rowGL_34 colGL_34
private theorem ckGL_34_0 : rangeCheck 0 10 kGL_34 = true := by decide +kernel
private theorem ckGL_34_1 : rangeCheck 10 10 kGL_34 = true := by decide +kernel
private theorem ckGL_34_2 : rangeCheck 20 10 kGL_34 = true := by decide +kernel
private theorem ckGL_34_3 : rangeCheck 30 5 kGL_34 = true := by decide +kernel
private theorem ckGL_34_m_20 : rangeCheck 0 20 kGL_34 = true := concatenate 0 10 10 ckGL_34_0 ckGL_34_1
private theorem ckGL_34_m_30 : rangeCheck 0 30 kGL_34 = true := concatenate 0 20 10 ckGL_34_m_20 ckGL_34_2
private theorem ckGL_34_m_35 : rangeCheck 0 35 kGL_34 = true := concatenate 0 30 5 ckGL_34_m_30 ckGL_34_3
theorem kGL_34_ok : ∀ i ≤ 34, f5FastKGL false 34 i p rowGL_34 colGL_34 = true :=
  fun i hi => checked_range ckGL_34_m_35 (by omega) (by omega)
private def k0_34 : Nat → Bool := fun i => f5FastKGL true 34 i p row0_34 col0_34
private theorem ck0_34_0 : rangeCheck 0 10 k0_34 = true := by decide +kernel
private theorem ck0_34_1 : rangeCheck 10 10 k0_34 = true := by decide +kernel
private theorem ck0_34_2 : rangeCheck 20 10 k0_34 = true := by decide +kernel
private theorem ck0_34_3 : rangeCheck 30 5 k0_34 = true := by decide +kernel
private theorem ck0_34_m_20 : rangeCheck 0 20 k0_34 = true := concatenate 0 10 10 ck0_34_0 ck0_34_1
private theorem ck0_34_m_30 : rangeCheck 0 30 k0_34 = true := concatenate 0 20 10 ck0_34_m_20 ck0_34_2
private theorem ck0_34_m_35 : rangeCheck 0 35 k0_34 = true := concatenate 0 30 5 ck0_34_m_30 ck0_34_3
theorem k0_34_ok : ∀ i ≤ 34, f5FastKGL true 34 i p row0_34 col0_34 = true :=
  fun i hi => checked_range ck0_34_m_35 (by omega) (by omega)
theorem p_35 : WeightOK 16 35 (p.getD 35 0) = true := by decide +kernel
theorem a_35 : WeightOK 2 35 (a.getD 35 0) = true := by decide +kernel
theorem eL_35 : f5TermLOK 35 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_35 : f5TermGOK 35 (endsG.getD 0 0) = true := by decide +kernel
private def kG_35 : Nat → Bool := fun i => f5FastKG 35 i p rowG_35 colG_35
private theorem ckG_35_0 : rangeCheck 0 10 kG_35 = true := by decide +kernel
private theorem ckG_35_1 : rangeCheck 10 10 kG_35 = true := by decide +kernel
private theorem ckG_35_2 : rangeCheck 20 10 kG_35 = true := by decide +kernel
private theorem ckG_35_3 : rangeCheck 30 6 kG_35 = true := by decide +kernel
private theorem ckG_35_m_20 : rangeCheck 0 20 kG_35 = true := concatenate 0 10 10 ckG_35_0 ckG_35_1
private theorem ckG_35_m_30 : rangeCheck 0 30 kG_35 = true := concatenate 0 20 10 ckG_35_m_20 ckG_35_2
private theorem ckG_35_m_36 : rangeCheck 0 36 kG_35 = true := concatenate 0 30 6 ckG_35_m_30 ckG_35_3
theorem kG_35_ok : ∀ i ≤ 35, f5FastKG 35 i p rowG_35 colG_35 = true :=
  fun i hi => checked_range ckG_35_m_36 (by omega) (by omega)
private def kGL_35 : Nat → Bool := fun i => f5FastKGL false 35 i p rowGL_35 colGL_35
private theorem ckGL_35_0 : rangeCheck 0 10 kGL_35 = true := by decide +kernel
private theorem ckGL_35_1 : rangeCheck 10 10 kGL_35 = true := by decide +kernel
private theorem ckGL_35_2 : rangeCheck 20 10 kGL_35 = true := by decide +kernel
private theorem ckGL_35_3 : rangeCheck 30 6 kGL_35 = true := by decide +kernel
private theorem ckGL_35_m_20 : rangeCheck 0 20 kGL_35 = true := concatenate 0 10 10 ckGL_35_0 ckGL_35_1
private theorem ckGL_35_m_30 : rangeCheck 0 30 kGL_35 = true := concatenate 0 20 10 ckGL_35_m_20 ckGL_35_2
private theorem ckGL_35_m_36 : rangeCheck 0 36 kGL_35 = true := concatenate 0 30 6 ckGL_35_m_30 ckGL_35_3
theorem kGL_35_ok : ∀ i ≤ 35, f5FastKGL false 35 i p rowGL_35 colGL_35 = true :=
  fun i hi => checked_range ckGL_35_m_36 (by omega) (by omega)
private def k0_35 : Nat → Bool := fun i => f5FastKGL true 35 i p row0_35 col0_35
private theorem ck0_35_0 : rangeCheck 0 10 k0_35 = true := by decide +kernel
private theorem ck0_35_1 : rangeCheck 10 10 k0_35 = true := by decide +kernel
private theorem ck0_35_2 : rangeCheck 20 10 k0_35 = true := by decide +kernel
private theorem ck0_35_3 : rangeCheck 30 6 k0_35 = true := by decide +kernel
private theorem ck0_35_m_20 : rangeCheck 0 20 k0_35 = true := concatenate 0 10 10 ck0_35_0 ck0_35_1
private theorem ck0_35_m_30 : rangeCheck 0 30 k0_35 = true := concatenate 0 20 10 ck0_35_m_20 ck0_35_2
private theorem ck0_35_m_36 : rangeCheck 0 36 k0_35 = true := concatenate 0 30 6 ck0_35_m_30 ck0_35_3
theorem k0_35_ok : ∀ i ≤ 35, f5FastKGL true 35 i p row0_35 col0_35 = true :=
  fun i hi => checked_range ck0_35_m_36 (by omega) (by omega)
theorem p_36 : WeightOK 16 36 (p.getD 36 0) = true := by decide +kernel
theorem a_36 : WeightOK 2 36 (a.getD 36 0) = true := by decide +kernel
theorem eL_36 : f5TermLOK 36 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_36 : f5TermGOK 36 (endsG.getD 0 0) = true := by decide +kernel
private def kG_36 : Nat → Bool := fun i => f5FastKG 36 i p rowG_36 colG_36
private theorem ckG_36_0 : rangeCheck 0 10 kG_36 = true := by decide +kernel
private theorem ckG_36_1 : rangeCheck 10 10 kG_36 = true := by decide +kernel
private theorem ckG_36_2 : rangeCheck 20 10 kG_36 = true := by decide +kernel
private theorem ckG_36_3 : rangeCheck 30 7 kG_36 = true := by decide +kernel
private theorem ckG_36_m_20 : rangeCheck 0 20 kG_36 = true := concatenate 0 10 10 ckG_36_0 ckG_36_1
private theorem ckG_36_m_30 : rangeCheck 0 30 kG_36 = true := concatenate 0 20 10 ckG_36_m_20 ckG_36_2
private theorem ckG_36_m_37 : rangeCheck 0 37 kG_36 = true := concatenate 0 30 7 ckG_36_m_30 ckG_36_3
theorem kG_36_ok : ∀ i ≤ 36, f5FastKG 36 i p rowG_36 colG_36 = true :=
  fun i hi => checked_range ckG_36_m_37 (by omega) (by omega)
private def kGL_36 : Nat → Bool := fun i => f5FastKGL false 36 i p rowGL_36 colGL_36
private theorem ckGL_36_0 : rangeCheck 0 10 kGL_36 = true := by decide +kernel
private theorem ckGL_36_1 : rangeCheck 10 10 kGL_36 = true := by decide +kernel
private theorem ckGL_36_2 : rangeCheck 20 10 kGL_36 = true := by decide +kernel
private theorem ckGL_36_3 : rangeCheck 30 7 kGL_36 = true := by decide +kernel
private theorem ckGL_36_m_20 : rangeCheck 0 20 kGL_36 = true := concatenate 0 10 10 ckGL_36_0 ckGL_36_1
private theorem ckGL_36_m_30 : rangeCheck 0 30 kGL_36 = true := concatenate 0 20 10 ckGL_36_m_20 ckGL_36_2
private theorem ckGL_36_m_37 : rangeCheck 0 37 kGL_36 = true := concatenate 0 30 7 ckGL_36_m_30 ckGL_36_3
theorem kGL_36_ok : ∀ i ≤ 36, f5FastKGL false 36 i p rowGL_36 colGL_36 = true :=
  fun i hi => checked_range ckGL_36_m_37 (by omega) (by omega)
private def k0_36 : Nat → Bool := fun i => f5FastKGL true 36 i p row0_36 col0_36
private theorem ck0_36_0 : rangeCheck 0 10 k0_36 = true := by decide +kernel
private theorem ck0_36_1 : rangeCheck 10 10 k0_36 = true := by decide +kernel
private theorem ck0_36_2 : rangeCheck 20 10 k0_36 = true := by decide +kernel
private theorem ck0_36_3 : rangeCheck 30 7 k0_36 = true := by decide +kernel
private theorem ck0_36_m_20 : rangeCheck 0 20 k0_36 = true := concatenate 0 10 10 ck0_36_0 ck0_36_1
private theorem ck0_36_m_30 : rangeCheck 0 30 k0_36 = true := concatenate 0 20 10 ck0_36_m_20 ck0_36_2
private theorem ck0_36_m_37 : rangeCheck 0 37 k0_36 = true := concatenate 0 30 7 ck0_36_m_30 ck0_36_3
theorem k0_36_ok : ∀ i ≤ 36, f5FastKGL true 36 i p row0_36 col0_36 = true :=
  fun i hi => checked_range ck0_36_m_37 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck1
