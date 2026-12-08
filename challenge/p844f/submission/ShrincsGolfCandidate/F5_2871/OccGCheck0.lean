import ShrincsGolfCandidate.F5_2871.OccGlobalsBase
import ShrincsGolfCandidate.F5_2871.OccGlobals0

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccGCheck0
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobalsBase
open ShrincsGolfCandidate.F5_2871.OccGlobals0

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

theorem p_0 : WeightOK 16 0 (p.getD 0 0) = true := by decide +kernel
theorem a_0 : WeightOK 2 0 (a.getD 0 0) = true := by decide +kernel
theorem eL_0 : f5TermLOK 0 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_0 : f5TermGOK 0 (endsG.getD 0 0) = true := by decide +kernel
private def kG_0 : Nat → Bool := fun i => f5FastKG 0 i p rowG_0 colG_0
private theorem ckG_0_0 : rangeCheck 0 1 kG_0 = true := by decide +kernel
theorem kG_0_ok : ∀ i ≤ 0, f5FastKG 0 i p rowG_0 colG_0 = true :=
  fun i hi => checked_range ckG_0_0 (by omega) (by omega)
private def kGL_0 : Nat → Bool := fun i => f5FastKGL false 0 i p rowGL_0 colGL_0
private theorem ckGL_0_0 : rangeCheck 0 1 kGL_0 = true := by decide +kernel
theorem kGL_0_ok : ∀ i ≤ 0, f5FastKGL false 0 i p rowGL_0 colGL_0 = true :=
  fun i hi => checked_range ckGL_0_0 (by omega) (by omega)
private def k0_0 : Nat → Bool := fun i => f5FastKGL true 0 i p row0_0 col0_0
private theorem ck0_0_0 : rangeCheck 0 1 k0_0 = true := by decide +kernel
theorem k0_0_ok : ∀ i ≤ 0, f5FastKGL true 0 i p row0_0 col0_0 = true :=
  fun i hi => checked_range ck0_0_0 (by omega) (by omega)
theorem p_1 : WeightOK 16 1 (p.getD 1 0) = true := by decide +kernel
theorem a_1 : WeightOK 2 1 (a.getD 1 0) = true := by decide +kernel
theorem eL_1 : f5TermLOK 1 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_1 : f5TermGOK 1 (endsG.getD 0 0) = true := by decide +kernel
private def kG_1 : Nat → Bool := fun i => f5FastKG 1 i p rowG_1 colG_1
private theorem ckG_1_0 : rangeCheck 0 2 kG_1 = true := by decide +kernel
theorem kG_1_ok : ∀ i ≤ 1, f5FastKG 1 i p rowG_1 colG_1 = true :=
  fun i hi => checked_range ckG_1_0 (by omega) (by omega)
private def kGL_1 : Nat → Bool := fun i => f5FastKGL false 1 i p rowGL_1 colGL_1
private theorem ckGL_1_0 : rangeCheck 0 2 kGL_1 = true := by decide +kernel
theorem kGL_1_ok : ∀ i ≤ 1, f5FastKGL false 1 i p rowGL_1 colGL_1 = true :=
  fun i hi => checked_range ckGL_1_0 (by omega) (by omega)
private def k0_1 : Nat → Bool := fun i => f5FastKGL true 1 i p row0_1 col0_1
private theorem ck0_1_0 : rangeCheck 0 2 k0_1 = true := by decide +kernel
theorem k0_1_ok : ∀ i ≤ 1, f5FastKGL true 1 i p row0_1 col0_1 = true :=
  fun i hi => checked_range ck0_1_0 (by omega) (by omega)
theorem p_2 : WeightOK 16 2 (p.getD 2 0) = true := by decide +kernel
theorem a_2 : WeightOK 2 2 (a.getD 2 0) = true := by decide +kernel
theorem eL_2 : f5TermLOK 2 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_2 : f5TermGOK 2 (endsG.getD 0 0) = true := by decide +kernel
private def kG_2 : Nat → Bool := fun i => f5FastKG 2 i p rowG_2 colG_2
private theorem ckG_2_0 : rangeCheck 0 3 kG_2 = true := by decide +kernel
theorem kG_2_ok : ∀ i ≤ 2, f5FastKG 2 i p rowG_2 colG_2 = true :=
  fun i hi => checked_range ckG_2_0 (by omega) (by omega)
private def kGL_2 : Nat → Bool := fun i => f5FastKGL false 2 i p rowGL_2 colGL_2
private theorem ckGL_2_0 : rangeCheck 0 3 kGL_2 = true := by decide +kernel
theorem kGL_2_ok : ∀ i ≤ 2, f5FastKGL false 2 i p rowGL_2 colGL_2 = true :=
  fun i hi => checked_range ckGL_2_0 (by omega) (by omega)
private def k0_2 : Nat → Bool := fun i => f5FastKGL true 2 i p row0_2 col0_2
private theorem ck0_2_0 : rangeCheck 0 3 k0_2 = true := by decide +kernel
theorem k0_2_ok : ∀ i ≤ 2, f5FastKGL true 2 i p row0_2 col0_2 = true :=
  fun i hi => checked_range ck0_2_0 (by omega) (by omega)
theorem p_3 : WeightOK 16 3 (p.getD 3 0) = true := by decide +kernel
theorem a_3 : WeightOK 2 3 (a.getD 3 0) = true := by decide +kernel
theorem eL_3 : f5TermLOK 3 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_3 : f5TermGOK 3 (endsG.getD 0 0) = true := by decide +kernel
private def kG_3 : Nat → Bool := fun i => f5FastKG 3 i p rowG_3 colG_3
private theorem ckG_3_0 : rangeCheck 0 4 kG_3 = true := by decide +kernel
theorem kG_3_ok : ∀ i ≤ 3, f5FastKG 3 i p rowG_3 colG_3 = true :=
  fun i hi => checked_range ckG_3_0 (by omega) (by omega)
private def kGL_3 : Nat → Bool := fun i => f5FastKGL false 3 i p rowGL_3 colGL_3
private theorem ckGL_3_0 : rangeCheck 0 4 kGL_3 = true := by decide +kernel
theorem kGL_3_ok : ∀ i ≤ 3, f5FastKGL false 3 i p rowGL_3 colGL_3 = true :=
  fun i hi => checked_range ckGL_3_0 (by omega) (by omega)
private def k0_3 : Nat → Bool := fun i => f5FastKGL true 3 i p row0_3 col0_3
private theorem ck0_3_0 : rangeCheck 0 4 k0_3 = true := by decide +kernel
theorem k0_3_ok : ∀ i ≤ 3, f5FastKGL true 3 i p row0_3 col0_3 = true :=
  fun i hi => checked_range ck0_3_0 (by omega) (by omega)
theorem p_4 : WeightOK 16 4 (p.getD 4 0) = true := by decide +kernel
theorem a_4 : WeightOK 2 4 (a.getD 4 0) = true := by decide +kernel
theorem eL_4 : f5TermLOK 4 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_4 : f5TermGOK 4 (endsG.getD 0 0) = true := by decide +kernel
private def kG_4 : Nat → Bool := fun i => f5FastKG 4 i p rowG_4 colG_4
private theorem ckG_4_0 : rangeCheck 0 5 kG_4 = true := by decide +kernel
theorem kG_4_ok : ∀ i ≤ 4, f5FastKG 4 i p rowG_4 colG_4 = true :=
  fun i hi => checked_range ckG_4_0 (by omega) (by omega)
private def kGL_4 : Nat → Bool := fun i => f5FastKGL false 4 i p rowGL_4 colGL_4
private theorem ckGL_4_0 : rangeCheck 0 5 kGL_4 = true := by decide +kernel
theorem kGL_4_ok : ∀ i ≤ 4, f5FastKGL false 4 i p rowGL_4 colGL_4 = true :=
  fun i hi => checked_range ckGL_4_0 (by omega) (by omega)
private def k0_4 : Nat → Bool := fun i => f5FastKGL true 4 i p row0_4 col0_4
private theorem ck0_4_0 : rangeCheck 0 5 k0_4 = true := by decide +kernel
theorem k0_4_ok : ∀ i ≤ 4, f5FastKGL true 4 i p row0_4 col0_4 = true :=
  fun i hi => checked_range ck0_4_0 (by omega) (by omega)
theorem p_5 : WeightOK 16 5 (p.getD 5 0) = true := by decide +kernel
theorem a_5 : WeightOK 2 5 (a.getD 5 0) = true := by decide +kernel
theorem eL_5 : f5TermLOK 5 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_5 : f5TermGOK 5 (endsG.getD 0 0) = true := by decide +kernel
private def kG_5 : Nat → Bool := fun i => f5FastKG 5 i p rowG_5 colG_5
private theorem ckG_5_0 : rangeCheck 0 6 kG_5 = true := by decide +kernel
theorem kG_5_ok : ∀ i ≤ 5, f5FastKG 5 i p rowG_5 colG_5 = true :=
  fun i hi => checked_range ckG_5_0 (by omega) (by omega)
private def kGL_5 : Nat → Bool := fun i => f5FastKGL false 5 i p rowGL_5 colGL_5
private theorem ckGL_5_0 : rangeCheck 0 6 kGL_5 = true := by decide +kernel
theorem kGL_5_ok : ∀ i ≤ 5, f5FastKGL false 5 i p rowGL_5 colGL_5 = true :=
  fun i hi => checked_range ckGL_5_0 (by omega) (by omega)
private def k0_5 : Nat → Bool := fun i => f5FastKGL true 5 i p row0_5 col0_5
private theorem ck0_5_0 : rangeCheck 0 6 k0_5 = true := by decide +kernel
theorem k0_5_ok : ∀ i ≤ 5, f5FastKGL true 5 i p row0_5 col0_5 = true :=
  fun i hi => checked_range ck0_5_0 (by omega) (by omega)
theorem p_6 : WeightOK 16 6 (p.getD 6 0) = true := by decide +kernel
theorem a_6 : WeightOK 2 6 (a.getD 6 0) = true := by decide +kernel
theorem eL_6 : f5TermLOK 6 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_6 : f5TermGOK 6 (endsG.getD 0 0) = true := by decide +kernel
private def kG_6 : Nat → Bool := fun i => f5FastKG 6 i p rowG_6 colG_6
private theorem ckG_6_0 : rangeCheck 0 7 kG_6 = true := by decide +kernel
theorem kG_6_ok : ∀ i ≤ 6, f5FastKG 6 i p rowG_6 colG_6 = true :=
  fun i hi => checked_range ckG_6_0 (by omega) (by omega)
private def kGL_6 : Nat → Bool := fun i => f5FastKGL false 6 i p rowGL_6 colGL_6
private theorem ckGL_6_0 : rangeCheck 0 7 kGL_6 = true := by decide +kernel
theorem kGL_6_ok : ∀ i ≤ 6, f5FastKGL false 6 i p rowGL_6 colGL_6 = true :=
  fun i hi => checked_range ckGL_6_0 (by omega) (by omega)
private def k0_6 : Nat → Bool := fun i => f5FastKGL true 6 i p row0_6 col0_6
private theorem ck0_6_0 : rangeCheck 0 7 k0_6 = true := by decide +kernel
theorem k0_6_ok : ∀ i ≤ 6, f5FastKGL true 6 i p row0_6 col0_6 = true :=
  fun i hi => checked_range ck0_6_0 (by omega) (by omega)
theorem p_7 : WeightOK 16 7 (p.getD 7 0) = true := by decide +kernel
theorem a_7 : WeightOK 2 7 (a.getD 7 0) = true := by decide +kernel
theorem eL_7 : f5TermLOK 7 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_7 : f5TermGOK 7 (endsG.getD 0 0) = true := by decide +kernel
private def kG_7 : Nat → Bool := fun i => f5FastKG 7 i p rowG_7 colG_7
private theorem ckG_7_0 : rangeCheck 0 8 kG_7 = true := by decide +kernel
theorem kG_7_ok : ∀ i ≤ 7, f5FastKG 7 i p rowG_7 colG_7 = true :=
  fun i hi => checked_range ckG_7_0 (by omega) (by omega)
private def kGL_7 : Nat → Bool := fun i => f5FastKGL false 7 i p rowGL_7 colGL_7
private theorem ckGL_7_0 : rangeCheck 0 8 kGL_7 = true := by decide +kernel
theorem kGL_7_ok : ∀ i ≤ 7, f5FastKGL false 7 i p rowGL_7 colGL_7 = true :=
  fun i hi => checked_range ckGL_7_0 (by omega) (by omega)
private def k0_7 : Nat → Bool := fun i => f5FastKGL true 7 i p row0_7 col0_7
private theorem ck0_7_0 : rangeCheck 0 8 k0_7 = true := by decide +kernel
theorem k0_7_ok : ∀ i ≤ 7, f5FastKGL true 7 i p row0_7 col0_7 = true :=
  fun i hi => checked_range ck0_7_0 (by omega) (by omega)
theorem p_8 : WeightOK 16 8 (p.getD 8 0) = true := by decide +kernel
theorem a_8 : WeightOK 2 8 (a.getD 8 0) = true := by decide +kernel
theorem eL_8 : f5TermLOK 8 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_8 : f5TermGOK 8 (endsG.getD 0 0) = true := by decide +kernel
private def kG_8 : Nat → Bool := fun i => f5FastKG 8 i p rowG_8 colG_8
private theorem ckG_8_0 : rangeCheck 0 9 kG_8 = true := by decide +kernel
theorem kG_8_ok : ∀ i ≤ 8, f5FastKG 8 i p rowG_8 colG_8 = true :=
  fun i hi => checked_range ckG_8_0 (by omega) (by omega)
private def kGL_8 : Nat → Bool := fun i => f5FastKGL false 8 i p rowGL_8 colGL_8
private theorem ckGL_8_0 : rangeCheck 0 9 kGL_8 = true := by decide +kernel
theorem kGL_8_ok : ∀ i ≤ 8, f5FastKGL false 8 i p rowGL_8 colGL_8 = true :=
  fun i hi => checked_range ckGL_8_0 (by omega) (by omega)
private def k0_8 : Nat → Bool := fun i => f5FastKGL true 8 i p row0_8 col0_8
private theorem ck0_8_0 : rangeCheck 0 9 k0_8 = true := by decide +kernel
theorem k0_8_ok : ∀ i ≤ 8, f5FastKGL true 8 i p row0_8 col0_8 = true :=
  fun i hi => checked_range ck0_8_0 (by omega) (by omega)
theorem p_9 : WeightOK 16 9 (p.getD 9 0) = true := by decide +kernel
theorem a_9 : WeightOK 2 9 (a.getD 9 0) = true := by decide +kernel
theorem eL_9 : f5TermLOK 9 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_9 : f5TermGOK 9 (endsG.getD 0 0) = true := by decide +kernel
private def kG_9 : Nat → Bool := fun i => f5FastKG 9 i p rowG_9 colG_9
private theorem ckG_9_0 : rangeCheck 0 10 kG_9 = true := by decide +kernel
theorem kG_9_ok : ∀ i ≤ 9, f5FastKG 9 i p rowG_9 colG_9 = true :=
  fun i hi => checked_range ckG_9_0 (by omega) (by omega)
private def kGL_9 : Nat → Bool := fun i => f5FastKGL false 9 i p rowGL_9 colGL_9
private theorem ckGL_9_0 : rangeCheck 0 10 kGL_9 = true := by decide +kernel
theorem kGL_9_ok : ∀ i ≤ 9, f5FastKGL false 9 i p rowGL_9 colGL_9 = true :=
  fun i hi => checked_range ckGL_9_0 (by omega) (by omega)
private def k0_9 : Nat → Bool := fun i => f5FastKGL true 9 i p row0_9 col0_9
private theorem ck0_9_0 : rangeCheck 0 10 k0_9 = true := by decide +kernel
theorem k0_9_ok : ∀ i ≤ 9, f5FastKGL true 9 i p row0_9 col0_9 = true :=
  fun i hi => checked_range ck0_9_0 (by omega) (by omega)
theorem p_10 : WeightOK 16 10 (p.getD 10 0) = true := by decide +kernel
theorem a_10 : WeightOK 2 10 (a.getD 10 0) = true := by decide +kernel
theorem eL_10 : f5TermLOK 10 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_10 : f5TermGOK 10 (endsG.getD 0 0) = true := by decide +kernel
private def kG_10 : Nat → Bool := fun i => f5FastKG 10 i p rowG_10 colG_10
private theorem ckG_10_0 : rangeCheck 0 10 kG_10 = true := by decide +kernel
private theorem ckG_10_1 : rangeCheck 10 1 kG_10 = true := by decide +kernel
private theorem ckG_10_m_11 : rangeCheck 0 11 kG_10 = true := concatenate 0 10 1 ckG_10_0 ckG_10_1
theorem kG_10_ok : ∀ i ≤ 10, f5FastKG 10 i p rowG_10 colG_10 = true :=
  fun i hi => checked_range ckG_10_m_11 (by omega) (by omega)
private def kGL_10 : Nat → Bool := fun i => f5FastKGL false 10 i p rowGL_10 colGL_10
private theorem ckGL_10_0 : rangeCheck 0 10 kGL_10 = true := by decide +kernel
private theorem ckGL_10_1 : rangeCheck 10 1 kGL_10 = true := by decide +kernel
private theorem ckGL_10_m_11 : rangeCheck 0 11 kGL_10 = true := concatenate 0 10 1 ckGL_10_0 ckGL_10_1
theorem kGL_10_ok : ∀ i ≤ 10, f5FastKGL false 10 i p rowGL_10 colGL_10 = true :=
  fun i hi => checked_range ckGL_10_m_11 (by omega) (by omega)
private def k0_10 : Nat → Bool := fun i => f5FastKGL true 10 i p row0_10 col0_10
private theorem ck0_10_0 : rangeCheck 0 10 k0_10 = true := by decide +kernel
private theorem ck0_10_1 : rangeCheck 10 1 k0_10 = true := by decide +kernel
private theorem ck0_10_m_11 : rangeCheck 0 11 k0_10 = true := concatenate 0 10 1 ck0_10_0 ck0_10_1
theorem k0_10_ok : ∀ i ≤ 10, f5FastKGL true 10 i p row0_10 col0_10 = true :=
  fun i hi => checked_range ck0_10_m_11 (by omega) (by omega)
theorem p_11 : WeightOK 16 11 (p.getD 11 0) = true := by decide +kernel
theorem a_11 : WeightOK 2 11 (a.getD 11 0) = true := by decide +kernel
theorem eL_11 : f5TermLOK 11 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_11 : f5TermGOK 11 (endsG.getD 0 0) = true := by decide +kernel
private def kG_11 : Nat → Bool := fun i => f5FastKG 11 i p rowG_11 colG_11
private theorem ckG_11_0 : rangeCheck 0 10 kG_11 = true := by decide +kernel
private theorem ckG_11_1 : rangeCheck 10 2 kG_11 = true := by decide +kernel
private theorem ckG_11_m_12 : rangeCheck 0 12 kG_11 = true := concatenate 0 10 2 ckG_11_0 ckG_11_1
theorem kG_11_ok : ∀ i ≤ 11, f5FastKG 11 i p rowG_11 colG_11 = true :=
  fun i hi => checked_range ckG_11_m_12 (by omega) (by omega)
private def kGL_11 : Nat → Bool := fun i => f5FastKGL false 11 i p rowGL_11 colGL_11
private theorem ckGL_11_0 : rangeCheck 0 10 kGL_11 = true := by decide +kernel
private theorem ckGL_11_1 : rangeCheck 10 2 kGL_11 = true := by decide +kernel
private theorem ckGL_11_m_12 : rangeCheck 0 12 kGL_11 = true := concatenate 0 10 2 ckGL_11_0 ckGL_11_1
theorem kGL_11_ok : ∀ i ≤ 11, f5FastKGL false 11 i p rowGL_11 colGL_11 = true :=
  fun i hi => checked_range ckGL_11_m_12 (by omega) (by omega)
private def k0_11 : Nat → Bool := fun i => f5FastKGL true 11 i p row0_11 col0_11
private theorem ck0_11_0 : rangeCheck 0 10 k0_11 = true := by decide +kernel
private theorem ck0_11_1 : rangeCheck 10 2 k0_11 = true := by decide +kernel
private theorem ck0_11_m_12 : rangeCheck 0 12 k0_11 = true := concatenate 0 10 2 ck0_11_0 ck0_11_1
theorem k0_11_ok : ∀ i ≤ 11, f5FastKGL true 11 i p row0_11 col0_11 = true :=
  fun i hi => checked_range ck0_11_m_12 (by omega) (by omega)
theorem p_12 : WeightOK 16 12 (p.getD 12 0) = true := by decide +kernel
theorem a_12 : WeightOK 2 12 (a.getD 12 0) = true := by decide +kernel
theorem eL_12 : f5TermLOK 12 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_12 : f5TermGOK 12 (endsG.getD 0 0) = true := by decide +kernel
private def kG_12 : Nat → Bool := fun i => f5FastKG 12 i p rowG_12 colG_12
private theorem ckG_12_0 : rangeCheck 0 10 kG_12 = true := by decide +kernel
private theorem ckG_12_1 : rangeCheck 10 3 kG_12 = true := by decide +kernel
private theorem ckG_12_m_13 : rangeCheck 0 13 kG_12 = true := concatenate 0 10 3 ckG_12_0 ckG_12_1
theorem kG_12_ok : ∀ i ≤ 12, f5FastKG 12 i p rowG_12 colG_12 = true :=
  fun i hi => checked_range ckG_12_m_13 (by omega) (by omega)
private def kGL_12 : Nat → Bool := fun i => f5FastKGL false 12 i p rowGL_12 colGL_12
private theorem ckGL_12_0 : rangeCheck 0 10 kGL_12 = true := by decide +kernel
private theorem ckGL_12_1 : rangeCheck 10 3 kGL_12 = true := by decide +kernel
private theorem ckGL_12_m_13 : rangeCheck 0 13 kGL_12 = true := concatenate 0 10 3 ckGL_12_0 ckGL_12_1
theorem kGL_12_ok : ∀ i ≤ 12, f5FastKGL false 12 i p rowGL_12 colGL_12 = true :=
  fun i hi => checked_range ckGL_12_m_13 (by omega) (by omega)
private def k0_12 : Nat → Bool := fun i => f5FastKGL true 12 i p row0_12 col0_12
private theorem ck0_12_0 : rangeCheck 0 10 k0_12 = true := by decide +kernel
private theorem ck0_12_1 : rangeCheck 10 3 k0_12 = true := by decide +kernel
private theorem ck0_12_m_13 : rangeCheck 0 13 k0_12 = true := concatenate 0 10 3 ck0_12_0 ck0_12_1
theorem k0_12_ok : ∀ i ≤ 12, f5FastKGL true 12 i p row0_12 col0_12 = true :=
  fun i hi => checked_range ck0_12_m_13 (by omega) (by omega)
theorem p_13 : WeightOK 16 13 (p.getD 13 0) = true := by decide +kernel
theorem a_13 : WeightOK 2 13 (a.getD 13 0) = true := by decide +kernel
theorem eL_13 : f5TermLOK 13 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_13 : f5TermGOK 13 (endsG.getD 0 0) = true := by decide +kernel
private def kG_13 : Nat → Bool := fun i => f5FastKG 13 i p rowG_13 colG_13
private theorem ckG_13_0 : rangeCheck 0 10 kG_13 = true := by decide +kernel
private theorem ckG_13_1 : rangeCheck 10 4 kG_13 = true := by decide +kernel
private theorem ckG_13_m_14 : rangeCheck 0 14 kG_13 = true := concatenate 0 10 4 ckG_13_0 ckG_13_1
theorem kG_13_ok : ∀ i ≤ 13, f5FastKG 13 i p rowG_13 colG_13 = true :=
  fun i hi => checked_range ckG_13_m_14 (by omega) (by omega)
private def kGL_13 : Nat → Bool := fun i => f5FastKGL false 13 i p rowGL_13 colGL_13
private theorem ckGL_13_0 : rangeCheck 0 10 kGL_13 = true := by decide +kernel
private theorem ckGL_13_1 : rangeCheck 10 4 kGL_13 = true := by decide +kernel
private theorem ckGL_13_m_14 : rangeCheck 0 14 kGL_13 = true := concatenate 0 10 4 ckGL_13_0 ckGL_13_1
theorem kGL_13_ok : ∀ i ≤ 13, f5FastKGL false 13 i p rowGL_13 colGL_13 = true :=
  fun i hi => checked_range ckGL_13_m_14 (by omega) (by omega)
private def k0_13 : Nat → Bool := fun i => f5FastKGL true 13 i p row0_13 col0_13
private theorem ck0_13_0 : rangeCheck 0 10 k0_13 = true := by decide +kernel
private theorem ck0_13_1 : rangeCheck 10 4 k0_13 = true := by decide +kernel
private theorem ck0_13_m_14 : rangeCheck 0 14 k0_13 = true := concatenate 0 10 4 ck0_13_0 ck0_13_1
theorem k0_13_ok : ∀ i ≤ 13, f5FastKGL true 13 i p row0_13 col0_13 = true :=
  fun i hi => checked_range ck0_13_m_14 (by omega) (by omega)
theorem p_14 : WeightOK 16 14 (p.getD 14 0) = true := by decide +kernel
theorem a_14 : WeightOK 2 14 (a.getD 14 0) = true := by decide +kernel
theorem eL_14 : f5TermLOK 14 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_14 : f5TermGOK 14 (endsG.getD 0 0) = true := by decide +kernel
private def kG_14 : Nat → Bool := fun i => f5FastKG 14 i p rowG_14 colG_14
private theorem ckG_14_0 : rangeCheck 0 10 kG_14 = true := by decide +kernel
private theorem ckG_14_1 : rangeCheck 10 5 kG_14 = true := by decide +kernel
private theorem ckG_14_m_15 : rangeCheck 0 15 kG_14 = true := concatenate 0 10 5 ckG_14_0 ckG_14_1
theorem kG_14_ok : ∀ i ≤ 14, f5FastKG 14 i p rowG_14 colG_14 = true :=
  fun i hi => checked_range ckG_14_m_15 (by omega) (by omega)
private def kGL_14 : Nat → Bool := fun i => f5FastKGL false 14 i p rowGL_14 colGL_14
private theorem ckGL_14_0 : rangeCheck 0 10 kGL_14 = true := by decide +kernel
private theorem ckGL_14_1 : rangeCheck 10 5 kGL_14 = true := by decide +kernel
private theorem ckGL_14_m_15 : rangeCheck 0 15 kGL_14 = true := concatenate 0 10 5 ckGL_14_0 ckGL_14_1
theorem kGL_14_ok : ∀ i ≤ 14, f5FastKGL false 14 i p rowGL_14 colGL_14 = true :=
  fun i hi => checked_range ckGL_14_m_15 (by omega) (by omega)
private def k0_14 : Nat → Bool := fun i => f5FastKGL true 14 i p row0_14 col0_14
private theorem ck0_14_0 : rangeCheck 0 10 k0_14 = true := by decide +kernel
private theorem ck0_14_1 : rangeCheck 10 5 k0_14 = true := by decide +kernel
private theorem ck0_14_m_15 : rangeCheck 0 15 k0_14 = true := concatenate 0 10 5 ck0_14_0 ck0_14_1
theorem k0_14_ok : ∀ i ≤ 14, f5FastKGL true 14 i p row0_14 col0_14 = true :=
  fun i hi => checked_range ck0_14_m_15 (by omega) (by omega)
theorem p_15 : WeightOK 16 15 (p.getD 15 0) = true := by decide +kernel
theorem a_15 : WeightOK 2 15 (a.getD 15 0) = true := by decide +kernel
theorem eL_15 : f5TermLOK 15 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_15 : f5TermGOK 15 (endsG.getD 0 0) = true := by decide +kernel
private def kG_15 : Nat → Bool := fun i => f5FastKG 15 i p rowG_15 colG_15
private theorem ckG_15_0 : rangeCheck 0 10 kG_15 = true := by decide +kernel
private theorem ckG_15_1 : rangeCheck 10 6 kG_15 = true := by decide +kernel
private theorem ckG_15_m_16 : rangeCheck 0 16 kG_15 = true := concatenate 0 10 6 ckG_15_0 ckG_15_1
theorem kG_15_ok : ∀ i ≤ 15, f5FastKG 15 i p rowG_15 colG_15 = true :=
  fun i hi => checked_range ckG_15_m_16 (by omega) (by omega)
private def kGL_15 : Nat → Bool := fun i => f5FastKGL false 15 i p rowGL_15 colGL_15
private theorem ckGL_15_0 : rangeCheck 0 10 kGL_15 = true := by decide +kernel
private theorem ckGL_15_1 : rangeCheck 10 6 kGL_15 = true := by decide +kernel
private theorem ckGL_15_m_16 : rangeCheck 0 16 kGL_15 = true := concatenate 0 10 6 ckGL_15_0 ckGL_15_1
theorem kGL_15_ok : ∀ i ≤ 15, f5FastKGL false 15 i p rowGL_15 colGL_15 = true :=
  fun i hi => checked_range ckGL_15_m_16 (by omega) (by omega)
private def k0_15 : Nat → Bool := fun i => f5FastKGL true 15 i p row0_15 col0_15
private theorem ck0_15_0 : rangeCheck 0 10 k0_15 = true := by decide +kernel
private theorem ck0_15_1 : rangeCheck 10 6 k0_15 = true := by decide +kernel
private theorem ck0_15_m_16 : rangeCheck 0 16 k0_15 = true := concatenate 0 10 6 ck0_15_0 ck0_15_1
theorem k0_15_ok : ∀ i ≤ 15, f5FastKGL true 15 i p row0_15 col0_15 = true :=
  fun i hi => checked_range ck0_15_m_16 (by omega) (by omega)
theorem p_16 : WeightOK 16 16 (p.getD 16 0) = true := by decide +kernel
theorem a_16 : WeightOK 2 16 (a.getD 16 0) = true := by decide +kernel
theorem eL_16 : f5TermLOK 16 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_16 : f5TermGOK 16 (endsG.getD 0 0) = true := by decide +kernel
private def kG_16 : Nat → Bool := fun i => f5FastKG 16 i p rowG_16 colG_16
private theorem ckG_16_0 : rangeCheck 0 10 kG_16 = true := by decide +kernel
private theorem ckG_16_1 : rangeCheck 10 7 kG_16 = true := by decide +kernel
private theorem ckG_16_m_17 : rangeCheck 0 17 kG_16 = true := concatenate 0 10 7 ckG_16_0 ckG_16_1
theorem kG_16_ok : ∀ i ≤ 16, f5FastKG 16 i p rowG_16 colG_16 = true :=
  fun i hi => checked_range ckG_16_m_17 (by omega) (by omega)
private def kGL_16 : Nat → Bool := fun i => f5FastKGL false 16 i p rowGL_16 colGL_16
private theorem ckGL_16_0 : rangeCheck 0 10 kGL_16 = true := by decide +kernel
private theorem ckGL_16_1 : rangeCheck 10 7 kGL_16 = true := by decide +kernel
private theorem ckGL_16_m_17 : rangeCheck 0 17 kGL_16 = true := concatenate 0 10 7 ckGL_16_0 ckGL_16_1
theorem kGL_16_ok : ∀ i ≤ 16, f5FastKGL false 16 i p rowGL_16 colGL_16 = true :=
  fun i hi => checked_range ckGL_16_m_17 (by omega) (by omega)
private def k0_16 : Nat → Bool := fun i => f5FastKGL true 16 i p row0_16 col0_16
private theorem ck0_16_0 : rangeCheck 0 10 k0_16 = true := by decide +kernel
private theorem ck0_16_1 : rangeCheck 10 7 k0_16 = true := by decide +kernel
private theorem ck0_16_m_17 : rangeCheck 0 17 k0_16 = true := concatenate 0 10 7 ck0_16_0 ck0_16_1
theorem k0_16_ok : ∀ i ≤ 16, f5FastKGL true 16 i p row0_16 col0_16 = true :=
  fun i hi => checked_range ck0_16_m_17 (by omega) (by omega)
theorem p_17 : WeightOK 16 17 (p.getD 17 0) = true := by decide +kernel
theorem a_17 : WeightOK 2 17 (a.getD 17 0) = true := by decide +kernel
theorem eL_17 : f5TermLOK 17 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_17 : f5TermGOK 17 (endsG.getD 0 0) = true := by decide +kernel
private def kG_17 : Nat → Bool := fun i => f5FastKG 17 i p rowG_17 colG_17
private theorem ckG_17_0 : rangeCheck 0 10 kG_17 = true := by decide +kernel
private theorem ckG_17_1 : rangeCheck 10 8 kG_17 = true := by decide +kernel
private theorem ckG_17_m_18 : rangeCheck 0 18 kG_17 = true := concatenate 0 10 8 ckG_17_0 ckG_17_1
theorem kG_17_ok : ∀ i ≤ 17, f5FastKG 17 i p rowG_17 colG_17 = true :=
  fun i hi => checked_range ckG_17_m_18 (by omega) (by omega)
private def kGL_17 : Nat → Bool := fun i => f5FastKGL false 17 i p rowGL_17 colGL_17
private theorem ckGL_17_0 : rangeCheck 0 10 kGL_17 = true := by decide +kernel
private theorem ckGL_17_1 : rangeCheck 10 8 kGL_17 = true := by decide +kernel
private theorem ckGL_17_m_18 : rangeCheck 0 18 kGL_17 = true := concatenate 0 10 8 ckGL_17_0 ckGL_17_1
theorem kGL_17_ok : ∀ i ≤ 17, f5FastKGL false 17 i p rowGL_17 colGL_17 = true :=
  fun i hi => checked_range ckGL_17_m_18 (by omega) (by omega)
private def k0_17 : Nat → Bool := fun i => f5FastKGL true 17 i p row0_17 col0_17
private theorem ck0_17_0 : rangeCheck 0 10 k0_17 = true := by decide +kernel
private theorem ck0_17_1 : rangeCheck 10 8 k0_17 = true := by decide +kernel
private theorem ck0_17_m_18 : rangeCheck 0 18 k0_17 = true := concatenate 0 10 8 ck0_17_0 ck0_17_1
theorem k0_17_ok : ∀ i ≤ 17, f5FastKGL true 17 i p row0_17 col0_17 = true :=
  fun i hi => checked_range ck0_17_m_18 (by omega) (by omega)
theorem p_18 : WeightOK 16 18 (p.getD 18 0) = true := by decide +kernel
theorem a_18 : WeightOK 2 18 (a.getD 18 0) = true := by decide +kernel
theorem eL_18 : f5TermLOK 18 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_18 : f5TermGOK 18 (endsG.getD 0 0) = true := by decide +kernel
private def kG_18 : Nat → Bool := fun i => f5FastKG 18 i p rowG_18 colG_18
private theorem ckG_18_0 : rangeCheck 0 10 kG_18 = true := by decide +kernel
private theorem ckG_18_1 : rangeCheck 10 9 kG_18 = true := by decide +kernel
private theorem ckG_18_m_19 : rangeCheck 0 19 kG_18 = true := concatenate 0 10 9 ckG_18_0 ckG_18_1
theorem kG_18_ok : ∀ i ≤ 18, f5FastKG 18 i p rowG_18 colG_18 = true :=
  fun i hi => checked_range ckG_18_m_19 (by omega) (by omega)
private def kGL_18 : Nat → Bool := fun i => f5FastKGL false 18 i p rowGL_18 colGL_18
private theorem ckGL_18_0 : rangeCheck 0 10 kGL_18 = true := by decide +kernel
private theorem ckGL_18_1 : rangeCheck 10 9 kGL_18 = true := by decide +kernel
private theorem ckGL_18_m_19 : rangeCheck 0 19 kGL_18 = true := concatenate 0 10 9 ckGL_18_0 ckGL_18_1
theorem kGL_18_ok : ∀ i ≤ 18, f5FastKGL false 18 i p rowGL_18 colGL_18 = true :=
  fun i hi => checked_range ckGL_18_m_19 (by omega) (by omega)
private def k0_18 : Nat → Bool := fun i => f5FastKGL true 18 i p row0_18 col0_18
private theorem ck0_18_0 : rangeCheck 0 10 k0_18 = true := by decide +kernel
private theorem ck0_18_1 : rangeCheck 10 9 k0_18 = true := by decide +kernel
private theorem ck0_18_m_19 : rangeCheck 0 19 k0_18 = true := concatenate 0 10 9 ck0_18_0 ck0_18_1
theorem k0_18_ok : ∀ i ≤ 18, f5FastKGL true 18 i p row0_18 col0_18 = true :=
  fun i hi => checked_range ck0_18_m_19 (by omega) (by omega)
theorem p_19 : WeightOK 16 19 (p.getD 19 0) = true := by decide +kernel
theorem a_19 : WeightOK 2 19 (a.getD 19 0) = true := by decide +kernel
theorem eL_19 : f5TermLOK 19 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_19 : f5TermGOK 19 (endsG.getD 0 0) = true := by decide +kernel
private def kG_19 : Nat → Bool := fun i => f5FastKG 19 i p rowG_19 colG_19
private theorem ckG_19_0 : rangeCheck 0 10 kG_19 = true := by decide +kernel
private theorem ckG_19_1 : rangeCheck 10 10 kG_19 = true := by decide +kernel
private theorem ckG_19_m_20 : rangeCheck 0 20 kG_19 = true := concatenate 0 10 10 ckG_19_0 ckG_19_1
theorem kG_19_ok : ∀ i ≤ 19, f5FastKG 19 i p rowG_19 colG_19 = true :=
  fun i hi => checked_range ckG_19_m_20 (by omega) (by omega)
private def kGL_19 : Nat → Bool := fun i => f5FastKGL false 19 i p rowGL_19 colGL_19
private theorem ckGL_19_0 : rangeCheck 0 10 kGL_19 = true := by decide +kernel
private theorem ckGL_19_1 : rangeCheck 10 10 kGL_19 = true := by decide +kernel
private theorem ckGL_19_m_20 : rangeCheck 0 20 kGL_19 = true := concatenate 0 10 10 ckGL_19_0 ckGL_19_1
theorem kGL_19_ok : ∀ i ≤ 19, f5FastKGL false 19 i p rowGL_19 colGL_19 = true :=
  fun i hi => checked_range ckGL_19_m_20 (by omega) (by omega)
private def k0_19 : Nat → Bool := fun i => f5FastKGL true 19 i p row0_19 col0_19
private theorem ck0_19_0 : rangeCheck 0 10 k0_19 = true := by decide +kernel
private theorem ck0_19_1 : rangeCheck 10 10 k0_19 = true := by decide +kernel
private theorem ck0_19_m_20 : rangeCheck 0 20 k0_19 = true := concatenate 0 10 10 ck0_19_0 ck0_19_1
theorem k0_19_ok : ∀ i ≤ 19, f5FastKGL true 19 i p row0_19 col0_19 = true :=
  fun i hi => checked_range ck0_19_m_20 (by omega) (by omega)
theorem p_20 : WeightOK 16 20 (p.getD 20 0) = true := by decide +kernel
theorem a_20 : WeightOK 2 20 (a.getD 20 0) = true := by decide +kernel
theorem eL_20 : f5TermLOK 20 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_20 : f5TermGOK 20 (endsG.getD 0 0) = true := by decide +kernel
private def kG_20 : Nat → Bool := fun i => f5FastKG 20 i p rowG_20 colG_20
private theorem ckG_20_0 : rangeCheck 0 10 kG_20 = true := by decide +kernel
private theorem ckG_20_1 : rangeCheck 10 10 kG_20 = true := by decide +kernel
private theorem ckG_20_2 : rangeCheck 20 1 kG_20 = true := by decide +kernel
private theorem ckG_20_m_20 : rangeCheck 0 20 kG_20 = true := concatenate 0 10 10 ckG_20_0 ckG_20_1
private theorem ckG_20_m_21 : rangeCheck 0 21 kG_20 = true := concatenate 0 20 1 ckG_20_m_20 ckG_20_2
theorem kG_20_ok : ∀ i ≤ 20, f5FastKG 20 i p rowG_20 colG_20 = true :=
  fun i hi => checked_range ckG_20_m_21 (by omega) (by omega)
private def kGL_20 : Nat → Bool := fun i => f5FastKGL false 20 i p rowGL_20 colGL_20
private theorem ckGL_20_0 : rangeCheck 0 10 kGL_20 = true := by decide +kernel
private theorem ckGL_20_1 : rangeCheck 10 10 kGL_20 = true := by decide +kernel
private theorem ckGL_20_2 : rangeCheck 20 1 kGL_20 = true := by decide +kernel
private theorem ckGL_20_m_20 : rangeCheck 0 20 kGL_20 = true := concatenate 0 10 10 ckGL_20_0 ckGL_20_1
private theorem ckGL_20_m_21 : rangeCheck 0 21 kGL_20 = true := concatenate 0 20 1 ckGL_20_m_20 ckGL_20_2
theorem kGL_20_ok : ∀ i ≤ 20, f5FastKGL false 20 i p rowGL_20 colGL_20 = true :=
  fun i hi => checked_range ckGL_20_m_21 (by omega) (by omega)
private def k0_20 : Nat → Bool := fun i => f5FastKGL true 20 i p row0_20 col0_20
private theorem ck0_20_0 : rangeCheck 0 10 k0_20 = true := by decide +kernel
private theorem ck0_20_1 : rangeCheck 10 10 k0_20 = true := by decide +kernel
private theorem ck0_20_2 : rangeCheck 20 1 k0_20 = true := by decide +kernel
private theorem ck0_20_m_20 : rangeCheck 0 20 k0_20 = true := concatenate 0 10 10 ck0_20_0 ck0_20_1
private theorem ck0_20_m_21 : rangeCheck 0 21 k0_20 = true := concatenate 0 20 1 ck0_20_m_20 ck0_20_2
theorem k0_20_ok : ∀ i ≤ 20, f5FastKGL true 20 i p row0_20 col0_20 = true :=
  fun i hi => checked_range ck0_20_m_21 (by omega) (by omega)
theorem p_21 : WeightOK 16 21 (p.getD 21 0) = true := by decide +kernel
theorem a_21 : WeightOK 2 21 (a.getD 21 0) = true := by decide +kernel
theorem eL_21 : f5TermLOK 21 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_21 : f5TermGOK 21 (endsG.getD 0 0) = true := by decide +kernel
private def kG_21 : Nat → Bool := fun i => f5FastKG 21 i p rowG_21 colG_21
private theorem ckG_21_0 : rangeCheck 0 10 kG_21 = true := by decide +kernel
private theorem ckG_21_1 : rangeCheck 10 10 kG_21 = true := by decide +kernel
private theorem ckG_21_2 : rangeCheck 20 2 kG_21 = true := by decide +kernel
private theorem ckG_21_m_20 : rangeCheck 0 20 kG_21 = true := concatenate 0 10 10 ckG_21_0 ckG_21_1
private theorem ckG_21_m_22 : rangeCheck 0 22 kG_21 = true := concatenate 0 20 2 ckG_21_m_20 ckG_21_2
theorem kG_21_ok : ∀ i ≤ 21, f5FastKG 21 i p rowG_21 colG_21 = true :=
  fun i hi => checked_range ckG_21_m_22 (by omega) (by omega)
private def kGL_21 : Nat → Bool := fun i => f5FastKGL false 21 i p rowGL_21 colGL_21
private theorem ckGL_21_0 : rangeCheck 0 10 kGL_21 = true := by decide +kernel
private theorem ckGL_21_1 : rangeCheck 10 10 kGL_21 = true := by decide +kernel
private theorem ckGL_21_2 : rangeCheck 20 2 kGL_21 = true := by decide +kernel
private theorem ckGL_21_m_20 : rangeCheck 0 20 kGL_21 = true := concatenate 0 10 10 ckGL_21_0 ckGL_21_1
private theorem ckGL_21_m_22 : rangeCheck 0 22 kGL_21 = true := concatenate 0 20 2 ckGL_21_m_20 ckGL_21_2
theorem kGL_21_ok : ∀ i ≤ 21, f5FastKGL false 21 i p rowGL_21 colGL_21 = true :=
  fun i hi => checked_range ckGL_21_m_22 (by omega) (by omega)
private def k0_21 : Nat → Bool := fun i => f5FastKGL true 21 i p row0_21 col0_21
private theorem ck0_21_0 : rangeCheck 0 10 k0_21 = true := by decide +kernel
private theorem ck0_21_1 : rangeCheck 10 10 k0_21 = true := by decide +kernel
private theorem ck0_21_2 : rangeCheck 20 2 k0_21 = true := by decide +kernel
private theorem ck0_21_m_20 : rangeCheck 0 20 k0_21 = true := concatenate 0 10 10 ck0_21_0 ck0_21_1
private theorem ck0_21_m_22 : rangeCheck 0 22 k0_21 = true := concatenate 0 20 2 ck0_21_m_20 ck0_21_2
theorem k0_21_ok : ∀ i ≤ 21, f5FastKGL true 21 i p row0_21 col0_21 = true :=
  fun i hi => checked_range ck0_21_m_22 (by omega) (by omega)
theorem p_22 : WeightOK 16 22 (p.getD 22 0) = true := by decide +kernel
theorem a_22 : WeightOK 2 22 (a.getD 22 0) = true := by decide +kernel
theorem eL_22 : f5TermLOK 22 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_22 : f5TermGOK 22 (endsG.getD 0 0) = true := by decide +kernel
private def kG_22 : Nat → Bool := fun i => f5FastKG 22 i p rowG_22 colG_22
private theorem ckG_22_0 : rangeCheck 0 10 kG_22 = true := by decide +kernel
private theorem ckG_22_1 : rangeCheck 10 10 kG_22 = true := by decide +kernel
private theorem ckG_22_2 : rangeCheck 20 3 kG_22 = true := by decide +kernel
private theorem ckG_22_m_20 : rangeCheck 0 20 kG_22 = true := concatenate 0 10 10 ckG_22_0 ckG_22_1
private theorem ckG_22_m_23 : rangeCheck 0 23 kG_22 = true := concatenate 0 20 3 ckG_22_m_20 ckG_22_2
theorem kG_22_ok : ∀ i ≤ 22, f5FastKG 22 i p rowG_22 colG_22 = true :=
  fun i hi => checked_range ckG_22_m_23 (by omega) (by omega)
private def kGL_22 : Nat → Bool := fun i => f5FastKGL false 22 i p rowGL_22 colGL_22
private theorem ckGL_22_0 : rangeCheck 0 10 kGL_22 = true := by decide +kernel
private theorem ckGL_22_1 : rangeCheck 10 10 kGL_22 = true := by decide +kernel
private theorem ckGL_22_2 : rangeCheck 20 3 kGL_22 = true := by decide +kernel
private theorem ckGL_22_m_20 : rangeCheck 0 20 kGL_22 = true := concatenate 0 10 10 ckGL_22_0 ckGL_22_1
private theorem ckGL_22_m_23 : rangeCheck 0 23 kGL_22 = true := concatenate 0 20 3 ckGL_22_m_20 ckGL_22_2
theorem kGL_22_ok : ∀ i ≤ 22, f5FastKGL false 22 i p rowGL_22 colGL_22 = true :=
  fun i hi => checked_range ckGL_22_m_23 (by omega) (by omega)
private def k0_22 : Nat → Bool := fun i => f5FastKGL true 22 i p row0_22 col0_22
private theorem ck0_22_0 : rangeCheck 0 10 k0_22 = true := by decide +kernel
private theorem ck0_22_1 : rangeCheck 10 10 k0_22 = true := by decide +kernel
private theorem ck0_22_2 : rangeCheck 20 3 k0_22 = true := by decide +kernel
private theorem ck0_22_m_20 : rangeCheck 0 20 k0_22 = true := concatenate 0 10 10 ck0_22_0 ck0_22_1
private theorem ck0_22_m_23 : rangeCheck 0 23 k0_22 = true := concatenate 0 20 3 ck0_22_m_20 ck0_22_2
theorem k0_22_ok : ∀ i ≤ 22, f5FastKGL true 22 i p row0_22 col0_22 = true :=
  fun i hi => checked_range ck0_22_m_23 (by omega) (by omega)
theorem p_23 : WeightOK 16 23 (p.getD 23 0) = true := by decide +kernel
theorem a_23 : WeightOK 2 23 (a.getD 23 0) = true := by decide +kernel
theorem eL_23 : f5TermLOK 23 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_23 : f5TermGOK 23 (endsG.getD 0 0) = true := by decide +kernel
private def kG_23 : Nat → Bool := fun i => f5FastKG 23 i p rowG_23 colG_23
private theorem ckG_23_0 : rangeCheck 0 10 kG_23 = true := by decide +kernel
private theorem ckG_23_1 : rangeCheck 10 10 kG_23 = true := by decide +kernel
private theorem ckG_23_2 : rangeCheck 20 4 kG_23 = true := by decide +kernel
private theorem ckG_23_m_20 : rangeCheck 0 20 kG_23 = true := concatenate 0 10 10 ckG_23_0 ckG_23_1
private theorem ckG_23_m_24 : rangeCheck 0 24 kG_23 = true := concatenate 0 20 4 ckG_23_m_20 ckG_23_2
theorem kG_23_ok : ∀ i ≤ 23, f5FastKG 23 i p rowG_23 colG_23 = true :=
  fun i hi => checked_range ckG_23_m_24 (by omega) (by omega)
private def kGL_23 : Nat → Bool := fun i => f5FastKGL false 23 i p rowGL_23 colGL_23
private theorem ckGL_23_0 : rangeCheck 0 10 kGL_23 = true := by decide +kernel
private theorem ckGL_23_1 : rangeCheck 10 10 kGL_23 = true := by decide +kernel
private theorem ckGL_23_2 : rangeCheck 20 4 kGL_23 = true := by decide +kernel
private theorem ckGL_23_m_20 : rangeCheck 0 20 kGL_23 = true := concatenate 0 10 10 ckGL_23_0 ckGL_23_1
private theorem ckGL_23_m_24 : rangeCheck 0 24 kGL_23 = true := concatenate 0 20 4 ckGL_23_m_20 ckGL_23_2
theorem kGL_23_ok : ∀ i ≤ 23, f5FastKGL false 23 i p rowGL_23 colGL_23 = true :=
  fun i hi => checked_range ckGL_23_m_24 (by omega) (by omega)
private def k0_23 : Nat → Bool := fun i => f5FastKGL true 23 i p row0_23 col0_23
private theorem ck0_23_0 : rangeCheck 0 10 k0_23 = true := by decide +kernel
private theorem ck0_23_1 : rangeCheck 10 10 k0_23 = true := by decide +kernel
private theorem ck0_23_2 : rangeCheck 20 4 k0_23 = true := by decide +kernel
private theorem ck0_23_m_20 : rangeCheck 0 20 k0_23 = true := concatenate 0 10 10 ck0_23_0 ck0_23_1
private theorem ck0_23_m_24 : rangeCheck 0 24 k0_23 = true := concatenate 0 20 4 ck0_23_m_20 ck0_23_2
theorem k0_23_ok : ∀ i ≤ 23, f5FastKGL true 23 i p row0_23 col0_23 = true :=
  fun i hi => checked_range ck0_23_m_24 (by omega) (by omega)
theorem p_24 : WeightOK 16 24 (p.getD 24 0) = true := by decide +kernel
theorem a_24 : WeightOK 2 24 (a.getD 24 0) = true := by decide +kernel
theorem eL_24 : f5TermLOK 24 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_24 : f5TermGOK 24 (endsG.getD 0 0) = true := by decide +kernel
private def kG_24 : Nat → Bool := fun i => f5FastKG 24 i p rowG_24 colG_24
private theorem ckG_24_0 : rangeCheck 0 10 kG_24 = true := by decide +kernel
private theorem ckG_24_1 : rangeCheck 10 10 kG_24 = true := by decide +kernel
private theorem ckG_24_2 : rangeCheck 20 5 kG_24 = true := by decide +kernel
private theorem ckG_24_m_20 : rangeCheck 0 20 kG_24 = true := concatenate 0 10 10 ckG_24_0 ckG_24_1
private theorem ckG_24_m_25 : rangeCheck 0 25 kG_24 = true := concatenate 0 20 5 ckG_24_m_20 ckG_24_2
theorem kG_24_ok : ∀ i ≤ 24, f5FastKG 24 i p rowG_24 colG_24 = true :=
  fun i hi => checked_range ckG_24_m_25 (by omega) (by omega)
private def kGL_24 : Nat → Bool := fun i => f5FastKGL false 24 i p rowGL_24 colGL_24
private theorem ckGL_24_0 : rangeCheck 0 10 kGL_24 = true := by decide +kernel
private theorem ckGL_24_1 : rangeCheck 10 10 kGL_24 = true := by decide +kernel
private theorem ckGL_24_2 : rangeCheck 20 5 kGL_24 = true := by decide +kernel
private theorem ckGL_24_m_20 : rangeCheck 0 20 kGL_24 = true := concatenate 0 10 10 ckGL_24_0 ckGL_24_1
private theorem ckGL_24_m_25 : rangeCheck 0 25 kGL_24 = true := concatenate 0 20 5 ckGL_24_m_20 ckGL_24_2
theorem kGL_24_ok : ∀ i ≤ 24, f5FastKGL false 24 i p rowGL_24 colGL_24 = true :=
  fun i hi => checked_range ckGL_24_m_25 (by omega) (by omega)
private def k0_24 : Nat → Bool := fun i => f5FastKGL true 24 i p row0_24 col0_24
private theorem ck0_24_0 : rangeCheck 0 10 k0_24 = true := by decide +kernel
private theorem ck0_24_1 : rangeCheck 10 10 k0_24 = true := by decide +kernel
private theorem ck0_24_2 : rangeCheck 20 5 k0_24 = true := by decide +kernel
private theorem ck0_24_m_20 : rangeCheck 0 20 k0_24 = true := concatenate 0 10 10 ck0_24_0 ck0_24_1
private theorem ck0_24_m_25 : rangeCheck 0 25 k0_24 = true := concatenate 0 20 5 ck0_24_m_20 ck0_24_2
theorem k0_24_ok : ∀ i ≤ 24, f5FastKGL true 24 i p row0_24 col0_24 = true :=
  fun i hi => checked_range ck0_24_m_25 (by omega) (by omega)
theorem p_25 : WeightOK 16 25 (p.getD 25 0) = true := by decide +kernel
theorem a_25 : WeightOK 2 25 (a.getD 25 0) = true := by decide +kernel
theorem eL_25 : f5TermLOK 25 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_25 : f5TermGOK 25 (endsG.getD 0 0) = true := by decide +kernel
private def kG_25 : Nat → Bool := fun i => f5FastKG 25 i p rowG_25 colG_25
private theorem ckG_25_0 : rangeCheck 0 10 kG_25 = true := by decide +kernel
private theorem ckG_25_1 : rangeCheck 10 10 kG_25 = true := by decide +kernel
private theorem ckG_25_2 : rangeCheck 20 6 kG_25 = true := by decide +kernel
private theorem ckG_25_m_20 : rangeCheck 0 20 kG_25 = true := concatenate 0 10 10 ckG_25_0 ckG_25_1
private theorem ckG_25_m_26 : rangeCheck 0 26 kG_25 = true := concatenate 0 20 6 ckG_25_m_20 ckG_25_2
theorem kG_25_ok : ∀ i ≤ 25, f5FastKG 25 i p rowG_25 colG_25 = true :=
  fun i hi => checked_range ckG_25_m_26 (by omega) (by omega)
private def kGL_25 : Nat → Bool := fun i => f5FastKGL false 25 i p rowGL_25 colGL_25
private theorem ckGL_25_0 : rangeCheck 0 10 kGL_25 = true := by decide +kernel
private theorem ckGL_25_1 : rangeCheck 10 10 kGL_25 = true := by decide +kernel
private theorem ckGL_25_2 : rangeCheck 20 6 kGL_25 = true := by decide +kernel
private theorem ckGL_25_m_20 : rangeCheck 0 20 kGL_25 = true := concatenate 0 10 10 ckGL_25_0 ckGL_25_1
private theorem ckGL_25_m_26 : rangeCheck 0 26 kGL_25 = true := concatenate 0 20 6 ckGL_25_m_20 ckGL_25_2
theorem kGL_25_ok : ∀ i ≤ 25, f5FastKGL false 25 i p rowGL_25 colGL_25 = true :=
  fun i hi => checked_range ckGL_25_m_26 (by omega) (by omega)
private def k0_25 : Nat → Bool := fun i => f5FastKGL true 25 i p row0_25 col0_25
private theorem ck0_25_0 : rangeCheck 0 10 k0_25 = true := by decide +kernel
private theorem ck0_25_1 : rangeCheck 10 10 k0_25 = true := by decide +kernel
private theorem ck0_25_2 : rangeCheck 20 6 k0_25 = true := by decide +kernel
private theorem ck0_25_m_20 : rangeCheck 0 20 k0_25 = true := concatenate 0 10 10 ck0_25_0 ck0_25_1
private theorem ck0_25_m_26 : rangeCheck 0 26 k0_25 = true := concatenate 0 20 6 ck0_25_m_20 ck0_25_2
theorem k0_25_ok : ∀ i ≤ 25, f5FastKGL true 25 i p row0_25 col0_25 = true :=
  fun i hi => checked_range ck0_25_m_26 (by omega) (by omega)
theorem p_26 : WeightOK 16 26 (p.getD 26 0) = true := by decide +kernel
theorem a_26 : WeightOK 2 26 (a.getD 26 0) = true := by decide +kernel
theorem eL_26 : f5TermLOK 26 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_26 : f5TermGOK 26 (endsG.getD 0 0) = true := by decide +kernel
private def kG_26 : Nat → Bool := fun i => f5FastKG 26 i p rowG_26 colG_26
private theorem ckG_26_0 : rangeCheck 0 10 kG_26 = true := by decide +kernel
private theorem ckG_26_1 : rangeCheck 10 10 kG_26 = true := by decide +kernel
private theorem ckG_26_2 : rangeCheck 20 7 kG_26 = true := by decide +kernel
private theorem ckG_26_m_20 : rangeCheck 0 20 kG_26 = true := concatenate 0 10 10 ckG_26_0 ckG_26_1
private theorem ckG_26_m_27 : rangeCheck 0 27 kG_26 = true := concatenate 0 20 7 ckG_26_m_20 ckG_26_2
theorem kG_26_ok : ∀ i ≤ 26, f5FastKG 26 i p rowG_26 colG_26 = true :=
  fun i hi => checked_range ckG_26_m_27 (by omega) (by omega)
private def kGL_26 : Nat → Bool := fun i => f5FastKGL false 26 i p rowGL_26 colGL_26
private theorem ckGL_26_0 : rangeCheck 0 10 kGL_26 = true := by decide +kernel
private theorem ckGL_26_1 : rangeCheck 10 10 kGL_26 = true := by decide +kernel
private theorem ckGL_26_2 : rangeCheck 20 7 kGL_26 = true := by decide +kernel
private theorem ckGL_26_m_20 : rangeCheck 0 20 kGL_26 = true := concatenate 0 10 10 ckGL_26_0 ckGL_26_1
private theorem ckGL_26_m_27 : rangeCheck 0 27 kGL_26 = true := concatenate 0 20 7 ckGL_26_m_20 ckGL_26_2
theorem kGL_26_ok : ∀ i ≤ 26, f5FastKGL false 26 i p rowGL_26 colGL_26 = true :=
  fun i hi => checked_range ckGL_26_m_27 (by omega) (by omega)
private def k0_26 : Nat → Bool := fun i => f5FastKGL true 26 i p row0_26 col0_26
private theorem ck0_26_0 : rangeCheck 0 10 k0_26 = true := by decide +kernel
private theorem ck0_26_1 : rangeCheck 10 10 k0_26 = true := by decide +kernel
private theorem ck0_26_2 : rangeCheck 20 7 k0_26 = true := by decide +kernel
private theorem ck0_26_m_20 : rangeCheck 0 20 k0_26 = true := concatenate 0 10 10 ck0_26_0 ck0_26_1
private theorem ck0_26_m_27 : rangeCheck 0 27 k0_26 = true := concatenate 0 20 7 ck0_26_m_20 ck0_26_2
theorem k0_26_ok : ∀ i ≤ 26, f5FastKGL true 26 i p row0_26 col0_26 = true :=
  fun i hi => checked_range ck0_26_m_27 (by omega) (by omega)
theorem p_27 : WeightOK 16 27 (p.getD 27 0) = true := by decide +kernel
theorem a_27 : WeightOK 2 27 (a.getD 27 0) = true := by decide +kernel
theorem eL_27 : f5TermLOK 27 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_27 : f5TermGOK 27 (endsG.getD 0 0) = true := by decide +kernel
private def kG_27 : Nat → Bool := fun i => f5FastKG 27 i p rowG_27 colG_27
private theorem ckG_27_0 : rangeCheck 0 10 kG_27 = true := by decide +kernel
private theorem ckG_27_1 : rangeCheck 10 10 kG_27 = true := by decide +kernel
private theorem ckG_27_2 : rangeCheck 20 8 kG_27 = true := by decide +kernel
private theorem ckG_27_m_20 : rangeCheck 0 20 kG_27 = true := concatenate 0 10 10 ckG_27_0 ckG_27_1
private theorem ckG_27_m_28 : rangeCheck 0 28 kG_27 = true := concatenate 0 20 8 ckG_27_m_20 ckG_27_2
theorem kG_27_ok : ∀ i ≤ 27, f5FastKG 27 i p rowG_27 colG_27 = true :=
  fun i hi => checked_range ckG_27_m_28 (by omega) (by omega)
private def kGL_27 : Nat → Bool := fun i => f5FastKGL false 27 i p rowGL_27 colGL_27
private theorem ckGL_27_0 : rangeCheck 0 10 kGL_27 = true := by decide +kernel
private theorem ckGL_27_1 : rangeCheck 10 10 kGL_27 = true := by decide +kernel
private theorem ckGL_27_2 : rangeCheck 20 8 kGL_27 = true := by decide +kernel
private theorem ckGL_27_m_20 : rangeCheck 0 20 kGL_27 = true := concatenate 0 10 10 ckGL_27_0 ckGL_27_1
private theorem ckGL_27_m_28 : rangeCheck 0 28 kGL_27 = true := concatenate 0 20 8 ckGL_27_m_20 ckGL_27_2
theorem kGL_27_ok : ∀ i ≤ 27, f5FastKGL false 27 i p rowGL_27 colGL_27 = true :=
  fun i hi => checked_range ckGL_27_m_28 (by omega) (by omega)
private def k0_27 : Nat → Bool := fun i => f5FastKGL true 27 i p row0_27 col0_27
private theorem ck0_27_0 : rangeCheck 0 10 k0_27 = true := by decide +kernel
private theorem ck0_27_1 : rangeCheck 10 10 k0_27 = true := by decide +kernel
private theorem ck0_27_2 : rangeCheck 20 8 k0_27 = true := by decide +kernel
private theorem ck0_27_m_20 : rangeCheck 0 20 k0_27 = true := concatenate 0 10 10 ck0_27_0 ck0_27_1
private theorem ck0_27_m_28 : rangeCheck 0 28 k0_27 = true := concatenate 0 20 8 ck0_27_m_20 ck0_27_2
theorem k0_27_ok : ∀ i ≤ 27, f5FastKGL true 27 i p row0_27 col0_27 = true :=
  fun i hi => checked_range ck0_27_m_28 (by omega) (by omega)
theorem p_28 : WeightOK 16 28 (p.getD 28 0) = true := by decide +kernel
theorem a_28 : WeightOK 2 28 (a.getD 28 0) = true := by decide +kernel
theorem eL_28 : f5TermLOK 28 (endsL.getD 0 0) = true := by decide +kernel
theorem eG_28 : f5TermGOK 28 (endsG.getD 0 0) = true := by decide +kernel
private def kG_28 : Nat → Bool := fun i => f5FastKG 28 i p rowG_28 colG_28
private theorem ckG_28_0 : rangeCheck 0 10 kG_28 = true := by decide +kernel
private theorem ckG_28_1 : rangeCheck 10 10 kG_28 = true := by decide +kernel
private theorem ckG_28_2 : rangeCheck 20 9 kG_28 = true := by decide +kernel
private theorem ckG_28_m_20 : rangeCheck 0 20 kG_28 = true := concatenate 0 10 10 ckG_28_0 ckG_28_1
private theorem ckG_28_m_29 : rangeCheck 0 29 kG_28 = true := concatenate 0 20 9 ckG_28_m_20 ckG_28_2
theorem kG_28_ok : ∀ i ≤ 28, f5FastKG 28 i p rowG_28 colG_28 = true :=
  fun i hi => checked_range ckG_28_m_29 (by omega) (by omega)
private def kGL_28 : Nat → Bool := fun i => f5FastKGL false 28 i p rowGL_28 colGL_28
private theorem ckGL_28_0 : rangeCheck 0 10 kGL_28 = true := by decide +kernel
private theorem ckGL_28_1 : rangeCheck 10 10 kGL_28 = true := by decide +kernel
private theorem ckGL_28_2 : rangeCheck 20 9 kGL_28 = true := by decide +kernel
private theorem ckGL_28_m_20 : rangeCheck 0 20 kGL_28 = true := concatenate 0 10 10 ckGL_28_0 ckGL_28_1
private theorem ckGL_28_m_29 : rangeCheck 0 29 kGL_28 = true := concatenate 0 20 9 ckGL_28_m_20 ckGL_28_2
theorem kGL_28_ok : ∀ i ≤ 28, f5FastKGL false 28 i p rowGL_28 colGL_28 = true :=
  fun i hi => checked_range ckGL_28_m_29 (by omega) (by omega)
private def k0_28 : Nat → Bool := fun i => f5FastKGL true 28 i p row0_28 col0_28
private theorem ck0_28_0 : rangeCheck 0 10 k0_28 = true := by decide +kernel
private theorem ck0_28_1 : rangeCheck 10 10 k0_28 = true := by decide +kernel
private theorem ck0_28_2 : rangeCheck 20 9 k0_28 = true := by decide +kernel
private theorem ck0_28_m_20 : rangeCheck 0 20 k0_28 = true := concatenate 0 10 10 ck0_28_0 ck0_28_1
private theorem ck0_28_m_29 : rangeCheck 0 29 k0_28 = true := concatenate 0 20 9 ck0_28_m_20 ck0_28_2
theorem k0_28_ok : ∀ i ≤ 28, f5FastKGL true 28 i p row0_28 col0_28 = true :=
  fun i hi => checked_range ck0_28_m_29 (by omega) (by omega)

end ShrincsGolfCandidate.F5_2871.OccGCheck0
