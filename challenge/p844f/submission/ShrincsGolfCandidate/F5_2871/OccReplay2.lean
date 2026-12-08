import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay2
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccDP
open ShrincsGolfCandidate.F5_2871.OccBridge
open ShrincsGolfCandidate.F5_2871.OccGlobals
open ShrincsGolfCandidate.F5_2871.OccParams
open ShrincsGolfCandidate.F5_2871.OccGen

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 1500000

section Q41
private def s0_41 : Vec := f5Fixture 10 41 0
private theorem st_41_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_41.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_41_1 : rangeCheck 24 18 (fun z => fastStartOK z (s0_41.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_41_m_42 : rangeCheck 0 42 (fun z => fastStartOK z (s0_41.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 18 st_41_0 st_41_1
private def d1_41 : Vec := f5Fixture 11 41 1
private def t1_41 : Vec := f5Fixture 12 41 1
private def s1_41 : Vec := f5Fixture 10 41 1
private def f1_41 : Nat → Bool := streamI 41 p s0_41 d1_41 t1_41 s1_41 colsGL
private theorem c1_41_0 : rangeCheck 0 12 f1_41 = true := by decide +kernel
private theorem c1_41_1 : rangeCheck 12 12 f1_41 = true := by decide +kernel
private theorem c1_41_2 : rangeCheck 24 12 f1_41 = true := by decide +kernel
private theorem c1_41_3 : rangeCheck 36 6 f1_41 = true := by decide +kernel
private theorem c1_41_m_24 : rangeCheck 0 24 f1_41 = true := concatenate 0 12 12 c1_41_0 c1_41_1
private theorem c1_41_m_36 : rangeCheck 0 36 f1_41 = true := concatenate 0 24 12 c1_41_m_24 c1_41_2
private theorem c1_41_m_42 : rangeCheck 0 42 f1_41 = true := concatenate 0 36 6 c1_41_m_36 c1_41_3
private theorem h1_41 : StepInput 41 p s0_41 d1_41 t1_41 s1_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_41_m_42 (by omega) (by omega)
private def d2_41 : Vec := f5Fixture 11 41 2
private def t2_41 : Vec := f5Fixture 12 41 2
private def s2_41 : Vec := f5Fixture 10 41 2
private def f2_41 : Nat → Bool := streamI 41 p s1_41 d2_41 t2_41 s2_41 colsGL
private theorem c2_41_0 : rangeCheck 0 12 f2_41 = true := by decide +kernel
private theorem c2_41_1 : rangeCheck 12 12 f2_41 = true := by decide +kernel
private theorem c2_41_2 : rangeCheck 24 12 f2_41 = true := by decide +kernel
private theorem c2_41_3 : rangeCheck 36 6 f2_41 = true := by decide +kernel
private theorem c2_41_m_24 : rangeCheck 0 24 f2_41 = true := concatenate 0 12 12 c2_41_0 c2_41_1
private theorem c2_41_m_36 : rangeCheck 0 36 f2_41 = true := concatenate 0 24 12 c2_41_m_24 c2_41_2
private theorem c2_41_m_42 : rangeCheck 0 42 f2_41 = true := concatenate 0 36 6 c2_41_m_36 c2_41_3
private theorem h2_41 : StepInput 41 p s1_41 d2_41 t2_41 s2_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_41_m_42 (by omega) (by omega)
private def d3_41 : Vec := f5Fixture 11 41 3
private def t3_41 : Vec := f5Fixture 12 41 3
private def s3_41 : Vec := f5Fixture 10 41 3
private def f3_41 : Nat → Bool := streamI 41 p s2_41 d3_41 t3_41 s3_41 colsGL
private theorem c3_41_0 : rangeCheck 0 12 f3_41 = true := by decide +kernel
private theorem c3_41_1 : rangeCheck 12 12 f3_41 = true := by decide +kernel
private theorem c3_41_2 : rangeCheck 24 12 f3_41 = true := by decide +kernel
private theorem c3_41_3 : rangeCheck 36 6 f3_41 = true := by decide +kernel
private theorem c3_41_m_24 : rangeCheck 0 24 f3_41 = true := concatenate 0 12 12 c3_41_0 c3_41_1
private theorem c3_41_m_36 : rangeCheck 0 36 f3_41 = true := concatenate 0 24 12 c3_41_m_24 c3_41_2
private theorem c3_41_m_42 : rangeCheck 0 42 f3_41 = true := concatenate 0 36 6 c3_41_m_36 c3_41_3
private theorem h3_41 : StepInput 41 p s2_41 d3_41 t3_41 s3_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_41_m_42 (by omega) (by omega)
private def d4_41 : Vec := f5Fixture 11 41 4
private def t4_41 : Vec := f5Fixture 12 41 4
private def s4_41 : Vec := f5Fixture 10 41 4
private def f4_41 : Nat → Bool := streamI 41 p s3_41 d4_41 t4_41 s4_41 colsGL
private theorem c4_41_0 : rangeCheck 0 12 f4_41 = true := by decide +kernel
private theorem c4_41_1 : rangeCheck 12 12 f4_41 = true := by decide +kernel
private theorem c4_41_2 : rangeCheck 24 12 f4_41 = true := by decide +kernel
private theorem c4_41_3 : rangeCheck 36 6 f4_41 = true := by decide +kernel
private theorem c4_41_m_24 : rangeCheck 0 24 f4_41 = true := concatenate 0 12 12 c4_41_0 c4_41_1
private theorem c4_41_m_36 : rangeCheck 0 36 f4_41 = true := concatenate 0 24 12 c4_41_m_24 c4_41_2
private theorem c4_41_m_42 : rangeCheck 0 42 f4_41 = true := concatenate 0 36 6 c4_41_m_36 c4_41_3
private theorem h4_41 : StepInput 41 p s3_41 d4_41 t4_41 s4_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_41_m_42 (by omega) (by omega)
private def d5_41 : Vec := f5Fixture 11 41 5
private def t5_41 : Vec := f5Fixture 12 41 5
private def s5_41 : Vec := f5Fixture 10 41 5
private def f5_41 : Nat → Bool := streamI 41 p s4_41 d5_41 t5_41 s5_41 colsGL
private theorem c5_41_0 : rangeCheck 0 12 f5_41 = true := by decide +kernel
private theorem c5_41_1 : rangeCheck 12 12 f5_41 = true := by decide +kernel
private theorem c5_41_2 : rangeCheck 24 12 f5_41 = true := by decide +kernel
private theorem c5_41_3 : rangeCheck 36 6 f5_41 = true := by decide +kernel
private theorem c5_41_m_24 : rangeCheck 0 24 f5_41 = true := concatenate 0 12 12 c5_41_0 c5_41_1
private theorem c5_41_m_36 : rangeCheck 0 36 f5_41 = true := concatenate 0 24 12 c5_41_m_24 c5_41_2
private theorem c5_41_m_42 : rangeCheck 0 42 f5_41 = true := concatenate 0 36 6 c5_41_m_36 c5_41_3
private theorem h5_41 : StepInput 41 p s4_41 d5_41 t5_41 s5_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_41_m_42 (by omega) (by omega)
private def d6_41 : Vec := f5Fixture 11 41 6
private def t6_41 : Vec := f5Fixture 12 41 6
private def s6_41 : Vec := f5Fixture 10 41 6
private def f6_41 : Nat → Bool := streamI 41 p s5_41 d6_41 t6_41 s6_41 colsG
private theorem c6_41_0 : rangeCheck 0 12 f6_41 = true := by decide +kernel
private theorem c6_41_1 : rangeCheck 12 12 f6_41 = true := by decide +kernel
private theorem c6_41_2 : rangeCheck 24 12 f6_41 = true := by decide +kernel
private theorem c6_41_3 : rangeCheck 36 6 f6_41 = true := by decide +kernel
private theorem c6_41_m_24 : rangeCheck 0 24 f6_41 = true := concatenate 0 12 12 c6_41_0 c6_41_1
private theorem c6_41_m_36 : rangeCheck 0 36 f6_41 = true := concatenate 0 24 12 c6_41_m_24 c6_41_2
private theorem c6_41_m_42 : rangeCheck 0 42 f6_41 = true := concatenate 0 36 6 c6_41_m_36 c6_41_3
private theorem h6_41 : StepInput 41 p s5_41 d6_41 t6_41 s6_41 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_41_m_42 (by omega) (by omega)
private def d7_41 : Vec := f5Fixture 11 41 7
private def t7_41 : Vec := f5Fixture 12 41 7
private def s7_41 : Vec := f5Fixture 10 41 7
private def f7_41 : Nat → Bool := streamI 41 p s6_41 d7_41 t7_41 s7_41 colsGL
private theorem c7_41_0 : rangeCheck 0 12 f7_41 = true := by decide +kernel
private theorem c7_41_1 : rangeCheck 12 12 f7_41 = true := by decide +kernel
private theorem c7_41_2 : rangeCheck 24 12 f7_41 = true := by decide +kernel
private theorem c7_41_3 : rangeCheck 36 6 f7_41 = true := by decide +kernel
private theorem c7_41_m_24 : rangeCheck 0 24 f7_41 = true := concatenate 0 12 12 c7_41_0 c7_41_1
private theorem c7_41_m_36 : rangeCheck 0 36 f7_41 = true := concatenate 0 24 12 c7_41_m_24 c7_41_2
private theorem c7_41_m_42 : rangeCheck 0 42 f7_41 = true := concatenate 0 36 6 c7_41_m_36 c7_41_3
private theorem h7_41 : StepInput 41 p s6_41 d7_41 t7_41 s7_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_41_m_42 (by omega) (by omega)
private def d8_41 : Vec := f5Fixture 11 41 8
private def t8_41 : Vec := f5Fixture 12 41 8
private def s8_41 : Vec := f5Fixture 10 41 8
private def f8_41 : Nat → Bool := streamI 41 p s7_41 d8_41 t8_41 s8_41 colsGL
private theorem c8_41_0 : rangeCheck 0 12 f8_41 = true := by decide +kernel
private theorem c8_41_1 : rangeCheck 12 12 f8_41 = true := by decide +kernel
private theorem c8_41_2 : rangeCheck 24 12 f8_41 = true := by decide +kernel
private theorem c8_41_3 : rangeCheck 36 6 f8_41 = true := by decide +kernel
private theorem c8_41_m_24 : rangeCheck 0 24 f8_41 = true := concatenate 0 12 12 c8_41_0 c8_41_1
private theorem c8_41_m_36 : rangeCheck 0 36 f8_41 = true := concatenate 0 24 12 c8_41_m_24 c8_41_2
private theorem c8_41_m_42 : rangeCheck 0 42 f8_41 = true := concatenate 0 36 6 c8_41_m_36 c8_41_3
private theorem h8_41 : StepInput 41 p s7_41 d8_41 t8_41 s8_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_41_m_42 (by omega) (by omega)
private def d9_41 : Vec := f5Fixture 11 41 9
private def t9_41 : Vec := f5Fixture 12 41 9
private def s9_41 : Vec := f5Fixture 10 41 9
private def f9_41 : Nat → Bool := streamI 41 p s8_41 d9_41 t9_41 s9_41 colsGL
private theorem c9_41_0 : rangeCheck 0 12 f9_41 = true := by decide +kernel
private theorem c9_41_1 : rangeCheck 12 12 f9_41 = true := by decide +kernel
private theorem c9_41_2 : rangeCheck 24 12 f9_41 = true := by decide +kernel
private theorem c9_41_3 : rangeCheck 36 6 f9_41 = true := by decide +kernel
private theorem c9_41_m_24 : rangeCheck 0 24 f9_41 = true := concatenate 0 12 12 c9_41_0 c9_41_1
private theorem c9_41_m_36 : rangeCheck 0 36 f9_41 = true := concatenate 0 24 12 c9_41_m_24 c9_41_2
private theorem c9_41_m_42 : rangeCheck 0 42 f9_41 = true := concatenate 0 36 6 c9_41_m_36 c9_41_3
private theorem h9_41 : StepInput 41 p s8_41 d9_41 t9_41 s9_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_41_m_42 (by omega) (by omega)
private def d10_41 : Vec := f5Fixture 11 41 10
private def t10_41 : Vec := f5Fixture 12 41 10
private def s10_41 : Vec := f5Fixture 10 41 10
private def f10_41 : Nat → Bool := streamI 41 p s9_41 d10_41 t10_41 s10_41 colsGL
private theorem c10_41_0 : rangeCheck 0 12 f10_41 = true := by decide +kernel
private theorem c10_41_1 : rangeCheck 12 12 f10_41 = true := by decide +kernel
private theorem c10_41_2 : rangeCheck 24 12 f10_41 = true := by decide +kernel
private theorem c10_41_3 : rangeCheck 36 6 f10_41 = true := by decide +kernel
private theorem c10_41_m_24 : rangeCheck 0 24 f10_41 = true := concatenate 0 12 12 c10_41_0 c10_41_1
private theorem c10_41_m_36 : rangeCheck 0 36 f10_41 = true := concatenate 0 24 12 c10_41_m_24 c10_41_2
private theorem c10_41_m_42 : rangeCheck 0 42 f10_41 = true := concatenate 0 36 6 c10_41_m_36 c10_41_3
private theorem h10_41 : StepInput 41 p s9_41 d10_41 t10_41 s10_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_41_m_42 (by omega) (by omega)
private def d11_41 : Vec := f5Fixture 11 41 11
private def t11_41 : Vec := f5Fixture 12 41 11
private def s11_41 : Vec := f5Fixture 10 41 11
private def f11_41 : Nat → Bool := streamI 41 p s10_41 d11_41 t11_41 s11_41 cols0
private theorem c11_41_0 : rangeCheck 0 12 f11_41 = true := by decide +kernel
private theorem c11_41_1 : rangeCheck 12 12 f11_41 = true := by decide +kernel
private theorem c11_41_2 : rangeCheck 24 12 f11_41 = true := by decide +kernel
private theorem c11_41_3 : rangeCheck 36 6 f11_41 = true := by decide +kernel
private theorem c11_41_m_24 : rangeCheck 0 24 f11_41 = true := concatenate 0 12 12 c11_41_0 c11_41_1
private theorem c11_41_m_36 : rangeCheck 0 36 f11_41 = true := concatenate 0 24 12 c11_41_m_24 c11_41_2
private theorem c11_41_m_42 : rangeCheck 0 42 f11_41 = true := concatenate 0 36 6 c11_41_m_36 c11_41_3
private theorem h11_41 : StepInput 41 p s10_41 d11_41 t11_41 s11_41 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_41_m_42 (by omega) (by omega)
private def sums_41 : Vec := f5Fixture 13 41 0
private theorem rr_41_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_41 sums_41) = true := by decide +kernel
private theorem rr_41_1 : rangeCheck 24 18 (fun z => rootRowOK z a s11_41 sums_41) = true := by decide +kernel
private theorem rr_41_m_42 : rangeCheck 0 42 (fun z => rootRowOK z a s11_41 sums_41) = true := concatenate 0 24 18 rr_41_0 rr_41_1
private theorem root_41 : rootRaw 41 p a s11_41 = 7388881857796396634668360853332651406938 := by
  rw [root_rows 41 p a s11_41 sums_41 (fun z hz => checked_range rr_41_m_42 (by omega) (by omega))]; decide +kernel
private theorem rm_41_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_41.getD z 0)) = true := by decide +kernel
private theorem rm_41_1 : rangeCheck 24 18 (fun z => rowMaxOK z (s5_41.getD z 0)) = true := by decide +kernel
private theorem rm_41_m_42 : rangeCheck 0 42 (fun z => rowMaxOK z (s5_41.getD z 0)) = true := concatenate 0 24 18 rm_41_0 rm_41_1
private theorem lo6val_41 : lower6Raw 41 p s5_41 = f5PredLo6 41 := by decide +kernel
private theorem state5_41 : f5State5 41 = matrix 41 s5_41 := by
  have ok := setup67.down (by decide : 41 ≤ 67)
  have hp : WeightsCorrect 41 (bins 16 41) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 41 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 41 s0_41 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_41_m_42 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 41 ≤ 113) _ _ p s0_41 d1_41 t1_41 s1_41 colsGL hp hkGL h1_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s1_41 d2_41 t2_41 s2_41 colsGL hp hkGL h2_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s2_41 d3_41 t3_41 s3_41 colsGL hp hkGL h3_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s3_41 d4_41 t4_41 s4_41 colsGL hp hkGL h4_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s4_41 d5_41 t5_41 s5_41 colsGL hp hkGL h5_41]
theorem lower6_41 (pick : Nat → Nat) (hpick : ∀ z ≤ 41, pick z ≤ z) :
    round (sum (41 + 1) fun z => read (bins 16 41) 41 z * read (f5State5 41) z (pick z)) ≤ f5PredLo6 41 := by
  have ok := setup67.down (by decide : 41 ≤ 67)
  rw [state5_41]
  exact (lower6_bound p s5_41 ok.weights (fun z hz => checked_range rm_41_m_42 (by omega) (by omega)) pick hpick).trans_eq lo6val_41
theorem replay_41 : f5Inside 41 = f5Predicted 41 := by
  have ok := setup67.down (by decide : 41 ≤ 67)
  have hp : WeightsCorrect 41 (bins 16 41) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 41 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 41 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 41 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_41]
  rw [mat_step (by decide : 41 ≤ 113) _ _ p s5_41 d6_41 t6_41 s6_41 colsG hp hkG h6_41]; simp only [iterate]
  rw [mat_step (by decide : 41 ≤ 113) _ _ p s6_41 d7_41 t7_41 s7_41 colsGL hp hkGL h7_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s7_41 d8_41 t8_41 s8_41 colsGL hp hkGL h8_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s8_41 d9_41 t9_41 s9_41 colsGL hp hkGL h9_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s9_41 d10_41 t10_41 s10_41 colsGL hp hkGL h10_41,
      mat_step (by decide : 41 ≤ 113) _ _ p s10_41 d11_41 t11_41 s11_41 cols0 hp hk0 h11_41]
  exact ((root_correct p a s11_41 ok.weights ok.initial).trans root_41).trans (by decide +kernel)
private def u0_41 : Vec := f5Fixture 14 41 0
private theorem ust_41_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_41.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_41_1 : rangeCheck 24 18 (fun z => fastStartOK z (u0_41.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_41_m_42 : rangeCheck 0 42 (fun z => fastStartOK z (u0_41.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 18 ust_41_0 ust_41_1
private def ud1_41 : Vec := f5Fixture 15 41 1
private def ut1_41 : Vec := f5Fixture 16 41 1
private def u1_41 : Vec := f5Fixture 14 41 1
private def uf1_41 : Nat → Bool := streamI 41 p u0_41 ud1_41 ut1_41 u1_41 colsGL
private theorem uc1_41_0 : rangeCheck 0 12 uf1_41 = true := by decide +kernel
private theorem uc1_41_1 : rangeCheck 12 12 uf1_41 = true := by decide +kernel
private theorem uc1_41_2 : rangeCheck 24 12 uf1_41 = true := by decide +kernel
private theorem uc1_41_3 : rangeCheck 36 6 uf1_41 = true := by decide +kernel
private theorem uc1_41_m_24 : rangeCheck 0 24 uf1_41 = true := concatenate 0 12 12 uc1_41_0 uc1_41_1
private theorem uc1_41_m_36 : rangeCheck 0 36 uf1_41 = true := concatenate 0 24 12 uc1_41_m_24 uc1_41_2
private theorem uc1_41_m_42 : rangeCheck 0 42 uf1_41 = true := concatenate 0 36 6 uc1_41_m_36 uc1_41_3
private theorem uh1_41 : StepInput 41 p u0_41 ud1_41 ut1_41 u1_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_41_m_42 (by omega) (by omega)
private def ud2_41 : Vec := f5Fixture 15 41 2
private def ut2_41 : Vec := f5Fixture 16 41 2
private def u2_41 : Vec := f5Fixture 14 41 2
private def uf2_41 : Nat → Bool := streamI 41 p u1_41 ud2_41 ut2_41 u2_41 colsGL
private theorem uc2_41_0 : rangeCheck 0 12 uf2_41 = true := by decide +kernel
private theorem uc2_41_1 : rangeCheck 12 12 uf2_41 = true := by decide +kernel
private theorem uc2_41_2 : rangeCheck 24 12 uf2_41 = true := by decide +kernel
private theorem uc2_41_3 : rangeCheck 36 6 uf2_41 = true := by decide +kernel
private theorem uc2_41_m_24 : rangeCheck 0 24 uf2_41 = true := concatenate 0 12 12 uc2_41_0 uc2_41_1
private theorem uc2_41_m_36 : rangeCheck 0 36 uf2_41 = true := concatenate 0 24 12 uc2_41_m_24 uc2_41_2
private theorem uc2_41_m_42 : rangeCheck 0 42 uf2_41 = true := concatenate 0 36 6 uc2_41_m_36 uc2_41_3
private theorem uh2_41 : StepInput 41 p u1_41 ud2_41 ut2_41 u2_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_41_m_42 (by omega) (by omega)
private def ud3_41 : Vec := f5Fixture 15 41 3
private def ut3_41 : Vec := f5Fixture 16 41 3
private def u3_41 : Vec := f5Fixture 14 41 3
private def uf3_41 : Nat → Bool := streamI 41 p u2_41 ud3_41 ut3_41 u3_41 colsGL
private theorem uc3_41_0 : rangeCheck 0 12 uf3_41 = true := by decide +kernel
private theorem uc3_41_1 : rangeCheck 12 12 uf3_41 = true := by decide +kernel
private theorem uc3_41_2 : rangeCheck 24 12 uf3_41 = true := by decide +kernel
private theorem uc3_41_3 : rangeCheck 36 6 uf3_41 = true := by decide +kernel
private theorem uc3_41_m_24 : rangeCheck 0 24 uf3_41 = true := concatenate 0 12 12 uc3_41_0 uc3_41_1
private theorem uc3_41_m_36 : rangeCheck 0 36 uf3_41 = true := concatenate 0 24 12 uc3_41_m_24 uc3_41_2
private theorem uc3_41_m_42 : rangeCheck 0 42 uf3_41 = true := concatenate 0 36 6 uc3_41_m_36 uc3_41_3
private theorem uh3_41 : StepInput 41 p u2_41 ud3_41 ut3_41 u3_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_41_m_42 (by omega) (by omega)
private def ud4_41 : Vec := f5Fixture 15 41 4
private def ut4_41 : Vec := f5Fixture 16 41 4
private def u4_41 : Vec := f5Fixture 14 41 4
private def uf4_41 : Nat → Bool := streamI 41 p u3_41 ud4_41 ut4_41 u4_41 colsGL
private theorem uc4_41_0 : rangeCheck 0 12 uf4_41 = true := by decide +kernel
private theorem uc4_41_1 : rangeCheck 12 12 uf4_41 = true := by decide +kernel
private theorem uc4_41_2 : rangeCheck 24 12 uf4_41 = true := by decide +kernel
private theorem uc4_41_3 : rangeCheck 36 6 uf4_41 = true := by decide +kernel
private theorem uc4_41_m_24 : rangeCheck 0 24 uf4_41 = true := concatenate 0 12 12 uc4_41_0 uc4_41_1
private theorem uc4_41_m_36 : rangeCheck 0 36 uf4_41 = true := concatenate 0 24 12 uc4_41_m_24 uc4_41_2
private theorem uc4_41_m_42 : rangeCheck 0 42 uf4_41 = true := concatenate 0 36 6 uc4_41_m_36 uc4_41_3
private theorem uh4_41 : StepInput 41 p u3_41 ud4_41 ut4_41 u4_41 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_41_m_42 (by omega) (by omega)
private def ud5_41 : Vec := f5Fixture 15 41 5
private def ut5_41 : Vec := f5Fixture 16 41 5
private def u5_41 : Vec := f5Fixture 14 41 5
private def uf5_41 : Nat → Bool := streamI 41 p u4_41 ud5_41 ut5_41 u5_41 cols0
private theorem uc5_41_0 : rangeCheck 0 12 uf5_41 = true := by decide +kernel
private theorem uc5_41_1 : rangeCheck 12 12 uf5_41 = true := by decide +kernel
private theorem uc5_41_2 : rangeCheck 24 12 uf5_41 = true := by decide +kernel
private theorem uc5_41_3 : rangeCheck 36 6 uf5_41 = true := by decide +kernel
private theorem uc5_41_m_24 : rangeCheck 0 24 uf5_41 = true := concatenate 0 12 12 uc5_41_0 uc5_41_1
private theorem uc5_41_m_36 : rangeCheck 0 36 uf5_41 = true := concatenate 0 24 12 uc5_41_m_24 uc5_41_2
private theorem uc5_41_m_42 : rangeCheck 0 42 uf5_41 = true := concatenate 0 36 6 uc5_41_m_36 uc5_41_3
private theorem uh5_41 : StepInput 41 p u4_41 ud5_41 ut5_41 u5_41 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_41_m_42 (by omega) (by omega)
private def usums_41 : Vec := f5Fixture 17 41 0
private theorem urr_41_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_41 usums_41) = true := by decide +kernel
private theorem urr_41_1 : rangeCheck 24 18 (fun z => rootRowOK z a u5_41 usums_41) = true := by decide +kernel
private theorem urr_41_m_42 : rangeCheck 0 42 (fun z => rootRowOK z a u5_41 usums_41) = true := concatenate 0 24 18 urr_41_0 urr_41_1
private theorem uroot_41 : rootRaw 41 p a u5_41 = 342334344666952063627550007877228076101515313415958413 := by
  rw [root_rows 41 p a u5_41 usums_41 (fun z hz => checked_range urr_41_m_42 (by omega) (by omega))]; decide +kernel
theorem upper6_41 : f5InUpper6 41 = f5PredUp6 41 := by
  have ok := setup67.down (by decide : 41 ≤ 67)
  have hp : WeightsCorrect 41 (bins 16 41) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 41 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 41 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 41 u0_41 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_41_m_42 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 41 ≤ 113) _ _ p u0_41 ud1_41 ut1_41 u1_41 colsGL hp hkGL uh1_41,
      mat_step (by decide : 41 ≤ 113) _ _ p u1_41 ud2_41 ut2_41 u2_41 colsGL hp hkGL uh2_41,
      mat_step (by decide : 41 ≤ 113) _ _ p u2_41 ud3_41 ut3_41 u3_41 colsGL hp hkGL uh3_41,
      mat_step (by decide : 41 ≤ 113) _ _ p u3_41 ud4_41 ut4_41 u4_41 colsGL hp hkGL uh4_41,
      mat_step (by decide : 41 ≤ 113) _ _ p u4_41 ud5_41 ut5_41 u5_41 cols0 hp hk0 uh5_41]
  exact ((root_correct p a u5_41 ok.weights ok.initial).trans uroot_41).trans (by decide +kernel)
end Q41

section Q42
private def s0_42 : Vec := f5Fixture 10 42 0
private theorem st_42_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_42.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_42_1 : rangeCheck 24 19 (fun z => fastStartOK z (s0_42.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_42_m_43 : rangeCheck 0 43 (fun z => fastStartOK z (s0_42.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 19 st_42_0 st_42_1
private def d1_42 : Vec := f5Fixture 11 42 1
private def t1_42 : Vec := f5Fixture 12 42 1
private def s1_42 : Vec := f5Fixture 10 42 1
private def f1_42 : Nat → Bool := streamI 42 p s0_42 d1_42 t1_42 s1_42 colsGL
private theorem c1_42_0 : rangeCheck 0 12 f1_42 = true := by decide +kernel
private theorem c1_42_1 : rangeCheck 12 12 f1_42 = true := by decide +kernel
private theorem c1_42_2 : rangeCheck 24 12 f1_42 = true := by decide +kernel
private theorem c1_42_3 : rangeCheck 36 7 f1_42 = true := by decide +kernel
private theorem c1_42_m_24 : rangeCheck 0 24 f1_42 = true := concatenate 0 12 12 c1_42_0 c1_42_1
private theorem c1_42_m_36 : rangeCheck 0 36 f1_42 = true := concatenate 0 24 12 c1_42_m_24 c1_42_2
private theorem c1_42_m_43 : rangeCheck 0 43 f1_42 = true := concatenate 0 36 7 c1_42_m_36 c1_42_3
private theorem h1_42 : StepInput 42 p s0_42 d1_42 t1_42 s1_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_42_m_43 (by omega) (by omega)
private def d2_42 : Vec := f5Fixture 11 42 2
private def t2_42 : Vec := f5Fixture 12 42 2
private def s2_42 : Vec := f5Fixture 10 42 2
private def f2_42 : Nat → Bool := streamI 42 p s1_42 d2_42 t2_42 s2_42 colsGL
private theorem c2_42_0 : rangeCheck 0 12 f2_42 = true := by decide +kernel
private theorem c2_42_1 : rangeCheck 12 12 f2_42 = true := by decide +kernel
private theorem c2_42_2 : rangeCheck 24 12 f2_42 = true := by decide +kernel
private theorem c2_42_3 : rangeCheck 36 7 f2_42 = true := by decide +kernel
private theorem c2_42_m_24 : rangeCheck 0 24 f2_42 = true := concatenate 0 12 12 c2_42_0 c2_42_1
private theorem c2_42_m_36 : rangeCheck 0 36 f2_42 = true := concatenate 0 24 12 c2_42_m_24 c2_42_2
private theorem c2_42_m_43 : rangeCheck 0 43 f2_42 = true := concatenate 0 36 7 c2_42_m_36 c2_42_3
private theorem h2_42 : StepInput 42 p s1_42 d2_42 t2_42 s2_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_42_m_43 (by omega) (by omega)
private def d3_42 : Vec := f5Fixture 11 42 3
private def t3_42 : Vec := f5Fixture 12 42 3
private def s3_42 : Vec := f5Fixture 10 42 3
private def f3_42 : Nat → Bool := streamI 42 p s2_42 d3_42 t3_42 s3_42 colsGL
private theorem c3_42_0 : rangeCheck 0 12 f3_42 = true := by decide +kernel
private theorem c3_42_1 : rangeCheck 12 12 f3_42 = true := by decide +kernel
private theorem c3_42_2 : rangeCheck 24 12 f3_42 = true := by decide +kernel
private theorem c3_42_3 : rangeCheck 36 7 f3_42 = true := by decide +kernel
private theorem c3_42_m_24 : rangeCheck 0 24 f3_42 = true := concatenate 0 12 12 c3_42_0 c3_42_1
private theorem c3_42_m_36 : rangeCheck 0 36 f3_42 = true := concatenate 0 24 12 c3_42_m_24 c3_42_2
private theorem c3_42_m_43 : rangeCheck 0 43 f3_42 = true := concatenate 0 36 7 c3_42_m_36 c3_42_3
private theorem h3_42 : StepInput 42 p s2_42 d3_42 t3_42 s3_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_42_m_43 (by omega) (by omega)
private def d4_42 : Vec := f5Fixture 11 42 4
private def t4_42 : Vec := f5Fixture 12 42 4
private def s4_42 : Vec := f5Fixture 10 42 4
private def f4_42 : Nat → Bool := streamI 42 p s3_42 d4_42 t4_42 s4_42 colsGL
private theorem c4_42_0 : rangeCheck 0 12 f4_42 = true := by decide +kernel
private theorem c4_42_1 : rangeCheck 12 12 f4_42 = true := by decide +kernel
private theorem c4_42_2 : rangeCheck 24 12 f4_42 = true := by decide +kernel
private theorem c4_42_3 : rangeCheck 36 7 f4_42 = true := by decide +kernel
private theorem c4_42_m_24 : rangeCheck 0 24 f4_42 = true := concatenate 0 12 12 c4_42_0 c4_42_1
private theorem c4_42_m_36 : rangeCheck 0 36 f4_42 = true := concatenate 0 24 12 c4_42_m_24 c4_42_2
private theorem c4_42_m_43 : rangeCheck 0 43 f4_42 = true := concatenate 0 36 7 c4_42_m_36 c4_42_3
private theorem h4_42 : StepInput 42 p s3_42 d4_42 t4_42 s4_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_42_m_43 (by omega) (by omega)
private def d5_42 : Vec := f5Fixture 11 42 5
private def t5_42 : Vec := f5Fixture 12 42 5
private def s5_42 : Vec := f5Fixture 10 42 5
private def f5_42 : Nat → Bool := streamI 42 p s4_42 d5_42 t5_42 s5_42 colsGL
private theorem c5_42_0 : rangeCheck 0 12 f5_42 = true := by decide +kernel
private theorem c5_42_1 : rangeCheck 12 12 f5_42 = true := by decide +kernel
private theorem c5_42_2 : rangeCheck 24 12 f5_42 = true := by decide +kernel
private theorem c5_42_3 : rangeCheck 36 7 f5_42 = true := by decide +kernel
private theorem c5_42_m_24 : rangeCheck 0 24 f5_42 = true := concatenate 0 12 12 c5_42_0 c5_42_1
private theorem c5_42_m_36 : rangeCheck 0 36 f5_42 = true := concatenate 0 24 12 c5_42_m_24 c5_42_2
private theorem c5_42_m_43 : rangeCheck 0 43 f5_42 = true := concatenate 0 36 7 c5_42_m_36 c5_42_3
private theorem h5_42 : StepInput 42 p s4_42 d5_42 t5_42 s5_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_42_m_43 (by omega) (by omega)
private def d6_42 : Vec := f5Fixture 11 42 6
private def t6_42 : Vec := f5Fixture 12 42 6
private def s6_42 : Vec := f5Fixture 10 42 6
private def f6_42 : Nat → Bool := streamI 42 p s5_42 d6_42 t6_42 s6_42 colsG
private theorem c6_42_0 : rangeCheck 0 12 f6_42 = true := by decide +kernel
private theorem c6_42_1 : rangeCheck 12 12 f6_42 = true := by decide +kernel
private theorem c6_42_2 : rangeCheck 24 12 f6_42 = true := by decide +kernel
private theorem c6_42_3 : rangeCheck 36 7 f6_42 = true := by decide +kernel
private theorem c6_42_m_24 : rangeCheck 0 24 f6_42 = true := concatenate 0 12 12 c6_42_0 c6_42_1
private theorem c6_42_m_36 : rangeCheck 0 36 f6_42 = true := concatenate 0 24 12 c6_42_m_24 c6_42_2
private theorem c6_42_m_43 : rangeCheck 0 43 f6_42 = true := concatenate 0 36 7 c6_42_m_36 c6_42_3
private theorem h6_42 : StepInput 42 p s5_42 d6_42 t6_42 s6_42 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_42_m_43 (by omega) (by omega)
private def d7_42 : Vec := f5Fixture 11 42 7
private def t7_42 : Vec := f5Fixture 12 42 7
private def s7_42 : Vec := f5Fixture 10 42 7
private def f7_42 : Nat → Bool := streamI 42 p s6_42 d7_42 t7_42 s7_42 colsGL
private theorem c7_42_0 : rangeCheck 0 12 f7_42 = true := by decide +kernel
private theorem c7_42_1 : rangeCheck 12 12 f7_42 = true := by decide +kernel
private theorem c7_42_2 : rangeCheck 24 12 f7_42 = true := by decide +kernel
private theorem c7_42_3 : rangeCheck 36 7 f7_42 = true := by decide +kernel
private theorem c7_42_m_24 : rangeCheck 0 24 f7_42 = true := concatenate 0 12 12 c7_42_0 c7_42_1
private theorem c7_42_m_36 : rangeCheck 0 36 f7_42 = true := concatenate 0 24 12 c7_42_m_24 c7_42_2
private theorem c7_42_m_43 : rangeCheck 0 43 f7_42 = true := concatenate 0 36 7 c7_42_m_36 c7_42_3
private theorem h7_42 : StepInput 42 p s6_42 d7_42 t7_42 s7_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_42_m_43 (by omega) (by omega)
private def d8_42 : Vec := f5Fixture 11 42 8
private def t8_42 : Vec := f5Fixture 12 42 8
private def s8_42 : Vec := f5Fixture 10 42 8
private def f8_42 : Nat → Bool := streamI 42 p s7_42 d8_42 t8_42 s8_42 colsGL
private theorem c8_42_0 : rangeCheck 0 12 f8_42 = true := by decide +kernel
private theorem c8_42_1 : rangeCheck 12 12 f8_42 = true := by decide +kernel
private theorem c8_42_2 : rangeCheck 24 12 f8_42 = true := by decide +kernel
private theorem c8_42_3 : rangeCheck 36 7 f8_42 = true := by decide +kernel
private theorem c8_42_m_24 : rangeCheck 0 24 f8_42 = true := concatenate 0 12 12 c8_42_0 c8_42_1
private theorem c8_42_m_36 : rangeCheck 0 36 f8_42 = true := concatenate 0 24 12 c8_42_m_24 c8_42_2
private theorem c8_42_m_43 : rangeCheck 0 43 f8_42 = true := concatenate 0 36 7 c8_42_m_36 c8_42_3
private theorem h8_42 : StepInput 42 p s7_42 d8_42 t8_42 s8_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_42_m_43 (by omega) (by omega)
private def d9_42 : Vec := f5Fixture 11 42 9
private def t9_42 : Vec := f5Fixture 12 42 9
private def s9_42 : Vec := f5Fixture 10 42 9
private def f9_42 : Nat → Bool := streamI 42 p s8_42 d9_42 t9_42 s9_42 colsGL
private theorem c9_42_0 : rangeCheck 0 12 f9_42 = true := by decide +kernel
private theorem c9_42_1 : rangeCheck 12 12 f9_42 = true := by decide +kernel
private theorem c9_42_2 : rangeCheck 24 12 f9_42 = true := by decide +kernel
private theorem c9_42_3 : rangeCheck 36 7 f9_42 = true := by decide +kernel
private theorem c9_42_m_24 : rangeCheck 0 24 f9_42 = true := concatenate 0 12 12 c9_42_0 c9_42_1
private theorem c9_42_m_36 : rangeCheck 0 36 f9_42 = true := concatenate 0 24 12 c9_42_m_24 c9_42_2
private theorem c9_42_m_43 : rangeCheck 0 43 f9_42 = true := concatenate 0 36 7 c9_42_m_36 c9_42_3
private theorem h9_42 : StepInput 42 p s8_42 d9_42 t9_42 s9_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_42_m_43 (by omega) (by omega)
private def d10_42 : Vec := f5Fixture 11 42 10
private def t10_42 : Vec := f5Fixture 12 42 10
private def s10_42 : Vec := f5Fixture 10 42 10
private def f10_42 : Nat → Bool := streamI 42 p s9_42 d10_42 t10_42 s10_42 colsGL
private theorem c10_42_0 : rangeCheck 0 12 f10_42 = true := by decide +kernel
private theorem c10_42_1 : rangeCheck 12 12 f10_42 = true := by decide +kernel
private theorem c10_42_2 : rangeCheck 24 12 f10_42 = true := by decide +kernel
private theorem c10_42_3 : rangeCheck 36 7 f10_42 = true := by decide +kernel
private theorem c10_42_m_24 : rangeCheck 0 24 f10_42 = true := concatenate 0 12 12 c10_42_0 c10_42_1
private theorem c10_42_m_36 : rangeCheck 0 36 f10_42 = true := concatenate 0 24 12 c10_42_m_24 c10_42_2
private theorem c10_42_m_43 : rangeCheck 0 43 f10_42 = true := concatenate 0 36 7 c10_42_m_36 c10_42_3
private theorem h10_42 : StepInput 42 p s9_42 d10_42 t10_42 s10_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_42_m_43 (by omega) (by omega)
private def d11_42 : Vec := f5Fixture 11 42 11
private def t11_42 : Vec := f5Fixture 12 42 11
private def s11_42 : Vec := f5Fixture 10 42 11
private def f11_42 : Nat → Bool := streamI 42 p s10_42 d11_42 t11_42 s11_42 cols0
private theorem c11_42_0 : rangeCheck 0 12 f11_42 = true := by decide +kernel
private theorem c11_42_1 : rangeCheck 12 12 f11_42 = true := by decide +kernel
private theorem c11_42_2 : rangeCheck 24 12 f11_42 = true := by decide +kernel
private theorem c11_42_3 : rangeCheck 36 7 f11_42 = true := by decide +kernel
private theorem c11_42_m_24 : rangeCheck 0 24 f11_42 = true := concatenate 0 12 12 c11_42_0 c11_42_1
private theorem c11_42_m_36 : rangeCheck 0 36 f11_42 = true := concatenate 0 24 12 c11_42_m_24 c11_42_2
private theorem c11_42_m_43 : rangeCheck 0 43 f11_42 = true := concatenate 0 36 7 c11_42_m_36 c11_42_3
private theorem h11_42 : StepInput 42 p s10_42 d11_42 t11_42 s11_42 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_42_m_43 (by omega) (by omega)
private def sums_42 : Vec := f5Fixture 13 42 0
private theorem rr_42_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_42 sums_42) = true := by decide +kernel
private theorem rr_42_1 : rangeCheck 24 19 (fun z => rootRowOK z a s11_42 sums_42) = true := by decide +kernel
private theorem rr_42_m_43 : rangeCheck 0 43 (fun z => rootRowOK z a s11_42 sums_42) = true := concatenate 0 24 19 rr_42_0 rr_42_1
private theorem root_42 : rootRaw 42 p a s11_42 = 10565181571111190836153650636349857870987 := by
  rw [root_rows 42 p a s11_42 sums_42 (fun z hz => checked_range rr_42_m_43 (by omega) (by omega))]; decide +kernel
private theorem rm_42_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_42.getD z 0)) = true := by decide +kernel
private theorem rm_42_1 : rangeCheck 24 19 (fun z => rowMaxOK z (s5_42.getD z 0)) = true := by decide +kernel
private theorem rm_42_m_43 : rangeCheck 0 43 (fun z => rowMaxOK z (s5_42.getD z 0)) = true := concatenate 0 24 19 rm_42_0 rm_42_1
private theorem lo6val_42 : lower6Raw 42 p s5_42 = f5PredLo6 42 := by decide +kernel
private theorem state5_42 : f5State5 42 = matrix 42 s5_42 := by
  have ok := setup67.down (by decide : 42 ≤ 67)
  have hp : WeightsCorrect 42 (bins 16 42) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 42 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 42 s0_42 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_42_m_43 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 42 ≤ 113) _ _ p s0_42 d1_42 t1_42 s1_42 colsGL hp hkGL h1_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s1_42 d2_42 t2_42 s2_42 colsGL hp hkGL h2_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s2_42 d3_42 t3_42 s3_42 colsGL hp hkGL h3_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s3_42 d4_42 t4_42 s4_42 colsGL hp hkGL h4_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s4_42 d5_42 t5_42 s5_42 colsGL hp hkGL h5_42]
theorem lower6_42 (pick : Nat → Nat) (hpick : ∀ z ≤ 42, pick z ≤ z) :
    round (sum (42 + 1) fun z => read (bins 16 42) 42 z * read (f5State5 42) z (pick z)) ≤ f5PredLo6 42 := by
  have ok := setup67.down (by decide : 42 ≤ 67)
  rw [state5_42]
  exact (lower6_bound p s5_42 ok.weights (fun z hz => checked_range rm_42_m_43 (by omega) (by omega)) pick hpick).trans_eq lo6val_42
theorem replay_42 : f5Inside 42 = f5Predicted 42 := by
  have ok := setup67.down (by decide : 42 ≤ 67)
  have hp : WeightsCorrect 42 (bins 16 42) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 42 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 42 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 42 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_42]
  rw [mat_step (by decide : 42 ≤ 113) _ _ p s5_42 d6_42 t6_42 s6_42 colsG hp hkG h6_42]; simp only [iterate]
  rw [mat_step (by decide : 42 ≤ 113) _ _ p s6_42 d7_42 t7_42 s7_42 colsGL hp hkGL h7_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s7_42 d8_42 t8_42 s8_42 colsGL hp hkGL h8_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s8_42 d9_42 t9_42 s9_42 colsGL hp hkGL h9_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s9_42 d10_42 t10_42 s10_42 colsGL hp hkGL h10_42,
      mat_step (by decide : 42 ≤ 113) _ _ p s10_42 d11_42 t11_42 s11_42 cols0 hp hk0 h11_42]
  exact ((root_correct p a s11_42 ok.weights ok.initial).trans root_42).trans (by decide +kernel)
private def u0_42 : Vec := f5Fixture 14 42 0
private theorem ust_42_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_42.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_42_1 : rangeCheck 24 19 (fun z => fastStartOK z (u0_42.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_42_m_43 : rangeCheck 0 43 (fun z => fastStartOK z (u0_42.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 19 ust_42_0 ust_42_1
private def ud1_42 : Vec := f5Fixture 15 42 1
private def ut1_42 : Vec := f5Fixture 16 42 1
private def u1_42 : Vec := f5Fixture 14 42 1
private def uf1_42 : Nat → Bool := streamI 42 p u0_42 ud1_42 ut1_42 u1_42 colsGL
private theorem uc1_42_0 : rangeCheck 0 12 uf1_42 = true := by decide +kernel
private theorem uc1_42_1 : rangeCheck 12 12 uf1_42 = true := by decide +kernel
private theorem uc1_42_2 : rangeCheck 24 12 uf1_42 = true := by decide +kernel
private theorem uc1_42_3 : rangeCheck 36 7 uf1_42 = true := by decide +kernel
private theorem uc1_42_m_24 : rangeCheck 0 24 uf1_42 = true := concatenate 0 12 12 uc1_42_0 uc1_42_1
private theorem uc1_42_m_36 : rangeCheck 0 36 uf1_42 = true := concatenate 0 24 12 uc1_42_m_24 uc1_42_2
private theorem uc1_42_m_43 : rangeCheck 0 43 uf1_42 = true := concatenate 0 36 7 uc1_42_m_36 uc1_42_3
private theorem uh1_42 : StepInput 42 p u0_42 ud1_42 ut1_42 u1_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_42_m_43 (by omega) (by omega)
private def ud2_42 : Vec := f5Fixture 15 42 2
private def ut2_42 : Vec := f5Fixture 16 42 2
private def u2_42 : Vec := f5Fixture 14 42 2
private def uf2_42 : Nat → Bool := streamI 42 p u1_42 ud2_42 ut2_42 u2_42 colsGL
private theorem uc2_42_0 : rangeCheck 0 12 uf2_42 = true := by decide +kernel
private theorem uc2_42_1 : rangeCheck 12 12 uf2_42 = true := by decide +kernel
private theorem uc2_42_2 : rangeCheck 24 12 uf2_42 = true := by decide +kernel
private theorem uc2_42_3 : rangeCheck 36 7 uf2_42 = true := by decide +kernel
private theorem uc2_42_m_24 : rangeCheck 0 24 uf2_42 = true := concatenate 0 12 12 uc2_42_0 uc2_42_1
private theorem uc2_42_m_36 : rangeCheck 0 36 uf2_42 = true := concatenate 0 24 12 uc2_42_m_24 uc2_42_2
private theorem uc2_42_m_43 : rangeCheck 0 43 uf2_42 = true := concatenate 0 36 7 uc2_42_m_36 uc2_42_3
private theorem uh2_42 : StepInput 42 p u1_42 ud2_42 ut2_42 u2_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_42_m_43 (by omega) (by omega)
private def ud3_42 : Vec := f5Fixture 15 42 3
private def ut3_42 : Vec := f5Fixture 16 42 3
private def u3_42 : Vec := f5Fixture 14 42 3
private def uf3_42 : Nat → Bool := streamI 42 p u2_42 ud3_42 ut3_42 u3_42 colsGL
private theorem uc3_42_0 : rangeCheck 0 12 uf3_42 = true := by decide +kernel
private theorem uc3_42_1 : rangeCheck 12 12 uf3_42 = true := by decide +kernel
private theorem uc3_42_2 : rangeCheck 24 12 uf3_42 = true := by decide +kernel
private theorem uc3_42_3 : rangeCheck 36 7 uf3_42 = true := by decide +kernel
private theorem uc3_42_m_24 : rangeCheck 0 24 uf3_42 = true := concatenate 0 12 12 uc3_42_0 uc3_42_1
private theorem uc3_42_m_36 : rangeCheck 0 36 uf3_42 = true := concatenate 0 24 12 uc3_42_m_24 uc3_42_2
private theorem uc3_42_m_43 : rangeCheck 0 43 uf3_42 = true := concatenate 0 36 7 uc3_42_m_36 uc3_42_3
private theorem uh3_42 : StepInput 42 p u2_42 ud3_42 ut3_42 u3_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_42_m_43 (by omega) (by omega)
private def ud4_42 : Vec := f5Fixture 15 42 4
private def ut4_42 : Vec := f5Fixture 16 42 4
private def u4_42 : Vec := f5Fixture 14 42 4
private def uf4_42 : Nat → Bool := streamI 42 p u3_42 ud4_42 ut4_42 u4_42 colsGL
private theorem uc4_42_0 : rangeCheck 0 12 uf4_42 = true := by decide +kernel
private theorem uc4_42_1 : rangeCheck 12 12 uf4_42 = true := by decide +kernel
private theorem uc4_42_2 : rangeCheck 24 12 uf4_42 = true := by decide +kernel
private theorem uc4_42_3 : rangeCheck 36 7 uf4_42 = true := by decide +kernel
private theorem uc4_42_m_24 : rangeCheck 0 24 uf4_42 = true := concatenate 0 12 12 uc4_42_0 uc4_42_1
private theorem uc4_42_m_36 : rangeCheck 0 36 uf4_42 = true := concatenate 0 24 12 uc4_42_m_24 uc4_42_2
private theorem uc4_42_m_43 : rangeCheck 0 43 uf4_42 = true := concatenate 0 36 7 uc4_42_m_36 uc4_42_3
private theorem uh4_42 : StepInput 42 p u3_42 ud4_42 ut4_42 u4_42 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_42_m_43 (by omega) (by omega)
private def ud5_42 : Vec := f5Fixture 15 42 5
private def ut5_42 : Vec := f5Fixture 16 42 5
private def u5_42 : Vec := f5Fixture 14 42 5
private def uf5_42 : Nat → Bool := streamI 42 p u4_42 ud5_42 ut5_42 u5_42 cols0
private theorem uc5_42_0 : rangeCheck 0 12 uf5_42 = true := by decide +kernel
private theorem uc5_42_1 : rangeCheck 12 12 uf5_42 = true := by decide +kernel
private theorem uc5_42_2 : rangeCheck 24 12 uf5_42 = true := by decide +kernel
private theorem uc5_42_3 : rangeCheck 36 7 uf5_42 = true := by decide +kernel
private theorem uc5_42_m_24 : rangeCheck 0 24 uf5_42 = true := concatenate 0 12 12 uc5_42_0 uc5_42_1
private theorem uc5_42_m_36 : rangeCheck 0 36 uf5_42 = true := concatenate 0 24 12 uc5_42_m_24 uc5_42_2
private theorem uc5_42_m_43 : rangeCheck 0 43 uf5_42 = true := concatenate 0 36 7 uc5_42_m_36 uc5_42_3
private theorem uh5_42 : StepInput 42 p u4_42 ud5_42 ut5_42 u5_42 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_42_m_43 (by omega) (by omega)
private def usums_42 : Vec := f5Fixture 17 42 0
private theorem urr_42_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_42 usums_42) = true := by decide +kernel
private theorem urr_42_1 : rangeCheck 24 19 (fun z => rootRowOK z a u5_42 usums_42) = true := by decide +kernel
private theorem urr_42_m_43 : rangeCheck 0 43 (fun z => rootRowOK z a u5_42 usums_42) = true := concatenate 0 24 19 urr_42_0 urr_42_1
private theorem uroot_42 : rootRaw 42 p a u5_42 = 413766131151595424456929324028478949402160452707435744 := by
  rw [root_rows 42 p a u5_42 usums_42 (fun z hz => checked_range urr_42_m_43 (by omega) (by omega))]; decide +kernel
theorem upper6_42 : f5InUpper6 42 = f5PredUp6 42 := by
  have ok := setup67.down (by decide : 42 ≤ 67)
  have hp : WeightsCorrect 42 (bins 16 42) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 42 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 42 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 42 u0_42 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_42_m_43 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 42 ≤ 113) _ _ p u0_42 ud1_42 ut1_42 u1_42 colsGL hp hkGL uh1_42,
      mat_step (by decide : 42 ≤ 113) _ _ p u1_42 ud2_42 ut2_42 u2_42 colsGL hp hkGL uh2_42,
      mat_step (by decide : 42 ≤ 113) _ _ p u2_42 ud3_42 ut3_42 u3_42 colsGL hp hkGL uh3_42,
      mat_step (by decide : 42 ≤ 113) _ _ p u3_42 ud4_42 ut4_42 u4_42 colsGL hp hkGL uh4_42,
      mat_step (by decide : 42 ≤ 113) _ _ p u4_42 ud5_42 ut5_42 u5_42 cols0 hp hk0 uh5_42]
  exact ((root_correct p a u5_42 ok.weights ok.initial).trans uroot_42).trans (by decide +kernel)
end Q42

section Q43
private def s0_43 : Vec := f5Fixture 10 43 0
private theorem st_43_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_43.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_43_1 : rangeCheck 24 20 (fun z => fastStartOK z (s0_43.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_43_m_44 : rangeCheck 0 44 (fun z => fastStartOK z (s0_43.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 20 st_43_0 st_43_1
private def d1_43 : Vec := f5Fixture 11 43 1
private def t1_43 : Vec := f5Fixture 12 43 1
private def s1_43 : Vec := f5Fixture 10 43 1
private def f1_43 : Nat → Bool := streamI 43 p s0_43 d1_43 t1_43 s1_43 colsGL
private theorem c1_43_0 : rangeCheck 0 12 f1_43 = true := by decide +kernel
private theorem c1_43_1 : rangeCheck 12 12 f1_43 = true := by decide +kernel
private theorem c1_43_2 : rangeCheck 24 12 f1_43 = true := by decide +kernel
private theorem c1_43_3 : rangeCheck 36 8 f1_43 = true := by decide +kernel
private theorem c1_43_m_24 : rangeCheck 0 24 f1_43 = true := concatenate 0 12 12 c1_43_0 c1_43_1
private theorem c1_43_m_36 : rangeCheck 0 36 f1_43 = true := concatenate 0 24 12 c1_43_m_24 c1_43_2
private theorem c1_43_m_44 : rangeCheck 0 44 f1_43 = true := concatenate 0 36 8 c1_43_m_36 c1_43_3
private theorem h1_43 : StepInput 43 p s0_43 d1_43 t1_43 s1_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_43_m_44 (by omega) (by omega)
private def d2_43 : Vec := f5Fixture 11 43 2
private def t2_43 : Vec := f5Fixture 12 43 2
private def s2_43 : Vec := f5Fixture 10 43 2
private def f2_43 : Nat → Bool := streamI 43 p s1_43 d2_43 t2_43 s2_43 colsGL
private theorem c2_43_0 : rangeCheck 0 12 f2_43 = true := by decide +kernel
private theorem c2_43_1 : rangeCheck 12 12 f2_43 = true := by decide +kernel
private theorem c2_43_2 : rangeCheck 24 12 f2_43 = true := by decide +kernel
private theorem c2_43_3 : rangeCheck 36 8 f2_43 = true := by decide +kernel
private theorem c2_43_m_24 : rangeCheck 0 24 f2_43 = true := concatenate 0 12 12 c2_43_0 c2_43_1
private theorem c2_43_m_36 : rangeCheck 0 36 f2_43 = true := concatenate 0 24 12 c2_43_m_24 c2_43_2
private theorem c2_43_m_44 : rangeCheck 0 44 f2_43 = true := concatenate 0 36 8 c2_43_m_36 c2_43_3
private theorem h2_43 : StepInput 43 p s1_43 d2_43 t2_43 s2_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_43_m_44 (by omega) (by omega)
private def d3_43 : Vec := f5Fixture 11 43 3
private def t3_43 : Vec := f5Fixture 12 43 3
private def s3_43 : Vec := f5Fixture 10 43 3
private def f3_43 : Nat → Bool := streamI 43 p s2_43 d3_43 t3_43 s3_43 colsGL
private theorem c3_43_0 : rangeCheck 0 12 f3_43 = true := by decide +kernel
private theorem c3_43_1 : rangeCheck 12 12 f3_43 = true := by decide +kernel
private theorem c3_43_2 : rangeCheck 24 12 f3_43 = true := by decide +kernel
private theorem c3_43_3 : rangeCheck 36 8 f3_43 = true := by decide +kernel
private theorem c3_43_m_24 : rangeCheck 0 24 f3_43 = true := concatenate 0 12 12 c3_43_0 c3_43_1
private theorem c3_43_m_36 : rangeCheck 0 36 f3_43 = true := concatenate 0 24 12 c3_43_m_24 c3_43_2
private theorem c3_43_m_44 : rangeCheck 0 44 f3_43 = true := concatenate 0 36 8 c3_43_m_36 c3_43_3
private theorem h3_43 : StepInput 43 p s2_43 d3_43 t3_43 s3_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_43_m_44 (by omega) (by omega)
private def d4_43 : Vec := f5Fixture 11 43 4
private def t4_43 : Vec := f5Fixture 12 43 4
private def s4_43 : Vec := f5Fixture 10 43 4
private def f4_43 : Nat → Bool := streamI 43 p s3_43 d4_43 t4_43 s4_43 colsGL
private theorem c4_43_0 : rangeCheck 0 12 f4_43 = true := by decide +kernel
private theorem c4_43_1 : rangeCheck 12 12 f4_43 = true := by decide +kernel
private theorem c4_43_2 : rangeCheck 24 12 f4_43 = true := by decide +kernel
private theorem c4_43_3 : rangeCheck 36 8 f4_43 = true := by decide +kernel
private theorem c4_43_m_24 : rangeCheck 0 24 f4_43 = true := concatenate 0 12 12 c4_43_0 c4_43_1
private theorem c4_43_m_36 : rangeCheck 0 36 f4_43 = true := concatenate 0 24 12 c4_43_m_24 c4_43_2
private theorem c4_43_m_44 : rangeCheck 0 44 f4_43 = true := concatenate 0 36 8 c4_43_m_36 c4_43_3
private theorem h4_43 : StepInput 43 p s3_43 d4_43 t4_43 s4_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_43_m_44 (by omega) (by omega)
private def d5_43 : Vec := f5Fixture 11 43 5
private def t5_43 : Vec := f5Fixture 12 43 5
private def s5_43 : Vec := f5Fixture 10 43 5
private def f5_43 : Nat → Bool := streamI 43 p s4_43 d5_43 t5_43 s5_43 colsGL
private theorem c5_43_0 : rangeCheck 0 12 f5_43 = true := by decide +kernel
private theorem c5_43_1 : rangeCheck 12 12 f5_43 = true := by decide +kernel
private theorem c5_43_2 : rangeCheck 24 12 f5_43 = true := by decide +kernel
private theorem c5_43_3 : rangeCheck 36 8 f5_43 = true := by decide +kernel
private theorem c5_43_m_24 : rangeCheck 0 24 f5_43 = true := concatenate 0 12 12 c5_43_0 c5_43_1
private theorem c5_43_m_36 : rangeCheck 0 36 f5_43 = true := concatenate 0 24 12 c5_43_m_24 c5_43_2
private theorem c5_43_m_44 : rangeCheck 0 44 f5_43 = true := concatenate 0 36 8 c5_43_m_36 c5_43_3
private theorem h5_43 : StepInput 43 p s4_43 d5_43 t5_43 s5_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_43_m_44 (by omega) (by omega)
private def d6_43 : Vec := f5Fixture 11 43 6
private def t6_43 : Vec := f5Fixture 12 43 6
private def s6_43 : Vec := f5Fixture 10 43 6
private def f6_43 : Nat → Bool := streamI 43 p s5_43 d6_43 t6_43 s6_43 colsG
private theorem c6_43_0 : rangeCheck 0 12 f6_43 = true := by decide +kernel
private theorem c6_43_1 : rangeCheck 12 12 f6_43 = true := by decide +kernel
private theorem c6_43_2 : rangeCheck 24 12 f6_43 = true := by decide +kernel
private theorem c6_43_3 : rangeCheck 36 8 f6_43 = true := by decide +kernel
private theorem c6_43_m_24 : rangeCheck 0 24 f6_43 = true := concatenate 0 12 12 c6_43_0 c6_43_1
private theorem c6_43_m_36 : rangeCheck 0 36 f6_43 = true := concatenate 0 24 12 c6_43_m_24 c6_43_2
private theorem c6_43_m_44 : rangeCheck 0 44 f6_43 = true := concatenate 0 36 8 c6_43_m_36 c6_43_3
private theorem h6_43 : StepInput 43 p s5_43 d6_43 t6_43 s6_43 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_43_m_44 (by omega) (by omega)
private def d7_43 : Vec := f5Fixture 11 43 7
private def t7_43 : Vec := f5Fixture 12 43 7
private def s7_43 : Vec := f5Fixture 10 43 7
private def f7_43 : Nat → Bool := streamI 43 p s6_43 d7_43 t7_43 s7_43 colsGL
private theorem c7_43_0 : rangeCheck 0 12 f7_43 = true := by decide +kernel
private theorem c7_43_1 : rangeCheck 12 12 f7_43 = true := by decide +kernel
private theorem c7_43_2 : rangeCheck 24 12 f7_43 = true := by decide +kernel
private theorem c7_43_3 : rangeCheck 36 8 f7_43 = true := by decide +kernel
private theorem c7_43_m_24 : rangeCheck 0 24 f7_43 = true := concatenate 0 12 12 c7_43_0 c7_43_1
private theorem c7_43_m_36 : rangeCheck 0 36 f7_43 = true := concatenate 0 24 12 c7_43_m_24 c7_43_2
private theorem c7_43_m_44 : rangeCheck 0 44 f7_43 = true := concatenate 0 36 8 c7_43_m_36 c7_43_3
private theorem h7_43 : StepInput 43 p s6_43 d7_43 t7_43 s7_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_43_m_44 (by omega) (by omega)
private def d8_43 : Vec := f5Fixture 11 43 8
private def t8_43 : Vec := f5Fixture 12 43 8
private def s8_43 : Vec := f5Fixture 10 43 8
private def f8_43 : Nat → Bool := streamI 43 p s7_43 d8_43 t8_43 s8_43 colsGL
private theorem c8_43_0 : rangeCheck 0 12 f8_43 = true := by decide +kernel
private theorem c8_43_1 : rangeCheck 12 12 f8_43 = true := by decide +kernel
private theorem c8_43_2 : rangeCheck 24 12 f8_43 = true := by decide +kernel
private theorem c8_43_3 : rangeCheck 36 8 f8_43 = true := by decide +kernel
private theorem c8_43_m_24 : rangeCheck 0 24 f8_43 = true := concatenate 0 12 12 c8_43_0 c8_43_1
private theorem c8_43_m_36 : rangeCheck 0 36 f8_43 = true := concatenate 0 24 12 c8_43_m_24 c8_43_2
private theorem c8_43_m_44 : rangeCheck 0 44 f8_43 = true := concatenate 0 36 8 c8_43_m_36 c8_43_3
private theorem h8_43 : StepInput 43 p s7_43 d8_43 t8_43 s8_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_43_m_44 (by omega) (by omega)
private def d9_43 : Vec := f5Fixture 11 43 9
private def t9_43 : Vec := f5Fixture 12 43 9
private def s9_43 : Vec := f5Fixture 10 43 9
private def f9_43 : Nat → Bool := streamI 43 p s8_43 d9_43 t9_43 s9_43 colsGL
private theorem c9_43_0 : rangeCheck 0 12 f9_43 = true := by decide +kernel
private theorem c9_43_1 : rangeCheck 12 12 f9_43 = true := by decide +kernel
private theorem c9_43_2 : rangeCheck 24 12 f9_43 = true := by decide +kernel
private theorem c9_43_3 : rangeCheck 36 8 f9_43 = true := by decide +kernel
private theorem c9_43_m_24 : rangeCheck 0 24 f9_43 = true := concatenate 0 12 12 c9_43_0 c9_43_1
private theorem c9_43_m_36 : rangeCheck 0 36 f9_43 = true := concatenate 0 24 12 c9_43_m_24 c9_43_2
private theorem c9_43_m_44 : rangeCheck 0 44 f9_43 = true := concatenate 0 36 8 c9_43_m_36 c9_43_3
private theorem h9_43 : StepInput 43 p s8_43 d9_43 t9_43 s9_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_43_m_44 (by omega) (by omega)
private def d10_43 : Vec := f5Fixture 11 43 10
private def t10_43 : Vec := f5Fixture 12 43 10
private def s10_43 : Vec := f5Fixture 10 43 10
private def f10_43 : Nat → Bool := streamI 43 p s9_43 d10_43 t10_43 s10_43 colsGL
private theorem c10_43_0 : rangeCheck 0 12 f10_43 = true := by decide +kernel
private theorem c10_43_1 : rangeCheck 12 12 f10_43 = true := by decide +kernel
private theorem c10_43_2 : rangeCheck 24 12 f10_43 = true := by decide +kernel
private theorem c10_43_3 : rangeCheck 36 8 f10_43 = true := by decide +kernel
private theorem c10_43_m_24 : rangeCheck 0 24 f10_43 = true := concatenate 0 12 12 c10_43_0 c10_43_1
private theorem c10_43_m_36 : rangeCheck 0 36 f10_43 = true := concatenate 0 24 12 c10_43_m_24 c10_43_2
private theorem c10_43_m_44 : rangeCheck 0 44 f10_43 = true := concatenate 0 36 8 c10_43_m_36 c10_43_3
private theorem h10_43 : StepInput 43 p s9_43 d10_43 t10_43 s10_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_43_m_44 (by omega) (by omega)
private def d11_43 : Vec := f5Fixture 11 43 11
private def t11_43 : Vec := f5Fixture 12 43 11
private def s11_43 : Vec := f5Fixture 10 43 11
private def f11_43 : Nat → Bool := streamI 43 p s10_43 d11_43 t11_43 s11_43 cols0
private theorem c11_43_0 : rangeCheck 0 12 f11_43 = true := by decide +kernel
private theorem c11_43_1 : rangeCheck 12 12 f11_43 = true := by decide +kernel
private theorem c11_43_2 : rangeCheck 24 12 f11_43 = true := by decide +kernel
private theorem c11_43_3 : rangeCheck 36 8 f11_43 = true := by decide +kernel
private theorem c11_43_m_24 : rangeCheck 0 24 f11_43 = true := concatenate 0 12 12 c11_43_0 c11_43_1
private theorem c11_43_m_36 : rangeCheck 0 36 f11_43 = true := concatenate 0 24 12 c11_43_m_24 c11_43_2
private theorem c11_43_m_44 : rangeCheck 0 44 f11_43 = true := concatenate 0 36 8 c11_43_m_36 c11_43_3
private theorem h11_43 : StepInput 43 p s10_43 d11_43 t11_43 s11_43 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_43_m_44 (by omega) (by omega)
private def sums_43 : Vec := f5Fixture 13 43 0
private theorem rr_43_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_43 sums_43) = true := by decide +kernel
private theorem rr_43_1 : rangeCheck 24 20 (fun z => rootRowOK z a s11_43 sums_43) = true := by decide +kernel
private theorem rr_43_m_44 : rangeCheck 0 44 (fun z => rootRowOK z a s11_43 sums_43) = true := concatenate 0 24 20 rr_43_0 rr_43_1
private theorem root_43 : rootRaw 43 p a s11_43 = 15017147002537179650995453571176568905529 := by
  rw [root_rows 43 p a s11_43 sums_43 (fun z hz => checked_range rr_43_m_44 (by omega) (by omega))]; decide +kernel
private theorem rm_43_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_43.getD z 0)) = true := by decide +kernel
private theorem rm_43_1 : rangeCheck 24 20 (fun z => rowMaxOK z (s5_43.getD z 0)) = true := by decide +kernel
private theorem rm_43_m_44 : rangeCheck 0 44 (fun z => rowMaxOK z (s5_43.getD z 0)) = true := concatenate 0 24 20 rm_43_0 rm_43_1
private theorem lo6val_43 : lower6Raw 43 p s5_43 = f5PredLo6 43 := by decide +kernel
private theorem state5_43 : f5State5 43 = matrix 43 s5_43 := by
  have ok := setup67.down (by decide : 43 ≤ 67)
  have hp : WeightsCorrect 43 (bins 16 43) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 43 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 43 s0_43 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_43_m_44 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 43 ≤ 113) _ _ p s0_43 d1_43 t1_43 s1_43 colsGL hp hkGL h1_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s1_43 d2_43 t2_43 s2_43 colsGL hp hkGL h2_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s2_43 d3_43 t3_43 s3_43 colsGL hp hkGL h3_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s3_43 d4_43 t4_43 s4_43 colsGL hp hkGL h4_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s4_43 d5_43 t5_43 s5_43 colsGL hp hkGL h5_43]
theorem lower6_43 (pick : Nat → Nat) (hpick : ∀ z ≤ 43, pick z ≤ z) :
    round (sum (43 + 1) fun z => read (bins 16 43) 43 z * read (f5State5 43) z (pick z)) ≤ f5PredLo6 43 := by
  have ok := setup67.down (by decide : 43 ≤ 67)
  rw [state5_43]
  exact (lower6_bound p s5_43 ok.weights (fun z hz => checked_range rm_43_m_44 (by omega) (by omega)) pick hpick).trans_eq lo6val_43
theorem replay_43 : f5Inside 43 = f5Predicted 43 := by
  have ok := setup67.down (by decide : 43 ≤ 67)
  have hp : WeightsCorrect 43 (bins 16 43) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 43 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 43 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 43 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_43]
  rw [mat_step (by decide : 43 ≤ 113) _ _ p s5_43 d6_43 t6_43 s6_43 colsG hp hkG h6_43]; simp only [iterate]
  rw [mat_step (by decide : 43 ≤ 113) _ _ p s6_43 d7_43 t7_43 s7_43 colsGL hp hkGL h7_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s7_43 d8_43 t8_43 s8_43 colsGL hp hkGL h8_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s8_43 d9_43 t9_43 s9_43 colsGL hp hkGL h9_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s9_43 d10_43 t10_43 s10_43 colsGL hp hkGL h10_43,
      mat_step (by decide : 43 ≤ 113) _ _ p s10_43 d11_43 t11_43 s11_43 cols0 hp hk0 h11_43]
  exact ((root_correct p a s11_43 ok.weights ok.initial).trans root_43).trans (by decide +kernel)
private def u0_43 : Vec := f5Fixture 14 43 0
private theorem ust_43_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_43.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_43_1 : rangeCheck 24 20 (fun z => fastStartOK z (u0_43.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_43_m_44 : rangeCheck 0 44 (fun z => fastStartOK z (u0_43.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 20 ust_43_0 ust_43_1
private def ud1_43 : Vec := f5Fixture 15 43 1
private def ut1_43 : Vec := f5Fixture 16 43 1
private def u1_43 : Vec := f5Fixture 14 43 1
private def uf1_43 : Nat → Bool := streamI 43 p u0_43 ud1_43 ut1_43 u1_43 colsGL
private theorem uc1_43_0 : rangeCheck 0 12 uf1_43 = true := by decide +kernel
private theorem uc1_43_1 : rangeCheck 12 12 uf1_43 = true := by decide +kernel
private theorem uc1_43_2 : rangeCheck 24 12 uf1_43 = true := by decide +kernel
private theorem uc1_43_3 : rangeCheck 36 8 uf1_43 = true := by decide +kernel
private theorem uc1_43_m_24 : rangeCheck 0 24 uf1_43 = true := concatenate 0 12 12 uc1_43_0 uc1_43_1
private theorem uc1_43_m_36 : rangeCheck 0 36 uf1_43 = true := concatenate 0 24 12 uc1_43_m_24 uc1_43_2
private theorem uc1_43_m_44 : rangeCheck 0 44 uf1_43 = true := concatenate 0 36 8 uc1_43_m_36 uc1_43_3
private theorem uh1_43 : StepInput 43 p u0_43 ud1_43 ut1_43 u1_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_43_m_44 (by omega) (by omega)
private def ud2_43 : Vec := f5Fixture 15 43 2
private def ut2_43 : Vec := f5Fixture 16 43 2
private def u2_43 : Vec := f5Fixture 14 43 2
private def uf2_43 : Nat → Bool := streamI 43 p u1_43 ud2_43 ut2_43 u2_43 colsGL
private theorem uc2_43_0 : rangeCheck 0 12 uf2_43 = true := by decide +kernel
private theorem uc2_43_1 : rangeCheck 12 12 uf2_43 = true := by decide +kernel
private theorem uc2_43_2 : rangeCheck 24 12 uf2_43 = true := by decide +kernel
private theorem uc2_43_3 : rangeCheck 36 8 uf2_43 = true := by decide +kernel
private theorem uc2_43_m_24 : rangeCheck 0 24 uf2_43 = true := concatenate 0 12 12 uc2_43_0 uc2_43_1
private theorem uc2_43_m_36 : rangeCheck 0 36 uf2_43 = true := concatenate 0 24 12 uc2_43_m_24 uc2_43_2
private theorem uc2_43_m_44 : rangeCheck 0 44 uf2_43 = true := concatenate 0 36 8 uc2_43_m_36 uc2_43_3
private theorem uh2_43 : StepInput 43 p u1_43 ud2_43 ut2_43 u2_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_43_m_44 (by omega) (by omega)
private def ud3_43 : Vec := f5Fixture 15 43 3
private def ut3_43 : Vec := f5Fixture 16 43 3
private def u3_43 : Vec := f5Fixture 14 43 3
private def uf3_43 : Nat → Bool := streamI 43 p u2_43 ud3_43 ut3_43 u3_43 colsGL
private theorem uc3_43_0 : rangeCheck 0 12 uf3_43 = true := by decide +kernel
private theorem uc3_43_1 : rangeCheck 12 12 uf3_43 = true := by decide +kernel
private theorem uc3_43_2 : rangeCheck 24 12 uf3_43 = true := by decide +kernel
private theorem uc3_43_3 : rangeCheck 36 8 uf3_43 = true := by decide +kernel
private theorem uc3_43_m_24 : rangeCheck 0 24 uf3_43 = true := concatenate 0 12 12 uc3_43_0 uc3_43_1
private theorem uc3_43_m_36 : rangeCheck 0 36 uf3_43 = true := concatenate 0 24 12 uc3_43_m_24 uc3_43_2
private theorem uc3_43_m_44 : rangeCheck 0 44 uf3_43 = true := concatenate 0 36 8 uc3_43_m_36 uc3_43_3
private theorem uh3_43 : StepInput 43 p u2_43 ud3_43 ut3_43 u3_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_43_m_44 (by omega) (by omega)
private def ud4_43 : Vec := f5Fixture 15 43 4
private def ut4_43 : Vec := f5Fixture 16 43 4
private def u4_43 : Vec := f5Fixture 14 43 4
private def uf4_43 : Nat → Bool := streamI 43 p u3_43 ud4_43 ut4_43 u4_43 colsGL
private theorem uc4_43_0 : rangeCheck 0 12 uf4_43 = true := by decide +kernel
private theorem uc4_43_1 : rangeCheck 12 12 uf4_43 = true := by decide +kernel
private theorem uc4_43_2 : rangeCheck 24 12 uf4_43 = true := by decide +kernel
private theorem uc4_43_3 : rangeCheck 36 8 uf4_43 = true := by decide +kernel
private theorem uc4_43_m_24 : rangeCheck 0 24 uf4_43 = true := concatenate 0 12 12 uc4_43_0 uc4_43_1
private theorem uc4_43_m_36 : rangeCheck 0 36 uf4_43 = true := concatenate 0 24 12 uc4_43_m_24 uc4_43_2
private theorem uc4_43_m_44 : rangeCheck 0 44 uf4_43 = true := concatenate 0 36 8 uc4_43_m_36 uc4_43_3
private theorem uh4_43 : StepInput 43 p u3_43 ud4_43 ut4_43 u4_43 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_43_m_44 (by omega) (by omega)
private def ud5_43 : Vec := f5Fixture 15 43 5
private def ut5_43 : Vec := f5Fixture 16 43 5
private def u5_43 : Vec := f5Fixture 14 43 5
private def uf5_43 : Nat → Bool := streamI 43 p u4_43 ud5_43 ut5_43 u5_43 cols0
private theorem uc5_43_0 : rangeCheck 0 12 uf5_43 = true := by decide +kernel
private theorem uc5_43_1 : rangeCheck 12 12 uf5_43 = true := by decide +kernel
private theorem uc5_43_2 : rangeCheck 24 12 uf5_43 = true := by decide +kernel
private theorem uc5_43_3 : rangeCheck 36 8 uf5_43 = true := by decide +kernel
private theorem uc5_43_m_24 : rangeCheck 0 24 uf5_43 = true := concatenate 0 12 12 uc5_43_0 uc5_43_1
private theorem uc5_43_m_36 : rangeCheck 0 36 uf5_43 = true := concatenate 0 24 12 uc5_43_m_24 uc5_43_2
private theorem uc5_43_m_44 : rangeCheck 0 44 uf5_43 = true := concatenate 0 36 8 uc5_43_m_36 uc5_43_3
private theorem uh5_43 : StepInput 43 p u4_43 ud5_43 ut5_43 u5_43 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_43_m_44 (by omega) (by omega)
private def usums_43 : Vec := f5Fixture 17 43 0
private theorem urr_43_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_43 usums_43) = true := by decide +kernel
private theorem urr_43_1 : rangeCheck 24 20 (fun z => rootRowOK z a u5_43 usums_43) = true := by decide +kernel
private theorem urr_43_m_44 : rangeCheck 0 44 (fun z => rootRowOK z a u5_43 usums_43) = true := concatenate 0 24 20 urr_43_0 urr_43_1
private theorem uroot_43 : rootRaw 43 p a u5_43 = 498422023295787756859296257629413573989648337361071728 := by
  rw [root_rows 43 p a u5_43 usums_43 (fun z hz => checked_range urr_43_m_44 (by omega) (by omega))]; decide +kernel
theorem upper6_43 : f5InUpper6 43 = f5PredUp6 43 := by
  have ok := setup67.down (by decide : 43 ≤ 67)
  have hp : WeightsCorrect 43 (bins 16 43) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 43 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 43 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 43 u0_43 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_43_m_44 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 43 ≤ 113) _ _ p u0_43 ud1_43 ut1_43 u1_43 colsGL hp hkGL uh1_43,
      mat_step (by decide : 43 ≤ 113) _ _ p u1_43 ud2_43 ut2_43 u2_43 colsGL hp hkGL uh2_43,
      mat_step (by decide : 43 ≤ 113) _ _ p u2_43 ud3_43 ut3_43 u3_43 colsGL hp hkGL uh3_43,
      mat_step (by decide : 43 ≤ 113) _ _ p u3_43 ud4_43 ut4_43 u4_43 colsGL hp hkGL uh4_43,
      mat_step (by decide : 43 ≤ 113) _ _ p u4_43 ud5_43 ut5_43 u5_43 cols0 hp hk0 uh5_43]
  exact ((root_correct p a u5_43 ok.weights ok.initial).trans uroot_43).trans (by decide +kernel)
end Q43

section Q44
private def s0_44 : Vec := f5Fixture 10 44 0
private theorem st_44_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_44.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_44_1 : rangeCheck 24 21 (fun z => fastStartOK z (s0_44.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_44_m_45 : rangeCheck 0 45 (fun z => fastStartOK z (s0_44.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 21 st_44_0 st_44_1
private def d1_44 : Vec := f5Fixture 11 44 1
private def t1_44 : Vec := f5Fixture 12 44 1
private def s1_44 : Vec := f5Fixture 10 44 1
private def f1_44 : Nat → Bool := streamI 44 p s0_44 d1_44 t1_44 s1_44 colsGL
private theorem c1_44_0 : rangeCheck 0 12 f1_44 = true := by decide +kernel
private theorem c1_44_1 : rangeCheck 12 12 f1_44 = true := by decide +kernel
private theorem c1_44_2 : rangeCheck 24 12 f1_44 = true := by decide +kernel
private theorem c1_44_3 : rangeCheck 36 9 f1_44 = true := by decide +kernel
private theorem c1_44_m_24 : rangeCheck 0 24 f1_44 = true := concatenate 0 12 12 c1_44_0 c1_44_1
private theorem c1_44_m_36 : rangeCheck 0 36 f1_44 = true := concatenate 0 24 12 c1_44_m_24 c1_44_2
private theorem c1_44_m_45 : rangeCheck 0 45 f1_44 = true := concatenate 0 36 9 c1_44_m_36 c1_44_3
private theorem h1_44 : StepInput 44 p s0_44 d1_44 t1_44 s1_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_44_m_45 (by omega) (by omega)
private def d2_44 : Vec := f5Fixture 11 44 2
private def t2_44 : Vec := f5Fixture 12 44 2
private def s2_44 : Vec := f5Fixture 10 44 2
private def f2_44 : Nat → Bool := streamI 44 p s1_44 d2_44 t2_44 s2_44 colsGL
private theorem c2_44_0 : rangeCheck 0 12 f2_44 = true := by decide +kernel
private theorem c2_44_1 : rangeCheck 12 12 f2_44 = true := by decide +kernel
private theorem c2_44_2 : rangeCheck 24 12 f2_44 = true := by decide +kernel
private theorem c2_44_3 : rangeCheck 36 9 f2_44 = true := by decide +kernel
private theorem c2_44_m_24 : rangeCheck 0 24 f2_44 = true := concatenate 0 12 12 c2_44_0 c2_44_1
private theorem c2_44_m_36 : rangeCheck 0 36 f2_44 = true := concatenate 0 24 12 c2_44_m_24 c2_44_2
private theorem c2_44_m_45 : rangeCheck 0 45 f2_44 = true := concatenate 0 36 9 c2_44_m_36 c2_44_3
private theorem h2_44 : StepInput 44 p s1_44 d2_44 t2_44 s2_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_44_m_45 (by omega) (by omega)
private def d3_44 : Vec := f5Fixture 11 44 3
private def t3_44 : Vec := f5Fixture 12 44 3
private def s3_44 : Vec := f5Fixture 10 44 3
private def f3_44 : Nat → Bool := streamI 44 p s2_44 d3_44 t3_44 s3_44 colsGL
private theorem c3_44_0 : rangeCheck 0 12 f3_44 = true := by decide +kernel
private theorem c3_44_1 : rangeCheck 12 12 f3_44 = true := by decide +kernel
private theorem c3_44_2 : rangeCheck 24 12 f3_44 = true := by decide +kernel
private theorem c3_44_3 : rangeCheck 36 9 f3_44 = true := by decide +kernel
private theorem c3_44_m_24 : rangeCheck 0 24 f3_44 = true := concatenate 0 12 12 c3_44_0 c3_44_1
private theorem c3_44_m_36 : rangeCheck 0 36 f3_44 = true := concatenate 0 24 12 c3_44_m_24 c3_44_2
private theorem c3_44_m_45 : rangeCheck 0 45 f3_44 = true := concatenate 0 36 9 c3_44_m_36 c3_44_3
private theorem h3_44 : StepInput 44 p s2_44 d3_44 t3_44 s3_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_44_m_45 (by omega) (by omega)
private def d4_44 : Vec := f5Fixture 11 44 4
private def t4_44 : Vec := f5Fixture 12 44 4
private def s4_44 : Vec := f5Fixture 10 44 4
private def f4_44 : Nat → Bool := streamI 44 p s3_44 d4_44 t4_44 s4_44 colsGL
private theorem c4_44_0 : rangeCheck 0 12 f4_44 = true := by decide +kernel
private theorem c4_44_1 : rangeCheck 12 12 f4_44 = true := by decide +kernel
private theorem c4_44_2 : rangeCheck 24 12 f4_44 = true := by decide +kernel
private theorem c4_44_3 : rangeCheck 36 9 f4_44 = true := by decide +kernel
private theorem c4_44_m_24 : rangeCheck 0 24 f4_44 = true := concatenate 0 12 12 c4_44_0 c4_44_1
private theorem c4_44_m_36 : rangeCheck 0 36 f4_44 = true := concatenate 0 24 12 c4_44_m_24 c4_44_2
private theorem c4_44_m_45 : rangeCheck 0 45 f4_44 = true := concatenate 0 36 9 c4_44_m_36 c4_44_3
private theorem h4_44 : StepInput 44 p s3_44 d4_44 t4_44 s4_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_44_m_45 (by omega) (by omega)
private def d5_44 : Vec := f5Fixture 11 44 5
private def t5_44 : Vec := f5Fixture 12 44 5
private def s5_44 : Vec := f5Fixture 10 44 5
private def f5_44 : Nat → Bool := streamI 44 p s4_44 d5_44 t5_44 s5_44 colsGL
private theorem c5_44_0 : rangeCheck 0 12 f5_44 = true := by decide +kernel
private theorem c5_44_1 : rangeCheck 12 12 f5_44 = true := by decide +kernel
private theorem c5_44_2 : rangeCheck 24 12 f5_44 = true := by decide +kernel
private theorem c5_44_3 : rangeCheck 36 9 f5_44 = true := by decide +kernel
private theorem c5_44_m_24 : rangeCheck 0 24 f5_44 = true := concatenate 0 12 12 c5_44_0 c5_44_1
private theorem c5_44_m_36 : rangeCheck 0 36 f5_44 = true := concatenate 0 24 12 c5_44_m_24 c5_44_2
private theorem c5_44_m_45 : rangeCheck 0 45 f5_44 = true := concatenate 0 36 9 c5_44_m_36 c5_44_3
private theorem h5_44 : StepInput 44 p s4_44 d5_44 t5_44 s5_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_44_m_45 (by omega) (by omega)
private def d6_44 : Vec := f5Fixture 11 44 6
private def t6_44 : Vec := f5Fixture 12 44 6
private def s6_44 : Vec := f5Fixture 10 44 6
private def f6_44 : Nat → Bool := streamI 44 p s5_44 d6_44 t6_44 s6_44 colsG
private theorem c6_44_0 : rangeCheck 0 12 f6_44 = true := by decide +kernel
private theorem c6_44_1 : rangeCheck 12 12 f6_44 = true := by decide +kernel
private theorem c6_44_2 : rangeCheck 24 12 f6_44 = true := by decide +kernel
private theorem c6_44_3 : rangeCheck 36 9 f6_44 = true := by decide +kernel
private theorem c6_44_m_24 : rangeCheck 0 24 f6_44 = true := concatenate 0 12 12 c6_44_0 c6_44_1
private theorem c6_44_m_36 : rangeCheck 0 36 f6_44 = true := concatenate 0 24 12 c6_44_m_24 c6_44_2
private theorem c6_44_m_45 : rangeCheck 0 45 f6_44 = true := concatenate 0 36 9 c6_44_m_36 c6_44_3
private theorem h6_44 : StepInput 44 p s5_44 d6_44 t6_44 s6_44 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_44_m_45 (by omega) (by omega)
private def d7_44 : Vec := f5Fixture 11 44 7
private def t7_44 : Vec := f5Fixture 12 44 7
private def s7_44 : Vec := f5Fixture 10 44 7
private def f7_44 : Nat → Bool := streamI 44 p s6_44 d7_44 t7_44 s7_44 colsGL
private theorem c7_44_0 : rangeCheck 0 12 f7_44 = true := by decide +kernel
private theorem c7_44_1 : rangeCheck 12 12 f7_44 = true := by decide +kernel
private theorem c7_44_2 : rangeCheck 24 12 f7_44 = true := by decide +kernel
private theorem c7_44_3 : rangeCheck 36 9 f7_44 = true := by decide +kernel
private theorem c7_44_m_24 : rangeCheck 0 24 f7_44 = true := concatenate 0 12 12 c7_44_0 c7_44_1
private theorem c7_44_m_36 : rangeCheck 0 36 f7_44 = true := concatenate 0 24 12 c7_44_m_24 c7_44_2
private theorem c7_44_m_45 : rangeCheck 0 45 f7_44 = true := concatenate 0 36 9 c7_44_m_36 c7_44_3
private theorem h7_44 : StepInput 44 p s6_44 d7_44 t7_44 s7_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_44_m_45 (by omega) (by omega)
private def d8_44 : Vec := f5Fixture 11 44 8
private def t8_44 : Vec := f5Fixture 12 44 8
private def s8_44 : Vec := f5Fixture 10 44 8
private def f8_44 : Nat → Bool := streamI 44 p s7_44 d8_44 t8_44 s8_44 colsGL
private theorem c8_44_0 : rangeCheck 0 12 f8_44 = true := by decide +kernel
private theorem c8_44_1 : rangeCheck 12 12 f8_44 = true := by decide +kernel
private theorem c8_44_2 : rangeCheck 24 12 f8_44 = true := by decide +kernel
private theorem c8_44_3 : rangeCheck 36 9 f8_44 = true := by decide +kernel
private theorem c8_44_m_24 : rangeCheck 0 24 f8_44 = true := concatenate 0 12 12 c8_44_0 c8_44_1
private theorem c8_44_m_36 : rangeCheck 0 36 f8_44 = true := concatenate 0 24 12 c8_44_m_24 c8_44_2
private theorem c8_44_m_45 : rangeCheck 0 45 f8_44 = true := concatenate 0 36 9 c8_44_m_36 c8_44_3
private theorem h8_44 : StepInput 44 p s7_44 d8_44 t8_44 s8_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_44_m_45 (by omega) (by omega)
private def d9_44 : Vec := f5Fixture 11 44 9
private def t9_44 : Vec := f5Fixture 12 44 9
private def s9_44 : Vec := f5Fixture 10 44 9
private def f9_44 : Nat → Bool := streamI 44 p s8_44 d9_44 t9_44 s9_44 colsGL
private theorem c9_44_0 : rangeCheck 0 12 f9_44 = true := by decide +kernel
private theorem c9_44_1 : rangeCheck 12 12 f9_44 = true := by decide +kernel
private theorem c9_44_2 : rangeCheck 24 12 f9_44 = true := by decide +kernel
private theorem c9_44_3 : rangeCheck 36 9 f9_44 = true := by decide +kernel
private theorem c9_44_m_24 : rangeCheck 0 24 f9_44 = true := concatenate 0 12 12 c9_44_0 c9_44_1
private theorem c9_44_m_36 : rangeCheck 0 36 f9_44 = true := concatenate 0 24 12 c9_44_m_24 c9_44_2
private theorem c9_44_m_45 : rangeCheck 0 45 f9_44 = true := concatenate 0 36 9 c9_44_m_36 c9_44_3
private theorem h9_44 : StepInput 44 p s8_44 d9_44 t9_44 s9_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_44_m_45 (by omega) (by omega)
private def d10_44 : Vec := f5Fixture 11 44 10
private def t10_44 : Vec := f5Fixture 12 44 10
private def s10_44 : Vec := f5Fixture 10 44 10
private def f10_44 : Nat → Bool := streamI 44 p s9_44 d10_44 t10_44 s10_44 colsGL
private theorem c10_44_0 : rangeCheck 0 12 f10_44 = true := by decide +kernel
private theorem c10_44_1 : rangeCheck 12 12 f10_44 = true := by decide +kernel
private theorem c10_44_2 : rangeCheck 24 12 f10_44 = true := by decide +kernel
private theorem c10_44_3 : rangeCheck 36 9 f10_44 = true := by decide +kernel
private theorem c10_44_m_24 : rangeCheck 0 24 f10_44 = true := concatenate 0 12 12 c10_44_0 c10_44_1
private theorem c10_44_m_36 : rangeCheck 0 36 f10_44 = true := concatenate 0 24 12 c10_44_m_24 c10_44_2
private theorem c10_44_m_45 : rangeCheck 0 45 f10_44 = true := concatenate 0 36 9 c10_44_m_36 c10_44_3
private theorem h10_44 : StepInput 44 p s9_44 d10_44 t10_44 s10_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_44_m_45 (by omega) (by omega)
private def d11_44 : Vec := f5Fixture 11 44 11
private def t11_44 : Vec := f5Fixture 12 44 11
private def s11_44 : Vec := f5Fixture 10 44 11
private def f11_44 : Nat → Bool := streamI 44 p s10_44 d11_44 t11_44 s11_44 cols0
private theorem c11_44_0 : rangeCheck 0 12 f11_44 = true := by decide +kernel
private theorem c11_44_1 : rangeCheck 12 12 f11_44 = true := by decide +kernel
private theorem c11_44_2 : rangeCheck 24 12 f11_44 = true := by decide +kernel
private theorem c11_44_3 : rangeCheck 36 9 f11_44 = true := by decide +kernel
private theorem c11_44_m_24 : rangeCheck 0 24 f11_44 = true := concatenate 0 12 12 c11_44_0 c11_44_1
private theorem c11_44_m_36 : rangeCheck 0 36 f11_44 = true := concatenate 0 24 12 c11_44_m_24 c11_44_2
private theorem c11_44_m_45 : rangeCheck 0 45 f11_44 = true := concatenate 0 36 9 c11_44_m_36 c11_44_3
private theorem h11_44 : StepInput 44 p s10_44 d11_44 t11_44 s11_44 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_44_m_45 (by omega) (by omega)
private def sums_44 : Vec := f5Fixture 13 44 0
private theorem rr_44_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_44 sums_44) = true := by decide +kernel
private theorem rr_44_1 : rangeCheck 24 21 (fun z => rootRowOK z a s11_44 sums_44) = true := by decide +kernel
private theorem rr_44_m_45 : rangeCheck 0 45 (fun z => rootRowOK z a s11_44 sums_44) = true := concatenate 0 24 21 rr_44_0 rr_44_1
private theorem root_44 : rootRaw 44 p a s11_44 = 21223254625187636807554135401508291170029 := by
  rw [root_rows 44 p a s11_44 sums_44 (fun z hz => checked_range rr_44_m_45 (by omega) (by omega))]; decide +kernel
private theorem rm_44_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_44.getD z 0)) = true := by decide +kernel
private theorem rm_44_1 : rangeCheck 24 21 (fun z => rowMaxOK z (s5_44.getD z 0)) = true := by decide +kernel
private theorem rm_44_m_45 : rangeCheck 0 45 (fun z => rowMaxOK z (s5_44.getD z 0)) = true := concatenate 0 24 21 rm_44_0 rm_44_1
private theorem lo6val_44 : lower6Raw 44 p s5_44 = f5PredLo6 44 := by decide +kernel
private theorem state5_44 : f5State5 44 = matrix 44 s5_44 := by
  have ok := setup67.down (by decide : 44 ≤ 67)
  have hp : WeightsCorrect 44 (bins 16 44) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 44 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 44 s0_44 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_44_m_45 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 44 ≤ 113) _ _ p s0_44 d1_44 t1_44 s1_44 colsGL hp hkGL h1_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s1_44 d2_44 t2_44 s2_44 colsGL hp hkGL h2_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s2_44 d3_44 t3_44 s3_44 colsGL hp hkGL h3_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s3_44 d4_44 t4_44 s4_44 colsGL hp hkGL h4_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s4_44 d5_44 t5_44 s5_44 colsGL hp hkGL h5_44]
theorem lower6_44 (pick : Nat → Nat) (hpick : ∀ z ≤ 44, pick z ≤ z) :
    round (sum (44 + 1) fun z => read (bins 16 44) 44 z * read (f5State5 44) z (pick z)) ≤ f5PredLo6 44 := by
  have ok := setup67.down (by decide : 44 ≤ 67)
  rw [state5_44]
  exact (lower6_bound p s5_44 ok.weights (fun z hz => checked_range rm_44_m_45 (by omega) (by omega)) pick hpick).trans_eq lo6val_44
theorem replay_44 : f5Inside 44 = f5Predicted 44 := by
  have ok := setup67.down (by decide : 44 ≤ 67)
  have hp : WeightsCorrect 44 (bins 16 44) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 44 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 44 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 44 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_44]
  rw [mat_step (by decide : 44 ≤ 113) _ _ p s5_44 d6_44 t6_44 s6_44 colsG hp hkG h6_44]; simp only [iterate]
  rw [mat_step (by decide : 44 ≤ 113) _ _ p s6_44 d7_44 t7_44 s7_44 colsGL hp hkGL h7_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s7_44 d8_44 t8_44 s8_44 colsGL hp hkGL h8_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s8_44 d9_44 t9_44 s9_44 colsGL hp hkGL h9_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s9_44 d10_44 t10_44 s10_44 colsGL hp hkGL h10_44,
      mat_step (by decide : 44 ≤ 113) _ _ p s10_44 d11_44 t11_44 s11_44 cols0 hp hk0 h11_44]
  exact ((root_correct p a s11_44 ok.weights ok.initial).trans root_44).trans (by decide +kernel)
private def u0_44 : Vec := f5Fixture 14 44 0
private theorem ust_44_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_44.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_44_1 : rangeCheck 24 21 (fun z => fastStartOK z (u0_44.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_44_m_45 : rangeCheck 0 45 (fun z => fastStartOK z (u0_44.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 21 ust_44_0 ust_44_1
private def ud1_44 : Vec := f5Fixture 15 44 1
private def ut1_44 : Vec := f5Fixture 16 44 1
private def u1_44 : Vec := f5Fixture 14 44 1
private def uf1_44 : Nat → Bool := streamI 44 p u0_44 ud1_44 ut1_44 u1_44 colsGL
private theorem uc1_44_0 : rangeCheck 0 12 uf1_44 = true := by decide +kernel
private theorem uc1_44_1 : rangeCheck 12 12 uf1_44 = true := by decide +kernel
private theorem uc1_44_2 : rangeCheck 24 12 uf1_44 = true := by decide +kernel
private theorem uc1_44_3 : rangeCheck 36 9 uf1_44 = true := by decide +kernel
private theorem uc1_44_m_24 : rangeCheck 0 24 uf1_44 = true := concatenate 0 12 12 uc1_44_0 uc1_44_1
private theorem uc1_44_m_36 : rangeCheck 0 36 uf1_44 = true := concatenate 0 24 12 uc1_44_m_24 uc1_44_2
private theorem uc1_44_m_45 : rangeCheck 0 45 uf1_44 = true := concatenate 0 36 9 uc1_44_m_36 uc1_44_3
private theorem uh1_44 : StepInput 44 p u0_44 ud1_44 ut1_44 u1_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_44_m_45 (by omega) (by omega)
private def ud2_44 : Vec := f5Fixture 15 44 2
private def ut2_44 : Vec := f5Fixture 16 44 2
private def u2_44 : Vec := f5Fixture 14 44 2
private def uf2_44 : Nat → Bool := streamI 44 p u1_44 ud2_44 ut2_44 u2_44 colsGL
private theorem uc2_44_0 : rangeCheck 0 12 uf2_44 = true := by decide +kernel
private theorem uc2_44_1 : rangeCheck 12 12 uf2_44 = true := by decide +kernel
private theorem uc2_44_2 : rangeCheck 24 12 uf2_44 = true := by decide +kernel
private theorem uc2_44_3 : rangeCheck 36 9 uf2_44 = true := by decide +kernel
private theorem uc2_44_m_24 : rangeCheck 0 24 uf2_44 = true := concatenate 0 12 12 uc2_44_0 uc2_44_1
private theorem uc2_44_m_36 : rangeCheck 0 36 uf2_44 = true := concatenate 0 24 12 uc2_44_m_24 uc2_44_2
private theorem uc2_44_m_45 : rangeCheck 0 45 uf2_44 = true := concatenate 0 36 9 uc2_44_m_36 uc2_44_3
private theorem uh2_44 : StepInput 44 p u1_44 ud2_44 ut2_44 u2_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_44_m_45 (by omega) (by omega)
private def ud3_44 : Vec := f5Fixture 15 44 3
private def ut3_44 : Vec := f5Fixture 16 44 3
private def u3_44 : Vec := f5Fixture 14 44 3
private def uf3_44 : Nat → Bool := streamI 44 p u2_44 ud3_44 ut3_44 u3_44 colsGL
private theorem uc3_44_0 : rangeCheck 0 12 uf3_44 = true := by decide +kernel
private theorem uc3_44_1 : rangeCheck 12 12 uf3_44 = true := by decide +kernel
private theorem uc3_44_2 : rangeCheck 24 12 uf3_44 = true := by decide +kernel
private theorem uc3_44_3 : rangeCheck 36 9 uf3_44 = true := by decide +kernel
private theorem uc3_44_m_24 : rangeCheck 0 24 uf3_44 = true := concatenate 0 12 12 uc3_44_0 uc3_44_1
private theorem uc3_44_m_36 : rangeCheck 0 36 uf3_44 = true := concatenate 0 24 12 uc3_44_m_24 uc3_44_2
private theorem uc3_44_m_45 : rangeCheck 0 45 uf3_44 = true := concatenate 0 36 9 uc3_44_m_36 uc3_44_3
private theorem uh3_44 : StepInput 44 p u2_44 ud3_44 ut3_44 u3_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_44_m_45 (by omega) (by omega)
private def ud4_44 : Vec := f5Fixture 15 44 4
private def ut4_44 : Vec := f5Fixture 16 44 4
private def u4_44 : Vec := f5Fixture 14 44 4
private def uf4_44 : Nat → Bool := streamI 44 p u3_44 ud4_44 ut4_44 u4_44 colsGL
private theorem uc4_44_0 : rangeCheck 0 12 uf4_44 = true := by decide +kernel
private theorem uc4_44_1 : rangeCheck 12 12 uf4_44 = true := by decide +kernel
private theorem uc4_44_2 : rangeCheck 24 12 uf4_44 = true := by decide +kernel
private theorem uc4_44_3 : rangeCheck 36 9 uf4_44 = true := by decide +kernel
private theorem uc4_44_m_24 : rangeCheck 0 24 uf4_44 = true := concatenate 0 12 12 uc4_44_0 uc4_44_1
private theorem uc4_44_m_36 : rangeCheck 0 36 uf4_44 = true := concatenate 0 24 12 uc4_44_m_24 uc4_44_2
private theorem uc4_44_m_45 : rangeCheck 0 45 uf4_44 = true := concatenate 0 36 9 uc4_44_m_36 uc4_44_3
private theorem uh4_44 : StepInput 44 p u3_44 ud4_44 ut4_44 u4_44 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_44_m_45 (by omega) (by omega)
private def ud5_44 : Vec := f5Fixture 15 44 5
private def ut5_44 : Vec := f5Fixture 16 44 5
private def u5_44 : Vec := f5Fixture 14 44 5
private def uf5_44 : Nat → Bool := streamI 44 p u4_44 ud5_44 ut5_44 u5_44 cols0
private theorem uc5_44_0 : rangeCheck 0 12 uf5_44 = true := by decide +kernel
private theorem uc5_44_1 : rangeCheck 12 12 uf5_44 = true := by decide +kernel
private theorem uc5_44_2 : rangeCheck 24 12 uf5_44 = true := by decide +kernel
private theorem uc5_44_3 : rangeCheck 36 9 uf5_44 = true := by decide +kernel
private theorem uc5_44_m_24 : rangeCheck 0 24 uf5_44 = true := concatenate 0 12 12 uc5_44_0 uc5_44_1
private theorem uc5_44_m_36 : rangeCheck 0 36 uf5_44 = true := concatenate 0 24 12 uc5_44_m_24 uc5_44_2
private theorem uc5_44_m_45 : rangeCheck 0 45 uf5_44 = true := concatenate 0 36 9 uc5_44_m_36 uc5_44_3
private theorem uh5_44 : StepInput 44 p u4_44 ud5_44 ut5_44 u5_44 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_44_m_45 (by omega) (by omega)
private def usums_44 : Vec := f5Fixture 17 44 0
private theorem urr_44_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_44 usums_44) = true := by decide +kernel
private theorem urr_44_1 : rangeCheck 24 21 (fun z => rootRowOK z a u5_44 usums_44) = true := by decide +kernel
private theorem urr_44_m_45 : rangeCheck 0 45 (fun z => rootRowOK z a u5_44 usums_44) = true := concatenate 0 24 21 urr_44_0 urr_44_1
private theorem uroot_44 : rootRaw 44 p a u5_44 = 598462692500024251430526999602591254849101871633042074 := by
  rw [root_rows 44 p a u5_44 usums_44 (fun z hz => checked_range urr_44_m_45 (by omega) (by omega))]; decide +kernel
theorem upper6_44 : f5InUpper6 44 = f5PredUp6 44 := by
  have ok := setup67.down (by decide : 44 ≤ 67)
  have hp : WeightsCorrect 44 (bins 16 44) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 44 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 44 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 44 u0_44 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_44_m_45 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 44 ≤ 113) _ _ p u0_44 ud1_44 ut1_44 u1_44 colsGL hp hkGL uh1_44,
      mat_step (by decide : 44 ≤ 113) _ _ p u1_44 ud2_44 ut2_44 u2_44 colsGL hp hkGL uh2_44,
      mat_step (by decide : 44 ≤ 113) _ _ p u2_44 ud3_44 ut3_44 u3_44 colsGL hp hkGL uh3_44,
      mat_step (by decide : 44 ≤ 113) _ _ p u3_44 ud4_44 ut4_44 u4_44 colsGL hp hkGL uh4_44,
      mat_step (by decide : 44 ≤ 113) _ _ p u4_44 ud5_44 ut5_44 u5_44 cols0 hp hk0 uh5_44]
  exact ((root_correct p a u5_44 ok.weights ok.initial).trans uroot_44).trans (by decide +kernel)
end Q44

section Q45
private def s0_45 : Vec := f5Fixture 10 45 0
private theorem st_45_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_45.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_45_1 : rangeCheck 24 22 (fun z => fastStartOK z (s0_45.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_45_m_46 : rangeCheck 0 46 (fun z => fastStartOK z (s0_45.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 22 st_45_0 st_45_1
private def d1_45 : Vec := f5Fixture 11 45 1
private def t1_45 : Vec := f5Fixture 12 45 1
private def s1_45 : Vec := f5Fixture 10 45 1
private def f1_45 : Nat → Bool := streamI 45 p s0_45 d1_45 t1_45 s1_45 colsGL
private theorem c1_45_0 : rangeCheck 0 12 f1_45 = true := by decide +kernel
private theorem c1_45_1 : rangeCheck 12 12 f1_45 = true := by decide +kernel
private theorem c1_45_2 : rangeCheck 24 12 f1_45 = true := by decide +kernel
private theorem c1_45_3 : rangeCheck 36 10 f1_45 = true := by decide +kernel
private theorem c1_45_m_24 : rangeCheck 0 24 f1_45 = true := concatenate 0 12 12 c1_45_0 c1_45_1
private theorem c1_45_m_36 : rangeCheck 0 36 f1_45 = true := concatenate 0 24 12 c1_45_m_24 c1_45_2
private theorem c1_45_m_46 : rangeCheck 0 46 f1_45 = true := concatenate 0 36 10 c1_45_m_36 c1_45_3
private theorem h1_45 : StepInput 45 p s0_45 d1_45 t1_45 s1_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_45_m_46 (by omega) (by omega)
private def d2_45 : Vec := f5Fixture 11 45 2
private def t2_45 : Vec := f5Fixture 12 45 2
private def s2_45 : Vec := f5Fixture 10 45 2
private def f2_45 : Nat → Bool := streamI 45 p s1_45 d2_45 t2_45 s2_45 colsGL
private theorem c2_45_0 : rangeCheck 0 12 f2_45 = true := by decide +kernel
private theorem c2_45_1 : rangeCheck 12 12 f2_45 = true := by decide +kernel
private theorem c2_45_2 : rangeCheck 24 12 f2_45 = true := by decide +kernel
private theorem c2_45_3 : rangeCheck 36 10 f2_45 = true := by decide +kernel
private theorem c2_45_m_24 : rangeCheck 0 24 f2_45 = true := concatenate 0 12 12 c2_45_0 c2_45_1
private theorem c2_45_m_36 : rangeCheck 0 36 f2_45 = true := concatenate 0 24 12 c2_45_m_24 c2_45_2
private theorem c2_45_m_46 : rangeCheck 0 46 f2_45 = true := concatenate 0 36 10 c2_45_m_36 c2_45_3
private theorem h2_45 : StepInput 45 p s1_45 d2_45 t2_45 s2_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_45_m_46 (by omega) (by omega)
private def d3_45 : Vec := f5Fixture 11 45 3
private def t3_45 : Vec := f5Fixture 12 45 3
private def s3_45 : Vec := f5Fixture 10 45 3
private def f3_45 : Nat → Bool := streamI 45 p s2_45 d3_45 t3_45 s3_45 colsGL
private theorem c3_45_0 : rangeCheck 0 12 f3_45 = true := by decide +kernel
private theorem c3_45_1 : rangeCheck 12 12 f3_45 = true := by decide +kernel
private theorem c3_45_2 : rangeCheck 24 12 f3_45 = true := by decide +kernel
private theorem c3_45_3 : rangeCheck 36 10 f3_45 = true := by decide +kernel
private theorem c3_45_m_24 : rangeCheck 0 24 f3_45 = true := concatenate 0 12 12 c3_45_0 c3_45_1
private theorem c3_45_m_36 : rangeCheck 0 36 f3_45 = true := concatenate 0 24 12 c3_45_m_24 c3_45_2
private theorem c3_45_m_46 : rangeCheck 0 46 f3_45 = true := concatenate 0 36 10 c3_45_m_36 c3_45_3
private theorem h3_45 : StepInput 45 p s2_45 d3_45 t3_45 s3_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_45_m_46 (by omega) (by omega)
private def d4_45 : Vec := f5Fixture 11 45 4
private def t4_45 : Vec := f5Fixture 12 45 4
private def s4_45 : Vec := f5Fixture 10 45 4
private def f4_45 : Nat → Bool := streamI 45 p s3_45 d4_45 t4_45 s4_45 colsGL
private theorem c4_45_0 : rangeCheck 0 12 f4_45 = true := by decide +kernel
private theorem c4_45_1 : rangeCheck 12 12 f4_45 = true := by decide +kernel
private theorem c4_45_2 : rangeCheck 24 12 f4_45 = true := by decide +kernel
private theorem c4_45_3 : rangeCheck 36 10 f4_45 = true := by decide +kernel
private theorem c4_45_m_24 : rangeCheck 0 24 f4_45 = true := concatenate 0 12 12 c4_45_0 c4_45_1
private theorem c4_45_m_36 : rangeCheck 0 36 f4_45 = true := concatenate 0 24 12 c4_45_m_24 c4_45_2
private theorem c4_45_m_46 : rangeCheck 0 46 f4_45 = true := concatenate 0 36 10 c4_45_m_36 c4_45_3
private theorem h4_45 : StepInput 45 p s3_45 d4_45 t4_45 s4_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_45_m_46 (by omega) (by omega)
private def d5_45 : Vec := f5Fixture 11 45 5
private def t5_45 : Vec := f5Fixture 12 45 5
private def s5_45 : Vec := f5Fixture 10 45 5
private def f5_45 : Nat → Bool := streamI 45 p s4_45 d5_45 t5_45 s5_45 colsGL
private theorem c5_45_0 : rangeCheck 0 12 f5_45 = true := by decide +kernel
private theorem c5_45_1 : rangeCheck 12 12 f5_45 = true := by decide +kernel
private theorem c5_45_2 : rangeCheck 24 12 f5_45 = true := by decide +kernel
private theorem c5_45_3 : rangeCheck 36 10 f5_45 = true := by decide +kernel
private theorem c5_45_m_24 : rangeCheck 0 24 f5_45 = true := concatenate 0 12 12 c5_45_0 c5_45_1
private theorem c5_45_m_36 : rangeCheck 0 36 f5_45 = true := concatenate 0 24 12 c5_45_m_24 c5_45_2
private theorem c5_45_m_46 : rangeCheck 0 46 f5_45 = true := concatenate 0 36 10 c5_45_m_36 c5_45_3
private theorem h5_45 : StepInput 45 p s4_45 d5_45 t5_45 s5_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_45_m_46 (by omega) (by omega)
private def d6_45 : Vec := f5Fixture 11 45 6
private def t6_45 : Vec := f5Fixture 12 45 6
private def s6_45 : Vec := f5Fixture 10 45 6
private def f6_45 : Nat → Bool := streamI 45 p s5_45 d6_45 t6_45 s6_45 colsG
private theorem c6_45_0 : rangeCheck 0 12 f6_45 = true := by decide +kernel
private theorem c6_45_1 : rangeCheck 12 12 f6_45 = true := by decide +kernel
private theorem c6_45_2 : rangeCheck 24 12 f6_45 = true := by decide +kernel
private theorem c6_45_3 : rangeCheck 36 10 f6_45 = true := by decide +kernel
private theorem c6_45_m_24 : rangeCheck 0 24 f6_45 = true := concatenate 0 12 12 c6_45_0 c6_45_1
private theorem c6_45_m_36 : rangeCheck 0 36 f6_45 = true := concatenate 0 24 12 c6_45_m_24 c6_45_2
private theorem c6_45_m_46 : rangeCheck 0 46 f6_45 = true := concatenate 0 36 10 c6_45_m_36 c6_45_3
private theorem h6_45 : StepInput 45 p s5_45 d6_45 t6_45 s6_45 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_45_m_46 (by omega) (by omega)
private def d7_45 : Vec := f5Fixture 11 45 7
private def t7_45 : Vec := f5Fixture 12 45 7
private def s7_45 : Vec := f5Fixture 10 45 7
private def f7_45 : Nat → Bool := streamI 45 p s6_45 d7_45 t7_45 s7_45 colsGL
private theorem c7_45_0 : rangeCheck 0 12 f7_45 = true := by decide +kernel
private theorem c7_45_1 : rangeCheck 12 12 f7_45 = true := by decide +kernel
private theorem c7_45_2 : rangeCheck 24 12 f7_45 = true := by decide +kernel
private theorem c7_45_3 : rangeCheck 36 10 f7_45 = true := by decide +kernel
private theorem c7_45_m_24 : rangeCheck 0 24 f7_45 = true := concatenate 0 12 12 c7_45_0 c7_45_1
private theorem c7_45_m_36 : rangeCheck 0 36 f7_45 = true := concatenate 0 24 12 c7_45_m_24 c7_45_2
private theorem c7_45_m_46 : rangeCheck 0 46 f7_45 = true := concatenate 0 36 10 c7_45_m_36 c7_45_3
private theorem h7_45 : StepInput 45 p s6_45 d7_45 t7_45 s7_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_45_m_46 (by omega) (by omega)
private def d8_45 : Vec := f5Fixture 11 45 8
private def t8_45 : Vec := f5Fixture 12 45 8
private def s8_45 : Vec := f5Fixture 10 45 8
private def f8_45 : Nat → Bool := streamI 45 p s7_45 d8_45 t8_45 s8_45 colsGL
private theorem c8_45_0 : rangeCheck 0 12 f8_45 = true := by decide +kernel
private theorem c8_45_1 : rangeCheck 12 12 f8_45 = true := by decide +kernel
private theorem c8_45_2 : rangeCheck 24 12 f8_45 = true := by decide +kernel
private theorem c8_45_3 : rangeCheck 36 10 f8_45 = true := by decide +kernel
private theorem c8_45_m_24 : rangeCheck 0 24 f8_45 = true := concatenate 0 12 12 c8_45_0 c8_45_1
private theorem c8_45_m_36 : rangeCheck 0 36 f8_45 = true := concatenate 0 24 12 c8_45_m_24 c8_45_2
private theorem c8_45_m_46 : rangeCheck 0 46 f8_45 = true := concatenate 0 36 10 c8_45_m_36 c8_45_3
private theorem h8_45 : StepInput 45 p s7_45 d8_45 t8_45 s8_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_45_m_46 (by omega) (by omega)
private def d9_45 : Vec := f5Fixture 11 45 9
private def t9_45 : Vec := f5Fixture 12 45 9
private def s9_45 : Vec := f5Fixture 10 45 9
private def f9_45 : Nat → Bool := streamI 45 p s8_45 d9_45 t9_45 s9_45 colsGL
private theorem c9_45_0 : rangeCheck 0 12 f9_45 = true := by decide +kernel
private theorem c9_45_1 : rangeCheck 12 12 f9_45 = true := by decide +kernel
private theorem c9_45_2 : rangeCheck 24 12 f9_45 = true := by decide +kernel
private theorem c9_45_3 : rangeCheck 36 10 f9_45 = true := by decide +kernel
private theorem c9_45_m_24 : rangeCheck 0 24 f9_45 = true := concatenate 0 12 12 c9_45_0 c9_45_1
private theorem c9_45_m_36 : rangeCheck 0 36 f9_45 = true := concatenate 0 24 12 c9_45_m_24 c9_45_2
private theorem c9_45_m_46 : rangeCheck 0 46 f9_45 = true := concatenate 0 36 10 c9_45_m_36 c9_45_3
private theorem h9_45 : StepInput 45 p s8_45 d9_45 t9_45 s9_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_45_m_46 (by omega) (by omega)
private def d10_45 : Vec := f5Fixture 11 45 10
private def t10_45 : Vec := f5Fixture 12 45 10
private def s10_45 : Vec := f5Fixture 10 45 10
private def f10_45 : Nat → Bool := streamI 45 p s9_45 d10_45 t10_45 s10_45 colsGL
private theorem c10_45_0 : rangeCheck 0 12 f10_45 = true := by decide +kernel
private theorem c10_45_1 : rangeCheck 12 12 f10_45 = true := by decide +kernel
private theorem c10_45_2 : rangeCheck 24 12 f10_45 = true := by decide +kernel
private theorem c10_45_3 : rangeCheck 36 10 f10_45 = true := by decide +kernel
private theorem c10_45_m_24 : rangeCheck 0 24 f10_45 = true := concatenate 0 12 12 c10_45_0 c10_45_1
private theorem c10_45_m_36 : rangeCheck 0 36 f10_45 = true := concatenate 0 24 12 c10_45_m_24 c10_45_2
private theorem c10_45_m_46 : rangeCheck 0 46 f10_45 = true := concatenate 0 36 10 c10_45_m_36 c10_45_3
private theorem h10_45 : StepInput 45 p s9_45 d10_45 t10_45 s10_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_45_m_46 (by omega) (by omega)
private def d11_45 : Vec := f5Fixture 11 45 11
private def t11_45 : Vec := f5Fixture 12 45 11
private def s11_45 : Vec := f5Fixture 10 45 11
private def f11_45 : Nat → Bool := streamI 45 p s10_45 d11_45 t11_45 s11_45 cols0
private theorem c11_45_0 : rangeCheck 0 12 f11_45 = true := by decide +kernel
private theorem c11_45_1 : rangeCheck 12 12 f11_45 = true := by decide +kernel
private theorem c11_45_2 : rangeCheck 24 12 f11_45 = true := by decide +kernel
private theorem c11_45_3 : rangeCheck 36 10 f11_45 = true := by decide +kernel
private theorem c11_45_m_24 : rangeCheck 0 24 f11_45 = true := concatenate 0 12 12 c11_45_0 c11_45_1
private theorem c11_45_m_36 : rangeCheck 0 36 f11_45 = true := concatenate 0 24 12 c11_45_m_24 c11_45_2
private theorem c11_45_m_46 : rangeCheck 0 46 f11_45 = true := concatenate 0 36 10 c11_45_m_36 c11_45_3
private theorem h11_45 : StepInput 45 p s10_45 d11_45 t11_45 s11_45 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_45_m_46 (by omega) (by omega)
private def sums_45 : Vec := f5Fixture 13 45 0
private theorem rr_45_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_45 sums_45) = true := by decide +kernel
private theorem rr_45_1 : rangeCheck 24 22 (fun z => rootRowOK z a s11_45 sums_45) = true := by decide +kernel
private theorem rr_45_m_46 : rangeCheck 0 46 (fun z => rootRowOK z a s11_45 sums_45) = true := concatenate 0 24 22 rr_45_0 rr_45_1
private theorem root_45 : rootRaw 45 p a s11_45 = 29829524831254074768451492325170410039437 := by
  rw [root_rows 45 p a s11_45 sums_45 (fun z hz => checked_range rr_45_m_46 (by omega) (by omega))]; decide +kernel
private theorem rm_45_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_45.getD z 0)) = true := by decide +kernel
private theorem rm_45_1 : rangeCheck 24 22 (fun z => rowMaxOK z (s5_45.getD z 0)) = true := by decide +kernel
private theorem rm_45_m_46 : rangeCheck 0 46 (fun z => rowMaxOK z (s5_45.getD z 0)) = true := concatenate 0 24 22 rm_45_0 rm_45_1
private theorem lo6val_45 : lower6Raw 45 p s5_45 = f5PredLo6 45 := by decide +kernel
private theorem state5_45 : f5State5 45 = matrix 45 s5_45 := by
  have ok := setup67.down (by decide : 45 ≤ 67)
  have hp : WeightsCorrect 45 (bins 16 45) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 45 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 45 s0_45 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_45_m_46 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 45 ≤ 113) _ _ p s0_45 d1_45 t1_45 s1_45 colsGL hp hkGL h1_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s1_45 d2_45 t2_45 s2_45 colsGL hp hkGL h2_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s2_45 d3_45 t3_45 s3_45 colsGL hp hkGL h3_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s3_45 d4_45 t4_45 s4_45 colsGL hp hkGL h4_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s4_45 d5_45 t5_45 s5_45 colsGL hp hkGL h5_45]
theorem lower6_45 (pick : Nat → Nat) (hpick : ∀ z ≤ 45, pick z ≤ z) :
    round (sum (45 + 1) fun z => read (bins 16 45) 45 z * read (f5State5 45) z (pick z)) ≤ f5PredLo6 45 := by
  have ok := setup67.down (by decide : 45 ≤ 67)
  rw [state5_45]
  exact (lower6_bound p s5_45 ok.weights (fun z hz => checked_range rm_45_m_46 (by omega) (by omega)) pick hpick).trans_eq lo6val_45
theorem replay_45 : f5Inside 45 = f5Predicted 45 := by
  have ok := setup67.down (by decide : 45 ≤ 67)
  have hp : WeightsCorrect 45 (bins 16 45) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 45 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 45 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 45 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_45]
  rw [mat_step (by decide : 45 ≤ 113) _ _ p s5_45 d6_45 t6_45 s6_45 colsG hp hkG h6_45]; simp only [iterate]
  rw [mat_step (by decide : 45 ≤ 113) _ _ p s6_45 d7_45 t7_45 s7_45 colsGL hp hkGL h7_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s7_45 d8_45 t8_45 s8_45 colsGL hp hkGL h8_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s8_45 d9_45 t9_45 s9_45 colsGL hp hkGL h9_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s9_45 d10_45 t10_45 s10_45 colsGL hp hkGL h10_45,
      mat_step (by decide : 45 ≤ 113) _ _ p s10_45 d11_45 t11_45 s11_45 cols0 hp hk0 h11_45]
  exact ((root_correct p a s11_45 ok.weights ok.initial).trans root_45).trans (by decide +kernel)
private def u0_45 : Vec := f5Fixture 14 45 0
private theorem ust_45_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_45.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_45_1 : rangeCheck 24 22 (fun z => fastStartOK z (u0_45.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_45_m_46 : rangeCheck 0 46 (fun z => fastStartOK z (u0_45.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 22 ust_45_0 ust_45_1
private def ud1_45 : Vec := f5Fixture 15 45 1
private def ut1_45 : Vec := f5Fixture 16 45 1
private def u1_45 : Vec := f5Fixture 14 45 1
private def uf1_45 : Nat → Bool := streamI 45 p u0_45 ud1_45 ut1_45 u1_45 colsGL
private theorem uc1_45_0 : rangeCheck 0 12 uf1_45 = true := by decide +kernel
private theorem uc1_45_1 : rangeCheck 12 12 uf1_45 = true := by decide +kernel
private theorem uc1_45_2 : rangeCheck 24 12 uf1_45 = true := by decide +kernel
private theorem uc1_45_3 : rangeCheck 36 10 uf1_45 = true := by decide +kernel
private theorem uc1_45_m_24 : rangeCheck 0 24 uf1_45 = true := concatenate 0 12 12 uc1_45_0 uc1_45_1
private theorem uc1_45_m_36 : rangeCheck 0 36 uf1_45 = true := concatenate 0 24 12 uc1_45_m_24 uc1_45_2
private theorem uc1_45_m_46 : rangeCheck 0 46 uf1_45 = true := concatenate 0 36 10 uc1_45_m_36 uc1_45_3
private theorem uh1_45 : StepInput 45 p u0_45 ud1_45 ut1_45 u1_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_45_m_46 (by omega) (by omega)
private def ud2_45 : Vec := f5Fixture 15 45 2
private def ut2_45 : Vec := f5Fixture 16 45 2
private def u2_45 : Vec := f5Fixture 14 45 2
private def uf2_45 : Nat → Bool := streamI 45 p u1_45 ud2_45 ut2_45 u2_45 colsGL
private theorem uc2_45_0 : rangeCheck 0 12 uf2_45 = true := by decide +kernel
private theorem uc2_45_1 : rangeCheck 12 12 uf2_45 = true := by decide +kernel
private theorem uc2_45_2 : rangeCheck 24 12 uf2_45 = true := by decide +kernel
private theorem uc2_45_3 : rangeCheck 36 10 uf2_45 = true := by decide +kernel
private theorem uc2_45_m_24 : rangeCheck 0 24 uf2_45 = true := concatenate 0 12 12 uc2_45_0 uc2_45_1
private theorem uc2_45_m_36 : rangeCheck 0 36 uf2_45 = true := concatenate 0 24 12 uc2_45_m_24 uc2_45_2
private theorem uc2_45_m_46 : rangeCheck 0 46 uf2_45 = true := concatenate 0 36 10 uc2_45_m_36 uc2_45_3
private theorem uh2_45 : StepInput 45 p u1_45 ud2_45 ut2_45 u2_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_45_m_46 (by omega) (by omega)
private def ud3_45 : Vec := f5Fixture 15 45 3
private def ut3_45 : Vec := f5Fixture 16 45 3
private def u3_45 : Vec := f5Fixture 14 45 3
private def uf3_45 : Nat → Bool := streamI 45 p u2_45 ud3_45 ut3_45 u3_45 colsGL
private theorem uc3_45_0 : rangeCheck 0 12 uf3_45 = true := by decide +kernel
private theorem uc3_45_1 : rangeCheck 12 12 uf3_45 = true := by decide +kernel
private theorem uc3_45_2 : rangeCheck 24 12 uf3_45 = true := by decide +kernel
private theorem uc3_45_3 : rangeCheck 36 10 uf3_45 = true := by decide +kernel
private theorem uc3_45_m_24 : rangeCheck 0 24 uf3_45 = true := concatenate 0 12 12 uc3_45_0 uc3_45_1
private theorem uc3_45_m_36 : rangeCheck 0 36 uf3_45 = true := concatenate 0 24 12 uc3_45_m_24 uc3_45_2
private theorem uc3_45_m_46 : rangeCheck 0 46 uf3_45 = true := concatenate 0 36 10 uc3_45_m_36 uc3_45_3
private theorem uh3_45 : StepInput 45 p u2_45 ud3_45 ut3_45 u3_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_45_m_46 (by omega) (by omega)
private def ud4_45 : Vec := f5Fixture 15 45 4
private def ut4_45 : Vec := f5Fixture 16 45 4
private def u4_45 : Vec := f5Fixture 14 45 4
private def uf4_45 : Nat → Bool := streamI 45 p u3_45 ud4_45 ut4_45 u4_45 colsGL
private theorem uc4_45_0 : rangeCheck 0 12 uf4_45 = true := by decide +kernel
private theorem uc4_45_1 : rangeCheck 12 12 uf4_45 = true := by decide +kernel
private theorem uc4_45_2 : rangeCheck 24 12 uf4_45 = true := by decide +kernel
private theorem uc4_45_3 : rangeCheck 36 10 uf4_45 = true := by decide +kernel
private theorem uc4_45_m_24 : rangeCheck 0 24 uf4_45 = true := concatenate 0 12 12 uc4_45_0 uc4_45_1
private theorem uc4_45_m_36 : rangeCheck 0 36 uf4_45 = true := concatenate 0 24 12 uc4_45_m_24 uc4_45_2
private theorem uc4_45_m_46 : rangeCheck 0 46 uf4_45 = true := concatenate 0 36 10 uc4_45_m_36 uc4_45_3
private theorem uh4_45 : StepInput 45 p u3_45 ud4_45 ut4_45 u4_45 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_45_m_46 (by omega) (by omega)
private def ud5_45 : Vec := f5Fixture 15 45 5
private def ut5_45 : Vec := f5Fixture 16 45 5
private def u5_45 : Vec := f5Fixture 14 45 5
private def uf5_45 : Nat → Bool := streamI 45 p u4_45 ud5_45 ut5_45 u5_45 cols0
private theorem uc5_45_0 : rangeCheck 0 12 uf5_45 = true := by decide +kernel
private theorem uc5_45_1 : rangeCheck 12 12 uf5_45 = true := by decide +kernel
private theorem uc5_45_2 : rangeCheck 24 12 uf5_45 = true := by decide +kernel
private theorem uc5_45_3 : rangeCheck 36 10 uf5_45 = true := by decide +kernel
private theorem uc5_45_m_24 : rangeCheck 0 24 uf5_45 = true := concatenate 0 12 12 uc5_45_0 uc5_45_1
private theorem uc5_45_m_36 : rangeCheck 0 36 uf5_45 = true := concatenate 0 24 12 uc5_45_m_24 uc5_45_2
private theorem uc5_45_m_46 : rangeCheck 0 46 uf5_45 = true := concatenate 0 36 10 uc5_45_m_36 uc5_45_3
private theorem uh5_45 : StepInput 45 p u4_45 ud5_45 ut5_45 u5_45 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_45_m_46 (by omega) (by omega)
private def usums_45 : Vec := f5Fixture 17 45 0
private theorem urr_45_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_45 usums_45) = true := by decide +kernel
private theorem urr_45_1 : rangeCheck 24 22 (fun z => rootRowOK z a u5_45 usums_45) = true := by decide +kernel
private theorem urr_45_m_46 : rangeCheck 0 46 (fun z => rootRowOK z a u5_45 usums_45) = true := concatenate 0 24 22 urr_45_0 urr_45_1
private theorem uroot_45 : rootRaw 45 p a u5_45 = 716358759807243196493167867216215116709068732312937680 := by
  rw [root_rows 45 p a u5_45 usums_45 (fun z hz => checked_range urr_45_m_46 (by omega) (by omega))]; decide +kernel
theorem upper6_45 : f5InUpper6 45 = f5PredUp6 45 := by
  have ok := setup67.down (by decide : 45 ≤ 67)
  have hp : WeightsCorrect 45 (bins 16 45) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 45 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 45 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 45 u0_45 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_45_m_46 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 45 ≤ 113) _ _ p u0_45 ud1_45 ut1_45 u1_45 colsGL hp hkGL uh1_45,
      mat_step (by decide : 45 ≤ 113) _ _ p u1_45 ud2_45 ut2_45 u2_45 colsGL hp hkGL uh2_45,
      mat_step (by decide : 45 ≤ 113) _ _ p u2_45 ud3_45 ut3_45 u3_45 colsGL hp hkGL uh3_45,
      mat_step (by decide : 45 ≤ 113) _ _ p u3_45 ud4_45 ut4_45 u4_45 colsGL hp hkGL uh4_45,
      mat_step (by decide : 45 ≤ 113) _ _ p u4_45 ud5_45 ut5_45 u5_45 cols0 hp hk0 uh5_45]
  exact ((root_correct p a u5_45 ok.weights ok.initial).trans uroot_45).trans (by decide +kernel)
end Q45

section Q46
private def s0_46 : Vec := f5Fixture 10 46 0
private theorem st_46_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_46.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_46_1 : rangeCheck 24 23 (fun z => fastStartOK z (s0_46.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_46_m_47 : rangeCheck 0 47 (fun z => fastStartOK z (s0_46.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 23 st_46_0 st_46_1
private def d1_46 : Vec := f5Fixture 11 46 1
private def t1_46 : Vec := f5Fixture 12 46 1
private def s1_46 : Vec := f5Fixture 10 46 1
private def f1_46 : Nat → Bool := streamI 46 p s0_46 d1_46 t1_46 s1_46 colsGL
private theorem c1_46_0 : rangeCheck 0 12 f1_46 = true := by decide +kernel
private theorem c1_46_1 : rangeCheck 12 12 f1_46 = true := by decide +kernel
private theorem c1_46_2 : rangeCheck 24 12 f1_46 = true := by decide +kernel
private theorem c1_46_3 : rangeCheck 36 11 f1_46 = true := by decide +kernel
private theorem c1_46_m_24 : rangeCheck 0 24 f1_46 = true := concatenate 0 12 12 c1_46_0 c1_46_1
private theorem c1_46_m_36 : rangeCheck 0 36 f1_46 = true := concatenate 0 24 12 c1_46_m_24 c1_46_2
private theorem c1_46_m_47 : rangeCheck 0 47 f1_46 = true := concatenate 0 36 11 c1_46_m_36 c1_46_3
private theorem h1_46 : StepInput 46 p s0_46 d1_46 t1_46 s1_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_46_m_47 (by omega) (by omega)
private def d2_46 : Vec := f5Fixture 11 46 2
private def t2_46 : Vec := f5Fixture 12 46 2
private def s2_46 : Vec := f5Fixture 10 46 2
private def f2_46 : Nat → Bool := streamI 46 p s1_46 d2_46 t2_46 s2_46 colsGL
private theorem c2_46_0 : rangeCheck 0 12 f2_46 = true := by decide +kernel
private theorem c2_46_1 : rangeCheck 12 12 f2_46 = true := by decide +kernel
private theorem c2_46_2 : rangeCheck 24 12 f2_46 = true := by decide +kernel
private theorem c2_46_3 : rangeCheck 36 11 f2_46 = true := by decide +kernel
private theorem c2_46_m_24 : rangeCheck 0 24 f2_46 = true := concatenate 0 12 12 c2_46_0 c2_46_1
private theorem c2_46_m_36 : rangeCheck 0 36 f2_46 = true := concatenate 0 24 12 c2_46_m_24 c2_46_2
private theorem c2_46_m_47 : rangeCheck 0 47 f2_46 = true := concatenate 0 36 11 c2_46_m_36 c2_46_3
private theorem h2_46 : StepInput 46 p s1_46 d2_46 t2_46 s2_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_46_m_47 (by omega) (by omega)
private def d3_46 : Vec := f5Fixture 11 46 3
private def t3_46 : Vec := f5Fixture 12 46 3
private def s3_46 : Vec := f5Fixture 10 46 3
private def f3_46 : Nat → Bool := streamI 46 p s2_46 d3_46 t3_46 s3_46 colsGL
private theorem c3_46_0 : rangeCheck 0 12 f3_46 = true := by decide +kernel
private theorem c3_46_1 : rangeCheck 12 12 f3_46 = true := by decide +kernel
private theorem c3_46_2 : rangeCheck 24 12 f3_46 = true := by decide +kernel
private theorem c3_46_3 : rangeCheck 36 11 f3_46 = true := by decide +kernel
private theorem c3_46_m_24 : rangeCheck 0 24 f3_46 = true := concatenate 0 12 12 c3_46_0 c3_46_1
private theorem c3_46_m_36 : rangeCheck 0 36 f3_46 = true := concatenate 0 24 12 c3_46_m_24 c3_46_2
private theorem c3_46_m_47 : rangeCheck 0 47 f3_46 = true := concatenate 0 36 11 c3_46_m_36 c3_46_3
private theorem h3_46 : StepInput 46 p s2_46 d3_46 t3_46 s3_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_46_m_47 (by omega) (by omega)
private def d4_46 : Vec := f5Fixture 11 46 4
private def t4_46 : Vec := f5Fixture 12 46 4
private def s4_46 : Vec := f5Fixture 10 46 4
private def f4_46 : Nat → Bool := streamI 46 p s3_46 d4_46 t4_46 s4_46 colsGL
private theorem c4_46_0 : rangeCheck 0 12 f4_46 = true := by decide +kernel
private theorem c4_46_1 : rangeCheck 12 12 f4_46 = true := by decide +kernel
private theorem c4_46_2 : rangeCheck 24 12 f4_46 = true := by decide +kernel
private theorem c4_46_3 : rangeCheck 36 11 f4_46 = true := by decide +kernel
private theorem c4_46_m_24 : rangeCheck 0 24 f4_46 = true := concatenate 0 12 12 c4_46_0 c4_46_1
private theorem c4_46_m_36 : rangeCheck 0 36 f4_46 = true := concatenate 0 24 12 c4_46_m_24 c4_46_2
private theorem c4_46_m_47 : rangeCheck 0 47 f4_46 = true := concatenate 0 36 11 c4_46_m_36 c4_46_3
private theorem h4_46 : StepInput 46 p s3_46 d4_46 t4_46 s4_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_46_m_47 (by omega) (by omega)
private def d5_46 : Vec := f5Fixture 11 46 5
private def t5_46 : Vec := f5Fixture 12 46 5
private def s5_46 : Vec := f5Fixture 10 46 5
private def f5_46 : Nat → Bool := streamI 46 p s4_46 d5_46 t5_46 s5_46 colsGL
private theorem c5_46_0 : rangeCheck 0 12 f5_46 = true := by decide +kernel
private theorem c5_46_1 : rangeCheck 12 12 f5_46 = true := by decide +kernel
private theorem c5_46_2 : rangeCheck 24 12 f5_46 = true := by decide +kernel
private theorem c5_46_3 : rangeCheck 36 11 f5_46 = true := by decide +kernel
private theorem c5_46_m_24 : rangeCheck 0 24 f5_46 = true := concatenate 0 12 12 c5_46_0 c5_46_1
private theorem c5_46_m_36 : rangeCheck 0 36 f5_46 = true := concatenate 0 24 12 c5_46_m_24 c5_46_2
private theorem c5_46_m_47 : rangeCheck 0 47 f5_46 = true := concatenate 0 36 11 c5_46_m_36 c5_46_3
private theorem h5_46 : StepInput 46 p s4_46 d5_46 t5_46 s5_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_46_m_47 (by omega) (by omega)
private def d6_46 : Vec := f5Fixture 11 46 6
private def t6_46 : Vec := f5Fixture 12 46 6
private def s6_46 : Vec := f5Fixture 10 46 6
private def f6_46 : Nat → Bool := streamI 46 p s5_46 d6_46 t6_46 s6_46 colsG
private theorem c6_46_0 : rangeCheck 0 12 f6_46 = true := by decide +kernel
private theorem c6_46_1 : rangeCheck 12 12 f6_46 = true := by decide +kernel
private theorem c6_46_2 : rangeCheck 24 12 f6_46 = true := by decide +kernel
private theorem c6_46_3 : rangeCheck 36 11 f6_46 = true := by decide +kernel
private theorem c6_46_m_24 : rangeCheck 0 24 f6_46 = true := concatenate 0 12 12 c6_46_0 c6_46_1
private theorem c6_46_m_36 : rangeCheck 0 36 f6_46 = true := concatenate 0 24 12 c6_46_m_24 c6_46_2
private theorem c6_46_m_47 : rangeCheck 0 47 f6_46 = true := concatenate 0 36 11 c6_46_m_36 c6_46_3
private theorem h6_46 : StepInput 46 p s5_46 d6_46 t6_46 s6_46 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_46_m_47 (by omega) (by omega)
private def d7_46 : Vec := f5Fixture 11 46 7
private def t7_46 : Vec := f5Fixture 12 46 7
private def s7_46 : Vec := f5Fixture 10 46 7
private def f7_46 : Nat → Bool := streamI 46 p s6_46 d7_46 t7_46 s7_46 colsGL
private theorem c7_46_0 : rangeCheck 0 12 f7_46 = true := by decide +kernel
private theorem c7_46_1 : rangeCheck 12 12 f7_46 = true := by decide +kernel
private theorem c7_46_2 : rangeCheck 24 12 f7_46 = true := by decide +kernel
private theorem c7_46_3 : rangeCheck 36 11 f7_46 = true := by decide +kernel
private theorem c7_46_m_24 : rangeCheck 0 24 f7_46 = true := concatenate 0 12 12 c7_46_0 c7_46_1
private theorem c7_46_m_36 : rangeCheck 0 36 f7_46 = true := concatenate 0 24 12 c7_46_m_24 c7_46_2
private theorem c7_46_m_47 : rangeCheck 0 47 f7_46 = true := concatenate 0 36 11 c7_46_m_36 c7_46_3
private theorem h7_46 : StepInput 46 p s6_46 d7_46 t7_46 s7_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_46_m_47 (by omega) (by omega)
private def d8_46 : Vec := f5Fixture 11 46 8
private def t8_46 : Vec := f5Fixture 12 46 8
private def s8_46 : Vec := f5Fixture 10 46 8
private def f8_46 : Nat → Bool := streamI 46 p s7_46 d8_46 t8_46 s8_46 colsGL
private theorem c8_46_0 : rangeCheck 0 12 f8_46 = true := by decide +kernel
private theorem c8_46_1 : rangeCheck 12 12 f8_46 = true := by decide +kernel
private theorem c8_46_2 : rangeCheck 24 12 f8_46 = true := by decide +kernel
private theorem c8_46_3 : rangeCheck 36 11 f8_46 = true := by decide +kernel
private theorem c8_46_m_24 : rangeCheck 0 24 f8_46 = true := concatenate 0 12 12 c8_46_0 c8_46_1
private theorem c8_46_m_36 : rangeCheck 0 36 f8_46 = true := concatenate 0 24 12 c8_46_m_24 c8_46_2
private theorem c8_46_m_47 : rangeCheck 0 47 f8_46 = true := concatenate 0 36 11 c8_46_m_36 c8_46_3
private theorem h8_46 : StepInput 46 p s7_46 d8_46 t8_46 s8_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_46_m_47 (by omega) (by omega)
private def d9_46 : Vec := f5Fixture 11 46 9
private def t9_46 : Vec := f5Fixture 12 46 9
private def s9_46 : Vec := f5Fixture 10 46 9
private def f9_46 : Nat → Bool := streamI 46 p s8_46 d9_46 t9_46 s9_46 colsGL
private theorem c9_46_0 : rangeCheck 0 12 f9_46 = true := by decide +kernel
private theorem c9_46_1 : rangeCheck 12 12 f9_46 = true := by decide +kernel
private theorem c9_46_2 : rangeCheck 24 12 f9_46 = true := by decide +kernel
private theorem c9_46_3 : rangeCheck 36 11 f9_46 = true := by decide +kernel
private theorem c9_46_m_24 : rangeCheck 0 24 f9_46 = true := concatenate 0 12 12 c9_46_0 c9_46_1
private theorem c9_46_m_36 : rangeCheck 0 36 f9_46 = true := concatenate 0 24 12 c9_46_m_24 c9_46_2
private theorem c9_46_m_47 : rangeCheck 0 47 f9_46 = true := concatenate 0 36 11 c9_46_m_36 c9_46_3
private theorem h9_46 : StepInput 46 p s8_46 d9_46 t9_46 s9_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_46_m_47 (by omega) (by omega)
private def d10_46 : Vec := f5Fixture 11 46 10
private def t10_46 : Vec := f5Fixture 12 46 10
private def s10_46 : Vec := f5Fixture 10 46 10
private def f10_46 : Nat → Bool := streamI 46 p s9_46 d10_46 t10_46 s10_46 colsGL
private theorem c10_46_0 : rangeCheck 0 12 f10_46 = true := by decide +kernel
private theorem c10_46_1 : rangeCheck 12 12 f10_46 = true := by decide +kernel
private theorem c10_46_2 : rangeCheck 24 12 f10_46 = true := by decide +kernel
private theorem c10_46_3 : rangeCheck 36 11 f10_46 = true := by decide +kernel
private theorem c10_46_m_24 : rangeCheck 0 24 f10_46 = true := concatenate 0 12 12 c10_46_0 c10_46_1
private theorem c10_46_m_36 : rangeCheck 0 36 f10_46 = true := concatenate 0 24 12 c10_46_m_24 c10_46_2
private theorem c10_46_m_47 : rangeCheck 0 47 f10_46 = true := concatenate 0 36 11 c10_46_m_36 c10_46_3
private theorem h10_46 : StepInput 46 p s9_46 d10_46 t10_46 s10_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_46_m_47 (by omega) (by omega)
private def d11_46 : Vec := f5Fixture 11 46 11
private def t11_46 : Vec := f5Fixture 12 46 11
private def s11_46 : Vec := f5Fixture 10 46 11
private def f11_46 : Nat → Bool := streamI 46 p s10_46 d11_46 t11_46 s11_46 cols0
private theorem c11_46_0 : rangeCheck 0 12 f11_46 = true := by decide +kernel
private theorem c11_46_1 : rangeCheck 12 12 f11_46 = true := by decide +kernel
private theorem c11_46_2 : rangeCheck 24 12 f11_46 = true := by decide +kernel
private theorem c11_46_3 : rangeCheck 36 11 f11_46 = true := by decide +kernel
private theorem c11_46_m_24 : rangeCheck 0 24 f11_46 = true := concatenate 0 12 12 c11_46_0 c11_46_1
private theorem c11_46_m_36 : rangeCheck 0 36 f11_46 = true := concatenate 0 24 12 c11_46_m_24 c11_46_2
private theorem c11_46_m_47 : rangeCheck 0 47 f11_46 = true := concatenate 0 36 11 c11_46_m_36 c11_46_3
private theorem h11_46 : StepInput 46 p s10_46 d11_46 t11_46 s11_46 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_46_m_47 (by omega) (by omega)
private def sums_46 : Vec := f5Fixture 13 46 0
private theorem rr_46_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_46 sums_46) = true := by decide +kernel
private theorem rr_46_1 : rangeCheck 24 23 (fun z => rootRowOK z a s11_46 sums_46) = true := by decide +kernel
private theorem rr_46_m_47 : rangeCheck 0 47 (fun z => rootRowOK z a s11_46 sums_46) = true := concatenate 0 24 23 rr_46_0 rr_46_1
private theorem root_46 : rootRaw 46 p a s11_46 = 41704271633337638861644679692600200038292 := by
  rw [root_rows 46 p a s11_46 sums_46 (fun z hz => checked_range rr_46_m_47 (by omega) (by omega))]; decide +kernel
private theorem rm_46_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_46.getD z 0)) = true := by decide +kernel
private theorem rm_46_1 : rangeCheck 24 23 (fun z => rowMaxOK z (s5_46.getD z 0)) = true := by decide +kernel
private theorem rm_46_m_47 : rangeCheck 0 47 (fun z => rowMaxOK z (s5_46.getD z 0)) = true := concatenate 0 24 23 rm_46_0 rm_46_1
private theorem lo6val_46 : lower6Raw 46 p s5_46 = f5PredLo6 46 := by decide +kernel
private theorem state5_46 : f5State5 46 = matrix 46 s5_46 := by
  have ok := setup67.down (by decide : 46 ≤ 67)
  have hp : WeightsCorrect 46 (bins 16 46) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 46 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 46 s0_46 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_46_m_47 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 46 ≤ 113) _ _ p s0_46 d1_46 t1_46 s1_46 colsGL hp hkGL h1_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s1_46 d2_46 t2_46 s2_46 colsGL hp hkGL h2_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s2_46 d3_46 t3_46 s3_46 colsGL hp hkGL h3_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s3_46 d4_46 t4_46 s4_46 colsGL hp hkGL h4_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s4_46 d5_46 t5_46 s5_46 colsGL hp hkGL h5_46]
theorem lower6_46 (pick : Nat → Nat) (hpick : ∀ z ≤ 46, pick z ≤ z) :
    round (sum (46 + 1) fun z => read (bins 16 46) 46 z * read (f5State5 46) z (pick z)) ≤ f5PredLo6 46 := by
  have ok := setup67.down (by decide : 46 ≤ 67)
  rw [state5_46]
  exact (lower6_bound p s5_46 ok.weights (fun z hz => checked_range rm_46_m_47 (by omega) (by omega)) pick hpick).trans_eq lo6val_46
theorem replay_46 : f5Inside 46 = f5Predicted 46 := by
  have ok := setup67.down (by decide : 46 ≤ 67)
  have hp : WeightsCorrect 46 (bins 16 46) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 46 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 46 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 46 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_46]
  rw [mat_step (by decide : 46 ≤ 113) _ _ p s5_46 d6_46 t6_46 s6_46 colsG hp hkG h6_46]; simp only [iterate]
  rw [mat_step (by decide : 46 ≤ 113) _ _ p s6_46 d7_46 t7_46 s7_46 colsGL hp hkGL h7_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s7_46 d8_46 t8_46 s8_46 colsGL hp hkGL h8_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s8_46 d9_46 t9_46 s9_46 colsGL hp hkGL h9_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s9_46 d10_46 t10_46 s10_46 colsGL hp hkGL h10_46,
      mat_step (by decide : 46 ≤ 113) _ _ p s10_46 d11_46 t11_46 s11_46 cols0 hp hk0 h11_46]
  exact ((root_correct p a s11_46 ok.weights ok.initial).trans root_46).trans (by decide +kernel)
private def u0_46 : Vec := f5Fixture 14 46 0
private theorem ust_46_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_46.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_46_1 : rangeCheck 24 23 (fun z => fastStartOK z (u0_46.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_46_m_47 : rangeCheck 0 47 (fun z => fastStartOK z (u0_46.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 23 ust_46_0 ust_46_1
private def ud1_46 : Vec := f5Fixture 15 46 1
private def ut1_46 : Vec := f5Fixture 16 46 1
private def u1_46 : Vec := f5Fixture 14 46 1
private def uf1_46 : Nat → Bool := streamI 46 p u0_46 ud1_46 ut1_46 u1_46 colsGL
private theorem uc1_46_0 : rangeCheck 0 12 uf1_46 = true := by decide +kernel
private theorem uc1_46_1 : rangeCheck 12 12 uf1_46 = true := by decide +kernel
private theorem uc1_46_2 : rangeCheck 24 12 uf1_46 = true := by decide +kernel
private theorem uc1_46_3 : rangeCheck 36 11 uf1_46 = true := by decide +kernel
private theorem uc1_46_m_24 : rangeCheck 0 24 uf1_46 = true := concatenate 0 12 12 uc1_46_0 uc1_46_1
private theorem uc1_46_m_36 : rangeCheck 0 36 uf1_46 = true := concatenate 0 24 12 uc1_46_m_24 uc1_46_2
private theorem uc1_46_m_47 : rangeCheck 0 47 uf1_46 = true := concatenate 0 36 11 uc1_46_m_36 uc1_46_3
private theorem uh1_46 : StepInput 46 p u0_46 ud1_46 ut1_46 u1_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_46_m_47 (by omega) (by omega)
private def ud2_46 : Vec := f5Fixture 15 46 2
private def ut2_46 : Vec := f5Fixture 16 46 2
private def u2_46 : Vec := f5Fixture 14 46 2
private def uf2_46 : Nat → Bool := streamI 46 p u1_46 ud2_46 ut2_46 u2_46 colsGL
private theorem uc2_46_0 : rangeCheck 0 12 uf2_46 = true := by decide +kernel
private theorem uc2_46_1 : rangeCheck 12 12 uf2_46 = true := by decide +kernel
private theorem uc2_46_2 : rangeCheck 24 12 uf2_46 = true := by decide +kernel
private theorem uc2_46_3 : rangeCheck 36 11 uf2_46 = true := by decide +kernel
private theorem uc2_46_m_24 : rangeCheck 0 24 uf2_46 = true := concatenate 0 12 12 uc2_46_0 uc2_46_1
private theorem uc2_46_m_36 : rangeCheck 0 36 uf2_46 = true := concatenate 0 24 12 uc2_46_m_24 uc2_46_2
private theorem uc2_46_m_47 : rangeCheck 0 47 uf2_46 = true := concatenate 0 36 11 uc2_46_m_36 uc2_46_3
private theorem uh2_46 : StepInput 46 p u1_46 ud2_46 ut2_46 u2_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_46_m_47 (by omega) (by omega)
private def ud3_46 : Vec := f5Fixture 15 46 3
private def ut3_46 : Vec := f5Fixture 16 46 3
private def u3_46 : Vec := f5Fixture 14 46 3
private def uf3_46 : Nat → Bool := streamI 46 p u2_46 ud3_46 ut3_46 u3_46 colsGL
private theorem uc3_46_0 : rangeCheck 0 12 uf3_46 = true := by decide +kernel
private theorem uc3_46_1 : rangeCheck 12 12 uf3_46 = true := by decide +kernel
private theorem uc3_46_2 : rangeCheck 24 12 uf3_46 = true := by decide +kernel
private theorem uc3_46_3 : rangeCheck 36 11 uf3_46 = true := by decide +kernel
private theorem uc3_46_m_24 : rangeCheck 0 24 uf3_46 = true := concatenate 0 12 12 uc3_46_0 uc3_46_1
private theorem uc3_46_m_36 : rangeCheck 0 36 uf3_46 = true := concatenate 0 24 12 uc3_46_m_24 uc3_46_2
private theorem uc3_46_m_47 : rangeCheck 0 47 uf3_46 = true := concatenate 0 36 11 uc3_46_m_36 uc3_46_3
private theorem uh3_46 : StepInput 46 p u2_46 ud3_46 ut3_46 u3_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_46_m_47 (by omega) (by omega)
private def ud4_46 : Vec := f5Fixture 15 46 4
private def ut4_46 : Vec := f5Fixture 16 46 4
private def u4_46 : Vec := f5Fixture 14 46 4
private def uf4_46 : Nat → Bool := streamI 46 p u3_46 ud4_46 ut4_46 u4_46 colsGL
private theorem uc4_46_0 : rangeCheck 0 12 uf4_46 = true := by decide +kernel
private theorem uc4_46_1 : rangeCheck 12 12 uf4_46 = true := by decide +kernel
private theorem uc4_46_2 : rangeCheck 24 12 uf4_46 = true := by decide +kernel
private theorem uc4_46_3 : rangeCheck 36 11 uf4_46 = true := by decide +kernel
private theorem uc4_46_m_24 : rangeCheck 0 24 uf4_46 = true := concatenate 0 12 12 uc4_46_0 uc4_46_1
private theorem uc4_46_m_36 : rangeCheck 0 36 uf4_46 = true := concatenate 0 24 12 uc4_46_m_24 uc4_46_2
private theorem uc4_46_m_47 : rangeCheck 0 47 uf4_46 = true := concatenate 0 36 11 uc4_46_m_36 uc4_46_3
private theorem uh4_46 : StepInput 46 p u3_46 ud4_46 ut4_46 u4_46 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_46_m_47 (by omega) (by omega)
private def ud5_46 : Vec := f5Fixture 15 46 5
private def ut5_46 : Vec := f5Fixture 16 46 5
private def u5_46 : Vec := f5Fixture 14 46 5
private def uf5_46 : Nat → Bool := streamI 46 p u4_46 ud5_46 ut5_46 u5_46 cols0
private theorem uc5_46_0 : rangeCheck 0 12 uf5_46 = true := by decide +kernel
private theorem uc5_46_1 : rangeCheck 12 12 uf5_46 = true := by decide +kernel
private theorem uc5_46_2 : rangeCheck 24 12 uf5_46 = true := by decide +kernel
private theorem uc5_46_3 : rangeCheck 36 11 uf5_46 = true := by decide +kernel
private theorem uc5_46_m_24 : rangeCheck 0 24 uf5_46 = true := concatenate 0 12 12 uc5_46_0 uc5_46_1
private theorem uc5_46_m_36 : rangeCheck 0 36 uf5_46 = true := concatenate 0 24 12 uc5_46_m_24 uc5_46_2
private theorem uc5_46_m_47 : rangeCheck 0 47 uf5_46 = true := concatenate 0 36 11 uc5_46_m_36 uc5_46_3
private theorem uh5_46 : StepInput 46 p u4_46 ud5_46 ut5_46 u5_46 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_46_m_47 (by omega) (by omega)
private def usums_46 : Vec := f5Fixture 17 46 0
private theorem urr_46_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_46 usums_46) = true := by decide +kernel
private theorem urr_46_1 : rangeCheck 24 23 (fun z => rootRowOK z a u5_46 usums_46) = true := by decide +kernel
private theorem urr_46_m_47 : rangeCheck 0 47 (fun z => rootRowOK z a u5_46 usums_46) = true := concatenate 0 24 23 urr_46_0 urr_46_1
private theorem uroot_46 : rootRaw 46 p a u5_46 = 854929644749956654660967192110410739998070743703214359 := by
  rw [root_rows 46 p a u5_46 usums_46 (fun z hz => checked_range urr_46_m_47 (by omega) (by omega))]; decide +kernel
theorem upper6_46 : f5InUpper6 46 = f5PredUp6 46 := by
  have ok := setup67.down (by decide : 46 ≤ 67)
  have hp : WeightsCorrect 46 (bins 16 46) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 46 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 46 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 46 u0_46 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_46_m_47 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 46 ≤ 113) _ _ p u0_46 ud1_46 ut1_46 u1_46 colsGL hp hkGL uh1_46,
      mat_step (by decide : 46 ≤ 113) _ _ p u1_46 ud2_46 ut2_46 u2_46 colsGL hp hkGL uh2_46,
      mat_step (by decide : 46 ≤ 113) _ _ p u2_46 ud3_46 ut3_46 u3_46 colsGL hp hkGL uh3_46,
      mat_step (by decide : 46 ≤ 113) _ _ p u3_46 ud4_46 ut4_46 u4_46 colsGL hp hkGL uh4_46,
      mat_step (by decide : 46 ≤ 113) _ _ p u4_46 ud5_46 ut5_46 u5_46 cols0 hp hk0 uh5_46]
  exact ((root_correct p a u5_46 ok.weights ok.initial).trans uroot_46).trans (by decide +kernel)
end Q46

end ShrincsGolfCandidate.F5_2871.OccReplay2
