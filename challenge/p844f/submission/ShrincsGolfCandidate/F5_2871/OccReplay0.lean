import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay0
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

section Q0
private def s0_0 : Vec := f5Fixture 10 0 0
private theorem st_0_0 : rangeCheck 0 1 (fun z => fastStartOK z (s0_0.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_0 : Vec := f5Fixture 11 0 1
private def t1_0 : Vec := f5Fixture 12 0 1
private def s1_0 : Vec := f5Fixture 10 0 1
private def f1_0 : Nat → Bool := streamI 0 p s0_0 d1_0 t1_0 s1_0 colsGL
private theorem c1_0_0 : rangeCheck 0 1 f1_0 = true := by decide +kernel
private theorem h1_0 : StepInput 0 p s0_0 d1_0 t1_0 s1_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_0_0 (by omega) (by omega)
private def d2_0 : Vec := f5Fixture 11 0 2
private def t2_0 : Vec := f5Fixture 12 0 2
private def s2_0 : Vec := f5Fixture 10 0 2
private def f2_0 : Nat → Bool := streamI 0 p s1_0 d2_0 t2_0 s2_0 colsGL
private theorem c2_0_0 : rangeCheck 0 1 f2_0 = true := by decide +kernel
private theorem h2_0 : StepInput 0 p s1_0 d2_0 t2_0 s2_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_0_0 (by omega) (by omega)
private def d3_0 : Vec := f5Fixture 11 0 3
private def t3_0 : Vec := f5Fixture 12 0 3
private def s3_0 : Vec := f5Fixture 10 0 3
private def f3_0 : Nat → Bool := streamI 0 p s2_0 d3_0 t3_0 s3_0 colsGL
private theorem c3_0_0 : rangeCheck 0 1 f3_0 = true := by decide +kernel
private theorem h3_0 : StepInput 0 p s2_0 d3_0 t3_0 s3_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_0_0 (by omega) (by omega)
private def d4_0 : Vec := f5Fixture 11 0 4
private def t4_0 : Vec := f5Fixture 12 0 4
private def s4_0 : Vec := f5Fixture 10 0 4
private def f4_0 : Nat → Bool := streamI 0 p s3_0 d4_0 t4_0 s4_0 colsGL
private theorem c4_0_0 : rangeCheck 0 1 f4_0 = true := by decide +kernel
private theorem h4_0 : StepInput 0 p s3_0 d4_0 t4_0 s4_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_0_0 (by omega) (by omega)
private def d5_0 : Vec := f5Fixture 11 0 5
private def t5_0 : Vec := f5Fixture 12 0 5
private def s5_0 : Vec := f5Fixture 10 0 5
private def f5_0 : Nat → Bool := streamI 0 p s4_0 d5_0 t5_0 s5_0 colsGL
private theorem c5_0_0 : rangeCheck 0 1 f5_0 = true := by decide +kernel
private theorem h5_0 : StepInput 0 p s4_0 d5_0 t5_0 s5_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_0_0 (by omega) (by omega)
private def d6_0 : Vec := f5Fixture 11 0 6
private def t6_0 : Vec := f5Fixture 12 0 6
private def s6_0 : Vec := f5Fixture 10 0 6
private def f6_0 : Nat → Bool := streamI 0 p s5_0 d6_0 t6_0 s6_0 colsG
private theorem c6_0_0 : rangeCheck 0 1 f6_0 = true := by decide +kernel
private theorem h6_0 : StepInput 0 p s5_0 d6_0 t6_0 s6_0 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_0_0 (by omega) (by omega)
private def d7_0 : Vec := f5Fixture 11 0 7
private def t7_0 : Vec := f5Fixture 12 0 7
private def s7_0 : Vec := f5Fixture 10 0 7
private def f7_0 : Nat → Bool := streamI 0 p s6_0 d7_0 t7_0 s7_0 colsGL
private theorem c7_0_0 : rangeCheck 0 1 f7_0 = true := by decide +kernel
private theorem h7_0 : StepInput 0 p s6_0 d7_0 t7_0 s7_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_0_0 (by omega) (by omega)
private def d8_0 : Vec := f5Fixture 11 0 8
private def t8_0 : Vec := f5Fixture 12 0 8
private def s8_0 : Vec := f5Fixture 10 0 8
private def f8_0 : Nat → Bool := streamI 0 p s7_0 d8_0 t8_0 s8_0 colsGL
private theorem c8_0_0 : rangeCheck 0 1 f8_0 = true := by decide +kernel
private theorem h8_0 : StepInput 0 p s7_0 d8_0 t8_0 s8_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_0_0 (by omega) (by omega)
private def d9_0 : Vec := f5Fixture 11 0 9
private def t9_0 : Vec := f5Fixture 12 0 9
private def s9_0 : Vec := f5Fixture 10 0 9
private def f9_0 : Nat → Bool := streamI 0 p s8_0 d9_0 t9_0 s9_0 colsGL
private theorem c9_0_0 : rangeCheck 0 1 f9_0 = true := by decide +kernel
private theorem h9_0 : StepInput 0 p s8_0 d9_0 t9_0 s9_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_0_0 (by omega) (by omega)
private def d10_0 : Vec := f5Fixture 11 0 10
private def t10_0 : Vec := f5Fixture 12 0 10
private def s10_0 : Vec := f5Fixture 10 0 10
private def f10_0 : Nat → Bool := streamI 0 p s9_0 d10_0 t10_0 s10_0 colsGL
private theorem c10_0_0 : rangeCheck 0 1 f10_0 = true := by decide +kernel
private theorem h10_0 : StepInput 0 p s9_0 d10_0 t10_0 s10_0 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_0_0 (by omega) (by omega)
private def d11_0 : Vec := f5Fixture 11 0 11
private def t11_0 : Vec := f5Fixture 12 0 11
private def s11_0 : Vec := f5Fixture 10 0 11
private def f11_0 : Nat → Bool := streamI 0 p s10_0 d11_0 t11_0 s11_0 cols0
private theorem c11_0_0 : rangeCheck 0 1 f11_0 = true := by decide +kernel
private theorem h11_0 : StepInput 0 p s10_0 d11_0 t11_0 s11_0 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_0_0 (by omega) (by omega)
private def sums_0 : Vec := f5Fixture 13 0 0
private theorem rr_0_0 : rangeCheck 0 1 (fun z => rootRowOK z a s11_0 sums_0) = true := by decide +kernel
private theorem root_0 : rootRaw 0 p a s11_0 = 0 := by
  rw [root_rows 0 p a s11_0 sums_0 (fun z hz => checked_range rr_0_0 (by omega) (by omega))]; decide +kernel
private theorem rm_0_0 : rangeCheck 0 1 (fun z => rowMaxOK z (s5_0.getD z 0)) = true := by decide +kernel
private theorem lo6val_0 : lower6Raw 0 p s5_0 = f5PredLo6 0 := by decide +kernel
private theorem state5_0 : f5State5 0 = matrix 0 s5_0 := by
  have ok := setup67.down (by decide : 0 ≤ 67)
  have hp : WeightsCorrect 0 (bins 16 0) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 0 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 0 s0_0 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_0_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 0 ≤ 113) _ _ p s0_0 d1_0 t1_0 s1_0 colsGL hp hkGL h1_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s1_0 d2_0 t2_0 s2_0 colsGL hp hkGL h2_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s2_0 d3_0 t3_0 s3_0 colsGL hp hkGL h3_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s3_0 d4_0 t4_0 s4_0 colsGL hp hkGL h4_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s4_0 d5_0 t5_0 s5_0 colsGL hp hkGL h5_0]
theorem lower6_0 (pick : Nat → Nat) (hpick : ∀ z ≤ 0, pick z ≤ z) :
    round (sum (0 + 1) fun z => read (bins 16 0) 0 z * read (f5State5 0) z (pick z)) ≤ f5PredLo6 0 := by
  have ok := setup67.down (by decide : 0 ≤ 67)
  rw [state5_0]
  exact (lower6_bound p s5_0 ok.weights (fun z hz => checked_range rm_0_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_0
theorem replay_0 : f5Inside 0 = f5Predicted 0 := by
  have ok := setup67.down (by decide : 0 ≤ 67)
  have hp : WeightsCorrect 0 (bins 16 0) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 0 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 0 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 0 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_0]
  rw [mat_step (by decide : 0 ≤ 113) _ _ p s5_0 d6_0 t6_0 s6_0 colsG hp hkG h6_0]; simp only [iterate]
  rw [mat_step (by decide : 0 ≤ 113) _ _ p s6_0 d7_0 t7_0 s7_0 colsGL hp hkGL h7_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s7_0 d8_0 t8_0 s8_0 colsGL hp hkGL h8_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s8_0 d9_0 t9_0 s9_0 colsGL hp hkGL h9_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s9_0 d10_0 t10_0 s10_0 colsGL hp hkGL h10_0,
      mat_step (by decide : 0 ≤ 113) _ _ p s10_0 d11_0 t11_0 s11_0 cols0 hp hk0 h11_0]
  exact ((root_correct p a s11_0 ok.weights ok.initial).trans root_0).trans (by decide +kernel)
end Q0

section Q1
private def s0_1 : Vec := f5Fixture 10 1 0
private theorem st_1_0 : rangeCheck 0 2 (fun z => fastStartOK z (s0_1.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_1 : Vec := f5Fixture 11 1 1
private def t1_1 : Vec := f5Fixture 12 1 1
private def s1_1 : Vec := f5Fixture 10 1 1
private def f1_1 : Nat → Bool := streamI 1 p s0_1 d1_1 t1_1 s1_1 colsGL
private theorem c1_1_0 : rangeCheck 0 2 f1_1 = true := by decide +kernel
private theorem h1_1 : StepInput 1 p s0_1 d1_1 t1_1 s1_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_1_0 (by omega) (by omega)
private def d2_1 : Vec := f5Fixture 11 1 2
private def t2_1 : Vec := f5Fixture 12 1 2
private def s2_1 : Vec := f5Fixture 10 1 2
private def f2_1 : Nat → Bool := streamI 1 p s1_1 d2_1 t2_1 s2_1 colsGL
private theorem c2_1_0 : rangeCheck 0 2 f2_1 = true := by decide +kernel
private theorem h2_1 : StepInput 1 p s1_1 d2_1 t2_1 s2_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_1_0 (by omega) (by omega)
private def d3_1 : Vec := f5Fixture 11 1 3
private def t3_1 : Vec := f5Fixture 12 1 3
private def s3_1 : Vec := f5Fixture 10 1 3
private def f3_1 : Nat → Bool := streamI 1 p s2_1 d3_1 t3_1 s3_1 colsGL
private theorem c3_1_0 : rangeCheck 0 2 f3_1 = true := by decide +kernel
private theorem h3_1 : StepInput 1 p s2_1 d3_1 t3_1 s3_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_1_0 (by omega) (by omega)
private def d4_1 : Vec := f5Fixture 11 1 4
private def t4_1 : Vec := f5Fixture 12 1 4
private def s4_1 : Vec := f5Fixture 10 1 4
private def f4_1 : Nat → Bool := streamI 1 p s3_1 d4_1 t4_1 s4_1 colsGL
private theorem c4_1_0 : rangeCheck 0 2 f4_1 = true := by decide +kernel
private theorem h4_1 : StepInput 1 p s3_1 d4_1 t4_1 s4_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_1_0 (by omega) (by omega)
private def d5_1 : Vec := f5Fixture 11 1 5
private def t5_1 : Vec := f5Fixture 12 1 5
private def s5_1 : Vec := f5Fixture 10 1 5
private def f5_1 : Nat → Bool := streamI 1 p s4_1 d5_1 t5_1 s5_1 colsGL
private theorem c5_1_0 : rangeCheck 0 2 f5_1 = true := by decide +kernel
private theorem h5_1 : StepInput 1 p s4_1 d5_1 t5_1 s5_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_1_0 (by omega) (by omega)
private def d6_1 : Vec := f5Fixture 11 1 6
private def t6_1 : Vec := f5Fixture 12 1 6
private def s6_1 : Vec := f5Fixture 10 1 6
private def f6_1 : Nat → Bool := streamI 1 p s5_1 d6_1 t6_1 s6_1 colsG
private theorem c6_1_0 : rangeCheck 0 2 f6_1 = true := by decide +kernel
private theorem h6_1 : StepInput 1 p s5_1 d6_1 t6_1 s6_1 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_1_0 (by omega) (by omega)
private def d7_1 : Vec := f5Fixture 11 1 7
private def t7_1 : Vec := f5Fixture 12 1 7
private def s7_1 : Vec := f5Fixture 10 1 7
private def f7_1 : Nat → Bool := streamI 1 p s6_1 d7_1 t7_1 s7_1 colsGL
private theorem c7_1_0 : rangeCheck 0 2 f7_1 = true := by decide +kernel
private theorem h7_1 : StepInput 1 p s6_1 d7_1 t7_1 s7_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_1_0 (by omega) (by omega)
private def d8_1 : Vec := f5Fixture 11 1 8
private def t8_1 : Vec := f5Fixture 12 1 8
private def s8_1 : Vec := f5Fixture 10 1 8
private def f8_1 : Nat → Bool := streamI 1 p s7_1 d8_1 t8_1 s8_1 colsGL
private theorem c8_1_0 : rangeCheck 0 2 f8_1 = true := by decide +kernel
private theorem h8_1 : StepInput 1 p s7_1 d8_1 t8_1 s8_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_1_0 (by omega) (by omega)
private def d9_1 : Vec := f5Fixture 11 1 9
private def t9_1 : Vec := f5Fixture 12 1 9
private def s9_1 : Vec := f5Fixture 10 1 9
private def f9_1 : Nat → Bool := streamI 1 p s8_1 d9_1 t9_1 s9_1 colsGL
private theorem c9_1_0 : rangeCheck 0 2 f9_1 = true := by decide +kernel
private theorem h9_1 : StepInput 1 p s8_1 d9_1 t9_1 s9_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_1_0 (by omega) (by omega)
private def d10_1 : Vec := f5Fixture 11 1 10
private def t10_1 : Vec := f5Fixture 12 1 10
private def s10_1 : Vec := f5Fixture 10 1 10
private def f10_1 : Nat → Bool := streamI 1 p s9_1 d10_1 t10_1 s10_1 colsGL
private theorem c10_1_0 : rangeCheck 0 2 f10_1 = true := by decide +kernel
private theorem h10_1 : StepInput 1 p s9_1 d10_1 t10_1 s10_1 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_1_0 (by omega) (by omega)
private def d11_1 : Vec := f5Fixture 11 1 11
private def t11_1 : Vec := f5Fixture 12 1 11
private def s11_1 : Vec := f5Fixture 10 1 11
private def f11_1 : Nat → Bool := streamI 1 p s10_1 d11_1 t11_1 s11_1 cols0
private theorem c11_1_0 : rangeCheck 0 2 f11_1 = true := by decide +kernel
private theorem h11_1 : StepInput 1 p s10_1 d11_1 t11_1 s11_1 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_1_0 (by omega) (by omega)
private def sums_1 : Vec := f5Fixture 13 1 0
private theorem rr_1_0 : rangeCheck 0 2 (fun z => rootRowOK z a s11_1 sums_1) = true := by decide +kernel
private theorem root_1 : rootRaw 1 p a s11_1 = 9727681590020186349439 := by
  rw [root_rows 1 p a s11_1 sums_1 (fun z hz => checked_range rr_1_0 (by omega) (by omega))]; decide +kernel
private theorem rm_1_0 : rangeCheck 0 2 (fun z => rowMaxOK z (s5_1.getD z 0)) = true := by decide +kernel
private theorem lo6val_1 : lower6Raw 1 p s5_1 = f5PredLo6 1 := by decide +kernel
private theorem state5_1 : f5State5 1 = matrix 1 s5_1 := by
  have ok := setup67.down (by decide : 1 ≤ 67)
  have hp : WeightsCorrect 1 (bins 16 1) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 1 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 1 s0_1 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_1_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 1 ≤ 113) _ _ p s0_1 d1_1 t1_1 s1_1 colsGL hp hkGL h1_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s1_1 d2_1 t2_1 s2_1 colsGL hp hkGL h2_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s2_1 d3_1 t3_1 s3_1 colsGL hp hkGL h3_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s3_1 d4_1 t4_1 s4_1 colsGL hp hkGL h4_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s4_1 d5_1 t5_1 s5_1 colsGL hp hkGL h5_1]
theorem lower6_1 (pick : Nat → Nat) (hpick : ∀ z ≤ 1, pick z ≤ z) :
    round (sum (1 + 1) fun z => read (bins 16 1) 1 z * read (f5State5 1) z (pick z)) ≤ f5PredLo6 1 := by
  have ok := setup67.down (by decide : 1 ≤ 67)
  rw [state5_1]
  exact (lower6_bound p s5_1 ok.weights (fun z hz => checked_range rm_1_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_1
theorem replay_1 : f5Inside 1 = f5Predicted 1 := by
  have ok := setup67.down (by decide : 1 ≤ 67)
  have hp : WeightsCorrect 1 (bins 16 1) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 1 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 1 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 1 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_1]
  rw [mat_step (by decide : 1 ≤ 113) _ _ p s5_1 d6_1 t6_1 s6_1 colsG hp hkG h6_1]; simp only [iterate]
  rw [mat_step (by decide : 1 ≤ 113) _ _ p s6_1 d7_1 t7_1 s7_1 colsGL hp hkGL h7_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s7_1 d8_1 t8_1 s8_1 colsGL hp hkGL h8_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s8_1 d9_1 t9_1 s9_1 colsGL hp hkGL h9_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s9_1 d10_1 t10_1 s10_1 colsGL hp hkGL h10_1,
      mat_step (by decide : 1 ≤ 113) _ _ p s10_1 d11_1 t11_1 s11_1 cols0 hp hk0 h11_1]
  exact ((root_correct p a s11_1 ok.weights ok.initial).trans root_1).trans (by decide +kernel)
end Q1

section Q2
private def s0_2 : Vec := f5Fixture 10 2 0
private theorem st_2_0 : rangeCheck 0 3 (fun z => fastStartOK z (s0_2.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_2 : Vec := f5Fixture 11 2 1
private def t1_2 : Vec := f5Fixture 12 2 1
private def s1_2 : Vec := f5Fixture 10 2 1
private def f1_2 : Nat → Bool := streamI 2 p s0_2 d1_2 t1_2 s1_2 colsGL
private theorem c1_2_0 : rangeCheck 0 3 f1_2 = true := by decide +kernel
private theorem h1_2 : StepInput 2 p s0_2 d1_2 t1_2 s1_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_2_0 (by omega) (by omega)
private def d2_2 : Vec := f5Fixture 11 2 2
private def t2_2 : Vec := f5Fixture 12 2 2
private def s2_2 : Vec := f5Fixture 10 2 2
private def f2_2 : Nat → Bool := streamI 2 p s1_2 d2_2 t2_2 s2_2 colsGL
private theorem c2_2_0 : rangeCheck 0 3 f2_2 = true := by decide +kernel
private theorem h2_2 : StepInput 2 p s1_2 d2_2 t2_2 s2_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_2_0 (by omega) (by omega)
private def d3_2 : Vec := f5Fixture 11 2 3
private def t3_2 : Vec := f5Fixture 12 2 3
private def s3_2 : Vec := f5Fixture 10 2 3
private def f3_2 : Nat → Bool := streamI 2 p s2_2 d3_2 t3_2 s3_2 colsGL
private theorem c3_2_0 : rangeCheck 0 3 f3_2 = true := by decide +kernel
private theorem h3_2 : StepInput 2 p s2_2 d3_2 t3_2 s3_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_2_0 (by omega) (by omega)
private def d4_2 : Vec := f5Fixture 11 2 4
private def t4_2 : Vec := f5Fixture 12 2 4
private def s4_2 : Vec := f5Fixture 10 2 4
private def f4_2 : Nat → Bool := streamI 2 p s3_2 d4_2 t4_2 s4_2 colsGL
private theorem c4_2_0 : rangeCheck 0 3 f4_2 = true := by decide +kernel
private theorem h4_2 : StepInput 2 p s3_2 d4_2 t4_2 s4_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_2_0 (by omega) (by omega)
private def d5_2 : Vec := f5Fixture 11 2 5
private def t5_2 : Vec := f5Fixture 12 2 5
private def s5_2 : Vec := f5Fixture 10 2 5
private def f5_2 : Nat → Bool := streamI 2 p s4_2 d5_2 t5_2 s5_2 colsGL
private theorem c5_2_0 : rangeCheck 0 3 f5_2 = true := by decide +kernel
private theorem h5_2 : StepInput 2 p s4_2 d5_2 t5_2 s5_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_2_0 (by omega) (by omega)
private def d6_2 : Vec := f5Fixture 11 2 6
private def t6_2 : Vec := f5Fixture 12 2 6
private def s6_2 : Vec := f5Fixture 10 2 6
private def f6_2 : Nat → Bool := streamI 2 p s5_2 d6_2 t6_2 s6_2 colsG
private theorem c6_2_0 : rangeCheck 0 3 f6_2 = true := by decide +kernel
private theorem h6_2 : StepInput 2 p s5_2 d6_2 t6_2 s6_2 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_2_0 (by omega) (by omega)
private def d7_2 : Vec := f5Fixture 11 2 7
private def t7_2 : Vec := f5Fixture 12 2 7
private def s7_2 : Vec := f5Fixture 10 2 7
private def f7_2 : Nat → Bool := streamI 2 p s6_2 d7_2 t7_2 s7_2 colsGL
private theorem c7_2_0 : rangeCheck 0 3 f7_2 = true := by decide +kernel
private theorem h7_2 : StepInput 2 p s6_2 d7_2 t7_2 s7_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_2_0 (by omega) (by omega)
private def d8_2 : Vec := f5Fixture 11 2 8
private def t8_2 : Vec := f5Fixture 12 2 8
private def s8_2 : Vec := f5Fixture 10 2 8
private def f8_2 : Nat → Bool := streamI 2 p s7_2 d8_2 t8_2 s8_2 colsGL
private theorem c8_2_0 : rangeCheck 0 3 f8_2 = true := by decide +kernel
private theorem h8_2 : StepInput 2 p s7_2 d8_2 t8_2 s8_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_2_0 (by omega) (by omega)
private def d9_2 : Vec := f5Fixture 11 2 9
private def t9_2 : Vec := f5Fixture 12 2 9
private def s9_2 : Vec := f5Fixture 10 2 9
private def f9_2 : Nat → Bool := streamI 2 p s8_2 d9_2 t9_2 s9_2 colsGL
private theorem c9_2_0 : rangeCheck 0 3 f9_2 = true := by decide +kernel
private theorem h9_2 : StepInput 2 p s8_2 d9_2 t9_2 s9_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_2_0 (by omega) (by omega)
private def d10_2 : Vec := f5Fixture 11 2 10
private def t10_2 : Vec := f5Fixture 12 2 10
private def s10_2 : Vec := f5Fixture 10 2 10
private def f10_2 : Nat → Bool := streamI 2 p s9_2 d10_2 t10_2 s10_2 colsGL
private theorem c10_2_0 : rangeCheck 0 3 f10_2 = true := by decide +kernel
private theorem h10_2 : StepInput 2 p s9_2 d10_2 t10_2 s10_2 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_2_0 (by omega) (by omega)
private def d11_2 : Vec := f5Fixture 11 2 11
private def t11_2 : Vec := f5Fixture 12 2 11
private def s11_2 : Vec := f5Fixture 10 2 11
private def f11_2 : Nat → Bool := streamI 2 p s10_2 d11_2 t11_2 s11_2 cols0
private theorem c11_2_0 : rangeCheck 0 3 f11_2 = true := by decide +kernel
private theorem h11_2 : StepInput 2 p s10_2 d11_2 t11_2 s11_2 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_2_0 (by omega) (by omega)
private def sums_2 : Vec := f5Fixture 13 2 0
private theorem rr_2_0 : rangeCheck 0 3 (fun z => rootRowOK z a s11_2 sums_2) = true := by decide +kernel
private theorem root_2 : rootRaw 2 p a s11_2 = 1564163516213073299997262964 := by
  rw [root_rows 2 p a s11_2 sums_2 (fun z hz => checked_range rr_2_0 (by omega) (by omega))]; decide +kernel
private theorem rm_2_0 : rangeCheck 0 3 (fun z => rowMaxOK z (s5_2.getD z 0)) = true := by decide +kernel
private theorem lo6val_2 : lower6Raw 2 p s5_2 = f5PredLo6 2 := by decide +kernel
private theorem state5_2 : f5State5 2 = matrix 2 s5_2 := by
  have ok := setup67.down (by decide : 2 ≤ 67)
  have hp : WeightsCorrect 2 (bins 16 2) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 2 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 2 s0_2 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_2_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 2 ≤ 113) _ _ p s0_2 d1_2 t1_2 s1_2 colsGL hp hkGL h1_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s1_2 d2_2 t2_2 s2_2 colsGL hp hkGL h2_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s2_2 d3_2 t3_2 s3_2 colsGL hp hkGL h3_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s3_2 d4_2 t4_2 s4_2 colsGL hp hkGL h4_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s4_2 d5_2 t5_2 s5_2 colsGL hp hkGL h5_2]
theorem lower6_2 (pick : Nat → Nat) (hpick : ∀ z ≤ 2, pick z ≤ z) :
    round (sum (2 + 1) fun z => read (bins 16 2) 2 z * read (f5State5 2) z (pick z)) ≤ f5PredLo6 2 := by
  have ok := setup67.down (by decide : 2 ≤ 67)
  rw [state5_2]
  exact (lower6_bound p s5_2 ok.weights (fun z hz => checked_range rm_2_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_2
theorem replay_2 : f5Inside 2 = f5Predicted 2 := by
  have ok := setup67.down (by decide : 2 ≤ 67)
  have hp : WeightsCorrect 2 (bins 16 2) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 2 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 2 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 2 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_2]
  rw [mat_step (by decide : 2 ≤ 113) _ _ p s5_2 d6_2 t6_2 s6_2 colsG hp hkG h6_2]; simp only [iterate]
  rw [mat_step (by decide : 2 ≤ 113) _ _ p s6_2 d7_2 t7_2 s7_2 colsGL hp hkGL h7_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s7_2 d8_2 t8_2 s8_2 colsGL hp hkGL h8_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s8_2 d9_2 t9_2 s9_2 colsGL hp hkGL h9_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s9_2 d10_2 t10_2 s10_2 colsGL hp hkGL h10_2,
      mat_step (by decide : 2 ≤ 113) _ _ p s10_2 d11_2 t11_2 s11_2 cols0 hp hk0 h11_2]
  exact ((root_correct p a s11_2 ok.weights ok.initial).trans root_2).trans (by decide +kernel)
end Q2

section Q3
private def s0_3 : Vec := f5Fixture 10 3 0
private theorem st_3_0 : rangeCheck 0 4 (fun z => fastStartOK z (s0_3.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_3 : Vec := f5Fixture 11 3 1
private def t1_3 : Vec := f5Fixture 12 3 1
private def s1_3 : Vec := f5Fixture 10 3 1
private def f1_3 : Nat → Bool := streamI 3 p s0_3 d1_3 t1_3 s1_3 colsGL
private theorem c1_3_0 : rangeCheck 0 4 f1_3 = true := by decide +kernel
private theorem h1_3 : StepInput 3 p s0_3 d1_3 t1_3 s1_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_3_0 (by omega) (by omega)
private def d2_3 : Vec := f5Fixture 11 3 2
private def t2_3 : Vec := f5Fixture 12 3 2
private def s2_3 : Vec := f5Fixture 10 3 2
private def f2_3 : Nat → Bool := streamI 3 p s1_3 d2_3 t2_3 s2_3 colsGL
private theorem c2_3_0 : rangeCheck 0 4 f2_3 = true := by decide +kernel
private theorem h2_3 : StepInput 3 p s1_3 d2_3 t2_3 s2_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_3_0 (by omega) (by omega)
private def d3_3 : Vec := f5Fixture 11 3 3
private def t3_3 : Vec := f5Fixture 12 3 3
private def s3_3 : Vec := f5Fixture 10 3 3
private def f3_3 : Nat → Bool := streamI 3 p s2_3 d3_3 t3_3 s3_3 colsGL
private theorem c3_3_0 : rangeCheck 0 4 f3_3 = true := by decide +kernel
private theorem h3_3 : StepInput 3 p s2_3 d3_3 t3_3 s3_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_3_0 (by omega) (by omega)
private def d4_3 : Vec := f5Fixture 11 3 4
private def t4_3 : Vec := f5Fixture 12 3 4
private def s4_3 : Vec := f5Fixture 10 3 4
private def f4_3 : Nat → Bool := streamI 3 p s3_3 d4_3 t4_3 s4_3 colsGL
private theorem c4_3_0 : rangeCheck 0 4 f4_3 = true := by decide +kernel
private theorem h4_3 : StepInput 3 p s3_3 d4_3 t4_3 s4_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_3_0 (by omega) (by omega)
private def d5_3 : Vec := f5Fixture 11 3 5
private def t5_3 : Vec := f5Fixture 12 3 5
private def s5_3 : Vec := f5Fixture 10 3 5
private def f5_3 : Nat → Bool := streamI 3 p s4_3 d5_3 t5_3 s5_3 colsGL
private theorem c5_3_0 : rangeCheck 0 4 f5_3 = true := by decide +kernel
private theorem h5_3 : StepInput 3 p s4_3 d5_3 t5_3 s5_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_3_0 (by omega) (by omega)
private def d6_3 : Vec := f5Fixture 11 3 6
private def t6_3 : Vec := f5Fixture 12 3 6
private def s6_3 : Vec := f5Fixture 10 3 6
private def f6_3 : Nat → Bool := streamI 3 p s5_3 d6_3 t6_3 s6_3 colsG
private theorem c6_3_0 : rangeCheck 0 4 f6_3 = true := by decide +kernel
private theorem h6_3 : StepInput 3 p s5_3 d6_3 t6_3 s6_3 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_3_0 (by omega) (by omega)
private def d7_3 : Vec := f5Fixture 11 3 7
private def t7_3 : Vec := f5Fixture 12 3 7
private def s7_3 : Vec := f5Fixture 10 3 7
private def f7_3 : Nat → Bool := streamI 3 p s6_3 d7_3 t7_3 s7_3 colsGL
private theorem c7_3_0 : rangeCheck 0 4 f7_3 = true := by decide +kernel
private theorem h7_3 : StepInput 3 p s6_3 d7_3 t7_3 s7_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_3_0 (by omega) (by omega)
private def d8_3 : Vec := f5Fixture 11 3 8
private def t8_3 : Vec := f5Fixture 12 3 8
private def s8_3 : Vec := f5Fixture 10 3 8
private def f8_3 : Nat → Bool := streamI 3 p s7_3 d8_3 t8_3 s8_3 colsGL
private theorem c8_3_0 : rangeCheck 0 4 f8_3 = true := by decide +kernel
private theorem h8_3 : StepInput 3 p s7_3 d8_3 t8_3 s8_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_3_0 (by omega) (by omega)
private def d9_3 : Vec := f5Fixture 11 3 9
private def t9_3 : Vec := f5Fixture 12 3 9
private def s9_3 : Vec := f5Fixture 10 3 9
private def f9_3 : Nat → Bool := streamI 3 p s8_3 d9_3 t9_3 s9_3 colsGL
private theorem c9_3_0 : rangeCheck 0 4 f9_3 = true := by decide +kernel
private theorem h9_3 : StepInput 3 p s8_3 d9_3 t9_3 s9_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_3_0 (by omega) (by omega)
private def d10_3 : Vec := f5Fixture 11 3 10
private def t10_3 : Vec := f5Fixture 12 3 10
private def s10_3 : Vec := f5Fixture 10 3 10
private def f10_3 : Nat → Bool := streamI 3 p s9_3 d10_3 t10_3 s10_3 colsGL
private theorem c10_3_0 : rangeCheck 0 4 f10_3 = true := by decide +kernel
private theorem h10_3 : StepInput 3 p s9_3 d10_3 t10_3 s10_3 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_3_0 (by omega) (by omega)
private def d11_3 : Vec := f5Fixture 11 3 11
private def t11_3 : Vec := f5Fixture 12 3 11
private def s11_3 : Vec := f5Fixture 10 3 11
private def f11_3 : Nat → Bool := streamI 3 p s10_3 d11_3 t11_3 s11_3 cols0
private theorem c11_3_0 : rangeCheck 0 4 f11_3 = true := by decide +kernel
private theorem h11_3 : StepInput 3 p s10_3 d11_3 t11_3 s11_3 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_3_0 (by omega) (by omega)
private def sums_3 : Vec := f5Fixture 13 3 0
private theorem rr_3_0 : rangeCheck 0 4 (fun z => rootRowOK z a s11_3 sums_3) = true := by decide +kernel
private theorem root_3 : rootRaw 3 p a s11_3 = 21096813945509271126855894136 := by
  rw [root_rows 3 p a s11_3 sums_3 (fun z hz => checked_range rr_3_0 (by omega) (by omega))]; decide +kernel
private theorem rm_3_0 : rangeCheck 0 4 (fun z => rowMaxOK z (s5_3.getD z 0)) = true := by decide +kernel
private theorem lo6val_3 : lower6Raw 3 p s5_3 = f5PredLo6 3 := by decide +kernel
private theorem state5_3 : f5State5 3 = matrix 3 s5_3 := by
  have ok := setup67.down (by decide : 3 ≤ 67)
  have hp : WeightsCorrect 3 (bins 16 3) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 3 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 3 s0_3 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_3_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 3 ≤ 113) _ _ p s0_3 d1_3 t1_3 s1_3 colsGL hp hkGL h1_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s1_3 d2_3 t2_3 s2_3 colsGL hp hkGL h2_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s2_3 d3_3 t3_3 s3_3 colsGL hp hkGL h3_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s3_3 d4_3 t4_3 s4_3 colsGL hp hkGL h4_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s4_3 d5_3 t5_3 s5_3 colsGL hp hkGL h5_3]
theorem lower6_3 (pick : Nat → Nat) (hpick : ∀ z ≤ 3, pick z ≤ z) :
    round (sum (3 + 1) fun z => read (bins 16 3) 3 z * read (f5State5 3) z (pick z)) ≤ f5PredLo6 3 := by
  have ok := setup67.down (by decide : 3 ≤ 67)
  rw [state5_3]
  exact (lower6_bound p s5_3 ok.weights (fun z hz => checked_range rm_3_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_3
theorem replay_3 : f5Inside 3 = f5Predicted 3 := by
  have ok := setup67.down (by decide : 3 ≤ 67)
  have hp : WeightsCorrect 3 (bins 16 3) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 3 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 3 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 3 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_3]
  rw [mat_step (by decide : 3 ≤ 113) _ _ p s5_3 d6_3 t6_3 s6_3 colsG hp hkG h6_3]; simp only [iterate]
  rw [mat_step (by decide : 3 ≤ 113) _ _ p s6_3 d7_3 t7_3 s7_3 colsGL hp hkGL h7_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s7_3 d8_3 t8_3 s8_3 colsGL hp hkGL h8_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s8_3 d9_3 t9_3 s9_3 colsGL hp hkGL h9_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s9_3 d10_3 t10_3 s10_3 colsGL hp hkGL h10_3,
      mat_step (by decide : 3 ≤ 113) _ _ p s10_3 d11_3 t11_3 s11_3 cols0 hp hk0 h11_3]
  exact ((root_correct p a s11_3 ok.weights ok.initial).trans root_3).trans (by decide +kernel)
end Q3

section Q4
private def s0_4 : Vec := f5Fixture 10 4 0
private theorem st_4_0 : rangeCheck 0 5 (fun z => fastStartOK z (s0_4.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_4 : Vec := f5Fixture 11 4 1
private def t1_4 : Vec := f5Fixture 12 4 1
private def s1_4 : Vec := f5Fixture 10 4 1
private def f1_4 : Nat → Bool := streamI 4 p s0_4 d1_4 t1_4 s1_4 colsGL
private theorem c1_4_0 : rangeCheck 0 5 f1_4 = true := by decide +kernel
private theorem h1_4 : StepInput 4 p s0_4 d1_4 t1_4 s1_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_4_0 (by omega) (by omega)
private def d2_4 : Vec := f5Fixture 11 4 2
private def t2_4 : Vec := f5Fixture 12 4 2
private def s2_4 : Vec := f5Fixture 10 4 2
private def f2_4 : Nat → Bool := streamI 4 p s1_4 d2_4 t2_4 s2_4 colsGL
private theorem c2_4_0 : rangeCheck 0 5 f2_4 = true := by decide +kernel
private theorem h2_4 : StepInput 4 p s1_4 d2_4 t2_4 s2_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_4_0 (by omega) (by omega)
private def d3_4 : Vec := f5Fixture 11 4 3
private def t3_4 : Vec := f5Fixture 12 4 3
private def s3_4 : Vec := f5Fixture 10 4 3
private def f3_4 : Nat → Bool := streamI 4 p s2_4 d3_4 t3_4 s3_4 colsGL
private theorem c3_4_0 : rangeCheck 0 5 f3_4 = true := by decide +kernel
private theorem h3_4 : StepInput 4 p s2_4 d3_4 t3_4 s3_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_4_0 (by omega) (by omega)
private def d4_4 : Vec := f5Fixture 11 4 4
private def t4_4 : Vec := f5Fixture 12 4 4
private def s4_4 : Vec := f5Fixture 10 4 4
private def f4_4 : Nat → Bool := streamI 4 p s3_4 d4_4 t4_4 s4_4 colsGL
private theorem c4_4_0 : rangeCheck 0 5 f4_4 = true := by decide +kernel
private theorem h4_4 : StepInput 4 p s3_4 d4_4 t4_4 s4_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_4_0 (by omega) (by omega)
private def d5_4 : Vec := f5Fixture 11 4 5
private def t5_4 : Vec := f5Fixture 12 4 5
private def s5_4 : Vec := f5Fixture 10 4 5
private def f5_4 : Nat → Bool := streamI 4 p s4_4 d5_4 t5_4 s5_4 colsGL
private theorem c5_4_0 : rangeCheck 0 5 f5_4 = true := by decide +kernel
private theorem h5_4 : StepInput 4 p s4_4 d5_4 t5_4 s5_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_4_0 (by omega) (by omega)
private def d6_4 : Vec := f5Fixture 11 4 6
private def t6_4 : Vec := f5Fixture 12 4 6
private def s6_4 : Vec := f5Fixture 10 4 6
private def f6_4 : Nat → Bool := streamI 4 p s5_4 d6_4 t6_4 s6_4 colsG
private theorem c6_4_0 : rangeCheck 0 5 f6_4 = true := by decide +kernel
private theorem h6_4 : StepInput 4 p s5_4 d6_4 t6_4 s6_4 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_4_0 (by omega) (by omega)
private def d7_4 : Vec := f5Fixture 11 4 7
private def t7_4 : Vec := f5Fixture 12 4 7
private def s7_4 : Vec := f5Fixture 10 4 7
private def f7_4 : Nat → Bool := streamI 4 p s6_4 d7_4 t7_4 s7_4 colsGL
private theorem c7_4_0 : rangeCheck 0 5 f7_4 = true := by decide +kernel
private theorem h7_4 : StepInput 4 p s6_4 d7_4 t7_4 s7_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_4_0 (by omega) (by omega)
private def d8_4 : Vec := f5Fixture 11 4 8
private def t8_4 : Vec := f5Fixture 12 4 8
private def s8_4 : Vec := f5Fixture 10 4 8
private def f8_4 : Nat → Bool := streamI 4 p s7_4 d8_4 t8_4 s8_4 colsGL
private theorem c8_4_0 : rangeCheck 0 5 f8_4 = true := by decide +kernel
private theorem h8_4 : StepInput 4 p s7_4 d8_4 t8_4 s8_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_4_0 (by omega) (by omega)
private def d9_4 : Vec := f5Fixture 11 4 9
private def t9_4 : Vec := f5Fixture 12 4 9
private def s9_4 : Vec := f5Fixture 10 4 9
private def f9_4 : Nat → Bool := streamI 4 p s8_4 d9_4 t9_4 s9_4 colsGL
private theorem c9_4_0 : rangeCheck 0 5 f9_4 = true := by decide +kernel
private theorem h9_4 : StepInput 4 p s8_4 d9_4 t9_4 s9_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_4_0 (by omega) (by omega)
private def d10_4 : Vec := f5Fixture 11 4 10
private def t10_4 : Vec := f5Fixture 12 4 10
private def s10_4 : Vec := f5Fixture 10 4 10
private def f10_4 : Nat → Bool := streamI 4 p s9_4 d10_4 t10_4 s10_4 colsGL
private theorem c10_4_0 : rangeCheck 0 5 f10_4 = true := by decide +kernel
private theorem h10_4 : StepInput 4 p s9_4 d10_4 t10_4 s10_4 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_4_0 (by omega) (by omega)
private def d11_4 : Vec := f5Fixture 11 4 11
private def t11_4 : Vec := f5Fixture 12 4 11
private def s11_4 : Vec := f5Fixture 10 4 11
private def f11_4 : Nat → Bool := streamI 4 p s10_4 d11_4 t11_4 s11_4 cols0
private theorem c11_4_0 : rangeCheck 0 5 f11_4 = true := by decide +kernel
private theorem h11_4 : StepInput 4 p s10_4 d11_4 t11_4 s11_4 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_4_0 (by omega) (by omega)
private def sums_4 : Vec := f5Fixture 13 4 0
private theorem rr_4_0 : rangeCheck 0 5 (fun z => rootRowOK z a s11_4 sums_4) = true := by decide +kernel
private theorem root_4 : rootRaw 4 p a s11_4 = 153068138638275619911355490149 := by
  rw [root_rows 4 p a s11_4 sums_4 (fun z hz => checked_range rr_4_0 (by omega) (by omega))]; decide +kernel
private theorem rm_4_0 : rangeCheck 0 5 (fun z => rowMaxOK z (s5_4.getD z 0)) = true := by decide +kernel
private theorem lo6val_4 : lower6Raw 4 p s5_4 = f5PredLo6 4 := by decide +kernel
private theorem state5_4 : f5State5 4 = matrix 4 s5_4 := by
  have ok := setup67.down (by decide : 4 ≤ 67)
  have hp : WeightsCorrect 4 (bins 16 4) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 4 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 4 s0_4 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_4_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 4 ≤ 113) _ _ p s0_4 d1_4 t1_4 s1_4 colsGL hp hkGL h1_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s1_4 d2_4 t2_4 s2_4 colsGL hp hkGL h2_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s2_4 d3_4 t3_4 s3_4 colsGL hp hkGL h3_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s3_4 d4_4 t4_4 s4_4 colsGL hp hkGL h4_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s4_4 d5_4 t5_4 s5_4 colsGL hp hkGL h5_4]
theorem lower6_4 (pick : Nat → Nat) (hpick : ∀ z ≤ 4, pick z ≤ z) :
    round (sum (4 + 1) fun z => read (bins 16 4) 4 z * read (f5State5 4) z (pick z)) ≤ f5PredLo6 4 := by
  have ok := setup67.down (by decide : 4 ≤ 67)
  rw [state5_4]
  exact (lower6_bound p s5_4 ok.weights (fun z hz => checked_range rm_4_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_4
theorem replay_4 : f5Inside 4 = f5Predicted 4 := by
  have ok := setup67.down (by decide : 4 ≤ 67)
  have hp : WeightsCorrect 4 (bins 16 4) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 4 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 4 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 4 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_4]
  rw [mat_step (by decide : 4 ≤ 113) _ _ p s5_4 d6_4 t6_4 s6_4 colsG hp hkG h6_4]; simp only [iterate]
  rw [mat_step (by decide : 4 ≤ 113) _ _ p s6_4 d7_4 t7_4 s7_4 colsGL hp hkGL h7_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s7_4 d8_4 t8_4 s8_4 colsGL hp hkGL h8_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s8_4 d9_4 t9_4 s9_4 colsGL hp hkGL h9_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s9_4 d10_4 t10_4 s10_4 colsGL hp hkGL h10_4,
      mat_step (by decide : 4 ≤ 113) _ _ p s10_4 d11_4 t11_4 s11_4 cols0 hp hk0 h11_4]
  exact ((root_correct p a s11_4 ok.weights ok.initial).trans root_4).trans (by decide +kernel)
end Q4

section Q5
private def s0_5 : Vec := f5Fixture 10 5 0
private theorem st_5_0 : rangeCheck 0 6 (fun z => fastStartOK z (s0_5.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_5 : Vec := f5Fixture 11 5 1
private def t1_5 : Vec := f5Fixture 12 5 1
private def s1_5 : Vec := f5Fixture 10 5 1
private def f1_5 : Nat → Bool := streamI 5 p s0_5 d1_5 t1_5 s1_5 colsGL
private theorem c1_5_0 : rangeCheck 0 6 f1_5 = true := by decide +kernel
private theorem h1_5 : StepInput 5 p s0_5 d1_5 t1_5 s1_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_5_0 (by omega) (by omega)
private def d2_5 : Vec := f5Fixture 11 5 2
private def t2_5 : Vec := f5Fixture 12 5 2
private def s2_5 : Vec := f5Fixture 10 5 2
private def f2_5 : Nat → Bool := streamI 5 p s1_5 d2_5 t2_5 s2_5 colsGL
private theorem c2_5_0 : rangeCheck 0 6 f2_5 = true := by decide +kernel
private theorem h2_5 : StepInput 5 p s1_5 d2_5 t2_5 s2_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_5_0 (by omega) (by omega)
private def d3_5 : Vec := f5Fixture 11 5 3
private def t3_5 : Vec := f5Fixture 12 5 3
private def s3_5 : Vec := f5Fixture 10 5 3
private def f3_5 : Nat → Bool := streamI 5 p s2_5 d3_5 t3_5 s3_5 colsGL
private theorem c3_5_0 : rangeCheck 0 6 f3_5 = true := by decide +kernel
private theorem h3_5 : StepInput 5 p s2_5 d3_5 t3_5 s3_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_5_0 (by omega) (by omega)
private def d4_5 : Vec := f5Fixture 11 5 4
private def t4_5 : Vec := f5Fixture 12 5 4
private def s4_5 : Vec := f5Fixture 10 5 4
private def f4_5 : Nat → Bool := streamI 5 p s3_5 d4_5 t4_5 s4_5 colsGL
private theorem c4_5_0 : rangeCheck 0 6 f4_5 = true := by decide +kernel
private theorem h4_5 : StepInput 5 p s3_5 d4_5 t4_5 s4_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_5_0 (by omega) (by omega)
private def d5_5 : Vec := f5Fixture 11 5 5
private def t5_5 : Vec := f5Fixture 12 5 5
private def s5_5 : Vec := f5Fixture 10 5 5
private def f5_5 : Nat → Bool := streamI 5 p s4_5 d5_5 t5_5 s5_5 colsGL
private theorem c5_5_0 : rangeCheck 0 6 f5_5 = true := by decide +kernel
private theorem h5_5 : StepInput 5 p s4_5 d5_5 t5_5 s5_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_5_0 (by omega) (by omega)
private def d6_5 : Vec := f5Fixture 11 5 6
private def t6_5 : Vec := f5Fixture 12 5 6
private def s6_5 : Vec := f5Fixture 10 5 6
private def f6_5 : Nat → Bool := streamI 5 p s5_5 d6_5 t6_5 s6_5 colsG
private theorem c6_5_0 : rangeCheck 0 6 f6_5 = true := by decide +kernel
private theorem h6_5 : StepInput 5 p s5_5 d6_5 t6_5 s6_5 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_5_0 (by omega) (by omega)
private def d7_5 : Vec := f5Fixture 11 5 7
private def t7_5 : Vec := f5Fixture 12 5 7
private def s7_5 : Vec := f5Fixture 10 5 7
private def f7_5 : Nat → Bool := streamI 5 p s6_5 d7_5 t7_5 s7_5 colsGL
private theorem c7_5_0 : rangeCheck 0 6 f7_5 = true := by decide +kernel
private theorem h7_5 : StepInput 5 p s6_5 d7_5 t7_5 s7_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_5_0 (by omega) (by omega)
private def d8_5 : Vec := f5Fixture 11 5 8
private def t8_5 : Vec := f5Fixture 12 5 8
private def s8_5 : Vec := f5Fixture 10 5 8
private def f8_5 : Nat → Bool := streamI 5 p s7_5 d8_5 t8_5 s8_5 colsGL
private theorem c8_5_0 : rangeCheck 0 6 f8_5 = true := by decide +kernel
private theorem h8_5 : StepInput 5 p s7_5 d8_5 t8_5 s8_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_5_0 (by omega) (by omega)
private def d9_5 : Vec := f5Fixture 11 5 9
private def t9_5 : Vec := f5Fixture 12 5 9
private def s9_5 : Vec := f5Fixture 10 5 9
private def f9_5 : Nat → Bool := streamI 5 p s8_5 d9_5 t9_5 s9_5 colsGL
private theorem c9_5_0 : rangeCheck 0 6 f9_5 = true := by decide +kernel
private theorem h9_5 : StepInput 5 p s8_5 d9_5 t9_5 s9_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_5_0 (by omega) (by omega)
private def d10_5 : Vec := f5Fixture 11 5 10
private def t10_5 : Vec := f5Fixture 12 5 10
private def s10_5 : Vec := f5Fixture 10 5 10
private def f10_5 : Nat → Bool := streamI 5 p s9_5 d10_5 t10_5 s10_5 colsGL
private theorem c10_5_0 : rangeCheck 0 6 f10_5 = true := by decide +kernel
private theorem h10_5 : StepInput 5 p s9_5 d10_5 t10_5 s10_5 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_5_0 (by omega) (by omega)
private def d11_5 : Vec := f5Fixture 11 5 11
private def t11_5 : Vec := f5Fixture 12 5 11
private def s11_5 : Vec := f5Fixture 10 5 11
private def f11_5 : Nat → Bool := streamI 5 p s10_5 d11_5 t11_5 s11_5 cols0
private theorem c11_5_0 : rangeCheck 0 6 f11_5 = true := by decide +kernel
private theorem h11_5 : StepInput 5 p s10_5 d11_5 t11_5 s11_5 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_5_0 (by omega) (by omega)
private def sums_5 : Vec := f5Fixture 13 5 0
private theorem rr_5_0 : rangeCheck 0 6 (fun z => rootRowOK z a s11_5 sums_5) = true := by decide +kernel
private theorem root_5 : rootRaw 5 p a s11_5 = 798959805644791529628580015586 := by
  rw [root_rows 5 p a s11_5 sums_5 (fun z hz => checked_range rr_5_0 (by omega) (by omega))]; decide +kernel
private theorem rm_5_0 : rangeCheck 0 6 (fun z => rowMaxOK z (s5_5.getD z 0)) = true := by decide +kernel
private theorem lo6val_5 : lower6Raw 5 p s5_5 = f5PredLo6 5 := by decide +kernel
private theorem state5_5 : f5State5 5 = matrix 5 s5_5 := by
  have ok := setup67.down (by decide : 5 ≤ 67)
  have hp : WeightsCorrect 5 (bins 16 5) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 5 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 5 s0_5 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_5_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 5 ≤ 113) _ _ p s0_5 d1_5 t1_5 s1_5 colsGL hp hkGL h1_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s1_5 d2_5 t2_5 s2_5 colsGL hp hkGL h2_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s2_5 d3_5 t3_5 s3_5 colsGL hp hkGL h3_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s3_5 d4_5 t4_5 s4_5 colsGL hp hkGL h4_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s4_5 d5_5 t5_5 s5_5 colsGL hp hkGL h5_5]
theorem lower6_5 (pick : Nat → Nat) (hpick : ∀ z ≤ 5, pick z ≤ z) :
    round (sum (5 + 1) fun z => read (bins 16 5) 5 z * read (f5State5 5) z (pick z)) ≤ f5PredLo6 5 := by
  have ok := setup67.down (by decide : 5 ≤ 67)
  rw [state5_5]
  exact (lower6_bound p s5_5 ok.weights (fun z hz => checked_range rm_5_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_5
theorem replay_5 : f5Inside 5 = f5Predicted 5 := by
  have ok := setup67.down (by decide : 5 ≤ 67)
  have hp : WeightsCorrect 5 (bins 16 5) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 5 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 5 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 5 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_5]
  rw [mat_step (by decide : 5 ≤ 113) _ _ p s5_5 d6_5 t6_5 s6_5 colsG hp hkG h6_5]; simp only [iterate]
  rw [mat_step (by decide : 5 ≤ 113) _ _ p s6_5 d7_5 t7_5 s7_5 colsGL hp hkGL h7_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s7_5 d8_5 t8_5 s8_5 colsGL hp hkGL h8_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s8_5 d9_5 t9_5 s9_5 colsGL hp hkGL h9_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s9_5 d10_5 t10_5 s10_5 colsGL hp hkGL h10_5,
      mat_step (by decide : 5 ≤ 113) _ _ p s10_5 d11_5 t11_5 s11_5 cols0 hp hk0 h11_5]
  exact ((root_correct p a s11_5 ok.weights ok.initial).trans root_5).trans (by decide +kernel)
end Q5

section Q6
private def s0_6 : Vec := f5Fixture 10 6 0
private theorem st_6_0 : rangeCheck 0 7 (fun z => fastStartOK z (s0_6.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_6 : Vec := f5Fixture 11 6 1
private def t1_6 : Vec := f5Fixture 12 6 1
private def s1_6 : Vec := f5Fixture 10 6 1
private def f1_6 : Nat → Bool := streamI 6 p s0_6 d1_6 t1_6 s1_6 colsGL
private theorem c1_6_0 : rangeCheck 0 7 f1_6 = true := by decide +kernel
private theorem h1_6 : StepInput 6 p s0_6 d1_6 t1_6 s1_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_6_0 (by omega) (by omega)
private def d2_6 : Vec := f5Fixture 11 6 2
private def t2_6 : Vec := f5Fixture 12 6 2
private def s2_6 : Vec := f5Fixture 10 6 2
private def f2_6 : Nat → Bool := streamI 6 p s1_6 d2_6 t2_6 s2_6 colsGL
private theorem c2_6_0 : rangeCheck 0 7 f2_6 = true := by decide +kernel
private theorem h2_6 : StepInput 6 p s1_6 d2_6 t2_6 s2_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_6_0 (by omega) (by omega)
private def d3_6 : Vec := f5Fixture 11 6 3
private def t3_6 : Vec := f5Fixture 12 6 3
private def s3_6 : Vec := f5Fixture 10 6 3
private def f3_6 : Nat → Bool := streamI 6 p s2_6 d3_6 t3_6 s3_6 colsGL
private theorem c3_6_0 : rangeCheck 0 7 f3_6 = true := by decide +kernel
private theorem h3_6 : StepInput 6 p s2_6 d3_6 t3_6 s3_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_6_0 (by omega) (by omega)
private def d4_6 : Vec := f5Fixture 11 6 4
private def t4_6 : Vec := f5Fixture 12 6 4
private def s4_6 : Vec := f5Fixture 10 6 4
private def f4_6 : Nat → Bool := streamI 6 p s3_6 d4_6 t4_6 s4_6 colsGL
private theorem c4_6_0 : rangeCheck 0 7 f4_6 = true := by decide +kernel
private theorem h4_6 : StepInput 6 p s3_6 d4_6 t4_6 s4_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_6_0 (by omega) (by omega)
private def d5_6 : Vec := f5Fixture 11 6 5
private def t5_6 : Vec := f5Fixture 12 6 5
private def s5_6 : Vec := f5Fixture 10 6 5
private def f5_6 : Nat → Bool := streamI 6 p s4_6 d5_6 t5_6 s5_6 colsGL
private theorem c5_6_0 : rangeCheck 0 7 f5_6 = true := by decide +kernel
private theorem h5_6 : StepInput 6 p s4_6 d5_6 t5_6 s5_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_6_0 (by omega) (by omega)
private def d6_6 : Vec := f5Fixture 11 6 6
private def t6_6 : Vec := f5Fixture 12 6 6
private def s6_6 : Vec := f5Fixture 10 6 6
private def f6_6 : Nat → Bool := streamI 6 p s5_6 d6_6 t6_6 s6_6 colsG
private theorem c6_6_0 : rangeCheck 0 7 f6_6 = true := by decide +kernel
private theorem h6_6 : StepInput 6 p s5_6 d6_6 t6_6 s6_6 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_6_0 (by omega) (by omega)
private def d7_6 : Vec := f5Fixture 11 6 7
private def t7_6 : Vec := f5Fixture 12 6 7
private def s7_6 : Vec := f5Fixture 10 6 7
private def f7_6 : Nat → Bool := streamI 6 p s6_6 d7_6 t7_6 s7_6 colsGL
private theorem c7_6_0 : rangeCheck 0 7 f7_6 = true := by decide +kernel
private theorem h7_6 : StepInput 6 p s6_6 d7_6 t7_6 s7_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_6_0 (by omega) (by omega)
private def d8_6 : Vec := f5Fixture 11 6 8
private def t8_6 : Vec := f5Fixture 12 6 8
private def s8_6 : Vec := f5Fixture 10 6 8
private def f8_6 : Nat → Bool := streamI 6 p s7_6 d8_6 t8_6 s8_6 colsGL
private theorem c8_6_0 : rangeCheck 0 7 f8_6 = true := by decide +kernel
private theorem h8_6 : StepInput 6 p s7_6 d8_6 t8_6 s8_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_6_0 (by omega) (by omega)
private def d9_6 : Vec := f5Fixture 11 6 9
private def t9_6 : Vec := f5Fixture 12 6 9
private def s9_6 : Vec := f5Fixture 10 6 9
private def f9_6 : Nat → Bool := streamI 6 p s8_6 d9_6 t9_6 s9_6 colsGL
private theorem c9_6_0 : rangeCheck 0 7 f9_6 = true := by decide +kernel
private theorem h9_6 : StepInput 6 p s8_6 d9_6 t9_6 s9_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_6_0 (by omega) (by omega)
private def d10_6 : Vec := f5Fixture 11 6 10
private def t10_6 : Vec := f5Fixture 12 6 10
private def s10_6 : Vec := f5Fixture 10 6 10
private def f10_6 : Nat → Bool := streamI 6 p s9_6 d10_6 t10_6 s10_6 colsGL
private theorem c10_6_0 : rangeCheck 0 7 f10_6 = true := by decide +kernel
private theorem h10_6 : StepInput 6 p s9_6 d10_6 t10_6 s10_6 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_6_0 (by omega) (by omega)
private def d11_6 : Vec := f5Fixture 11 6 11
private def t11_6 : Vec := f5Fixture 12 6 11
private def s11_6 : Vec := f5Fixture 10 6 11
private def f11_6 : Nat → Bool := streamI 6 p s10_6 d11_6 t11_6 s11_6 cols0
private theorem c11_6_0 : rangeCheck 0 7 f11_6 = true := by decide +kernel
private theorem h11_6 : StepInput 6 p s10_6 d11_6 t11_6 s11_6 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_6_0 (by omega) (by omega)
private def sums_6 : Vec := f5Fixture 13 6 0
private theorem rr_6_0 : rangeCheck 0 7 (fun z => rootRowOK z a s11_6 sums_6) = true := by decide +kernel
private theorem root_6 : rootRaw 6 p a s11_6 = 3364407197010199338234004818302 := by
  rw [root_rows 6 p a s11_6 sums_6 (fun z hz => checked_range rr_6_0 (by omega) (by omega))]; decide +kernel
private theorem rm_6_0 : rangeCheck 0 7 (fun z => rowMaxOK z (s5_6.getD z 0)) = true := by decide +kernel
private theorem lo6val_6 : lower6Raw 6 p s5_6 = f5PredLo6 6 := by decide +kernel
private theorem state5_6 : f5State5 6 = matrix 6 s5_6 := by
  have ok := setup67.down (by decide : 6 ≤ 67)
  have hp : WeightsCorrect 6 (bins 16 6) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 6 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 6 s0_6 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_6_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 6 ≤ 113) _ _ p s0_6 d1_6 t1_6 s1_6 colsGL hp hkGL h1_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s1_6 d2_6 t2_6 s2_6 colsGL hp hkGL h2_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s2_6 d3_6 t3_6 s3_6 colsGL hp hkGL h3_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s3_6 d4_6 t4_6 s4_6 colsGL hp hkGL h4_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s4_6 d5_6 t5_6 s5_6 colsGL hp hkGL h5_6]
theorem lower6_6 (pick : Nat → Nat) (hpick : ∀ z ≤ 6, pick z ≤ z) :
    round (sum (6 + 1) fun z => read (bins 16 6) 6 z * read (f5State5 6) z (pick z)) ≤ f5PredLo6 6 := by
  have ok := setup67.down (by decide : 6 ≤ 67)
  rw [state5_6]
  exact (lower6_bound p s5_6 ok.weights (fun z hz => checked_range rm_6_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_6
theorem replay_6 : f5Inside 6 = f5Predicted 6 := by
  have ok := setup67.down (by decide : 6 ≤ 67)
  have hp : WeightsCorrect 6 (bins 16 6) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 6 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 6 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 6 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_6]
  rw [mat_step (by decide : 6 ≤ 113) _ _ p s5_6 d6_6 t6_6 s6_6 colsG hp hkG h6_6]; simp only [iterate]
  rw [mat_step (by decide : 6 ≤ 113) _ _ p s6_6 d7_6 t7_6 s7_6 colsGL hp hkGL h7_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s7_6 d8_6 t8_6 s8_6 colsGL hp hkGL h8_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s8_6 d9_6 t9_6 s9_6 colsGL hp hkGL h9_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s9_6 d10_6 t10_6 s10_6 colsGL hp hkGL h10_6,
      mat_step (by decide : 6 ≤ 113) _ _ p s10_6 d11_6 t11_6 s11_6 cols0 hp hk0 h11_6]
  exact ((root_correct p a s11_6 ok.weights ok.initial).trans root_6).trans (by decide +kernel)
end Q6

section Q7
private def s0_7 : Vec := f5Fixture 10 7 0
private theorem st_7_0 : rangeCheck 0 8 (fun z => fastStartOK z (s0_7.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_7 : Vec := f5Fixture 11 7 1
private def t1_7 : Vec := f5Fixture 12 7 1
private def s1_7 : Vec := f5Fixture 10 7 1
private def f1_7 : Nat → Bool := streamI 7 p s0_7 d1_7 t1_7 s1_7 colsGL
private theorem c1_7_0 : rangeCheck 0 8 f1_7 = true := by decide +kernel
private theorem h1_7 : StepInput 7 p s0_7 d1_7 t1_7 s1_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_7_0 (by omega) (by omega)
private def d2_7 : Vec := f5Fixture 11 7 2
private def t2_7 : Vec := f5Fixture 12 7 2
private def s2_7 : Vec := f5Fixture 10 7 2
private def f2_7 : Nat → Bool := streamI 7 p s1_7 d2_7 t2_7 s2_7 colsGL
private theorem c2_7_0 : rangeCheck 0 8 f2_7 = true := by decide +kernel
private theorem h2_7 : StepInput 7 p s1_7 d2_7 t2_7 s2_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_7_0 (by omega) (by omega)
private def d3_7 : Vec := f5Fixture 11 7 3
private def t3_7 : Vec := f5Fixture 12 7 3
private def s3_7 : Vec := f5Fixture 10 7 3
private def f3_7 : Nat → Bool := streamI 7 p s2_7 d3_7 t3_7 s3_7 colsGL
private theorem c3_7_0 : rangeCheck 0 8 f3_7 = true := by decide +kernel
private theorem h3_7 : StepInput 7 p s2_7 d3_7 t3_7 s3_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_7_0 (by omega) (by omega)
private def d4_7 : Vec := f5Fixture 11 7 4
private def t4_7 : Vec := f5Fixture 12 7 4
private def s4_7 : Vec := f5Fixture 10 7 4
private def f4_7 : Nat → Bool := streamI 7 p s3_7 d4_7 t4_7 s4_7 colsGL
private theorem c4_7_0 : rangeCheck 0 8 f4_7 = true := by decide +kernel
private theorem h4_7 : StepInput 7 p s3_7 d4_7 t4_7 s4_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_7_0 (by omega) (by omega)
private def d5_7 : Vec := f5Fixture 11 7 5
private def t5_7 : Vec := f5Fixture 12 7 5
private def s5_7 : Vec := f5Fixture 10 7 5
private def f5_7 : Nat → Bool := streamI 7 p s4_7 d5_7 t5_7 s5_7 colsGL
private theorem c5_7_0 : rangeCheck 0 8 f5_7 = true := by decide +kernel
private theorem h5_7 : StepInput 7 p s4_7 d5_7 t5_7 s5_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_7_0 (by omega) (by omega)
private def d6_7 : Vec := f5Fixture 11 7 6
private def t6_7 : Vec := f5Fixture 12 7 6
private def s6_7 : Vec := f5Fixture 10 7 6
private def f6_7 : Nat → Bool := streamI 7 p s5_7 d6_7 t6_7 s6_7 colsG
private theorem c6_7_0 : rangeCheck 0 8 f6_7 = true := by decide +kernel
private theorem h6_7 : StepInput 7 p s5_7 d6_7 t6_7 s6_7 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_7_0 (by omega) (by omega)
private def d7_7 : Vec := f5Fixture 11 7 7
private def t7_7 : Vec := f5Fixture 12 7 7
private def s7_7 : Vec := f5Fixture 10 7 7
private def f7_7 : Nat → Bool := streamI 7 p s6_7 d7_7 t7_7 s7_7 colsGL
private theorem c7_7_0 : rangeCheck 0 8 f7_7 = true := by decide +kernel
private theorem h7_7 : StepInput 7 p s6_7 d7_7 t7_7 s7_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_7_0 (by omega) (by omega)
private def d8_7 : Vec := f5Fixture 11 7 8
private def t8_7 : Vec := f5Fixture 12 7 8
private def s8_7 : Vec := f5Fixture 10 7 8
private def f8_7 : Nat → Bool := streamI 7 p s7_7 d8_7 t8_7 s8_7 colsGL
private theorem c8_7_0 : rangeCheck 0 8 f8_7 = true := by decide +kernel
private theorem h8_7 : StepInput 7 p s7_7 d8_7 t8_7 s8_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_7_0 (by omega) (by omega)
private def d9_7 : Vec := f5Fixture 11 7 9
private def t9_7 : Vec := f5Fixture 12 7 9
private def s9_7 : Vec := f5Fixture 10 7 9
private def f9_7 : Nat → Bool := streamI 7 p s8_7 d9_7 t9_7 s9_7 colsGL
private theorem c9_7_0 : rangeCheck 0 8 f9_7 = true := by decide +kernel
private theorem h9_7 : StepInput 7 p s8_7 d9_7 t9_7 s9_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_7_0 (by omega) (by omega)
private def d10_7 : Vec := f5Fixture 11 7 10
private def t10_7 : Vec := f5Fixture 12 7 10
private def s10_7 : Vec := f5Fixture 10 7 10
private def f10_7 : Nat → Bool := streamI 7 p s9_7 d10_7 t10_7 s10_7 colsGL
private theorem c10_7_0 : rangeCheck 0 8 f10_7 = true := by decide +kernel
private theorem h10_7 : StepInput 7 p s9_7 d10_7 t10_7 s10_7 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_7_0 (by omega) (by omega)
private def d11_7 : Vec := f5Fixture 11 7 11
private def t11_7 : Vec := f5Fixture 12 7 11
private def s11_7 : Vec := f5Fixture 10 7 11
private def f11_7 : Nat → Bool := streamI 7 p s10_7 d11_7 t11_7 s11_7 cols0
private theorem c11_7_0 : rangeCheck 0 8 f11_7 = true := by decide +kernel
private theorem h11_7 : StepInput 7 p s10_7 d11_7 t11_7 s11_7 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_7_0 (by omega) (by omega)
private def sums_7 : Vec := f5Fixture 13 7 0
private theorem rr_7_0 : rangeCheck 0 8 (fun z => rootRowOK z a s11_7 sums_7) = true := by decide +kernel
private theorem root_7 : rootRaw 7 p a s11_7 = 12137189905606881476099818295388 := by
  rw [root_rows 7 p a s11_7 sums_7 (fun z hz => checked_range rr_7_0 (by omega) (by omega))]; decide +kernel
private theorem rm_7_0 : rangeCheck 0 8 (fun z => rowMaxOK z (s5_7.getD z 0)) = true := by decide +kernel
private theorem lo6val_7 : lower6Raw 7 p s5_7 = f5PredLo6 7 := by decide +kernel
private theorem state5_7 : f5State5 7 = matrix 7 s5_7 := by
  have ok := setup67.down (by decide : 7 ≤ 67)
  have hp : WeightsCorrect 7 (bins 16 7) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 7 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 7 s0_7 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_7_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 7 ≤ 113) _ _ p s0_7 d1_7 t1_7 s1_7 colsGL hp hkGL h1_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s1_7 d2_7 t2_7 s2_7 colsGL hp hkGL h2_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s2_7 d3_7 t3_7 s3_7 colsGL hp hkGL h3_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s3_7 d4_7 t4_7 s4_7 colsGL hp hkGL h4_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s4_7 d5_7 t5_7 s5_7 colsGL hp hkGL h5_7]
theorem lower6_7 (pick : Nat → Nat) (hpick : ∀ z ≤ 7, pick z ≤ z) :
    round (sum (7 + 1) fun z => read (bins 16 7) 7 z * read (f5State5 7) z (pick z)) ≤ f5PredLo6 7 := by
  have ok := setup67.down (by decide : 7 ≤ 67)
  rw [state5_7]
  exact (lower6_bound p s5_7 ok.weights (fun z hz => checked_range rm_7_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_7
theorem replay_7 : f5Inside 7 = f5Predicted 7 := by
  have ok := setup67.down (by decide : 7 ≤ 67)
  have hp : WeightsCorrect 7 (bins 16 7) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 7 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 7 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 7 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_7]
  rw [mat_step (by decide : 7 ≤ 113) _ _ p s5_7 d6_7 t6_7 s6_7 colsG hp hkG h6_7]; simp only [iterate]
  rw [mat_step (by decide : 7 ≤ 113) _ _ p s6_7 d7_7 t7_7 s7_7 colsGL hp hkGL h7_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s7_7 d8_7 t8_7 s8_7 colsGL hp hkGL h8_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s8_7 d9_7 t9_7 s9_7 colsGL hp hkGL h9_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s9_7 d10_7 t10_7 s10_7 colsGL hp hkGL h10_7,
      mat_step (by decide : 7 ≤ 113) _ _ p s10_7 d11_7 t11_7 s11_7 cols0 hp hk0 h11_7]
  exact ((root_correct p a s11_7 ok.weights ok.initial).trans root_7).trans (by decide +kernel)
end Q7

section Q8
private def s0_8 : Vec := f5Fixture 10 8 0
private theorem st_8_0 : rangeCheck 0 9 (fun z => fastStartOK z (s0_8.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_8 : Vec := f5Fixture 11 8 1
private def t1_8 : Vec := f5Fixture 12 8 1
private def s1_8 : Vec := f5Fixture 10 8 1
private def f1_8 : Nat → Bool := streamI 8 p s0_8 d1_8 t1_8 s1_8 colsGL
private theorem c1_8_0 : rangeCheck 0 9 f1_8 = true := by decide +kernel
private theorem h1_8 : StepInput 8 p s0_8 d1_8 t1_8 s1_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_8_0 (by omega) (by omega)
private def d2_8 : Vec := f5Fixture 11 8 2
private def t2_8 : Vec := f5Fixture 12 8 2
private def s2_8 : Vec := f5Fixture 10 8 2
private def f2_8 : Nat → Bool := streamI 8 p s1_8 d2_8 t2_8 s2_8 colsGL
private theorem c2_8_0 : rangeCheck 0 9 f2_8 = true := by decide +kernel
private theorem h2_8 : StepInput 8 p s1_8 d2_8 t2_8 s2_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_8_0 (by omega) (by omega)
private def d3_8 : Vec := f5Fixture 11 8 3
private def t3_8 : Vec := f5Fixture 12 8 3
private def s3_8 : Vec := f5Fixture 10 8 3
private def f3_8 : Nat → Bool := streamI 8 p s2_8 d3_8 t3_8 s3_8 colsGL
private theorem c3_8_0 : rangeCheck 0 9 f3_8 = true := by decide +kernel
private theorem h3_8 : StepInput 8 p s2_8 d3_8 t3_8 s3_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_8_0 (by omega) (by omega)
private def d4_8 : Vec := f5Fixture 11 8 4
private def t4_8 : Vec := f5Fixture 12 8 4
private def s4_8 : Vec := f5Fixture 10 8 4
private def f4_8 : Nat → Bool := streamI 8 p s3_8 d4_8 t4_8 s4_8 colsGL
private theorem c4_8_0 : rangeCheck 0 9 f4_8 = true := by decide +kernel
private theorem h4_8 : StepInput 8 p s3_8 d4_8 t4_8 s4_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_8_0 (by omega) (by omega)
private def d5_8 : Vec := f5Fixture 11 8 5
private def t5_8 : Vec := f5Fixture 12 8 5
private def s5_8 : Vec := f5Fixture 10 8 5
private def f5_8 : Nat → Bool := streamI 8 p s4_8 d5_8 t5_8 s5_8 colsGL
private theorem c5_8_0 : rangeCheck 0 9 f5_8 = true := by decide +kernel
private theorem h5_8 : StepInput 8 p s4_8 d5_8 t5_8 s5_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_8_0 (by omega) (by omega)
private def d6_8 : Vec := f5Fixture 11 8 6
private def t6_8 : Vec := f5Fixture 12 8 6
private def s6_8 : Vec := f5Fixture 10 8 6
private def f6_8 : Nat → Bool := streamI 8 p s5_8 d6_8 t6_8 s6_8 colsG
private theorem c6_8_0 : rangeCheck 0 9 f6_8 = true := by decide +kernel
private theorem h6_8 : StepInput 8 p s5_8 d6_8 t6_8 s6_8 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_8_0 (by omega) (by omega)
private def d7_8 : Vec := f5Fixture 11 8 7
private def t7_8 : Vec := f5Fixture 12 8 7
private def s7_8 : Vec := f5Fixture 10 8 7
private def f7_8 : Nat → Bool := streamI 8 p s6_8 d7_8 t7_8 s7_8 colsGL
private theorem c7_8_0 : rangeCheck 0 9 f7_8 = true := by decide +kernel
private theorem h7_8 : StepInput 8 p s6_8 d7_8 t7_8 s7_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_8_0 (by omega) (by omega)
private def d8_8 : Vec := f5Fixture 11 8 8
private def t8_8 : Vec := f5Fixture 12 8 8
private def s8_8 : Vec := f5Fixture 10 8 8
private def f8_8 : Nat → Bool := streamI 8 p s7_8 d8_8 t8_8 s8_8 colsGL
private theorem c8_8_0 : rangeCheck 0 9 f8_8 = true := by decide +kernel
private theorem h8_8 : StepInput 8 p s7_8 d8_8 t8_8 s8_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_8_0 (by omega) (by omega)
private def d9_8 : Vec := f5Fixture 11 8 9
private def t9_8 : Vec := f5Fixture 12 8 9
private def s9_8 : Vec := f5Fixture 10 8 9
private def f9_8 : Nat → Bool := streamI 8 p s8_8 d9_8 t9_8 s9_8 colsGL
private theorem c9_8_0 : rangeCheck 0 9 f9_8 = true := by decide +kernel
private theorem h9_8 : StepInput 8 p s8_8 d9_8 t9_8 s9_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_8_0 (by omega) (by omega)
private def d10_8 : Vec := f5Fixture 11 8 10
private def t10_8 : Vec := f5Fixture 12 8 10
private def s10_8 : Vec := f5Fixture 10 8 10
private def f10_8 : Nat → Bool := streamI 8 p s9_8 d10_8 t10_8 s10_8 colsGL
private theorem c10_8_0 : rangeCheck 0 9 f10_8 = true := by decide +kernel
private theorem h10_8 : StepInput 8 p s9_8 d10_8 t10_8 s10_8 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_8_0 (by omega) (by omega)
private def d11_8 : Vec := f5Fixture 11 8 11
private def t11_8 : Vec := f5Fixture 12 8 11
private def s11_8 : Vec := f5Fixture 10 8 11
private def f11_8 : Nat → Bool := streamI 8 p s10_8 d11_8 t11_8 s11_8 cols0
private theorem c11_8_0 : rangeCheck 0 9 f11_8 = true := by decide +kernel
private theorem h11_8 : StepInput 8 p s10_8 d11_8 t11_8 s11_8 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_8_0 (by omega) (by omega)
private def sums_8 : Vec := f5Fixture 13 8 0
private theorem rr_8_0 : rangeCheck 0 9 (fun z => rootRowOK z a s11_8 sums_8) = true := by decide +kernel
private theorem root_8 : rootRaw 8 p a s11_8 = 38898606788869576484972677297542 := by
  rw [root_rows 8 p a s11_8 sums_8 (fun z hz => checked_range rr_8_0 (by omega) (by omega))]; decide +kernel
private theorem rm_8_0 : rangeCheck 0 9 (fun z => rowMaxOK z (s5_8.getD z 0)) = true := by decide +kernel
private theorem lo6val_8 : lower6Raw 8 p s5_8 = f5PredLo6 8 := by decide +kernel
private theorem state5_8 : f5State5 8 = matrix 8 s5_8 := by
  have ok := setup67.down (by decide : 8 ≤ 67)
  have hp : WeightsCorrect 8 (bins 16 8) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 8 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 8 s0_8 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_8_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 8 ≤ 113) _ _ p s0_8 d1_8 t1_8 s1_8 colsGL hp hkGL h1_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s1_8 d2_8 t2_8 s2_8 colsGL hp hkGL h2_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s2_8 d3_8 t3_8 s3_8 colsGL hp hkGL h3_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s3_8 d4_8 t4_8 s4_8 colsGL hp hkGL h4_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s4_8 d5_8 t5_8 s5_8 colsGL hp hkGL h5_8]
theorem lower6_8 (pick : Nat → Nat) (hpick : ∀ z ≤ 8, pick z ≤ z) :
    round (sum (8 + 1) fun z => read (bins 16 8) 8 z * read (f5State5 8) z (pick z)) ≤ f5PredLo6 8 := by
  have ok := setup67.down (by decide : 8 ≤ 67)
  rw [state5_8]
  exact (lower6_bound p s5_8 ok.weights (fun z hz => checked_range rm_8_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_8
theorem replay_8 : f5Inside 8 = f5Predicted 8 := by
  have ok := setup67.down (by decide : 8 ≤ 67)
  have hp : WeightsCorrect 8 (bins 16 8) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 8 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 8 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 8 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_8]
  rw [mat_step (by decide : 8 ≤ 113) _ _ p s5_8 d6_8 t6_8 s6_8 colsG hp hkG h6_8]; simp only [iterate]
  rw [mat_step (by decide : 8 ≤ 113) _ _ p s6_8 d7_8 t7_8 s7_8 colsGL hp hkGL h7_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s7_8 d8_8 t8_8 s8_8 colsGL hp hkGL h8_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s8_8 d9_8 t9_8 s9_8 colsGL hp hkGL h9_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s9_8 d10_8 t10_8 s10_8 colsGL hp hkGL h10_8,
      mat_step (by decide : 8 ≤ 113) _ _ p s10_8 d11_8 t11_8 s11_8 cols0 hp hk0 h11_8]
  exact ((root_correct p a s11_8 ok.weights ok.initial).trans root_8).trans (by decide +kernel)
end Q8

section Q9
private def s0_9 : Vec := f5Fixture 10 9 0
private theorem st_9_0 : rangeCheck 0 10 (fun z => fastStartOK z (s0_9.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_9 : Vec := f5Fixture 11 9 1
private def t1_9 : Vec := f5Fixture 12 9 1
private def s1_9 : Vec := f5Fixture 10 9 1
private def f1_9 : Nat → Bool := streamI 9 p s0_9 d1_9 t1_9 s1_9 colsGL
private theorem c1_9_0 : rangeCheck 0 10 f1_9 = true := by decide +kernel
private theorem h1_9 : StepInput 9 p s0_9 d1_9 t1_9 s1_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_9_0 (by omega) (by omega)
private def d2_9 : Vec := f5Fixture 11 9 2
private def t2_9 : Vec := f5Fixture 12 9 2
private def s2_9 : Vec := f5Fixture 10 9 2
private def f2_9 : Nat → Bool := streamI 9 p s1_9 d2_9 t2_9 s2_9 colsGL
private theorem c2_9_0 : rangeCheck 0 10 f2_9 = true := by decide +kernel
private theorem h2_9 : StepInput 9 p s1_9 d2_9 t2_9 s2_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_9_0 (by omega) (by omega)
private def d3_9 : Vec := f5Fixture 11 9 3
private def t3_9 : Vec := f5Fixture 12 9 3
private def s3_9 : Vec := f5Fixture 10 9 3
private def f3_9 : Nat → Bool := streamI 9 p s2_9 d3_9 t3_9 s3_9 colsGL
private theorem c3_9_0 : rangeCheck 0 10 f3_9 = true := by decide +kernel
private theorem h3_9 : StepInput 9 p s2_9 d3_9 t3_9 s3_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_9_0 (by omega) (by omega)
private def d4_9 : Vec := f5Fixture 11 9 4
private def t4_9 : Vec := f5Fixture 12 9 4
private def s4_9 : Vec := f5Fixture 10 9 4
private def f4_9 : Nat → Bool := streamI 9 p s3_9 d4_9 t4_9 s4_9 colsGL
private theorem c4_9_0 : rangeCheck 0 10 f4_9 = true := by decide +kernel
private theorem h4_9 : StepInput 9 p s3_9 d4_9 t4_9 s4_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_9_0 (by omega) (by omega)
private def d5_9 : Vec := f5Fixture 11 9 5
private def t5_9 : Vec := f5Fixture 12 9 5
private def s5_9 : Vec := f5Fixture 10 9 5
private def f5_9 : Nat → Bool := streamI 9 p s4_9 d5_9 t5_9 s5_9 colsGL
private theorem c5_9_0 : rangeCheck 0 10 f5_9 = true := by decide +kernel
private theorem h5_9 : StepInput 9 p s4_9 d5_9 t5_9 s5_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_9_0 (by omega) (by omega)
private def d6_9 : Vec := f5Fixture 11 9 6
private def t6_9 : Vec := f5Fixture 12 9 6
private def s6_9 : Vec := f5Fixture 10 9 6
private def f6_9 : Nat → Bool := streamI 9 p s5_9 d6_9 t6_9 s6_9 colsG
private theorem c6_9_0 : rangeCheck 0 10 f6_9 = true := by decide +kernel
private theorem h6_9 : StepInput 9 p s5_9 d6_9 t6_9 s6_9 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_9_0 (by omega) (by omega)
private def d7_9 : Vec := f5Fixture 11 9 7
private def t7_9 : Vec := f5Fixture 12 9 7
private def s7_9 : Vec := f5Fixture 10 9 7
private def f7_9 : Nat → Bool := streamI 9 p s6_9 d7_9 t7_9 s7_9 colsGL
private theorem c7_9_0 : rangeCheck 0 10 f7_9 = true := by decide +kernel
private theorem h7_9 : StepInput 9 p s6_9 d7_9 t7_9 s7_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_9_0 (by omega) (by omega)
private def d8_9 : Vec := f5Fixture 11 9 8
private def t8_9 : Vec := f5Fixture 12 9 8
private def s8_9 : Vec := f5Fixture 10 9 8
private def f8_9 : Nat → Bool := streamI 9 p s7_9 d8_9 t8_9 s8_9 colsGL
private theorem c8_9_0 : rangeCheck 0 10 f8_9 = true := by decide +kernel
private theorem h8_9 : StepInput 9 p s7_9 d8_9 t8_9 s8_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_9_0 (by omega) (by omega)
private def d9_9 : Vec := f5Fixture 11 9 9
private def t9_9 : Vec := f5Fixture 12 9 9
private def s9_9 : Vec := f5Fixture 10 9 9
private def f9_9 : Nat → Bool := streamI 9 p s8_9 d9_9 t9_9 s9_9 colsGL
private theorem c9_9_0 : rangeCheck 0 10 f9_9 = true := by decide +kernel
private theorem h9_9 : StepInput 9 p s8_9 d9_9 t9_9 s9_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_9_0 (by omega) (by omega)
private def d10_9 : Vec := f5Fixture 11 9 10
private def t10_9 : Vec := f5Fixture 12 9 10
private def s10_9 : Vec := f5Fixture 10 9 10
private def f10_9 : Nat → Bool := streamI 9 p s9_9 d10_9 t10_9 s10_9 colsGL
private theorem c10_9_0 : rangeCheck 0 10 f10_9 = true := by decide +kernel
private theorem h10_9 : StepInput 9 p s9_9 d10_9 t10_9 s10_9 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_9_0 (by omega) (by omega)
private def d11_9 : Vec := f5Fixture 11 9 11
private def t11_9 : Vec := f5Fixture 12 9 11
private def s11_9 : Vec := f5Fixture 10 9 11
private def f11_9 : Nat → Bool := streamI 9 p s10_9 d11_9 t11_9 s11_9 cols0
private theorem c11_9_0 : rangeCheck 0 10 f11_9 = true := by decide +kernel
private theorem h11_9 : StepInput 9 p s10_9 d11_9 t11_9 s11_9 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_9_0 (by omega) (by omega)
private def sums_9 : Vec := f5Fixture 13 9 0
private theorem rr_9_0 : rangeCheck 0 10 (fun z => rootRowOK z a s11_9 sums_9) = true := by decide +kernel
private theorem root_9 : rootRaw 9 p a s11_9 = 113447385250082913303107607049661 := by
  rw [root_rows 9 p a s11_9 sums_9 (fun z hz => checked_range rr_9_0 (by omega) (by omega))]; decide +kernel
private theorem rm_9_0 : rangeCheck 0 10 (fun z => rowMaxOK z (s5_9.getD z 0)) = true := by decide +kernel
private theorem lo6val_9 : lower6Raw 9 p s5_9 = f5PredLo6 9 := by decide +kernel
private theorem state5_9 : f5State5 9 = matrix 9 s5_9 := by
  have ok := setup67.down (by decide : 9 ≤ 67)
  have hp : WeightsCorrect 9 (bins 16 9) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 9 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 9 s0_9 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_9_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 9 ≤ 113) _ _ p s0_9 d1_9 t1_9 s1_9 colsGL hp hkGL h1_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s1_9 d2_9 t2_9 s2_9 colsGL hp hkGL h2_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s2_9 d3_9 t3_9 s3_9 colsGL hp hkGL h3_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s3_9 d4_9 t4_9 s4_9 colsGL hp hkGL h4_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s4_9 d5_9 t5_9 s5_9 colsGL hp hkGL h5_9]
theorem lower6_9 (pick : Nat → Nat) (hpick : ∀ z ≤ 9, pick z ≤ z) :
    round (sum (9 + 1) fun z => read (bins 16 9) 9 z * read (f5State5 9) z (pick z)) ≤ f5PredLo6 9 := by
  have ok := setup67.down (by decide : 9 ≤ 67)
  rw [state5_9]
  exact (lower6_bound p s5_9 ok.weights (fun z hz => checked_range rm_9_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_9
theorem replay_9 : f5Inside 9 = f5Predicted 9 := by
  have ok := setup67.down (by decide : 9 ≤ 67)
  have hp : WeightsCorrect 9 (bins 16 9) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 9 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 9 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 9 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_9]
  rw [mat_step (by decide : 9 ≤ 113) _ _ p s5_9 d6_9 t6_9 s6_9 colsG hp hkG h6_9]; simp only [iterate]
  rw [mat_step (by decide : 9 ≤ 113) _ _ p s6_9 d7_9 t7_9 s7_9 colsGL hp hkGL h7_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s7_9 d8_9 t8_9 s8_9 colsGL hp hkGL h8_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s8_9 d9_9 t9_9 s9_9 colsGL hp hkGL h9_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s9_9 d10_9 t10_9 s10_9 colsGL hp hkGL h10_9,
      mat_step (by decide : 9 ≤ 113) _ _ p s10_9 d11_9 t11_9 s11_9 cols0 hp hk0 h11_9]
  exact ((root_correct p a s11_9 ok.weights ok.initial).trans root_9).trans (by decide +kernel)
end Q9

section Q10
private def s0_10 : Vec := f5Fixture 10 10 0
private theorem st_10_0 : rangeCheck 0 11 (fun z => fastStartOK z (s0_10.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_10 : Vec := f5Fixture 11 10 1
private def t1_10 : Vec := f5Fixture 12 10 1
private def s1_10 : Vec := f5Fixture 10 10 1
private def f1_10 : Nat → Bool := streamI 10 p s0_10 d1_10 t1_10 s1_10 colsGL
private theorem c1_10_0 : rangeCheck 0 11 f1_10 = true := by decide +kernel
private theorem h1_10 : StepInput 10 p s0_10 d1_10 t1_10 s1_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_10_0 (by omega) (by omega)
private def d2_10 : Vec := f5Fixture 11 10 2
private def t2_10 : Vec := f5Fixture 12 10 2
private def s2_10 : Vec := f5Fixture 10 10 2
private def f2_10 : Nat → Bool := streamI 10 p s1_10 d2_10 t2_10 s2_10 colsGL
private theorem c2_10_0 : rangeCheck 0 11 f2_10 = true := by decide +kernel
private theorem h2_10 : StepInput 10 p s1_10 d2_10 t2_10 s2_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_10_0 (by omega) (by omega)
private def d3_10 : Vec := f5Fixture 11 10 3
private def t3_10 : Vec := f5Fixture 12 10 3
private def s3_10 : Vec := f5Fixture 10 10 3
private def f3_10 : Nat → Bool := streamI 10 p s2_10 d3_10 t3_10 s3_10 colsGL
private theorem c3_10_0 : rangeCheck 0 11 f3_10 = true := by decide +kernel
private theorem h3_10 : StepInput 10 p s2_10 d3_10 t3_10 s3_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_10_0 (by omega) (by omega)
private def d4_10 : Vec := f5Fixture 11 10 4
private def t4_10 : Vec := f5Fixture 12 10 4
private def s4_10 : Vec := f5Fixture 10 10 4
private def f4_10 : Nat → Bool := streamI 10 p s3_10 d4_10 t4_10 s4_10 colsGL
private theorem c4_10_0 : rangeCheck 0 11 f4_10 = true := by decide +kernel
private theorem h4_10 : StepInput 10 p s3_10 d4_10 t4_10 s4_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_10_0 (by omega) (by omega)
private def d5_10 : Vec := f5Fixture 11 10 5
private def t5_10 : Vec := f5Fixture 12 10 5
private def s5_10 : Vec := f5Fixture 10 10 5
private def f5_10 : Nat → Bool := streamI 10 p s4_10 d5_10 t5_10 s5_10 colsGL
private theorem c5_10_0 : rangeCheck 0 11 f5_10 = true := by decide +kernel
private theorem h5_10 : StepInput 10 p s4_10 d5_10 t5_10 s5_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_10_0 (by omega) (by omega)
private def d6_10 : Vec := f5Fixture 11 10 6
private def t6_10 : Vec := f5Fixture 12 10 6
private def s6_10 : Vec := f5Fixture 10 10 6
private def f6_10 : Nat → Bool := streamI 10 p s5_10 d6_10 t6_10 s6_10 colsG
private theorem c6_10_0 : rangeCheck 0 11 f6_10 = true := by decide +kernel
private theorem h6_10 : StepInput 10 p s5_10 d6_10 t6_10 s6_10 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_10_0 (by omega) (by omega)
private def d7_10 : Vec := f5Fixture 11 10 7
private def t7_10 : Vec := f5Fixture 12 10 7
private def s7_10 : Vec := f5Fixture 10 10 7
private def f7_10 : Nat → Bool := streamI 10 p s6_10 d7_10 t7_10 s7_10 colsGL
private theorem c7_10_0 : rangeCheck 0 11 f7_10 = true := by decide +kernel
private theorem h7_10 : StepInput 10 p s6_10 d7_10 t7_10 s7_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_10_0 (by omega) (by omega)
private def d8_10 : Vec := f5Fixture 11 10 8
private def t8_10 : Vec := f5Fixture 12 10 8
private def s8_10 : Vec := f5Fixture 10 10 8
private def f8_10 : Nat → Bool := streamI 10 p s7_10 d8_10 t8_10 s8_10 colsGL
private theorem c8_10_0 : rangeCheck 0 11 f8_10 = true := by decide +kernel
private theorem h8_10 : StepInput 10 p s7_10 d8_10 t8_10 s8_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_10_0 (by omega) (by omega)
private def d9_10 : Vec := f5Fixture 11 10 9
private def t9_10 : Vec := f5Fixture 12 10 9
private def s9_10 : Vec := f5Fixture 10 10 9
private def f9_10 : Nat → Bool := streamI 10 p s8_10 d9_10 t9_10 s9_10 colsGL
private theorem c9_10_0 : rangeCheck 0 11 f9_10 = true := by decide +kernel
private theorem h9_10 : StepInput 10 p s8_10 d9_10 t9_10 s9_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_10_0 (by omega) (by omega)
private def d10_10 : Vec := f5Fixture 11 10 10
private def t10_10 : Vec := f5Fixture 12 10 10
private def s10_10 : Vec := f5Fixture 10 10 10
private def f10_10 : Nat → Bool := streamI 10 p s9_10 d10_10 t10_10 s10_10 colsGL
private theorem c10_10_0 : rangeCheck 0 11 f10_10 = true := by decide +kernel
private theorem h10_10 : StepInput 10 p s9_10 d10_10 t10_10 s10_10 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_10_0 (by omega) (by omega)
private def d11_10 : Vec := f5Fixture 11 10 11
private def t11_10 : Vec := f5Fixture 12 10 11
private def s11_10 : Vec := f5Fixture 10 10 11
private def f11_10 : Nat → Bool := streamI 10 p s10_10 d11_10 t11_10 s11_10 cols0
private theorem c11_10_0 : rangeCheck 0 11 f11_10 = true := by decide +kernel
private theorem h11_10 : StepInput 10 p s10_10 d11_10 t11_10 s11_10 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_10_0 (by omega) (by omega)
private def sums_10 : Vec := f5Fixture 13 10 0
private theorem rr_10_0 : rangeCheck 0 11 (fun z => rootRowOK z a s11_10 sums_10) = true := by decide +kernel
private theorem root_10 : rootRaw 10 p a s11_10 = 306225454540905312760977321411058 := by
  rw [root_rows 10 p a s11_10 sums_10 (fun z hz => checked_range rr_10_0 (by omega) (by omega))]; decide +kernel
private theorem rm_10_0 : rangeCheck 0 11 (fun z => rowMaxOK z (s5_10.getD z 0)) = true := by decide +kernel
private theorem lo6val_10 : lower6Raw 10 p s5_10 = f5PredLo6 10 := by decide +kernel
private theorem state5_10 : f5State5 10 = matrix 10 s5_10 := by
  have ok := setup67.down (by decide : 10 ≤ 67)
  have hp : WeightsCorrect 10 (bins 16 10) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 10 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 10 s0_10 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_10_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 10 ≤ 113) _ _ p s0_10 d1_10 t1_10 s1_10 colsGL hp hkGL h1_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s1_10 d2_10 t2_10 s2_10 colsGL hp hkGL h2_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s2_10 d3_10 t3_10 s3_10 colsGL hp hkGL h3_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s3_10 d4_10 t4_10 s4_10 colsGL hp hkGL h4_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s4_10 d5_10 t5_10 s5_10 colsGL hp hkGL h5_10]
theorem lower6_10 (pick : Nat → Nat) (hpick : ∀ z ≤ 10, pick z ≤ z) :
    round (sum (10 + 1) fun z => read (bins 16 10) 10 z * read (f5State5 10) z (pick z)) ≤ f5PredLo6 10 := by
  have ok := setup67.down (by decide : 10 ≤ 67)
  rw [state5_10]
  exact (lower6_bound p s5_10 ok.weights (fun z hz => checked_range rm_10_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_10
theorem replay_10 : f5Inside 10 = f5Predicted 10 := by
  have ok := setup67.down (by decide : 10 ≤ 67)
  have hp : WeightsCorrect 10 (bins 16 10) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 10 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 10 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 10 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_10]
  rw [mat_step (by decide : 10 ≤ 113) _ _ p s5_10 d6_10 t6_10 s6_10 colsG hp hkG h6_10]; simp only [iterate]
  rw [mat_step (by decide : 10 ≤ 113) _ _ p s6_10 d7_10 t7_10 s7_10 colsGL hp hkGL h7_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s7_10 d8_10 t8_10 s8_10 colsGL hp hkGL h8_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s8_10 d9_10 t9_10 s9_10 colsGL hp hkGL h9_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s9_10 d10_10 t10_10 s10_10 colsGL hp hkGL h10_10,
      mat_step (by decide : 10 ≤ 113) _ _ p s10_10 d11_10 t11_10 s11_10 cols0 hp hk0 h11_10]
  exact ((root_correct p a s11_10 ok.weights ok.initial).trans root_10).trans (by decide +kernel)
end Q10

section Q11
private def s0_11 : Vec := f5Fixture 10 11 0
private theorem st_11_0 : rangeCheck 0 12 (fun z => fastStartOK z (s0_11.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_11 : Vec := f5Fixture 11 11 1
private def t1_11 : Vec := f5Fixture 12 11 1
private def s1_11 : Vec := f5Fixture 10 11 1
private def f1_11 : Nat → Bool := streamI 11 p s0_11 d1_11 t1_11 s1_11 colsGL
private theorem c1_11_0 : rangeCheck 0 12 f1_11 = true := by decide +kernel
private theorem h1_11 : StepInput 11 p s0_11 d1_11 t1_11 s1_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_11_0 (by omega) (by omega)
private def d2_11 : Vec := f5Fixture 11 11 2
private def t2_11 : Vec := f5Fixture 12 11 2
private def s2_11 : Vec := f5Fixture 10 11 2
private def f2_11 : Nat → Bool := streamI 11 p s1_11 d2_11 t2_11 s2_11 colsGL
private theorem c2_11_0 : rangeCheck 0 12 f2_11 = true := by decide +kernel
private theorem h2_11 : StepInput 11 p s1_11 d2_11 t2_11 s2_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_11_0 (by omega) (by omega)
private def d3_11 : Vec := f5Fixture 11 11 3
private def t3_11 : Vec := f5Fixture 12 11 3
private def s3_11 : Vec := f5Fixture 10 11 3
private def f3_11 : Nat → Bool := streamI 11 p s2_11 d3_11 t3_11 s3_11 colsGL
private theorem c3_11_0 : rangeCheck 0 12 f3_11 = true := by decide +kernel
private theorem h3_11 : StepInput 11 p s2_11 d3_11 t3_11 s3_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_11_0 (by omega) (by omega)
private def d4_11 : Vec := f5Fixture 11 11 4
private def t4_11 : Vec := f5Fixture 12 11 4
private def s4_11 : Vec := f5Fixture 10 11 4
private def f4_11 : Nat → Bool := streamI 11 p s3_11 d4_11 t4_11 s4_11 colsGL
private theorem c4_11_0 : rangeCheck 0 12 f4_11 = true := by decide +kernel
private theorem h4_11 : StepInput 11 p s3_11 d4_11 t4_11 s4_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_11_0 (by omega) (by omega)
private def d5_11 : Vec := f5Fixture 11 11 5
private def t5_11 : Vec := f5Fixture 12 11 5
private def s5_11 : Vec := f5Fixture 10 11 5
private def f5_11 : Nat → Bool := streamI 11 p s4_11 d5_11 t5_11 s5_11 colsGL
private theorem c5_11_0 : rangeCheck 0 12 f5_11 = true := by decide +kernel
private theorem h5_11 : StepInput 11 p s4_11 d5_11 t5_11 s5_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_11_0 (by omega) (by omega)
private def d6_11 : Vec := f5Fixture 11 11 6
private def t6_11 : Vec := f5Fixture 12 11 6
private def s6_11 : Vec := f5Fixture 10 11 6
private def f6_11 : Nat → Bool := streamI 11 p s5_11 d6_11 t6_11 s6_11 colsG
private theorem c6_11_0 : rangeCheck 0 12 f6_11 = true := by decide +kernel
private theorem h6_11 : StepInput 11 p s5_11 d6_11 t6_11 s6_11 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_11_0 (by omega) (by omega)
private def d7_11 : Vec := f5Fixture 11 11 7
private def t7_11 : Vec := f5Fixture 12 11 7
private def s7_11 : Vec := f5Fixture 10 11 7
private def f7_11 : Nat → Bool := streamI 11 p s6_11 d7_11 t7_11 s7_11 colsGL
private theorem c7_11_0 : rangeCheck 0 12 f7_11 = true := by decide +kernel
private theorem h7_11 : StepInput 11 p s6_11 d7_11 t7_11 s7_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_11_0 (by omega) (by omega)
private def d8_11 : Vec := f5Fixture 11 11 8
private def t8_11 : Vec := f5Fixture 12 11 8
private def s8_11 : Vec := f5Fixture 10 11 8
private def f8_11 : Nat → Bool := streamI 11 p s7_11 d8_11 t8_11 s8_11 colsGL
private theorem c8_11_0 : rangeCheck 0 12 f8_11 = true := by decide +kernel
private theorem h8_11 : StepInput 11 p s7_11 d8_11 t8_11 s8_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_11_0 (by omega) (by omega)
private def d9_11 : Vec := f5Fixture 11 11 9
private def t9_11 : Vec := f5Fixture 12 11 9
private def s9_11 : Vec := f5Fixture 10 11 9
private def f9_11 : Nat → Bool := streamI 11 p s8_11 d9_11 t9_11 s9_11 colsGL
private theorem c9_11_0 : rangeCheck 0 12 f9_11 = true := by decide +kernel
private theorem h9_11 : StepInput 11 p s8_11 d9_11 t9_11 s9_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_11_0 (by omega) (by omega)
private def d10_11 : Vec := f5Fixture 11 11 10
private def t10_11 : Vec := f5Fixture 12 11 10
private def s10_11 : Vec := f5Fixture 10 11 10
private def f10_11 : Nat → Bool := streamI 11 p s9_11 d10_11 t10_11 s10_11 colsGL
private theorem c10_11_0 : rangeCheck 0 12 f10_11 = true := by decide +kernel
private theorem h10_11 : StepInput 11 p s9_11 d10_11 t10_11 s10_11 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_11_0 (by omega) (by omega)
private def d11_11 : Vec := f5Fixture 11 11 11
private def t11_11 : Vec := f5Fixture 12 11 11
private def s11_11 : Vec := f5Fixture 10 11 11
private def f11_11 : Nat → Bool := streamI 11 p s10_11 d11_11 t11_11 s11_11 cols0
private theorem c11_11_0 : rangeCheck 0 12 f11_11 = true := by decide +kernel
private theorem h11_11 : StepInput 11 p s10_11 d11_11 t11_11 s11_11 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_11_0 (by omega) (by omega)
private def sums_11 : Vec := f5Fixture 13 11 0
private theorem rr_11_0 : rangeCheck 0 12 (fun z => rootRowOK z a s11_11 sums_11) = true := by decide +kernel
private theorem root_11 : rootRaw 11 p a s11_11 = 774597601004879506130336381779567 := by
  rw [root_rows 11 p a s11_11 sums_11 (fun z hz => checked_range rr_11_0 (by omega) (by omega))]; decide +kernel
private theorem rm_11_0 : rangeCheck 0 12 (fun z => rowMaxOK z (s5_11.getD z 0)) = true := by decide +kernel
private theorem lo6val_11 : lower6Raw 11 p s5_11 = f5PredLo6 11 := by decide +kernel
private theorem state5_11 : f5State5 11 = matrix 11 s5_11 := by
  have ok := setup67.down (by decide : 11 ≤ 67)
  have hp : WeightsCorrect 11 (bins 16 11) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 11 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 11 s0_11 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_11_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 11 ≤ 113) _ _ p s0_11 d1_11 t1_11 s1_11 colsGL hp hkGL h1_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s1_11 d2_11 t2_11 s2_11 colsGL hp hkGL h2_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s2_11 d3_11 t3_11 s3_11 colsGL hp hkGL h3_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s3_11 d4_11 t4_11 s4_11 colsGL hp hkGL h4_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s4_11 d5_11 t5_11 s5_11 colsGL hp hkGL h5_11]
theorem lower6_11 (pick : Nat → Nat) (hpick : ∀ z ≤ 11, pick z ≤ z) :
    round (sum (11 + 1) fun z => read (bins 16 11) 11 z * read (f5State5 11) z (pick z)) ≤ f5PredLo6 11 := by
  have ok := setup67.down (by decide : 11 ≤ 67)
  rw [state5_11]
  exact (lower6_bound p s5_11 ok.weights (fun z hz => checked_range rm_11_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_11
theorem replay_11 : f5Inside 11 = f5Predicted 11 := by
  have ok := setup67.down (by decide : 11 ≤ 67)
  have hp : WeightsCorrect 11 (bins 16 11) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 11 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 11 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 11 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_11]
  rw [mat_step (by decide : 11 ≤ 113) _ _ p s5_11 d6_11 t6_11 s6_11 colsG hp hkG h6_11]; simp only [iterate]
  rw [mat_step (by decide : 11 ≤ 113) _ _ p s6_11 d7_11 t7_11 s7_11 colsGL hp hkGL h7_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s7_11 d8_11 t8_11 s8_11 colsGL hp hkGL h8_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s8_11 d9_11 t9_11 s9_11 colsGL hp hkGL h9_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s9_11 d10_11 t10_11 s10_11 colsGL hp hkGL h10_11,
      mat_step (by decide : 11 ≤ 113) _ _ p s10_11 d11_11 t11_11 s11_11 cols0 hp hk0 h11_11]
  exact ((root_correct p a s11_11 ok.weights ok.initial).trans root_11).trans (by decide +kernel)
end Q11

section Q12
private def s0_12 : Vec := f5Fixture 10 12 0
private theorem st_12_0 : rangeCheck 0 13 (fun z => fastStartOK z (s0_12.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_12 : Vec := f5Fixture 11 12 1
private def t1_12 : Vec := f5Fixture 12 12 1
private def s1_12 : Vec := f5Fixture 10 12 1
private def f1_12 : Nat → Bool := streamI 12 p s0_12 d1_12 t1_12 s1_12 colsGL
private theorem c1_12_0 : rangeCheck 0 12 f1_12 = true := by decide +kernel
private theorem c1_12_1 : rangeCheck 12 1 f1_12 = true := by decide +kernel
private theorem c1_12_m_13 : rangeCheck 0 13 f1_12 = true := concatenate 0 12 1 c1_12_0 c1_12_1
private theorem h1_12 : StepInput 12 p s0_12 d1_12 t1_12 s1_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_12_m_13 (by omega) (by omega)
private def d2_12 : Vec := f5Fixture 11 12 2
private def t2_12 : Vec := f5Fixture 12 12 2
private def s2_12 : Vec := f5Fixture 10 12 2
private def f2_12 : Nat → Bool := streamI 12 p s1_12 d2_12 t2_12 s2_12 colsGL
private theorem c2_12_0 : rangeCheck 0 12 f2_12 = true := by decide +kernel
private theorem c2_12_1 : rangeCheck 12 1 f2_12 = true := by decide +kernel
private theorem c2_12_m_13 : rangeCheck 0 13 f2_12 = true := concatenate 0 12 1 c2_12_0 c2_12_1
private theorem h2_12 : StepInput 12 p s1_12 d2_12 t2_12 s2_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_12_m_13 (by omega) (by omega)
private def d3_12 : Vec := f5Fixture 11 12 3
private def t3_12 : Vec := f5Fixture 12 12 3
private def s3_12 : Vec := f5Fixture 10 12 3
private def f3_12 : Nat → Bool := streamI 12 p s2_12 d3_12 t3_12 s3_12 colsGL
private theorem c3_12_0 : rangeCheck 0 12 f3_12 = true := by decide +kernel
private theorem c3_12_1 : rangeCheck 12 1 f3_12 = true := by decide +kernel
private theorem c3_12_m_13 : rangeCheck 0 13 f3_12 = true := concatenate 0 12 1 c3_12_0 c3_12_1
private theorem h3_12 : StepInput 12 p s2_12 d3_12 t3_12 s3_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_12_m_13 (by omega) (by omega)
private def d4_12 : Vec := f5Fixture 11 12 4
private def t4_12 : Vec := f5Fixture 12 12 4
private def s4_12 : Vec := f5Fixture 10 12 4
private def f4_12 : Nat → Bool := streamI 12 p s3_12 d4_12 t4_12 s4_12 colsGL
private theorem c4_12_0 : rangeCheck 0 12 f4_12 = true := by decide +kernel
private theorem c4_12_1 : rangeCheck 12 1 f4_12 = true := by decide +kernel
private theorem c4_12_m_13 : rangeCheck 0 13 f4_12 = true := concatenate 0 12 1 c4_12_0 c4_12_1
private theorem h4_12 : StepInput 12 p s3_12 d4_12 t4_12 s4_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_12_m_13 (by omega) (by omega)
private def d5_12 : Vec := f5Fixture 11 12 5
private def t5_12 : Vec := f5Fixture 12 12 5
private def s5_12 : Vec := f5Fixture 10 12 5
private def f5_12 : Nat → Bool := streamI 12 p s4_12 d5_12 t5_12 s5_12 colsGL
private theorem c5_12_0 : rangeCheck 0 12 f5_12 = true := by decide +kernel
private theorem c5_12_1 : rangeCheck 12 1 f5_12 = true := by decide +kernel
private theorem c5_12_m_13 : rangeCheck 0 13 f5_12 = true := concatenate 0 12 1 c5_12_0 c5_12_1
private theorem h5_12 : StepInput 12 p s4_12 d5_12 t5_12 s5_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_12_m_13 (by omega) (by omega)
private def d6_12 : Vec := f5Fixture 11 12 6
private def t6_12 : Vec := f5Fixture 12 12 6
private def s6_12 : Vec := f5Fixture 10 12 6
private def f6_12 : Nat → Bool := streamI 12 p s5_12 d6_12 t6_12 s6_12 colsG
private theorem c6_12_0 : rangeCheck 0 12 f6_12 = true := by decide +kernel
private theorem c6_12_1 : rangeCheck 12 1 f6_12 = true := by decide +kernel
private theorem c6_12_m_13 : rangeCheck 0 13 f6_12 = true := concatenate 0 12 1 c6_12_0 c6_12_1
private theorem h6_12 : StepInput 12 p s5_12 d6_12 t6_12 s6_12 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_12_m_13 (by omega) (by omega)
private def d7_12 : Vec := f5Fixture 11 12 7
private def t7_12 : Vec := f5Fixture 12 12 7
private def s7_12 : Vec := f5Fixture 10 12 7
private def f7_12 : Nat → Bool := streamI 12 p s6_12 d7_12 t7_12 s7_12 colsGL
private theorem c7_12_0 : rangeCheck 0 12 f7_12 = true := by decide +kernel
private theorem c7_12_1 : rangeCheck 12 1 f7_12 = true := by decide +kernel
private theorem c7_12_m_13 : rangeCheck 0 13 f7_12 = true := concatenate 0 12 1 c7_12_0 c7_12_1
private theorem h7_12 : StepInput 12 p s6_12 d7_12 t7_12 s7_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_12_m_13 (by omega) (by omega)
private def d8_12 : Vec := f5Fixture 11 12 8
private def t8_12 : Vec := f5Fixture 12 12 8
private def s8_12 : Vec := f5Fixture 10 12 8
private def f8_12 : Nat → Bool := streamI 12 p s7_12 d8_12 t8_12 s8_12 colsGL
private theorem c8_12_0 : rangeCheck 0 12 f8_12 = true := by decide +kernel
private theorem c8_12_1 : rangeCheck 12 1 f8_12 = true := by decide +kernel
private theorem c8_12_m_13 : rangeCheck 0 13 f8_12 = true := concatenate 0 12 1 c8_12_0 c8_12_1
private theorem h8_12 : StepInput 12 p s7_12 d8_12 t8_12 s8_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_12_m_13 (by omega) (by omega)
private def d9_12 : Vec := f5Fixture 11 12 9
private def t9_12 : Vec := f5Fixture 12 12 9
private def s9_12 : Vec := f5Fixture 10 12 9
private def f9_12 : Nat → Bool := streamI 12 p s8_12 d9_12 t9_12 s9_12 colsGL
private theorem c9_12_0 : rangeCheck 0 12 f9_12 = true := by decide +kernel
private theorem c9_12_1 : rangeCheck 12 1 f9_12 = true := by decide +kernel
private theorem c9_12_m_13 : rangeCheck 0 13 f9_12 = true := concatenate 0 12 1 c9_12_0 c9_12_1
private theorem h9_12 : StepInput 12 p s8_12 d9_12 t9_12 s9_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_12_m_13 (by omega) (by omega)
private def d10_12 : Vec := f5Fixture 11 12 10
private def t10_12 : Vec := f5Fixture 12 12 10
private def s10_12 : Vec := f5Fixture 10 12 10
private def f10_12 : Nat → Bool := streamI 12 p s9_12 d10_12 t10_12 s10_12 colsGL
private theorem c10_12_0 : rangeCheck 0 12 f10_12 = true := by decide +kernel
private theorem c10_12_1 : rangeCheck 12 1 f10_12 = true := by decide +kernel
private theorem c10_12_m_13 : rangeCheck 0 13 f10_12 = true := concatenate 0 12 1 c10_12_0 c10_12_1
private theorem h10_12 : StepInput 12 p s9_12 d10_12 t10_12 s10_12 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_12_m_13 (by omega) (by omega)
private def d11_12 : Vec := f5Fixture 11 12 11
private def t11_12 : Vec := f5Fixture 12 12 11
private def s11_12 : Vec := f5Fixture 10 12 11
private def f11_12 : Nat → Bool := streamI 12 p s10_12 d11_12 t11_12 s11_12 cols0
private theorem c11_12_0 : rangeCheck 0 12 f11_12 = true := by decide +kernel
private theorem c11_12_1 : rangeCheck 12 1 f11_12 = true := by decide +kernel
private theorem c11_12_m_13 : rangeCheck 0 13 f11_12 = true := concatenate 0 12 1 c11_12_0 c11_12_1
private theorem h11_12 : StepInput 12 p s10_12 d11_12 t11_12 s11_12 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_12_m_13 (by omega) (by omega)
private def sums_12 : Vec := f5Fixture 13 12 0
private theorem rr_12_0 : rangeCheck 0 13 (fun z => rootRowOK z a s11_12 sums_12) = true := by decide +kernel
private theorem root_12 : rootRaw 12 p a s11_12 = 1853586288183228992160696956540648 := by
  rw [root_rows 12 p a s11_12 sums_12 (fun z hz => checked_range rr_12_0 (by omega) (by omega))]; decide +kernel
private theorem rm_12_0 : rangeCheck 0 13 (fun z => rowMaxOK z (s5_12.getD z 0)) = true := by decide +kernel
private theorem lo6val_12 : lower6Raw 12 p s5_12 = f5PredLo6 12 := by decide +kernel
private theorem state5_12 : f5State5 12 = matrix 12 s5_12 := by
  have ok := setup67.down (by decide : 12 ≤ 67)
  have hp : WeightsCorrect 12 (bins 16 12) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 12 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 12 s0_12 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_12_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 12 ≤ 113) _ _ p s0_12 d1_12 t1_12 s1_12 colsGL hp hkGL h1_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s1_12 d2_12 t2_12 s2_12 colsGL hp hkGL h2_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s2_12 d3_12 t3_12 s3_12 colsGL hp hkGL h3_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s3_12 d4_12 t4_12 s4_12 colsGL hp hkGL h4_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s4_12 d5_12 t5_12 s5_12 colsGL hp hkGL h5_12]
theorem lower6_12 (pick : Nat → Nat) (hpick : ∀ z ≤ 12, pick z ≤ z) :
    round (sum (12 + 1) fun z => read (bins 16 12) 12 z * read (f5State5 12) z (pick z)) ≤ f5PredLo6 12 := by
  have ok := setup67.down (by decide : 12 ≤ 67)
  rw [state5_12]
  exact (lower6_bound p s5_12 ok.weights (fun z hz => checked_range rm_12_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_12
theorem replay_12 : f5Inside 12 = f5Predicted 12 := by
  have ok := setup67.down (by decide : 12 ≤ 67)
  have hp : WeightsCorrect 12 (bins 16 12) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 12 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 12 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 12 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_12]
  rw [mat_step (by decide : 12 ≤ 113) _ _ p s5_12 d6_12 t6_12 s6_12 colsG hp hkG h6_12]; simp only [iterate]
  rw [mat_step (by decide : 12 ≤ 113) _ _ p s6_12 d7_12 t7_12 s7_12 colsGL hp hkGL h7_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s7_12 d8_12 t8_12 s8_12 colsGL hp hkGL h8_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s8_12 d9_12 t9_12 s9_12 colsGL hp hkGL h9_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s9_12 d10_12 t10_12 s10_12 colsGL hp hkGL h10_12,
      mat_step (by decide : 12 ≤ 113) _ _ p s10_12 d11_12 t11_12 s11_12 cols0 hp hk0 h11_12]
  exact ((root_correct p a s11_12 ok.weights ok.initial).trans root_12).trans (by decide +kernel)
end Q12

section Q13
private def s0_13 : Vec := f5Fixture 10 13 0
private theorem st_13_0 : rangeCheck 0 14 (fun z => fastStartOK z (s0_13.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_13 : Vec := f5Fixture 11 13 1
private def t1_13 : Vec := f5Fixture 12 13 1
private def s1_13 : Vec := f5Fixture 10 13 1
private def f1_13 : Nat → Bool := streamI 13 p s0_13 d1_13 t1_13 s1_13 colsGL
private theorem c1_13_0 : rangeCheck 0 12 f1_13 = true := by decide +kernel
private theorem c1_13_1 : rangeCheck 12 2 f1_13 = true := by decide +kernel
private theorem c1_13_m_14 : rangeCheck 0 14 f1_13 = true := concatenate 0 12 2 c1_13_0 c1_13_1
private theorem h1_13 : StepInput 13 p s0_13 d1_13 t1_13 s1_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_13_m_14 (by omega) (by omega)
private def d2_13 : Vec := f5Fixture 11 13 2
private def t2_13 : Vec := f5Fixture 12 13 2
private def s2_13 : Vec := f5Fixture 10 13 2
private def f2_13 : Nat → Bool := streamI 13 p s1_13 d2_13 t2_13 s2_13 colsGL
private theorem c2_13_0 : rangeCheck 0 12 f2_13 = true := by decide +kernel
private theorem c2_13_1 : rangeCheck 12 2 f2_13 = true := by decide +kernel
private theorem c2_13_m_14 : rangeCheck 0 14 f2_13 = true := concatenate 0 12 2 c2_13_0 c2_13_1
private theorem h2_13 : StepInput 13 p s1_13 d2_13 t2_13 s2_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_13_m_14 (by omega) (by omega)
private def d3_13 : Vec := f5Fixture 11 13 3
private def t3_13 : Vec := f5Fixture 12 13 3
private def s3_13 : Vec := f5Fixture 10 13 3
private def f3_13 : Nat → Bool := streamI 13 p s2_13 d3_13 t3_13 s3_13 colsGL
private theorem c3_13_0 : rangeCheck 0 12 f3_13 = true := by decide +kernel
private theorem c3_13_1 : rangeCheck 12 2 f3_13 = true := by decide +kernel
private theorem c3_13_m_14 : rangeCheck 0 14 f3_13 = true := concatenate 0 12 2 c3_13_0 c3_13_1
private theorem h3_13 : StepInput 13 p s2_13 d3_13 t3_13 s3_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_13_m_14 (by omega) (by omega)
private def d4_13 : Vec := f5Fixture 11 13 4
private def t4_13 : Vec := f5Fixture 12 13 4
private def s4_13 : Vec := f5Fixture 10 13 4
private def f4_13 : Nat → Bool := streamI 13 p s3_13 d4_13 t4_13 s4_13 colsGL
private theorem c4_13_0 : rangeCheck 0 12 f4_13 = true := by decide +kernel
private theorem c4_13_1 : rangeCheck 12 2 f4_13 = true := by decide +kernel
private theorem c4_13_m_14 : rangeCheck 0 14 f4_13 = true := concatenate 0 12 2 c4_13_0 c4_13_1
private theorem h4_13 : StepInput 13 p s3_13 d4_13 t4_13 s4_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_13_m_14 (by omega) (by omega)
private def d5_13 : Vec := f5Fixture 11 13 5
private def t5_13 : Vec := f5Fixture 12 13 5
private def s5_13 : Vec := f5Fixture 10 13 5
private def f5_13 : Nat → Bool := streamI 13 p s4_13 d5_13 t5_13 s5_13 colsGL
private theorem c5_13_0 : rangeCheck 0 12 f5_13 = true := by decide +kernel
private theorem c5_13_1 : rangeCheck 12 2 f5_13 = true := by decide +kernel
private theorem c5_13_m_14 : rangeCheck 0 14 f5_13 = true := concatenate 0 12 2 c5_13_0 c5_13_1
private theorem h5_13 : StepInput 13 p s4_13 d5_13 t5_13 s5_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_13_m_14 (by omega) (by omega)
private def d6_13 : Vec := f5Fixture 11 13 6
private def t6_13 : Vec := f5Fixture 12 13 6
private def s6_13 : Vec := f5Fixture 10 13 6
private def f6_13 : Nat → Bool := streamI 13 p s5_13 d6_13 t6_13 s6_13 colsG
private theorem c6_13_0 : rangeCheck 0 12 f6_13 = true := by decide +kernel
private theorem c6_13_1 : rangeCheck 12 2 f6_13 = true := by decide +kernel
private theorem c6_13_m_14 : rangeCheck 0 14 f6_13 = true := concatenate 0 12 2 c6_13_0 c6_13_1
private theorem h6_13 : StepInput 13 p s5_13 d6_13 t6_13 s6_13 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_13_m_14 (by omega) (by omega)
private def d7_13 : Vec := f5Fixture 11 13 7
private def t7_13 : Vec := f5Fixture 12 13 7
private def s7_13 : Vec := f5Fixture 10 13 7
private def f7_13 : Nat → Bool := streamI 13 p s6_13 d7_13 t7_13 s7_13 colsGL
private theorem c7_13_0 : rangeCheck 0 12 f7_13 = true := by decide +kernel
private theorem c7_13_1 : rangeCheck 12 2 f7_13 = true := by decide +kernel
private theorem c7_13_m_14 : rangeCheck 0 14 f7_13 = true := concatenate 0 12 2 c7_13_0 c7_13_1
private theorem h7_13 : StepInput 13 p s6_13 d7_13 t7_13 s7_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_13_m_14 (by omega) (by omega)
private def d8_13 : Vec := f5Fixture 11 13 8
private def t8_13 : Vec := f5Fixture 12 13 8
private def s8_13 : Vec := f5Fixture 10 13 8
private def f8_13 : Nat → Bool := streamI 13 p s7_13 d8_13 t8_13 s8_13 colsGL
private theorem c8_13_0 : rangeCheck 0 12 f8_13 = true := by decide +kernel
private theorem c8_13_1 : rangeCheck 12 2 f8_13 = true := by decide +kernel
private theorem c8_13_m_14 : rangeCheck 0 14 f8_13 = true := concatenate 0 12 2 c8_13_0 c8_13_1
private theorem h8_13 : StepInput 13 p s7_13 d8_13 t8_13 s8_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_13_m_14 (by omega) (by omega)
private def d9_13 : Vec := f5Fixture 11 13 9
private def t9_13 : Vec := f5Fixture 12 13 9
private def s9_13 : Vec := f5Fixture 10 13 9
private def f9_13 : Nat → Bool := streamI 13 p s8_13 d9_13 t9_13 s9_13 colsGL
private theorem c9_13_0 : rangeCheck 0 12 f9_13 = true := by decide +kernel
private theorem c9_13_1 : rangeCheck 12 2 f9_13 = true := by decide +kernel
private theorem c9_13_m_14 : rangeCheck 0 14 f9_13 = true := concatenate 0 12 2 c9_13_0 c9_13_1
private theorem h9_13 : StepInput 13 p s8_13 d9_13 t9_13 s9_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_13_m_14 (by omega) (by omega)
private def d10_13 : Vec := f5Fixture 11 13 10
private def t10_13 : Vec := f5Fixture 12 13 10
private def s10_13 : Vec := f5Fixture 10 13 10
private def f10_13 : Nat → Bool := streamI 13 p s9_13 d10_13 t10_13 s10_13 colsGL
private theorem c10_13_0 : rangeCheck 0 12 f10_13 = true := by decide +kernel
private theorem c10_13_1 : rangeCheck 12 2 f10_13 = true := by decide +kernel
private theorem c10_13_m_14 : rangeCheck 0 14 f10_13 = true := concatenate 0 12 2 c10_13_0 c10_13_1
private theorem h10_13 : StepInput 13 p s9_13 d10_13 t10_13 s10_13 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_13_m_14 (by omega) (by omega)
private def d11_13 : Vec := f5Fixture 11 13 11
private def t11_13 : Vec := f5Fixture 12 13 11
private def s11_13 : Vec := f5Fixture 10 13 11
private def f11_13 : Nat → Bool := streamI 13 p s10_13 d11_13 t11_13 s11_13 cols0
private theorem c11_13_0 : rangeCheck 0 12 f11_13 = true := by decide +kernel
private theorem c11_13_1 : rangeCheck 12 2 f11_13 = true := by decide +kernel
private theorem c11_13_m_14 : rangeCheck 0 14 f11_13 = true := concatenate 0 12 2 c11_13_0 c11_13_1
private theorem h11_13 : StepInput 13 p s10_13 d11_13 t11_13 s11_13 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_13_m_14 (by omega) (by omega)
private def sums_13 : Vec := f5Fixture 13 13 0
private theorem rr_13_0 : rangeCheck 0 14 (fun z => rootRowOK z a s11_13 sums_13) = true := by decide +kernel
private theorem root_13 : rootRaw 13 p a s11_13 = 4227375240094475725186187103125874 := by
  rw [root_rows 13 p a s11_13 sums_13 (fun z hz => checked_range rr_13_0 (by omega) (by omega))]; decide +kernel
private theorem rm_13_0 : rangeCheck 0 14 (fun z => rowMaxOK z (s5_13.getD z 0)) = true := by decide +kernel
private theorem lo6val_13 : lower6Raw 13 p s5_13 = f5PredLo6 13 := by decide +kernel
private theorem state5_13 : f5State5 13 = matrix 13 s5_13 := by
  have ok := setup67.down (by decide : 13 ≤ 67)
  have hp : WeightsCorrect 13 (bins 16 13) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 13 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 13 s0_13 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_13_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 13 ≤ 113) _ _ p s0_13 d1_13 t1_13 s1_13 colsGL hp hkGL h1_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s1_13 d2_13 t2_13 s2_13 colsGL hp hkGL h2_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s2_13 d3_13 t3_13 s3_13 colsGL hp hkGL h3_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s3_13 d4_13 t4_13 s4_13 colsGL hp hkGL h4_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s4_13 d5_13 t5_13 s5_13 colsGL hp hkGL h5_13]
theorem lower6_13 (pick : Nat → Nat) (hpick : ∀ z ≤ 13, pick z ≤ z) :
    round (sum (13 + 1) fun z => read (bins 16 13) 13 z * read (f5State5 13) z (pick z)) ≤ f5PredLo6 13 := by
  have ok := setup67.down (by decide : 13 ≤ 67)
  rw [state5_13]
  exact (lower6_bound p s5_13 ok.weights (fun z hz => checked_range rm_13_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_13
theorem replay_13 : f5Inside 13 = f5Predicted 13 := by
  have ok := setup67.down (by decide : 13 ≤ 67)
  have hp : WeightsCorrect 13 (bins 16 13) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 13 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 13 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 13 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_13]
  rw [mat_step (by decide : 13 ≤ 113) _ _ p s5_13 d6_13 t6_13 s6_13 colsG hp hkG h6_13]; simp only [iterate]
  rw [mat_step (by decide : 13 ≤ 113) _ _ p s6_13 d7_13 t7_13 s7_13 colsGL hp hkGL h7_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s7_13 d8_13 t8_13 s8_13 colsGL hp hkGL h8_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s8_13 d9_13 t9_13 s9_13 colsGL hp hkGL h9_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s9_13 d10_13 t10_13 s10_13 colsGL hp hkGL h10_13,
      mat_step (by decide : 13 ≤ 113) _ _ p s10_13 d11_13 t11_13 s11_13 cols0 hp hk0 h11_13]
  exact ((root_correct p a s11_13 ok.weights ok.initial).trans root_13).trans (by decide +kernel)
end Q13

section Q14
private def s0_14 : Vec := f5Fixture 10 14 0
private theorem st_14_0 : rangeCheck 0 15 (fun z => fastStartOK z (s0_14.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_14 : Vec := f5Fixture 11 14 1
private def t1_14 : Vec := f5Fixture 12 14 1
private def s1_14 : Vec := f5Fixture 10 14 1
private def f1_14 : Nat → Bool := streamI 14 p s0_14 d1_14 t1_14 s1_14 colsGL
private theorem c1_14_0 : rangeCheck 0 12 f1_14 = true := by decide +kernel
private theorem c1_14_1 : rangeCheck 12 3 f1_14 = true := by decide +kernel
private theorem c1_14_m_15 : rangeCheck 0 15 f1_14 = true := concatenate 0 12 3 c1_14_0 c1_14_1
private theorem h1_14 : StepInput 14 p s0_14 d1_14 t1_14 s1_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_14_m_15 (by omega) (by omega)
private def d2_14 : Vec := f5Fixture 11 14 2
private def t2_14 : Vec := f5Fixture 12 14 2
private def s2_14 : Vec := f5Fixture 10 14 2
private def f2_14 : Nat → Bool := streamI 14 p s1_14 d2_14 t2_14 s2_14 colsGL
private theorem c2_14_0 : rangeCheck 0 12 f2_14 = true := by decide +kernel
private theorem c2_14_1 : rangeCheck 12 3 f2_14 = true := by decide +kernel
private theorem c2_14_m_15 : rangeCheck 0 15 f2_14 = true := concatenate 0 12 3 c2_14_0 c2_14_1
private theorem h2_14 : StepInput 14 p s1_14 d2_14 t2_14 s2_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_14_m_15 (by omega) (by omega)
private def d3_14 : Vec := f5Fixture 11 14 3
private def t3_14 : Vec := f5Fixture 12 14 3
private def s3_14 : Vec := f5Fixture 10 14 3
private def f3_14 : Nat → Bool := streamI 14 p s2_14 d3_14 t3_14 s3_14 colsGL
private theorem c3_14_0 : rangeCheck 0 12 f3_14 = true := by decide +kernel
private theorem c3_14_1 : rangeCheck 12 3 f3_14 = true := by decide +kernel
private theorem c3_14_m_15 : rangeCheck 0 15 f3_14 = true := concatenate 0 12 3 c3_14_0 c3_14_1
private theorem h3_14 : StepInput 14 p s2_14 d3_14 t3_14 s3_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_14_m_15 (by omega) (by omega)
private def d4_14 : Vec := f5Fixture 11 14 4
private def t4_14 : Vec := f5Fixture 12 14 4
private def s4_14 : Vec := f5Fixture 10 14 4
private def f4_14 : Nat → Bool := streamI 14 p s3_14 d4_14 t4_14 s4_14 colsGL
private theorem c4_14_0 : rangeCheck 0 12 f4_14 = true := by decide +kernel
private theorem c4_14_1 : rangeCheck 12 3 f4_14 = true := by decide +kernel
private theorem c4_14_m_15 : rangeCheck 0 15 f4_14 = true := concatenate 0 12 3 c4_14_0 c4_14_1
private theorem h4_14 : StepInput 14 p s3_14 d4_14 t4_14 s4_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_14_m_15 (by omega) (by omega)
private def d5_14 : Vec := f5Fixture 11 14 5
private def t5_14 : Vec := f5Fixture 12 14 5
private def s5_14 : Vec := f5Fixture 10 14 5
private def f5_14 : Nat → Bool := streamI 14 p s4_14 d5_14 t5_14 s5_14 colsGL
private theorem c5_14_0 : rangeCheck 0 12 f5_14 = true := by decide +kernel
private theorem c5_14_1 : rangeCheck 12 3 f5_14 = true := by decide +kernel
private theorem c5_14_m_15 : rangeCheck 0 15 f5_14 = true := concatenate 0 12 3 c5_14_0 c5_14_1
private theorem h5_14 : StepInput 14 p s4_14 d5_14 t5_14 s5_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_14_m_15 (by omega) (by omega)
private def d6_14 : Vec := f5Fixture 11 14 6
private def t6_14 : Vec := f5Fixture 12 14 6
private def s6_14 : Vec := f5Fixture 10 14 6
private def f6_14 : Nat → Bool := streamI 14 p s5_14 d6_14 t6_14 s6_14 colsG
private theorem c6_14_0 : rangeCheck 0 12 f6_14 = true := by decide +kernel
private theorem c6_14_1 : rangeCheck 12 3 f6_14 = true := by decide +kernel
private theorem c6_14_m_15 : rangeCheck 0 15 f6_14 = true := concatenate 0 12 3 c6_14_0 c6_14_1
private theorem h6_14 : StepInput 14 p s5_14 d6_14 t6_14 s6_14 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_14_m_15 (by omega) (by omega)
private def d7_14 : Vec := f5Fixture 11 14 7
private def t7_14 : Vec := f5Fixture 12 14 7
private def s7_14 : Vec := f5Fixture 10 14 7
private def f7_14 : Nat → Bool := streamI 14 p s6_14 d7_14 t7_14 s7_14 colsGL
private theorem c7_14_0 : rangeCheck 0 12 f7_14 = true := by decide +kernel
private theorem c7_14_1 : rangeCheck 12 3 f7_14 = true := by decide +kernel
private theorem c7_14_m_15 : rangeCheck 0 15 f7_14 = true := concatenate 0 12 3 c7_14_0 c7_14_1
private theorem h7_14 : StepInput 14 p s6_14 d7_14 t7_14 s7_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_14_m_15 (by omega) (by omega)
private def d8_14 : Vec := f5Fixture 11 14 8
private def t8_14 : Vec := f5Fixture 12 14 8
private def s8_14 : Vec := f5Fixture 10 14 8
private def f8_14 : Nat → Bool := streamI 14 p s7_14 d8_14 t8_14 s8_14 colsGL
private theorem c8_14_0 : rangeCheck 0 12 f8_14 = true := by decide +kernel
private theorem c8_14_1 : rangeCheck 12 3 f8_14 = true := by decide +kernel
private theorem c8_14_m_15 : rangeCheck 0 15 f8_14 = true := concatenate 0 12 3 c8_14_0 c8_14_1
private theorem h8_14 : StepInput 14 p s7_14 d8_14 t8_14 s8_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_14_m_15 (by omega) (by omega)
private def d9_14 : Vec := f5Fixture 11 14 9
private def t9_14 : Vec := f5Fixture 12 14 9
private def s9_14 : Vec := f5Fixture 10 14 9
private def f9_14 : Nat → Bool := streamI 14 p s8_14 d9_14 t9_14 s9_14 colsGL
private theorem c9_14_0 : rangeCheck 0 12 f9_14 = true := by decide +kernel
private theorem c9_14_1 : rangeCheck 12 3 f9_14 = true := by decide +kernel
private theorem c9_14_m_15 : rangeCheck 0 15 f9_14 = true := concatenate 0 12 3 c9_14_0 c9_14_1
private theorem h9_14 : StepInput 14 p s8_14 d9_14 t9_14 s9_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_14_m_15 (by omega) (by omega)
private def d10_14 : Vec := f5Fixture 11 14 10
private def t10_14 : Vec := f5Fixture 12 14 10
private def s10_14 : Vec := f5Fixture 10 14 10
private def f10_14 : Nat → Bool := streamI 14 p s9_14 d10_14 t10_14 s10_14 colsGL
private theorem c10_14_0 : rangeCheck 0 12 f10_14 = true := by decide +kernel
private theorem c10_14_1 : rangeCheck 12 3 f10_14 = true := by decide +kernel
private theorem c10_14_m_15 : rangeCheck 0 15 f10_14 = true := concatenate 0 12 3 c10_14_0 c10_14_1
private theorem h10_14 : StepInput 14 p s9_14 d10_14 t10_14 s10_14 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_14_m_15 (by omega) (by omega)
private def d11_14 : Vec := f5Fixture 11 14 11
private def t11_14 : Vec := f5Fixture 12 14 11
private def s11_14 : Vec := f5Fixture 10 14 11
private def f11_14 : Nat → Bool := streamI 14 p s10_14 d11_14 t11_14 s11_14 cols0
private theorem c11_14_0 : rangeCheck 0 12 f11_14 = true := by decide +kernel
private theorem c11_14_1 : rangeCheck 12 3 f11_14 = true := by decide +kernel
private theorem c11_14_m_15 : rangeCheck 0 15 f11_14 = true := concatenate 0 12 3 c11_14_0 c11_14_1
private theorem h11_14 : StepInput 14 p s10_14 d11_14 t11_14 s11_14 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_14_m_15 (by omega) (by omega)
private def sums_14 : Vec := f5Fixture 13 14 0
private theorem rr_14_0 : rangeCheck 0 15 (fun z => rootRowOK z a s11_14 sums_14) = true := by decide +kernel
private theorem root_14 : rootRaw 14 p a s11_14 = 9243282439869092963484060152548635 := by
  rw [root_rows 14 p a s11_14 sums_14 (fun z hz => checked_range rr_14_0 (by omega) (by omega))]; decide +kernel
private theorem rm_14_0 : rangeCheck 0 15 (fun z => rowMaxOK z (s5_14.getD z 0)) = true := by decide +kernel
private theorem lo6val_14 : lower6Raw 14 p s5_14 = f5PredLo6 14 := by decide +kernel
private theorem state5_14 : f5State5 14 = matrix 14 s5_14 := by
  have ok := setup67.down (by decide : 14 ≤ 67)
  have hp : WeightsCorrect 14 (bins 16 14) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 14 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 14 s0_14 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_14_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 14 ≤ 113) _ _ p s0_14 d1_14 t1_14 s1_14 colsGL hp hkGL h1_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s1_14 d2_14 t2_14 s2_14 colsGL hp hkGL h2_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s2_14 d3_14 t3_14 s3_14 colsGL hp hkGL h3_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s3_14 d4_14 t4_14 s4_14 colsGL hp hkGL h4_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s4_14 d5_14 t5_14 s5_14 colsGL hp hkGL h5_14]
theorem lower6_14 (pick : Nat → Nat) (hpick : ∀ z ≤ 14, pick z ≤ z) :
    round (sum (14 + 1) fun z => read (bins 16 14) 14 z * read (f5State5 14) z (pick z)) ≤ f5PredLo6 14 := by
  have ok := setup67.down (by decide : 14 ≤ 67)
  rw [state5_14]
  exact (lower6_bound p s5_14 ok.weights (fun z hz => checked_range rm_14_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_14
theorem replay_14 : f5Inside 14 = f5Predicted 14 := by
  have ok := setup67.down (by decide : 14 ≤ 67)
  have hp : WeightsCorrect 14 (bins 16 14) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 14 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 14 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 14 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_14]
  rw [mat_step (by decide : 14 ≤ 113) _ _ p s5_14 d6_14 t6_14 s6_14 colsG hp hkG h6_14]; simp only [iterate]
  rw [mat_step (by decide : 14 ≤ 113) _ _ p s6_14 d7_14 t7_14 s7_14 colsGL hp hkGL h7_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s7_14 d8_14 t8_14 s8_14 colsGL hp hkGL h8_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s8_14 d9_14 t9_14 s9_14 colsGL hp hkGL h9_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s9_14 d10_14 t10_14 s10_14 colsGL hp hkGL h10_14,
      mat_step (by decide : 14 ≤ 113) _ _ p s10_14 d11_14 t11_14 s11_14 cols0 hp hk0 h11_14]
  exact ((root_correct p a s11_14 ok.weights ok.initial).trans root_14).trans (by decide +kernel)
end Q14

section Q15
private def s0_15 : Vec := f5Fixture 10 15 0
private theorem st_15_0 : rangeCheck 0 16 (fun z => fastStartOK z (s0_15.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_15 : Vec := f5Fixture 11 15 1
private def t1_15 : Vec := f5Fixture 12 15 1
private def s1_15 : Vec := f5Fixture 10 15 1
private def f1_15 : Nat → Bool := streamI 15 p s0_15 d1_15 t1_15 s1_15 colsGL
private theorem c1_15_0 : rangeCheck 0 12 f1_15 = true := by decide +kernel
private theorem c1_15_1 : rangeCheck 12 4 f1_15 = true := by decide +kernel
private theorem c1_15_m_16 : rangeCheck 0 16 f1_15 = true := concatenate 0 12 4 c1_15_0 c1_15_1
private theorem h1_15 : StepInput 15 p s0_15 d1_15 t1_15 s1_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_15_m_16 (by omega) (by omega)
private def d2_15 : Vec := f5Fixture 11 15 2
private def t2_15 : Vec := f5Fixture 12 15 2
private def s2_15 : Vec := f5Fixture 10 15 2
private def f2_15 : Nat → Bool := streamI 15 p s1_15 d2_15 t2_15 s2_15 colsGL
private theorem c2_15_0 : rangeCheck 0 12 f2_15 = true := by decide +kernel
private theorem c2_15_1 : rangeCheck 12 4 f2_15 = true := by decide +kernel
private theorem c2_15_m_16 : rangeCheck 0 16 f2_15 = true := concatenate 0 12 4 c2_15_0 c2_15_1
private theorem h2_15 : StepInput 15 p s1_15 d2_15 t2_15 s2_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_15_m_16 (by omega) (by omega)
private def d3_15 : Vec := f5Fixture 11 15 3
private def t3_15 : Vec := f5Fixture 12 15 3
private def s3_15 : Vec := f5Fixture 10 15 3
private def f3_15 : Nat → Bool := streamI 15 p s2_15 d3_15 t3_15 s3_15 colsGL
private theorem c3_15_0 : rangeCheck 0 12 f3_15 = true := by decide +kernel
private theorem c3_15_1 : rangeCheck 12 4 f3_15 = true := by decide +kernel
private theorem c3_15_m_16 : rangeCheck 0 16 f3_15 = true := concatenate 0 12 4 c3_15_0 c3_15_1
private theorem h3_15 : StepInput 15 p s2_15 d3_15 t3_15 s3_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_15_m_16 (by omega) (by omega)
private def d4_15 : Vec := f5Fixture 11 15 4
private def t4_15 : Vec := f5Fixture 12 15 4
private def s4_15 : Vec := f5Fixture 10 15 4
private def f4_15 : Nat → Bool := streamI 15 p s3_15 d4_15 t4_15 s4_15 colsGL
private theorem c4_15_0 : rangeCheck 0 12 f4_15 = true := by decide +kernel
private theorem c4_15_1 : rangeCheck 12 4 f4_15 = true := by decide +kernel
private theorem c4_15_m_16 : rangeCheck 0 16 f4_15 = true := concatenate 0 12 4 c4_15_0 c4_15_1
private theorem h4_15 : StepInput 15 p s3_15 d4_15 t4_15 s4_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_15_m_16 (by omega) (by omega)
private def d5_15 : Vec := f5Fixture 11 15 5
private def t5_15 : Vec := f5Fixture 12 15 5
private def s5_15 : Vec := f5Fixture 10 15 5
private def f5_15 : Nat → Bool := streamI 15 p s4_15 d5_15 t5_15 s5_15 colsGL
private theorem c5_15_0 : rangeCheck 0 12 f5_15 = true := by decide +kernel
private theorem c5_15_1 : rangeCheck 12 4 f5_15 = true := by decide +kernel
private theorem c5_15_m_16 : rangeCheck 0 16 f5_15 = true := concatenate 0 12 4 c5_15_0 c5_15_1
private theorem h5_15 : StepInput 15 p s4_15 d5_15 t5_15 s5_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_15_m_16 (by omega) (by omega)
private def d6_15 : Vec := f5Fixture 11 15 6
private def t6_15 : Vec := f5Fixture 12 15 6
private def s6_15 : Vec := f5Fixture 10 15 6
private def f6_15 : Nat → Bool := streamI 15 p s5_15 d6_15 t6_15 s6_15 colsG
private theorem c6_15_0 : rangeCheck 0 12 f6_15 = true := by decide +kernel
private theorem c6_15_1 : rangeCheck 12 4 f6_15 = true := by decide +kernel
private theorem c6_15_m_16 : rangeCheck 0 16 f6_15 = true := concatenate 0 12 4 c6_15_0 c6_15_1
private theorem h6_15 : StepInput 15 p s5_15 d6_15 t6_15 s6_15 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_15_m_16 (by omega) (by omega)
private def d7_15 : Vec := f5Fixture 11 15 7
private def t7_15 : Vec := f5Fixture 12 15 7
private def s7_15 : Vec := f5Fixture 10 15 7
private def f7_15 : Nat → Bool := streamI 15 p s6_15 d7_15 t7_15 s7_15 colsGL
private theorem c7_15_0 : rangeCheck 0 12 f7_15 = true := by decide +kernel
private theorem c7_15_1 : rangeCheck 12 4 f7_15 = true := by decide +kernel
private theorem c7_15_m_16 : rangeCheck 0 16 f7_15 = true := concatenate 0 12 4 c7_15_0 c7_15_1
private theorem h7_15 : StepInput 15 p s6_15 d7_15 t7_15 s7_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_15_m_16 (by omega) (by omega)
private def d8_15 : Vec := f5Fixture 11 15 8
private def t8_15 : Vec := f5Fixture 12 15 8
private def s8_15 : Vec := f5Fixture 10 15 8
private def f8_15 : Nat → Bool := streamI 15 p s7_15 d8_15 t8_15 s8_15 colsGL
private theorem c8_15_0 : rangeCheck 0 12 f8_15 = true := by decide +kernel
private theorem c8_15_1 : rangeCheck 12 4 f8_15 = true := by decide +kernel
private theorem c8_15_m_16 : rangeCheck 0 16 f8_15 = true := concatenate 0 12 4 c8_15_0 c8_15_1
private theorem h8_15 : StepInput 15 p s7_15 d8_15 t8_15 s8_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_15_m_16 (by omega) (by omega)
private def d9_15 : Vec := f5Fixture 11 15 9
private def t9_15 : Vec := f5Fixture 12 15 9
private def s9_15 : Vec := f5Fixture 10 15 9
private def f9_15 : Nat → Bool := streamI 15 p s8_15 d9_15 t9_15 s9_15 colsGL
private theorem c9_15_0 : rangeCheck 0 12 f9_15 = true := by decide +kernel
private theorem c9_15_1 : rangeCheck 12 4 f9_15 = true := by decide +kernel
private theorem c9_15_m_16 : rangeCheck 0 16 f9_15 = true := concatenate 0 12 4 c9_15_0 c9_15_1
private theorem h9_15 : StepInput 15 p s8_15 d9_15 t9_15 s9_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_15_m_16 (by omega) (by omega)
private def d10_15 : Vec := f5Fixture 11 15 10
private def t10_15 : Vec := f5Fixture 12 15 10
private def s10_15 : Vec := f5Fixture 10 15 10
private def f10_15 : Nat → Bool := streamI 15 p s9_15 d10_15 t10_15 s10_15 colsGL
private theorem c10_15_0 : rangeCheck 0 12 f10_15 = true := by decide +kernel
private theorem c10_15_1 : rangeCheck 12 4 f10_15 = true := by decide +kernel
private theorem c10_15_m_16 : rangeCheck 0 16 f10_15 = true := concatenate 0 12 4 c10_15_0 c10_15_1
private theorem h10_15 : StepInput 15 p s9_15 d10_15 t10_15 s10_15 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_15_m_16 (by omega) (by omega)
private def d11_15 : Vec := f5Fixture 11 15 11
private def t11_15 : Vec := f5Fixture 12 15 11
private def s11_15 : Vec := f5Fixture 10 15 11
private def f11_15 : Nat → Bool := streamI 15 p s10_15 d11_15 t11_15 s11_15 cols0
private theorem c11_15_0 : rangeCheck 0 12 f11_15 = true := by decide +kernel
private theorem c11_15_1 : rangeCheck 12 4 f11_15 = true := by decide +kernel
private theorem c11_15_m_16 : rangeCheck 0 16 f11_15 = true := concatenate 0 12 4 c11_15_0 c11_15_1
private theorem h11_15 : StepInput 15 p s10_15 d11_15 t11_15 s11_15 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_15_m_16 (by omega) (by omega)
private def sums_15 : Vec := f5Fixture 13 15 0
private theorem rr_15_0 : rangeCheck 0 16 (fun z => rootRowOK z a s11_15 sums_15) = true := by decide +kernel
private theorem root_15 : rootRaw 15 p a s11_15 = 19470561497691621667166253476937474 := by
  rw [root_rows 15 p a s11_15 sums_15 (fun z hz => checked_range rr_15_0 (by omega) (by omega))]; decide +kernel
private theorem rm_15_0 : rangeCheck 0 16 (fun z => rowMaxOK z (s5_15.getD z 0)) = true := by decide +kernel
private theorem lo6val_15 : lower6Raw 15 p s5_15 = f5PredLo6 15 := by decide +kernel
private theorem state5_15 : f5State5 15 = matrix 15 s5_15 := by
  have ok := setup67.down (by decide : 15 ≤ 67)
  have hp : WeightsCorrect 15 (bins 16 15) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 15 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 15 s0_15 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_15_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 15 ≤ 113) _ _ p s0_15 d1_15 t1_15 s1_15 colsGL hp hkGL h1_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s1_15 d2_15 t2_15 s2_15 colsGL hp hkGL h2_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s2_15 d3_15 t3_15 s3_15 colsGL hp hkGL h3_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s3_15 d4_15 t4_15 s4_15 colsGL hp hkGL h4_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s4_15 d5_15 t5_15 s5_15 colsGL hp hkGL h5_15]
theorem lower6_15 (pick : Nat → Nat) (hpick : ∀ z ≤ 15, pick z ≤ z) :
    round (sum (15 + 1) fun z => read (bins 16 15) 15 z * read (f5State5 15) z (pick z)) ≤ f5PredLo6 15 := by
  have ok := setup67.down (by decide : 15 ≤ 67)
  rw [state5_15]
  exact (lower6_bound p s5_15 ok.weights (fun z hz => checked_range rm_15_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_15
theorem replay_15 : f5Inside 15 = f5Predicted 15 := by
  have ok := setup67.down (by decide : 15 ≤ 67)
  have hp : WeightsCorrect 15 (bins 16 15) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 15 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 15 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 15 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_15]
  rw [mat_step (by decide : 15 ≤ 113) _ _ p s5_15 d6_15 t6_15 s6_15 colsG hp hkG h6_15]; simp only [iterate]
  rw [mat_step (by decide : 15 ≤ 113) _ _ p s6_15 d7_15 t7_15 s7_15 colsGL hp hkGL h7_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s7_15 d8_15 t8_15 s8_15 colsGL hp hkGL h8_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s8_15 d9_15 t9_15 s9_15 colsGL hp hkGL h9_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s9_15 d10_15 t10_15 s10_15 colsGL hp hkGL h10_15,
      mat_step (by decide : 15 ≤ 113) _ _ p s10_15 d11_15 t11_15 s11_15 cols0 hp hk0 h11_15]
  exact ((root_correct p a s11_15 ok.weights ok.initial).trans root_15).trans (by decide +kernel)
end Q15

section Q16
private def s0_16 : Vec := f5Fixture 10 16 0
private theorem st_16_0 : rangeCheck 0 17 (fun z => fastStartOK z (s0_16.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_16 : Vec := f5Fixture 11 16 1
private def t1_16 : Vec := f5Fixture 12 16 1
private def s1_16 : Vec := f5Fixture 10 16 1
private def f1_16 : Nat → Bool := streamI 16 p s0_16 d1_16 t1_16 s1_16 colsGL
private theorem c1_16_0 : rangeCheck 0 12 f1_16 = true := by decide +kernel
private theorem c1_16_1 : rangeCheck 12 5 f1_16 = true := by decide +kernel
private theorem c1_16_m_17 : rangeCheck 0 17 f1_16 = true := concatenate 0 12 5 c1_16_0 c1_16_1
private theorem h1_16 : StepInput 16 p s0_16 d1_16 t1_16 s1_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_16_m_17 (by omega) (by omega)
private def d2_16 : Vec := f5Fixture 11 16 2
private def t2_16 : Vec := f5Fixture 12 16 2
private def s2_16 : Vec := f5Fixture 10 16 2
private def f2_16 : Nat → Bool := streamI 16 p s1_16 d2_16 t2_16 s2_16 colsGL
private theorem c2_16_0 : rangeCheck 0 12 f2_16 = true := by decide +kernel
private theorem c2_16_1 : rangeCheck 12 5 f2_16 = true := by decide +kernel
private theorem c2_16_m_17 : rangeCheck 0 17 f2_16 = true := concatenate 0 12 5 c2_16_0 c2_16_1
private theorem h2_16 : StepInput 16 p s1_16 d2_16 t2_16 s2_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_16_m_17 (by omega) (by omega)
private def d3_16 : Vec := f5Fixture 11 16 3
private def t3_16 : Vec := f5Fixture 12 16 3
private def s3_16 : Vec := f5Fixture 10 16 3
private def f3_16 : Nat → Bool := streamI 16 p s2_16 d3_16 t3_16 s3_16 colsGL
private theorem c3_16_0 : rangeCheck 0 12 f3_16 = true := by decide +kernel
private theorem c3_16_1 : rangeCheck 12 5 f3_16 = true := by decide +kernel
private theorem c3_16_m_17 : rangeCheck 0 17 f3_16 = true := concatenate 0 12 5 c3_16_0 c3_16_1
private theorem h3_16 : StepInput 16 p s2_16 d3_16 t3_16 s3_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_16_m_17 (by omega) (by omega)
private def d4_16 : Vec := f5Fixture 11 16 4
private def t4_16 : Vec := f5Fixture 12 16 4
private def s4_16 : Vec := f5Fixture 10 16 4
private def f4_16 : Nat → Bool := streamI 16 p s3_16 d4_16 t4_16 s4_16 colsGL
private theorem c4_16_0 : rangeCheck 0 12 f4_16 = true := by decide +kernel
private theorem c4_16_1 : rangeCheck 12 5 f4_16 = true := by decide +kernel
private theorem c4_16_m_17 : rangeCheck 0 17 f4_16 = true := concatenate 0 12 5 c4_16_0 c4_16_1
private theorem h4_16 : StepInput 16 p s3_16 d4_16 t4_16 s4_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_16_m_17 (by omega) (by omega)
private def d5_16 : Vec := f5Fixture 11 16 5
private def t5_16 : Vec := f5Fixture 12 16 5
private def s5_16 : Vec := f5Fixture 10 16 5
private def f5_16 : Nat → Bool := streamI 16 p s4_16 d5_16 t5_16 s5_16 colsGL
private theorem c5_16_0 : rangeCheck 0 12 f5_16 = true := by decide +kernel
private theorem c5_16_1 : rangeCheck 12 5 f5_16 = true := by decide +kernel
private theorem c5_16_m_17 : rangeCheck 0 17 f5_16 = true := concatenate 0 12 5 c5_16_0 c5_16_1
private theorem h5_16 : StepInput 16 p s4_16 d5_16 t5_16 s5_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_16_m_17 (by omega) (by omega)
private def d6_16 : Vec := f5Fixture 11 16 6
private def t6_16 : Vec := f5Fixture 12 16 6
private def s6_16 : Vec := f5Fixture 10 16 6
private def f6_16 : Nat → Bool := streamI 16 p s5_16 d6_16 t6_16 s6_16 colsG
private theorem c6_16_0 : rangeCheck 0 12 f6_16 = true := by decide +kernel
private theorem c6_16_1 : rangeCheck 12 5 f6_16 = true := by decide +kernel
private theorem c6_16_m_17 : rangeCheck 0 17 f6_16 = true := concatenate 0 12 5 c6_16_0 c6_16_1
private theorem h6_16 : StepInput 16 p s5_16 d6_16 t6_16 s6_16 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_16_m_17 (by omega) (by omega)
private def d7_16 : Vec := f5Fixture 11 16 7
private def t7_16 : Vec := f5Fixture 12 16 7
private def s7_16 : Vec := f5Fixture 10 16 7
private def f7_16 : Nat → Bool := streamI 16 p s6_16 d7_16 t7_16 s7_16 colsGL
private theorem c7_16_0 : rangeCheck 0 12 f7_16 = true := by decide +kernel
private theorem c7_16_1 : rangeCheck 12 5 f7_16 = true := by decide +kernel
private theorem c7_16_m_17 : rangeCheck 0 17 f7_16 = true := concatenate 0 12 5 c7_16_0 c7_16_1
private theorem h7_16 : StepInput 16 p s6_16 d7_16 t7_16 s7_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_16_m_17 (by omega) (by omega)
private def d8_16 : Vec := f5Fixture 11 16 8
private def t8_16 : Vec := f5Fixture 12 16 8
private def s8_16 : Vec := f5Fixture 10 16 8
private def f8_16 : Nat → Bool := streamI 16 p s7_16 d8_16 t8_16 s8_16 colsGL
private theorem c8_16_0 : rangeCheck 0 12 f8_16 = true := by decide +kernel
private theorem c8_16_1 : rangeCheck 12 5 f8_16 = true := by decide +kernel
private theorem c8_16_m_17 : rangeCheck 0 17 f8_16 = true := concatenate 0 12 5 c8_16_0 c8_16_1
private theorem h8_16 : StepInput 16 p s7_16 d8_16 t8_16 s8_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_16_m_17 (by omega) (by omega)
private def d9_16 : Vec := f5Fixture 11 16 9
private def t9_16 : Vec := f5Fixture 12 16 9
private def s9_16 : Vec := f5Fixture 10 16 9
private def f9_16 : Nat → Bool := streamI 16 p s8_16 d9_16 t9_16 s9_16 colsGL
private theorem c9_16_0 : rangeCheck 0 12 f9_16 = true := by decide +kernel
private theorem c9_16_1 : rangeCheck 12 5 f9_16 = true := by decide +kernel
private theorem c9_16_m_17 : rangeCheck 0 17 f9_16 = true := concatenate 0 12 5 c9_16_0 c9_16_1
private theorem h9_16 : StepInput 16 p s8_16 d9_16 t9_16 s9_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_16_m_17 (by omega) (by omega)
private def d10_16 : Vec := f5Fixture 11 16 10
private def t10_16 : Vec := f5Fixture 12 16 10
private def s10_16 : Vec := f5Fixture 10 16 10
private def f10_16 : Nat → Bool := streamI 16 p s9_16 d10_16 t10_16 s10_16 colsGL
private theorem c10_16_0 : rangeCheck 0 12 f10_16 = true := by decide +kernel
private theorem c10_16_1 : rangeCheck 12 5 f10_16 = true := by decide +kernel
private theorem c10_16_m_17 : rangeCheck 0 17 f10_16 = true := concatenate 0 12 5 c10_16_0 c10_16_1
private theorem h10_16 : StepInput 16 p s9_16 d10_16 t10_16 s10_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_16_m_17 (by omega) (by omega)
private def d11_16 : Vec := f5Fixture 11 16 11
private def t11_16 : Vec := f5Fixture 12 16 11
private def s11_16 : Vec := f5Fixture 10 16 11
private def f11_16 : Nat → Bool := streamI 16 p s10_16 d11_16 t11_16 s11_16 cols0
private theorem c11_16_0 : rangeCheck 0 12 f11_16 = true := by decide +kernel
private theorem c11_16_1 : rangeCheck 12 5 f11_16 = true := by decide +kernel
private theorem c11_16_m_17 : rangeCheck 0 17 f11_16 = true := concatenate 0 12 5 c11_16_0 c11_16_1
private theorem h11_16 : StepInput 16 p s10_16 d11_16 t11_16 s11_16 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_16_m_17 (by omega) (by omega)
private def sums_16 : Vec := f5Fixture 13 16 0
private theorem rr_16_0 : rangeCheck 0 17 (fun z => rootRowOK z a s11_16 sums_16) = true := by decide +kernel
private theorem root_16 : rootRaw 16 p a s11_16 = 39670261642272761378617455944867067 := by
  rw [root_rows 16 p a s11_16 sums_16 (fun z hz => checked_range rr_16_0 (by omega) (by omega))]; decide +kernel
private theorem rm_16_0 : rangeCheck 0 17 (fun z => rowMaxOK z (s5_16.getD z 0)) = true := by decide +kernel
private theorem lo6val_16 : lower6Raw 16 p s5_16 = f5PredLo6 16 := by decide +kernel
private theorem state5_16 : f5State5 16 = matrix 16 s5_16 := by
  have ok := setup67.down (by decide : 16 ≤ 67)
  have hp : WeightsCorrect 16 (bins 16 16) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 16 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 16 s0_16 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_16_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 16 ≤ 113) _ _ p s0_16 d1_16 t1_16 s1_16 colsGL hp hkGL h1_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s1_16 d2_16 t2_16 s2_16 colsGL hp hkGL h2_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s2_16 d3_16 t3_16 s3_16 colsGL hp hkGL h3_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s3_16 d4_16 t4_16 s4_16 colsGL hp hkGL h4_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s4_16 d5_16 t5_16 s5_16 colsGL hp hkGL h5_16]
theorem lower6_16 (pick : Nat → Nat) (hpick : ∀ z ≤ 16, pick z ≤ z) :
    round (sum (16 + 1) fun z => read (bins 16 16) 16 z * read (f5State5 16) z (pick z)) ≤ f5PredLo6 16 := by
  have ok := setup67.down (by decide : 16 ≤ 67)
  rw [state5_16]
  exact (lower6_bound p s5_16 ok.weights (fun z hz => checked_range rm_16_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_16
theorem replay_16 : f5Inside 16 = f5Predicted 16 := by
  have ok := setup67.down (by decide : 16 ≤ 67)
  have hp : WeightsCorrect 16 (bins 16 16) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 16 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 16 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 16 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_16]
  rw [mat_step (by decide : 16 ≤ 113) _ _ p s5_16 d6_16 t6_16 s6_16 colsG hp hkG h6_16]; simp only [iterate]
  rw [mat_step (by decide : 16 ≤ 113) _ _ p s6_16 d7_16 t7_16 s7_16 colsGL hp hkGL h7_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s7_16 d8_16 t8_16 s8_16 colsGL hp hkGL h8_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s8_16 d9_16 t9_16 s9_16 colsGL hp hkGL h9_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s9_16 d10_16 t10_16 s10_16 colsGL hp hkGL h10_16,
      mat_step (by decide : 16 ≤ 113) _ _ p s10_16 d11_16 t11_16 s11_16 cols0 hp hk0 h11_16]
  exact ((root_correct p a s11_16 ok.weights ok.initial).trans root_16).trans (by decide +kernel)
private def u0_16 : Vec := f5Fixture 14 16 0
private theorem ust_16_0 : rangeCheck 0 17 (fun z => fastStartOK z (u0_16.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_16 : Vec := f5Fixture 15 16 1
private def ut1_16 : Vec := f5Fixture 16 16 1
private def u1_16 : Vec := f5Fixture 14 16 1
private def uf1_16 : Nat → Bool := streamI 16 p u0_16 ud1_16 ut1_16 u1_16 colsGL
private theorem uc1_16_0 : rangeCheck 0 12 uf1_16 = true := by decide +kernel
private theorem uc1_16_1 : rangeCheck 12 5 uf1_16 = true := by decide +kernel
private theorem uc1_16_m_17 : rangeCheck 0 17 uf1_16 = true := concatenate 0 12 5 uc1_16_0 uc1_16_1
private theorem uh1_16 : StepInput 16 p u0_16 ud1_16 ut1_16 u1_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_16_m_17 (by omega) (by omega)
private def ud2_16 : Vec := f5Fixture 15 16 2
private def ut2_16 : Vec := f5Fixture 16 16 2
private def u2_16 : Vec := f5Fixture 14 16 2
private def uf2_16 : Nat → Bool := streamI 16 p u1_16 ud2_16 ut2_16 u2_16 colsGL
private theorem uc2_16_0 : rangeCheck 0 12 uf2_16 = true := by decide +kernel
private theorem uc2_16_1 : rangeCheck 12 5 uf2_16 = true := by decide +kernel
private theorem uc2_16_m_17 : rangeCheck 0 17 uf2_16 = true := concatenate 0 12 5 uc2_16_0 uc2_16_1
private theorem uh2_16 : StepInput 16 p u1_16 ud2_16 ut2_16 u2_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_16_m_17 (by omega) (by omega)
private def ud3_16 : Vec := f5Fixture 15 16 3
private def ut3_16 : Vec := f5Fixture 16 16 3
private def u3_16 : Vec := f5Fixture 14 16 3
private def uf3_16 : Nat → Bool := streamI 16 p u2_16 ud3_16 ut3_16 u3_16 colsGL
private theorem uc3_16_0 : rangeCheck 0 12 uf3_16 = true := by decide +kernel
private theorem uc3_16_1 : rangeCheck 12 5 uf3_16 = true := by decide +kernel
private theorem uc3_16_m_17 : rangeCheck 0 17 uf3_16 = true := concatenate 0 12 5 uc3_16_0 uc3_16_1
private theorem uh3_16 : StepInput 16 p u2_16 ud3_16 ut3_16 u3_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_16_m_17 (by omega) (by omega)
private def ud4_16 : Vec := f5Fixture 15 16 4
private def ut4_16 : Vec := f5Fixture 16 16 4
private def u4_16 : Vec := f5Fixture 14 16 4
private def uf4_16 : Nat → Bool := streamI 16 p u3_16 ud4_16 ut4_16 u4_16 colsGL
private theorem uc4_16_0 : rangeCheck 0 12 uf4_16 = true := by decide +kernel
private theorem uc4_16_1 : rangeCheck 12 5 uf4_16 = true := by decide +kernel
private theorem uc4_16_m_17 : rangeCheck 0 17 uf4_16 = true := concatenate 0 12 5 uc4_16_0 uc4_16_1
private theorem uh4_16 : StepInput 16 p u3_16 ud4_16 ut4_16 u4_16 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_16_m_17 (by omega) (by omega)
private def ud5_16 : Vec := f5Fixture 15 16 5
private def ut5_16 : Vec := f5Fixture 16 16 5
private def u5_16 : Vec := f5Fixture 14 16 5
private def uf5_16 : Nat → Bool := streamI 16 p u4_16 ud5_16 ut5_16 u5_16 cols0
private theorem uc5_16_0 : rangeCheck 0 12 uf5_16 = true := by decide +kernel
private theorem uc5_16_1 : rangeCheck 12 5 uf5_16 = true := by decide +kernel
private theorem uc5_16_m_17 : rangeCheck 0 17 uf5_16 = true := concatenate 0 12 5 uc5_16_0 uc5_16_1
private theorem uh5_16 : StepInput 16 p u4_16 ud5_16 ut5_16 u5_16 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_16_m_17 (by omega) (by omega)
private def usums_16 : Vec := f5Fixture 17 16 0
private theorem urr_16_0 : rangeCheck 0 17 (fun z => rootRowOK z a u5_16 usums_16) = true := by decide +kernel
private theorem uroot_16 : rootRaw 16 p a u5_16 = 472315219773913954640788268729779390421455143034084 := by
  rw [root_rows 16 p a u5_16 usums_16 (fun z hz => checked_range urr_16_0 (by omega) (by omega))]; decide +kernel
theorem upper6_16 : f5InUpper6 16 = f5PredUp6 16 := by
  have ok := setup67.down (by decide : 16 ≤ 67)
  have hp : WeightsCorrect 16 (bins 16 16) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 16 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 16 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 16 u0_16 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_16_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 16 ≤ 113) _ _ p u0_16 ud1_16 ut1_16 u1_16 colsGL hp hkGL uh1_16,
      mat_step (by decide : 16 ≤ 113) _ _ p u1_16 ud2_16 ut2_16 u2_16 colsGL hp hkGL uh2_16,
      mat_step (by decide : 16 ≤ 113) _ _ p u2_16 ud3_16 ut3_16 u3_16 colsGL hp hkGL uh3_16,
      mat_step (by decide : 16 ≤ 113) _ _ p u3_16 ud4_16 ut4_16 u4_16 colsGL hp hkGL uh4_16,
      mat_step (by decide : 16 ≤ 113) _ _ p u4_16 ud5_16 ut5_16 u5_16 cols0 hp hk0 uh5_16]
  exact ((root_correct p a u5_16 ok.weights ok.initial).trans uroot_16).trans (by decide +kernel)
end Q16

section Q17
private def s0_17 : Vec := f5Fixture 10 17 0
private theorem st_17_0 : rangeCheck 0 18 (fun z => fastStartOK z (s0_17.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_17 : Vec := f5Fixture 11 17 1
private def t1_17 : Vec := f5Fixture 12 17 1
private def s1_17 : Vec := f5Fixture 10 17 1
private def f1_17 : Nat → Bool := streamI 17 p s0_17 d1_17 t1_17 s1_17 colsGL
private theorem c1_17_0 : rangeCheck 0 12 f1_17 = true := by decide +kernel
private theorem c1_17_1 : rangeCheck 12 6 f1_17 = true := by decide +kernel
private theorem c1_17_m_18 : rangeCheck 0 18 f1_17 = true := concatenate 0 12 6 c1_17_0 c1_17_1
private theorem h1_17 : StepInput 17 p s0_17 d1_17 t1_17 s1_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_17_m_18 (by omega) (by omega)
private def d2_17 : Vec := f5Fixture 11 17 2
private def t2_17 : Vec := f5Fixture 12 17 2
private def s2_17 : Vec := f5Fixture 10 17 2
private def f2_17 : Nat → Bool := streamI 17 p s1_17 d2_17 t2_17 s2_17 colsGL
private theorem c2_17_0 : rangeCheck 0 12 f2_17 = true := by decide +kernel
private theorem c2_17_1 : rangeCheck 12 6 f2_17 = true := by decide +kernel
private theorem c2_17_m_18 : rangeCheck 0 18 f2_17 = true := concatenate 0 12 6 c2_17_0 c2_17_1
private theorem h2_17 : StepInput 17 p s1_17 d2_17 t2_17 s2_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_17_m_18 (by omega) (by omega)
private def d3_17 : Vec := f5Fixture 11 17 3
private def t3_17 : Vec := f5Fixture 12 17 3
private def s3_17 : Vec := f5Fixture 10 17 3
private def f3_17 : Nat → Bool := streamI 17 p s2_17 d3_17 t3_17 s3_17 colsGL
private theorem c3_17_0 : rangeCheck 0 12 f3_17 = true := by decide +kernel
private theorem c3_17_1 : rangeCheck 12 6 f3_17 = true := by decide +kernel
private theorem c3_17_m_18 : rangeCheck 0 18 f3_17 = true := concatenate 0 12 6 c3_17_0 c3_17_1
private theorem h3_17 : StepInput 17 p s2_17 d3_17 t3_17 s3_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_17_m_18 (by omega) (by omega)
private def d4_17 : Vec := f5Fixture 11 17 4
private def t4_17 : Vec := f5Fixture 12 17 4
private def s4_17 : Vec := f5Fixture 10 17 4
private def f4_17 : Nat → Bool := streamI 17 p s3_17 d4_17 t4_17 s4_17 colsGL
private theorem c4_17_0 : rangeCheck 0 12 f4_17 = true := by decide +kernel
private theorem c4_17_1 : rangeCheck 12 6 f4_17 = true := by decide +kernel
private theorem c4_17_m_18 : rangeCheck 0 18 f4_17 = true := concatenate 0 12 6 c4_17_0 c4_17_1
private theorem h4_17 : StepInput 17 p s3_17 d4_17 t4_17 s4_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_17_m_18 (by omega) (by omega)
private def d5_17 : Vec := f5Fixture 11 17 5
private def t5_17 : Vec := f5Fixture 12 17 5
private def s5_17 : Vec := f5Fixture 10 17 5
private def f5_17 : Nat → Bool := streamI 17 p s4_17 d5_17 t5_17 s5_17 colsGL
private theorem c5_17_0 : rangeCheck 0 12 f5_17 = true := by decide +kernel
private theorem c5_17_1 : rangeCheck 12 6 f5_17 = true := by decide +kernel
private theorem c5_17_m_18 : rangeCheck 0 18 f5_17 = true := concatenate 0 12 6 c5_17_0 c5_17_1
private theorem h5_17 : StepInput 17 p s4_17 d5_17 t5_17 s5_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_17_m_18 (by omega) (by omega)
private def d6_17 : Vec := f5Fixture 11 17 6
private def t6_17 : Vec := f5Fixture 12 17 6
private def s6_17 : Vec := f5Fixture 10 17 6
private def f6_17 : Nat → Bool := streamI 17 p s5_17 d6_17 t6_17 s6_17 colsG
private theorem c6_17_0 : rangeCheck 0 12 f6_17 = true := by decide +kernel
private theorem c6_17_1 : rangeCheck 12 6 f6_17 = true := by decide +kernel
private theorem c6_17_m_18 : rangeCheck 0 18 f6_17 = true := concatenate 0 12 6 c6_17_0 c6_17_1
private theorem h6_17 : StepInput 17 p s5_17 d6_17 t6_17 s6_17 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_17_m_18 (by omega) (by omega)
private def d7_17 : Vec := f5Fixture 11 17 7
private def t7_17 : Vec := f5Fixture 12 17 7
private def s7_17 : Vec := f5Fixture 10 17 7
private def f7_17 : Nat → Bool := streamI 17 p s6_17 d7_17 t7_17 s7_17 colsGL
private theorem c7_17_0 : rangeCheck 0 12 f7_17 = true := by decide +kernel
private theorem c7_17_1 : rangeCheck 12 6 f7_17 = true := by decide +kernel
private theorem c7_17_m_18 : rangeCheck 0 18 f7_17 = true := concatenate 0 12 6 c7_17_0 c7_17_1
private theorem h7_17 : StepInput 17 p s6_17 d7_17 t7_17 s7_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_17_m_18 (by omega) (by omega)
private def d8_17 : Vec := f5Fixture 11 17 8
private def t8_17 : Vec := f5Fixture 12 17 8
private def s8_17 : Vec := f5Fixture 10 17 8
private def f8_17 : Nat → Bool := streamI 17 p s7_17 d8_17 t8_17 s8_17 colsGL
private theorem c8_17_0 : rangeCheck 0 12 f8_17 = true := by decide +kernel
private theorem c8_17_1 : rangeCheck 12 6 f8_17 = true := by decide +kernel
private theorem c8_17_m_18 : rangeCheck 0 18 f8_17 = true := concatenate 0 12 6 c8_17_0 c8_17_1
private theorem h8_17 : StepInput 17 p s7_17 d8_17 t8_17 s8_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_17_m_18 (by omega) (by omega)
private def d9_17 : Vec := f5Fixture 11 17 9
private def t9_17 : Vec := f5Fixture 12 17 9
private def s9_17 : Vec := f5Fixture 10 17 9
private def f9_17 : Nat → Bool := streamI 17 p s8_17 d9_17 t9_17 s9_17 colsGL
private theorem c9_17_0 : rangeCheck 0 12 f9_17 = true := by decide +kernel
private theorem c9_17_1 : rangeCheck 12 6 f9_17 = true := by decide +kernel
private theorem c9_17_m_18 : rangeCheck 0 18 f9_17 = true := concatenate 0 12 6 c9_17_0 c9_17_1
private theorem h9_17 : StepInput 17 p s8_17 d9_17 t9_17 s9_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_17_m_18 (by omega) (by omega)
private def d10_17 : Vec := f5Fixture 11 17 10
private def t10_17 : Vec := f5Fixture 12 17 10
private def s10_17 : Vec := f5Fixture 10 17 10
private def f10_17 : Nat → Bool := streamI 17 p s9_17 d10_17 t10_17 s10_17 colsGL
private theorem c10_17_0 : rangeCheck 0 12 f10_17 = true := by decide +kernel
private theorem c10_17_1 : rangeCheck 12 6 f10_17 = true := by decide +kernel
private theorem c10_17_m_18 : rangeCheck 0 18 f10_17 = true := concatenate 0 12 6 c10_17_0 c10_17_1
private theorem h10_17 : StepInput 17 p s9_17 d10_17 t10_17 s10_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_17_m_18 (by omega) (by omega)
private def d11_17 : Vec := f5Fixture 11 17 11
private def t11_17 : Vec := f5Fixture 12 17 11
private def s11_17 : Vec := f5Fixture 10 17 11
private def f11_17 : Nat → Bool := streamI 17 p s10_17 d11_17 t11_17 s11_17 cols0
private theorem c11_17_0 : rangeCheck 0 12 f11_17 = true := by decide +kernel
private theorem c11_17_1 : rangeCheck 12 6 f11_17 = true := by decide +kernel
private theorem c11_17_m_18 : rangeCheck 0 18 f11_17 = true := concatenate 0 12 6 c11_17_0 c11_17_1
private theorem h11_17 : StepInput 17 p s10_17 d11_17 t11_17 s11_17 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_17_m_18 (by omega) (by omega)
private def sums_17 : Vec := f5Fixture 13 17 0
private theorem rr_17_0 : rangeCheck 0 18 (fun z => rootRowOK z a s11_17 sums_17) = true := by decide +kernel
private theorem root_17 : rootRaw 17 p a s11_17 = 78440989324543012716361396035430051 := by
  rw [root_rows 17 p a s11_17 sums_17 (fun z hz => checked_range rr_17_0 (by omega) (by omega))]; decide +kernel
private theorem rm_17_0 : rangeCheck 0 18 (fun z => rowMaxOK z (s5_17.getD z 0)) = true := by decide +kernel
private theorem lo6val_17 : lower6Raw 17 p s5_17 = f5PredLo6 17 := by decide +kernel
private theorem state5_17 : f5State5 17 = matrix 17 s5_17 := by
  have ok := setup67.down (by decide : 17 ≤ 67)
  have hp : WeightsCorrect 17 (bins 16 17) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 17 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 17 s0_17 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_17_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 17 ≤ 113) _ _ p s0_17 d1_17 t1_17 s1_17 colsGL hp hkGL h1_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s1_17 d2_17 t2_17 s2_17 colsGL hp hkGL h2_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s2_17 d3_17 t3_17 s3_17 colsGL hp hkGL h3_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s3_17 d4_17 t4_17 s4_17 colsGL hp hkGL h4_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s4_17 d5_17 t5_17 s5_17 colsGL hp hkGL h5_17]
theorem lower6_17 (pick : Nat → Nat) (hpick : ∀ z ≤ 17, pick z ≤ z) :
    round (sum (17 + 1) fun z => read (bins 16 17) 17 z * read (f5State5 17) z (pick z)) ≤ f5PredLo6 17 := by
  have ok := setup67.down (by decide : 17 ≤ 67)
  rw [state5_17]
  exact (lower6_bound p s5_17 ok.weights (fun z hz => checked_range rm_17_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_17
theorem replay_17 : f5Inside 17 = f5Predicted 17 := by
  have ok := setup67.down (by decide : 17 ≤ 67)
  have hp : WeightsCorrect 17 (bins 16 17) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 17 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 17 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 17 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_17]
  rw [mat_step (by decide : 17 ≤ 113) _ _ p s5_17 d6_17 t6_17 s6_17 colsG hp hkG h6_17]; simp only [iterate]
  rw [mat_step (by decide : 17 ≤ 113) _ _ p s6_17 d7_17 t7_17 s7_17 colsGL hp hkGL h7_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s7_17 d8_17 t8_17 s8_17 colsGL hp hkGL h8_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s8_17 d9_17 t9_17 s9_17 colsGL hp hkGL h9_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s9_17 d10_17 t10_17 s10_17 colsGL hp hkGL h10_17,
      mat_step (by decide : 17 ≤ 113) _ _ p s10_17 d11_17 t11_17 s11_17 cols0 hp hk0 h11_17]
  exact ((root_correct p a s11_17 ok.weights ok.initial).trans root_17).trans (by decide +kernel)
private def u0_17 : Vec := f5Fixture 14 17 0
private theorem ust_17_0 : rangeCheck 0 18 (fun z => fastStartOK z (u0_17.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_17 : Vec := f5Fixture 15 17 1
private def ut1_17 : Vec := f5Fixture 16 17 1
private def u1_17 : Vec := f5Fixture 14 17 1
private def uf1_17 : Nat → Bool := streamI 17 p u0_17 ud1_17 ut1_17 u1_17 colsGL
private theorem uc1_17_0 : rangeCheck 0 12 uf1_17 = true := by decide +kernel
private theorem uc1_17_1 : rangeCheck 12 6 uf1_17 = true := by decide +kernel
private theorem uc1_17_m_18 : rangeCheck 0 18 uf1_17 = true := concatenate 0 12 6 uc1_17_0 uc1_17_1
private theorem uh1_17 : StepInput 17 p u0_17 ud1_17 ut1_17 u1_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_17_m_18 (by omega) (by omega)
private def ud2_17 : Vec := f5Fixture 15 17 2
private def ut2_17 : Vec := f5Fixture 16 17 2
private def u2_17 : Vec := f5Fixture 14 17 2
private def uf2_17 : Nat → Bool := streamI 17 p u1_17 ud2_17 ut2_17 u2_17 colsGL
private theorem uc2_17_0 : rangeCheck 0 12 uf2_17 = true := by decide +kernel
private theorem uc2_17_1 : rangeCheck 12 6 uf2_17 = true := by decide +kernel
private theorem uc2_17_m_18 : rangeCheck 0 18 uf2_17 = true := concatenate 0 12 6 uc2_17_0 uc2_17_1
private theorem uh2_17 : StepInput 17 p u1_17 ud2_17 ut2_17 u2_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_17_m_18 (by omega) (by omega)
private def ud3_17 : Vec := f5Fixture 15 17 3
private def ut3_17 : Vec := f5Fixture 16 17 3
private def u3_17 : Vec := f5Fixture 14 17 3
private def uf3_17 : Nat → Bool := streamI 17 p u2_17 ud3_17 ut3_17 u3_17 colsGL
private theorem uc3_17_0 : rangeCheck 0 12 uf3_17 = true := by decide +kernel
private theorem uc3_17_1 : rangeCheck 12 6 uf3_17 = true := by decide +kernel
private theorem uc3_17_m_18 : rangeCheck 0 18 uf3_17 = true := concatenate 0 12 6 uc3_17_0 uc3_17_1
private theorem uh3_17 : StepInput 17 p u2_17 ud3_17 ut3_17 u3_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_17_m_18 (by omega) (by omega)
private def ud4_17 : Vec := f5Fixture 15 17 4
private def ut4_17 : Vec := f5Fixture 16 17 4
private def u4_17 : Vec := f5Fixture 14 17 4
private def uf4_17 : Nat → Bool := streamI 17 p u3_17 ud4_17 ut4_17 u4_17 colsGL
private theorem uc4_17_0 : rangeCheck 0 12 uf4_17 = true := by decide +kernel
private theorem uc4_17_1 : rangeCheck 12 6 uf4_17 = true := by decide +kernel
private theorem uc4_17_m_18 : rangeCheck 0 18 uf4_17 = true := concatenate 0 12 6 uc4_17_0 uc4_17_1
private theorem uh4_17 : StepInput 17 p u3_17 ud4_17 ut4_17 u4_17 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_17_m_18 (by omega) (by omega)
private def ud5_17 : Vec := f5Fixture 15 17 5
private def ut5_17 : Vec := f5Fixture 16 17 5
private def u5_17 : Vec := f5Fixture 14 17 5
private def uf5_17 : Nat → Bool := streamI 17 p u4_17 ud5_17 ut5_17 u5_17 cols0
private theorem uc5_17_0 : rangeCheck 0 12 uf5_17 = true := by decide +kernel
private theorem uc5_17_1 : rangeCheck 12 6 uf5_17 = true := by decide +kernel
private theorem uc5_17_m_18 : rangeCheck 0 18 uf5_17 = true := concatenate 0 12 6 uc5_17_0 uc5_17_1
private theorem uh5_17 : StepInput 17 p u4_17 ud5_17 ut5_17 u5_17 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_17_m_18 (by omega) (by omega)
private def usums_17 : Vec := f5Fixture 17 17 0
private theorem urr_17_0 : rangeCheck 0 18 (fun z => rootRowOK z a u5_17 usums_17) = true := by decide +kernel
private theorem uroot_17 : rootRaw 17 p a u5_17 = 690383201107687050719217847682633554371863397290637 := by
  rw [root_rows 17 p a u5_17 usums_17 (fun z hz => checked_range urr_17_0 (by omega) (by omega))]; decide +kernel
theorem upper6_17 : f5InUpper6 17 = f5PredUp6 17 := by
  have ok := setup67.down (by decide : 17 ≤ 67)
  have hp : WeightsCorrect 17 (bins 16 17) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 17 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 17 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 17 u0_17 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_17_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 17 ≤ 113) _ _ p u0_17 ud1_17 ut1_17 u1_17 colsGL hp hkGL uh1_17,
      mat_step (by decide : 17 ≤ 113) _ _ p u1_17 ud2_17 ut2_17 u2_17 colsGL hp hkGL uh2_17,
      mat_step (by decide : 17 ≤ 113) _ _ p u2_17 ud3_17 ut3_17 u3_17 colsGL hp hkGL uh3_17,
      mat_step (by decide : 17 ≤ 113) _ _ p u3_17 ud4_17 ut4_17 u4_17 colsGL hp hkGL uh4_17,
      mat_step (by decide : 17 ≤ 113) _ _ p u4_17 ud5_17 ut5_17 u5_17 cols0 hp hk0 uh5_17]
  exact ((root_correct p a u5_17 ok.weights ok.initial).trans uroot_17).trans (by decide +kernel)
end Q17

section Q18
private def s0_18 : Vec := f5Fixture 10 18 0
private theorem st_18_0 : rangeCheck 0 19 (fun z => fastStartOK z (s0_18.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_18 : Vec := f5Fixture 11 18 1
private def t1_18 : Vec := f5Fixture 12 18 1
private def s1_18 : Vec := f5Fixture 10 18 1
private def f1_18 : Nat → Bool := streamI 18 p s0_18 d1_18 t1_18 s1_18 colsGL
private theorem c1_18_0 : rangeCheck 0 12 f1_18 = true := by decide +kernel
private theorem c1_18_1 : rangeCheck 12 7 f1_18 = true := by decide +kernel
private theorem c1_18_m_19 : rangeCheck 0 19 f1_18 = true := concatenate 0 12 7 c1_18_0 c1_18_1
private theorem h1_18 : StepInput 18 p s0_18 d1_18 t1_18 s1_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_18_m_19 (by omega) (by omega)
private def d2_18 : Vec := f5Fixture 11 18 2
private def t2_18 : Vec := f5Fixture 12 18 2
private def s2_18 : Vec := f5Fixture 10 18 2
private def f2_18 : Nat → Bool := streamI 18 p s1_18 d2_18 t2_18 s2_18 colsGL
private theorem c2_18_0 : rangeCheck 0 12 f2_18 = true := by decide +kernel
private theorem c2_18_1 : rangeCheck 12 7 f2_18 = true := by decide +kernel
private theorem c2_18_m_19 : rangeCheck 0 19 f2_18 = true := concatenate 0 12 7 c2_18_0 c2_18_1
private theorem h2_18 : StepInput 18 p s1_18 d2_18 t2_18 s2_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_18_m_19 (by omega) (by omega)
private def d3_18 : Vec := f5Fixture 11 18 3
private def t3_18 : Vec := f5Fixture 12 18 3
private def s3_18 : Vec := f5Fixture 10 18 3
private def f3_18 : Nat → Bool := streamI 18 p s2_18 d3_18 t3_18 s3_18 colsGL
private theorem c3_18_0 : rangeCheck 0 12 f3_18 = true := by decide +kernel
private theorem c3_18_1 : rangeCheck 12 7 f3_18 = true := by decide +kernel
private theorem c3_18_m_19 : rangeCheck 0 19 f3_18 = true := concatenate 0 12 7 c3_18_0 c3_18_1
private theorem h3_18 : StepInput 18 p s2_18 d3_18 t3_18 s3_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_18_m_19 (by omega) (by omega)
private def d4_18 : Vec := f5Fixture 11 18 4
private def t4_18 : Vec := f5Fixture 12 18 4
private def s4_18 : Vec := f5Fixture 10 18 4
private def f4_18 : Nat → Bool := streamI 18 p s3_18 d4_18 t4_18 s4_18 colsGL
private theorem c4_18_0 : rangeCheck 0 12 f4_18 = true := by decide +kernel
private theorem c4_18_1 : rangeCheck 12 7 f4_18 = true := by decide +kernel
private theorem c4_18_m_19 : rangeCheck 0 19 f4_18 = true := concatenate 0 12 7 c4_18_0 c4_18_1
private theorem h4_18 : StepInput 18 p s3_18 d4_18 t4_18 s4_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_18_m_19 (by omega) (by omega)
private def d5_18 : Vec := f5Fixture 11 18 5
private def t5_18 : Vec := f5Fixture 12 18 5
private def s5_18 : Vec := f5Fixture 10 18 5
private def f5_18 : Nat → Bool := streamI 18 p s4_18 d5_18 t5_18 s5_18 colsGL
private theorem c5_18_0 : rangeCheck 0 12 f5_18 = true := by decide +kernel
private theorem c5_18_1 : rangeCheck 12 7 f5_18 = true := by decide +kernel
private theorem c5_18_m_19 : rangeCheck 0 19 f5_18 = true := concatenate 0 12 7 c5_18_0 c5_18_1
private theorem h5_18 : StepInput 18 p s4_18 d5_18 t5_18 s5_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_18_m_19 (by omega) (by omega)
private def d6_18 : Vec := f5Fixture 11 18 6
private def t6_18 : Vec := f5Fixture 12 18 6
private def s6_18 : Vec := f5Fixture 10 18 6
private def f6_18 : Nat → Bool := streamI 18 p s5_18 d6_18 t6_18 s6_18 colsG
private theorem c6_18_0 : rangeCheck 0 12 f6_18 = true := by decide +kernel
private theorem c6_18_1 : rangeCheck 12 7 f6_18 = true := by decide +kernel
private theorem c6_18_m_19 : rangeCheck 0 19 f6_18 = true := concatenate 0 12 7 c6_18_0 c6_18_1
private theorem h6_18 : StepInput 18 p s5_18 d6_18 t6_18 s6_18 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_18_m_19 (by omega) (by omega)
private def d7_18 : Vec := f5Fixture 11 18 7
private def t7_18 : Vec := f5Fixture 12 18 7
private def s7_18 : Vec := f5Fixture 10 18 7
private def f7_18 : Nat → Bool := streamI 18 p s6_18 d7_18 t7_18 s7_18 colsGL
private theorem c7_18_0 : rangeCheck 0 12 f7_18 = true := by decide +kernel
private theorem c7_18_1 : rangeCheck 12 7 f7_18 = true := by decide +kernel
private theorem c7_18_m_19 : rangeCheck 0 19 f7_18 = true := concatenate 0 12 7 c7_18_0 c7_18_1
private theorem h7_18 : StepInput 18 p s6_18 d7_18 t7_18 s7_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_18_m_19 (by omega) (by omega)
private def d8_18 : Vec := f5Fixture 11 18 8
private def t8_18 : Vec := f5Fixture 12 18 8
private def s8_18 : Vec := f5Fixture 10 18 8
private def f8_18 : Nat → Bool := streamI 18 p s7_18 d8_18 t8_18 s8_18 colsGL
private theorem c8_18_0 : rangeCheck 0 12 f8_18 = true := by decide +kernel
private theorem c8_18_1 : rangeCheck 12 7 f8_18 = true := by decide +kernel
private theorem c8_18_m_19 : rangeCheck 0 19 f8_18 = true := concatenate 0 12 7 c8_18_0 c8_18_1
private theorem h8_18 : StepInput 18 p s7_18 d8_18 t8_18 s8_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_18_m_19 (by omega) (by omega)
private def d9_18 : Vec := f5Fixture 11 18 9
private def t9_18 : Vec := f5Fixture 12 18 9
private def s9_18 : Vec := f5Fixture 10 18 9
private def f9_18 : Nat → Bool := streamI 18 p s8_18 d9_18 t9_18 s9_18 colsGL
private theorem c9_18_0 : rangeCheck 0 12 f9_18 = true := by decide +kernel
private theorem c9_18_1 : rangeCheck 12 7 f9_18 = true := by decide +kernel
private theorem c9_18_m_19 : rangeCheck 0 19 f9_18 = true := concatenate 0 12 7 c9_18_0 c9_18_1
private theorem h9_18 : StepInput 18 p s8_18 d9_18 t9_18 s9_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_18_m_19 (by omega) (by omega)
private def d10_18 : Vec := f5Fixture 11 18 10
private def t10_18 : Vec := f5Fixture 12 18 10
private def s10_18 : Vec := f5Fixture 10 18 10
private def f10_18 : Nat → Bool := streamI 18 p s9_18 d10_18 t10_18 s10_18 colsGL
private theorem c10_18_0 : rangeCheck 0 12 f10_18 = true := by decide +kernel
private theorem c10_18_1 : rangeCheck 12 7 f10_18 = true := by decide +kernel
private theorem c10_18_m_19 : rangeCheck 0 19 f10_18 = true := concatenate 0 12 7 c10_18_0 c10_18_1
private theorem h10_18 : StepInput 18 p s9_18 d10_18 t10_18 s10_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_18_m_19 (by omega) (by omega)
private def d11_18 : Vec := f5Fixture 11 18 11
private def t11_18 : Vec := f5Fixture 12 18 11
private def s11_18 : Vec := f5Fixture 10 18 11
private def f11_18 : Nat → Bool := streamI 18 p s10_18 d11_18 t11_18 s11_18 cols0
private theorem c11_18_0 : rangeCheck 0 12 f11_18 = true := by decide +kernel
private theorem c11_18_1 : rangeCheck 12 7 f11_18 = true := by decide +kernel
private theorem c11_18_m_19 : rangeCheck 0 19 f11_18 = true := concatenate 0 12 7 c11_18_0 c11_18_1
private theorem h11_18 : StepInput 18 p s10_18 d11_18 t11_18 s11_18 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_18_m_19 (by omega) (by omega)
private def sums_18 : Vec := f5Fixture 13 18 0
private theorem rr_18_0 : rangeCheck 0 19 (fun z => rootRowOK z a s11_18 sums_18) = true := by decide +kernel
private theorem root_18 : rootRaw 18 p a s11_18 = 150955296846777630005377316748334542 := by
  rw [root_rows 18 p a s11_18 sums_18 (fun z hz => checked_range rr_18_0 (by omega) (by omega))]; decide +kernel
private theorem rm_18_0 : rangeCheck 0 19 (fun z => rowMaxOK z (s5_18.getD z 0)) = true := by decide +kernel
private theorem lo6val_18 : lower6Raw 18 p s5_18 = f5PredLo6 18 := by decide +kernel
private theorem state5_18 : f5State5 18 = matrix 18 s5_18 := by
  have ok := setup67.down (by decide : 18 ≤ 67)
  have hp : WeightsCorrect 18 (bins 16 18) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 18 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 18 s0_18 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_18_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 18 ≤ 113) _ _ p s0_18 d1_18 t1_18 s1_18 colsGL hp hkGL h1_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s1_18 d2_18 t2_18 s2_18 colsGL hp hkGL h2_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s2_18 d3_18 t3_18 s3_18 colsGL hp hkGL h3_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s3_18 d4_18 t4_18 s4_18 colsGL hp hkGL h4_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s4_18 d5_18 t5_18 s5_18 colsGL hp hkGL h5_18]
theorem lower6_18 (pick : Nat → Nat) (hpick : ∀ z ≤ 18, pick z ≤ z) :
    round (sum (18 + 1) fun z => read (bins 16 18) 18 z * read (f5State5 18) z (pick z)) ≤ f5PredLo6 18 := by
  have ok := setup67.down (by decide : 18 ≤ 67)
  rw [state5_18]
  exact (lower6_bound p s5_18 ok.weights (fun z hz => checked_range rm_18_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_18
theorem replay_18 : f5Inside 18 = f5Predicted 18 := by
  have ok := setup67.down (by decide : 18 ≤ 67)
  have hp : WeightsCorrect 18 (bins 16 18) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 18 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 18 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 18 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_18]
  rw [mat_step (by decide : 18 ≤ 113) _ _ p s5_18 d6_18 t6_18 s6_18 colsG hp hkG h6_18]; simp only [iterate]
  rw [mat_step (by decide : 18 ≤ 113) _ _ p s6_18 d7_18 t7_18 s7_18 colsGL hp hkGL h7_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s7_18 d8_18 t8_18 s8_18 colsGL hp hkGL h8_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s8_18 d9_18 t9_18 s9_18 colsGL hp hkGL h9_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s9_18 d10_18 t10_18 s10_18 colsGL hp hkGL h10_18,
      mat_step (by decide : 18 ≤ 113) _ _ p s10_18 d11_18 t11_18 s11_18 cols0 hp hk0 h11_18]
  exact ((root_correct p a s11_18 ok.weights ok.initial).trans root_18).trans (by decide +kernel)
private def u0_18 : Vec := f5Fixture 14 18 0
private theorem ust_18_0 : rangeCheck 0 19 (fun z => fastStartOK z (u0_18.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_18 : Vec := f5Fixture 15 18 1
private def ut1_18 : Vec := f5Fixture 16 18 1
private def u1_18 : Vec := f5Fixture 14 18 1
private def uf1_18 : Nat → Bool := streamI 18 p u0_18 ud1_18 ut1_18 u1_18 colsGL
private theorem uc1_18_0 : rangeCheck 0 12 uf1_18 = true := by decide +kernel
private theorem uc1_18_1 : rangeCheck 12 7 uf1_18 = true := by decide +kernel
private theorem uc1_18_m_19 : rangeCheck 0 19 uf1_18 = true := concatenate 0 12 7 uc1_18_0 uc1_18_1
private theorem uh1_18 : StepInput 18 p u0_18 ud1_18 ut1_18 u1_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_18_m_19 (by omega) (by omega)
private def ud2_18 : Vec := f5Fixture 15 18 2
private def ut2_18 : Vec := f5Fixture 16 18 2
private def u2_18 : Vec := f5Fixture 14 18 2
private def uf2_18 : Nat → Bool := streamI 18 p u1_18 ud2_18 ut2_18 u2_18 colsGL
private theorem uc2_18_0 : rangeCheck 0 12 uf2_18 = true := by decide +kernel
private theorem uc2_18_1 : rangeCheck 12 7 uf2_18 = true := by decide +kernel
private theorem uc2_18_m_19 : rangeCheck 0 19 uf2_18 = true := concatenate 0 12 7 uc2_18_0 uc2_18_1
private theorem uh2_18 : StepInput 18 p u1_18 ud2_18 ut2_18 u2_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_18_m_19 (by omega) (by omega)
private def ud3_18 : Vec := f5Fixture 15 18 3
private def ut3_18 : Vec := f5Fixture 16 18 3
private def u3_18 : Vec := f5Fixture 14 18 3
private def uf3_18 : Nat → Bool := streamI 18 p u2_18 ud3_18 ut3_18 u3_18 colsGL
private theorem uc3_18_0 : rangeCheck 0 12 uf3_18 = true := by decide +kernel
private theorem uc3_18_1 : rangeCheck 12 7 uf3_18 = true := by decide +kernel
private theorem uc3_18_m_19 : rangeCheck 0 19 uf3_18 = true := concatenate 0 12 7 uc3_18_0 uc3_18_1
private theorem uh3_18 : StepInput 18 p u2_18 ud3_18 ut3_18 u3_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_18_m_19 (by omega) (by omega)
private def ud4_18 : Vec := f5Fixture 15 18 4
private def ut4_18 : Vec := f5Fixture 16 18 4
private def u4_18 : Vec := f5Fixture 14 18 4
private def uf4_18 : Nat → Bool := streamI 18 p u3_18 ud4_18 ut4_18 u4_18 colsGL
private theorem uc4_18_0 : rangeCheck 0 12 uf4_18 = true := by decide +kernel
private theorem uc4_18_1 : rangeCheck 12 7 uf4_18 = true := by decide +kernel
private theorem uc4_18_m_19 : rangeCheck 0 19 uf4_18 = true := concatenate 0 12 7 uc4_18_0 uc4_18_1
private theorem uh4_18 : StepInput 18 p u3_18 ud4_18 ut4_18 u4_18 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_18_m_19 (by omega) (by omega)
private def ud5_18 : Vec := f5Fixture 15 18 5
private def ut5_18 : Vec := f5Fixture 16 18 5
private def u5_18 : Vec := f5Fixture 14 18 5
private def uf5_18 : Nat → Bool := streamI 18 p u4_18 ud5_18 ut5_18 u5_18 cols0
private theorem uc5_18_0 : rangeCheck 0 12 uf5_18 = true := by decide +kernel
private theorem uc5_18_1 : rangeCheck 12 7 uf5_18 = true := by decide +kernel
private theorem uc5_18_m_19 : rangeCheck 0 19 uf5_18 = true := concatenate 0 12 7 uc5_18_0 uc5_18_1
private theorem uh5_18 : StepInput 18 p u4_18 ud5_18 ut5_18 u5_18 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_18_m_19 (by omega) (by omega)
private def usums_18 : Vec := f5Fixture 17 18 0
private theorem urr_18_0 : rangeCheck 0 19 (fun z => rootRowOK z a u5_18 usums_18) = true := by decide +kernel
private theorem uroot_18 : rootRaw 18 p a u5_18 = 992734803232311420982278031998158427311831824727371 := by
  rw [root_rows 18 p a u5_18 usums_18 (fun z hz => checked_range urr_18_0 (by omega) (by omega))]; decide +kernel
theorem upper6_18 : f5InUpper6 18 = f5PredUp6 18 := by
  have ok := setup67.down (by decide : 18 ≤ 67)
  have hp : WeightsCorrect 18 (bins 16 18) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 18 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 18 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 18 u0_18 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_18_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 18 ≤ 113) _ _ p u0_18 ud1_18 ut1_18 u1_18 colsGL hp hkGL uh1_18,
      mat_step (by decide : 18 ≤ 113) _ _ p u1_18 ud2_18 ut2_18 u2_18 colsGL hp hkGL uh2_18,
      mat_step (by decide : 18 ≤ 113) _ _ p u2_18 ud3_18 ut3_18 u3_18 colsGL hp hkGL uh3_18,
      mat_step (by decide : 18 ≤ 113) _ _ p u3_18 ud4_18 ut4_18 u4_18 colsGL hp hkGL uh4_18,
      mat_step (by decide : 18 ≤ 113) _ _ p u4_18 ud5_18 ut5_18 u5_18 cols0 hp hk0 uh5_18]
  exact ((root_correct p a u5_18 ok.weights ok.initial).trans uroot_18).trans (by decide +kernel)
end Q18

section Q19
private def s0_19 : Vec := f5Fixture 10 19 0
private theorem st_19_0 : rangeCheck 0 20 (fun z => fastStartOK z (s0_19.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_19 : Vec := f5Fixture 11 19 1
private def t1_19 : Vec := f5Fixture 12 19 1
private def s1_19 : Vec := f5Fixture 10 19 1
private def f1_19 : Nat → Bool := streamI 19 p s0_19 d1_19 t1_19 s1_19 colsGL
private theorem c1_19_0 : rangeCheck 0 12 f1_19 = true := by decide +kernel
private theorem c1_19_1 : rangeCheck 12 8 f1_19 = true := by decide +kernel
private theorem c1_19_m_20 : rangeCheck 0 20 f1_19 = true := concatenate 0 12 8 c1_19_0 c1_19_1
private theorem h1_19 : StepInput 19 p s0_19 d1_19 t1_19 s1_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_19_m_20 (by omega) (by omega)
private def d2_19 : Vec := f5Fixture 11 19 2
private def t2_19 : Vec := f5Fixture 12 19 2
private def s2_19 : Vec := f5Fixture 10 19 2
private def f2_19 : Nat → Bool := streamI 19 p s1_19 d2_19 t2_19 s2_19 colsGL
private theorem c2_19_0 : rangeCheck 0 12 f2_19 = true := by decide +kernel
private theorem c2_19_1 : rangeCheck 12 8 f2_19 = true := by decide +kernel
private theorem c2_19_m_20 : rangeCheck 0 20 f2_19 = true := concatenate 0 12 8 c2_19_0 c2_19_1
private theorem h2_19 : StepInput 19 p s1_19 d2_19 t2_19 s2_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_19_m_20 (by omega) (by omega)
private def d3_19 : Vec := f5Fixture 11 19 3
private def t3_19 : Vec := f5Fixture 12 19 3
private def s3_19 : Vec := f5Fixture 10 19 3
private def f3_19 : Nat → Bool := streamI 19 p s2_19 d3_19 t3_19 s3_19 colsGL
private theorem c3_19_0 : rangeCheck 0 12 f3_19 = true := by decide +kernel
private theorem c3_19_1 : rangeCheck 12 8 f3_19 = true := by decide +kernel
private theorem c3_19_m_20 : rangeCheck 0 20 f3_19 = true := concatenate 0 12 8 c3_19_0 c3_19_1
private theorem h3_19 : StepInput 19 p s2_19 d3_19 t3_19 s3_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_19_m_20 (by omega) (by omega)
private def d4_19 : Vec := f5Fixture 11 19 4
private def t4_19 : Vec := f5Fixture 12 19 4
private def s4_19 : Vec := f5Fixture 10 19 4
private def f4_19 : Nat → Bool := streamI 19 p s3_19 d4_19 t4_19 s4_19 colsGL
private theorem c4_19_0 : rangeCheck 0 12 f4_19 = true := by decide +kernel
private theorem c4_19_1 : rangeCheck 12 8 f4_19 = true := by decide +kernel
private theorem c4_19_m_20 : rangeCheck 0 20 f4_19 = true := concatenate 0 12 8 c4_19_0 c4_19_1
private theorem h4_19 : StepInput 19 p s3_19 d4_19 t4_19 s4_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_19_m_20 (by omega) (by omega)
private def d5_19 : Vec := f5Fixture 11 19 5
private def t5_19 : Vec := f5Fixture 12 19 5
private def s5_19 : Vec := f5Fixture 10 19 5
private def f5_19 : Nat → Bool := streamI 19 p s4_19 d5_19 t5_19 s5_19 colsGL
private theorem c5_19_0 : rangeCheck 0 12 f5_19 = true := by decide +kernel
private theorem c5_19_1 : rangeCheck 12 8 f5_19 = true := by decide +kernel
private theorem c5_19_m_20 : rangeCheck 0 20 f5_19 = true := concatenate 0 12 8 c5_19_0 c5_19_1
private theorem h5_19 : StepInput 19 p s4_19 d5_19 t5_19 s5_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_19_m_20 (by omega) (by omega)
private def d6_19 : Vec := f5Fixture 11 19 6
private def t6_19 : Vec := f5Fixture 12 19 6
private def s6_19 : Vec := f5Fixture 10 19 6
private def f6_19 : Nat → Bool := streamI 19 p s5_19 d6_19 t6_19 s6_19 colsG
private theorem c6_19_0 : rangeCheck 0 12 f6_19 = true := by decide +kernel
private theorem c6_19_1 : rangeCheck 12 8 f6_19 = true := by decide +kernel
private theorem c6_19_m_20 : rangeCheck 0 20 f6_19 = true := concatenate 0 12 8 c6_19_0 c6_19_1
private theorem h6_19 : StepInput 19 p s5_19 d6_19 t6_19 s6_19 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_19_m_20 (by omega) (by omega)
private def d7_19 : Vec := f5Fixture 11 19 7
private def t7_19 : Vec := f5Fixture 12 19 7
private def s7_19 : Vec := f5Fixture 10 19 7
private def f7_19 : Nat → Bool := streamI 19 p s6_19 d7_19 t7_19 s7_19 colsGL
private theorem c7_19_0 : rangeCheck 0 12 f7_19 = true := by decide +kernel
private theorem c7_19_1 : rangeCheck 12 8 f7_19 = true := by decide +kernel
private theorem c7_19_m_20 : rangeCheck 0 20 f7_19 = true := concatenate 0 12 8 c7_19_0 c7_19_1
private theorem h7_19 : StepInput 19 p s6_19 d7_19 t7_19 s7_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_19_m_20 (by omega) (by omega)
private def d8_19 : Vec := f5Fixture 11 19 8
private def t8_19 : Vec := f5Fixture 12 19 8
private def s8_19 : Vec := f5Fixture 10 19 8
private def f8_19 : Nat → Bool := streamI 19 p s7_19 d8_19 t8_19 s8_19 colsGL
private theorem c8_19_0 : rangeCheck 0 12 f8_19 = true := by decide +kernel
private theorem c8_19_1 : rangeCheck 12 8 f8_19 = true := by decide +kernel
private theorem c8_19_m_20 : rangeCheck 0 20 f8_19 = true := concatenate 0 12 8 c8_19_0 c8_19_1
private theorem h8_19 : StepInput 19 p s7_19 d8_19 t8_19 s8_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_19_m_20 (by omega) (by omega)
private def d9_19 : Vec := f5Fixture 11 19 9
private def t9_19 : Vec := f5Fixture 12 19 9
private def s9_19 : Vec := f5Fixture 10 19 9
private def f9_19 : Nat → Bool := streamI 19 p s8_19 d9_19 t9_19 s9_19 colsGL
private theorem c9_19_0 : rangeCheck 0 12 f9_19 = true := by decide +kernel
private theorem c9_19_1 : rangeCheck 12 8 f9_19 = true := by decide +kernel
private theorem c9_19_m_20 : rangeCheck 0 20 f9_19 = true := concatenate 0 12 8 c9_19_0 c9_19_1
private theorem h9_19 : StepInput 19 p s8_19 d9_19 t9_19 s9_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_19_m_20 (by omega) (by omega)
private def d10_19 : Vec := f5Fixture 11 19 10
private def t10_19 : Vec := f5Fixture 12 19 10
private def s10_19 : Vec := f5Fixture 10 19 10
private def f10_19 : Nat → Bool := streamI 19 p s9_19 d10_19 t10_19 s10_19 colsGL
private theorem c10_19_0 : rangeCheck 0 12 f10_19 = true := by decide +kernel
private theorem c10_19_1 : rangeCheck 12 8 f10_19 = true := by decide +kernel
private theorem c10_19_m_20 : rangeCheck 0 20 f10_19 = true := concatenate 0 12 8 c10_19_0 c10_19_1
private theorem h10_19 : StepInput 19 p s9_19 d10_19 t10_19 s10_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_19_m_20 (by omega) (by omega)
private def d11_19 : Vec := f5Fixture 11 19 11
private def t11_19 : Vec := f5Fixture 12 19 11
private def s11_19 : Vec := f5Fixture 10 19 11
private def f11_19 : Nat → Bool := streamI 19 p s10_19 d11_19 t11_19 s11_19 cols0
private theorem c11_19_0 : rangeCheck 0 12 f11_19 = true := by decide +kernel
private theorem c11_19_1 : rangeCheck 12 8 f11_19 = true := by decide +kernel
private theorem c11_19_m_20 : rangeCheck 0 20 f11_19 = true := concatenate 0 12 8 c11_19_0 c11_19_1
private theorem h11_19 : StepInput 19 p s10_19 d11_19 t11_19 s11_19 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_19_m_20 (by omega) (by omega)
private def sums_19 : Vec := f5Fixture 13 19 0
private theorem rr_19_0 : rangeCheck 0 20 (fun z => rootRowOK z a s11_19 sums_19) = true := by decide +kernel
private theorem root_19 : rootRaw 19 p a s11_19 = 283426004823447127933115743545982185 := by
  rw [root_rows 19 p a s11_19 sums_19 (fun z hz => checked_range rr_19_0 (by omega) (by omega))]; decide +kernel
private theorem rm_19_0 : rangeCheck 0 20 (fun z => rowMaxOK z (s5_19.getD z 0)) = true := by decide +kernel
private theorem lo6val_19 : lower6Raw 19 p s5_19 = f5PredLo6 19 := by decide +kernel
private theorem state5_19 : f5State5 19 = matrix 19 s5_19 := by
  have ok := setup67.down (by decide : 19 ≤ 67)
  have hp : WeightsCorrect 19 (bins 16 19) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 19 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 19 s0_19 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_19_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 19 ≤ 113) _ _ p s0_19 d1_19 t1_19 s1_19 colsGL hp hkGL h1_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s1_19 d2_19 t2_19 s2_19 colsGL hp hkGL h2_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s2_19 d3_19 t3_19 s3_19 colsGL hp hkGL h3_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s3_19 d4_19 t4_19 s4_19 colsGL hp hkGL h4_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s4_19 d5_19 t5_19 s5_19 colsGL hp hkGL h5_19]
theorem lower6_19 (pick : Nat → Nat) (hpick : ∀ z ≤ 19, pick z ≤ z) :
    round (sum (19 + 1) fun z => read (bins 16 19) 19 z * read (f5State5 19) z (pick z)) ≤ f5PredLo6 19 := by
  have ok := setup67.down (by decide : 19 ≤ 67)
  rw [state5_19]
  exact (lower6_bound p s5_19 ok.weights (fun z hz => checked_range rm_19_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_19
theorem replay_19 : f5Inside 19 = f5Predicted 19 := by
  have ok := setup67.down (by decide : 19 ≤ 67)
  have hp : WeightsCorrect 19 (bins 16 19) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 19 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 19 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 19 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_19]
  rw [mat_step (by decide : 19 ≤ 113) _ _ p s5_19 d6_19 t6_19 s6_19 colsG hp hkG h6_19]; simp only [iterate]
  rw [mat_step (by decide : 19 ≤ 113) _ _ p s6_19 d7_19 t7_19 s7_19 colsGL hp hkGL h7_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s7_19 d8_19 t8_19 s8_19 colsGL hp hkGL h8_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s8_19 d9_19 t9_19 s9_19 colsGL hp hkGL h9_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s9_19 d10_19 t10_19 s10_19 colsGL hp hkGL h10_19,
      mat_step (by decide : 19 ≤ 113) _ _ p s10_19 d11_19 t11_19 s11_19 cols0 hp hk0 h11_19]
  exact ((root_correct p a s11_19 ok.weights ok.initial).trans root_19).trans (by decide +kernel)
private def u0_19 : Vec := f5Fixture 14 19 0
private theorem ust_19_0 : rangeCheck 0 20 (fun z => fastStartOK z (u0_19.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_19 : Vec := f5Fixture 15 19 1
private def ut1_19 : Vec := f5Fixture 16 19 1
private def u1_19 : Vec := f5Fixture 14 19 1
private def uf1_19 : Nat → Bool := streamI 19 p u0_19 ud1_19 ut1_19 u1_19 colsGL
private theorem uc1_19_0 : rangeCheck 0 12 uf1_19 = true := by decide +kernel
private theorem uc1_19_1 : rangeCheck 12 8 uf1_19 = true := by decide +kernel
private theorem uc1_19_m_20 : rangeCheck 0 20 uf1_19 = true := concatenate 0 12 8 uc1_19_0 uc1_19_1
private theorem uh1_19 : StepInput 19 p u0_19 ud1_19 ut1_19 u1_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_19_m_20 (by omega) (by omega)
private def ud2_19 : Vec := f5Fixture 15 19 2
private def ut2_19 : Vec := f5Fixture 16 19 2
private def u2_19 : Vec := f5Fixture 14 19 2
private def uf2_19 : Nat → Bool := streamI 19 p u1_19 ud2_19 ut2_19 u2_19 colsGL
private theorem uc2_19_0 : rangeCheck 0 12 uf2_19 = true := by decide +kernel
private theorem uc2_19_1 : rangeCheck 12 8 uf2_19 = true := by decide +kernel
private theorem uc2_19_m_20 : rangeCheck 0 20 uf2_19 = true := concatenate 0 12 8 uc2_19_0 uc2_19_1
private theorem uh2_19 : StepInput 19 p u1_19 ud2_19 ut2_19 u2_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_19_m_20 (by omega) (by omega)
private def ud3_19 : Vec := f5Fixture 15 19 3
private def ut3_19 : Vec := f5Fixture 16 19 3
private def u3_19 : Vec := f5Fixture 14 19 3
private def uf3_19 : Nat → Bool := streamI 19 p u2_19 ud3_19 ut3_19 u3_19 colsGL
private theorem uc3_19_0 : rangeCheck 0 12 uf3_19 = true := by decide +kernel
private theorem uc3_19_1 : rangeCheck 12 8 uf3_19 = true := by decide +kernel
private theorem uc3_19_m_20 : rangeCheck 0 20 uf3_19 = true := concatenate 0 12 8 uc3_19_0 uc3_19_1
private theorem uh3_19 : StepInput 19 p u2_19 ud3_19 ut3_19 u3_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_19_m_20 (by omega) (by omega)
private def ud4_19 : Vec := f5Fixture 15 19 4
private def ut4_19 : Vec := f5Fixture 16 19 4
private def u4_19 : Vec := f5Fixture 14 19 4
private def uf4_19 : Nat → Bool := streamI 19 p u3_19 ud4_19 ut4_19 u4_19 colsGL
private theorem uc4_19_0 : rangeCheck 0 12 uf4_19 = true := by decide +kernel
private theorem uc4_19_1 : rangeCheck 12 8 uf4_19 = true := by decide +kernel
private theorem uc4_19_m_20 : rangeCheck 0 20 uf4_19 = true := concatenate 0 12 8 uc4_19_0 uc4_19_1
private theorem uh4_19 : StepInput 19 p u3_19 ud4_19 ut4_19 u4_19 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_19_m_20 (by omega) (by omega)
private def ud5_19 : Vec := f5Fixture 15 19 5
private def ut5_19 : Vec := f5Fixture 16 19 5
private def u5_19 : Vec := f5Fixture 14 19 5
private def uf5_19 : Nat → Bool := streamI 19 p u4_19 ud5_19 ut5_19 u5_19 cols0
private theorem uc5_19_0 : rangeCheck 0 12 uf5_19 = true := by decide +kernel
private theorem uc5_19_1 : rangeCheck 12 8 uf5_19 = true := by decide +kernel
private theorem uc5_19_m_20 : rangeCheck 0 20 uf5_19 = true := concatenate 0 12 8 uc5_19_0 uc5_19_1
private theorem uh5_19 : StepInput 19 p u4_19 ud5_19 ut5_19 u5_19 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_19_m_20 (by omega) (by omega)
private def usums_19 : Vec := f5Fixture 17 19 0
private theorem urr_19_0 : rangeCheck 0 20 (fun z => rootRowOK z a u5_19 usums_19) = true := by decide +kernel
private theorem uroot_19 : rootRaw 19 p a u5_19 = 1406480415659372032680105103507062892927017745876697 := by
  rw [root_rows 19 p a u5_19 usums_19 (fun z hz => checked_range urr_19_0 (by omega) (by omega))]; decide +kernel
theorem upper6_19 : f5InUpper6 19 = f5PredUp6 19 := by
  have ok := setup67.down (by decide : 19 ≤ 67)
  have hp : WeightsCorrect 19 (bins 16 19) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 19 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 19 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 19 u0_19 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_19_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 19 ≤ 113) _ _ p u0_19 ud1_19 ut1_19 u1_19 colsGL hp hkGL uh1_19,
      mat_step (by decide : 19 ≤ 113) _ _ p u1_19 ud2_19 ut2_19 u2_19 colsGL hp hkGL uh2_19,
      mat_step (by decide : 19 ≤ 113) _ _ p u2_19 ud3_19 ut3_19 u3_19 colsGL hp hkGL uh3_19,
      mat_step (by decide : 19 ≤ 113) _ _ p u3_19 ud4_19 ut4_19 u4_19 colsGL hp hkGL uh4_19,
      mat_step (by decide : 19 ≤ 113) _ _ p u4_19 ud5_19 ut5_19 u5_19 cols0 hp hk0 uh5_19]
  exact ((root_correct p a u5_19 ok.weights ok.initial).trans uroot_19).trans (by decide +kernel)
end Q19

section Q20
private def s0_20 : Vec := f5Fixture 10 20 0
private theorem st_20_0 : rangeCheck 0 21 (fun z => fastStartOK z (s0_20.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_20 : Vec := f5Fixture 11 20 1
private def t1_20 : Vec := f5Fixture 12 20 1
private def s1_20 : Vec := f5Fixture 10 20 1
private def f1_20 : Nat → Bool := streamI 20 p s0_20 d1_20 t1_20 s1_20 colsGL
private theorem c1_20_0 : rangeCheck 0 12 f1_20 = true := by decide +kernel
private theorem c1_20_1 : rangeCheck 12 9 f1_20 = true := by decide +kernel
private theorem c1_20_m_21 : rangeCheck 0 21 f1_20 = true := concatenate 0 12 9 c1_20_0 c1_20_1
private theorem h1_20 : StepInput 20 p s0_20 d1_20 t1_20 s1_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_20_m_21 (by omega) (by omega)
private def d2_20 : Vec := f5Fixture 11 20 2
private def t2_20 : Vec := f5Fixture 12 20 2
private def s2_20 : Vec := f5Fixture 10 20 2
private def f2_20 : Nat → Bool := streamI 20 p s1_20 d2_20 t2_20 s2_20 colsGL
private theorem c2_20_0 : rangeCheck 0 12 f2_20 = true := by decide +kernel
private theorem c2_20_1 : rangeCheck 12 9 f2_20 = true := by decide +kernel
private theorem c2_20_m_21 : rangeCheck 0 21 f2_20 = true := concatenate 0 12 9 c2_20_0 c2_20_1
private theorem h2_20 : StepInput 20 p s1_20 d2_20 t2_20 s2_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_20_m_21 (by omega) (by omega)
private def d3_20 : Vec := f5Fixture 11 20 3
private def t3_20 : Vec := f5Fixture 12 20 3
private def s3_20 : Vec := f5Fixture 10 20 3
private def f3_20 : Nat → Bool := streamI 20 p s2_20 d3_20 t3_20 s3_20 colsGL
private theorem c3_20_0 : rangeCheck 0 12 f3_20 = true := by decide +kernel
private theorem c3_20_1 : rangeCheck 12 9 f3_20 = true := by decide +kernel
private theorem c3_20_m_21 : rangeCheck 0 21 f3_20 = true := concatenate 0 12 9 c3_20_0 c3_20_1
private theorem h3_20 : StepInput 20 p s2_20 d3_20 t3_20 s3_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_20_m_21 (by omega) (by omega)
private def d4_20 : Vec := f5Fixture 11 20 4
private def t4_20 : Vec := f5Fixture 12 20 4
private def s4_20 : Vec := f5Fixture 10 20 4
private def f4_20 : Nat → Bool := streamI 20 p s3_20 d4_20 t4_20 s4_20 colsGL
private theorem c4_20_0 : rangeCheck 0 12 f4_20 = true := by decide +kernel
private theorem c4_20_1 : rangeCheck 12 9 f4_20 = true := by decide +kernel
private theorem c4_20_m_21 : rangeCheck 0 21 f4_20 = true := concatenate 0 12 9 c4_20_0 c4_20_1
private theorem h4_20 : StepInput 20 p s3_20 d4_20 t4_20 s4_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_20_m_21 (by omega) (by omega)
private def d5_20 : Vec := f5Fixture 11 20 5
private def t5_20 : Vec := f5Fixture 12 20 5
private def s5_20 : Vec := f5Fixture 10 20 5
private def f5_20 : Nat → Bool := streamI 20 p s4_20 d5_20 t5_20 s5_20 colsGL
private theorem c5_20_0 : rangeCheck 0 12 f5_20 = true := by decide +kernel
private theorem c5_20_1 : rangeCheck 12 9 f5_20 = true := by decide +kernel
private theorem c5_20_m_21 : rangeCheck 0 21 f5_20 = true := concatenate 0 12 9 c5_20_0 c5_20_1
private theorem h5_20 : StepInput 20 p s4_20 d5_20 t5_20 s5_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_20_m_21 (by omega) (by omega)
private def d6_20 : Vec := f5Fixture 11 20 6
private def t6_20 : Vec := f5Fixture 12 20 6
private def s6_20 : Vec := f5Fixture 10 20 6
private def f6_20 : Nat → Bool := streamI 20 p s5_20 d6_20 t6_20 s6_20 colsG
private theorem c6_20_0 : rangeCheck 0 12 f6_20 = true := by decide +kernel
private theorem c6_20_1 : rangeCheck 12 9 f6_20 = true := by decide +kernel
private theorem c6_20_m_21 : rangeCheck 0 21 f6_20 = true := concatenate 0 12 9 c6_20_0 c6_20_1
private theorem h6_20 : StepInput 20 p s5_20 d6_20 t6_20 s6_20 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_20_m_21 (by omega) (by omega)
private def d7_20 : Vec := f5Fixture 11 20 7
private def t7_20 : Vec := f5Fixture 12 20 7
private def s7_20 : Vec := f5Fixture 10 20 7
private def f7_20 : Nat → Bool := streamI 20 p s6_20 d7_20 t7_20 s7_20 colsGL
private theorem c7_20_0 : rangeCheck 0 12 f7_20 = true := by decide +kernel
private theorem c7_20_1 : rangeCheck 12 9 f7_20 = true := by decide +kernel
private theorem c7_20_m_21 : rangeCheck 0 21 f7_20 = true := concatenate 0 12 9 c7_20_0 c7_20_1
private theorem h7_20 : StepInput 20 p s6_20 d7_20 t7_20 s7_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_20_m_21 (by omega) (by omega)
private def d8_20 : Vec := f5Fixture 11 20 8
private def t8_20 : Vec := f5Fixture 12 20 8
private def s8_20 : Vec := f5Fixture 10 20 8
private def f8_20 : Nat → Bool := streamI 20 p s7_20 d8_20 t8_20 s8_20 colsGL
private theorem c8_20_0 : rangeCheck 0 12 f8_20 = true := by decide +kernel
private theorem c8_20_1 : rangeCheck 12 9 f8_20 = true := by decide +kernel
private theorem c8_20_m_21 : rangeCheck 0 21 f8_20 = true := concatenate 0 12 9 c8_20_0 c8_20_1
private theorem h8_20 : StepInput 20 p s7_20 d8_20 t8_20 s8_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_20_m_21 (by omega) (by omega)
private def d9_20 : Vec := f5Fixture 11 20 9
private def t9_20 : Vec := f5Fixture 12 20 9
private def s9_20 : Vec := f5Fixture 10 20 9
private def f9_20 : Nat → Bool := streamI 20 p s8_20 d9_20 t9_20 s9_20 colsGL
private theorem c9_20_0 : rangeCheck 0 12 f9_20 = true := by decide +kernel
private theorem c9_20_1 : rangeCheck 12 9 f9_20 = true := by decide +kernel
private theorem c9_20_m_21 : rangeCheck 0 21 f9_20 = true := concatenate 0 12 9 c9_20_0 c9_20_1
private theorem h9_20 : StepInput 20 p s8_20 d9_20 t9_20 s9_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_20_m_21 (by omega) (by omega)
private def d10_20 : Vec := f5Fixture 11 20 10
private def t10_20 : Vec := f5Fixture 12 20 10
private def s10_20 : Vec := f5Fixture 10 20 10
private def f10_20 : Nat → Bool := streamI 20 p s9_20 d10_20 t10_20 s10_20 colsGL
private theorem c10_20_0 : rangeCheck 0 12 f10_20 = true := by decide +kernel
private theorem c10_20_1 : rangeCheck 12 9 f10_20 = true := by decide +kernel
private theorem c10_20_m_21 : rangeCheck 0 21 f10_20 = true := concatenate 0 12 9 c10_20_0 c10_20_1
private theorem h10_20 : StepInput 20 p s9_20 d10_20 t10_20 s10_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_20_m_21 (by omega) (by omega)
private def d11_20 : Vec := f5Fixture 11 20 11
private def t11_20 : Vec := f5Fixture 12 20 11
private def s11_20 : Vec := f5Fixture 10 20 11
private def f11_20 : Nat → Bool := streamI 20 p s10_20 d11_20 t11_20 s11_20 cols0
private theorem c11_20_0 : rangeCheck 0 12 f11_20 = true := by decide +kernel
private theorem c11_20_1 : rangeCheck 12 9 f11_20 = true := by decide +kernel
private theorem c11_20_m_21 : rangeCheck 0 21 f11_20 = true := concatenate 0 12 9 c11_20_0 c11_20_1
private theorem h11_20 : StepInput 20 p s10_20 d11_20 t11_20 s11_20 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_20_m_21 (by omega) (by omega)
private def sums_20 : Vec := f5Fixture 13 20 0
private theorem rr_20_0 : rangeCheck 0 21 (fun z => rootRowOK z a s11_20 sums_20) = true := by decide +kernel
private theorem root_20 : rootRaw 20 p a s11_20 = 520273913749360107739076437305207757 := by
  rw [root_rows 20 p a s11_20 sums_20 (fun z hz => checked_range rr_20_0 (by omega) (by omega))]; decide +kernel
private theorem rm_20_0 : rangeCheck 0 21 (fun z => rowMaxOK z (s5_20.getD z 0)) = true := by decide +kernel
private theorem lo6val_20 : lower6Raw 20 p s5_20 = f5PredLo6 20 := by decide +kernel
private theorem state5_20 : f5State5 20 = matrix 20 s5_20 := by
  have ok := setup67.down (by decide : 20 ≤ 67)
  have hp : WeightsCorrect 20 (bins 16 20) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 20 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 20 s0_20 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_20_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 20 ≤ 113) _ _ p s0_20 d1_20 t1_20 s1_20 colsGL hp hkGL h1_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s1_20 d2_20 t2_20 s2_20 colsGL hp hkGL h2_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s2_20 d3_20 t3_20 s3_20 colsGL hp hkGL h3_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s3_20 d4_20 t4_20 s4_20 colsGL hp hkGL h4_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s4_20 d5_20 t5_20 s5_20 colsGL hp hkGL h5_20]
theorem lower6_20 (pick : Nat → Nat) (hpick : ∀ z ≤ 20, pick z ≤ z) :
    round (sum (20 + 1) fun z => read (bins 16 20) 20 z * read (f5State5 20) z (pick z)) ≤ f5PredLo6 20 := by
  have ok := setup67.down (by decide : 20 ≤ 67)
  rw [state5_20]
  exact (lower6_bound p s5_20 ok.weights (fun z hz => checked_range rm_20_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_20
theorem replay_20 : f5Inside 20 = f5Predicted 20 := by
  have ok := setup67.down (by decide : 20 ≤ 67)
  have hp : WeightsCorrect 20 (bins 16 20) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 20 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 20 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 20 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_20]
  rw [mat_step (by decide : 20 ≤ 113) _ _ p s5_20 d6_20 t6_20 s6_20 colsG hp hkG h6_20]; simp only [iterate]
  rw [mat_step (by decide : 20 ≤ 113) _ _ p s6_20 d7_20 t7_20 s7_20 colsGL hp hkGL h7_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s7_20 d8_20 t8_20 s8_20 colsGL hp hkGL h8_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s8_20 d9_20 t9_20 s9_20 colsGL hp hkGL h9_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s9_20 d10_20 t10_20 s10_20 colsGL hp hkGL h10_20,
      mat_step (by decide : 20 ≤ 113) _ _ p s10_20 d11_20 t11_20 s11_20 cols0 hp hk0 h11_20]
  exact ((root_correct p a s11_20 ok.weights ok.initial).trans root_20).trans (by decide +kernel)
private def u0_20 : Vec := f5Fixture 14 20 0
private theorem ust_20_0 : rangeCheck 0 21 (fun z => fastStartOK z (u0_20.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_20 : Vec := f5Fixture 15 20 1
private def ut1_20 : Vec := f5Fixture 16 20 1
private def u1_20 : Vec := f5Fixture 14 20 1
private def uf1_20 : Nat → Bool := streamI 20 p u0_20 ud1_20 ut1_20 u1_20 colsGL
private theorem uc1_20_0 : rangeCheck 0 12 uf1_20 = true := by decide +kernel
private theorem uc1_20_1 : rangeCheck 12 9 uf1_20 = true := by decide +kernel
private theorem uc1_20_m_21 : rangeCheck 0 21 uf1_20 = true := concatenate 0 12 9 uc1_20_0 uc1_20_1
private theorem uh1_20 : StepInput 20 p u0_20 ud1_20 ut1_20 u1_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_20_m_21 (by omega) (by omega)
private def ud2_20 : Vec := f5Fixture 15 20 2
private def ut2_20 : Vec := f5Fixture 16 20 2
private def u2_20 : Vec := f5Fixture 14 20 2
private def uf2_20 : Nat → Bool := streamI 20 p u1_20 ud2_20 ut2_20 u2_20 colsGL
private theorem uc2_20_0 : rangeCheck 0 12 uf2_20 = true := by decide +kernel
private theorem uc2_20_1 : rangeCheck 12 9 uf2_20 = true := by decide +kernel
private theorem uc2_20_m_21 : rangeCheck 0 21 uf2_20 = true := concatenate 0 12 9 uc2_20_0 uc2_20_1
private theorem uh2_20 : StepInput 20 p u1_20 ud2_20 ut2_20 u2_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_20_m_21 (by omega) (by omega)
private def ud3_20 : Vec := f5Fixture 15 20 3
private def ut3_20 : Vec := f5Fixture 16 20 3
private def u3_20 : Vec := f5Fixture 14 20 3
private def uf3_20 : Nat → Bool := streamI 20 p u2_20 ud3_20 ut3_20 u3_20 colsGL
private theorem uc3_20_0 : rangeCheck 0 12 uf3_20 = true := by decide +kernel
private theorem uc3_20_1 : rangeCheck 12 9 uf3_20 = true := by decide +kernel
private theorem uc3_20_m_21 : rangeCheck 0 21 uf3_20 = true := concatenate 0 12 9 uc3_20_0 uc3_20_1
private theorem uh3_20 : StepInput 20 p u2_20 ud3_20 ut3_20 u3_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_20_m_21 (by omega) (by omega)
private def ud4_20 : Vec := f5Fixture 15 20 4
private def ut4_20 : Vec := f5Fixture 16 20 4
private def u4_20 : Vec := f5Fixture 14 20 4
private def uf4_20 : Nat → Bool := streamI 20 p u3_20 ud4_20 ut4_20 u4_20 colsGL
private theorem uc4_20_0 : rangeCheck 0 12 uf4_20 = true := by decide +kernel
private theorem uc4_20_1 : rangeCheck 12 9 uf4_20 = true := by decide +kernel
private theorem uc4_20_m_21 : rangeCheck 0 21 uf4_20 = true := concatenate 0 12 9 uc4_20_0 uc4_20_1
private theorem uh4_20 : StepInput 20 p u3_20 ud4_20 ut4_20 u4_20 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_20_m_21 (by omega) (by omega)
private def ud5_20 : Vec := f5Fixture 15 20 5
private def ut5_20 : Vec := f5Fixture 16 20 5
private def u5_20 : Vec := f5Fixture 14 20 5
private def uf5_20 : Nat → Bool := streamI 20 p u4_20 ud5_20 ut5_20 u5_20 cols0
private theorem uc5_20_0 : rangeCheck 0 12 uf5_20 = true := by decide +kernel
private theorem uc5_20_1 : rangeCheck 12 9 uf5_20 = true := by decide +kernel
private theorem uc5_20_m_21 : rangeCheck 0 21 uf5_20 = true := concatenate 0 12 9 uc5_20_0 uc5_20_1
private theorem uh5_20 : StepInput 20 p u4_20 ud5_20 ut5_20 u5_20 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_20_m_21 (by omega) (by omega)
private def usums_20 : Vec := f5Fixture 17 20 0
private theorem urr_20_0 : rangeCheck 0 21 (fun z => rootRowOK z a u5_20 usums_20) = true := by decide +kernel
private theorem uroot_20 : rootRaw 20 p a u5_20 = 1965934902026494266389149745480421310060385897506152 := by
  rw [root_rows 20 p a u5_20 usums_20 (fun z hz => checked_range urr_20_0 (by omega) (by omega))]; decide +kernel
theorem upper6_20 : f5InUpper6 20 = f5PredUp6 20 := by
  have ok := setup67.down (by decide : 20 ≤ 67)
  have hp : WeightsCorrect 20 (bins 16 20) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 20 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 20 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 20 u0_20 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_20_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 20 ≤ 113) _ _ p u0_20 ud1_20 ut1_20 u1_20 colsGL hp hkGL uh1_20,
      mat_step (by decide : 20 ≤ 113) _ _ p u1_20 ud2_20 ut2_20 u2_20 colsGL hp hkGL uh2_20,
      mat_step (by decide : 20 ≤ 113) _ _ p u2_20 ud3_20 ut3_20 u3_20 colsGL hp hkGL uh3_20,
      mat_step (by decide : 20 ≤ 113) _ _ p u3_20 ud4_20 ut4_20 u4_20 colsGL hp hkGL uh4_20,
      mat_step (by decide : 20 ≤ 113) _ _ p u4_20 ud5_20 ut5_20 u5_20 cols0 hp hk0 uh5_20]
  exact ((root_correct p a u5_20 ok.weights ok.initial).trans uroot_20).trans (by decide +kernel)
end Q20

section Q21
private def s0_21 : Vec := f5Fixture 10 21 0
private theorem st_21_0 : rangeCheck 0 22 (fun z => fastStartOK z (s0_21.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_21 : Vec := f5Fixture 11 21 1
private def t1_21 : Vec := f5Fixture 12 21 1
private def s1_21 : Vec := f5Fixture 10 21 1
private def f1_21 : Nat → Bool := streamI 21 p s0_21 d1_21 t1_21 s1_21 colsGL
private theorem c1_21_0 : rangeCheck 0 12 f1_21 = true := by decide +kernel
private theorem c1_21_1 : rangeCheck 12 10 f1_21 = true := by decide +kernel
private theorem c1_21_m_22 : rangeCheck 0 22 f1_21 = true := concatenate 0 12 10 c1_21_0 c1_21_1
private theorem h1_21 : StepInput 21 p s0_21 d1_21 t1_21 s1_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_21_m_22 (by omega) (by omega)
private def d2_21 : Vec := f5Fixture 11 21 2
private def t2_21 : Vec := f5Fixture 12 21 2
private def s2_21 : Vec := f5Fixture 10 21 2
private def f2_21 : Nat → Bool := streamI 21 p s1_21 d2_21 t2_21 s2_21 colsGL
private theorem c2_21_0 : rangeCheck 0 12 f2_21 = true := by decide +kernel
private theorem c2_21_1 : rangeCheck 12 10 f2_21 = true := by decide +kernel
private theorem c2_21_m_22 : rangeCheck 0 22 f2_21 = true := concatenate 0 12 10 c2_21_0 c2_21_1
private theorem h2_21 : StepInput 21 p s1_21 d2_21 t2_21 s2_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_21_m_22 (by omega) (by omega)
private def d3_21 : Vec := f5Fixture 11 21 3
private def t3_21 : Vec := f5Fixture 12 21 3
private def s3_21 : Vec := f5Fixture 10 21 3
private def f3_21 : Nat → Bool := streamI 21 p s2_21 d3_21 t3_21 s3_21 colsGL
private theorem c3_21_0 : rangeCheck 0 12 f3_21 = true := by decide +kernel
private theorem c3_21_1 : rangeCheck 12 10 f3_21 = true := by decide +kernel
private theorem c3_21_m_22 : rangeCheck 0 22 f3_21 = true := concatenate 0 12 10 c3_21_0 c3_21_1
private theorem h3_21 : StepInput 21 p s2_21 d3_21 t3_21 s3_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_21_m_22 (by omega) (by omega)
private def d4_21 : Vec := f5Fixture 11 21 4
private def t4_21 : Vec := f5Fixture 12 21 4
private def s4_21 : Vec := f5Fixture 10 21 4
private def f4_21 : Nat → Bool := streamI 21 p s3_21 d4_21 t4_21 s4_21 colsGL
private theorem c4_21_0 : rangeCheck 0 12 f4_21 = true := by decide +kernel
private theorem c4_21_1 : rangeCheck 12 10 f4_21 = true := by decide +kernel
private theorem c4_21_m_22 : rangeCheck 0 22 f4_21 = true := concatenate 0 12 10 c4_21_0 c4_21_1
private theorem h4_21 : StepInput 21 p s3_21 d4_21 t4_21 s4_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_21_m_22 (by omega) (by omega)
private def d5_21 : Vec := f5Fixture 11 21 5
private def t5_21 : Vec := f5Fixture 12 21 5
private def s5_21 : Vec := f5Fixture 10 21 5
private def f5_21 : Nat → Bool := streamI 21 p s4_21 d5_21 t5_21 s5_21 colsGL
private theorem c5_21_0 : rangeCheck 0 12 f5_21 = true := by decide +kernel
private theorem c5_21_1 : rangeCheck 12 10 f5_21 = true := by decide +kernel
private theorem c5_21_m_22 : rangeCheck 0 22 f5_21 = true := concatenate 0 12 10 c5_21_0 c5_21_1
private theorem h5_21 : StepInput 21 p s4_21 d5_21 t5_21 s5_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_21_m_22 (by omega) (by omega)
private def d6_21 : Vec := f5Fixture 11 21 6
private def t6_21 : Vec := f5Fixture 12 21 6
private def s6_21 : Vec := f5Fixture 10 21 6
private def f6_21 : Nat → Bool := streamI 21 p s5_21 d6_21 t6_21 s6_21 colsG
private theorem c6_21_0 : rangeCheck 0 12 f6_21 = true := by decide +kernel
private theorem c6_21_1 : rangeCheck 12 10 f6_21 = true := by decide +kernel
private theorem c6_21_m_22 : rangeCheck 0 22 f6_21 = true := concatenate 0 12 10 c6_21_0 c6_21_1
private theorem h6_21 : StepInput 21 p s5_21 d6_21 t6_21 s6_21 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_21_m_22 (by omega) (by omega)
private def d7_21 : Vec := f5Fixture 11 21 7
private def t7_21 : Vec := f5Fixture 12 21 7
private def s7_21 : Vec := f5Fixture 10 21 7
private def f7_21 : Nat → Bool := streamI 21 p s6_21 d7_21 t7_21 s7_21 colsGL
private theorem c7_21_0 : rangeCheck 0 12 f7_21 = true := by decide +kernel
private theorem c7_21_1 : rangeCheck 12 10 f7_21 = true := by decide +kernel
private theorem c7_21_m_22 : rangeCheck 0 22 f7_21 = true := concatenate 0 12 10 c7_21_0 c7_21_1
private theorem h7_21 : StepInput 21 p s6_21 d7_21 t7_21 s7_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_21_m_22 (by omega) (by omega)
private def d8_21 : Vec := f5Fixture 11 21 8
private def t8_21 : Vec := f5Fixture 12 21 8
private def s8_21 : Vec := f5Fixture 10 21 8
private def f8_21 : Nat → Bool := streamI 21 p s7_21 d8_21 t8_21 s8_21 colsGL
private theorem c8_21_0 : rangeCheck 0 12 f8_21 = true := by decide +kernel
private theorem c8_21_1 : rangeCheck 12 10 f8_21 = true := by decide +kernel
private theorem c8_21_m_22 : rangeCheck 0 22 f8_21 = true := concatenate 0 12 10 c8_21_0 c8_21_1
private theorem h8_21 : StepInput 21 p s7_21 d8_21 t8_21 s8_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_21_m_22 (by omega) (by omega)
private def d9_21 : Vec := f5Fixture 11 21 9
private def t9_21 : Vec := f5Fixture 12 21 9
private def s9_21 : Vec := f5Fixture 10 21 9
private def f9_21 : Nat → Bool := streamI 21 p s8_21 d9_21 t9_21 s9_21 colsGL
private theorem c9_21_0 : rangeCheck 0 12 f9_21 = true := by decide +kernel
private theorem c9_21_1 : rangeCheck 12 10 f9_21 = true := by decide +kernel
private theorem c9_21_m_22 : rangeCheck 0 22 f9_21 = true := concatenate 0 12 10 c9_21_0 c9_21_1
private theorem h9_21 : StepInput 21 p s8_21 d9_21 t9_21 s9_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_21_m_22 (by omega) (by omega)
private def d10_21 : Vec := f5Fixture 11 21 10
private def t10_21 : Vec := f5Fixture 12 21 10
private def s10_21 : Vec := f5Fixture 10 21 10
private def f10_21 : Nat → Bool := streamI 21 p s9_21 d10_21 t10_21 s10_21 colsGL
private theorem c10_21_0 : rangeCheck 0 12 f10_21 = true := by decide +kernel
private theorem c10_21_1 : rangeCheck 12 10 f10_21 = true := by decide +kernel
private theorem c10_21_m_22 : rangeCheck 0 22 f10_21 = true := concatenate 0 12 10 c10_21_0 c10_21_1
private theorem h10_21 : StepInput 21 p s9_21 d10_21 t10_21 s10_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_21_m_22 (by omega) (by omega)
private def d11_21 : Vec := f5Fixture 11 21 11
private def t11_21 : Vec := f5Fixture 12 21 11
private def s11_21 : Vec := f5Fixture 10 21 11
private def f11_21 : Nat → Bool := streamI 21 p s10_21 d11_21 t11_21 s11_21 cols0
private theorem c11_21_0 : rangeCheck 0 12 f11_21 = true := by decide +kernel
private theorem c11_21_1 : rangeCheck 12 10 f11_21 = true := by decide +kernel
private theorem c11_21_m_22 : rangeCheck 0 22 f11_21 = true := concatenate 0 12 10 c11_21_0 c11_21_1
private theorem h11_21 : StepInput 21 p s10_21 d11_21 t11_21 s11_21 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_21_m_22 (by omega) (by omega)
private def sums_21 : Vec := f5Fixture 13 21 0
private theorem rr_21_0 : rangeCheck 0 22 (fun z => rootRowOK z a s11_21 sums_21) = true := by decide +kernel
private theorem root_21 : rootRaw 21 p a s11_21 = 935453745431663453648353112491370488 := by
  rw [root_rows 21 p a s11_21 sums_21 (fun z hz => checked_range rr_21_0 (by omega) (by omega))]; decide +kernel
private theorem rm_21_0 : rangeCheck 0 22 (fun z => rowMaxOK z (s5_21.getD z 0)) = true := by decide +kernel
private theorem lo6val_21 : lower6Raw 21 p s5_21 = f5PredLo6 21 := by decide +kernel
private theorem state5_21 : f5State5 21 = matrix 21 s5_21 := by
  have ok := setup67.down (by decide : 21 ≤ 67)
  have hp : WeightsCorrect 21 (bins 16 21) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 21 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 21 s0_21 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_21_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 21 ≤ 113) _ _ p s0_21 d1_21 t1_21 s1_21 colsGL hp hkGL h1_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s1_21 d2_21 t2_21 s2_21 colsGL hp hkGL h2_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s2_21 d3_21 t3_21 s3_21 colsGL hp hkGL h3_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s3_21 d4_21 t4_21 s4_21 colsGL hp hkGL h4_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s4_21 d5_21 t5_21 s5_21 colsGL hp hkGL h5_21]
theorem lower6_21 (pick : Nat → Nat) (hpick : ∀ z ≤ 21, pick z ≤ z) :
    round (sum (21 + 1) fun z => read (bins 16 21) 21 z * read (f5State5 21) z (pick z)) ≤ f5PredLo6 21 := by
  have ok := setup67.down (by decide : 21 ≤ 67)
  rw [state5_21]
  exact (lower6_bound p s5_21 ok.weights (fun z hz => checked_range rm_21_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_21
theorem replay_21 : f5Inside 21 = f5Predicted 21 := by
  have ok := setup67.down (by decide : 21 ≤ 67)
  have hp : WeightsCorrect 21 (bins 16 21) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 21 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 21 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 21 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_21]
  rw [mat_step (by decide : 21 ≤ 113) _ _ p s5_21 d6_21 t6_21 s6_21 colsG hp hkG h6_21]; simp only [iterate]
  rw [mat_step (by decide : 21 ≤ 113) _ _ p s6_21 d7_21 t7_21 s7_21 colsGL hp hkGL h7_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s7_21 d8_21 t8_21 s8_21 colsGL hp hkGL h8_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s8_21 d9_21 t9_21 s9_21 colsGL hp hkGL h9_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s9_21 d10_21 t10_21 s10_21 colsGL hp hkGL h10_21,
      mat_step (by decide : 21 ≤ 113) _ _ p s10_21 d11_21 t11_21 s11_21 cols0 hp hk0 h11_21]
  exact ((root_correct p a s11_21 ok.weights ok.initial).trans root_21).trans (by decide +kernel)
private def u0_21 : Vec := f5Fixture 14 21 0
private theorem ust_21_0 : rangeCheck 0 22 (fun z => fastStartOK z (u0_21.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_21 : Vec := f5Fixture 15 21 1
private def ut1_21 : Vec := f5Fixture 16 21 1
private def u1_21 : Vec := f5Fixture 14 21 1
private def uf1_21 : Nat → Bool := streamI 21 p u0_21 ud1_21 ut1_21 u1_21 colsGL
private theorem uc1_21_0 : rangeCheck 0 12 uf1_21 = true := by decide +kernel
private theorem uc1_21_1 : rangeCheck 12 10 uf1_21 = true := by decide +kernel
private theorem uc1_21_m_22 : rangeCheck 0 22 uf1_21 = true := concatenate 0 12 10 uc1_21_0 uc1_21_1
private theorem uh1_21 : StepInput 21 p u0_21 ud1_21 ut1_21 u1_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_21_m_22 (by omega) (by omega)
private def ud2_21 : Vec := f5Fixture 15 21 2
private def ut2_21 : Vec := f5Fixture 16 21 2
private def u2_21 : Vec := f5Fixture 14 21 2
private def uf2_21 : Nat → Bool := streamI 21 p u1_21 ud2_21 ut2_21 u2_21 colsGL
private theorem uc2_21_0 : rangeCheck 0 12 uf2_21 = true := by decide +kernel
private theorem uc2_21_1 : rangeCheck 12 10 uf2_21 = true := by decide +kernel
private theorem uc2_21_m_22 : rangeCheck 0 22 uf2_21 = true := concatenate 0 12 10 uc2_21_0 uc2_21_1
private theorem uh2_21 : StepInput 21 p u1_21 ud2_21 ut2_21 u2_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_21_m_22 (by omega) (by omega)
private def ud3_21 : Vec := f5Fixture 15 21 3
private def ut3_21 : Vec := f5Fixture 16 21 3
private def u3_21 : Vec := f5Fixture 14 21 3
private def uf3_21 : Nat → Bool := streamI 21 p u2_21 ud3_21 ut3_21 u3_21 colsGL
private theorem uc3_21_0 : rangeCheck 0 12 uf3_21 = true := by decide +kernel
private theorem uc3_21_1 : rangeCheck 12 10 uf3_21 = true := by decide +kernel
private theorem uc3_21_m_22 : rangeCheck 0 22 uf3_21 = true := concatenate 0 12 10 uc3_21_0 uc3_21_1
private theorem uh3_21 : StepInput 21 p u2_21 ud3_21 ut3_21 u3_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_21_m_22 (by omega) (by omega)
private def ud4_21 : Vec := f5Fixture 15 21 4
private def ut4_21 : Vec := f5Fixture 16 21 4
private def u4_21 : Vec := f5Fixture 14 21 4
private def uf4_21 : Nat → Bool := streamI 21 p u3_21 ud4_21 ut4_21 u4_21 colsGL
private theorem uc4_21_0 : rangeCheck 0 12 uf4_21 = true := by decide +kernel
private theorem uc4_21_1 : rangeCheck 12 10 uf4_21 = true := by decide +kernel
private theorem uc4_21_m_22 : rangeCheck 0 22 uf4_21 = true := concatenate 0 12 10 uc4_21_0 uc4_21_1
private theorem uh4_21 : StepInput 21 p u3_21 ud4_21 ut4_21 u4_21 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_21_m_22 (by omega) (by omega)
private def ud5_21 : Vec := f5Fixture 15 21 5
private def ut5_21 : Vec := f5Fixture 16 21 5
private def u5_21 : Vec := f5Fixture 14 21 5
private def uf5_21 : Nat → Bool := streamI 21 p u4_21 ud5_21 ut5_21 u5_21 cols0
private theorem uc5_21_0 : rangeCheck 0 12 uf5_21 = true := by decide +kernel
private theorem uc5_21_1 : rangeCheck 12 10 uf5_21 = true := by decide +kernel
private theorem uc5_21_m_22 : rangeCheck 0 22 uf5_21 = true := concatenate 0 12 10 uc5_21_0 uc5_21_1
private theorem uh5_21 : StepInput 21 p u4_21 ud5_21 ut5_21 u5_21 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_21_m_22 (by omega) (by omega)
private def usums_21 : Vec := f5Fixture 17 21 0
private theorem urr_21_0 : rangeCheck 0 22 (fun z => rootRowOK z a u5_21 usums_21) = true := by decide +kernel
private theorem uroot_21 : rootRaw 21 p a u5_21 = 2714186429164505140119963309085030378918351134906227 := by
  rw [root_rows 21 p a u5_21 usums_21 (fun z hz => checked_range urr_21_0 (by omega) (by omega))]; decide +kernel
theorem upper6_21 : f5InUpper6 21 = f5PredUp6 21 := by
  have ok := setup67.down (by decide : 21 ≤ 67)
  have hp : WeightsCorrect 21 (bins 16 21) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 21 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 21 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 21 u0_21 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_21_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 21 ≤ 113) _ _ p u0_21 ud1_21 ut1_21 u1_21 colsGL hp hkGL uh1_21,
      mat_step (by decide : 21 ≤ 113) _ _ p u1_21 ud2_21 ut2_21 u2_21 colsGL hp hkGL uh2_21,
      mat_step (by decide : 21 ≤ 113) _ _ p u2_21 ud3_21 ut3_21 u3_21 colsGL hp hkGL uh3_21,
      mat_step (by decide : 21 ≤ 113) _ _ p u3_21 ud4_21 ut4_21 u4_21 colsGL hp hkGL uh4_21,
      mat_step (by decide : 21 ≤ 113) _ _ p u4_21 ud5_21 ut5_21 u5_21 cols0 hp hk0 uh5_21]
  exact ((root_correct p a u5_21 ok.weights ok.initial).trans uroot_21).trans (by decide +kernel)
end Q21

section Q22
private def s0_22 : Vec := f5Fixture 10 22 0
private theorem st_22_0 : rangeCheck 0 23 (fun z => fastStartOK z (s0_22.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_22 : Vec := f5Fixture 11 22 1
private def t1_22 : Vec := f5Fixture 12 22 1
private def s1_22 : Vec := f5Fixture 10 22 1
private def f1_22 : Nat → Bool := streamI 22 p s0_22 d1_22 t1_22 s1_22 colsGL
private theorem c1_22_0 : rangeCheck 0 12 f1_22 = true := by decide +kernel
private theorem c1_22_1 : rangeCheck 12 11 f1_22 = true := by decide +kernel
private theorem c1_22_m_23 : rangeCheck 0 23 f1_22 = true := concatenate 0 12 11 c1_22_0 c1_22_1
private theorem h1_22 : StepInput 22 p s0_22 d1_22 t1_22 s1_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_22_m_23 (by omega) (by omega)
private def d2_22 : Vec := f5Fixture 11 22 2
private def t2_22 : Vec := f5Fixture 12 22 2
private def s2_22 : Vec := f5Fixture 10 22 2
private def f2_22 : Nat → Bool := streamI 22 p s1_22 d2_22 t2_22 s2_22 colsGL
private theorem c2_22_0 : rangeCheck 0 12 f2_22 = true := by decide +kernel
private theorem c2_22_1 : rangeCheck 12 11 f2_22 = true := by decide +kernel
private theorem c2_22_m_23 : rangeCheck 0 23 f2_22 = true := concatenate 0 12 11 c2_22_0 c2_22_1
private theorem h2_22 : StepInput 22 p s1_22 d2_22 t2_22 s2_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_22_m_23 (by omega) (by omega)
private def d3_22 : Vec := f5Fixture 11 22 3
private def t3_22 : Vec := f5Fixture 12 22 3
private def s3_22 : Vec := f5Fixture 10 22 3
private def f3_22 : Nat → Bool := streamI 22 p s2_22 d3_22 t3_22 s3_22 colsGL
private theorem c3_22_0 : rangeCheck 0 12 f3_22 = true := by decide +kernel
private theorem c3_22_1 : rangeCheck 12 11 f3_22 = true := by decide +kernel
private theorem c3_22_m_23 : rangeCheck 0 23 f3_22 = true := concatenate 0 12 11 c3_22_0 c3_22_1
private theorem h3_22 : StepInput 22 p s2_22 d3_22 t3_22 s3_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_22_m_23 (by omega) (by omega)
private def d4_22 : Vec := f5Fixture 11 22 4
private def t4_22 : Vec := f5Fixture 12 22 4
private def s4_22 : Vec := f5Fixture 10 22 4
private def f4_22 : Nat → Bool := streamI 22 p s3_22 d4_22 t4_22 s4_22 colsGL
private theorem c4_22_0 : rangeCheck 0 12 f4_22 = true := by decide +kernel
private theorem c4_22_1 : rangeCheck 12 11 f4_22 = true := by decide +kernel
private theorem c4_22_m_23 : rangeCheck 0 23 f4_22 = true := concatenate 0 12 11 c4_22_0 c4_22_1
private theorem h4_22 : StepInput 22 p s3_22 d4_22 t4_22 s4_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_22_m_23 (by omega) (by omega)
private def d5_22 : Vec := f5Fixture 11 22 5
private def t5_22 : Vec := f5Fixture 12 22 5
private def s5_22 : Vec := f5Fixture 10 22 5
private def f5_22 : Nat → Bool := streamI 22 p s4_22 d5_22 t5_22 s5_22 colsGL
private theorem c5_22_0 : rangeCheck 0 12 f5_22 = true := by decide +kernel
private theorem c5_22_1 : rangeCheck 12 11 f5_22 = true := by decide +kernel
private theorem c5_22_m_23 : rangeCheck 0 23 f5_22 = true := concatenate 0 12 11 c5_22_0 c5_22_1
private theorem h5_22 : StepInput 22 p s4_22 d5_22 t5_22 s5_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_22_m_23 (by omega) (by omega)
private def d6_22 : Vec := f5Fixture 11 22 6
private def t6_22 : Vec := f5Fixture 12 22 6
private def s6_22 : Vec := f5Fixture 10 22 6
private def f6_22 : Nat → Bool := streamI 22 p s5_22 d6_22 t6_22 s6_22 colsG
private theorem c6_22_0 : rangeCheck 0 12 f6_22 = true := by decide +kernel
private theorem c6_22_1 : rangeCheck 12 11 f6_22 = true := by decide +kernel
private theorem c6_22_m_23 : rangeCheck 0 23 f6_22 = true := concatenate 0 12 11 c6_22_0 c6_22_1
private theorem h6_22 : StepInput 22 p s5_22 d6_22 t6_22 s6_22 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_22_m_23 (by omega) (by omega)
private def d7_22 : Vec := f5Fixture 11 22 7
private def t7_22 : Vec := f5Fixture 12 22 7
private def s7_22 : Vec := f5Fixture 10 22 7
private def f7_22 : Nat → Bool := streamI 22 p s6_22 d7_22 t7_22 s7_22 colsGL
private theorem c7_22_0 : rangeCheck 0 12 f7_22 = true := by decide +kernel
private theorem c7_22_1 : rangeCheck 12 11 f7_22 = true := by decide +kernel
private theorem c7_22_m_23 : rangeCheck 0 23 f7_22 = true := concatenate 0 12 11 c7_22_0 c7_22_1
private theorem h7_22 : StepInput 22 p s6_22 d7_22 t7_22 s7_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_22_m_23 (by omega) (by omega)
private def d8_22 : Vec := f5Fixture 11 22 8
private def t8_22 : Vec := f5Fixture 12 22 8
private def s8_22 : Vec := f5Fixture 10 22 8
private def f8_22 : Nat → Bool := streamI 22 p s7_22 d8_22 t8_22 s8_22 colsGL
private theorem c8_22_0 : rangeCheck 0 12 f8_22 = true := by decide +kernel
private theorem c8_22_1 : rangeCheck 12 11 f8_22 = true := by decide +kernel
private theorem c8_22_m_23 : rangeCheck 0 23 f8_22 = true := concatenate 0 12 11 c8_22_0 c8_22_1
private theorem h8_22 : StepInput 22 p s7_22 d8_22 t8_22 s8_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_22_m_23 (by omega) (by omega)
private def d9_22 : Vec := f5Fixture 11 22 9
private def t9_22 : Vec := f5Fixture 12 22 9
private def s9_22 : Vec := f5Fixture 10 22 9
private def f9_22 : Nat → Bool := streamI 22 p s8_22 d9_22 t9_22 s9_22 colsGL
private theorem c9_22_0 : rangeCheck 0 12 f9_22 = true := by decide +kernel
private theorem c9_22_1 : rangeCheck 12 11 f9_22 = true := by decide +kernel
private theorem c9_22_m_23 : rangeCheck 0 23 f9_22 = true := concatenate 0 12 11 c9_22_0 c9_22_1
private theorem h9_22 : StepInput 22 p s8_22 d9_22 t9_22 s9_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_22_m_23 (by omega) (by omega)
private def d10_22 : Vec := f5Fixture 11 22 10
private def t10_22 : Vec := f5Fixture 12 22 10
private def s10_22 : Vec := f5Fixture 10 22 10
private def f10_22 : Nat → Bool := streamI 22 p s9_22 d10_22 t10_22 s10_22 colsGL
private theorem c10_22_0 : rangeCheck 0 12 f10_22 = true := by decide +kernel
private theorem c10_22_1 : rangeCheck 12 11 f10_22 = true := by decide +kernel
private theorem c10_22_m_23 : rangeCheck 0 23 f10_22 = true := concatenate 0 12 11 c10_22_0 c10_22_1
private theorem h10_22 : StepInput 22 p s9_22 d10_22 t10_22 s10_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_22_m_23 (by omega) (by omega)
private def d11_22 : Vec := f5Fixture 11 22 11
private def t11_22 : Vec := f5Fixture 12 22 11
private def s11_22 : Vec := f5Fixture 10 22 11
private def f11_22 : Nat → Bool := streamI 22 p s10_22 d11_22 t11_22 s11_22 cols0
private theorem c11_22_0 : rangeCheck 0 12 f11_22 = true := by decide +kernel
private theorem c11_22_1 : rangeCheck 12 11 f11_22 = true := by decide +kernel
private theorem c11_22_m_23 : rangeCheck 0 23 f11_22 = true := concatenate 0 12 11 c11_22_0 c11_22_1
private theorem h11_22 : StepInput 22 p s10_22 d11_22 t11_22 s11_22 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_22_m_23 (by omega) (by omega)
private def sums_22 : Vec := f5Fixture 13 22 0
private theorem rr_22_0 : rangeCheck 0 23 (fun z => rootRowOK z a s11_22 sums_22) = true := by decide +kernel
private theorem root_22 : rootRaw 22 p a s11_22 = 1650096675751006608463424830008435526 := by
  rw [root_rows 22 p a s11_22 sums_22 (fun z hz => checked_range rr_22_0 (by omega) (by omega))]; decide +kernel
private theorem rm_22_0 : rangeCheck 0 23 (fun z => rowMaxOK z (s5_22.getD z 0)) = true := by decide +kernel
private theorem lo6val_22 : lower6Raw 22 p s5_22 = f5PredLo6 22 := by decide +kernel
private theorem state5_22 : f5State5 22 = matrix 22 s5_22 := by
  have ok := setup67.down (by decide : 22 ≤ 67)
  have hp : WeightsCorrect 22 (bins 16 22) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 22 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 22 s0_22 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_22_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 22 ≤ 113) _ _ p s0_22 d1_22 t1_22 s1_22 colsGL hp hkGL h1_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s1_22 d2_22 t2_22 s2_22 colsGL hp hkGL h2_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s2_22 d3_22 t3_22 s3_22 colsGL hp hkGL h3_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s3_22 d4_22 t4_22 s4_22 colsGL hp hkGL h4_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s4_22 d5_22 t5_22 s5_22 colsGL hp hkGL h5_22]
theorem lower6_22 (pick : Nat → Nat) (hpick : ∀ z ≤ 22, pick z ≤ z) :
    round (sum (22 + 1) fun z => read (bins 16 22) 22 z * read (f5State5 22) z (pick z)) ≤ f5PredLo6 22 := by
  have ok := setup67.down (by decide : 22 ≤ 67)
  rw [state5_22]
  exact (lower6_bound p s5_22 ok.weights (fun z hz => checked_range rm_22_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_22
theorem replay_22 : f5Inside 22 = f5Predicted 22 := by
  have ok := setup67.down (by decide : 22 ≤ 67)
  have hp : WeightsCorrect 22 (bins 16 22) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 22 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 22 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 22 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_22]
  rw [mat_step (by decide : 22 ≤ 113) _ _ p s5_22 d6_22 t6_22 s6_22 colsG hp hkG h6_22]; simp only [iterate]
  rw [mat_step (by decide : 22 ≤ 113) _ _ p s6_22 d7_22 t7_22 s7_22 colsGL hp hkGL h7_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s7_22 d8_22 t8_22 s8_22 colsGL hp hkGL h8_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s8_22 d9_22 t9_22 s9_22 colsGL hp hkGL h9_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s9_22 d10_22 t10_22 s10_22 colsGL hp hkGL h10_22,
      mat_step (by decide : 22 ≤ 113) _ _ p s10_22 d11_22 t11_22 s11_22 cols0 hp hk0 h11_22]
  exact ((root_correct p a s11_22 ok.weights ok.initial).trans root_22).trans (by decide +kernel)
private def u0_22 : Vec := f5Fixture 14 22 0
private theorem ust_22_0 : rangeCheck 0 23 (fun z => fastStartOK z (u0_22.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_22 : Vec := f5Fixture 15 22 1
private def ut1_22 : Vec := f5Fixture 16 22 1
private def u1_22 : Vec := f5Fixture 14 22 1
private def uf1_22 : Nat → Bool := streamI 22 p u0_22 ud1_22 ut1_22 u1_22 colsGL
private theorem uc1_22_0 : rangeCheck 0 12 uf1_22 = true := by decide +kernel
private theorem uc1_22_1 : rangeCheck 12 11 uf1_22 = true := by decide +kernel
private theorem uc1_22_m_23 : rangeCheck 0 23 uf1_22 = true := concatenate 0 12 11 uc1_22_0 uc1_22_1
private theorem uh1_22 : StepInput 22 p u0_22 ud1_22 ut1_22 u1_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_22_m_23 (by omega) (by omega)
private def ud2_22 : Vec := f5Fixture 15 22 2
private def ut2_22 : Vec := f5Fixture 16 22 2
private def u2_22 : Vec := f5Fixture 14 22 2
private def uf2_22 : Nat → Bool := streamI 22 p u1_22 ud2_22 ut2_22 u2_22 colsGL
private theorem uc2_22_0 : rangeCheck 0 12 uf2_22 = true := by decide +kernel
private theorem uc2_22_1 : rangeCheck 12 11 uf2_22 = true := by decide +kernel
private theorem uc2_22_m_23 : rangeCheck 0 23 uf2_22 = true := concatenate 0 12 11 uc2_22_0 uc2_22_1
private theorem uh2_22 : StepInput 22 p u1_22 ud2_22 ut2_22 u2_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_22_m_23 (by omega) (by omega)
private def ud3_22 : Vec := f5Fixture 15 22 3
private def ut3_22 : Vec := f5Fixture 16 22 3
private def u3_22 : Vec := f5Fixture 14 22 3
private def uf3_22 : Nat → Bool := streamI 22 p u2_22 ud3_22 ut3_22 u3_22 colsGL
private theorem uc3_22_0 : rangeCheck 0 12 uf3_22 = true := by decide +kernel
private theorem uc3_22_1 : rangeCheck 12 11 uf3_22 = true := by decide +kernel
private theorem uc3_22_m_23 : rangeCheck 0 23 uf3_22 = true := concatenate 0 12 11 uc3_22_0 uc3_22_1
private theorem uh3_22 : StepInput 22 p u2_22 ud3_22 ut3_22 u3_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_22_m_23 (by omega) (by omega)
private def ud4_22 : Vec := f5Fixture 15 22 4
private def ut4_22 : Vec := f5Fixture 16 22 4
private def u4_22 : Vec := f5Fixture 14 22 4
private def uf4_22 : Nat → Bool := streamI 22 p u3_22 ud4_22 ut4_22 u4_22 colsGL
private theorem uc4_22_0 : rangeCheck 0 12 uf4_22 = true := by decide +kernel
private theorem uc4_22_1 : rangeCheck 12 11 uf4_22 = true := by decide +kernel
private theorem uc4_22_m_23 : rangeCheck 0 23 uf4_22 = true := concatenate 0 12 11 uc4_22_0 uc4_22_1
private theorem uh4_22 : StepInput 22 p u3_22 ud4_22 ut4_22 u4_22 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_22_m_23 (by omega) (by omega)
private def ud5_22 : Vec := f5Fixture 15 22 5
private def ut5_22 : Vec := f5Fixture 16 22 5
private def u5_22 : Vec := f5Fixture 14 22 5
private def uf5_22 : Nat → Bool := streamI 22 p u4_22 ud5_22 ut5_22 u5_22 cols0
private theorem uc5_22_0 : rangeCheck 0 12 uf5_22 = true := by decide +kernel
private theorem uc5_22_1 : rangeCheck 12 11 uf5_22 = true := by decide +kernel
private theorem uc5_22_m_23 : rangeCheck 0 23 uf5_22 = true := concatenate 0 12 11 uc5_22_0 uc5_22_1
private theorem uh5_22 : StepInput 22 p u4_22 ud5_22 ut5_22 u5_22 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_22_m_23 (by omega) (by omega)
private def usums_22 : Vec := f5Fixture 17 22 0
private theorem urr_22_0 : rangeCheck 0 23 (fun z => rootRowOK z a u5_22 usums_22) = true := by decide +kernel
private theorem uroot_22 : rootRaw 22 p a u5_22 = 3704943004047043080639444137436663932974003531663277 := by
  rw [root_rows 22 p a u5_22 usums_22 (fun z hz => checked_range urr_22_0 (by omega) (by omega))]; decide +kernel
theorem upper6_22 : f5InUpper6 22 = f5PredUp6 22 := by
  have ok := setup67.down (by decide : 22 ≤ 67)
  have hp : WeightsCorrect 22 (bins 16 22) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 22 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 22 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 22 u0_22 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_22_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 22 ≤ 113) _ _ p u0_22 ud1_22 ut1_22 u1_22 colsGL hp hkGL uh1_22,
      mat_step (by decide : 22 ≤ 113) _ _ p u1_22 ud2_22 ut2_22 u2_22 colsGL hp hkGL uh2_22,
      mat_step (by decide : 22 ≤ 113) _ _ p u2_22 ud3_22 ut3_22 u3_22 colsGL hp hkGL uh3_22,
      mat_step (by decide : 22 ≤ 113) _ _ p u3_22 ud4_22 ut4_22 u4_22 colsGL hp hkGL uh4_22,
      mat_step (by decide : 22 ≤ 113) _ _ p u4_22 ud5_22 ut5_22 u5_22 cols0 hp hk0 uh5_22]
  exact ((root_correct p a u5_22 ok.weights ok.initial).trans uroot_22).trans (by decide +kernel)
end Q22

section Q23
private def s0_23 : Vec := f5Fixture 10 23 0
private theorem st_23_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_23.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private def d1_23 : Vec := f5Fixture 11 23 1
private def t1_23 : Vec := f5Fixture 12 23 1
private def s1_23 : Vec := f5Fixture 10 23 1
private def f1_23 : Nat → Bool := streamI 23 p s0_23 d1_23 t1_23 s1_23 colsGL
private theorem c1_23_0 : rangeCheck 0 12 f1_23 = true := by decide +kernel
private theorem c1_23_1 : rangeCheck 12 12 f1_23 = true := by decide +kernel
private theorem c1_23_m_24 : rangeCheck 0 24 f1_23 = true := concatenate 0 12 12 c1_23_0 c1_23_1
private theorem h1_23 : StepInput 23 p s0_23 d1_23 t1_23 s1_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_23_m_24 (by omega) (by omega)
private def d2_23 : Vec := f5Fixture 11 23 2
private def t2_23 : Vec := f5Fixture 12 23 2
private def s2_23 : Vec := f5Fixture 10 23 2
private def f2_23 : Nat → Bool := streamI 23 p s1_23 d2_23 t2_23 s2_23 colsGL
private theorem c2_23_0 : rangeCheck 0 12 f2_23 = true := by decide +kernel
private theorem c2_23_1 : rangeCheck 12 12 f2_23 = true := by decide +kernel
private theorem c2_23_m_24 : rangeCheck 0 24 f2_23 = true := concatenate 0 12 12 c2_23_0 c2_23_1
private theorem h2_23 : StepInput 23 p s1_23 d2_23 t2_23 s2_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_23_m_24 (by omega) (by omega)
private def d3_23 : Vec := f5Fixture 11 23 3
private def t3_23 : Vec := f5Fixture 12 23 3
private def s3_23 : Vec := f5Fixture 10 23 3
private def f3_23 : Nat → Bool := streamI 23 p s2_23 d3_23 t3_23 s3_23 colsGL
private theorem c3_23_0 : rangeCheck 0 12 f3_23 = true := by decide +kernel
private theorem c3_23_1 : rangeCheck 12 12 f3_23 = true := by decide +kernel
private theorem c3_23_m_24 : rangeCheck 0 24 f3_23 = true := concatenate 0 12 12 c3_23_0 c3_23_1
private theorem h3_23 : StepInput 23 p s2_23 d3_23 t3_23 s3_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_23_m_24 (by omega) (by omega)
private def d4_23 : Vec := f5Fixture 11 23 4
private def t4_23 : Vec := f5Fixture 12 23 4
private def s4_23 : Vec := f5Fixture 10 23 4
private def f4_23 : Nat → Bool := streamI 23 p s3_23 d4_23 t4_23 s4_23 colsGL
private theorem c4_23_0 : rangeCheck 0 12 f4_23 = true := by decide +kernel
private theorem c4_23_1 : rangeCheck 12 12 f4_23 = true := by decide +kernel
private theorem c4_23_m_24 : rangeCheck 0 24 f4_23 = true := concatenate 0 12 12 c4_23_0 c4_23_1
private theorem h4_23 : StepInput 23 p s3_23 d4_23 t4_23 s4_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_23_m_24 (by omega) (by omega)
private def d5_23 : Vec := f5Fixture 11 23 5
private def t5_23 : Vec := f5Fixture 12 23 5
private def s5_23 : Vec := f5Fixture 10 23 5
private def f5_23 : Nat → Bool := streamI 23 p s4_23 d5_23 t5_23 s5_23 colsGL
private theorem c5_23_0 : rangeCheck 0 12 f5_23 = true := by decide +kernel
private theorem c5_23_1 : rangeCheck 12 12 f5_23 = true := by decide +kernel
private theorem c5_23_m_24 : rangeCheck 0 24 f5_23 = true := concatenate 0 12 12 c5_23_0 c5_23_1
private theorem h5_23 : StepInput 23 p s4_23 d5_23 t5_23 s5_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_23_m_24 (by omega) (by omega)
private def d6_23 : Vec := f5Fixture 11 23 6
private def t6_23 : Vec := f5Fixture 12 23 6
private def s6_23 : Vec := f5Fixture 10 23 6
private def f6_23 : Nat → Bool := streamI 23 p s5_23 d6_23 t6_23 s6_23 colsG
private theorem c6_23_0 : rangeCheck 0 12 f6_23 = true := by decide +kernel
private theorem c6_23_1 : rangeCheck 12 12 f6_23 = true := by decide +kernel
private theorem c6_23_m_24 : rangeCheck 0 24 f6_23 = true := concatenate 0 12 12 c6_23_0 c6_23_1
private theorem h6_23 : StepInput 23 p s5_23 d6_23 t6_23 s6_23 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_23_m_24 (by omega) (by omega)
private def d7_23 : Vec := f5Fixture 11 23 7
private def t7_23 : Vec := f5Fixture 12 23 7
private def s7_23 : Vec := f5Fixture 10 23 7
private def f7_23 : Nat → Bool := streamI 23 p s6_23 d7_23 t7_23 s7_23 colsGL
private theorem c7_23_0 : rangeCheck 0 12 f7_23 = true := by decide +kernel
private theorem c7_23_1 : rangeCheck 12 12 f7_23 = true := by decide +kernel
private theorem c7_23_m_24 : rangeCheck 0 24 f7_23 = true := concatenate 0 12 12 c7_23_0 c7_23_1
private theorem h7_23 : StepInput 23 p s6_23 d7_23 t7_23 s7_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_23_m_24 (by omega) (by omega)
private def d8_23 : Vec := f5Fixture 11 23 8
private def t8_23 : Vec := f5Fixture 12 23 8
private def s8_23 : Vec := f5Fixture 10 23 8
private def f8_23 : Nat → Bool := streamI 23 p s7_23 d8_23 t8_23 s8_23 colsGL
private theorem c8_23_0 : rangeCheck 0 12 f8_23 = true := by decide +kernel
private theorem c8_23_1 : rangeCheck 12 12 f8_23 = true := by decide +kernel
private theorem c8_23_m_24 : rangeCheck 0 24 f8_23 = true := concatenate 0 12 12 c8_23_0 c8_23_1
private theorem h8_23 : StepInput 23 p s7_23 d8_23 t8_23 s8_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_23_m_24 (by omega) (by omega)
private def d9_23 : Vec := f5Fixture 11 23 9
private def t9_23 : Vec := f5Fixture 12 23 9
private def s9_23 : Vec := f5Fixture 10 23 9
private def f9_23 : Nat → Bool := streamI 23 p s8_23 d9_23 t9_23 s9_23 colsGL
private theorem c9_23_0 : rangeCheck 0 12 f9_23 = true := by decide +kernel
private theorem c9_23_1 : rangeCheck 12 12 f9_23 = true := by decide +kernel
private theorem c9_23_m_24 : rangeCheck 0 24 f9_23 = true := concatenate 0 12 12 c9_23_0 c9_23_1
private theorem h9_23 : StepInput 23 p s8_23 d9_23 t9_23 s9_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_23_m_24 (by omega) (by omega)
private def d10_23 : Vec := f5Fixture 11 23 10
private def t10_23 : Vec := f5Fixture 12 23 10
private def s10_23 : Vec := f5Fixture 10 23 10
private def f10_23 : Nat → Bool := streamI 23 p s9_23 d10_23 t10_23 s10_23 colsGL
private theorem c10_23_0 : rangeCheck 0 12 f10_23 = true := by decide +kernel
private theorem c10_23_1 : rangeCheck 12 12 f10_23 = true := by decide +kernel
private theorem c10_23_m_24 : rangeCheck 0 24 f10_23 = true := concatenate 0 12 12 c10_23_0 c10_23_1
private theorem h10_23 : StepInput 23 p s9_23 d10_23 t10_23 s10_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_23_m_24 (by omega) (by omega)
private def d11_23 : Vec := f5Fixture 11 23 11
private def t11_23 : Vec := f5Fixture 12 23 11
private def s11_23 : Vec := f5Fixture 10 23 11
private def f11_23 : Nat → Bool := streamI 23 p s10_23 d11_23 t11_23 s11_23 cols0
private theorem c11_23_0 : rangeCheck 0 12 f11_23 = true := by decide +kernel
private theorem c11_23_1 : rangeCheck 12 12 f11_23 = true := by decide +kernel
private theorem c11_23_m_24 : rangeCheck 0 24 f11_23 = true := concatenate 0 12 12 c11_23_0 c11_23_1
private theorem h11_23 : StepInput 23 p s10_23 d11_23 t11_23 s11_23 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_23_m_24 (by omega) (by omega)
private def sums_23 : Vec := f5Fixture 13 23 0
private theorem rr_23_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_23 sums_23) = true := by decide +kernel
private theorem root_23 : rootRaw 23 p a s11_23 = 2859631392180104159882229871111422377 := by
  rw [root_rows 23 p a s11_23 sums_23 (fun z hz => checked_range rr_23_0 (by omega) (by omega))]; decide +kernel
private theorem rm_23_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_23.getD z 0)) = true := by decide +kernel
private theorem lo6val_23 : lower6Raw 23 p s5_23 = f5PredLo6 23 := by decide +kernel
private theorem state5_23 : f5State5 23 = matrix 23 s5_23 := by
  have ok := setup67.down (by decide : 23 ≤ 67)
  have hp : WeightsCorrect 23 (bins 16 23) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 23 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 23 s0_23 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_23_0 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 23 ≤ 113) _ _ p s0_23 d1_23 t1_23 s1_23 colsGL hp hkGL h1_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s1_23 d2_23 t2_23 s2_23 colsGL hp hkGL h2_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s2_23 d3_23 t3_23 s3_23 colsGL hp hkGL h3_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s3_23 d4_23 t4_23 s4_23 colsGL hp hkGL h4_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s4_23 d5_23 t5_23 s5_23 colsGL hp hkGL h5_23]
theorem lower6_23 (pick : Nat → Nat) (hpick : ∀ z ≤ 23, pick z ≤ z) :
    round (sum (23 + 1) fun z => read (bins 16 23) 23 z * read (f5State5 23) z (pick z)) ≤ f5PredLo6 23 := by
  have ok := setup67.down (by decide : 23 ≤ 67)
  rw [state5_23]
  exact (lower6_bound p s5_23 ok.weights (fun z hz => checked_range rm_23_0 (by omega) (by omega)) pick hpick).trans_eq lo6val_23
theorem replay_23 : f5Inside 23 = f5Predicted 23 := by
  have ok := setup67.down (by decide : 23 ≤ 67)
  have hp : WeightsCorrect 23 (bins 16 23) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 23 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 23 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 23 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_23]
  rw [mat_step (by decide : 23 ≤ 113) _ _ p s5_23 d6_23 t6_23 s6_23 colsG hp hkG h6_23]; simp only [iterate]
  rw [mat_step (by decide : 23 ≤ 113) _ _ p s6_23 d7_23 t7_23 s7_23 colsGL hp hkGL h7_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s7_23 d8_23 t8_23 s8_23 colsGL hp hkGL h8_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s8_23 d9_23 t9_23 s9_23 colsGL hp hkGL h9_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s9_23 d10_23 t10_23 s10_23 colsGL hp hkGL h10_23,
      mat_step (by decide : 23 ≤ 113) _ _ p s10_23 d11_23 t11_23 s11_23 cols0 hp hk0 h11_23]
  exact ((root_correct p a s11_23 ok.weights ok.initial).trans root_23).trans (by decide +kernel)
private def u0_23 : Vec := f5Fixture 14 23 0
private theorem ust_23_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_23.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private def ud1_23 : Vec := f5Fixture 15 23 1
private def ut1_23 : Vec := f5Fixture 16 23 1
private def u1_23 : Vec := f5Fixture 14 23 1
private def uf1_23 : Nat → Bool := streamI 23 p u0_23 ud1_23 ut1_23 u1_23 colsGL
private theorem uc1_23_0 : rangeCheck 0 12 uf1_23 = true := by decide +kernel
private theorem uc1_23_1 : rangeCheck 12 12 uf1_23 = true := by decide +kernel
private theorem uc1_23_m_24 : rangeCheck 0 24 uf1_23 = true := concatenate 0 12 12 uc1_23_0 uc1_23_1
private theorem uh1_23 : StepInput 23 p u0_23 ud1_23 ut1_23 u1_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_23_m_24 (by omega) (by omega)
private def ud2_23 : Vec := f5Fixture 15 23 2
private def ut2_23 : Vec := f5Fixture 16 23 2
private def u2_23 : Vec := f5Fixture 14 23 2
private def uf2_23 : Nat → Bool := streamI 23 p u1_23 ud2_23 ut2_23 u2_23 colsGL
private theorem uc2_23_0 : rangeCheck 0 12 uf2_23 = true := by decide +kernel
private theorem uc2_23_1 : rangeCheck 12 12 uf2_23 = true := by decide +kernel
private theorem uc2_23_m_24 : rangeCheck 0 24 uf2_23 = true := concatenate 0 12 12 uc2_23_0 uc2_23_1
private theorem uh2_23 : StepInput 23 p u1_23 ud2_23 ut2_23 u2_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_23_m_24 (by omega) (by omega)
private def ud3_23 : Vec := f5Fixture 15 23 3
private def ut3_23 : Vec := f5Fixture 16 23 3
private def u3_23 : Vec := f5Fixture 14 23 3
private def uf3_23 : Nat → Bool := streamI 23 p u2_23 ud3_23 ut3_23 u3_23 colsGL
private theorem uc3_23_0 : rangeCheck 0 12 uf3_23 = true := by decide +kernel
private theorem uc3_23_1 : rangeCheck 12 12 uf3_23 = true := by decide +kernel
private theorem uc3_23_m_24 : rangeCheck 0 24 uf3_23 = true := concatenate 0 12 12 uc3_23_0 uc3_23_1
private theorem uh3_23 : StepInput 23 p u2_23 ud3_23 ut3_23 u3_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_23_m_24 (by omega) (by omega)
private def ud4_23 : Vec := f5Fixture 15 23 4
private def ut4_23 : Vec := f5Fixture 16 23 4
private def u4_23 : Vec := f5Fixture 14 23 4
private def uf4_23 : Nat → Bool := streamI 23 p u3_23 ud4_23 ut4_23 u4_23 colsGL
private theorem uc4_23_0 : rangeCheck 0 12 uf4_23 = true := by decide +kernel
private theorem uc4_23_1 : rangeCheck 12 12 uf4_23 = true := by decide +kernel
private theorem uc4_23_m_24 : rangeCheck 0 24 uf4_23 = true := concatenate 0 12 12 uc4_23_0 uc4_23_1
private theorem uh4_23 : StepInput 23 p u3_23 ud4_23 ut4_23 u4_23 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_23_m_24 (by omega) (by omega)
private def ud5_23 : Vec := f5Fixture 15 23 5
private def ut5_23 : Vec := f5Fixture 16 23 5
private def u5_23 : Vec := f5Fixture 14 23 5
private def uf5_23 : Nat → Bool := streamI 23 p u4_23 ud5_23 ut5_23 u5_23 cols0
private theorem uc5_23_0 : rangeCheck 0 12 uf5_23 = true := by decide +kernel
private theorem uc5_23_1 : rangeCheck 12 12 uf5_23 = true := by decide +kernel
private theorem uc5_23_m_24 : rangeCheck 0 24 uf5_23 = true := concatenate 0 12 12 uc5_23_0 uc5_23_1
private theorem uh5_23 : StepInput 23 p u4_23 ud5_23 ut5_23 u5_23 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_23_m_24 (by omega) (by omega)
private def usums_23 : Vec := f5Fixture 17 23 0
private theorem urr_23_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_23 usums_23) = true := by decide +kernel
private theorem uroot_23 : rootRaw 23 p a u5_23 = 5004696463286041723266117885174583214614355788455099 := by
  rw [root_rows 23 p a u5_23 usums_23 (fun z hz => checked_range urr_23_0 (by omega) (by omega))]; decide +kernel
theorem upper6_23 : f5InUpper6 23 = f5PredUp6 23 := by
  have ok := setup67.down (by decide : 23 ≤ 67)
  have hp : WeightsCorrect 23 (bins 16 23) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 23 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 23 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 23 u0_23 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_23_0 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 23 ≤ 113) _ _ p u0_23 ud1_23 ut1_23 u1_23 colsGL hp hkGL uh1_23,
      mat_step (by decide : 23 ≤ 113) _ _ p u1_23 ud2_23 ut2_23 u2_23 colsGL hp hkGL uh2_23,
      mat_step (by decide : 23 ≤ 113) _ _ p u2_23 ud3_23 ut3_23 u3_23 colsGL hp hkGL uh3_23,
      mat_step (by decide : 23 ≤ 113) _ _ p u3_23 ud4_23 ut4_23 u4_23 colsGL hp hkGL uh4_23,
      mat_step (by decide : 23 ≤ 113) _ _ p u4_23 ud5_23 ut5_23 u5_23 cols0 hp hk0 uh5_23]
  exact ((root_correct p a u5_23 ok.weights ok.initial).trans uroot_23).trans (by decide +kernel)
end Q23

section Q24
private def s0_24 : Vec := f5Fixture 10 24 0
private theorem st_24_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_24.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_24_1 : rangeCheck 24 1 (fun z => fastStartOK z (s0_24.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_24_m_25 : rangeCheck 0 25 (fun z => fastStartOK z (s0_24.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 1 st_24_0 st_24_1
private def d1_24 : Vec := f5Fixture 11 24 1
private def t1_24 : Vec := f5Fixture 12 24 1
private def s1_24 : Vec := f5Fixture 10 24 1
private def f1_24 : Nat → Bool := streamI 24 p s0_24 d1_24 t1_24 s1_24 colsGL
private theorem c1_24_0 : rangeCheck 0 12 f1_24 = true := by decide +kernel
private theorem c1_24_1 : rangeCheck 12 12 f1_24 = true := by decide +kernel
private theorem c1_24_2 : rangeCheck 24 1 f1_24 = true := by decide +kernel
private theorem c1_24_m_24 : rangeCheck 0 24 f1_24 = true := concatenate 0 12 12 c1_24_0 c1_24_1
private theorem c1_24_m_25 : rangeCheck 0 25 f1_24 = true := concatenate 0 24 1 c1_24_m_24 c1_24_2
private theorem h1_24 : StepInput 24 p s0_24 d1_24 t1_24 s1_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_24_m_25 (by omega) (by omega)
private def d2_24 : Vec := f5Fixture 11 24 2
private def t2_24 : Vec := f5Fixture 12 24 2
private def s2_24 : Vec := f5Fixture 10 24 2
private def f2_24 : Nat → Bool := streamI 24 p s1_24 d2_24 t2_24 s2_24 colsGL
private theorem c2_24_0 : rangeCheck 0 12 f2_24 = true := by decide +kernel
private theorem c2_24_1 : rangeCheck 12 12 f2_24 = true := by decide +kernel
private theorem c2_24_2 : rangeCheck 24 1 f2_24 = true := by decide +kernel
private theorem c2_24_m_24 : rangeCheck 0 24 f2_24 = true := concatenate 0 12 12 c2_24_0 c2_24_1
private theorem c2_24_m_25 : rangeCheck 0 25 f2_24 = true := concatenate 0 24 1 c2_24_m_24 c2_24_2
private theorem h2_24 : StepInput 24 p s1_24 d2_24 t2_24 s2_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_24_m_25 (by omega) (by omega)
private def d3_24 : Vec := f5Fixture 11 24 3
private def t3_24 : Vec := f5Fixture 12 24 3
private def s3_24 : Vec := f5Fixture 10 24 3
private def f3_24 : Nat → Bool := streamI 24 p s2_24 d3_24 t3_24 s3_24 colsGL
private theorem c3_24_0 : rangeCheck 0 12 f3_24 = true := by decide +kernel
private theorem c3_24_1 : rangeCheck 12 12 f3_24 = true := by decide +kernel
private theorem c3_24_2 : rangeCheck 24 1 f3_24 = true := by decide +kernel
private theorem c3_24_m_24 : rangeCheck 0 24 f3_24 = true := concatenate 0 12 12 c3_24_0 c3_24_1
private theorem c3_24_m_25 : rangeCheck 0 25 f3_24 = true := concatenate 0 24 1 c3_24_m_24 c3_24_2
private theorem h3_24 : StepInput 24 p s2_24 d3_24 t3_24 s3_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_24_m_25 (by omega) (by omega)
private def d4_24 : Vec := f5Fixture 11 24 4
private def t4_24 : Vec := f5Fixture 12 24 4
private def s4_24 : Vec := f5Fixture 10 24 4
private def f4_24 : Nat → Bool := streamI 24 p s3_24 d4_24 t4_24 s4_24 colsGL
private theorem c4_24_0 : rangeCheck 0 12 f4_24 = true := by decide +kernel
private theorem c4_24_1 : rangeCheck 12 12 f4_24 = true := by decide +kernel
private theorem c4_24_2 : rangeCheck 24 1 f4_24 = true := by decide +kernel
private theorem c4_24_m_24 : rangeCheck 0 24 f4_24 = true := concatenate 0 12 12 c4_24_0 c4_24_1
private theorem c4_24_m_25 : rangeCheck 0 25 f4_24 = true := concatenate 0 24 1 c4_24_m_24 c4_24_2
private theorem h4_24 : StepInput 24 p s3_24 d4_24 t4_24 s4_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_24_m_25 (by omega) (by omega)
private def d5_24 : Vec := f5Fixture 11 24 5
private def t5_24 : Vec := f5Fixture 12 24 5
private def s5_24 : Vec := f5Fixture 10 24 5
private def f5_24 : Nat → Bool := streamI 24 p s4_24 d5_24 t5_24 s5_24 colsGL
private theorem c5_24_0 : rangeCheck 0 12 f5_24 = true := by decide +kernel
private theorem c5_24_1 : rangeCheck 12 12 f5_24 = true := by decide +kernel
private theorem c5_24_2 : rangeCheck 24 1 f5_24 = true := by decide +kernel
private theorem c5_24_m_24 : rangeCheck 0 24 f5_24 = true := concatenate 0 12 12 c5_24_0 c5_24_1
private theorem c5_24_m_25 : rangeCheck 0 25 f5_24 = true := concatenate 0 24 1 c5_24_m_24 c5_24_2
private theorem h5_24 : StepInput 24 p s4_24 d5_24 t5_24 s5_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_24_m_25 (by omega) (by omega)
private def d6_24 : Vec := f5Fixture 11 24 6
private def t6_24 : Vec := f5Fixture 12 24 6
private def s6_24 : Vec := f5Fixture 10 24 6
private def f6_24 : Nat → Bool := streamI 24 p s5_24 d6_24 t6_24 s6_24 colsG
private theorem c6_24_0 : rangeCheck 0 12 f6_24 = true := by decide +kernel
private theorem c6_24_1 : rangeCheck 12 12 f6_24 = true := by decide +kernel
private theorem c6_24_2 : rangeCheck 24 1 f6_24 = true := by decide +kernel
private theorem c6_24_m_24 : rangeCheck 0 24 f6_24 = true := concatenate 0 12 12 c6_24_0 c6_24_1
private theorem c6_24_m_25 : rangeCheck 0 25 f6_24 = true := concatenate 0 24 1 c6_24_m_24 c6_24_2
private theorem h6_24 : StepInput 24 p s5_24 d6_24 t6_24 s6_24 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_24_m_25 (by omega) (by omega)
private def d7_24 : Vec := f5Fixture 11 24 7
private def t7_24 : Vec := f5Fixture 12 24 7
private def s7_24 : Vec := f5Fixture 10 24 7
private def f7_24 : Nat → Bool := streamI 24 p s6_24 d7_24 t7_24 s7_24 colsGL
private theorem c7_24_0 : rangeCheck 0 12 f7_24 = true := by decide +kernel
private theorem c7_24_1 : rangeCheck 12 12 f7_24 = true := by decide +kernel
private theorem c7_24_2 : rangeCheck 24 1 f7_24 = true := by decide +kernel
private theorem c7_24_m_24 : rangeCheck 0 24 f7_24 = true := concatenate 0 12 12 c7_24_0 c7_24_1
private theorem c7_24_m_25 : rangeCheck 0 25 f7_24 = true := concatenate 0 24 1 c7_24_m_24 c7_24_2
private theorem h7_24 : StepInput 24 p s6_24 d7_24 t7_24 s7_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_24_m_25 (by omega) (by omega)
private def d8_24 : Vec := f5Fixture 11 24 8
private def t8_24 : Vec := f5Fixture 12 24 8
private def s8_24 : Vec := f5Fixture 10 24 8
private def f8_24 : Nat → Bool := streamI 24 p s7_24 d8_24 t8_24 s8_24 colsGL
private theorem c8_24_0 : rangeCheck 0 12 f8_24 = true := by decide +kernel
private theorem c8_24_1 : rangeCheck 12 12 f8_24 = true := by decide +kernel
private theorem c8_24_2 : rangeCheck 24 1 f8_24 = true := by decide +kernel
private theorem c8_24_m_24 : rangeCheck 0 24 f8_24 = true := concatenate 0 12 12 c8_24_0 c8_24_1
private theorem c8_24_m_25 : rangeCheck 0 25 f8_24 = true := concatenate 0 24 1 c8_24_m_24 c8_24_2
private theorem h8_24 : StepInput 24 p s7_24 d8_24 t8_24 s8_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_24_m_25 (by omega) (by omega)
private def d9_24 : Vec := f5Fixture 11 24 9
private def t9_24 : Vec := f5Fixture 12 24 9
private def s9_24 : Vec := f5Fixture 10 24 9
private def f9_24 : Nat → Bool := streamI 24 p s8_24 d9_24 t9_24 s9_24 colsGL
private theorem c9_24_0 : rangeCheck 0 12 f9_24 = true := by decide +kernel
private theorem c9_24_1 : rangeCheck 12 12 f9_24 = true := by decide +kernel
private theorem c9_24_2 : rangeCheck 24 1 f9_24 = true := by decide +kernel
private theorem c9_24_m_24 : rangeCheck 0 24 f9_24 = true := concatenate 0 12 12 c9_24_0 c9_24_1
private theorem c9_24_m_25 : rangeCheck 0 25 f9_24 = true := concatenate 0 24 1 c9_24_m_24 c9_24_2
private theorem h9_24 : StepInput 24 p s8_24 d9_24 t9_24 s9_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_24_m_25 (by omega) (by omega)
private def d10_24 : Vec := f5Fixture 11 24 10
private def t10_24 : Vec := f5Fixture 12 24 10
private def s10_24 : Vec := f5Fixture 10 24 10
private def f10_24 : Nat → Bool := streamI 24 p s9_24 d10_24 t10_24 s10_24 colsGL
private theorem c10_24_0 : rangeCheck 0 12 f10_24 = true := by decide +kernel
private theorem c10_24_1 : rangeCheck 12 12 f10_24 = true := by decide +kernel
private theorem c10_24_2 : rangeCheck 24 1 f10_24 = true := by decide +kernel
private theorem c10_24_m_24 : rangeCheck 0 24 f10_24 = true := concatenate 0 12 12 c10_24_0 c10_24_1
private theorem c10_24_m_25 : rangeCheck 0 25 f10_24 = true := concatenate 0 24 1 c10_24_m_24 c10_24_2
private theorem h10_24 : StepInput 24 p s9_24 d10_24 t10_24 s10_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_24_m_25 (by omega) (by omega)
private def d11_24 : Vec := f5Fixture 11 24 11
private def t11_24 : Vec := f5Fixture 12 24 11
private def s11_24 : Vec := f5Fixture 10 24 11
private def f11_24 : Nat → Bool := streamI 24 p s10_24 d11_24 t11_24 s11_24 cols0
private theorem c11_24_0 : rangeCheck 0 12 f11_24 = true := by decide +kernel
private theorem c11_24_1 : rangeCheck 12 12 f11_24 = true := by decide +kernel
private theorem c11_24_2 : rangeCheck 24 1 f11_24 = true := by decide +kernel
private theorem c11_24_m_24 : rangeCheck 0 24 f11_24 = true := concatenate 0 12 12 c11_24_0 c11_24_1
private theorem c11_24_m_25 : rangeCheck 0 25 f11_24 = true := concatenate 0 24 1 c11_24_m_24 c11_24_2
private theorem h11_24 : StepInput 24 p s10_24 d11_24 t11_24 s11_24 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_24_m_25 (by omega) (by omega)
private def sums_24 : Vec := f5Fixture 13 24 0
private theorem rr_24_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_24 sums_24) = true := by decide +kernel
private theorem rr_24_1 : rangeCheck 24 1 (fun z => rootRowOK z a s11_24 sums_24) = true := by decide +kernel
private theorem rr_24_m_25 : rangeCheck 0 25 (fun z => rootRowOK z a s11_24 sums_24) = true := concatenate 0 24 1 rr_24_0 rr_24_1
private theorem root_24 : rootRaw 24 p a s11_24 = 4874967694291908954799583954699113932 := by
  rw [root_rows 24 p a s11_24 sums_24 (fun z hz => checked_range rr_24_m_25 (by omega) (by omega))]; decide +kernel
private theorem rm_24_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_24.getD z 0)) = true := by decide +kernel
private theorem rm_24_1 : rangeCheck 24 1 (fun z => rowMaxOK z (s5_24.getD z 0)) = true := by decide +kernel
private theorem rm_24_m_25 : rangeCheck 0 25 (fun z => rowMaxOK z (s5_24.getD z 0)) = true := concatenate 0 24 1 rm_24_0 rm_24_1
private theorem lo6val_24 : lower6Raw 24 p s5_24 = f5PredLo6 24 := by decide +kernel
private theorem state5_24 : f5State5 24 = matrix 24 s5_24 := by
  have ok := setup67.down (by decide : 24 ≤ 67)
  have hp : WeightsCorrect 24 (bins 16 24) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 24 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 24 s0_24 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_24_m_25 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 24 ≤ 113) _ _ p s0_24 d1_24 t1_24 s1_24 colsGL hp hkGL h1_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s1_24 d2_24 t2_24 s2_24 colsGL hp hkGL h2_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s2_24 d3_24 t3_24 s3_24 colsGL hp hkGL h3_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s3_24 d4_24 t4_24 s4_24 colsGL hp hkGL h4_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s4_24 d5_24 t5_24 s5_24 colsGL hp hkGL h5_24]
theorem lower6_24 (pick : Nat → Nat) (hpick : ∀ z ≤ 24, pick z ≤ z) :
    round (sum (24 + 1) fun z => read (bins 16 24) 24 z * read (f5State5 24) z (pick z)) ≤ f5PredLo6 24 := by
  have ok := setup67.down (by decide : 24 ≤ 67)
  rw [state5_24]
  exact (lower6_bound p s5_24 ok.weights (fun z hz => checked_range rm_24_m_25 (by omega) (by omega)) pick hpick).trans_eq lo6val_24
theorem replay_24 : f5Inside 24 = f5Predicted 24 := by
  have ok := setup67.down (by decide : 24 ≤ 67)
  have hp : WeightsCorrect 24 (bins 16 24) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 24 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 24 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 24 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_24]
  rw [mat_step (by decide : 24 ≤ 113) _ _ p s5_24 d6_24 t6_24 s6_24 colsG hp hkG h6_24]; simp only [iterate]
  rw [mat_step (by decide : 24 ≤ 113) _ _ p s6_24 d7_24 t7_24 s7_24 colsGL hp hkGL h7_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s7_24 d8_24 t8_24 s8_24 colsGL hp hkGL h8_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s8_24 d9_24 t9_24 s9_24 colsGL hp hkGL h9_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s9_24 d10_24 t10_24 s10_24 colsGL hp hkGL h10_24,
      mat_step (by decide : 24 ≤ 113) _ _ p s10_24 d11_24 t11_24 s11_24 cols0 hp hk0 h11_24]
  exact ((root_correct p a s11_24 ok.weights ok.initial).trans root_24).trans (by decide +kernel)
private def u0_24 : Vec := f5Fixture 14 24 0
private theorem ust_24_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_24.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_24_1 : rangeCheck 24 1 (fun z => fastStartOK z (u0_24.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_24_m_25 : rangeCheck 0 25 (fun z => fastStartOK z (u0_24.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 1 ust_24_0 ust_24_1
private def ud1_24 : Vec := f5Fixture 15 24 1
private def ut1_24 : Vec := f5Fixture 16 24 1
private def u1_24 : Vec := f5Fixture 14 24 1
private def uf1_24 : Nat → Bool := streamI 24 p u0_24 ud1_24 ut1_24 u1_24 colsGL
private theorem uc1_24_0 : rangeCheck 0 12 uf1_24 = true := by decide +kernel
private theorem uc1_24_1 : rangeCheck 12 12 uf1_24 = true := by decide +kernel
private theorem uc1_24_2 : rangeCheck 24 1 uf1_24 = true := by decide +kernel
private theorem uc1_24_m_24 : rangeCheck 0 24 uf1_24 = true := concatenate 0 12 12 uc1_24_0 uc1_24_1
private theorem uc1_24_m_25 : rangeCheck 0 25 uf1_24 = true := concatenate 0 24 1 uc1_24_m_24 uc1_24_2
private theorem uh1_24 : StepInput 24 p u0_24 ud1_24 ut1_24 u1_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_24_m_25 (by omega) (by omega)
private def ud2_24 : Vec := f5Fixture 15 24 2
private def ut2_24 : Vec := f5Fixture 16 24 2
private def u2_24 : Vec := f5Fixture 14 24 2
private def uf2_24 : Nat → Bool := streamI 24 p u1_24 ud2_24 ut2_24 u2_24 colsGL
private theorem uc2_24_0 : rangeCheck 0 12 uf2_24 = true := by decide +kernel
private theorem uc2_24_1 : rangeCheck 12 12 uf2_24 = true := by decide +kernel
private theorem uc2_24_2 : rangeCheck 24 1 uf2_24 = true := by decide +kernel
private theorem uc2_24_m_24 : rangeCheck 0 24 uf2_24 = true := concatenate 0 12 12 uc2_24_0 uc2_24_1
private theorem uc2_24_m_25 : rangeCheck 0 25 uf2_24 = true := concatenate 0 24 1 uc2_24_m_24 uc2_24_2
private theorem uh2_24 : StepInput 24 p u1_24 ud2_24 ut2_24 u2_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_24_m_25 (by omega) (by omega)
private def ud3_24 : Vec := f5Fixture 15 24 3
private def ut3_24 : Vec := f5Fixture 16 24 3
private def u3_24 : Vec := f5Fixture 14 24 3
private def uf3_24 : Nat → Bool := streamI 24 p u2_24 ud3_24 ut3_24 u3_24 colsGL
private theorem uc3_24_0 : rangeCheck 0 12 uf3_24 = true := by decide +kernel
private theorem uc3_24_1 : rangeCheck 12 12 uf3_24 = true := by decide +kernel
private theorem uc3_24_2 : rangeCheck 24 1 uf3_24 = true := by decide +kernel
private theorem uc3_24_m_24 : rangeCheck 0 24 uf3_24 = true := concatenate 0 12 12 uc3_24_0 uc3_24_1
private theorem uc3_24_m_25 : rangeCheck 0 25 uf3_24 = true := concatenate 0 24 1 uc3_24_m_24 uc3_24_2
private theorem uh3_24 : StepInput 24 p u2_24 ud3_24 ut3_24 u3_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_24_m_25 (by omega) (by omega)
private def ud4_24 : Vec := f5Fixture 15 24 4
private def ut4_24 : Vec := f5Fixture 16 24 4
private def u4_24 : Vec := f5Fixture 14 24 4
private def uf4_24 : Nat → Bool := streamI 24 p u3_24 ud4_24 ut4_24 u4_24 colsGL
private theorem uc4_24_0 : rangeCheck 0 12 uf4_24 = true := by decide +kernel
private theorem uc4_24_1 : rangeCheck 12 12 uf4_24 = true := by decide +kernel
private theorem uc4_24_2 : rangeCheck 24 1 uf4_24 = true := by decide +kernel
private theorem uc4_24_m_24 : rangeCheck 0 24 uf4_24 = true := concatenate 0 12 12 uc4_24_0 uc4_24_1
private theorem uc4_24_m_25 : rangeCheck 0 25 uf4_24 = true := concatenate 0 24 1 uc4_24_m_24 uc4_24_2
private theorem uh4_24 : StepInput 24 p u3_24 ud4_24 ut4_24 u4_24 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_24_m_25 (by omega) (by omega)
private def ud5_24 : Vec := f5Fixture 15 24 5
private def ut5_24 : Vec := f5Fixture 16 24 5
private def u5_24 : Vec := f5Fixture 14 24 5
private def uf5_24 : Nat → Bool := streamI 24 p u4_24 ud5_24 ut5_24 u5_24 cols0
private theorem uc5_24_0 : rangeCheck 0 12 uf5_24 = true := by decide +kernel
private theorem uc5_24_1 : rangeCheck 12 12 uf5_24 = true := by decide +kernel
private theorem uc5_24_2 : rangeCheck 24 1 uf5_24 = true := by decide +kernel
private theorem uc5_24_m_24 : rangeCheck 0 24 uf5_24 = true := concatenate 0 12 12 uc5_24_0 uc5_24_1
private theorem uc5_24_m_25 : rangeCheck 0 25 uf5_24 = true := concatenate 0 24 1 uc5_24_m_24 uc5_24_2
private theorem uh5_24 : StepInput 24 p u4_24 ud5_24 ut5_24 u5_24 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_24_m_25 (by omega) (by omega)
private def usums_24 : Vec := f5Fixture 17 24 0
private theorem urr_24_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_24 usums_24) = true := by decide +kernel
private theorem urr_24_1 : rangeCheck 24 1 (fun z => rootRowOK z a u5_24 usums_24) = true := by decide +kernel
private theorem urr_24_m_25 : rangeCheck 0 25 (fun z => rootRowOK z a u5_24 usums_24) = true := concatenate 0 24 1 urr_24_0 urr_24_1
private theorem uroot_24 : rootRaw 24 p a u5_24 = 6695248263490367477921405021046543933969599948467149 := by
  rw [root_rows 24 p a u5_24 usums_24 (fun z hz => checked_range urr_24_m_25 (by omega) (by omega))]; decide +kernel
theorem upper6_24 : f5InUpper6 24 = f5PredUp6 24 := by
  have ok := setup67.down (by decide : 24 ≤ 67)
  have hp : WeightsCorrect 24 (bins 16 24) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 24 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 24 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 24 u0_24 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_24_m_25 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 24 ≤ 113) _ _ p u0_24 ud1_24 ut1_24 u1_24 colsGL hp hkGL uh1_24,
      mat_step (by decide : 24 ≤ 113) _ _ p u1_24 ud2_24 ut2_24 u2_24 colsGL hp hkGL uh2_24,
      mat_step (by decide : 24 ≤ 113) _ _ p u2_24 ud3_24 ut3_24 u3_24 colsGL hp hkGL uh3_24,
      mat_step (by decide : 24 ≤ 113) _ _ p u3_24 ud4_24 ut4_24 u4_24 colsGL hp hkGL uh4_24,
      mat_step (by decide : 24 ≤ 113) _ _ p u4_24 ud5_24 ut5_24 u5_24 cols0 hp hk0 uh5_24]
  exact ((root_correct p a u5_24 ok.weights ok.initial).trans uroot_24).trans (by decide +kernel)
end Q24

section Q25
private def s0_25 : Vec := f5Fixture 10 25 0
private theorem st_25_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_25.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_25_1 : rangeCheck 24 2 (fun z => fastStartOK z (s0_25.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_25_m_26 : rangeCheck 0 26 (fun z => fastStartOK z (s0_25.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 2 st_25_0 st_25_1
private def d1_25 : Vec := f5Fixture 11 25 1
private def t1_25 : Vec := f5Fixture 12 25 1
private def s1_25 : Vec := f5Fixture 10 25 1
private def f1_25 : Nat → Bool := streamI 25 p s0_25 d1_25 t1_25 s1_25 colsGL
private theorem c1_25_0 : rangeCheck 0 12 f1_25 = true := by decide +kernel
private theorem c1_25_1 : rangeCheck 12 12 f1_25 = true := by decide +kernel
private theorem c1_25_2 : rangeCheck 24 2 f1_25 = true := by decide +kernel
private theorem c1_25_m_24 : rangeCheck 0 24 f1_25 = true := concatenate 0 12 12 c1_25_0 c1_25_1
private theorem c1_25_m_26 : rangeCheck 0 26 f1_25 = true := concatenate 0 24 2 c1_25_m_24 c1_25_2
private theorem h1_25 : StepInput 25 p s0_25 d1_25 t1_25 s1_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_25_m_26 (by omega) (by omega)
private def d2_25 : Vec := f5Fixture 11 25 2
private def t2_25 : Vec := f5Fixture 12 25 2
private def s2_25 : Vec := f5Fixture 10 25 2
private def f2_25 : Nat → Bool := streamI 25 p s1_25 d2_25 t2_25 s2_25 colsGL
private theorem c2_25_0 : rangeCheck 0 12 f2_25 = true := by decide +kernel
private theorem c2_25_1 : rangeCheck 12 12 f2_25 = true := by decide +kernel
private theorem c2_25_2 : rangeCheck 24 2 f2_25 = true := by decide +kernel
private theorem c2_25_m_24 : rangeCheck 0 24 f2_25 = true := concatenate 0 12 12 c2_25_0 c2_25_1
private theorem c2_25_m_26 : rangeCheck 0 26 f2_25 = true := concatenate 0 24 2 c2_25_m_24 c2_25_2
private theorem h2_25 : StepInput 25 p s1_25 d2_25 t2_25 s2_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_25_m_26 (by omega) (by omega)
private def d3_25 : Vec := f5Fixture 11 25 3
private def t3_25 : Vec := f5Fixture 12 25 3
private def s3_25 : Vec := f5Fixture 10 25 3
private def f3_25 : Nat → Bool := streamI 25 p s2_25 d3_25 t3_25 s3_25 colsGL
private theorem c3_25_0 : rangeCheck 0 12 f3_25 = true := by decide +kernel
private theorem c3_25_1 : rangeCheck 12 12 f3_25 = true := by decide +kernel
private theorem c3_25_2 : rangeCheck 24 2 f3_25 = true := by decide +kernel
private theorem c3_25_m_24 : rangeCheck 0 24 f3_25 = true := concatenate 0 12 12 c3_25_0 c3_25_1
private theorem c3_25_m_26 : rangeCheck 0 26 f3_25 = true := concatenate 0 24 2 c3_25_m_24 c3_25_2
private theorem h3_25 : StepInput 25 p s2_25 d3_25 t3_25 s3_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_25_m_26 (by omega) (by omega)
private def d4_25 : Vec := f5Fixture 11 25 4
private def t4_25 : Vec := f5Fixture 12 25 4
private def s4_25 : Vec := f5Fixture 10 25 4
private def f4_25 : Nat → Bool := streamI 25 p s3_25 d4_25 t4_25 s4_25 colsGL
private theorem c4_25_0 : rangeCheck 0 12 f4_25 = true := by decide +kernel
private theorem c4_25_1 : rangeCheck 12 12 f4_25 = true := by decide +kernel
private theorem c4_25_2 : rangeCheck 24 2 f4_25 = true := by decide +kernel
private theorem c4_25_m_24 : rangeCheck 0 24 f4_25 = true := concatenate 0 12 12 c4_25_0 c4_25_1
private theorem c4_25_m_26 : rangeCheck 0 26 f4_25 = true := concatenate 0 24 2 c4_25_m_24 c4_25_2
private theorem h4_25 : StepInput 25 p s3_25 d4_25 t4_25 s4_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_25_m_26 (by omega) (by omega)
private def d5_25 : Vec := f5Fixture 11 25 5
private def t5_25 : Vec := f5Fixture 12 25 5
private def s5_25 : Vec := f5Fixture 10 25 5
private def f5_25 : Nat → Bool := streamI 25 p s4_25 d5_25 t5_25 s5_25 colsGL
private theorem c5_25_0 : rangeCheck 0 12 f5_25 = true := by decide +kernel
private theorem c5_25_1 : rangeCheck 12 12 f5_25 = true := by decide +kernel
private theorem c5_25_2 : rangeCheck 24 2 f5_25 = true := by decide +kernel
private theorem c5_25_m_24 : rangeCheck 0 24 f5_25 = true := concatenate 0 12 12 c5_25_0 c5_25_1
private theorem c5_25_m_26 : rangeCheck 0 26 f5_25 = true := concatenate 0 24 2 c5_25_m_24 c5_25_2
private theorem h5_25 : StepInput 25 p s4_25 d5_25 t5_25 s5_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_25_m_26 (by omega) (by omega)
private def d6_25 : Vec := f5Fixture 11 25 6
private def t6_25 : Vec := f5Fixture 12 25 6
private def s6_25 : Vec := f5Fixture 10 25 6
private def f6_25 : Nat → Bool := streamI 25 p s5_25 d6_25 t6_25 s6_25 colsG
private theorem c6_25_0 : rangeCheck 0 12 f6_25 = true := by decide +kernel
private theorem c6_25_1 : rangeCheck 12 12 f6_25 = true := by decide +kernel
private theorem c6_25_2 : rangeCheck 24 2 f6_25 = true := by decide +kernel
private theorem c6_25_m_24 : rangeCheck 0 24 f6_25 = true := concatenate 0 12 12 c6_25_0 c6_25_1
private theorem c6_25_m_26 : rangeCheck 0 26 f6_25 = true := concatenate 0 24 2 c6_25_m_24 c6_25_2
private theorem h6_25 : StepInput 25 p s5_25 d6_25 t6_25 s6_25 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_25_m_26 (by omega) (by omega)
private def d7_25 : Vec := f5Fixture 11 25 7
private def t7_25 : Vec := f5Fixture 12 25 7
private def s7_25 : Vec := f5Fixture 10 25 7
private def f7_25 : Nat → Bool := streamI 25 p s6_25 d7_25 t7_25 s7_25 colsGL
private theorem c7_25_0 : rangeCheck 0 12 f7_25 = true := by decide +kernel
private theorem c7_25_1 : rangeCheck 12 12 f7_25 = true := by decide +kernel
private theorem c7_25_2 : rangeCheck 24 2 f7_25 = true := by decide +kernel
private theorem c7_25_m_24 : rangeCheck 0 24 f7_25 = true := concatenate 0 12 12 c7_25_0 c7_25_1
private theorem c7_25_m_26 : rangeCheck 0 26 f7_25 = true := concatenate 0 24 2 c7_25_m_24 c7_25_2
private theorem h7_25 : StepInput 25 p s6_25 d7_25 t7_25 s7_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_25_m_26 (by omega) (by omega)
private def d8_25 : Vec := f5Fixture 11 25 8
private def t8_25 : Vec := f5Fixture 12 25 8
private def s8_25 : Vec := f5Fixture 10 25 8
private def f8_25 : Nat → Bool := streamI 25 p s7_25 d8_25 t8_25 s8_25 colsGL
private theorem c8_25_0 : rangeCheck 0 12 f8_25 = true := by decide +kernel
private theorem c8_25_1 : rangeCheck 12 12 f8_25 = true := by decide +kernel
private theorem c8_25_2 : rangeCheck 24 2 f8_25 = true := by decide +kernel
private theorem c8_25_m_24 : rangeCheck 0 24 f8_25 = true := concatenate 0 12 12 c8_25_0 c8_25_1
private theorem c8_25_m_26 : rangeCheck 0 26 f8_25 = true := concatenate 0 24 2 c8_25_m_24 c8_25_2
private theorem h8_25 : StepInput 25 p s7_25 d8_25 t8_25 s8_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_25_m_26 (by omega) (by omega)
private def d9_25 : Vec := f5Fixture 11 25 9
private def t9_25 : Vec := f5Fixture 12 25 9
private def s9_25 : Vec := f5Fixture 10 25 9
private def f9_25 : Nat → Bool := streamI 25 p s8_25 d9_25 t9_25 s9_25 colsGL
private theorem c9_25_0 : rangeCheck 0 12 f9_25 = true := by decide +kernel
private theorem c9_25_1 : rangeCheck 12 12 f9_25 = true := by decide +kernel
private theorem c9_25_2 : rangeCheck 24 2 f9_25 = true := by decide +kernel
private theorem c9_25_m_24 : rangeCheck 0 24 f9_25 = true := concatenate 0 12 12 c9_25_0 c9_25_1
private theorem c9_25_m_26 : rangeCheck 0 26 f9_25 = true := concatenate 0 24 2 c9_25_m_24 c9_25_2
private theorem h9_25 : StepInput 25 p s8_25 d9_25 t9_25 s9_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_25_m_26 (by omega) (by omega)
private def d10_25 : Vec := f5Fixture 11 25 10
private def t10_25 : Vec := f5Fixture 12 25 10
private def s10_25 : Vec := f5Fixture 10 25 10
private def f10_25 : Nat → Bool := streamI 25 p s9_25 d10_25 t10_25 s10_25 colsGL
private theorem c10_25_0 : rangeCheck 0 12 f10_25 = true := by decide +kernel
private theorem c10_25_1 : rangeCheck 12 12 f10_25 = true := by decide +kernel
private theorem c10_25_2 : rangeCheck 24 2 f10_25 = true := by decide +kernel
private theorem c10_25_m_24 : rangeCheck 0 24 f10_25 = true := concatenate 0 12 12 c10_25_0 c10_25_1
private theorem c10_25_m_26 : rangeCheck 0 26 f10_25 = true := concatenate 0 24 2 c10_25_m_24 c10_25_2
private theorem h10_25 : StepInput 25 p s9_25 d10_25 t10_25 s10_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_25_m_26 (by omega) (by omega)
private def d11_25 : Vec := f5Fixture 11 25 11
private def t11_25 : Vec := f5Fixture 12 25 11
private def s11_25 : Vec := f5Fixture 10 25 11
private def f11_25 : Nat → Bool := streamI 25 p s10_25 d11_25 t11_25 s11_25 cols0
private theorem c11_25_0 : rangeCheck 0 12 f11_25 = true := by decide +kernel
private theorem c11_25_1 : rangeCheck 12 12 f11_25 = true := by decide +kernel
private theorem c11_25_2 : rangeCheck 24 2 f11_25 = true := by decide +kernel
private theorem c11_25_m_24 : rangeCheck 0 24 f11_25 = true := concatenate 0 12 12 c11_25_0 c11_25_1
private theorem c11_25_m_26 : rangeCheck 0 26 f11_25 = true := concatenate 0 24 2 c11_25_m_24 c11_25_2
private theorem h11_25 : StepInput 25 p s10_25 d11_25 t11_25 s11_25 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_25_m_26 (by omega) (by omega)
private def sums_25 : Vec := f5Fixture 13 25 0
private theorem rr_25_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_25 sums_25) = true := by decide +kernel
private theorem rr_25_1 : rangeCheck 24 2 (fun z => rootRowOK z a s11_25 sums_25) = true := by decide +kernel
private theorem rr_25_m_26 : rangeCheck 0 26 (fun z => rootRowOK z a s11_25 sums_25) = true := concatenate 0 24 2 rr_25_0 rr_25_1
private theorem root_25 : rootRaw 25 p a s11_25 = 8184323994006038947089826410063185769 := by
  rw [root_rows 25 p a s11_25 sums_25 (fun z hz => checked_range rr_25_m_26 (by omega) (by omega))]; decide +kernel
private theorem rm_25_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_25.getD z 0)) = true := by decide +kernel
private theorem rm_25_1 : rangeCheck 24 2 (fun z => rowMaxOK z (s5_25.getD z 0)) = true := by decide +kernel
private theorem rm_25_m_26 : rangeCheck 0 26 (fun z => rowMaxOK z (s5_25.getD z 0)) = true := concatenate 0 24 2 rm_25_0 rm_25_1
private theorem lo6val_25 : lower6Raw 25 p s5_25 = f5PredLo6 25 := by decide +kernel
private theorem state5_25 : f5State5 25 = matrix 25 s5_25 := by
  have ok := setup67.down (by decide : 25 ≤ 67)
  have hp : WeightsCorrect 25 (bins 16 25) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 25 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 25 s0_25 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_25_m_26 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 25 ≤ 113) _ _ p s0_25 d1_25 t1_25 s1_25 colsGL hp hkGL h1_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s1_25 d2_25 t2_25 s2_25 colsGL hp hkGL h2_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s2_25 d3_25 t3_25 s3_25 colsGL hp hkGL h3_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s3_25 d4_25 t4_25 s4_25 colsGL hp hkGL h4_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s4_25 d5_25 t5_25 s5_25 colsGL hp hkGL h5_25]
theorem lower6_25 (pick : Nat → Nat) (hpick : ∀ z ≤ 25, pick z ≤ z) :
    round (sum (25 + 1) fun z => read (bins 16 25) 25 z * read (f5State5 25) z (pick z)) ≤ f5PredLo6 25 := by
  have ok := setup67.down (by decide : 25 ≤ 67)
  rw [state5_25]
  exact (lower6_bound p s5_25 ok.weights (fun z hz => checked_range rm_25_m_26 (by omega) (by omega)) pick hpick).trans_eq lo6val_25
theorem replay_25 : f5Inside 25 = f5Predicted 25 := by
  have ok := setup67.down (by decide : 25 ≤ 67)
  have hp : WeightsCorrect 25 (bins 16 25) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 25 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 25 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 25 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_25]
  rw [mat_step (by decide : 25 ≤ 113) _ _ p s5_25 d6_25 t6_25 s6_25 colsG hp hkG h6_25]; simp only [iterate]
  rw [mat_step (by decide : 25 ≤ 113) _ _ p s6_25 d7_25 t7_25 s7_25 colsGL hp hkGL h7_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s7_25 d8_25 t8_25 s8_25 colsGL hp hkGL h8_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s8_25 d9_25 t9_25 s9_25 colsGL hp hkGL h9_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s9_25 d10_25 t10_25 s10_25 colsGL hp hkGL h10_25,
      mat_step (by decide : 25 ≤ 113) _ _ p s10_25 d11_25 t11_25 s11_25 cols0 hp hk0 h11_25]
  exact ((root_correct p a s11_25 ok.weights ok.initial).trans root_25).trans (by decide +kernel)
private def u0_25 : Vec := f5Fixture 14 25 0
private theorem ust_25_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_25.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_25_1 : rangeCheck 24 2 (fun z => fastStartOK z (u0_25.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_25_m_26 : rangeCheck 0 26 (fun z => fastStartOK z (u0_25.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 2 ust_25_0 ust_25_1
private def ud1_25 : Vec := f5Fixture 15 25 1
private def ut1_25 : Vec := f5Fixture 16 25 1
private def u1_25 : Vec := f5Fixture 14 25 1
private def uf1_25 : Nat → Bool := streamI 25 p u0_25 ud1_25 ut1_25 u1_25 colsGL
private theorem uc1_25_0 : rangeCheck 0 12 uf1_25 = true := by decide +kernel
private theorem uc1_25_1 : rangeCheck 12 12 uf1_25 = true := by decide +kernel
private theorem uc1_25_2 : rangeCheck 24 2 uf1_25 = true := by decide +kernel
private theorem uc1_25_m_24 : rangeCheck 0 24 uf1_25 = true := concatenate 0 12 12 uc1_25_0 uc1_25_1
private theorem uc1_25_m_26 : rangeCheck 0 26 uf1_25 = true := concatenate 0 24 2 uc1_25_m_24 uc1_25_2
private theorem uh1_25 : StepInput 25 p u0_25 ud1_25 ut1_25 u1_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_25_m_26 (by omega) (by omega)
private def ud2_25 : Vec := f5Fixture 15 25 2
private def ut2_25 : Vec := f5Fixture 16 25 2
private def u2_25 : Vec := f5Fixture 14 25 2
private def uf2_25 : Nat → Bool := streamI 25 p u1_25 ud2_25 ut2_25 u2_25 colsGL
private theorem uc2_25_0 : rangeCheck 0 12 uf2_25 = true := by decide +kernel
private theorem uc2_25_1 : rangeCheck 12 12 uf2_25 = true := by decide +kernel
private theorem uc2_25_2 : rangeCheck 24 2 uf2_25 = true := by decide +kernel
private theorem uc2_25_m_24 : rangeCheck 0 24 uf2_25 = true := concatenate 0 12 12 uc2_25_0 uc2_25_1
private theorem uc2_25_m_26 : rangeCheck 0 26 uf2_25 = true := concatenate 0 24 2 uc2_25_m_24 uc2_25_2
private theorem uh2_25 : StepInput 25 p u1_25 ud2_25 ut2_25 u2_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_25_m_26 (by omega) (by omega)
private def ud3_25 : Vec := f5Fixture 15 25 3
private def ut3_25 : Vec := f5Fixture 16 25 3
private def u3_25 : Vec := f5Fixture 14 25 3
private def uf3_25 : Nat → Bool := streamI 25 p u2_25 ud3_25 ut3_25 u3_25 colsGL
private theorem uc3_25_0 : rangeCheck 0 12 uf3_25 = true := by decide +kernel
private theorem uc3_25_1 : rangeCheck 12 12 uf3_25 = true := by decide +kernel
private theorem uc3_25_2 : rangeCheck 24 2 uf3_25 = true := by decide +kernel
private theorem uc3_25_m_24 : rangeCheck 0 24 uf3_25 = true := concatenate 0 12 12 uc3_25_0 uc3_25_1
private theorem uc3_25_m_26 : rangeCheck 0 26 uf3_25 = true := concatenate 0 24 2 uc3_25_m_24 uc3_25_2
private theorem uh3_25 : StepInput 25 p u2_25 ud3_25 ut3_25 u3_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_25_m_26 (by omega) (by omega)
private def ud4_25 : Vec := f5Fixture 15 25 4
private def ut4_25 : Vec := f5Fixture 16 25 4
private def u4_25 : Vec := f5Fixture 14 25 4
private def uf4_25 : Nat → Bool := streamI 25 p u3_25 ud4_25 ut4_25 u4_25 colsGL
private theorem uc4_25_0 : rangeCheck 0 12 uf4_25 = true := by decide +kernel
private theorem uc4_25_1 : rangeCheck 12 12 uf4_25 = true := by decide +kernel
private theorem uc4_25_2 : rangeCheck 24 2 uf4_25 = true := by decide +kernel
private theorem uc4_25_m_24 : rangeCheck 0 24 uf4_25 = true := concatenate 0 12 12 uc4_25_0 uc4_25_1
private theorem uc4_25_m_26 : rangeCheck 0 26 uf4_25 = true := concatenate 0 24 2 uc4_25_m_24 uc4_25_2
private theorem uh4_25 : StepInput 25 p u3_25 ud4_25 ut4_25 u4_25 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_25_m_26 (by omega) (by omega)
private def ud5_25 : Vec := f5Fixture 15 25 5
private def ut5_25 : Vec := f5Fixture 16 25 5
private def u5_25 : Vec := f5Fixture 14 25 5
private def uf5_25 : Nat → Bool := streamI 25 p u4_25 ud5_25 ut5_25 u5_25 cols0
private theorem uc5_25_0 : rangeCheck 0 12 uf5_25 = true := by decide +kernel
private theorem uc5_25_1 : rangeCheck 12 12 uf5_25 = true := by decide +kernel
private theorem uc5_25_2 : rangeCheck 24 2 uf5_25 = true := by decide +kernel
private theorem uc5_25_m_24 : rangeCheck 0 24 uf5_25 = true := concatenate 0 12 12 uc5_25_0 uc5_25_1
private theorem uc5_25_m_26 : rangeCheck 0 26 uf5_25 = true := concatenate 0 24 2 uc5_25_m_24 uc5_25_2
private theorem uh5_25 : StepInput 25 p u4_25 ud5_25 ut5_25 u5_25 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_25_m_26 (by omega) (by omega)
private def usums_25 : Vec := f5Fixture 17 25 0
private theorem urr_25_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_25 usums_25) = true := by decide +kernel
private theorem urr_25_1 : rangeCheck 24 2 (fun z => rootRowOK z a u5_25 usums_25) = true := by decide +kernel
private theorem urr_25_m_26 : rangeCheck 0 26 (fun z => rootRowOK z a u5_25 usums_25) = true := concatenate 0 24 2 urr_25_0 urr_25_1
private theorem uroot_25 : rootRaw 25 p a u5_25 = 8876646461240755964645450449282817584707888287580031 := by
  rw [root_rows 25 p a u5_25 usums_25 (fun z hz => checked_range urr_25_m_26 (by omega) (by omega))]; decide +kernel
theorem upper6_25 : f5InUpper6 25 = f5PredUp6 25 := by
  have ok := setup67.down (by decide : 25 ≤ 67)
  have hp : WeightsCorrect 25 (bins 16 25) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 25 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 25 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 25 u0_25 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_25_m_26 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 25 ≤ 113) _ _ p u0_25 ud1_25 ut1_25 u1_25 colsGL hp hkGL uh1_25,
      mat_step (by decide : 25 ≤ 113) _ _ p u1_25 ud2_25 ut2_25 u2_25 colsGL hp hkGL uh2_25,
      mat_step (by decide : 25 ≤ 113) _ _ p u2_25 ud3_25 ut3_25 u3_25 colsGL hp hkGL uh3_25,
      mat_step (by decide : 25 ≤ 113) _ _ p u3_25 ud4_25 ut4_25 u4_25 colsGL hp hkGL uh4_25,
      mat_step (by decide : 25 ≤ 113) _ _ p u4_25 ud5_25 ut5_25 u5_25 cols0 hp hk0 uh5_25]
  exact ((root_correct p a u5_25 ok.weights ok.initial).trans uroot_25).trans (by decide +kernel)
end Q25

section Q26
private def s0_26 : Vec := f5Fixture 10 26 0
private theorem st_26_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_26.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_26_1 : rangeCheck 24 3 (fun z => fastStartOK z (s0_26.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_26_m_27 : rangeCheck 0 27 (fun z => fastStartOK z (s0_26.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 3 st_26_0 st_26_1
private def d1_26 : Vec := f5Fixture 11 26 1
private def t1_26 : Vec := f5Fixture 12 26 1
private def s1_26 : Vec := f5Fixture 10 26 1
private def f1_26 : Nat → Bool := streamI 26 p s0_26 d1_26 t1_26 s1_26 colsGL
private theorem c1_26_0 : rangeCheck 0 12 f1_26 = true := by decide +kernel
private theorem c1_26_1 : rangeCheck 12 12 f1_26 = true := by decide +kernel
private theorem c1_26_2 : rangeCheck 24 3 f1_26 = true := by decide +kernel
private theorem c1_26_m_24 : rangeCheck 0 24 f1_26 = true := concatenate 0 12 12 c1_26_0 c1_26_1
private theorem c1_26_m_27 : rangeCheck 0 27 f1_26 = true := concatenate 0 24 3 c1_26_m_24 c1_26_2
private theorem h1_26 : StepInput 26 p s0_26 d1_26 t1_26 s1_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_26_m_27 (by omega) (by omega)
private def d2_26 : Vec := f5Fixture 11 26 2
private def t2_26 : Vec := f5Fixture 12 26 2
private def s2_26 : Vec := f5Fixture 10 26 2
private def f2_26 : Nat → Bool := streamI 26 p s1_26 d2_26 t2_26 s2_26 colsGL
private theorem c2_26_0 : rangeCheck 0 12 f2_26 = true := by decide +kernel
private theorem c2_26_1 : rangeCheck 12 12 f2_26 = true := by decide +kernel
private theorem c2_26_2 : rangeCheck 24 3 f2_26 = true := by decide +kernel
private theorem c2_26_m_24 : rangeCheck 0 24 f2_26 = true := concatenate 0 12 12 c2_26_0 c2_26_1
private theorem c2_26_m_27 : rangeCheck 0 27 f2_26 = true := concatenate 0 24 3 c2_26_m_24 c2_26_2
private theorem h2_26 : StepInput 26 p s1_26 d2_26 t2_26 s2_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_26_m_27 (by omega) (by omega)
private def d3_26 : Vec := f5Fixture 11 26 3
private def t3_26 : Vec := f5Fixture 12 26 3
private def s3_26 : Vec := f5Fixture 10 26 3
private def f3_26 : Nat → Bool := streamI 26 p s2_26 d3_26 t3_26 s3_26 colsGL
private theorem c3_26_0 : rangeCheck 0 12 f3_26 = true := by decide +kernel
private theorem c3_26_1 : rangeCheck 12 12 f3_26 = true := by decide +kernel
private theorem c3_26_2 : rangeCheck 24 3 f3_26 = true := by decide +kernel
private theorem c3_26_m_24 : rangeCheck 0 24 f3_26 = true := concatenate 0 12 12 c3_26_0 c3_26_1
private theorem c3_26_m_27 : rangeCheck 0 27 f3_26 = true := concatenate 0 24 3 c3_26_m_24 c3_26_2
private theorem h3_26 : StepInput 26 p s2_26 d3_26 t3_26 s3_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_26_m_27 (by omega) (by omega)
private def d4_26 : Vec := f5Fixture 11 26 4
private def t4_26 : Vec := f5Fixture 12 26 4
private def s4_26 : Vec := f5Fixture 10 26 4
private def f4_26 : Nat → Bool := streamI 26 p s3_26 d4_26 t4_26 s4_26 colsGL
private theorem c4_26_0 : rangeCheck 0 12 f4_26 = true := by decide +kernel
private theorem c4_26_1 : rangeCheck 12 12 f4_26 = true := by decide +kernel
private theorem c4_26_2 : rangeCheck 24 3 f4_26 = true := by decide +kernel
private theorem c4_26_m_24 : rangeCheck 0 24 f4_26 = true := concatenate 0 12 12 c4_26_0 c4_26_1
private theorem c4_26_m_27 : rangeCheck 0 27 f4_26 = true := concatenate 0 24 3 c4_26_m_24 c4_26_2
private theorem h4_26 : StepInput 26 p s3_26 d4_26 t4_26 s4_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_26_m_27 (by omega) (by omega)
private def d5_26 : Vec := f5Fixture 11 26 5
private def t5_26 : Vec := f5Fixture 12 26 5
private def s5_26 : Vec := f5Fixture 10 26 5
private def f5_26 : Nat → Bool := streamI 26 p s4_26 d5_26 t5_26 s5_26 colsGL
private theorem c5_26_0 : rangeCheck 0 12 f5_26 = true := by decide +kernel
private theorem c5_26_1 : rangeCheck 12 12 f5_26 = true := by decide +kernel
private theorem c5_26_2 : rangeCheck 24 3 f5_26 = true := by decide +kernel
private theorem c5_26_m_24 : rangeCheck 0 24 f5_26 = true := concatenate 0 12 12 c5_26_0 c5_26_1
private theorem c5_26_m_27 : rangeCheck 0 27 f5_26 = true := concatenate 0 24 3 c5_26_m_24 c5_26_2
private theorem h5_26 : StepInput 26 p s4_26 d5_26 t5_26 s5_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_26_m_27 (by omega) (by omega)
private def d6_26 : Vec := f5Fixture 11 26 6
private def t6_26 : Vec := f5Fixture 12 26 6
private def s6_26 : Vec := f5Fixture 10 26 6
private def f6_26 : Nat → Bool := streamI 26 p s5_26 d6_26 t6_26 s6_26 colsG
private theorem c6_26_0 : rangeCheck 0 12 f6_26 = true := by decide +kernel
private theorem c6_26_1 : rangeCheck 12 12 f6_26 = true := by decide +kernel
private theorem c6_26_2 : rangeCheck 24 3 f6_26 = true := by decide +kernel
private theorem c6_26_m_24 : rangeCheck 0 24 f6_26 = true := concatenate 0 12 12 c6_26_0 c6_26_1
private theorem c6_26_m_27 : rangeCheck 0 27 f6_26 = true := concatenate 0 24 3 c6_26_m_24 c6_26_2
private theorem h6_26 : StepInput 26 p s5_26 d6_26 t6_26 s6_26 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_26_m_27 (by omega) (by omega)
private def d7_26 : Vec := f5Fixture 11 26 7
private def t7_26 : Vec := f5Fixture 12 26 7
private def s7_26 : Vec := f5Fixture 10 26 7
private def f7_26 : Nat → Bool := streamI 26 p s6_26 d7_26 t7_26 s7_26 colsGL
private theorem c7_26_0 : rangeCheck 0 12 f7_26 = true := by decide +kernel
private theorem c7_26_1 : rangeCheck 12 12 f7_26 = true := by decide +kernel
private theorem c7_26_2 : rangeCheck 24 3 f7_26 = true := by decide +kernel
private theorem c7_26_m_24 : rangeCheck 0 24 f7_26 = true := concatenate 0 12 12 c7_26_0 c7_26_1
private theorem c7_26_m_27 : rangeCheck 0 27 f7_26 = true := concatenate 0 24 3 c7_26_m_24 c7_26_2
private theorem h7_26 : StepInput 26 p s6_26 d7_26 t7_26 s7_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_26_m_27 (by omega) (by omega)
private def d8_26 : Vec := f5Fixture 11 26 8
private def t8_26 : Vec := f5Fixture 12 26 8
private def s8_26 : Vec := f5Fixture 10 26 8
private def f8_26 : Nat → Bool := streamI 26 p s7_26 d8_26 t8_26 s8_26 colsGL
private theorem c8_26_0 : rangeCheck 0 12 f8_26 = true := by decide +kernel
private theorem c8_26_1 : rangeCheck 12 12 f8_26 = true := by decide +kernel
private theorem c8_26_2 : rangeCheck 24 3 f8_26 = true := by decide +kernel
private theorem c8_26_m_24 : rangeCheck 0 24 f8_26 = true := concatenate 0 12 12 c8_26_0 c8_26_1
private theorem c8_26_m_27 : rangeCheck 0 27 f8_26 = true := concatenate 0 24 3 c8_26_m_24 c8_26_2
private theorem h8_26 : StepInput 26 p s7_26 d8_26 t8_26 s8_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_26_m_27 (by omega) (by omega)
private def d9_26 : Vec := f5Fixture 11 26 9
private def t9_26 : Vec := f5Fixture 12 26 9
private def s9_26 : Vec := f5Fixture 10 26 9
private def f9_26 : Nat → Bool := streamI 26 p s8_26 d9_26 t9_26 s9_26 colsGL
private theorem c9_26_0 : rangeCheck 0 12 f9_26 = true := by decide +kernel
private theorem c9_26_1 : rangeCheck 12 12 f9_26 = true := by decide +kernel
private theorem c9_26_2 : rangeCheck 24 3 f9_26 = true := by decide +kernel
private theorem c9_26_m_24 : rangeCheck 0 24 f9_26 = true := concatenate 0 12 12 c9_26_0 c9_26_1
private theorem c9_26_m_27 : rangeCheck 0 27 f9_26 = true := concatenate 0 24 3 c9_26_m_24 c9_26_2
private theorem h9_26 : StepInput 26 p s8_26 d9_26 t9_26 s9_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_26_m_27 (by omega) (by omega)
private def d10_26 : Vec := f5Fixture 11 26 10
private def t10_26 : Vec := f5Fixture 12 26 10
private def s10_26 : Vec := f5Fixture 10 26 10
private def f10_26 : Nat → Bool := streamI 26 p s9_26 d10_26 t10_26 s10_26 colsGL
private theorem c10_26_0 : rangeCheck 0 12 f10_26 = true := by decide +kernel
private theorem c10_26_1 : rangeCheck 12 12 f10_26 = true := by decide +kernel
private theorem c10_26_2 : rangeCheck 24 3 f10_26 = true := by decide +kernel
private theorem c10_26_m_24 : rangeCheck 0 24 f10_26 = true := concatenate 0 12 12 c10_26_0 c10_26_1
private theorem c10_26_m_27 : rangeCheck 0 27 f10_26 = true := concatenate 0 24 3 c10_26_m_24 c10_26_2
private theorem h10_26 : StepInput 26 p s9_26 d10_26 t10_26 s10_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_26_m_27 (by omega) (by omega)
private def d11_26 : Vec := f5Fixture 11 26 11
private def t11_26 : Vec := f5Fixture 12 26 11
private def s11_26 : Vec := f5Fixture 10 26 11
private def f11_26 : Nat → Bool := streamI 26 p s10_26 d11_26 t11_26 s11_26 cols0
private theorem c11_26_0 : rangeCheck 0 12 f11_26 = true := by decide +kernel
private theorem c11_26_1 : rangeCheck 12 12 f11_26 = true := by decide +kernel
private theorem c11_26_2 : rangeCheck 24 3 f11_26 = true := by decide +kernel
private theorem c11_26_m_24 : rangeCheck 0 24 f11_26 = true := concatenate 0 12 12 c11_26_0 c11_26_1
private theorem c11_26_m_27 : rangeCheck 0 27 f11_26 = true := concatenate 0 24 3 c11_26_m_24 c11_26_2
private theorem h11_26 : StepInput 26 p s10_26 d11_26 t11_26 s11_26 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_26_m_27 (by omega) (by omega)
private def sums_26 : Vec := f5Fixture 13 26 0
private theorem rr_26_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_26 sums_26) = true := by decide +kernel
private theorem rr_26_1 : rangeCheck 24 3 (fun z => rootRowOK z a s11_26 sums_26) = true := by decide +kernel
private theorem rr_26_m_27 : rangeCheck 0 27 (fun z => rootRowOK z a s11_26 sums_26) = true := concatenate 0 24 3 rr_26_0 rr_26_1
private theorem root_26 : rootRaw 26 p a s11_26 = 13545062205346295088918537649428648913 := by
  rw [root_rows 26 p a s11_26 sums_26 (fun z hz => checked_range rr_26_m_27 (by omega) (by omega))]; decide +kernel
private theorem rm_26_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_26.getD z 0)) = true := by decide +kernel
private theorem rm_26_1 : rangeCheck 24 3 (fun z => rowMaxOK z (s5_26.getD z 0)) = true := by decide +kernel
private theorem rm_26_m_27 : rangeCheck 0 27 (fun z => rowMaxOK z (s5_26.getD z 0)) = true := concatenate 0 24 3 rm_26_0 rm_26_1
private theorem lo6val_26 : lower6Raw 26 p s5_26 = f5PredLo6 26 := by decide +kernel
private theorem state5_26 : f5State5 26 = matrix 26 s5_26 := by
  have ok := setup67.down (by decide : 26 ≤ 67)
  have hp : WeightsCorrect 26 (bins 16 26) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 26 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 26 s0_26 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_26_m_27 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 26 ≤ 113) _ _ p s0_26 d1_26 t1_26 s1_26 colsGL hp hkGL h1_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s1_26 d2_26 t2_26 s2_26 colsGL hp hkGL h2_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s2_26 d3_26 t3_26 s3_26 colsGL hp hkGL h3_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s3_26 d4_26 t4_26 s4_26 colsGL hp hkGL h4_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s4_26 d5_26 t5_26 s5_26 colsGL hp hkGL h5_26]
theorem lower6_26 (pick : Nat → Nat) (hpick : ∀ z ≤ 26, pick z ≤ z) :
    round (sum (26 + 1) fun z => read (bins 16 26) 26 z * read (f5State5 26) z (pick z)) ≤ f5PredLo6 26 := by
  have ok := setup67.down (by decide : 26 ≤ 67)
  rw [state5_26]
  exact (lower6_bound p s5_26 ok.weights (fun z hz => checked_range rm_26_m_27 (by omega) (by omega)) pick hpick).trans_eq lo6val_26
theorem replay_26 : f5Inside 26 = f5Predicted 26 := by
  have ok := setup67.down (by decide : 26 ≤ 67)
  have hp : WeightsCorrect 26 (bins 16 26) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 26 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 26 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 26 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_26]
  rw [mat_step (by decide : 26 ≤ 113) _ _ p s5_26 d6_26 t6_26 s6_26 colsG hp hkG h6_26]; simp only [iterate]
  rw [mat_step (by decide : 26 ≤ 113) _ _ p s6_26 d7_26 t7_26 s7_26 colsGL hp hkGL h7_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s7_26 d8_26 t8_26 s8_26 colsGL hp hkGL h8_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s8_26 d9_26 t9_26 s9_26 colsGL hp hkGL h9_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s9_26 d10_26 t10_26 s10_26 colsGL hp hkGL h10_26,
      mat_step (by decide : 26 ≤ 113) _ _ p s10_26 d11_26 t11_26 s11_26 cols0 hp hk0 h11_26]
  exact ((root_correct p a s11_26 ok.weights ok.initial).trans root_26).trans (by decide +kernel)
private def u0_26 : Vec := f5Fixture 14 26 0
private theorem ust_26_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_26.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_26_1 : rangeCheck 24 3 (fun z => fastStartOK z (u0_26.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_26_m_27 : rangeCheck 0 27 (fun z => fastStartOK z (u0_26.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 3 ust_26_0 ust_26_1
private def ud1_26 : Vec := f5Fixture 15 26 1
private def ut1_26 : Vec := f5Fixture 16 26 1
private def u1_26 : Vec := f5Fixture 14 26 1
private def uf1_26 : Nat → Bool := streamI 26 p u0_26 ud1_26 ut1_26 u1_26 colsGL
private theorem uc1_26_0 : rangeCheck 0 12 uf1_26 = true := by decide +kernel
private theorem uc1_26_1 : rangeCheck 12 12 uf1_26 = true := by decide +kernel
private theorem uc1_26_2 : rangeCheck 24 3 uf1_26 = true := by decide +kernel
private theorem uc1_26_m_24 : rangeCheck 0 24 uf1_26 = true := concatenate 0 12 12 uc1_26_0 uc1_26_1
private theorem uc1_26_m_27 : rangeCheck 0 27 uf1_26 = true := concatenate 0 24 3 uc1_26_m_24 uc1_26_2
private theorem uh1_26 : StepInput 26 p u0_26 ud1_26 ut1_26 u1_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_26_m_27 (by omega) (by omega)
private def ud2_26 : Vec := f5Fixture 15 26 2
private def ut2_26 : Vec := f5Fixture 16 26 2
private def u2_26 : Vec := f5Fixture 14 26 2
private def uf2_26 : Nat → Bool := streamI 26 p u1_26 ud2_26 ut2_26 u2_26 colsGL
private theorem uc2_26_0 : rangeCheck 0 12 uf2_26 = true := by decide +kernel
private theorem uc2_26_1 : rangeCheck 12 12 uf2_26 = true := by decide +kernel
private theorem uc2_26_2 : rangeCheck 24 3 uf2_26 = true := by decide +kernel
private theorem uc2_26_m_24 : rangeCheck 0 24 uf2_26 = true := concatenate 0 12 12 uc2_26_0 uc2_26_1
private theorem uc2_26_m_27 : rangeCheck 0 27 uf2_26 = true := concatenate 0 24 3 uc2_26_m_24 uc2_26_2
private theorem uh2_26 : StepInput 26 p u1_26 ud2_26 ut2_26 u2_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_26_m_27 (by omega) (by omega)
private def ud3_26 : Vec := f5Fixture 15 26 3
private def ut3_26 : Vec := f5Fixture 16 26 3
private def u3_26 : Vec := f5Fixture 14 26 3
private def uf3_26 : Nat → Bool := streamI 26 p u2_26 ud3_26 ut3_26 u3_26 colsGL
private theorem uc3_26_0 : rangeCheck 0 12 uf3_26 = true := by decide +kernel
private theorem uc3_26_1 : rangeCheck 12 12 uf3_26 = true := by decide +kernel
private theorem uc3_26_2 : rangeCheck 24 3 uf3_26 = true := by decide +kernel
private theorem uc3_26_m_24 : rangeCheck 0 24 uf3_26 = true := concatenate 0 12 12 uc3_26_0 uc3_26_1
private theorem uc3_26_m_27 : rangeCheck 0 27 uf3_26 = true := concatenate 0 24 3 uc3_26_m_24 uc3_26_2
private theorem uh3_26 : StepInput 26 p u2_26 ud3_26 ut3_26 u3_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_26_m_27 (by omega) (by omega)
private def ud4_26 : Vec := f5Fixture 15 26 4
private def ut4_26 : Vec := f5Fixture 16 26 4
private def u4_26 : Vec := f5Fixture 14 26 4
private def uf4_26 : Nat → Bool := streamI 26 p u3_26 ud4_26 ut4_26 u4_26 colsGL
private theorem uc4_26_0 : rangeCheck 0 12 uf4_26 = true := by decide +kernel
private theorem uc4_26_1 : rangeCheck 12 12 uf4_26 = true := by decide +kernel
private theorem uc4_26_2 : rangeCheck 24 3 uf4_26 = true := by decide +kernel
private theorem uc4_26_m_24 : rangeCheck 0 24 uf4_26 = true := concatenate 0 12 12 uc4_26_0 uc4_26_1
private theorem uc4_26_m_27 : rangeCheck 0 27 uf4_26 = true := concatenate 0 24 3 uc4_26_m_24 uc4_26_2
private theorem uh4_26 : StepInput 26 p u3_26 ud4_26 ut4_26 u4_26 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_26_m_27 (by omega) (by omega)
private def ud5_26 : Vec := f5Fixture 15 26 5
private def ut5_26 : Vec := f5Fixture 16 26 5
private def u5_26 : Vec := f5Fixture 14 26 5
private def uf5_26 : Nat → Bool := streamI 26 p u4_26 ud5_26 ut5_26 u5_26 cols0
private theorem uc5_26_0 : rangeCheck 0 12 uf5_26 = true := by decide +kernel
private theorem uc5_26_1 : rangeCheck 12 12 uf5_26 = true := by decide +kernel
private theorem uc5_26_2 : rangeCheck 24 3 uf5_26 = true := by decide +kernel
private theorem uc5_26_m_24 : rangeCheck 0 24 uf5_26 = true := concatenate 0 12 12 uc5_26_0 uc5_26_1
private theorem uc5_26_m_27 : rangeCheck 0 27 uf5_26 = true := concatenate 0 24 3 uc5_26_m_24 uc5_26_2
private theorem uh5_26 : StepInput 26 p u4_26 ud5_26 ut5_26 u5_26 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_26_m_27 (by omega) (by omega)
private def usums_26 : Vec := f5Fixture 17 26 0
private theorem urr_26_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_26 usums_26) = true := by decide +kernel
private theorem urr_26_1 : rangeCheck 24 3 (fun z => rootRowOK z a u5_26 usums_26) = true := by decide +kernel
private theorem urr_26_m_27 : rangeCheck 0 27 (fun z => rootRowOK z a u5_26 usums_26) = true := concatenate 0 24 3 urr_26_0 urr_26_1
private theorem uroot_26 : rootRaw 26 p a u5_26 = 11670588783289708808134495296273595356658698526678693 := by
  rw [root_rows 26 p a u5_26 usums_26 (fun z hz => checked_range urr_26_m_27 (by omega) (by omega))]; decide +kernel
theorem upper6_26 : f5InUpper6 26 = f5PredUp6 26 := by
  have ok := setup67.down (by decide : 26 ≤ 67)
  have hp : WeightsCorrect 26 (bins 16 26) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 26 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 26 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 26 u0_26 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_26_m_27 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 26 ≤ 113) _ _ p u0_26 ud1_26 ut1_26 u1_26 colsGL hp hkGL uh1_26,
      mat_step (by decide : 26 ≤ 113) _ _ p u1_26 ud2_26 ut2_26 u2_26 colsGL hp hkGL uh2_26,
      mat_step (by decide : 26 ≤ 113) _ _ p u2_26 ud3_26 ut3_26 u3_26 colsGL hp hkGL uh3_26,
      mat_step (by decide : 26 ≤ 113) _ _ p u3_26 ud4_26 ut4_26 u4_26 colsGL hp hkGL uh4_26,
      mat_step (by decide : 26 ≤ 113) _ _ p u4_26 ud5_26 ut5_26 u5_26 cols0 hp hk0 uh5_26]
  exact ((root_correct p a u5_26 ok.weights ok.initial).trans uroot_26).trans (by decide +kernel)
end Q26

section Q27
private def s0_27 : Vec := f5Fixture 10 27 0
private theorem st_27_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_27.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_27_1 : rangeCheck 24 4 (fun z => fastStartOK z (s0_27.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_27_m_28 : rangeCheck 0 28 (fun z => fastStartOK z (s0_27.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 4 st_27_0 st_27_1
private def d1_27 : Vec := f5Fixture 11 27 1
private def t1_27 : Vec := f5Fixture 12 27 1
private def s1_27 : Vec := f5Fixture 10 27 1
private def f1_27 : Nat → Bool := streamI 27 p s0_27 d1_27 t1_27 s1_27 colsGL
private theorem c1_27_0 : rangeCheck 0 12 f1_27 = true := by decide +kernel
private theorem c1_27_1 : rangeCheck 12 12 f1_27 = true := by decide +kernel
private theorem c1_27_2 : rangeCheck 24 4 f1_27 = true := by decide +kernel
private theorem c1_27_m_24 : rangeCheck 0 24 f1_27 = true := concatenate 0 12 12 c1_27_0 c1_27_1
private theorem c1_27_m_28 : rangeCheck 0 28 f1_27 = true := concatenate 0 24 4 c1_27_m_24 c1_27_2
private theorem h1_27 : StepInput 27 p s0_27 d1_27 t1_27 s1_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_27_m_28 (by omega) (by omega)
private def d2_27 : Vec := f5Fixture 11 27 2
private def t2_27 : Vec := f5Fixture 12 27 2
private def s2_27 : Vec := f5Fixture 10 27 2
private def f2_27 : Nat → Bool := streamI 27 p s1_27 d2_27 t2_27 s2_27 colsGL
private theorem c2_27_0 : rangeCheck 0 12 f2_27 = true := by decide +kernel
private theorem c2_27_1 : rangeCheck 12 12 f2_27 = true := by decide +kernel
private theorem c2_27_2 : rangeCheck 24 4 f2_27 = true := by decide +kernel
private theorem c2_27_m_24 : rangeCheck 0 24 f2_27 = true := concatenate 0 12 12 c2_27_0 c2_27_1
private theorem c2_27_m_28 : rangeCheck 0 28 f2_27 = true := concatenate 0 24 4 c2_27_m_24 c2_27_2
private theorem h2_27 : StepInput 27 p s1_27 d2_27 t2_27 s2_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_27_m_28 (by omega) (by omega)
private def d3_27 : Vec := f5Fixture 11 27 3
private def t3_27 : Vec := f5Fixture 12 27 3
private def s3_27 : Vec := f5Fixture 10 27 3
private def f3_27 : Nat → Bool := streamI 27 p s2_27 d3_27 t3_27 s3_27 colsGL
private theorem c3_27_0 : rangeCheck 0 12 f3_27 = true := by decide +kernel
private theorem c3_27_1 : rangeCheck 12 12 f3_27 = true := by decide +kernel
private theorem c3_27_2 : rangeCheck 24 4 f3_27 = true := by decide +kernel
private theorem c3_27_m_24 : rangeCheck 0 24 f3_27 = true := concatenate 0 12 12 c3_27_0 c3_27_1
private theorem c3_27_m_28 : rangeCheck 0 28 f3_27 = true := concatenate 0 24 4 c3_27_m_24 c3_27_2
private theorem h3_27 : StepInput 27 p s2_27 d3_27 t3_27 s3_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_27_m_28 (by omega) (by omega)
private def d4_27 : Vec := f5Fixture 11 27 4
private def t4_27 : Vec := f5Fixture 12 27 4
private def s4_27 : Vec := f5Fixture 10 27 4
private def f4_27 : Nat → Bool := streamI 27 p s3_27 d4_27 t4_27 s4_27 colsGL
private theorem c4_27_0 : rangeCheck 0 12 f4_27 = true := by decide +kernel
private theorem c4_27_1 : rangeCheck 12 12 f4_27 = true := by decide +kernel
private theorem c4_27_2 : rangeCheck 24 4 f4_27 = true := by decide +kernel
private theorem c4_27_m_24 : rangeCheck 0 24 f4_27 = true := concatenate 0 12 12 c4_27_0 c4_27_1
private theorem c4_27_m_28 : rangeCheck 0 28 f4_27 = true := concatenate 0 24 4 c4_27_m_24 c4_27_2
private theorem h4_27 : StepInput 27 p s3_27 d4_27 t4_27 s4_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_27_m_28 (by omega) (by omega)
private def d5_27 : Vec := f5Fixture 11 27 5
private def t5_27 : Vec := f5Fixture 12 27 5
private def s5_27 : Vec := f5Fixture 10 27 5
private def f5_27 : Nat → Bool := streamI 27 p s4_27 d5_27 t5_27 s5_27 colsGL
private theorem c5_27_0 : rangeCheck 0 12 f5_27 = true := by decide +kernel
private theorem c5_27_1 : rangeCheck 12 12 f5_27 = true := by decide +kernel
private theorem c5_27_2 : rangeCheck 24 4 f5_27 = true := by decide +kernel
private theorem c5_27_m_24 : rangeCheck 0 24 f5_27 = true := concatenate 0 12 12 c5_27_0 c5_27_1
private theorem c5_27_m_28 : rangeCheck 0 28 f5_27 = true := concatenate 0 24 4 c5_27_m_24 c5_27_2
private theorem h5_27 : StepInput 27 p s4_27 d5_27 t5_27 s5_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_27_m_28 (by omega) (by omega)
private def d6_27 : Vec := f5Fixture 11 27 6
private def t6_27 : Vec := f5Fixture 12 27 6
private def s6_27 : Vec := f5Fixture 10 27 6
private def f6_27 : Nat → Bool := streamI 27 p s5_27 d6_27 t6_27 s6_27 colsG
private theorem c6_27_0 : rangeCheck 0 12 f6_27 = true := by decide +kernel
private theorem c6_27_1 : rangeCheck 12 12 f6_27 = true := by decide +kernel
private theorem c6_27_2 : rangeCheck 24 4 f6_27 = true := by decide +kernel
private theorem c6_27_m_24 : rangeCheck 0 24 f6_27 = true := concatenate 0 12 12 c6_27_0 c6_27_1
private theorem c6_27_m_28 : rangeCheck 0 28 f6_27 = true := concatenate 0 24 4 c6_27_m_24 c6_27_2
private theorem h6_27 : StepInput 27 p s5_27 d6_27 t6_27 s6_27 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_27_m_28 (by omega) (by omega)
private def d7_27 : Vec := f5Fixture 11 27 7
private def t7_27 : Vec := f5Fixture 12 27 7
private def s7_27 : Vec := f5Fixture 10 27 7
private def f7_27 : Nat → Bool := streamI 27 p s6_27 d7_27 t7_27 s7_27 colsGL
private theorem c7_27_0 : rangeCheck 0 12 f7_27 = true := by decide +kernel
private theorem c7_27_1 : rangeCheck 12 12 f7_27 = true := by decide +kernel
private theorem c7_27_2 : rangeCheck 24 4 f7_27 = true := by decide +kernel
private theorem c7_27_m_24 : rangeCheck 0 24 f7_27 = true := concatenate 0 12 12 c7_27_0 c7_27_1
private theorem c7_27_m_28 : rangeCheck 0 28 f7_27 = true := concatenate 0 24 4 c7_27_m_24 c7_27_2
private theorem h7_27 : StepInput 27 p s6_27 d7_27 t7_27 s7_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_27_m_28 (by omega) (by omega)
private def d8_27 : Vec := f5Fixture 11 27 8
private def t8_27 : Vec := f5Fixture 12 27 8
private def s8_27 : Vec := f5Fixture 10 27 8
private def f8_27 : Nat → Bool := streamI 27 p s7_27 d8_27 t8_27 s8_27 colsGL
private theorem c8_27_0 : rangeCheck 0 12 f8_27 = true := by decide +kernel
private theorem c8_27_1 : rangeCheck 12 12 f8_27 = true := by decide +kernel
private theorem c8_27_2 : rangeCheck 24 4 f8_27 = true := by decide +kernel
private theorem c8_27_m_24 : rangeCheck 0 24 f8_27 = true := concatenate 0 12 12 c8_27_0 c8_27_1
private theorem c8_27_m_28 : rangeCheck 0 28 f8_27 = true := concatenate 0 24 4 c8_27_m_24 c8_27_2
private theorem h8_27 : StepInput 27 p s7_27 d8_27 t8_27 s8_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_27_m_28 (by omega) (by omega)
private def d9_27 : Vec := f5Fixture 11 27 9
private def t9_27 : Vec := f5Fixture 12 27 9
private def s9_27 : Vec := f5Fixture 10 27 9
private def f9_27 : Nat → Bool := streamI 27 p s8_27 d9_27 t9_27 s9_27 colsGL
private theorem c9_27_0 : rangeCheck 0 12 f9_27 = true := by decide +kernel
private theorem c9_27_1 : rangeCheck 12 12 f9_27 = true := by decide +kernel
private theorem c9_27_2 : rangeCheck 24 4 f9_27 = true := by decide +kernel
private theorem c9_27_m_24 : rangeCheck 0 24 f9_27 = true := concatenate 0 12 12 c9_27_0 c9_27_1
private theorem c9_27_m_28 : rangeCheck 0 28 f9_27 = true := concatenate 0 24 4 c9_27_m_24 c9_27_2
private theorem h9_27 : StepInput 27 p s8_27 d9_27 t9_27 s9_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_27_m_28 (by omega) (by omega)
private def d10_27 : Vec := f5Fixture 11 27 10
private def t10_27 : Vec := f5Fixture 12 27 10
private def s10_27 : Vec := f5Fixture 10 27 10
private def f10_27 : Nat → Bool := streamI 27 p s9_27 d10_27 t10_27 s10_27 colsGL
private theorem c10_27_0 : rangeCheck 0 12 f10_27 = true := by decide +kernel
private theorem c10_27_1 : rangeCheck 12 12 f10_27 = true := by decide +kernel
private theorem c10_27_2 : rangeCheck 24 4 f10_27 = true := by decide +kernel
private theorem c10_27_m_24 : rangeCheck 0 24 f10_27 = true := concatenate 0 12 12 c10_27_0 c10_27_1
private theorem c10_27_m_28 : rangeCheck 0 28 f10_27 = true := concatenate 0 24 4 c10_27_m_24 c10_27_2
private theorem h10_27 : StepInput 27 p s9_27 d10_27 t10_27 s10_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_27_m_28 (by omega) (by omega)
private def d11_27 : Vec := f5Fixture 11 27 11
private def t11_27 : Vec := f5Fixture 12 27 11
private def s11_27 : Vec := f5Fixture 10 27 11
private def f11_27 : Nat → Bool := streamI 27 p s10_27 d11_27 t11_27 s11_27 cols0
private theorem c11_27_0 : rangeCheck 0 12 f11_27 = true := by decide +kernel
private theorem c11_27_1 : rangeCheck 12 12 f11_27 = true := by decide +kernel
private theorem c11_27_2 : rangeCheck 24 4 f11_27 = true := by decide +kernel
private theorem c11_27_m_24 : rangeCheck 0 24 f11_27 = true := concatenate 0 12 12 c11_27_0 c11_27_1
private theorem c11_27_m_28 : rangeCheck 0 28 f11_27 = true := concatenate 0 24 4 c11_27_m_24 c11_27_2
private theorem h11_27 : StepInput 27 p s10_27 d11_27 t11_27 s11_27 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_27_m_28 (by omega) (by omega)
private def sums_27 : Vec := f5Fixture 13 27 0
private theorem rr_27_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_27 sums_27) = true := by decide +kernel
private theorem rr_27_1 : rangeCheck 24 4 (fun z => rootRowOK z a s11_27 sums_27) = true := by decide +kernel
private theorem rr_27_m_28 : rangeCheck 0 28 (fun z => rootRowOK z a s11_27 sums_27) = true := concatenate 0 24 4 rr_27_0 rr_27_1
private theorem root_27 : rootRaw 27 p a s11_27 = 22118738808114605806651279216326674748 := by
  rw [root_rows 27 p a s11_27 sums_27 (fun z hz => checked_range rr_27_m_28 (by omega) (by omega))]; decide +kernel
private theorem rm_27_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_27.getD z 0)) = true := by decide +kernel
private theorem rm_27_1 : rangeCheck 24 4 (fun z => rowMaxOK z (s5_27.getD z 0)) = true := by decide +kernel
private theorem rm_27_m_28 : rangeCheck 0 28 (fun z => rowMaxOK z (s5_27.getD z 0)) = true := concatenate 0 24 4 rm_27_0 rm_27_1
private theorem lo6val_27 : lower6Raw 27 p s5_27 = f5PredLo6 27 := by decide +kernel
private theorem state5_27 : f5State5 27 = matrix 27 s5_27 := by
  have ok := setup67.down (by decide : 27 ≤ 67)
  have hp : WeightsCorrect 27 (bins 16 27) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 27 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 27 s0_27 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_27_m_28 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 27 ≤ 113) _ _ p s0_27 d1_27 t1_27 s1_27 colsGL hp hkGL h1_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s1_27 d2_27 t2_27 s2_27 colsGL hp hkGL h2_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s2_27 d3_27 t3_27 s3_27 colsGL hp hkGL h3_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s3_27 d4_27 t4_27 s4_27 colsGL hp hkGL h4_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s4_27 d5_27 t5_27 s5_27 colsGL hp hkGL h5_27]
theorem lower6_27 (pick : Nat → Nat) (hpick : ∀ z ≤ 27, pick z ≤ z) :
    round (sum (27 + 1) fun z => read (bins 16 27) 27 z * read (f5State5 27) z (pick z)) ≤ f5PredLo6 27 := by
  have ok := setup67.down (by decide : 27 ≤ 67)
  rw [state5_27]
  exact (lower6_bound p s5_27 ok.weights (fun z hz => checked_range rm_27_m_28 (by omega) (by omega)) pick hpick).trans_eq lo6val_27
theorem replay_27 : f5Inside 27 = f5Predicted 27 := by
  have ok := setup67.down (by decide : 27 ≤ 67)
  have hp : WeightsCorrect 27 (bins 16 27) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 27 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 27 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 27 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_27]
  rw [mat_step (by decide : 27 ≤ 113) _ _ p s5_27 d6_27 t6_27 s6_27 colsG hp hkG h6_27]; simp only [iterate]
  rw [mat_step (by decide : 27 ≤ 113) _ _ p s6_27 d7_27 t7_27 s7_27 colsGL hp hkGL h7_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s7_27 d8_27 t8_27 s8_27 colsGL hp hkGL h8_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s8_27 d9_27 t9_27 s9_27 colsGL hp hkGL h9_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s9_27 d10_27 t10_27 s10_27 colsGL hp hkGL h10_27,
      mat_step (by decide : 27 ≤ 113) _ _ p s10_27 d11_27 t11_27 s11_27 cols0 hp hk0 h11_27]
  exact ((root_correct p a s11_27 ok.weights ok.initial).trans root_27).trans (by decide +kernel)
private def u0_27 : Vec := f5Fixture 14 27 0
private theorem ust_27_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_27.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_27_1 : rangeCheck 24 4 (fun z => fastStartOK z (u0_27.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_27_m_28 : rangeCheck 0 28 (fun z => fastStartOK z (u0_27.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 4 ust_27_0 ust_27_1
private def ud1_27 : Vec := f5Fixture 15 27 1
private def ut1_27 : Vec := f5Fixture 16 27 1
private def u1_27 : Vec := f5Fixture 14 27 1
private def uf1_27 : Nat → Bool := streamI 27 p u0_27 ud1_27 ut1_27 u1_27 colsGL
private theorem uc1_27_0 : rangeCheck 0 12 uf1_27 = true := by decide +kernel
private theorem uc1_27_1 : rangeCheck 12 12 uf1_27 = true := by decide +kernel
private theorem uc1_27_2 : rangeCheck 24 4 uf1_27 = true := by decide +kernel
private theorem uc1_27_m_24 : rangeCheck 0 24 uf1_27 = true := concatenate 0 12 12 uc1_27_0 uc1_27_1
private theorem uc1_27_m_28 : rangeCheck 0 28 uf1_27 = true := concatenate 0 24 4 uc1_27_m_24 uc1_27_2
private theorem uh1_27 : StepInput 27 p u0_27 ud1_27 ut1_27 u1_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_27_m_28 (by omega) (by omega)
private def ud2_27 : Vec := f5Fixture 15 27 2
private def ut2_27 : Vec := f5Fixture 16 27 2
private def u2_27 : Vec := f5Fixture 14 27 2
private def uf2_27 : Nat → Bool := streamI 27 p u1_27 ud2_27 ut2_27 u2_27 colsGL
private theorem uc2_27_0 : rangeCheck 0 12 uf2_27 = true := by decide +kernel
private theorem uc2_27_1 : rangeCheck 12 12 uf2_27 = true := by decide +kernel
private theorem uc2_27_2 : rangeCheck 24 4 uf2_27 = true := by decide +kernel
private theorem uc2_27_m_24 : rangeCheck 0 24 uf2_27 = true := concatenate 0 12 12 uc2_27_0 uc2_27_1
private theorem uc2_27_m_28 : rangeCheck 0 28 uf2_27 = true := concatenate 0 24 4 uc2_27_m_24 uc2_27_2
private theorem uh2_27 : StepInput 27 p u1_27 ud2_27 ut2_27 u2_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_27_m_28 (by omega) (by omega)
private def ud3_27 : Vec := f5Fixture 15 27 3
private def ut3_27 : Vec := f5Fixture 16 27 3
private def u3_27 : Vec := f5Fixture 14 27 3
private def uf3_27 : Nat → Bool := streamI 27 p u2_27 ud3_27 ut3_27 u3_27 colsGL
private theorem uc3_27_0 : rangeCheck 0 12 uf3_27 = true := by decide +kernel
private theorem uc3_27_1 : rangeCheck 12 12 uf3_27 = true := by decide +kernel
private theorem uc3_27_2 : rangeCheck 24 4 uf3_27 = true := by decide +kernel
private theorem uc3_27_m_24 : rangeCheck 0 24 uf3_27 = true := concatenate 0 12 12 uc3_27_0 uc3_27_1
private theorem uc3_27_m_28 : rangeCheck 0 28 uf3_27 = true := concatenate 0 24 4 uc3_27_m_24 uc3_27_2
private theorem uh3_27 : StepInput 27 p u2_27 ud3_27 ut3_27 u3_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_27_m_28 (by omega) (by omega)
private def ud4_27 : Vec := f5Fixture 15 27 4
private def ut4_27 : Vec := f5Fixture 16 27 4
private def u4_27 : Vec := f5Fixture 14 27 4
private def uf4_27 : Nat → Bool := streamI 27 p u3_27 ud4_27 ut4_27 u4_27 colsGL
private theorem uc4_27_0 : rangeCheck 0 12 uf4_27 = true := by decide +kernel
private theorem uc4_27_1 : rangeCheck 12 12 uf4_27 = true := by decide +kernel
private theorem uc4_27_2 : rangeCheck 24 4 uf4_27 = true := by decide +kernel
private theorem uc4_27_m_24 : rangeCheck 0 24 uf4_27 = true := concatenate 0 12 12 uc4_27_0 uc4_27_1
private theorem uc4_27_m_28 : rangeCheck 0 28 uf4_27 = true := concatenate 0 24 4 uc4_27_m_24 uc4_27_2
private theorem uh4_27 : StepInput 27 p u3_27 ud4_27 ut4_27 u4_27 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_27_m_28 (by omega) (by omega)
private def ud5_27 : Vec := f5Fixture 15 27 5
private def ut5_27 : Vec := f5Fixture 16 27 5
private def u5_27 : Vec := f5Fixture 14 27 5
private def uf5_27 : Nat → Bool := streamI 27 p u4_27 ud5_27 ut5_27 u5_27 cols0
private theorem uc5_27_0 : rangeCheck 0 12 uf5_27 = true := by decide +kernel
private theorem uc5_27_1 : rangeCheck 12 12 uf5_27 = true := by decide +kernel
private theorem uc5_27_2 : rangeCheck 24 4 uf5_27 = true := by decide +kernel
private theorem uc5_27_m_24 : rangeCheck 0 24 uf5_27 = true := concatenate 0 12 12 uc5_27_0 uc5_27_1
private theorem uc5_27_m_28 : rangeCheck 0 28 uf5_27 = true := concatenate 0 24 4 uc5_27_m_24 uc5_27_2
private theorem uh5_27 : StepInput 27 p u4_27 ud5_27 ut5_27 u5_27 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_27_m_28 (by omega) (by omega)
private def usums_27 : Vec := f5Fixture 17 27 0
private theorem urr_27_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_27 usums_27) = true := by decide +kernel
private theorem urr_27_1 : rangeCheck 24 4 (fun z => rootRowOK z a u5_27 usums_27) = true := by decide +kernel
private theorem urr_27_m_28 : rangeCheck 0 28 (fun z => rootRowOK z a u5_27 usums_27) = true := concatenate 0 24 4 urr_27_0 urr_27_1
private theorem uroot_27 : rootRaw 27 p a u5_27 = 15224352707795445136605619779410373244033518525711452 := by
  rw [root_rows 27 p a u5_27 usums_27 (fun z hz => checked_range urr_27_m_28 (by omega) (by omega))]; decide +kernel
theorem upper6_27 : f5InUpper6 27 = f5PredUp6 27 := by
  have ok := setup67.down (by decide : 27 ≤ 67)
  have hp : WeightsCorrect 27 (bins 16 27) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 27 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 27 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 27 u0_27 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_27_m_28 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 27 ≤ 113) _ _ p u0_27 ud1_27 ut1_27 u1_27 colsGL hp hkGL uh1_27,
      mat_step (by decide : 27 ≤ 113) _ _ p u1_27 ud2_27 ut2_27 u2_27 colsGL hp hkGL uh2_27,
      mat_step (by decide : 27 ≤ 113) _ _ p u2_27 ud3_27 ut3_27 u3_27 colsGL hp hkGL uh3_27,
      mat_step (by decide : 27 ≤ 113) _ _ p u3_27 ud4_27 ut4_27 u4_27 colsGL hp hkGL uh4_27,
      mat_step (by decide : 27 ≤ 113) _ _ p u4_27 ud5_27 ut5_27 u5_27 cols0 hp hk0 uh5_27]
  exact ((root_correct p a u5_27 ok.weights ok.initial).trans uroot_27).trans (by decide +kernel)
end Q27

section Q28
private def s0_28 : Vec := f5Fixture 10 28 0
private theorem st_28_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_28.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_28_1 : rangeCheck 24 5 (fun z => fastStartOK z (s0_28.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_28_m_29 : rangeCheck 0 29 (fun z => fastStartOK z (s0_28.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 5 st_28_0 st_28_1
private def d1_28 : Vec := f5Fixture 11 28 1
private def t1_28 : Vec := f5Fixture 12 28 1
private def s1_28 : Vec := f5Fixture 10 28 1
private def f1_28 : Nat → Bool := streamI 28 p s0_28 d1_28 t1_28 s1_28 colsGL
private theorem c1_28_0 : rangeCheck 0 12 f1_28 = true := by decide +kernel
private theorem c1_28_1 : rangeCheck 12 12 f1_28 = true := by decide +kernel
private theorem c1_28_2 : rangeCheck 24 5 f1_28 = true := by decide +kernel
private theorem c1_28_m_24 : rangeCheck 0 24 f1_28 = true := concatenate 0 12 12 c1_28_0 c1_28_1
private theorem c1_28_m_29 : rangeCheck 0 29 f1_28 = true := concatenate 0 24 5 c1_28_m_24 c1_28_2
private theorem h1_28 : StepInput 28 p s0_28 d1_28 t1_28 s1_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_28_m_29 (by omega) (by omega)
private def d2_28 : Vec := f5Fixture 11 28 2
private def t2_28 : Vec := f5Fixture 12 28 2
private def s2_28 : Vec := f5Fixture 10 28 2
private def f2_28 : Nat → Bool := streamI 28 p s1_28 d2_28 t2_28 s2_28 colsGL
private theorem c2_28_0 : rangeCheck 0 12 f2_28 = true := by decide +kernel
private theorem c2_28_1 : rangeCheck 12 12 f2_28 = true := by decide +kernel
private theorem c2_28_2 : rangeCheck 24 5 f2_28 = true := by decide +kernel
private theorem c2_28_m_24 : rangeCheck 0 24 f2_28 = true := concatenate 0 12 12 c2_28_0 c2_28_1
private theorem c2_28_m_29 : rangeCheck 0 29 f2_28 = true := concatenate 0 24 5 c2_28_m_24 c2_28_2
private theorem h2_28 : StepInput 28 p s1_28 d2_28 t2_28 s2_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_28_m_29 (by omega) (by omega)
private def d3_28 : Vec := f5Fixture 11 28 3
private def t3_28 : Vec := f5Fixture 12 28 3
private def s3_28 : Vec := f5Fixture 10 28 3
private def f3_28 : Nat → Bool := streamI 28 p s2_28 d3_28 t3_28 s3_28 colsGL
private theorem c3_28_0 : rangeCheck 0 12 f3_28 = true := by decide +kernel
private theorem c3_28_1 : rangeCheck 12 12 f3_28 = true := by decide +kernel
private theorem c3_28_2 : rangeCheck 24 5 f3_28 = true := by decide +kernel
private theorem c3_28_m_24 : rangeCheck 0 24 f3_28 = true := concatenate 0 12 12 c3_28_0 c3_28_1
private theorem c3_28_m_29 : rangeCheck 0 29 f3_28 = true := concatenate 0 24 5 c3_28_m_24 c3_28_2
private theorem h3_28 : StepInput 28 p s2_28 d3_28 t3_28 s3_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_28_m_29 (by omega) (by omega)
private def d4_28 : Vec := f5Fixture 11 28 4
private def t4_28 : Vec := f5Fixture 12 28 4
private def s4_28 : Vec := f5Fixture 10 28 4
private def f4_28 : Nat → Bool := streamI 28 p s3_28 d4_28 t4_28 s4_28 colsGL
private theorem c4_28_0 : rangeCheck 0 12 f4_28 = true := by decide +kernel
private theorem c4_28_1 : rangeCheck 12 12 f4_28 = true := by decide +kernel
private theorem c4_28_2 : rangeCheck 24 5 f4_28 = true := by decide +kernel
private theorem c4_28_m_24 : rangeCheck 0 24 f4_28 = true := concatenate 0 12 12 c4_28_0 c4_28_1
private theorem c4_28_m_29 : rangeCheck 0 29 f4_28 = true := concatenate 0 24 5 c4_28_m_24 c4_28_2
private theorem h4_28 : StepInput 28 p s3_28 d4_28 t4_28 s4_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_28_m_29 (by omega) (by omega)
private def d5_28 : Vec := f5Fixture 11 28 5
private def t5_28 : Vec := f5Fixture 12 28 5
private def s5_28 : Vec := f5Fixture 10 28 5
private def f5_28 : Nat → Bool := streamI 28 p s4_28 d5_28 t5_28 s5_28 colsGL
private theorem c5_28_0 : rangeCheck 0 12 f5_28 = true := by decide +kernel
private theorem c5_28_1 : rangeCheck 12 12 f5_28 = true := by decide +kernel
private theorem c5_28_2 : rangeCheck 24 5 f5_28 = true := by decide +kernel
private theorem c5_28_m_24 : rangeCheck 0 24 f5_28 = true := concatenate 0 12 12 c5_28_0 c5_28_1
private theorem c5_28_m_29 : rangeCheck 0 29 f5_28 = true := concatenate 0 24 5 c5_28_m_24 c5_28_2
private theorem h5_28 : StepInput 28 p s4_28 d5_28 t5_28 s5_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_28_m_29 (by omega) (by omega)
private def d6_28 : Vec := f5Fixture 11 28 6
private def t6_28 : Vec := f5Fixture 12 28 6
private def s6_28 : Vec := f5Fixture 10 28 6
private def f6_28 : Nat → Bool := streamI 28 p s5_28 d6_28 t6_28 s6_28 colsG
private theorem c6_28_0 : rangeCheck 0 12 f6_28 = true := by decide +kernel
private theorem c6_28_1 : rangeCheck 12 12 f6_28 = true := by decide +kernel
private theorem c6_28_2 : rangeCheck 24 5 f6_28 = true := by decide +kernel
private theorem c6_28_m_24 : rangeCheck 0 24 f6_28 = true := concatenate 0 12 12 c6_28_0 c6_28_1
private theorem c6_28_m_29 : rangeCheck 0 29 f6_28 = true := concatenate 0 24 5 c6_28_m_24 c6_28_2
private theorem h6_28 : StepInput 28 p s5_28 d6_28 t6_28 s6_28 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_28_m_29 (by omega) (by omega)
private def d7_28 : Vec := f5Fixture 11 28 7
private def t7_28 : Vec := f5Fixture 12 28 7
private def s7_28 : Vec := f5Fixture 10 28 7
private def f7_28 : Nat → Bool := streamI 28 p s6_28 d7_28 t7_28 s7_28 colsGL
private theorem c7_28_0 : rangeCheck 0 12 f7_28 = true := by decide +kernel
private theorem c7_28_1 : rangeCheck 12 12 f7_28 = true := by decide +kernel
private theorem c7_28_2 : rangeCheck 24 5 f7_28 = true := by decide +kernel
private theorem c7_28_m_24 : rangeCheck 0 24 f7_28 = true := concatenate 0 12 12 c7_28_0 c7_28_1
private theorem c7_28_m_29 : rangeCheck 0 29 f7_28 = true := concatenate 0 24 5 c7_28_m_24 c7_28_2
private theorem h7_28 : StepInput 28 p s6_28 d7_28 t7_28 s7_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_28_m_29 (by omega) (by omega)
private def d8_28 : Vec := f5Fixture 11 28 8
private def t8_28 : Vec := f5Fixture 12 28 8
private def s8_28 : Vec := f5Fixture 10 28 8
private def f8_28 : Nat → Bool := streamI 28 p s7_28 d8_28 t8_28 s8_28 colsGL
private theorem c8_28_0 : rangeCheck 0 12 f8_28 = true := by decide +kernel
private theorem c8_28_1 : rangeCheck 12 12 f8_28 = true := by decide +kernel
private theorem c8_28_2 : rangeCheck 24 5 f8_28 = true := by decide +kernel
private theorem c8_28_m_24 : rangeCheck 0 24 f8_28 = true := concatenate 0 12 12 c8_28_0 c8_28_1
private theorem c8_28_m_29 : rangeCheck 0 29 f8_28 = true := concatenate 0 24 5 c8_28_m_24 c8_28_2
private theorem h8_28 : StepInput 28 p s7_28 d8_28 t8_28 s8_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_28_m_29 (by omega) (by omega)
private def d9_28 : Vec := f5Fixture 11 28 9
private def t9_28 : Vec := f5Fixture 12 28 9
private def s9_28 : Vec := f5Fixture 10 28 9
private def f9_28 : Nat → Bool := streamI 28 p s8_28 d9_28 t9_28 s9_28 colsGL
private theorem c9_28_0 : rangeCheck 0 12 f9_28 = true := by decide +kernel
private theorem c9_28_1 : rangeCheck 12 12 f9_28 = true := by decide +kernel
private theorem c9_28_2 : rangeCheck 24 5 f9_28 = true := by decide +kernel
private theorem c9_28_m_24 : rangeCheck 0 24 f9_28 = true := concatenate 0 12 12 c9_28_0 c9_28_1
private theorem c9_28_m_29 : rangeCheck 0 29 f9_28 = true := concatenate 0 24 5 c9_28_m_24 c9_28_2
private theorem h9_28 : StepInput 28 p s8_28 d9_28 t9_28 s9_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_28_m_29 (by omega) (by omega)
private def d10_28 : Vec := f5Fixture 11 28 10
private def t10_28 : Vec := f5Fixture 12 28 10
private def s10_28 : Vec := f5Fixture 10 28 10
private def f10_28 : Nat → Bool := streamI 28 p s9_28 d10_28 t10_28 s10_28 colsGL
private theorem c10_28_0 : rangeCheck 0 12 f10_28 = true := by decide +kernel
private theorem c10_28_1 : rangeCheck 12 12 f10_28 = true := by decide +kernel
private theorem c10_28_2 : rangeCheck 24 5 f10_28 = true := by decide +kernel
private theorem c10_28_m_24 : rangeCheck 0 24 f10_28 = true := concatenate 0 12 12 c10_28_0 c10_28_1
private theorem c10_28_m_29 : rangeCheck 0 29 f10_28 = true := concatenate 0 24 5 c10_28_m_24 c10_28_2
private theorem h10_28 : StepInput 28 p s9_28 d10_28 t10_28 s10_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_28_m_29 (by omega) (by omega)
private def d11_28 : Vec := f5Fixture 11 28 11
private def t11_28 : Vec := f5Fixture 12 28 11
private def s11_28 : Vec := f5Fixture 10 28 11
private def f11_28 : Nat → Bool := streamI 28 p s10_28 d11_28 t11_28 s11_28 cols0
private theorem c11_28_0 : rangeCheck 0 12 f11_28 = true := by decide +kernel
private theorem c11_28_1 : rangeCheck 12 12 f11_28 = true := by decide +kernel
private theorem c11_28_2 : rangeCheck 24 5 f11_28 = true := by decide +kernel
private theorem c11_28_m_24 : rangeCheck 0 24 f11_28 = true := concatenate 0 12 12 c11_28_0 c11_28_1
private theorem c11_28_m_29 : rangeCheck 0 29 f11_28 = true := concatenate 0 24 5 c11_28_m_24 c11_28_2
private theorem h11_28 : StepInput 28 p s10_28 d11_28 t11_28 s11_28 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_28_m_29 (by omega) (by omega)
private def sums_28 : Vec := f5Fixture 13 28 0
private theorem rr_28_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_28 sums_28) = true := by decide +kernel
private theorem rr_28_1 : rangeCheck 24 5 (fun z => rootRowOK z a s11_28 sums_28) = true := by decide +kernel
private theorem rr_28_m_29 : rangeCheck 0 29 (fun z => rootRowOK z a s11_28 sums_28) = true := concatenate 0 24 5 rr_28_0 rr_28_1
private theorem root_28 : rootRaw 28 p a s11_28 = 35667856937935090515366842321832332405 := by
  rw [root_rows 28 p a s11_28 sums_28 (fun z hz => checked_range rr_28_m_29 (by omega) (by omega))]; decide +kernel
private theorem rm_28_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_28.getD z 0)) = true := by decide +kernel
private theorem rm_28_1 : rangeCheck 24 5 (fun z => rowMaxOK z (s5_28.getD z 0)) = true := by decide +kernel
private theorem rm_28_m_29 : rangeCheck 0 29 (fun z => rowMaxOK z (s5_28.getD z 0)) = true := concatenate 0 24 5 rm_28_0 rm_28_1
private theorem lo6val_28 : lower6Raw 28 p s5_28 = f5PredLo6 28 := by decide +kernel
private theorem state5_28 : f5State5 28 = matrix 28 s5_28 := by
  have ok := setup67.down (by decide : 28 ≤ 67)
  have hp : WeightsCorrect 28 (bins 16 28) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 28 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 28 s0_28 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_28_m_29 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 28 ≤ 113) _ _ p s0_28 d1_28 t1_28 s1_28 colsGL hp hkGL h1_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s1_28 d2_28 t2_28 s2_28 colsGL hp hkGL h2_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s2_28 d3_28 t3_28 s3_28 colsGL hp hkGL h3_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s3_28 d4_28 t4_28 s4_28 colsGL hp hkGL h4_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s4_28 d5_28 t5_28 s5_28 colsGL hp hkGL h5_28]
theorem lower6_28 (pick : Nat → Nat) (hpick : ∀ z ≤ 28, pick z ≤ z) :
    round (sum (28 + 1) fun z => read (bins 16 28) 28 z * read (f5State5 28) z (pick z)) ≤ f5PredLo6 28 := by
  have ok := setup67.down (by decide : 28 ≤ 67)
  rw [state5_28]
  exact (lower6_bound p s5_28 ok.weights (fun z hz => checked_range rm_28_m_29 (by omega) (by omega)) pick hpick).trans_eq lo6val_28
theorem replay_28 : f5Inside 28 = f5Predicted 28 := by
  have ok := setup67.down (by decide : 28 ≤ 67)
  have hp : WeightsCorrect 28 (bins 16 28) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 28 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 28 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 28 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_28]
  rw [mat_step (by decide : 28 ≤ 113) _ _ p s5_28 d6_28 t6_28 s6_28 colsG hp hkG h6_28]; simp only [iterate]
  rw [mat_step (by decide : 28 ≤ 113) _ _ p s6_28 d7_28 t7_28 s7_28 colsGL hp hkGL h7_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s7_28 d8_28 t8_28 s8_28 colsGL hp hkGL h8_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s8_28 d9_28 t9_28 s9_28 colsGL hp hkGL h9_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s9_28 d10_28 t10_28 s10_28 colsGL hp hkGL h10_28,
      mat_step (by decide : 28 ≤ 113) _ _ p s10_28 d11_28 t11_28 s11_28 cols0 hp hk0 h11_28]
  exact ((root_correct p a s11_28 ok.weights ok.initial).trans root_28).trans (by decide +kernel)
private def u0_28 : Vec := f5Fixture 14 28 0
private theorem ust_28_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_28.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_28_1 : rangeCheck 24 5 (fun z => fastStartOK z (u0_28.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_28_m_29 : rangeCheck 0 29 (fun z => fastStartOK z (u0_28.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 5 ust_28_0 ust_28_1
private def ud1_28 : Vec := f5Fixture 15 28 1
private def ut1_28 : Vec := f5Fixture 16 28 1
private def u1_28 : Vec := f5Fixture 14 28 1
private def uf1_28 : Nat → Bool := streamI 28 p u0_28 ud1_28 ut1_28 u1_28 colsGL
private theorem uc1_28_0 : rangeCheck 0 12 uf1_28 = true := by decide +kernel
private theorem uc1_28_1 : rangeCheck 12 12 uf1_28 = true := by decide +kernel
private theorem uc1_28_2 : rangeCheck 24 5 uf1_28 = true := by decide +kernel
private theorem uc1_28_m_24 : rangeCheck 0 24 uf1_28 = true := concatenate 0 12 12 uc1_28_0 uc1_28_1
private theorem uc1_28_m_29 : rangeCheck 0 29 uf1_28 = true := concatenate 0 24 5 uc1_28_m_24 uc1_28_2
private theorem uh1_28 : StepInput 28 p u0_28 ud1_28 ut1_28 u1_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_28_m_29 (by omega) (by omega)
private def ud2_28 : Vec := f5Fixture 15 28 2
private def ut2_28 : Vec := f5Fixture 16 28 2
private def u2_28 : Vec := f5Fixture 14 28 2
private def uf2_28 : Nat → Bool := streamI 28 p u1_28 ud2_28 ut2_28 u2_28 colsGL
private theorem uc2_28_0 : rangeCheck 0 12 uf2_28 = true := by decide +kernel
private theorem uc2_28_1 : rangeCheck 12 12 uf2_28 = true := by decide +kernel
private theorem uc2_28_2 : rangeCheck 24 5 uf2_28 = true := by decide +kernel
private theorem uc2_28_m_24 : rangeCheck 0 24 uf2_28 = true := concatenate 0 12 12 uc2_28_0 uc2_28_1
private theorem uc2_28_m_29 : rangeCheck 0 29 uf2_28 = true := concatenate 0 24 5 uc2_28_m_24 uc2_28_2
private theorem uh2_28 : StepInput 28 p u1_28 ud2_28 ut2_28 u2_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_28_m_29 (by omega) (by omega)
private def ud3_28 : Vec := f5Fixture 15 28 3
private def ut3_28 : Vec := f5Fixture 16 28 3
private def u3_28 : Vec := f5Fixture 14 28 3
private def uf3_28 : Nat → Bool := streamI 28 p u2_28 ud3_28 ut3_28 u3_28 colsGL
private theorem uc3_28_0 : rangeCheck 0 12 uf3_28 = true := by decide +kernel
private theorem uc3_28_1 : rangeCheck 12 12 uf3_28 = true := by decide +kernel
private theorem uc3_28_2 : rangeCheck 24 5 uf3_28 = true := by decide +kernel
private theorem uc3_28_m_24 : rangeCheck 0 24 uf3_28 = true := concatenate 0 12 12 uc3_28_0 uc3_28_1
private theorem uc3_28_m_29 : rangeCheck 0 29 uf3_28 = true := concatenate 0 24 5 uc3_28_m_24 uc3_28_2
private theorem uh3_28 : StepInput 28 p u2_28 ud3_28 ut3_28 u3_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_28_m_29 (by omega) (by omega)
private def ud4_28 : Vec := f5Fixture 15 28 4
private def ut4_28 : Vec := f5Fixture 16 28 4
private def u4_28 : Vec := f5Fixture 14 28 4
private def uf4_28 : Nat → Bool := streamI 28 p u3_28 ud4_28 ut4_28 u4_28 colsGL
private theorem uc4_28_0 : rangeCheck 0 12 uf4_28 = true := by decide +kernel
private theorem uc4_28_1 : rangeCheck 12 12 uf4_28 = true := by decide +kernel
private theorem uc4_28_2 : rangeCheck 24 5 uf4_28 = true := by decide +kernel
private theorem uc4_28_m_24 : rangeCheck 0 24 uf4_28 = true := concatenate 0 12 12 uc4_28_0 uc4_28_1
private theorem uc4_28_m_29 : rangeCheck 0 29 uf4_28 = true := concatenate 0 24 5 uc4_28_m_24 uc4_28_2
private theorem uh4_28 : StepInput 28 p u3_28 ud4_28 ut4_28 u4_28 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_28_m_29 (by omega) (by omega)
private def ud5_28 : Vec := f5Fixture 15 28 5
private def ut5_28 : Vec := f5Fixture 16 28 5
private def u5_28 : Vec := f5Fixture 14 28 5
private def uf5_28 : Nat → Bool := streamI 28 p u4_28 ud5_28 ut5_28 u5_28 cols0
private theorem uc5_28_0 : rangeCheck 0 12 uf5_28 = true := by decide +kernel
private theorem uc5_28_1 : rangeCheck 12 12 uf5_28 = true := by decide +kernel
private theorem uc5_28_2 : rangeCheck 24 5 uf5_28 = true := by decide +kernel
private theorem uc5_28_m_24 : rangeCheck 0 24 uf5_28 = true := concatenate 0 12 12 uc5_28_0 uc5_28_1
private theorem uc5_28_m_29 : rangeCheck 0 29 uf5_28 = true := concatenate 0 24 5 uc5_28_m_24 uc5_28_2
private theorem uh5_28 : StepInput 28 p u4_28 ud5_28 ut5_28 u5_28 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_28_m_29 (by omega) (by omega)
private def usums_28 : Vec := f5Fixture 17 28 0
private theorem urr_28_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_28 usums_28) = true := by decide +kernel
private theorem urr_28_1 : rangeCheck 24 5 (fun z => rootRowOK z a u5_28 usums_28) = true := by decide +kernel
private theorem urr_28_m_29 : rangeCheck 0 29 (fun z => rootRowOK z a u5_28 usums_28) = true := concatenate 0 24 5 urr_28_0 urr_28_1
private theorem uroot_28 : rootRaw 28 p a u5_28 = 19715320045268210564030143270786783312525524374202526 := by
  rw [root_rows 28 p a u5_28 usums_28 (fun z hz => checked_range urr_28_m_29 (by omega) (by omega))]; decide +kernel
theorem upper6_28 : f5InUpper6 28 = f5PredUp6 28 := by
  have ok := setup67.down (by decide : 28 ≤ 67)
  have hp : WeightsCorrect 28 (bins 16 28) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 28 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 28 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 28 u0_28 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_28_m_29 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 28 ≤ 113) _ _ p u0_28 ud1_28 ut1_28 u1_28 colsGL hp hkGL uh1_28,
      mat_step (by decide : 28 ≤ 113) _ _ p u1_28 ud2_28 ut2_28 u2_28 colsGL hp hkGL uh2_28,
      mat_step (by decide : 28 ≤ 113) _ _ p u2_28 ud3_28 ut3_28 u3_28 colsGL hp hkGL uh3_28,
      mat_step (by decide : 28 ≤ 113) _ _ p u3_28 ud4_28 ut4_28 u4_28 colsGL hp hkGL uh4_28,
      mat_step (by decide : 28 ≤ 113) _ _ p u4_28 ud5_28 ut5_28 u5_28 cols0 hp hk0 uh5_28]
  exact ((root_correct p a u5_28 ok.weights ok.initial).trans uroot_28).trans (by decide +kernel)
end Q28

section Q29
private def s0_29 : Vec := f5Fixture 10 29 0
private theorem st_29_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_29.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_29_1 : rangeCheck 24 6 (fun z => fastStartOK z (s0_29.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_29_m_30 : rangeCheck 0 30 (fun z => fastStartOK z (s0_29.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 6 st_29_0 st_29_1
private def d1_29 : Vec := f5Fixture 11 29 1
private def t1_29 : Vec := f5Fixture 12 29 1
private def s1_29 : Vec := f5Fixture 10 29 1
private def f1_29 : Nat → Bool := streamI 29 p s0_29 d1_29 t1_29 s1_29 colsGL
private theorem c1_29_0 : rangeCheck 0 12 f1_29 = true := by decide +kernel
private theorem c1_29_1 : rangeCheck 12 12 f1_29 = true := by decide +kernel
private theorem c1_29_2 : rangeCheck 24 6 f1_29 = true := by decide +kernel
private theorem c1_29_m_24 : rangeCheck 0 24 f1_29 = true := concatenate 0 12 12 c1_29_0 c1_29_1
private theorem c1_29_m_30 : rangeCheck 0 30 f1_29 = true := concatenate 0 24 6 c1_29_m_24 c1_29_2
private theorem h1_29 : StepInput 29 p s0_29 d1_29 t1_29 s1_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_29_m_30 (by omega) (by omega)
private def d2_29 : Vec := f5Fixture 11 29 2
private def t2_29 : Vec := f5Fixture 12 29 2
private def s2_29 : Vec := f5Fixture 10 29 2
private def f2_29 : Nat → Bool := streamI 29 p s1_29 d2_29 t2_29 s2_29 colsGL
private theorem c2_29_0 : rangeCheck 0 12 f2_29 = true := by decide +kernel
private theorem c2_29_1 : rangeCheck 12 12 f2_29 = true := by decide +kernel
private theorem c2_29_2 : rangeCheck 24 6 f2_29 = true := by decide +kernel
private theorem c2_29_m_24 : rangeCheck 0 24 f2_29 = true := concatenate 0 12 12 c2_29_0 c2_29_1
private theorem c2_29_m_30 : rangeCheck 0 30 f2_29 = true := concatenate 0 24 6 c2_29_m_24 c2_29_2
private theorem h2_29 : StepInput 29 p s1_29 d2_29 t2_29 s2_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_29_m_30 (by omega) (by omega)
private def d3_29 : Vec := f5Fixture 11 29 3
private def t3_29 : Vec := f5Fixture 12 29 3
private def s3_29 : Vec := f5Fixture 10 29 3
private def f3_29 : Nat → Bool := streamI 29 p s2_29 d3_29 t3_29 s3_29 colsGL
private theorem c3_29_0 : rangeCheck 0 12 f3_29 = true := by decide +kernel
private theorem c3_29_1 : rangeCheck 12 12 f3_29 = true := by decide +kernel
private theorem c3_29_2 : rangeCheck 24 6 f3_29 = true := by decide +kernel
private theorem c3_29_m_24 : rangeCheck 0 24 f3_29 = true := concatenate 0 12 12 c3_29_0 c3_29_1
private theorem c3_29_m_30 : rangeCheck 0 30 f3_29 = true := concatenate 0 24 6 c3_29_m_24 c3_29_2
private theorem h3_29 : StepInput 29 p s2_29 d3_29 t3_29 s3_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_29_m_30 (by omega) (by omega)
private def d4_29 : Vec := f5Fixture 11 29 4
private def t4_29 : Vec := f5Fixture 12 29 4
private def s4_29 : Vec := f5Fixture 10 29 4
private def f4_29 : Nat → Bool := streamI 29 p s3_29 d4_29 t4_29 s4_29 colsGL
private theorem c4_29_0 : rangeCheck 0 12 f4_29 = true := by decide +kernel
private theorem c4_29_1 : rangeCheck 12 12 f4_29 = true := by decide +kernel
private theorem c4_29_2 : rangeCheck 24 6 f4_29 = true := by decide +kernel
private theorem c4_29_m_24 : rangeCheck 0 24 f4_29 = true := concatenate 0 12 12 c4_29_0 c4_29_1
private theorem c4_29_m_30 : rangeCheck 0 30 f4_29 = true := concatenate 0 24 6 c4_29_m_24 c4_29_2
private theorem h4_29 : StepInput 29 p s3_29 d4_29 t4_29 s4_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_29_m_30 (by omega) (by omega)
private def d5_29 : Vec := f5Fixture 11 29 5
private def t5_29 : Vec := f5Fixture 12 29 5
private def s5_29 : Vec := f5Fixture 10 29 5
private def f5_29 : Nat → Bool := streamI 29 p s4_29 d5_29 t5_29 s5_29 colsGL
private theorem c5_29_0 : rangeCheck 0 12 f5_29 = true := by decide +kernel
private theorem c5_29_1 : rangeCheck 12 12 f5_29 = true := by decide +kernel
private theorem c5_29_2 : rangeCheck 24 6 f5_29 = true := by decide +kernel
private theorem c5_29_m_24 : rangeCheck 0 24 f5_29 = true := concatenate 0 12 12 c5_29_0 c5_29_1
private theorem c5_29_m_30 : rangeCheck 0 30 f5_29 = true := concatenate 0 24 6 c5_29_m_24 c5_29_2
private theorem h5_29 : StepInput 29 p s4_29 d5_29 t5_29 s5_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_29_m_30 (by omega) (by omega)
private def d6_29 : Vec := f5Fixture 11 29 6
private def t6_29 : Vec := f5Fixture 12 29 6
private def s6_29 : Vec := f5Fixture 10 29 6
private def f6_29 : Nat → Bool := streamI 29 p s5_29 d6_29 t6_29 s6_29 colsG
private theorem c6_29_0 : rangeCheck 0 12 f6_29 = true := by decide +kernel
private theorem c6_29_1 : rangeCheck 12 12 f6_29 = true := by decide +kernel
private theorem c6_29_2 : rangeCheck 24 6 f6_29 = true := by decide +kernel
private theorem c6_29_m_24 : rangeCheck 0 24 f6_29 = true := concatenate 0 12 12 c6_29_0 c6_29_1
private theorem c6_29_m_30 : rangeCheck 0 30 f6_29 = true := concatenate 0 24 6 c6_29_m_24 c6_29_2
private theorem h6_29 : StepInput 29 p s5_29 d6_29 t6_29 s6_29 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_29_m_30 (by omega) (by omega)
private def d7_29 : Vec := f5Fixture 11 29 7
private def t7_29 : Vec := f5Fixture 12 29 7
private def s7_29 : Vec := f5Fixture 10 29 7
private def f7_29 : Nat → Bool := streamI 29 p s6_29 d7_29 t7_29 s7_29 colsGL
private theorem c7_29_0 : rangeCheck 0 12 f7_29 = true := by decide +kernel
private theorem c7_29_1 : rangeCheck 12 12 f7_29 = true := by decide +kernel
private theorem c7_29_2 : rangeCheck 24 6 f7_29 = true := by decide +kernel
private theorem c7_29_m_24 : rangeCheck 0 24 f7_29 = true := concatenate 0 12 12 c7_29_0 c7_29_1
private theorem c7_29_m_30 : rangeCheck 0 30 f7_29 = true := concatenate 0 24 6 c7_29_m_24 c7_29_2
private theorem h7_29 : StepInput 29 p s6_29 d7_29 t7_29 s7_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_29_m_30 (by omega) (by omega)
private def d8_29 : Vec := f5Fixture 11 29 8
private def t8_29 : Vec := f5Fixture 12 29 8
private def s8_29 : Vec := f5Fixture 10 29 8
private def f8_29 : Nat → Bool := streamI 29 p s7_29 d8_29 t8_29 s8_29 colsGL
private theorem c8_29_0 : rangeCheck 0 12 f8_29 = true := by decide +kernel
private theorem c8_29_1 : rangeCheck 12 12 f8_29 = true := by decide +kernel
private theorem c8_29_2 : rangeCheck 24 6 f8_29 = true := by decide +kernel
private theorem c8_29_m_24 : rangeCheck 0 24 f8_29 = true := concatenate 0 12 12 c8_29_0 c8_29_1
private theorem c8_29_m_30 : rangeCheck 0 30 f8_29 = true := concatenate 0 24 6 c8_29_m_24 c8_29_2
private theorem h8_29 : StepInput 29 p s7_29 d8_29 t8_29 s8_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_29_m_30 (by omega) (by omega)
private def d9_29 : Vec := f5Fixture 11 29 9
private def t9_29 : Vec := f5Fixture 12 29 9
private def s9_29 : Vec := f5Fixture 10 29 9
private def f9_29 : Nat → Bool := streamI 29 p s8_29 d9_29 t9_29 s9_29 colsGL
private theorem c9_29_0 : rangeCheck 0 12 f9_29 = true := by decide +kernel
private theorem c9_29_1 : rangeCheck 12 12 f9_29 = true := by decide +kernel
private theorem c9_29_2 : rangeCheck 24 6 f9_29 = true := by decide +kernel
private theorem c9_29_m_24 : rangeCheck 0 24 f9_29 = true := concatenate 0 12 12 c9_29_0 c9_29_1
private theorem c9_29_m_30 : rangeCheck 0 30 f9_29 = true := concatenate 0 24 6 c9_29_m_24 c9_29_2
private theorem h9_29 : StepInput 29 p s8_29 d9_29 t9_29 s9_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_29_m_30 (by omega) (by omega)
private def d10_29 : Vec := f5Fixture 11 29 10
private def t10_29 : Vec := f5Fixture 12 29 10
private def s10_29 : Vec := f5Fixture 10 29 10
private def f10_29 : Nat → Bool := streamI 29 p s9_29 d10_29 t10_29 s10_29 colsGL
private theorem c10_29_0 : rangeCheck 0 12 f10_29 = true := by decide +kernel
private theorem c10_29_1 : rangeCheck 12 12 f10_29 = true := by decide +kernel
private theorem c10_29_2 : rangeCheck 24 6 f10_29 = true := by decide +kernel
private theorem c10_29_m_24 : rangeCheck 0 24 f10_29 = true := concatenate 0 12 12 c10_29_0 c10_29_1
private theorem c10_29_m_30 : rangeCheck 0 30 f10_29 = true := concatenate 0 24 6 c10_29_m_24 c10_29_2
private theorem h10_29 : StepInput 29 p s9_29 d10_29 t10_29 s10_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_29_m_30 (by omega) (by omega)
private def d11_29 : Vec := f5Fixture 11 29 11
private def t11_29 : Vec := f5Fixture 12 29 11
private def s11_29 : Vec := f5Fixture 10 29 11
private def f11_29 : Nat → Bool := streamI 29 p s10_29 d11_29 t11_29 s11_29 cols0
private theorem c11_29_0 : rangeCheck 0 12 f11_29 = true := by decide +kernel
private theorem c11_29_1 : rangeCheck 12 12 f11_29 = true := by decide +kernel
private theorem c11_29_2 : rangeCheck 24 6 f11_29 = true := by decide +kernel
private theorem c11_29_m_24 : rangeCheck 0 24 f11_29 = true := concatenate 0 12 12 c11_29_0 c11_29_1
private theorem c11_29_m_30 : rangeCheck 0 30 f11_29 = true := concatenate 0 24 6 c11_29_m_24 c11_29_2
private theorem h11_29 : StepInput 29 p s10_29 d11_29 t11_29 s11_29 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_29_m_30 (by omega) (by omega)
private def sums_29 : Vec := f5Fixture 13 29 0
private theorem rr_29_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_29 sums_29) = true := by decide +kernel
private theorem rr_29_1 : rangeCheck 24 6 (fun z => rootRowOK z a s11_29 sums_29) = true := by decide +kernel
private theorem rr_29_m_30 : rangeCheck 0 30 (fun z => rootRowOK z a s11_29 sums_29) = true := concatenate 0 24 6 rr_29_0 rr_29_1
private theorem root_29 : rootRaw 29 p a s11_29 = 56839993952553067268815645725552860201 := by
  rw [root_rows 29 p a s11_29 sums_29 (fun z hz => checked_range rr_29_m_30 (by omega) (by omega))]; decide +kernel
private theorem rm_29_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_29.getD z 0)) = true := by decide +kernel
private theorem rm_29_1 : rangeCheck 24 6 (fun z => rowMaxOK z (s5_29.getD z 0)) = true := by decide +kernel
private theorem rm_29_m_30 : rangeCheck 0 30 (fun z => rowMaxOK z (s5_29.getD z 0)) = true := concatenate 0 24 6 rm_29_0 rm_29_1
private theorem lo6val_29 : lower6Raw 29 p s5_29 = f5PredLo6 29 := by decide +kernel
private theorem state5_29 : f5State5 29 = matrix 29 s5_29 := by
  have ok := setup67.down (by decide : 29 ≤ 67)
  have hp : WeightsCorrect 29 (bins 16 29) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 29 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 29 s0_29 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_29_m_30 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 29 ≤ 113) _ _ p s0_29 d1_29 t1_29 s1_29 colsGL hp hkGL h1_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s1_29 d2_29 t2_29 s2_29 colsGL hp hkGL h2_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s2_29 d3_29 t3_29 s3_29 colsGL hp hkGL h3_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s3_29 d4_29 t4_29 s4_29 colsGL hp hkGL h4_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s4_29 d5_29 t5_29 s5_29 colsGL hp hkGL h5_29]
theorem lower6_29 (pick : Nat → Nat) (hpick : ∀ z ≤ 29, pick z ≤ z) :
    round (sum (29 + 1) fun z => read (bins 16 29) 29 z * read (f5State5 29) z (pick z)) ≤ f5PredLo6 29 := by
  have ok := setup67.down (by decide : 29 ≤ 67)
  rw [state5_29]
  exact (lower6_bound p s5_29 ok.weights (fun z hz => checked_range rm_29_m_30 (by omega) (by omega)) pick hpick).trans_eq lo6val_29
theorem replay_29 : f5Inside 29 = f5Predicted 29 := by
  have ok := setup67.down (by decide : 29 ≤ 67)
  have hp : WeightsCorrect 29 (bins 16 29) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 29 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 29 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 29 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_29]
  rw [mat_step (by decide : 29 ≤ 113) _ _ p s5_29 d6_29 t6_29 s6_29 colsG hp hkG h6_29]; simp only [iterate]
  rw [mat_step (by decide : 29 ≤ 113) _ _ p s6_29 d7_29 t7_29 s7_29 colsGL hp hkGL h7_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s7_29 d8_29 t8_29 s8_29 colsGL hp hkGL h8_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s8_29 d9_29 t9_29 s9_29 colsGL hp hkGL h9_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s9_29 d10_29 t10_29 s10_29 colsGL hp hkGL h10_29,
      mat_step (by decide : 29 ≤ 113) _ _ p s10_29 d11_29 t11_29 s11_29 cols0 hp hk0 h11_29]
  exact ((root_correct p a s11_29 ok.weights ok.initial).trans root_29).trans (by decide +kernel)
private def u0_29 : Vec := f5Fixture 14 29 0
private theorem ust_29_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_29.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_29_1 : rangeCheck 24 6 (fun z => fastStartOK z (u0_29.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_29_m_30 : rangeCheck 0 30 (fun z => fastStartOK z (u0_29.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 6 ust_29_0 ust_29_1
private def ud1_29 : Vec := f5Fixture 15 29 1
private def ut1_29 : Vec := f5Fixture 16 29 1
private def u1_29 : Vec := f5Fixture 14 29 1
private def uf1_29 : Nat → Bool := streamI 29 p u0_29 ud1_29 ut1_29 u1_29 colsGL
private theorem uc1_29_0 : rangeCheck 0 12 uf1_29 = true := by decide +kernel
private theorem uc1_29_1 : rangeCheck 12 12 uf1_29 = true := by decide +kernel
private theorem uc1_29_2 : rangeCheck 24 6 uf1_29 = true := by decide +kernel
private theorem uc1_29_m_24 : rangeCheck 0 24 uf1_29 = true := concatenate 0 12 12 uc1_29_0 uc1_29_1
private theorem uc1_29_m_30 : rangeCheck 0 30 uf1_29 = true := concatenate 0 24 6 uc1_29_m_24 uc1_29_2
private theorem uh1_29 : StepInput 29 p u0_29 ud1_29 ut1_29 u1_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_29_m_30 (by omega) (by omega)
private def ud2_29 : Vec := f5Fixture 15 29 2
private def ut2_29 : Vec := f5Fixture 16 29 2
private def u2_29 : Vec := f5Fixture 14 29 2
private def uf2_29 : Nat → Bool := streamI 29 p u1_29 ud2_29 ut2_29 u2_29 colsGL
private theorem uc2_29_0 : rangeCheck 0 12 uf2_29 = true := by decide +kernel
private theorem uc2_29_1 : rangeCheck 12 12 uf2_29 = true := by decide +kernel
private theorem uc2_29_2 : rangeCheck 24 6 uf2_29 = true := by decide +kernel
private theorem uc2_29_m_24 : rangeCheck 0 24 uf2_29 = true := concatenate 0 12 12 uc2_29_0 uc2_29_1
private theorem uc2_29_m_30 : rangeCheck 0 30 uf2_29 = true := concatenate 0 24 6 uc2_29_m_24 uc2_29_2
private theorem uh2_29 : StepInput 29 p u1_29 ud2_29 ut2_29 u2_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_29_m_30 (by omega) (by omega)
private def ud3_29 : Vec := f5Fixture 15 29 3
private def ut3_29 : Vec := f5Fixture 16 29 3
private def u3_29 : Vec := f5Fixture 14 29 3
private def uf3_29 : Nat → Bool := streamI 29 p u2_29 ud3_29 ut3_29 u3_29 colsGL
private theorem uc3_29_0 : rangeCheck 0 12 uf3_29 = true := by decide +kernel
private theorem uc3_29_1 : rangeCheck 12 12 uf3_29 = true := by decide +kernel
private theorem uc3_29_2 : rangeCheck 24 6 uf3_29 = true := by decide +kernel
private theorem uc3_29_m_24 : rangeCheck 0 24 uf3_29 = true := concatenate 0 12 12 uc3_29_0 uc3_29_1
private theorem uc3_29_m_30 : rangeCheck 0 30 uf3_29 = true := concatenate 0 24 6 uc3_29_m_24 uc3_29_2
private theorem uh3_29 : StepInput 29 p u2_29 ud3_29 ut3_29 u3_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_29_m_30 (by omega) (by omega)
private def ud4_29 : Vec := f5Fixture 15 29 4
private def ut4_29 : Vec := f5Fixture 16 29 4
private def u4_29 : Vec := f5Fixture 14 29 4
private def uf4_29 : Nat → Bool := streamI 29 p u3_29 ud4_29 ut4_29 u4_29 colsGL
private theorem uc4_29_0 : rangeCheck 0 12 uf4_29 = true := by decide +kernel
private theorem uc4_29_1 : rangeCheck 12 12 uf4_29 = true := by decide +kernel
private theorem uc4_29_2 : rangeCheck 24 6 uf4_29 = true := by decide +kernel
private theorem uc4_29_m_24 : rangeCheck 0 24 uf4_29 = true := concatenate 0 12 12 uc4_29_0 uc4_29_1
private theorem uc4_29_m_30 : rangeCheck 0 30 uf4_29 = true := concatenate 0 24 6 uc4_29_m_24 uc4_29_2
private theorem uh4_29 : StepInput 29 p u3_29 ud4_29 ut4_29 u4_29 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_29_m_30 (by omega) (by omega)
private def ud5_29 : Vec := f5Fixture 15 29 5
private def ut5_29 : Vec := f5Fixture 16 29 5
private def u5_29 : Vec := f5Fixture 14 29 5
private def uf5_29 : Nat → Bool := streamI 29 p u4_29 ud5_29 ut5_29 u5_29 cols0
private theorem uc5_29_0 : rangeCheck 0 12 uf5_29 = true := by decide +kernel
private theorem uc5_29_1 : rangeCheck 12 12 uf5_29 = true := by decide +kernel
private theorem uc5_29_2 : rangeCheck 24 6 uf5_29 = true := by decide +kernel
private theorem uc5_29_m_24 : rangeCheck 0 24 uf5_29 = true := concatenate 0 12 12 uc5_29_0 uc5_29_1
private theorem uc5_29_m_30 : rangeCheck 0 30 uf5_29 = true := concatenate 0 24 6 uc5_29_m_24 uc5_29_2
private theorem uh5_29 : StepInput 29 p u4_29 ud5_29 ut5_29 u5_29 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_29_m_30 (by omega) (by omega)
private def usums_29 : Vec := f5Fixture 17 29 0
private theorem urr_29_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_29 usums_29) = true := by decide +kernel
private theorem urr_29_1 : rangeCheck 24 6 (fun z => rootRowOK z a u5_29 usums_29) = true := by decide +kernel
private theorem urr_29_m_30 : rangeCheck 0 30 (fun z => rootRowOK z a u5_29 usums_29) = true := concatenate 0 24 6 urr_29_0 urr_29_1
private theorem uroot_29 : rootRaw 29 p a u5_29 = 25356170665280465242095186085279365338941643638269214 := by
  rw [root_rows 29 p a u5_29 usums_29 (fun z hz => checked_range urr_29_m_30 (by omega) (by omega))]; decide +kernel
theorem upper6_29 : f5InUpper6 29 = f5PredUp6 29 := by
  have ok := setup67.down (by decide : 29 ≤ 67)
  have hp : WeightsCorrect 29 (bins 16 29) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 29 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 29 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 29 u0_29 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_29_m_30 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 29 ≤ 113) _ _ p u0_29 ud1_29 ut1_29 u1_29 colsGL hp hkGL uh1_29,
      mat_step (by decide : 29 ≤ 113) _ _ p u1_29 ud2_29 ut2_29 u2_29 colsGL hp hkGL uh2_29,
      mat_step (by decide : 29 ≤ 113) _ _ p u2_29 ud3_29 ut3_29 u3_29 colsGL hp hkGL uh3_29,
      mat_step (by decide : 29 ≤ 113) _ _ p u3_29 ud4_29 ut4_29 u4_29 colsGL hp hkGL uh4_29,
      mat_step (by decide : 29 ≤ 113) _ _ p u4_29 ud5_29 ut5_29 u5_29 cols0 hp hk0 uh5_29]
  exact ((root_correct p a u5_29 ok.weights ok.initial).trans uroot_29).trans (by decide +kernel)
end Q29

section Q30
private def s0_30 : Vec := f5Fixture 10 30 0
private theorem st_30_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_30.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_30_1 : rangeCheck 24 7 (fun z => fastStartOK z (s0_30.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_30_m_31 : rangeCheck 0 31 (fun z => fastStartOK z (s0_30.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 7 st_30_0 st_30_1
private def d1_30 : Vec := f5Fixture 11 30 1
private def t1_30 : Vec := f5Fixture 12 30 1
private def s1_30 : Vec := f5Fixture 10 30 1
private def f1_30 : Nat → Bool := streamI 30 p s0_30 d1_30 t1_30 s1_30 colsGL
private theorem c1_30_0 : rangeCheck 0 12 f1_30 = true := by decide +kernel
private theorem c1_30_1 : rangeCheck 12 12 f1_30 = true := by decide +kernel
private theorem c1_30_2 : rangeCheck 24 7 f1_30 = true := by decide +kernel
private theorem c1_30_m_24 : rangeCheck 0 24 f1_30 = true := concatenate 0 12 12 c1_30_0 c1_30_1
private theorem c1_30_m_31 : rangeCheck 0 31 f1_30 = true := concatenate 0 24 7 c1_30_m_24 c1_30_2
private theorem h1_30 : StepInput 30 p s0_30 d1_30 t1_30 s1_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_30_m_31 (by omega) (by omega)
private def d2_30 : Vec := f5Fixture 11 30 2
private def t2_30 : Vec := f5Fixture 12 30 2
private def s2_30 : Vec := f5Fixture 10 30 2
private def f2_30 : Nat → Bool := streamI 30 p s1_30 d2_30 t2_30 s2_30 colsGL
private theorem c2_30_0 : rangeCheck 0 12 f2_30 = true := by decide +kernel
private theorem c2_30_1 : rangeCheck 12 12 f2_30 = true := by decide +kernel
private theorem c2_30_2 : rangeCheck 24 7 f2_30 = true := by decide +kernel
private theorem c2_30_m_24 : rangeCheck 0 24 f2_30 = true := concatenate 0 12 12 c2_30_0 c2_30_1
private theorem c2_30_m_31 : rangeCheck 0 31 f2_30 = true := concatenate 0 24 7 c2_30_m_24 c2_30_2
private theorem h2_30 : StepInput 30 p s1_30 d2_30 t2_30 s2_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_30_m_31 (by omega) (by omega)
private def d3_30 : Vec := f5Fixture 11 30 3
private def t3_30 : Vec := f5Fixture 12 30 3
private def s3_30 : Vec := f5Fixture 10 30 3
private def f3_30 : Nat → Bool := streamI 30 p s2_30 d3_30 t3_30 s3_30 colsGL
private theorem c3_30_0 : rangeCheck 0 12 f3_30 = true := by decide +kernel
private theorem c3_30_1 : rangeCheck 12 12 f3_30 = true := by decide +kernel
private theorem c3_30_2 : rangeCheck 24 7 f3_30 = true := by decide +kernel
private theorem c3_30_m_24 : rangeCheck 0 24 f3_30 = true := concatenate 0 12 12 c3_30_0 c3_30_1
private theorem c3_30_m_31 : rangeCheck 0 31 f3_30 = true := concatenate 0 24 7 c3_30_m_24 c3_30_2
private theorem h3_30 : StepInput 30 p s2_30 d3_30 t3_30 s3_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_30_m_31 (by omega) (by omega)
private def d4_30 : Vec := f5Fixture 11 30 4
private def t4_30 : Vec := f5Fixture 12 30 4
private def s4_30 : Vec := f5Fixture 10 30 4
private def f4_30 : Nat → Bool := streamI 30 p s3_30 d4_30 t4_30 s4_30 colsGL
private theorem c4_30_0 : rangeCheck 0 12 f4_30 = true := by decide +kernel
private theorem c4_30_1 : rangeCheck 12 12 f4_30 = true := by decide +kernel
private theorem c4_30_2 : rangeCheck 24 7 f4_30 = true := by decide +kernel
private theorem c4_30_m_24 : rangeCheck 0 24 f4_30 = true := concatenate 0 12 12 c4_30_0 c4_30_1
private theorem c4_30_m_31 : rangeCheck 0 31 f4_30 = true := concatenate 0 24 7 c4_30_m_24 c4_30_2
private theorem h4_30 : StepInput 30 p s3_30 d4_30 t4_30 s4_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_30_m_31 (by omega) (by omega)
private def d5_30 : Vec := f5Fixture 11 30 5
private def t5_30 : Vec := f5Fixture 12 30 5
private def s5_30 : Vec := f5Fixture 10 30 5
private def f5_30 : Nat → Bool := streamI 30 p s4_30 d5_30 t5_30 s5_30 colsGL
private theorem c5_30_0 : rangeCheck 0 12 f5_30 = true := by decide +kernel
private theorem c5_30_1 : rangeCheck 12 12 f5_30 = true := by decide +kernel
private theorem c5_30_2 : rangeCheck 24 7 f5_30 = true := by decide +kernel
private theorem c5_30_m_24 : rangeCheck 0 24 f5_30 = true := concatenate 0 12 12 c5_30_0 c5_30_1
private theorem c5_30_m_31 : rangeCheck 0 31 f5_30 = true := concatenate 0 24 7 c5_30_m_24 c5_30_2
private theorem h5_30 : StepInput 30 p s4_30 d5_30 t5_30 s5_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_30_m_31 (by omega) (by omega)
private def d6_30 : Vec := f5Fixture 11 30 6
private def t6_30 : Vec := f5Fixture 12 30 6
private def s6_30 : Vec := f5Fixture 10 30 6
private def f6_30 : Nat → Bool := streamI 30 p s5_30 d6_30 t6_30 s6_30 colsG
private theorem c6_30_0 : rangeCheck 0 12 f6_30 = true := by decide +kernel
private theorem c6_30_1 : rangeCheck 12 12 f6_30 = true := by decide +kernel
private theorem c6_30_2 : rangeCheck 24 7 f6_30 = true := by decide +kernel
private theorem c6_30_m_24 : rangeCheck 0 24 f6_30 = true := concatenate 0 12 12 c6_30_0 c6_30_1
private theorem c6_30_m_31 : rangeCheck 0 31 f6_30 = true := concatenate 0 24 7 c6_30_m_24 c6_30_2
private theorem h6_30 : StepInput 30 p s5_30 d6_30 t6_30 s6_30 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_30_m_31 (by omega) (by omega)
private def d7_30 : Vec := f5Fixture 11 30 7
private def t7_30 : Vec := f5Fixture 12 30 7
private def s7_30 : Vec := f5Fixture 10 30 7
private def f7_30 : Nat → Bool := streamI 30 p s6_30 d7_30 t7_30 s7_30 colsGL
private theorem c7_30_0 : rangeCheck 0 12 f7_30 = true := by decide +kernel
private theorem c7_30_1 : rangeCheck 12 12 f7_30 = true := by decide +kernel
private theorem c7_30_2 : rangeCheck 24 7 f7_30 = true := by decide +kernel
private theorem c7_30_m_24 : rangeCheck 0 24 f7_30 = true := concatenate 0 12 12 c7_30_0 c7_30_1
private theorem c7_30_m_31 : rangeCheck 0 31 f7_30 = true := concatenate 0 24 7 c7_30_m_24 c7_30_2
private theorem h7_30 : StepInput 30 p s6_30 d7_30 t7_30 s7_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_30_m_31 (by omega) (by omega)
private def d8_30 : Vec := f5Fixture 11 30 8
private def t8_30 : Vec := f5Fixture 12 30 8
private def s8_30 : Vec := f5Fixture 10 30 8
private def f8_30 : Nat → Bool := streamI 30 p s7_30 d8_30 t8_30 s8_30 colsGL
private theorem c8_30_0 : rangeCheck 0 12 f8_30 = true := by decide +kernel
private theorem c8_30_1 : rangeCheck 12 12 f8_30 = true := by decide +kernel
private theorem c8_30_2 : rangeCheck 24 7 f8_30 = true := by decide +kernel
private theorem c8_30_m_24 : rangeCheck 0 24 f8_30 = true := concatenate 0 12 12 c8_30_0 c8_30_1
private theorem c8_30_m_31 : rangeCheck 0 31 f8_30 = true := concatenate 0 24 7 c8_30_m_24 c8_30_2
private theorem h8_30 : StepInput 30 p s7_30 d8_30 t8_30 s8_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_30_m_31 (by omega) (by omega)
private def d9_30 : Vec := f5Fixture 11 30 9
private def t9_30 : Vec := f5Fixture 12 30 9
private def s9_30 : Vec := f5Fixture 10 30 9
private def f9_30 : Nat → Bool := streamI 30 p s8_30 d9_30 t9_30 s9_30 colsGL
private theorem c9_30_0 : rangeCheck 0 12 f9_30 = true := by decide +kernel
private theorem c9_30_1 : rangeCheck 12 12 f9_30 = true := by decide +kernel
private theorem c9_30_2 : rangeCheck 24 7 f9_30 = true := by decide +kernel
private theorem c9_30_m_24 : rangeCheck 0 24 f9_30 = true := concatenate 0 12 12 c9_30_0 c9_30_1
private theorem c9_30_m_31 : rangeCheck 0 31 f9_30 = true := concatenate 0 24 7 c9_30_m_24 c9_30_2
private theorem h9_30 : StepInput 30 p s8_30 d9_30 t9_30 s9_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_30_m_31 (by omega) (by omega)
private def d10_30 : Vec := f5Fixture 11 30 10
private def t10_30 : Vec := f5Fixture 12 30 10
private def s10_30 : Vec := f5Fixture 10 30 10
private def f10_30 : Nat → Bool := streamI 30 p s9_30 d10_30 t10_30 s10_30 colsGL
private theorem c10_30_0 : rangeCheck 0 12 f10_30 = true := by decide +kernel
private theorem c10_30_1 : rangeCheck 12 12 f10_30 = true := by decide +kernel
private theorem c10_30_2 : rangeCheck 24 7 f10_30 = true := by decide +kernel
private theorem c10_30_m_24 : rangeCheck 0 24 f10_30 = true := concatenate 0 12 12 c10_30_0 c10_30_1
private theorem c10_30_m_31 : rangeCheck 0 31 f10_30 = true := concatenate 0 24 7 c10_30_m_24 c10_30_2
private theorem h10_30 : StepInput 30 p s9_30 d10_30 t10_30 s10_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_30_m_31 (by omega) (by omega)
private def d11_30 : Vec := f5Fixture 11 30 11
private def t11_30 : Vec := f5Fixture 12 30 11
private def s11_30 : Vec := f5Fixture 10 30 11
private def f11_30 : Nat → Bool := streamI 30 p s10_30 d11_30 t11_30 s11_30 cols0
private theorem c11_30_0 : rangeCheck 0 12 f11_30 = true := by decide +kernel
private theorem c11_30_1 : rangeCheck 12 12 f11_30 = true := by decide +kernel
private theorem c11_30_2 : rangeCheck 24 7 f11_30 = true := by decide +kernel
private theorem c11_30_m_24 : rangeCheck 0 24 f11_30 = true := concatenate 0 12 12 c11_30_0 c11_30_1
private theorem c11_30_m_31 : rangeCheck 0 31 f11_30 = true := concatenate 0 24 7 c11_30_m_24 c11_30_2
private theorem h11_30 : StepInput 30 p s10_30 d11_30 t11_30 s11_30 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_30_m_31 (by omega) (by omega)
private def sums_30 : Vec := f5Fixture 13 30 0
private theorem rr_30_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_30 sums_30) = true := by decide +kernel
private theorem rr_30_1 : rangeCheck 24 7 (fun z => rootRowOK z a s11_30 sums_30) = true := by decide +kernel
private theorem rr_30_m_31 : rangeCheck 0 31 (fun z => rootRowOK z a s11_30 sums_30) = true := concatenate 0 24 7 rr_30_0 rr_30_1
private theorem root_30 : rootRaw 30 p a s11_30 = 89574712665536136242488777828911066838 := by
  rw [root_rows 30 p a s11_30 sums_30 (fun z hz => checked_range rr_30_m_31 (by omega) (by omega))]; decide +kernel
private theorem rm_30_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_30.getD z 0)) = true := by decide +kernel
private theorem rm_30_1 : rangeCheck 24 7 (fun z => rowMaxOK z (s5_30.getD z 0)) = true := by decide +kernel
private theorem rm_30_m_31 : rangeCheck 0 31 (fun z => rowMaxOK z (s5_30.getD z 0)) = true := concatenate 0 24 7 rm_30_0 rm_30_1
private theorem lo6val_30 : lower6Raw 30 p s5_30 = f5PredLo6 30 := by decide +kernel
private theorem state5_30 : f5State5 30 = matrix 30 s5_30 := by
  have ok := setup67.down (by decide : 30 ≤ 67)
  have hp : WeightsCorrect 30 (bins 16 30) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 30 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 30 s0_30 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_30_m_31 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 30 ≤ 113) _ _ p s0_30 d1_30 t1_30 s1_30 colsGL hp hkGL h1_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s1_30 d2_30 t2_30 s2_30 colsGL hp hkGL h2_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s2_30 d3_30 t3_30 s3_30 colsGL hp hkGL h3_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s3_30 d4_30 t4_30 s4_30 colsGL hp hkGL h4_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s4_30 d5_30 t5_30 s5_30 colsGL hp hkGL h5_30]
theorem lower6_30 (pick : Nat → Nat) (hpick : ∀ z ≤ 30, pick z ≤ z) :
    round (sum (30 + 1) fun z => read (bins 16 30) 30 z * read (f5State5 30) z (pick z)) ≤ f5PredLo6 30 := by
  have ok := setup67.down (by decide : 30 ≤ 67)
  rw [state5_30]
  exact (lower6_bound p s5_30 ok.weights (fun z hz => checked_range rm_30_m_31 (by omega) (by omega)) pick hpick).trans_eq lo6val_30
theorem replay_30 : f5Inside 30 = f5Predicted 30 := by
  have ok := setup67.down (by decide : 30 ≤ 67)
  have hp : WeightsCorrect 30 (bins 16 30) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 30 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 30 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 30 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_30]
  rw [mat_step (by decide : 30 ≤ 113) _ _ p s5_30 d6_30 t6_30 s6_30 colsG hp hkG h6_30]; simp only [iterate]
  rw [mat_step (by decide : 30 ≤ 113) _ _ p s6_30 d7_30 t7_30 s7_30 colsGL hp hkGL h7_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s7_30 d8_30 t8_30 s8_30 colsGL hp hkGL h8_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s8_30 d9_30 t9_30 s9_30 colsGL hp hkGL h9_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s9_30 d10_30 t10_30 s10_30 colsGL hp hkGL h10_30,
      mat_step (by decide : 30 ≤ 113) _ _ p s10_30 d11_30 t11_30 s11_30 cols0 hp hk0 h11_30]
  exact ((root_correct p a s11_30 ok.weights ok.initial).trans root_30).trans (by decide +kernel)
private def u0_30 : Vec := f5Fixture 14 30 0
private theorem ust_30_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_30.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_30_1 : rangeCheck 24 7 (fun z => fastStartOK z (u0_30.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_30_m_31 : rangeCheck 0 31 (fun z => fastStartOK z (u0_30.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 7 ust_30_0 ust_30_1
private def ud1_30 : Vec := f5Fixture 15 30 1
private def ut1_30 : Vec := f5Fixture 16 30 1
private def u1_30 : Vec := f5Fixture 14 30 1
private def uf1_30 : Nat → Bool := streamI 30 p u0_30 ud1_30 ut1_30 u1_30 colsGL
private theorem uc1_30_0 : rangeCheck 0 12 uf1_30 = true := by decide +kernel
private theorem uc1_30_1 : rangeCheck 12 12 uf1_30 = true := by decide +kernel
private theorem uc1_30_2 : rangeCheck 24 7 uf1_30 = true := by decide +kernel
private theorem uc1_30_m_24 : rangeCheck 0 24 uf1_30 = true := concatenate 0 12 12 uc1_30_0 uc1_30_1
private theorem uc1_30_m_31 : rangeCheck 0 31 uf1_30 = true := concatenate 0 24 7 uc1_30_m_24 uc1_30_2
private theorem uh1_30 : StepInput 30 p u0_30 ud1_30 ut1_30 u1_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_30_m_31 (by omega) (by omega)
private def ud2_30 : Vec := f5Fixture 15 30 2
private def ut2_30 : Vec := f5Fixture 16 30 2
private def u2_30 : Vec := f5Fixture 14 30 2
private def uf2_30 : Nat → Bool := streamI 30 p u1_30 ud2_30 ut2_30 u2_30 colsGL
private theorem uc2_30_0 : rangeCheck 0 12 uf2_30 = true := by decide +kernel
private theorem uc2_30_1 : rangeCheck 12 12 uf2_30 = true := by decide +kernel
private theorem uc2_30_2 : rangeCheck 24 7 uf2_30 = true := by decide +kernel
private theorem uc2_30_m_24 : rangeCheck 0 24 uf2_30 = true := concatenate 0 12 12 uc2_30_0 uc2_30_1
private theorem uc2_30_m_31 : rangeCheck 0 31 uf2_30 = true := concatenate 0 24 7 uc2_30_m_24 uc2_30_2
private theorem uh2_30 : StepInput 30 p u1_30 ud2_30 ut2_30 u2_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_30_m_31 (by omega) (by omega)
private def ud3_30 : Vec := f5Fixture 15 30 3
private def ut3_30 : Vec := f5Fixture 16 30 3
private def u3_30 : Vec := f5Fixture 14 30 3
private def uf3_30 : Nat → Bool := streamI 30 p u2_30 ud3_30 ut3_30 u3_30 colsGL
private theorem uc3_30_0 : rangeCheck 0 12 uf3_30 = true := by decide +kernel
private theorem uc3_30_1 : rangeCheck 12 12 uf3_30 = true := by decide +kernel
private theorem uc3_30_2 : rangeCheck 24 7 uf3_30 = true := by decide +kernel
private theorem uc3_30_m_24 : rangeCheck 0 24 uf3_30 = true := concatenate 0 12 12 uc3_30_0 uc3_30_1
private theorem uc3_30_m_31 : rangeCheck 0 31 uf3_30 = true := concatenate 0 24 7 uc3_30_m_24 uc3_30_2
private theorem uh3_30 : StepInput 30 p u2_30 ud3_30 ut3_30 u3_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_30_m_31 (by omega) (by omega)
private def ud4_30 : Vec := f5Fixture 15 30 4
private def ut4_30 : Vec := f5Fixture 16 30 4
private def u4_30 : Vec := f5Fixture 14 30 4
private def uf4_30 : Nat → Bool := streamI 30 p u3_30 ud4_30 ut4_30 u4_30 colsGL
private theorem uc4_30_0 : rangeCheck 0 12 uf4_30 = true := by decide +kernel
private theorem uc4_30_1 : rangeCheck 12 12 uf4_30 = true := by decide +kernel
private theorem uc4_30_2 : rangeCheck 24 7 uf4_30 = true := by decide +kernel
private theorem uc4_30_m_24 : rangeCheck 0 24 uf4_30 = true := concatenate 0 12 12 uc4_30_0 uc4_30_1
private theorem uc4_30_m_31 : rangeCheck 0 31 uf4_30 = true := concatenate 0 24 7 uc4_30_m_24 uc4_30_2
private theorem uh4_30 : StepInput 30 p u3_30 ud4_30 ut4_30 u4_30 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_30_m_31 (by omega) (by omega)
private def ud5_30 : Vec := f5Fixture 15 30 5
private def ut5_30 : Vec := f5Fixture 16 30 5
private def u5_30 : Vec := f5Fixture 14 30 5
private def uf5_30 : Nat → Bool := streamI 30 p u4_30 ud5_30 ut5_30 u5_30 cols0
private theorem uc5_30_0 : rangeCheck 0 12 uf5_30 = true := by decide +kernel
private theorem uc5_30_1 : rangeCheck 12 12 uf5_30 = true := by decide +kernel
private theorem uc5_30_2 : rangeCheck 24 7 uf5_30 = true := by decide +kernel
private theorem uc5_30_m_24 : rangeCheck 0 24 uf5_30 = true := concatenate 0 12 12 uc5_30_0 uc5_30_1
private theorem uc5_30_m_31 : rangeCheck 0 31 uf5_30 = true := concatenate 0 24 7 uc5_30_m_24 uc5_30_2
private theorem uh5_30 : StepInput 30 p u4_30 ud5_30 ut5_30 u5_30 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_30_m_31 (by omega) (by omega)
private def usums_30 : Vec := f5Fixture 17 30 0
private theorem urr_30_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_30 usums_30) = true := by decide +kernel
private theorem urr_30_1 : rangeCheck 24 7 (fun z => rootRowOK z a u5_30 usums_30) = true := by decide +kernel
private theorem urr_30_m_31 : rangeCheck 0 31 (fun z => rootRowOK z a u5_30 usums_30) = true := concatenate 0 24 7 urr_30_0 urr_30_1
private theorem uroot_30 : rootRaw 30 p a u5_30 = 32400827806330681368944039280274356169799488328567742 := by
  rw [root_rows 30 p a u5_30 usums_30 (fun z hz => checked_range urr_30_m_31 (by omega) (by omega))]; decide +kernel
theorem upper6_30 : f5InUpper6 30 = f5PredUp6 30 := by
  have ok := setup67.down (by decide : 30 ≤ 67)
  have hp : WeightsCorrect 30 (bins 16 30) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 30 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 30 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 30 u0_30 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_30_m_31 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 30 ≤ 113) _ _ p u0_30 ud1_30 ut1_30 u1_30 colsGL hp hkGL uh1_30,
      mat_step (by decide : 30 ≤ 113) _ _ p u1_30 ud2_30 ut2_30 u2_30 colsGL hp hkGL uh2_30,
      mat_step (by decide : 30 ≤ 113) _ _ p u2_30 ud3_30 ut3_30 u3_30 colsGL hp hkGL uh3_30,
      mat_step (by decide : 30 ≤ 113) _ _ p u3_30 ud4_30 ut4_30 u4_30 colsGL hp hkGL uh4_30,
      mat_step (by decide : 30 ≤ 113) _ _ p u4_30 ud5_30 ut5_30 u5_30 cols0 hp hk0 uh5_30]
  exact ((root_correct p a u5_30 ok.weights ok.initial).trans uroot_30).trans (by decide +kernel)
end Q30

section Q31
private def s0_31 : Vec := f5Fixture 10 31 0
private theorem st_31_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_31.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_31_1 : rangeCheck 24 8 (fun z => fastStartOK z (s0_31.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_31_m_32 : rangeCheck 0 32 (fun z => fastStartOK z (s0_31.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 8 st_31_0 st_31_1
private def d1_31 : Vec := f5Fixture 11 31 1
private def t1_31 : Vec := f5Fixture 12 31 1
private def s1_31 : Vec := f5Fixture 10 31 1
private def f1_31 : Nat → Bool := streamI 31 p s0_31 d1_31 t1_31 s1_31 colsGL
private theorem c1_31_0 : rangeCheck 0 12 f1_31 = true := by decide +kernel
private theorem c1_31_1 : rangeCheck 12 12 f1_31 = true := by decide +kernel
private theorem c1_31_2 : rangeCheck 24 8 f1_31 = true := by decide +kernel
private theorem c1_31_m_24 : rangeCheck 0 24 f1_31 = true := concatenate 0 12 12 c1_31_0 c1_31_1
private theorem c1_31_m_32 : rangeCheck 0 32 f1_31 = true := concatenate 0 24 8 c1_31_m_24 c1_31_2
private theorem h1_31 : StepInput 31 p s0_31 d1_31 t1_31 s1_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_31_m_32 (by omega) (by omega)
private def d2_31 : Vec := f5Fixture 11 31 2
private def t2_31 : Vec := f5Fixture 12 31 2
private def s2_31 : Vec := f5Fixture 10 31 2
private def f2_31 : Nat → Bool := streamI 31 p s1_31 d2_31 t2_31 s2_31 colsGL
private theorem c2_31_0 : rangeCheck 0 12 f2_31 = true := by decide +kernel
private theorem c2_31_1 : rangeCheck 12 12 f2_31 = true := by decide +kernel
private theorem c2_31_2 : rangeCheck 24 8 f2_31 = true := by decide +kernel
private theorem c2_31_m_24 : rangeCheck 0 24 f2_31 = true := concatenate 0 12 12 c2_31_0 c2_31_1
private theorem c2_31_m_32 : rangeCheck 0 32 f2_31 = true := concatenate 0 24 8 c2_31_m_24 c2_31_2
private theorem h2_31 : StepInput 31 p s1_31 d2_31 t2_31 s2_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_31_m_32 (by omega) (by omega)
private def d3_31 : Vec := f5Fixture 11 31 3
private def t3_31 : Vec := f5Fixture 12 31 3
private def s3_31 : Vec := f5Fixture 10 31 3
private def f3_31 : Nat → Bool := streamI 31 p s2_31 d3_31 t3_31 s3_31 colsGL
private theorem c3_31_0 : rangeCheck 0 12 f3_31 = true := by decide +kernel
private theorem c3_31_1 : rangeCheck 12 12 f3_31 = true := by decide +kernel
private theorem c3_31_2 : rangeCheck 24 8 f3_31 = true := by decide +kernel
private theorem c3_31_m_24 : rangeCheck 0 24 f3_31 = true := concatenate 0 12 12 c3_31_0 c3_31_1
private theorem c3_31_m_32 : rangeCheck 0 32 f3_31 = true := concatenate 0 24 8 c3_31_m_24 c3_31_2
private theorem h3_31 : StepInput 31 p s2_31 d3_31 t3_31 s3_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_31_m_32 (by omega) (by omega)
private def d4_31 : Vec := f5Fixture 11 31 4
private def t4_31 : Vec := f5Fixture 12 31 4
private def s4_31 : Vec := f5Fixture 10 31 4
private def f4_31 : Nat → Bool := streamI 31 p s3_31 d4_31 t4_31 s4_31 colsGL
private theorem c4_31_0 : rangeCheck 0 12 f4_31 = true := by decide +kernel
private theorem c4_31_1 : rangeCheck 12 12 f4_31 = true := by decide +kernel
private theorem c4_31_2 : rangeCheck 24 8 f4_31 = true := by decide +kernel
private theorem c4_31_m_24 : rangeCheck 0 24 f4_31 = true := concatenate 0 12 12 c4_31_0 c4_31_1
private theorem c4_31_m_32 : rangeCheck 0 32 f4_31 = true := concatenate 0 24 8 c4_31_m_24 c4_31_2
private theorem h4_31 : StepInput 31 p s3_31 d4_31 t4_31 s4_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_31_m_32 (by omega) (by omega)
private def d5_31 : Vec := f5Fixture 11 31 5
private def t5_31 : Vec := f5Fixture 12 31 5
private def s5_31 : Vec := f5Fixture 10 31 5
private def f5_31 : Nat → Bool := streamI 31 p s4_31 d5_31 t5_31 s5_31 colsGL
private theorem c5_31_0 : rangeCheck 0 12 f5_31 = true := by decide +kernel
private theorem c5_31_1 : rangeCheck 12 12 f5_31 = true := by decide +kernel
private theorem c5_31_2 : rangeCheck 24 8 f5_31 = true := by decide +kernel
private theorem c5_31_m_24 : rangeCheck 0 24 f5_31 = true := concatenate 0 12 12 c5_31_0 c5_31_1
private theorem c5_31_m_32 : rangeCheck 0 32 f5_31 = true := concatenate 0 24 8 c5_31_m_24 c5_31_2
private theorem h5_31 : StepInput 31 p s4_31 d5_31 t5_31 s5_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_31_m_32 (by omega) (by omega)
private def d6_31 : Vec := f5Fixture 11 31 6
private def t6_31 : Vec := f5Fixture 12 31 6
private def s6_31 : Vec := f5Fixture 10 31 6
private def f6_31 : Nat → Bool := streamI 31 p s5_31 d6_31 t6_31 s6_31 colsG
private theorem c6_31_0 : rangeCheck 0 12 f6_31 = true := by decide +kernel
private theorem c6_31_1 : rangeCheck 12 12 f6_31 = true := by decide +kernel
private theorem c6_31_2 : rangeCheck 24 8 f6_31 = true := by decide +kernel
private theorem c6_31_m_24 : rangeCheck 0 24 f6_31 = true := concatenate 0 12 12 c6_31_0 c6_31_1
private theorem c6_31_m_32 : rangeCheck 0 32 f6_31 = true := concatenate 0 24 8 c6_31_m_24 c6_31_2
private theorem h6_31 : StepInput 31 p s5_31 d6_31 t6_31 s6_31 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_31_m_32 (by omega) (by omega)
private def d7_31 : Vec := f5Fixture 11 31 7
private def t7_31 : Vec := f5Fixture 12 31 7
private def s7_31 : Vec := f5Fixture 10 31 7
private def f7_31 : Nat → Bool := streamI 31 p s6_31 d7_31 t7_31 s7_31 colsGL
private theorem c7_31_0 : rangeCheck 0 12 f7_31 = true := by decide +kernel
private theorem c7_31_1 : rangeCheck 12 12 f7_31 = true := by decide +kernel
private theorem c7_31_2 : rangeCheck 24 8 f7_31 = true := by decide +kernel
private theorem c7_31_m_24 : rangeCheck 0 24 f7_31 = true := concatenate 0 12 12 c7_31_0 c7_31_1
private theorem c7_31_m_32 : rangeCheck 0 32 f7_31 = true := concatenate 0 24 8 c7_31_m_24 c7_31_2
private theorem h7_31 : StepInput 31 p s6_31 d7_31 t7_31 s7_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_31_m_32 (by omega) (by omega)
private def d8_31 : Vec := f5Fixture 11 31 8
private def t8_31 : Vec := f5Fixture 12 31 8
private def s8_31 : Vec := f5Fixture 10 31 8
private def f8_31 : Nat → Bool := streamI 31 p s7_31 d8_31 t8_31 s8_31 colsGL
private theorem c8_31_0 : rangeCheck 0 12 f8_31 = true := by decide +kernel
private theorem c8_31_1 : rangeCheck 12 12 f8_31 = true := by decide +kernel
private theorem c8_31_2 : rangeCheck 24 8 f8_31 = true := by decide +kernel
private theorem c8_31_m_24 : rangeCheck 0 24 f8_31 = true := concatenate 0 12 12 c8_31_0 c8_31_1
private theorem c8_31_m_32 : rangeCheck 0 32 f8_31 = true := concatenate 0 24 8 c8_31_m_24 c8_31_2
private theorem h8_31 : StepInput 31 p s7_31 d8_31 t8_31 s8_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_31_m_32 (by omega) (by omega)
private def d9_31 : Vec := f5Fixture 11 31 9
private def t9_31 : Vec := f5Fixture 12 31 9
private def s9_31 : Vec := f5Fixture 10 31 9
private def f9_31 : Nat → Bool := streamI 31 p s8_31 d9_31 t9_31 s9_31 colsGL
private theorem c9_31_0 : rangeCheck 0 12 f9_31 = true := by decide +kernel
private theorem c9_31_1 : rangeCheck 12 12 f9_31 = true := by decide +kernel
private theorem c9_31_2 : rangeCheck 24 8 f9_31 = true := by decide +kernel
private theorem c9_31_m_24 : rangeCheck 0 24 f9_31 = true := concatenate 0 12 12 c9_31_0 c9_31_1
private theorem c9_31_m_32 : rangeCheck 0 32 f9_31 = true := concatenate 0 24 8 c9_31_m_24 c9_31_2
private theorem h9_31 : StepInput 31 p s8_31 d9_31 t9_31 s9_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_31_m_32 (by omega) (by omega)
private def d10_31 : Vec := f5Fixture 11 31 10
private def t10_31 : Vec := f5Fixture 12 31 10
private def s10_31 : Vec := f5Fixture 10 31 10
private def f10_31 : Nat → Bool := streamI 31 p s9_31 d10_31 t10_31 s10_31 colsGL
private theorem c10_31_0 : rangeCheck 0 12 f10_31 = true := by decide +kernel
private theorem c10_31_1 : rangeCheck 12 12 f10_31 = true := by decide +kernel
private theorem c10_31_2 : rangeCheck 24 8 f10_31 = true := by decide +kernel
private theorem c10_31_m_24 : rangeCheck 0 24 f10_31 = true := concatenate 0 12 12 c10_31_0 c10_31_1
private theorem c10_31_m_32 : rangeCheck 0 32 f10_31 = true := concatenate 0 24 8 c10_31_m_24 c10_31_2
private theorem h10_31 : StepInput 31 p s9_31 d10_31 t10_31 s10_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_31_m_32 (by omega) (by omega)
private def d11_31 : Vec := f5Fixture 11 31 11
private def t11_31 : Vec := f5Fixture 12 31 11
private def s11_31 : Vec := f5Fixture 10 31 11
private def f11_31 : Nat → Bool := streamI 31 p s10_31 d11_31 t11_31 s11_31 cols0
private theorem c11_31_0 : rangeCheck 0 12 f11_31 = true := by decide +kernel
private theorem c11_31_1 : rangeCheck 12 12 f11_31 = true := by decide +kernel
private theorem c11_31_2 : rangeCheck 24 8 f11_31 = true := by decide +kernel
private theorem c11_31_m_24 : rangeCheck 0 24 f11_31 = true := concatenate 0 12 12 c11_31_0 c11_31_1
private theorem c11_31_m_32 : rangeCheck 0 32 f11_31 = true := concatenate 0 24 8 c11_31_m_24 c11_31_2
private theorem h11_31 : StepInput 31 p s10_31 d11_31 t11_31 s11_31 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_31_m_32 (by omega) (by omega)
private def sums_31 : Vec := f5Fixture 13 31 0
private theorem rr_31_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_31 sums_31) = true := by decide +kernel
private theorem rr_31_1 : rangeCheck 24 8 (fun z => rootRowOK z a s11_31 sums_31) = true := by decide +kernel
private theorem rr_31_m_32 : rangeCheck 0 32 (fun z => rootRowOK z a s11_31 sums_31) = true := concatenate 0 24 8 rr_31_0 rr_31_1
private theorem root_31 : rootRaw 31 p a s11_31 = 139681761954285342368224306044492834176 := by
  rw [root_rows 31 p a s11_31 sums_31 (fun z hz => checked_range rr_31_m_32 (by omega) (by omega))]; decide +kernel
private theorem rm_31_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_31.getD z 0)) = true := by decide +kernel
private theorem rm_31_1 : rangeCheck 24 8 (fun z => rowMaxOK z (s5_31.getD z 0)) = true := by decide +kernel
private theorem rm_31_m_32 : rangeCheck 0 32 (fun z => rowMaxOK z (s5_31.getD z 0)) = true := concatenate 0 24 8 rm_31_0 rm_31_1
private theorem lo6val_31 : lower6Raw 31 p s5_31 = f5PredLo6 31 := by decide +kernel
private theorem state5_31 : f5State5 31 = matrix 31 s5_31 := by
  have ok := setup67.down (by decide : 31 ≤ 67)
  have hp : WeightsCorrect 31 (bins 16 31) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 31 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 31 s0_31 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_31_m_32 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 31 ≤ 113) _ _ p s0_31 d1_31 t1_31 s1_31 colsGL hp hkGL h1_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s1_31 d2_31 t2_31 s2_31 colsGL hp hkGL h2_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s2_31 d3_31 t3_31 s3_31 colsGL hp hkGL h3_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s3_31 d4_31 t4_31 s4_31 colsGL hp hkGL h4_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s4_31 d5_31 t5_31 s5_31 colsGL hp hkGL h5_31]
theorem lower6_31 (pick : Nat → Nat) (hpick : ∀ z ≤ 31, pick z ≤ z) :
    round (sum (31 + 1) fun z => read (bins 16 31) 31 z * read (f5State5 31) z (pick z)) ≤ f5PredLo6 31 := by
  have ok := setup67.down (by decide : 31 ≤ 67)
  rw [state5_31]
  exact (lower6_bound p s5_31 ok.weights (fun z hz => checked_range rm_31_m_32 (by omega) (by omega)) pick hpick).trans_eq lo6val_31
theorem replay_31 : f5Inside 31 = f5Predicted 31 := by
  have ok := setup67.down (by decide : 31 ≤ 67)
  have hp : WeightsCorrect 31 (bins 16 31) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 31 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 31 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 31 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_31]
  rw [mat_step (by decide : 31 ≤ 113) _ _ p s5_31 d6_31 t6_31 s6_31 colsG hp hkG h6_31]; simp only [iterate]
  rw [mat_step (by decide : 31 ≤ 113) _ _ p s6_31 d7_31 t7_31 s7_31 colsGL hp hkGL h7_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s7_31 d8_31 t8_31 s8_31 colsGL hp hkGL h8_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s8_31 d9_31 t9_31 s9_31 colsGL hp hkGL h9_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s9_31 d10_31 t10_31 s10_31 colsGL hp hkGL h10_31,
      mat_step (by decide : 31 ≤ 113) _ _ p s10_31 d11_31 t11_31 s11_31 cols0 hp hk0 h11_31]
  exact ((root_correct p a s11_31 ok.weights ok.initial).trans root_31).trans (by decide +kernel)
private def u0_31 : Vec := f5Fixture 14 31 0
private theorem ust_31_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_31.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_31_1 : rangeCheck 24 8 (fun z => fastStartOK z (u0_31.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_31_m_32 : rangeCheck 0 32 (fun z => fastStartOK z (u0_31.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 8 ust_31_0 ust_31_1
private def ud1_31 : Vec := f5Fixture 15 31 1
private def ut1_31 : Vec := f5Fixture 16 31 1
private def u1_31 : Vec := f5Fixture 14 31 1
private def uf1_31 : Nat → Bool := streamI 31 p u0_31 ud1_31 ut1_31 u1_31 colsGL
private theorem uc1_31_0 : rangeCheck 0 12 uf1_31 = true := by decide +kernel
private theorem uc1_31_1 : rangeCheck 12 12 uf1_31 = true := by decide +kernel
private theorem uc1_31_2 : rangeCheck 24 8 uf1_31 = true := by decide +kernel
private theorem uc1_31_m_24 : rangeCheck 0 24 uf1_31 = true := concatenate 0 12 12 uc1_31_0 uc1_31_1
private theorem uc1_31_m_32 : rangeCheck 0 32 uf1_31 = true := concatenate 0 24 8 uc1_31_m_24 uc1_31_2
private theorem uh1_31 : StepInput 31 p u0_31 ud1_31 ut1_31 u1_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_31_m_32 (by omega) (by omega)
private def ud2_31 : Vec := f5Fixture 15 31 2
private def ut2_31 : Vec := f5Fixture 16 31 2
private def u2_31 : Vec := f5Fixture 14 31 2
private def uf2_31 : Nat → Bool := streamI 31 p u1_31 ud2_31 ut2_31 u2_31 colsGL
private theorem uc2_31_0 : rangeCheck 0 12 uf2_31 = true := by decide +kernel
private theorem uc2_31_1 : rangeCheck 12 12 uf2_31 = true := by decide +kernel
private theorem uc2_31_2 : rangeCheck 24 8 uf2_31 = true := by decide +kernel
private theorem uc2_31_m_24 : rangeCheck 0 24 uf2_31 = true := concatenate 0 12 12 uc2_31_0 uc2_31_1
private theorem uc2_31_m_32 : rangeCheck 0 32 uf2_31 = true := concatenate 0 24 8 uc2_31_m_24 uc2_31_2
private theorem uh2_31 : StepInput 31 p u1_31 ud2_31 ut2_31 u2_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_31_m_32 (by omega) (by omega)
private def ud3_31 : Vec := f5Fixture 15 31 3
private def ut3_31 : Vec := f5Fixture 16 31 3
private def u3_31 : Vec := f5Fixture 14 31 3
private def uf3_31 : Nat → Bool := streamI 31 p u2_31 ud3_31 ut3_31 u3_31 colsGL
private theorem uc3_31_0 : rangeCheck 0 12 uf3_31 = true := by decide +kernel
private theorem uc3_31_1 : rangeCheck 12 12 uf3_31 = true := by decide +kernel
private theorem uc3_31_2 : rangeCheck 24 8 uf3_31 = true := by decide +kernel
private theorem uc3_31_m_24 : rangeCheck 0 24 uf3_31 = true := concatenate 0 12 12 uc3_31_0 uc3_31_1
private theorem uc3_31_m_32 : rangeCheck 0 32 uf3_31 = true := concatenate 0 24 8 uc3_31_m_24 uc3_31_2
private theorem uh3_31 : StepInput 31 p u2_31 ud3_31 ut3_31 u3_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_31_m_32 (by omega) (by omega)
private def ud4_31 : Vec := f5Fixture 15 31 4
private def ut4_31 : Vec := f5Fixture 16 31 4
private def u4_31 : Vec := f5Fixture 14 31 4
private def uf4_31 : Nat → Bool := streamI 31 p u3_31 ud4_31 ut4_31 u4_31 colsGL
private theorem uc4_31_0 : rangeCheck 0 12 uf4_31 = true := by decide +kernel
private theorem uc4_31_1 : rangeCheck 12 12 uf4_31 = true := by decide +kernel
private theorem uc4_31_2 : rangeCheck 24 8 uf4_31 = true := by decide +kernel
private theorem uc4_31_m_24 : rangeCheck 0 24 uf4_31 = true := concatenate 0 12 12 uc4_31_0 uc4_31_1
private theorem uc4_31_m_32 : rangeCheck 0 32 uf4_31 = true := concatenate 0 24 8 uc4_31_m_24 uc4_31_2
private theorem uh4_31 : StepInput 31 p u3_31 ud4_31 ut4_31 u4_31 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_31_m_32 (by omega) (by omega)
private def ud5_31 : Vec := f5Fixture 15 31 5
private def ut5_31 : Vec := f5Fixture 16 31 5
private def u5_31 : Vec := f5Fixture 14 31 5
private def uf5_31 : Nat → Bool := streamI 31 p u4_31 ud5_31 ut5_31 u5_31 cols0
private theorem uc5_31_0 : rangeCheck 0 12 uf5_31 = true := by decide +kernel
private theorem uc5_31_1 : rangeCheck 12 12 uf5_31 = true := by decide +kernel
private theorem uc5_31_2 : rangeCheck 24 8 uf5_31 = true := by decide +kernel
private theorem uc5_31_m_24 : rangeCheck 0 24 uf5_31 = true := concatenate 0 12 12 uc5_31_0 uc5_31_1
private theorem uc5_31_m_32 : rangeCheck 0 32 uf5_31 = true := concatenate 0 24 8 uc5_31_m_24 uc5_31_2
private theorem uh5_31 : StepInput 31 p u4_31 ud5_31 ut5_31 u5_31 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_31_m_32 (by omega) (by omega)
private def usums_31 : Vec := f5Fixture 17 31 0
private theorem urr_31_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_31 usums_31) = true := by decide +kernel
private theorem urr_31_1 : rangeCheck 24 8 (fun z => rootRowOK z a u5_31 usums_31) = true := by decide +kernel
private theorem urr_31_m_32 : rangeCheck 0 32 (fun z => rootRowOK z a u5_31 usums_31) = true := concatenate 0 24 8 urr_31_0 urr_31_1
private theorem uroot_31 : rootRaw 31 p a u5_31 = 41151245878756116805425363756917247129726078526502229 := by
  rw [root_rows 31 p a u5_31 usums_31 (fun z hz => checked_range urr_31_m_32 (by omega) (by omega))]; decide +kernel
theorem upper6_31 : f5InUpper6 31 = f5PredUp6 31 := by
  have ok := setup67.down (by decide : 31 ≤ 67)
  have hp : WeightsCorrect 31 (bins 16 31) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 31 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 31 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 31 u0_31 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_31_m_32 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 31 ≤ 113) _ _ p u0_31 ud1_31 ut1_31 u1_31 colsGL hp hkGL uh1_31,
      mat_step (by decide : 31 ≤ 113) _ _ p u1_31 ud2_31 ut2_31 u2_31 colsGL hp hkGL uh2_31,
      mat_step (by decide : 31 ≤ 113) _ _ p u2_31 ud3_31 ut3_31 u3_31 colsGL hp hkGL uh3_31,
      mat_step (by decide : 31 ≤ 113) _ _ p u3_31 ud4_31 ut4_31 u4_31 colsGL hp hkGL uh4_31,
      mat_step (by decide : 31 ≤ 113) _ _ p u4_31 ud5_31 ut5_31 u5_31 cols0 hp hk0 uh5_31]
  exact ((root_correct p a u5_31 ok.weights ok.initial).trans uroot_31).trans (by decide +kernel)
end Q31

end ShrincsGolfCandidate.F5_2871.OccReplay0
