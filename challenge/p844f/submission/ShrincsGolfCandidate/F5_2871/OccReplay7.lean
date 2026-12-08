import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay7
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

section Q59
private def s0_59 : Vec := f5Fixture 10 59 0
private theorem st_59_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_59.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_59_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_59.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_59_2 : rangeCheck 48 12 (fun z => fastStartOK z (s0_59.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_59_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_59.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_59_0 st_59_1
private theorem st_59_m_60 : rangeCheck 0 60 (fun z => fastStartOK z (s0_59.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 12 st_59_m_48 st_59_2
private def d1_59 : Vec := f5Fixture 11 59 1
private def t1_59 : Vec := f5Fixture 12 59 1
private def s1_59 : Vec := f5Fixture 10 59 1
private def f1_59 : Nat → Bool := streamI 59 p s0_59 d1_59 t1_59 s1_59 colsGL
private theorem c1_59_0 : rangeCheck 0 12 f1_59 = true := by decide +kernel
private theorem c1_59_1 : rangeCheck 12 12 f1_59 = true := by decide +kernel
private theorem c1_59_2 : rangeCheck 24 12 f1_59 = true := by decide +kernel
private theorem c1_59_3 : rangeCheck 36 12 f1_59 = true := by decide +kernel
private theorem c1_59_4 : rangeCheck 48 12 f1_59 = true := by decide +kernel
private theorem c1_59_m_24 : rangeCheck 0 24 f1_59 = true := concatenate 0 12 12 c1_59_0 c1_59_1
private theorem c1_59_m_36 : rangeCheck 0 36 f1_59 = true := concatenate 0 24 12 c1_59_m_24 c1_59_2
private theorem c1_59_m_48 : rangeCheck 0 48 f1_59 = true := concatenate 0 36 12 c1_59_m_36 c1_59_3
private theorem c1_59_m_60 : rangeCheck 0 60 f1_59 = true := concatenate 0 48 12 c1_59_m_48 c1_59_4
private theorem h1_59 : StepInput 59 p s0_59 d1_59 t1_59 s1_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_59_m_60 (by omega) (by omega)
private def d2_59 : Vec := f5Fixture 11 59 2
private def t2_59 : Vec := f5Fixture 12 59 2
private def s2_59 : Vec := f5Fixture 10 59 2
private def f2_59 : Nat → Bool := streamI 59 p s1_59 d2_59 t2_59 s2_59 colsGL
private theorem c2_59_0 : rangeCheck 0 12 f2_59 = true := by decide +kernel
private theorem c2_59_1 : rangeCheck 12 12 f2_59 = true := by decide +kernel
private theorem c2_59_2 : rangeCheck 24 12 f2_59 = true := by decide +kernel
private theorem c2_59_3 : rangeCheck 36 12 f2_59 = true := by decide +kernel
private theorem c2_59_4 : rangeCheck 48 12 f2_59 = true := by decide +kernel
private theorem c2_59_m_24 : rangeCheck 0 24 f2_59 = true := concatenate 0 12 12 c2_59_0 c2_59_1
private theorem c2_59_m_36 : rangeCheck 0 36 f2_59 = true := concatenate 0 24 12 c2_59_m_24 c2_59_2
private theorem c2_59_m_48 : rangeCheck 0 48 f2_59 = true := concatenate 0 36 12 c2_59_m_36 c2_59_3
private theorem c2_59_m_60 : rangeCheck 0 60 f2_59 = true := concatenate 0 48 12 c2_59_m_48 c2_59_4
private theorem h2_59 : StepInput 59 p s1_59 d2_59 t2_59 s2_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_59_m_60 (by omega) (by omega)
private def d3_59 : Vec := f5Fixture 11 59 3
private def t3_59 : Vec := f5Fixture 12 59 3
private def s3_59 : Vec := f5Fixture 10 59 3
private def f3_59 : Nat → Bool := streamI 59 p s2_59 d3_59 t3_59 s3_59 colsGL
private theorem c3_59_0 : rangeCheck 0 12 f3_59 = true := by decide +kernel
private theorem c3_59_1 : rangeCheck 12 12 f3_59 = true := by decide +kernel
private theorem c3_59_2 : rangeCheck 24 12 f3_59 = true := by decide +kernel
private theorem c3_59_3 : rangeCheck 36 12 f3_59 = true := by decide +kernel
private theorem c3_59_4 : rangeCheck 48 12 f3_59 = true := by decide +kernel
private theorem c3_59_m_24 : rangeCheck 0 24 f3_59 = true := concatenate 0 12 12 c3_59_0 c3_59_1
private theorem c3_59_m_36 : rangeCheck 0 36 f3_59 = true := concatenate 0 24 12 c3_59_m_24 c3_59_2
private theorem c3_59_m_48 : rangeCheck 0 48 f3_59 = true := concatenate 0 36 12 c3_59_m_36 c3_59_3
private theorem c3_59_m_60 : rangeCheck 0 60 f3_59 = true := concatenate 0 48 12 c3_59_m_48 c3_59_4
private theorem h3_59 : StepInput 59 p s2_59 d3_59 t3_59 s3_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_59_m_60 (by omega) (by omega)
private def d4_59 : Vec := f5Fixture 11 59 4
private def t4_59 : Vec := f5Fixture 12 59 4
private def s4_59 : Vec := f5Fixture 10 59 4
private def f4_59 : Nat → Bool := streamI 59 p s3_59 d4_59 t4_59 s4_59 colsGL
private theorem c4_59_0 : rangeCheck 0 12 f4_59 = true := by decide +kernel
private theorem c4_59_1 : rangeCheck 12 12 f4_59 = true := by decide +kernel
private theorem c4_59_2 : rangeCheck 24 12 f4_59 = true := by decide +kernel
private theorem c4_59_3 : rangeCheck 36 12 f4_59 = true := by decide +kernel
private theorem c4_59_4 : rangeCheck 48 12 f4_59 = true := by decide +kernel
private theorem c4_59_m_24 : rangeCheck 0 24 f4_59 = true := concatenate 0 12 12 c4_59_0 c4_59_1
private theorem c4_59_m_36 : rangeCheck 0 36 f4_59 = true := concatenate 0 24 12 c4_59_m_24 c4_59_2
private theorem c4_59_m_48 : rangeCheck 0 48 f4_59 = true := concatenate 0 36 12 c4_59_m_36 c4_59_3
private theorem c4_59_m_60 : rangeCheck 0 60 f4_59 = true := concatenate 0 48 12 c4_59_m_48 c4_59_4
private theorem h4_59 : StepInput 59 p s3_59 d4_59 t4_59 s4_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_59_m_60 (by omega) (by omega)
private def d5_59 : Vec := f5Fixture 11 59 5
private def t5_59 : Vec := f5Fixture 12 59 5
private def s5_59 : Vec := f5Fixture 10 59 5
private def f5_59 : Nat → Bool := streamI 59 p s4_59 d5_59 t5_59 s5_59 colsGL
private theorem c5_59_0 : rangeCheck 0 12 f5_59 = true := by decide +kernel
private theorem c5_59_1 : rangeCheck 12 12 f5_59 = true := by decide +kernel
private theorem c5_59_2 : rangeCheck 24 12 f5_59 = true := by decide +kernel
private theorem c5_59_3 : rangeCheck 36 12 f5_59 = true := by decide +kernel
private theorem c5_59_4 : rangeCheck 48 12 f5_59 = true := by decide +kernel
private theorem c5_59_m_24 : rangeCheck 0 24 f5_59 = true := concatenate 0 12 12 c5_59_0 c5_59_1
private theorem c5_59_m_36 : rangeCheck 0 36 f5_59 = true := concatenate 0 24 12 c5_59_m_24 c5_59_2
private theorem c5_59_m_48 : rangeCheck 0 48 f5_59 = true := concatenate 0 36 12 c5_59_m_36 c5_59_3
private theorem c5_59_m_60 : rangeCheck 0 60 f5_59 = true := concatenate 0 48 12 c5_59_m_48 c5_59_4
private theorem h5_59 : StepInput 59 p s4_59 d5_59 t5_59 s5_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_59_m_60 (by omega) (by omega)
private def d6_59 : Vec := f5Fixture 11 59 6
private def t6_59 : Vec := f5Fixture 12 59 6
private def s6_59 : Vec := f5Fixture 10 59 6
private def f6_59 : Nat → Bool := streamI 59 p s5_59 d6_59 t6_59 s6_59 colsG
private theorem c6_59_0 : rangeCheck 0 12 f6_59 = true := by decide +kernel
private theorem c6_59_1 : rangeCheck 12 12 f6_59 = true := by decide +kernel
private theorem c6_59_2 : rangeCheck 24 12 f6_59 = true := by decide +kernel
private theorem c6_59_3 : rangeCheck 36 12 f6_59 = true := by decide +kernel
private theorem c6_59_4 : rangeCheck 48 12 f6_59 = true := by decide +kernel
private theorem c6_59_m_24 : rangeCheck 0 24 f6_59 = true := concatenate 0 12 12 c6_59_0 c6_59_1
private theorem c6_59_m_36 : rangeCheck 0 36 f6_59 = true := concatenate 0 24 12 c6_59_m_24 c6_59_2
private theorem c6_59_m_48 : rangeCheck 0 48 f6_59 = true := concatenate 0 36 12 c6_59_m_36 c6_59_3
private theorem c6_59_m_60 : rangeCheck 0 60 f6_59 = true := concatenate 0 48 12 c6_59_m_48 c6_59_4
private theorem h6_59 : StepInput 59 p s5_59 d6_59 t6_59 s6_59 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_59_m_60 (by omega) (by omega)
private def d7_59 : Vec := f5Fixture 11 59 7
private def t7_59 : Vec := f5Fixture 12 59 7
private def s7_59 : Vec := f5Fixture 10 59 7
private def f7_59 : Nat → Bool := streamI 59 p s6_59 d7_59 t7_59 s7_59 colsGL
private theorem c7_59_0 : rangeCheck 0 12 f7_59 = true := by decide +kernel
private theorem c7_59_1 : rangeCheck 12 12 f7_59 = true := by decide +kernel
private theorem c7_59_2 : rangeCheck 24 12 f7_59 = true := by decide +kernel
private theorem c7_59_3 : rangeCheck 36 12 f7_59 = true := by decide +kernel
private theorem c7_59_4 : rangeCheck 48 12 f7_59 = true := by decide +kernel
private theorem c7_59_m_24 : rangeCheck 0 24 f7_59 = true := concatenate 0 12 12 c7_59_0 c7_59_1
private theorem c7_59_m_36 : rangeCheck 0 36 f7_59 = true := concatenate 0 24 12 c7_59_m_24 c7_59_2
private theorem c7_59_m_48 : rangeCheck 0 48 f7_59 = true := concatenate 0 36 12 c7_59_m_36 c7_59_3
private theorem c7_59_m_60 : rangeCheck 0 60 f7_59 = true := concatenate 0 48 12 c7_59_m_48 c7_59_4
private theorem h7_59 : StepInput 59 p s6_59 d7_59 t7_59 s7_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_59_m_60 (by omega) (by omega)
private def d8_59 : Vec := f5Fixture 11 59 8
private def t8_59 : Vec := f5Fixture 12 59 8
private def s8_59 : Vec := f5Fixture 10 59 8
private def f8_59 : Nat → Bool := streamI 59 p s7_59 d8_59 t8_59 s8_59 colsGL
private theorem c8_59_0 : rangeCheck 0 12 f8_59 = true := by decide +kernel
private theorem c8_59_1 : rangeCheck 12 12 f8_59 = true := by decide +kernel
private theorem c8_59_2 : rangeCheck 24 12 f8_59 = true := by decide +kernel
private theorem c8_59_3 : rangeCheck 36 12 f8_59 = true := by decide +kernel
private theorem c8_59_4 : rangeCheck 48 12 f8_59 = true := by decide +kernel
private theorem c8_59_m_24 : rangeCheck 0 24 f8_59 = true := concatenate 0 12 12 c8_59_0 c8_59_1
private theorem c8_59_m_36 : rangeCheck 0 36 f8_59 = true := concatenate 0 24 12 c8_59_m_24 c8_59_2
private theorem c8_59_m_48 : rangeCheck 0 48 f8_59 = true := concatenate 0 36 12 c8_59_m_36 c8_59_3
private theorem c8_59_m_60 : rangeCheck 0 60 f8_59 = true := concatenate 0 48 12 c8_59_m_48 c8_59_4
private theorem h8_59 : StepInput 59 p s7_59 d8_59 t8_59 s8_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_59_m_60 (by omega) (by omega)
private def d9_59 : Vec := f5Fixture 11 59 9
private def t9_59 : Vec := f5Fixture 12 59 9
private def s9_59 : Vec := f5Fixture 10 59 9
private def f9_59 : Nat → Bool := streamI 59 p s8_59 d9_59 t9_59 s9_59 colsGL
private theorem c9_59_0 : rangeCheck 0 12 f9_59 = true := by decide +kernel
private theorem c9_59_1 : rangeCheck 12 12 f9_59 = true := by decide +kernel
private theorem c9_59_2 : rangeCheck 24 12 f9_59 = true := by decide +kernel
private theorem c9_59_3 : rangeCheck 36 12 f9_59 = true := by decide +kernel
private theorem c9_59_4 : rangeCheck 48 12 f9_59 = true := by decide +kernel
private theorem c9_59_m_24 : rangeCheck 0 24 f9_59 = true := concatenate 0 12 12 c9_59_0 c9_59_1
private theorem c9_59_m_36 : rangeCheck 0 36 f9_59 = true := concatenate 0 24 12 c9_59_m_24 c9_59_2
private theorem c9_59_m_48 : rangeCheck 0 48 f9_59 = true := concatenate 0 36 12 c9_59_m_36 c9_59_3
private theorem c9_59_m_60 : rangeCheck 0 60 f9_59 = true := concatenate 0 48 12 c9_59_m_48 c9_59_4
private theorem h9_59 : StepInput 59 p s8_59 d9_59 t9_59 s9_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_59_m_60 (by omega) (by omega)
private def d10_59 : Vec := f5Fixture 11 59 10
private def t10_59 : Vec := f5Fixture 12 59 10
private def s10_59 : Vec := f5Fixture 10 59 10
private def f10_59 : Nat → Bool := streamI 59 p s9_59 d10_59 t10_59 s10_59 colsGL
private theorem c10_59_0 : rangeCheck 0 12 f10_59 = true := by decide +kernel
private theorem c10_59_1 : rangeCheck 12 12 f10_59 = true := by decide +kernel
private theorem c10_59_2 : rangeCheck 24 12 f10_59 = true := by decide +kernel
private theorem c10_59_3 : rangeCheck 36 12 f10_59 = true := by decide +kernel
private theorem c10_59_4 : rangeCheck 48 12 f10_59 = true := by decide +kernel
private theorem c10_59_m_24 : rangeCheck 0 24 f10_59 = true := concatenate 0 12 12 c10_59_0 c10_59_1
private theorem c10_59_m_36 : rangeCheck 0 36 f10_59 = true := concatenate 0 24 12 c10_59_m_24 c10_59_2
private theorem c10_59_m_48 : rangeCheck 0 48 f10_59 = true := concatenate 0 36 12 c10_59_m_36 c10_59_3
private theorem c10_59_m_60 : rangeCheck 0 60 f10_59 = true := concatenate 0 48 12 c10_59_m_48 c10_59_4
private theorem h10_59 : StepInput 59 p s9_59 d10_59 t10_59 s10_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_59_m_60 (by omega) (by omega)
private def d11_59 : Vec := f5Fixture 11 59 11
private def t11_59 : Vec := f5Fixture 12 59 11
private def s11_59 : Vec := f5Fixture 10 59 11
private def f11_59 : Nat → Bool := streamI 59 p s10_59 d11_59 t11_59 s11_59 cols0
private theorem c11_59_0 : rangeCheck 0 12 f11_59 = true := by decide +kernel
private theorem c11_59_1 : rangeCheck 12 12 f11_59 = true := by decide +kernel
private theorem c11_59_2 : rangeCheck 24 12 f11_59 = true := by decide +kernel
private theorem c11_59_3 : rangeCheck 36 12 f11_59 = true := by decide +kernel
private theorem c11_59_4 : rangeCheck 48 12 f11_59 = true := by decide +kernel
private theorem c11_59_m_24 : rangeCheck 0 24 f11_59 = true := concatenate 0 12 12 c11_59_0 c11_59_1
private theorem c11_59_m_36 : rangeCheck 0 36 f11_59 = true := concatenate 0 24 12 c11_59_m_24 c11_59_2
private theorem c11_59_m_48 : rangeCheck 0 48 f11_59 = true := concatenate 0 36 12 c11_59_m_36 c11_59_3
private theorem c11_59_m_60 : rangeCheck 0 60 f11_59 = true := concatenate 0 48 12 c11_59_m_48 c11_59_4
private theorem h11_59 : StepInput 59 p s10_59 d11_59 t11_59 s11_59 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_59_m_60 (by omega) (by omega)
private def sums_59 : Vec := f5Fixture 13 59 0
private theorem rr_59_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_59 sums_59) = true := by decide +kernel
private theorem rr_59_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_59 sums_59) = true := by decide +kernel
private theorem rr_59_2 : rangeCheck 48 12 (fun z => rootRowOK z a s11_59 sums_59) = true := by decide +kernel
private theorem rr_59_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_59 sums_59) = true := concatenate 0 24 24 rr_59_0 rr_59_1
private theorem rr_59_m_60 : rangeCheck 0 60 (fun z => rootRowOK z a s11_59 sums_59) = true := concatenate 0 48 12 rr_59_m_48 rr_59_2
private theorem root_59 : rootRaw 59 p a s11_59 = 2166609598612725099586480594337759576954864 := by
  rw [root_rows 59 p a s11_59 sums_59 (fun z hz => checked_range rr_59_m_60 (by omega) (by omega))]; decide +kernel
private theorem rm_59_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_59.getD z 0)) = true := by decide +kernel
private theorem rm_59_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_59.getD z 0)) = true := by decide +kernel
private theorem rm_59_2 : rangeCheck 48 12 (fun z => rowMaxOK z (s5_59.getD z 0)) = true := by decide +kernel
private theorem rm_59_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_59.getD z 0)) = true := concatenate 0 24 24 rm_59_0 rm_59_1
private theorem rm_59_m_60 : rangeCheck 0 60 (fun z => rowMaxOK z (s5_59.getD z 0)) = true := concatenate 0 48 12 rm_59_m_48 rm_59_2
private theorem lo6val_59 : lower6Raw 59 p s5_59 = f5PredLo6 59 := by decide +kernel
private theorem state5_59 : f5State5 59 = matrix 59 s5_59 := by
  have ok := setup67.down (by decide : 59 ≤ 67)
  have hp : WeightsCorrect 59 (bins 16 59) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 59 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 59 s0_59 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_59_m_60 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 59 ≤ 113) _ _ p s0_59 d1_59 t1_59 s1_59 colsGL hp hkGL h1_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s1_59 d2_59 t2_59 s2_59 colsGL hp hkGL h2_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s2_59 d3_59 t3_59 s3_59 colsGL hp hkGL h3_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s3_59 d4_59 t4_59 s4_59 colsGL hp hkGL h4_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s4_59 d5_59 t5_59 s5_59 colsGL hp hkGL h5_59]
theorem lower6_59 (pick : Nat → Nat) (hpick : ∀ z ≤ 59, pick z ≤ z) :
    round (sum (59 + 1) fun z => read (bins 16 59) 59 z * read (f5State5 59) z (pick z)) ≤ f5PredLo6 59 := by
  have ok := setup67.down (by decide : 59 ≤ 67)
  rw [state5_59]
  exact (lower6_bound p s5_59 ok.weights (fun z hz => checked_range rm_59_m_60 (by omega) (by omega)) pick hpick).trans_eq lo6val_59
theorem replay_59 : f5Inside 59 = f5Predicted 59 := by
  have ok := setup67.down (by decide : 59 ≤ 67)
  have hp : WeightsCorrect 59 (bins 16 59) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 59 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 59 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 59 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_59]
  rw [mat_step (by decide : 59 ≤ 113) _ _ p s5_59 d6_59 t6_59 s6_59 colsG hp hkG h6_59]; simp only [iterate]
  rw [mat_step (by decide : 59 ≤ 113) _ _ p s6_59 d7_59 t7_59 s7_59 colsGL hp hkGL h7_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s7_59 d8_59 t8_59 s8_59 colsGL hp hkGL h8_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s8_59 d9_59 t9_59 s9_59 colsGL hp hkGL h9_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s9_59 d10_59 t10_59 s10_59 colsGL hp hkGL h10_59,
      mat_step (by decide : 59 ≤ 113) _ _ p s10_59 d11_59 t11_59 s11_59 cols0 hp hk0 h11_59]
  exact ((root_correct p a s11_59 ok.weights ok.initial).trans root_59).trans (by decide +kernel)
private def u0_59 : Vec := f5Fixture 14 59 0
private theorem ust_59_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_59.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_59_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_59.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_59_2 : rangeCheck 48 12 (fun z => fastStartOK z (u0_59.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_59_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_59.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_59_0 ust_59_1
private theorem ust_59_m_60 : rangeCheck 0 60 (fun z => fastStartOK z (u0_59.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 12 ust_59_m_48 ust_59_2
private def ud1_59 : Vec := f5Fixture 15 59 1
private def ut1_59 : Vec := f5Fixture 16 59 1
private def u1_59 : Vec := f5Fixture 14 59 1
private def uf1_59 : Nat → Bool := streamI 59 p u0_59 ud1_59 ut1_59 u1_59 colsGL
private theorem uc1_59_0 : rangeCheck 0 12 uf1_59 = true := by decide +kernel
private theorem uc1_59_1 : rangeCheck 12 12 uf1_59 = true := by decide +kernel
private theorem uc1_59_2 : rangeCheck 24 12 uf1_59 = true := by decide +kernel
private theorem uc1_59_3 : rangeCheck 36 12 uf1_59 = true := by decide +kernel
private theorem uc1_59_4 : rangeCheck 48 12 uf1_59 = true := by decide +kernel
private theorem uc1_59_m_24 : rangeCheck 0 24 uf1_59 = true := concatenate 0 12 12 uc1_59_0 uc1_59_1
private theorem uc1_59_m_36 : rangeCheck 0 36 uf1_59 = true := concatenate 0 24 12 uc1_59_m_24 uc1_59_2
private theorem uc1_59_m_48 : rangeCheck 0 48 uf1_59 = true := concatenate 0 36 12 uc1_59_m_36 uc1_59_3
private theorem uc1_59_m_60 : rangeCheck 0 60 uf1_59 = true := concatenate 0 48 12 uc1_59_m_48 uc1_59_4
private theorem uh1_59 : StepInput 59 p u0_59 ud1_59 ut1_59 u1_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_59_m_60 (by omega) (by omega)
private def ud2_59 : Vec := f5Fixture 15 59 2
private def ut2_59 : Vec := f5Fixture 16 59 2
private def u2_59 : Vec := f5Fixture 14 59 2
private def uf2_59 : Nat → Bool := streamI 59 p u1_59 ud2_59 ut2_59 u2_59 colsGL
private theorem uc2_59_0 : rangeCheck 0 12 uf2_59 = true := by decide +kernel
private theorem uc2_59_1 : rangeCheck 12 12 uf2_59 = true := by decide +kernel
private theorem uc2_59_2 : rangeCheck 24 12 uf2_59 = true := by decide +kernel
private theorem uc2_59_3 : rangeCheck 36 12 uf2_59 = true := by decide +kernel
private theorem uc2_59_4 : rangeCheck 48 12 uf2_59 = true := by decide +kernel
private theorem uc2_59_m_24 : rangeCheck 0 24 uf2_59 = true := concatenate 0 12 12 uc2_59_0 uc2_59_1
private theorem uc2_59_m_36 : rangeCheck 0 36 uf2_59 = true := concatenate 0 24 12 uc2_59_m_24 uc2_59_2
private theorem uc2_59_m_48 : rangeCheck 0 48 uf2_59 = true := concatenate 0 36 12 uc2_59_m_36 uc2_59_3
private theorem uc2_59_m_60 : rangeCheck 0 60 uf2_59 = true := concatenate 0 48 12 uc2_59_m_48 uc2_59_4
private theorem uh2_59 : StepInput 59 p u1_59 ud2_59 ut2_59 u2_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_59_m_60 (by omega) (by omega)
private def ud3_59 : Vec := f5Fixture 15 59 3
private def ut3_59 : Vec := f5Fixture 16 59 3
private def u3_59 : Vec := f5Fixture 14 59 3
private def uf3_59 : Nat → Bool := streamI 59 p u2_59 ud3_59 ut3_59 u3_59 colsGL
private theorem uc3_59_0 : rangeCheck 0 12 uf3_59 = true := by decide +kernel
private theorem uc3_59_1 : rangeCheck 12 12 uf3_59 = true := by decide +kernel
private theorem uc3_59_2 : rangeCheck 24 12 uf3_59 = true := by decide +kernel
private theorem uc3_59_3 : rangeCheck 36 12 uf3_59 = true := by decide +kernel
private theorem uc3_59_4 : rangeCheck 48 12 uf3_59 = true := by decide +kernel
private theorem uc3_59_m_24 : rangeCheck 0 24 uf3_59 = true := concatenate 0 12 12 uc3_59_0 uc3_59_1
private theorem uc3_59_m_36 : rangeCheck 0 36 uf3_59 = true := concatenate 0 24 12 uc3_59_m_24 uc3_59_2
private theorem uc3_59_m_48 : rangeCheck 0 48 uf3_59 = true := concatenate 0 36 12 uc3_59_m_36 uc3_59_3
private theorem uc3_59_m_60 : rangeCheck 0 60 uf3_59 = true := concatenate 0 48 12 uc3_59_m_48 uc3_59_4
private theorem uh3_59 : StepInput 59 p u2_59 ud3_59 ut3_59 u3_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_59_m_60 (by omega) (by omega)
private def ud4_59 : Vec := f5Fixture 15 59 4
private def ut4_59 : Vec := f5Fixture 16 59 4
private def u4_59 : Vec := f5Fixture 14 59 4
private def uf4_59 : Nat → Bool := streamI 59 p u3_59 ud4_59 ut4_59 u4_59 colsGL
private theorem uc4_59_0 : rangeCheck 0 12 uf4_59 = true := by decide +kernel
private theorem uc4_59_1 : rangeCheck 12 12 uf4_59 = true := by decide +kernel
private theorem uc4_59_2 : rangeCheck 24 12 uf4_59 = true := by decide +kernel
private theorem uc4_59_3 : rangeCheck 36 12 uf4_59 = true := by decide +kernel
private theorem uc4_59_4 : rangeCheck 48 12 uf4_59 = true := by decide +kernel
private theorem uc4_59_m_24 : rangeCheck 0 24 uf4_59 = true := concatenate 0 12 12 uc4_59_0 uc4_59_1
private theorem uc4_59_m_36 : rangeCheck 0 36 uf4_59 = true := concatenate 0 24 12 uc4_59_m_24 uc4_59_2
private theorem uc4_59_m_48 : rangeCheck 0 48 uf4_59 = true := concatenate 0 36 12 uc4_59_m_36 uc4_59_3
private theorem uc4_59_m_60 : rangeCheck 0 60 uf4_59 = true := concatenate 0 48 12 uc4_59_m_48 uc4_59_4
private theorem uh4_59 : StepInput 59 p u3_59 ud4_59 ut4_59 u4_59 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_59_m_60 (by omega) (by omega)
private def ud5_59 : Vec := f5Fixture 15 59 5
private def ut5_59 : Vec := f5Fixture 16 59 5
private def u5_59 : Vec := f5Fixture 14 59 5
private def uf5_59 : Nat → Bool := streamI 59 p u4_59 ud5_59 ut5_59 u5_59 cols0
private theorem uc5_59_0 : rangeCheck 0 12 uf5_59 = true := by decide +kernel
private theorem uc5_59_1 : rangeCheck 12 12 uf5_59 = true := by decide +kernel
private theorem uc5_59_2 : rangeCheck 24 12 uf5_59 = true := by decide +kernel
private theorem uc5_59_3 : rangeCheck 36 12 uf5_59 = true := by decide +kernel
private theorem uc5_59_4 : rangeCheck 48 12 uf5_59 = true := by decide +kernel
private theorem uc5_59_m_24 : rangeCheck 0 24 uf5_59 = true := concatenate 0 12 12 uc5_59_0 uc5_59_1
private theorem uc5_59_m_36 : rangeCheck 0 36 uf5_59 = true := concatenate 0 24 12 uc5_59_m_24 uc5_59_2
private theorem uc5_59_m_48 : rangeCheck 0 48 uf5_59 = true := concatenate 0 36 12 uc5_59_m_36 uc5_59_3
private theorem uc5_59_m_60 : rangeCheck 0 60 uf5_59 = true := concatenate 0 48 12 uc5_59_m_48 uc5_59_4
private theorem uh5_59 : StepInput 59 p u4_59 ud5_59 ut5_59 u5_59 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_59_m_60 (by omega) (by omega)
private def usums_59 : Vec := f5Fixture 17 59 0
private theorem urr_59_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_59 usums_59) = true := by decide +kernel
private theorem urr_59_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_59 usums_59) = true := by decide +kernel
private theorem urr_59_2 : rangeCheck 48 12 (fun z => rootRowOK z a u5_59 usums_59) = true := by decide +kernel
private theorem urr_59_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_59 usums_59) = true := concatenate 0 24 24 urr_59_0 urr_59_1
private theorem urr_59_m_60 : rangeCheck 0 60 (fun z => rootRowOK z a u5_59 usums_59) = true := concatenate 0 48 12 urr_59_m_48 urr_59_2
private theorem uroot_59 : rootRaw 59 p a u5_59 = 6788751143591930093297240890232649618671833082323695996 := by
  rw [root_rows 59 p a u5_59 usums_59 (fun z hz => checked_range urr_59_m_60 (by omega) (by omega))]; decide +kernel
theorem upper6_59 : f5InUpper6 59 = f5PredUp6 59 := by
  have ok := setup67.down (by decide : 59 ≤ 67)
  have hp : WeightsCorrect 59 (bins 16 59) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 59 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 59 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 59 u0_59 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_59_m_60 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 59 ≤ 113) _ _ p u0_59 ud1_59 ut1_59 u1_59 colsGL hp hkGL uh1_59,
      mat_step (by decide : 59 ≤ 113) _ _ p u1_59 ud2_59 ut2_59 u2_59 colsGL hp hkGL uh2_59,
      mat_step (by decide : 59 ≤ 113) _ _ p u2_59 ud3_59 ut3_59 u3_59 colsGL hp hkGL uh3_59,
      mat_step (by decide : 59 ≤ 113) _ _ p u3_59 ud4_59 ut4_59 u4_59 colsGL hp hkGL uh4_59,
      mat_step (by decide : 59 ≤ 113) _ _ p u4_59 ud5_59 ut5_59 u5_59 cols0 hp hk0 uh5_59]
  exact ((root_correct p a u5_59 ok.weights ok.initial).trans uroot_59).trans (by decide +kernel)
end Q59

section Q60
private def s0_60 : Vec := f5Fixture 10 60 0
private theorem st_60_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_60.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_60_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_60.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_60_2 : rangeCheck 48 13 (fun z => fastStartOK z (s0_60.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_60_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_60.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_60_0 st_60_1
private theorem st_60_m_61 : rangeCheck 0 61 (fun z => fastStartOK z (s0_60.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 13 st_60_m_48 st_60_2
private def d1_60 : Vec := f5Fixture 11 60 1
private def t1_60 : Vec := f5Fixture 12 60 1
private def s1_60 : Vec := f5Fixture 10 60 1
private def f1_60 : Nat → Bool := streamI 60 p s0_60 d1_60 t1_60 s1_60 colsGL
private theorem c1_60_0 : rangeCheck 0 12 f1_60 = true := by decide +kernel
private theorem c1_60_1 : rangeCheck 12 12 f1_60 = true := by decide +kernel
private theorem c1_60_2 : rangeCheck 24 12 f1_60 = true := by decide +kernel
private theorem c1_60_3 : rangeCheck 36 12 f1_60 = true := by decide +kernel
private theorem c1_60_4 : rangeCheck 48 12 f1_60 = true := by decide +kernel
private theorem c1_60_5 : rangeCheck 60 1 f1_60 = true := by decide +kernel
private theorem c1_60_m_24 : rangeCheck 0 24 f1_60 = true := concatenate 0 12 12 c1_60_0 c1_60_1
private theorem c1_60_m_36 : rangeCheck 0 36 f1_60 = true := concatenate 0 24 12 c1_60_m_24 c1_60_2
private theorem c1_60_m_48 : rangeCheck 0 48 f1_60 = true := concatenate 0 36 12 c1_60_m_36 c1_60_3
private theorem c1_60_m_60 : rangeCheck 0 60 f1_60 = true := concatenate 0 48 12 c1_60_m_48 c1_60_4
private theorem c1_60_m_61 : rangeCheck 0 61 f1_60 = true := concatenate 0 60 1 c1_60_m_60 c1_60_5
private theorem h1_60 : StepInput 60 p s0_60 d1_60 t1_60 s1_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_60_m_61 (by omega) (by omega)
private def d2_60 : Vec := f5Fixture 11 60 2
private def t2_60 : Vec := f5Fixture 12 60 2
private def s2_60 : Vec := f5Fixture 10 60 2
private def f2_60 : Nat → Bool := streamI 60 p s1_60 d2_60 t2_60 s2_60 colsGL
private theorem c2_60_0 : rangeCheck 0 12 f2_60 = true := by decide +kernel
private theorem c2_60_1 : rangeCheck 12 12 f2_60 = true := by decide +kernel
private theorem c2_60_2 : rangeCheck 24 12 f2_60 = true := by decide +kernel
private theorem c2_60_3 : rangeCheck 36 12 f2_60 = true := by decide +kernel
private theorem c2_60_4 : rangeCheck 48 12 f2_60 = true := by decide +kernel
private theorem c2_60_5 : rangeCheck 60 1 f2_60 = true := by decide +kernel
private theorem c2_60_m_24 : rangeCheck 0 24 f2_60 = true := concatenate 0 12 12 c2_60_0 c2_60_1
private theorem c2_60_m_36 : rangeCheck 0 36 f2_60 = true := concatenate 0 24 12 c2_60_m_24 c2_60_2
private theorem c2_60_m_48 : rangeCheck 0 48 f2_60 = true := concatenate 0 36 12 c2_60_m_36 c2_60_3
private theorem c2_60_m_60 : rangeCheck 0 60 f2_60 = true := concatenate 0 48 12 c2_60_m_48 c2_60_4
private theorem c2_60_m_61 : rangeCheck 0 61 f2_60 = true := concatenate 0 60 1 c2_60_m_60 c2_60_5
private theorem h2_60 : StepInput 60 p s1_60 d2_60 t2_60 s2_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_60_m_61 (by omega) (by omega)
private def d3_60 : Vec := f5Fixture 11 60 3
private def t3_60 : Vec := f5Fixture 12 60 3
private def s3_60 : Vec := f5Fixture 10 60 3
private def f3_60 : Nat → Bool := streamI 60 p s2_60 d3_60 t3_60 s3_60 colsGL
private theorem c3_60_0 : rangeCheck 0 12 f3_60 = true := by decide +kernel
private theorem c3_60_1 : rangeCheck 12 12 f3_60 = true := by decide +kernel
private theorem c3_60_2 : rangeCheck 24 12 f3_60 = true := by decide +kernel
private theorem c3_60_3 : rangeCheck 36 12 f3_60 = true := by decide +kernel
private theorem c3_60_4 : rangeCheck 48 12 f3_60 = true := by decide +kernel
private theorem c3_60_5 : rangeCheck 60 1 f3_60 = true := by decide +kernel
private theorem c3_60_m_24 : rangeCheck 0 24 f3_60 = true := concatenate 0 12 12 c3_60_0 c3_60_1
private theorem c3_60_m_36 : rangeCheck 0 36 f3_60 = true := concatenate 0 24 12 c3_60_m_24 c3_60_2
private theorem c3_60_m_48 : rangeCheck 0 48 f3_60 = true := concatenate 0 36 12 c3_60_m_36 c3_60_3
private theorem c3_60_m_60 : rangeCheck 0 60 f3_60 = true := concatenate 0 48 12 c3_60_m_48 c3_60_4
private theorem c3_60_m_61 : rangeCheck 0 61 f3_60 = true := concatenate 0 60 1 c3_60_m_60 c3_60_5
private theorem h3_60 : StepInput 60 p s2_60 d3_60 t3_60 s3_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_60_m_61 (by omega) (by omega)
private def d4_60 : Vec := f5Fixture 11 60 4
private def t4_60 : Vec := f5Fixture 12 60 4
private def s4_60 : Vec := f5Fixture 10 60 4
private def f4_60 : Nat → Bool := streamI 60 p s3_60 d4_60 t4_60 s4_60 colsGL
private theorem c4_60_0 : rangeCheck 0 12 f4_60 = true := by decide +kernel
private theorem c4_60_1 : rangeCheck 12 12 f4_60 = true := by decide +kernel
private theorem c4_60_2 : rangeCheck 24 12 f4_60 = true := by decide +kernel
private theorem c4_60_3 : rangeCheck 36 12 f4_60 = true := by decide +kernel
private theorem c4_60_4 : rangeCheck 48 12 f4_60 = true := by decide +kernel
private theorem c4_60_5 : rangeCheck 60 1 f4_60 = true := by decide +kernel
private theorem c4_60_m_24 : rangeCheck 0 24 f4_60 = true := concatenate 0 12 12 c4_60_0 c4_60_1
private theorem c4_60_m_36 : rangeCheck 0 36 f4_60 = true := concatenate 0 24 12 c4_60_m_24 c4_60_2
private theorem c4_60_m_48 : rangeCheck 0 48 f4_60 = true := concatenate 0 36 12 c4_60_m_36 c4_60_3
private theorem c4_60_m_60 : rangeCheck 0 60 f4_60 = true := concatenate 0 48 12 c4_60_m_48 c4_60_4
private theorem c4_60_m_61 : rangeCheck 0 61 f4_60 = true := concatenate 0 60 1 c4_60_m_60 c4_60_5
private theorem h4_60 : StepInput 60 p s3_60 d4_60 t4_60 s4_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_60_m_61 (by omega) (by omega)
private def d5_60 : Vec := f5Fixture 11 60 5
private def t5_60 : Vec := f5Fixture 12 60 5
private def s5_60 : Vec := f5Fixture 10 60 5
private def f5_60 : Nat → Bool := streamI 60 p s4_60 d5_60 t5_60 s5_60 colsGL
private theorem c5_60_0 : rangeCheck 0 12 f5_60 = true := by decide +kernel
private theorem c5_60_1 : rangeCheck 12 12 f5_60 = true := by decide +kernel
private theorem c5_60_2 : rangeCheck 24 12 f5_60 = true := by decide +kernel
private theorem c5_60_3 : rangeCheck 36 12 f5_60 = true := by decide +kernel
private theorem c5_60_4 : rangeCheck 48 12 f5_60 = true := by decide +kernel
private theorem c5_60_5 : rangeCheck 60 1 f5_60 = true := by decide +kernel
private theorem c5_60_m_24 : rangeCheck 0 24 f5_60 = true := concatenate 0 12 12 c5_60_0 c5_60_1
private theorem c5_60_m_36 : rangeCheck 0 36 f5_60 = true := concatenate 0 24 12 c5_60_m_24 c5_60_2
private theorem c5_60_m_48 : rangeCheck 0 48 f5_60 = true := concatenate 0 36 12 c5_60_m_36 c5_60_3
private theorem c5_60_m_60 : rangeCheck 0 60 f5_60 = true := concatenate 0 48 12 c5_60_m_48 c5_60_4
private theorem c5_60_m_61 : rangeCheck 0 61 f5_60 = true := concatenate 0 60 1 c5_60_m_60 c5_60_5
private theorem h5_60 : StepInput 60 p s4_60 d5_60 t5_60 s5_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_60_m_61 (by omega) (by omega)
private def d6_60 : Vec := f5Fixture 11 60 6
private def t6_60 : Vec := f5Fixture 12 60 6
private def s6_60 : Vec := f5Fixture 10 60 6
private def f6_60 : Nat → Bool := streamI 60 p s5_60 d6_60 t6_60 s6_60 colsG
private theorem c6_60_0 : rangeCheck 0 12 f6_60 = true := by decide +kernel
private theorem c6_60_1 : rangeCheck 12 12 f6_60 = true := by decide +kernel
private theorem c6_60_2 : rangeCheck 24 12 f6_60 = true := by decide +kernel
private theorem c6_60_3 : rangeCheck 36 12 f6_60 = true := by decide +kernel
private theorem c6_60_4 : rangeCheck 48 12 f6_60 = true := by decide +kernel
private theorem c6_60_5 : rangeCheck 60 1 f6_60 = true := by decide +kernel
private theorem c6_60_m_24 : rangeCheck 0 24 f6_60 = true := concatenate 0 12 12 c6_60_0 c6_60_1
private theorem c6_60_m_36 : rangeCheck 0 36 f6_60 = true := concatenate 0 24 12 c6_60_m_24 c6_60_2
private theorem c6_60_m_48 : rangeCheck 0 48 f6_60 = true := concatenate 0 36 12 c6_60_m_36 c6_60_3
private theorem c6_60_m_60 : rangeCheck 0 60 f6_60 = true := concatenate 0 48 12 c6_60_m_48 c6_60_4
private theorem c6_60_m_61 : rangeCheck 0 61 f6_60 = true := concatenate 0 60 1 c6_60_m_60 c6_60_5
private theorem h6_60 : StepInput 60 p s5_60 d6_60 t6_60 s6_60 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_60_m_61 (by omega) (by omega)
private def d7_60 : Vec := f5Fixture 11 60 7
private def t7_60 : Vec := f5Fixture 12 60 7
private def s7_60 : Vec := f5Fixture 10 60 7
private def f7_60 : Nat → Bool := streamI 60 p s6_60 d7_60 t7_60 s7_60 colsGL
private theorem c7_60_0 : rangeCheck 0 12 f7_60 = true := by decide +kernel
private theorem c7_60_1 : rangeCheck 12 12 f7_60 = true := by decide +kernel
private theorem c7_60_2 : rangeCheck 24 12 f7_60 = true := by decide +kernel
private theorem c7_60_3 : rangeCheck 36 12 f7_60 = true := by decide +kernel
private theorem c7_60_4 : rangeCheck 48 12 f7_60 = true := by decide +kernel
private theorem c7_60_5 : rangeCheck 60 1 f7_60 = true := by decide +kernel
private theorem c7_60_m_24 : rangeCheck 0 24 f7_60 = true := concatenate 0 12 12 c7_60_0 c7_60_1
private theorem c7_60_m_36 : rangeCheck 0 36 f7_60 = true := concatenate 0 24 12 c7_60_m_24 c7_60_2
private theorem c7_60_m_48 : rangeCheck 0 48 f7_60 = true := concatenate 0 36 12 c7_60_m_36 c7_60_3
private theorem c7_60_m_60 : rangeCheck 0 60 f7_60 = true := concatenate 0 48 12 c7_60_m_48 c7_60_4
private theorem c7_60_m_61 : rangeCheck 0 61 f7_60 = true := concatenate 0 60 1 c7_60_m_60 c7_60_5
private theorem h7_60 : StepInput 60 p s6_60 d7_60 t7_60 s7_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_60_m_61 (by omega) (by omega)
private def d8_60 : Vec := f5Fixture 11 60 8
private def t8_60 : Vec := f5Fixture 12 60 8
private def s8_60 : Vec := f5Fixture 10 60 8
private def f8_60 : Nat → Bool := streamI 60 p s7_60 d8_60 t8_60 s8_60 colsGL
private theorem c8_60_0 : rangeCheck 0 12 f8_60 = true := by decide +kernel
private theorem c8_60_1 : rangeCheck 12 12 f8_60 = true := by decide +kernel
private theorem c8_60_2 : rangeCheck 24 12 f8_60 = true := by decide +kernel
private theorem c8_60_3 : rangeCheck 36 12 f8_60 = true := by decide +kernel
private theorem c8_60_4 : rangeCheck 48 12 f8_60 = true := by decide +kernel
private theorem c8_60_5 : rangeCheck 60 1 f8_60 = true := by decide +kernel
private theorem c8_60_m_24 : rangeCheck 0 24 f8_60 = true := concatenate 0 12 12 c8_60_0 c8_60_1
private theorem c8_60_m_36 : rangeCheck 0 36 f8_60 = true := concatenate 0 24 12 c8_60_m_24 c8_60_2
private theorem c8_60_m_48 : rangeCheck 0 48 f8_60 = true := concatenate 0 36 12 c8_60_m_36 c8_60_3
private theorem c8_60_m_60 : rangeCheck 0 60 f8_60 = true := concatenate 0 48 12 c8_60_m_48 c8_60_4
private theorem c8_60_m_61 : rangeCheck 0 61 f8_60 = true := concatenate 0 60 1 c8_60_m_60 c8_60_5
private theorem h8_60 : StepInput 60 p s7_60 d8_60 t8_60 s8_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_60_m_61 (by omega) (by omega)
private def d9_60 : Vec := f5Fixture 11 60 9
private def t9_60 : Vec := f5Fixture 12 60 9
private def s9_60 : Vec := f5Fixture 10 60 9
private def f9_60 : Nat → Bool := streamI 60 p s8_60 d9_60 t9_60 s9_60 colsGL
private theorem c9_60_0 : rangeCheck 0 12 f9_60 = true := by decide +kernel
private theorem c9_60_1 : rangeCheck 12 12 f9_60 = true := by decide +kernel
private theorem c9_60_2 : rangeCheck 24 12 f9_60 = true := by decide +kernel
private theorem c9_60_3 : rangeCheck 36 12 f9_60 = true := by decide +kernel
private theorem c9_60_4 : rangeCheck 48 12 f9_60 = true := by decide +kernel
private theorem c9_60_5 : rangeCheck 60 1 f9_60 = true := by decide +kernel
private theorem c9_60_m_24 : rangeCheck 0 24 f9_60 = true := concatenate 0 12 12 c9_60_0 c9_60_1
private theorem c9_60_m_36 : rangeCheck 0 36 f9_60 = true := concatenate 0 24 12 c9_60_m_24 c9_60_2
private theorem c9_60_m_48 : rangeCheck 0 48 f9_60 = true := concatenate 0 36 12 c9_60_m_36 c9_60_3
private theorem c9_60_m_60 : rangeCheck 0 60 f9_60 = true := concatenate 0 48 12 c9_60_m_48 c9_60_4
private theorem c9_60_m_61 : rangeCheck 0 61 f9_60 = true := concatenate 0 60 1 c9_60_m_60 c9_60_5
private theorem h9_60 : StepInput 60 p s8_60 d9_60 t9_60 s9_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_60_m_61 (by omega) (by omega)
private def d10_60 : Vec := f5Fixture 11 60 10
private def t10_60 : Vec := f5Fixture 12 60 10
private def s10_60 : Vec := f5Fixture 10 60 10
private def f10_60 : Nat → Bool := streamI 60 p s9_60 d10_60 t10_60 s10_60 colsGL
private theorem c10_60_0 : rangeCheck 0 12 f10_60 = true := by decide +kernel
private theorem c10_60_1 : rangeCheck 12 12 f10_60 = true := by decide +kernel
private theorem c10_60_2 : rangeCheck 24 12 f10_60 = true := by decide +kernel
private theorem c10_60_3 : rangeCheck 36 12 f10_60 = true := by decide +kernel
private theorem c10_60_4 : rangeCheck 48 12 f10_60 = true := by decide +kernel
private theorem c10_60_5 : rangeCheck 60 1 f10_60 = true := by decide +kernel
private theorem c10_60_m_24 : rangeCheck 0 24 f10_60 = true := concatenate 0 12 12 c10_60_0 c10_60_1
private theorem c10_60_m_36 : rangeCheck 0 36 f10_60 = true := concatenate 0 24 12 c10_60_m_24 c10_60_2
private theorem c10_60_m_48 : rangeCheck 0 48 f10_60 = true := concatenate 0 36 12 c10_60_m_36 c10_60_3
private theorem c10_60_m_60 : rangeCheck 0 60 f10_60 = true := concatenate 0 48 12 c10_60_m_48 c10_60_4
private theorem c10_60_m_61 : rangeCheck 0 61 f10_60 = true := concatenate 0 60 1 c10_60_m_60 c10_60_5
private theorem h10_60 : StepInput 60 p s9_60 d10_60 t10_60 s10_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_60_m_61 (by omega) (by omega)
private def d11_60 : Vec := f5Fixture 11 60 11
private def t11_60 : Vec := f5Fixture 12 60 11
private def s11_60 : Vec := f5Fixture 10 60 11
private def f11_60 : Nat → Bool := streamI 60 p s10_60 d11_60 t11_60 s11_60 cols0
private theorem c11_60_0 : rangeCheck 0 12 f11_60 = true := by decide +kernel
private theorem c11_60_1 : rangeCheck 12 12 f11_60 = true := by decide +kernel
private theorem c11_60_2 : rangeCheck 24 12 f11_60 = true := by decide +kernel
private theorem c11_60_3 : rangeCheck 36 12 f11_60 = true := by decide +kernel
private theorem c11_60_4 : rangeCheck 48 12 f11_60 = true := by decide +kernel
private theorem c11_60_5 : rangeCheck 60 1 f11_60 = true := by decide +kernel
private theorem c11_60_m_24 : rangeCheck 0 24 f11_60 = true := concatenate 0 12 12 c11_60_0 c11_60_1
private theorem c11_60_m_36 : rangeCheck 0 36 f11_60 = true := concatenate 0 24 12 c11_60_m_24 c11_60_2
private theorem c11_60_m_48 : rangeCheck 0 48 f11_60 = true := concatenate 0 36 12 c11_60_m_36 c11_60_3
private theorem c11_60_m_60 : rangeCheck 0 60 f11_60 = true := concatenate 0 48 12 c11_60_m_48 c11_60_4
private theorem c11_60_m_61 : rangeCheck 0 61 f11_60 = true := concatenate 0 60 1 c11_60_m_60 c11_60_5
private theorem h11_60 : StepInput 60 p s10_60 d11_60 t11_60 s11_60 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_60_m_61 (by omega) (by omega)
private def sums_60 : Vec := f5Fixture 13 60 0
private theorem rr_60_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_60 sums_60) = true := by decide +kernel
private theorem rr_60_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_60 sums_60) = true := by decide +kernel
private theorem rr_60_2 : rangeCheck 48 13 (fun z => rootRowOK z a s11_60 sums_60) = true := by decide +kernel
private theorem rr_60_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_60 sums_60) = true := concatenate 0 24 24 rr_60_0 rr_60_1
private theorem rr_60_m_61 : rangeCheck 0 61 (fun z => rootRowOK z a s11_60 sums_60) = true := concatenate 0 48 13 rr_60_m_48 rr_60_2
private theorem root_60 : rootRaw 60 p a s11_60 = 2859160370415286200989837191156680002549730 := by
  rw [root_rows 60 p a s11_60 sums_60 (fun z hz => checked_range rr_60_m_61 (by omega) (by omega))]; decide +kernel
private theorem rm_60_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_60.getD z 0)) = true := by decide +kernel
private theorem rm_60_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_60.getD z 0)) = true := by decide +kernel
private theorem rm_60_2 : rangeCheck 48 13 (fun z => rowMaxOK z (s5_60.getD z 0)) = true := by decide +kernel
private theorem rm_60_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_60.getD z 0)) = true := concatenate 0 24 24 rm_60_0 rm_60_1
private theorem rm_60_m_61 : rangeCheck 0 61 (fun z => rowMaxOK z (s5_60.getD z 0)) = true := concatenate 0 48 13 rm_60_m_48 rm_60_2
private theorem lo6val_60 : lower6Raw 60 p s5_60 = f5PredLo6 60 := by decide +kernel
private theorem state5_60 : f5State5 60 = matrix 60 s5_60 := by
  have ok := setup67.down (by decide : 60 ≤ 67)
  have hp : WeightsCorrect 60 (bins 16 60) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 60 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 60 s0_60 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_60_m_61 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 60 ≤ 113) _ _ p s0_60 d1_60 t1_60 s1_60 colsGL hp hkGL h1_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s1_60 d2_60 t2_60 s2_60 colsGL hp hkGL h2_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s2_60 d3_60 t3_60 s3_60 colsGL hp hkGL h3_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s3_60 d4_60 t4_60 s4_60 colsGL hp hkGL h4_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s4_60 d5_60 t5_60 s5_60 colsGL hp hkGL h5_60]
theorem lower6_60 (pick : Nat → Nat) (hpick : ∀ z ≤ 60, pick z ≤ z) :
    round (sum (60 + 1) fun z => read (bins 16 60) 60 z * read (f5State5 60) z (pick z)) ≤ f5PredLo6 60 := by
  have ok := setup67.down (by decide : 60 ≤ 67)
  rw [state5_60]
  exact (lower6_bound p s5_60 ok.weights (fun z hz => checked_range rm_60_m_61 (by omega) (by omega)) pick hpick).trans_eq lo6val_60
theorem replay_60 : f5Inside 60 = f5Predicted 60 := by
  have ok := setup67.down (by decide : 60 ≤ 67)
  have hp : WeightsCorrect 60 (bins 16 60) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 60 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 60 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 60 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_60]
  rw [mat_step (by decide : 60 ≤ 113) _ _ p s5_60 d6_60 t6_60 s6_60 colsG hp hkG h6_60]; simp only [iterate]
  rw [mat_step (by decide : 60 ≤ 113) _ _ p s6_60 d7_60 t7_60 s7_60 colsGL hp hkGL h7_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s7_60 d8_60 t8_60 s8_60 colsGL hp hkGL h8_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s8_60 d9_60 t9_60 s9_60 colsGL hp hkGL h9_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s9_60 d10_60 t10_60 s10_60 colsGL hp hkGL h10_60,
      mat_step (by decide : 60 ≤ 113) _ _ p s10_60 d11_60 t11_60 s11_60 cols0 hp hk0 h11_60]
  exact ((root_correct p a s11_60 ok.weights ok.initial).trans root_60).trans (by decide +kernel)
private def u0_60 : Vec := f5Fixture 14 60 0
private theorem ust_60_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_60.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_60_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_60.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_60_2 : rangeCheck 48 13 (fun z => fastStartOK z (u0_60.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_60_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_60.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_60_0 ust_60_1
private theorem ust_60_m_61 : rangeCheck 0 61 (fun z => fastStartOK z (u0_60.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 13 ust_60_m_48 ust_60_2
private def ud1_60 : Vec := f5Fixture 15 60 1
private def ut1_60 : Vec := f5Fixture 16 60 1
private def u1_60 : Vec := f5Fixture 14 60 1
private def uf1_60 : Nat → Bool := streamI 60 p u0_60 ud1_60 ut1_60 u1_60 colsGL
private theorem uc1_60_0 : rangeCheck 0 12 uf1_60 = true := by decide +kernel
private theorem uc1_60_1 : rangeCheck 12 12 uf1_60 = true := by decide +kernel
private theorem uc1_60_2 : rangeCheck 24 12 uf1_60 = true := by decide +kernel
private theorem uc1_60_3 : rangeCheck 36 12 uf1_60 = true := by decide +kernel
private theorem uc1_60_4 : rangeCheck 48 12 uf1_60 = true := by decide +kernel
private theorem uc1_60_5 : rangeCheck 60 1 uf1_60 = true := by decide +kernel
private theorem uc1_60_m_24 : rangeCheck 0 24 uf1_60 = true := concatenate 0 12 12 uc1_60_0 uc1_60_1
private theorem uc1_60_m_36 : rangeCheck 0 36 uf1_60 = true := concatenate 0 24 12 uc1_60_m_24 uc1_60_2
private theorem uc1_60_m_48 : rangeCheck 0 48 uf1_60 = true := concatenate 0 36 12 uc1_60_m_36 uc1_60_3
private theorem uc1_60_m_60 : rangeCheck 0 60 uf1_60 = true := concatenate 0 48 12 uc1_60_m_48 uc1_60_4
private theorem uc1_60_m_61 : rangeCheck 0 61 uf1_60 = true := concatenate 0 60 1 uc1_60_m_60 uc1_60_5
private theorem uh1_60 : StepInput 60 p u0_60 ud1_60 ut1_60 u1_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_60_m_61 (by omega) (by omega)
private def ud2_60 : Vec := f5Fixture 15 60 2
private def ut2_60 : Vec := f5Fixture 16 60 2
private def u2_60 : Vec := f5Fixture 14 60 2
private def uf2_60 : Nat → Bool := streamI 60 p u1_60 ud2_60 ut2_60 u2_60 colsGL
private theorem uc2_60_0 : rangeCheck 0 12 uf2_60 = true := by decide +kernel
private theorem uc2_60_1 : rangeCheck 12 12 uf2_60 = true := by decide +kernel
private theorem uc2_60_2 : rangeCheck 24 12 uf2_60 = true := by decide +kernel
private theorem uc2_60_3 : rangeCheck 36 12 uf2_60 = true := by decide +kernel
private theorem uc2_60_4 : rangeCheck 48 12 uf2_60 = true := by decide +kernel
private theorem uc2_60_5 : rangeCheck 60 1 uf2_60 = true := by decide +kernel
private theorem uc2_60_m_24 : rangeCheck 0 24 uf2_60 = true := concatenate 0 12 12 uc2_60_0 uc2_60_1
private theorem uc2_60_m_36 : rangeCheck 0 36 uf2_60 = true := concatenate 0 24 12 uc2_60_m_24 uc2_60_2
private theorem uc2_60_m_48 : rangeCheck 0 48 uf2_60 = true := concatenate 0 36 12 uc2_60_m_36 uc2_60_3
private theorem uc2_60_m_60 : rangeCheck 0 60 uf2_60 = true := concatenate 0 48 12 uc2_60_m_48 uc2_60_4
private theorem uc2_60_m_61 : rangeCheck 0 61 uf2_60 = true := concatenate 0 60 1 uc2_60_m_60 uc2_60_5
private theorem uh2_60 : StepInput 60 p u1_60 ud2_60 ut2_60 u2_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_60_m_61 (by omega) (by omega)
private def ud3_60 : Vec := f5Fixture 15 60 3
private def ut3_60 : Vec := f5Fixture 16 60 3
private def u3_60 : Vec := f5Fixture 14 60 3
private def uf3_60 : Nat → Bool := streamI 60 p u2_60 ud3_60 ut3_60 u3_60 colsGL
private theorem uc3_60_0 : rangeCheck 0 12 uf3_60 = true := by decide +kernel
private theorem uc3_60_1 : rangeCheck 12 12 uf3_60 = true := by decide +kernel
private theorem uc3_60_2 : rangeCheck 24 12 uf3_60 = true := by decide +kernel
private theorem uc3_60_3 : rangeCheck 36 12 uf3_60 = true := by decide +kernel
private theorem uc3_60_4 : rangeCheck 48 12 uf3_60 = true := by decide +kernel
private theorem uc3_60_5 : rangeCheck 60 1 uf3_60 = true := by decide +kernel
private theorem uc3_60_m_24 : rangeCheck 0 24 uf3_60 = true := concatenate 0 12 12 uc3_60_0 uc3_60_1
private theorem uc3_60_m_36 : rangeCheck 0 36 uf3_60 = true := concatenate 0 24 12 uc3_60_m_24 uc3_60_2
private theorem uc3_60_m_48 : rangeCheck 0 48 uf3_60 = true := concatenate 0 36 12 uc3_60_m_36 uc3_60_3
private theorem uc3_60_m_60 : rangeCheck 0 60 uf3_60 = true := concatenate 0 48 12 uc3_60_m_48 uc3_60_4
private theorem uc3_60_m_61 : rangeCheck 0 61 uf3_60 = true := concatenate 0 60 1 uc3_60_m_60 uc3_60_5
private theorem uh3_60 : StepInput 60 p u2_60 ud3_60 ut3_60 u3_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_60_m_61 (by omega) (by omega)
private def ud4_60 : Vec := f5Fixture 15 60 4
private def ut4_60 : Vec := f5Fixture 16 60 4
private def u4_60 : Vec := f5Fixture 14 60 4
private def uf4_60 : Nat → Bool := streamI 60 p u3_60 ud4_60 ut4_60 u4_60 colsGL
private theorem uc4_60_0 : rangeCheck 0 12 uf4_60 = true := by decide +kernel
private theorem uc4_60_1 : rangeCheck 12 12 uf4_60 = true := by decide +kernel
private theorem uc4_60_2 : rangeCheck 24 12 uf4_60 = true := by decide +kernel
private theorem uc4_60_3 : rangeCheck 36 12 uf4_60 = true := by decide +kernel
private theorem uc4_60_4 : rangeCheck 48 12 uf4_60 = true := by decide +kernel
private theorem uc4_60_5 : rangeCheck 60 1 uf4_60 = true := by decide +kernel
private theorem uc4_60_m_24 : rangeCheck 0 24 uf4_60 = true := concatenate 0 12 12 uc4_60_0 uc4_60_1
private theorem uc4_60_m_36 : rangeCheck 0 36 uf4_60 = true := concatenate 0 24 12 uc4_60_m_24 uc4_60_2
private theorem uc4_60_m_48 : rangeCheck 0 48 uf4_60 = true := concatenate 0 36 12 uc4_60_m_36 uc4_60_3
private theorem uc4_60_m_60 : rangeCheck 0 60 uf4_60 = true := concatenate 0 48 12 uc4_60_m_48 uc4_60_4
private theorem uc4_60_m_61 : rangeCheck 0 61 uf4_60 = true := concatenate 0 60 1 uc4_60_m_60 uc4_60_5
private theorem uh4_60 : StepInput 60 p u3_60 ud4_60 ut4_60 u4_60 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_60_m_61 (by omega) (by omega)
private def ud5_60 : Vec := f5Fixture 15 60 5
private def ut5_60 : Vec := f5Fixture 16 60 5
private def u5_60 : Vec := f5Fixture 14 60 5
private def uf5_60 : Nat → Bool := streamI 60 p u4_60 ud5_60 ut5_60 u5_60 cols0
private theorem uc5_60_0 : rangeCheck 0 12 uf5_60 = true := by decide +kernel
private theorem uc5_60_1 : rangeCheck 12 12 uf5_60 = true := by decide +kernel
private theorem uc5_60_2 : rangeCheck 24 12 uf5_60 = true := by decide +kernel
private theorem uc5_60_3 : rangeCheck 36 12 uf5_60 = true := by decide +kernel
private theorem uc5_60_4 : rangeCheck 48 12 uf5_60 = true := by decide +kernel
private theorem uc5_60_5 : rangeCheck 60 1 uf5_60 = true := by decide +kernel
private theorem uc5_60_m_24 : rangeCheck 0 24 uf5_60 = true := concatenate 0 12 12 uc5_60_0 uc5_60_1
private theorem uc5_60_m_36 : rangeCheck 0 36 uf5_60 = true := concatenate 0 24 12 uc5_60_m_24 uc5_60_2
private theorem uc5_60_m_48 : rangeCheck 0 48 uf5_60 = true := concatenate 0 36 12 uc5_60_m_36 uc5_60_3
private theorem uc5_60_m_60 : rangeCheck 0 60 uf5_60 = true := concatenate 0 48 12 uc5_60_m_48 uc5_60_4
private theorem uc5_60_m_61 : rangeCheck 0 61 uf5_60 = true := concatenate 0 60 1 uc5_60_m_60 uc5_60_5
private theorem uh5_60 : StepInput 60 p u4_60 ud5_60 ut5_60 u5_60 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_60_m_61 (by omega) (by omega)
private def usums_60 : Vec := f5Fixture 17 60 0
private theorem urr_60_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_60 usums_60) = true := by decide +kernel
private theorem urr_60_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_60 usums_60) = true := by decide +kernel
private theorem urr_60_2 : rangeCheck 48 13 (fun z => rootRowOK z a u5_60 usums_60) = true := by decide +kernel
private theorem urr_60_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_60 usums_60) = true := concatenate 0 24 24 urr_60_0 urr_60_1
private theorem urr_60_m_61 : rangeCheck 0 61 (fun z => rootRowOK z a u5_60 usums_60) = true := concatenate 0 48 13 urr_60_m_48 urr_60_2
private theorem uroot_60 : rootRaw 60 p a u5_60 = 7845477736019838750148884035304815423494403859341719549 := by
  rw [root_rows 60 p a u5_60 usums_60 (fun z hz => checked_range urr_60_m_61 (by omega) (by omega))]; decide +kernel
theorem upper6_60 : f5InUpper6 60 = f5PredUp6 60 := by
  have ok := setup67.down (by decide : 60 ≤ 67)
  have hp : WeightsCorrect 60 (bins 16 60) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 60 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 60 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 60 u0_60 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_60_m_61 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 60 ≤ 113) _ _ p u0_60 ud1_60 ut1_60 u1_60 colsGL hp hkGL uh1_60,
      mat_step (by decide : 60 ≤ 113) _ _ p u1_60 ud2_60 ut2_60 u2_60 colsGL hp hkGL uh2_60,
      mat_step (by decide : 60 ≤ 113) _ _ p u2_60 ud3_60 ut3_60 u3_60 colsGL hp hkGL uh3_60,
      mat_step (by decide : 60 ≤ 113) _ _ p u3_60 ud4_60 ut4_60 u4_60 colsGL hp hkGL uh4_60,
      mat_step (by decide : 60 ≤ 113) _ _ p u4_60 ud5_60 ut5_60 u5_60 cols0 hp hk0 uh5_60]
  exact ((root_correct p a u5_60 ok.weights ok.initial).trans uroot_60).trans (by decide +kernel)
end Q60

end ShrincsGolfCandidate.F5_2871.OccReplay7
