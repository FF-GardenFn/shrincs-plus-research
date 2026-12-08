import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay6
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

section Q57
private def s0_57 : Vec := f5Fixture 10 57 0
private theorem st_57_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_57.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_57_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_57.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_57_2 : rangeCheck 48 10 (fun z => fastStartOK z (s0_57.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_57_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_57.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_57_0 st_57_1
private theorem st_57_m_58 : rangeCheck 0 58 (fun z => fastStartOK z (s0_57.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 10 st_57_m_48 st_57_2
private def d1_57 : Vec := f5Fixture 11 57 1
private def t1_57 : Vec := f5Fixture 12 57 1
private def s1_57 : Vec := f5Fixture 10 57 1
private def f1_57 : Nat → Bool := streamI 57 p s0_57 d1_57 t1_57 s1_57 colsGL
private theorem c1_57_0 : rangeCheck 0 12 f1_57 = true := by decide +kernel
private theorem c1_57_1 : rangeCheck 12 12 f1_57 = true := by decide +kernel
private theorem c1_57_2 : rangeCheck 24 12 f1_57 = true := by decide +kernel
private theorem c1_57_3 : rangeCheck 36 12 f1_57 = true := by decide +kernel
private theorem c1_57_4 : rangeCheck 48 10 f1_57 = true := by decide +kernel
private theorem c1_57_m_24 : rangeCheck 0 24 f1_57 = true := concatenate 0 12 12 c1_57_0 c1_57_1
private theorem c1_57_m_36 : rangeCheck 0 36 f1_57 = true := concatenate 0 24 12 c1_57_m_24 c1_57_2
private theorem c1_57_m_48 : rangeCheck 0 48 f1_57 = true := concatenate 0 36 12 c1_57_m_36 c1_57_3
private theorem c1_57_m_58 : rangeCheck 0 58 f1_57 = true := concatenate 0 48 10 c1_57_m_48 c1_57_4
private theorem h1_57 : StepInput 57 p s0_57 d1_57 t1_57 s1_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_57_m_58 (by omega) (by omega)
private def d2_57 : Vec := f5Fixture 11 57 2
private def t2_57 : Vec := f5Fixture 12 57 2
private def s2_57 : Vec := f5Fixture 10 57 2
private def f2_57 : Nat → Bool := streamI 57 p s1_57 d2_57 t2_57 s2_57 colsGL
private theorem c2_57_0 : rangeCheck 0 12 f2_57 = true := by decide +kernel
private theorem c2_57_1 : rangeCheck 12 12 f2_57 = true := by decide +kernel
private theorem c2_57_2 : rangeCheck 24 12 f2_57 = true := by decide +kernel
private theorem c2_57_3 : rangeCheck 36 12 f2_57 = true := by decide +kernel
private theorem c2_57_4 : rangeCheck 48 10 f2_57 = true := by decide +kernel
private theorem c2_57_m_24 : rangeCheck 0 24 f2_57 = true := concatenate 0 12 12 c2_57_0 c2_57_1
private theorem c2_57_m_36 : rangeCheck 0 36 f2_57 = true := concatenate 0 24 12 c2_57_m_24 c2_57_2
private theorem c2_57_m_48 : rangeCheck 0 48 f2_57 = true := concatenate 0 36 12 c2_57_m_36 c2_57_3
private theorem c2_57_m_58 : rangeCheck 0 58 f2_57 = true := concatenate 0 48 10 c2_57_m_48 c2_57_4
private theorem h2_57 : StepInput 57 p s1_57 d2_57 t2_57 s2_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_57_m_58 (by omega) (by omega)
private def d3_57 : Vec := f5Fixture 11 57 3
private def t3_57 : Vec := f5Fixture 12 57 3
private def s3_57 : Vec := f5Fixture 10 57 3
private def f3_57 : Nat → Bool := streamI 57 p s2_57 d3_57 t3_57 s3_57 colsGL
private theorem c3_57_0 : rangeCheck 0 12 f3_57 = true := by decide +kernel
private theorem c3_57_1 : rangeCheck 12 12 f3_57 = true := by decide +kernel
private theorem c3_57_2 : rangeCheck 24 12 f3_57 = true := by decide +kernel
private theorem c3_57_3 : rangeCheck 36 12 f3_57 = true := by decide +kernel
private theorem c3_57_4 : rangeCheck 48 10 f3_57 = true := by decide +kernel
private theorem c3_57_m_24 : rangeCheck 0 24 f3_57 = true := concatenate 0 12 12 c3_57_0 c3_57_1
private theorem c3_57_m_36 : rangeCheck 0 36 f3_57 = true := concatenate 0 24 12 c3_57_m_24 c3_57_2
private theorem c3_57_m_48 : rangeCheck 0 48 f3_57 = true := concatenate 0 36 12 c3_57_m_36 c3_57_3
private theorem c3_57_m_58 : rangeCheck 0 58 f3_57 = true := concatenate 0 48 10 c3_57_m_48 c3_57_4
private theorem h3_57 : StepInput 57 p s2_57 d3_57 t3_57 s3_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_57_m_58 (by omega) (by omega)
private def d4_57 : Vec := f5Fixture 11 57 4
private def t4_57 : Vec := f5Fixture 12 57 4
private def s4_57 : Vec := f5Fixture 10 57 4
private def f4_57 : Nat → Bool := streamI 57 p s3_57 d4_57 t4_57 s4_57 colsGL
private theorem c4_57_0 : rangeCheck 0 12 f4_57 = true := by decide +kernel
private theorem c4_57_1 : rangeCheck 12 12 f4_57 = true := by decide +kernel
private theorem c4_57_2 : rangeCheck 24 12 f4_57 = true := by decide +kernel
private theorem c4_57_3 : rangeCheck 36 12 f4_57 = true := by decide +kernel
private theorem c4_57_4 : rangeCheck 48 10 f4_57 = true := by decide +kernel
private theorem c4_57_m_24 : rangeCheck 0 24 f4_57 = true := concatenate 0 12 12 c4_57_0 c4_57_1
private theorem c4_57_m_36 : rangeCheck 0 36 f4_57 = true := concatenate 0 24 12 c4_57_m_24 c4_57_2
private theorem c4_57_m_48 : rangeCheck 0 48 f4_57 = true := concatenate 0 36 12 c4_57_m_36 c4_57_3
private theorem c4_57_m_58 : rangeCheck 0 58 f4_57 = true := concatenate 0 48 10 c4_57_m_48 c4_57_4
private theorem h4_57 : StepInput 57 p s3_57 d4_57 t4_57 s4_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_57_m_58 (by omega) (by omega)
private def d5_57 : Vec := f5Fixture 11 57 5
private def t5_57 : Vec := f5Fixture 12 57 5
private def s5_57 : Vec := f5Fixture 10 57 5
private def f5_57 : Nat → Bool := streamI 57 p s4_57 d5_57 t5_57 s5_57 colsGL
private theorem c5_57_0 : rangeCheck 0 12 f5_57 = true := by decide +kernel
private theorem c5_57_1 : rangeCheck 12 12 f5_57 = true := by decide +kernel
private theorem c5_57_2 : rangeCheck 24 12 f5_57 = true := by decide +kernel
private theorem c5_57_3 : rangeCheck 36 12 f5_57 = true := by decide +kernel
private theorem c5_57_4 : rangeCheck 48 10 f5_57 = true := by decide +kernel
private theorem c5_57_m_24 : rangeCheck 0 24 f5_57 = true := concatenate 0 12 12 c5_57_0 c5_57_1
private theorem c5_57_m_36 : rangeCheck 0 36 f5_57 = true := concatenate 0 24 12 c5_57_m_24 c5_57_2
private theorem c5_57_m_48 : rangeCheck 0 48 f5_57 = true := concatenate 0 36 12 c5_57_m_36 c5_57_3
private theorem c5_57_m_58 : rangeCheck 0 58 f5_57 = true := concatenate 0 48 10 c5_57_m_48 c5_57_4
private theorem h5_57 : StepInput 57 p s4_57 d5_57 t5_57 s5_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_57_m_58 (by omega) (by omega)
private def d6_57 : Vec := f5Fixture 11 57 6
private def t6_57 : Vec := f5Fixture 12 57 6
private def s6_57 : Vec := f5Fixture 10 57 6
private def f6_57 : Nat → Bool := streamI 57 p s5_57 d6_57 t6_57 s6_57 colsG
private theorem c6_57_0 : rangeCheck 0 12 f6_57 = true := by decide +kernel
private theorem c6_57_1 : rangeCheck 12 12 f6_57 = true := by decide +kernel
private theorem c6_57_2 : rangeCheck 24 12 f6_57 = true := by decide +kernel
private theorem c6_57_3 : rangeCheck 36 12 f6_57 = true := by decide +kernel
private theorem c6_57_4 : rangeCheck 48 10 f6_57 = true := by decide +kernel
private theorem c6_57_m_24 : rangeCheck 0 24 f6_57 = true := concatenate 0 12 12 c6_57_0 c6_57_1
private theorem c6_57_m_36 : rangeCheck 0 36 f6_57 = true := concatenate 0 24 12 c6_57_m_24 c6_57_2
private theorem c6_57_m_48 : rangeCheck 0 48 f6_57 = true := concatenate 0 36 12 c6_57_m_36 c6_57_3
private theorem c6_57_m_58 : rangeCheck 0 58 f6_57 = true := concatenate 0 48 10 c6_57_m_48 c6_57_4
private theorem h6_57 : StepInput 57 p s5_57 d6_57 t6_57 s6_57 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_57_m_58 (by omega) (by omega)
private def d7_57 : Vec := f5Fixture 11 57 7
private def t7_57 : Vec := f5Fixture 12 57 7
private def s7_57 : Vec := f5Fixture 10 57 7
private def f7_57 : Nat → Bool := streamI 57 p s6_57 d7_57 t7_57 s7_57 colsGL
private theorem c7_57_0 : rangeCheck 0 12 f7_57 = true := by decide +kernel
private theorem c7_57_1 : rangeCheck 12 12 f7_57 = true := by decide +kernel
private theorem c7_57_2 : rangeCheck 24 12 f7_57 = true := by decide +kernel
private theorem c7_57_3 : rangeCheck 36 12 f7_57 = true := by decide +kernel
private theorem c7_57_4 : rangeCheck 48 10 f7_57 = true := by decide +kernel
private theorem c7_57_m_24 : rangeCheck 0 24 f7_57 = true := concatenate 0 12 12 c7_57_0 c7_57_1
private theorem c7_57_m_36 : rangeCheck 0 36 f7_57 = true := concatenate 0 24 12 c7_57_m_24 c7_57_2
private theorem c7_57_m_48 : rangeCheck 0 48 f7_57 = true := concatenate 0 36 12 c7_57_m_36 c7_57_3
private theorem c7_57_m_58 : rangeCheck 0 58 f7_57 = true := concatenate 0 48 10 c7_57_m_48 c7_57_4
private theorem h7_57 : StepInput 57 p s6_57 d7_57 t7_57 s7_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_57_m_58 (by omega) (by omega)
private def d8_57 : Vec := f5Fixture 11 57 8
private def t8_57 : Vec := f5Fixture 12 57 8
private def s8_57 : Vec := f5Fixture 10 57 8
private def f8_57 : Nat → Bool := streamI 57 p s7_57 d8_57 t8_57 s8_57 colsGL
private theorem c8_57_0 : rangeCheck 0 12 f8_57 = true := by decide +kernel
private theorem c8_57_1 : rangeCheck 12 12 f8_57 = true := by decide +kernel
private theorem c8_57_2 : rangeCheck 24 12 f8_57 = true := by decide +kernel
private theorem c8_57_3 : rangeCheck 36 12 f8_57 = true := by decide +kernel
private theorem c8_57_4 : rangeCheck 48 10 f8_57 = true := by decide +kernel
private theorem c8_57_m_24 : rangeCheck 0 24 f8_57 = true := concatenate 0 12 12 c8_57_0 c8_57_1
private theorem c8_57_m_36 : rangeCheck 0 36 f8_57 = true := concatenate 0 24 12 c8_57_m_24 c8_57_2
private theorem c8_57_m_48 : rangeCheck 0 48 f8_57 = true := concatenate 0 36 12 c8_57_m_36 c8_57_3
private theorem c8_57_m_58 : rangeCheck 0 58 f8_57 = true := concatenate 0 48 10 c8_57_m_48 c8_57_4
private theorem h8_57 : StepInput 57 p s7_57 d8_57 t8_57 s8_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_57_m_58 (by omega) (by omega)
private def d9_57 : Vec := f5Fixture 11 57 9
private def t9_57 : Vec := f5Fixture 12 57 9
private def s9_57 : Vec := f5Fixture 10 57 9
private def f9_57 : Nat → Bool := streamI 57 p s8_57 d9_57 t9_57 s9_57 colsGL
private theorem c9_57_0 : rangeCheck 0 12 f9_57 = true := by decide +kernel
private theorem c9_57_1 : rangeCheck 12 12 f9_57 = true := by decide +kernel
private theorem c9_57_2 : rangeCheck 24 12 f9_57 = true := by decide +kernel
private theorem c9_57_3 : rangeCheck 36 12 f9_57 = true := by decide +kernel
private theorem c9_57_4 : rangeCheck 48 10 f9_57 = true := by decide +kernel
private theorem c9_57_m_24 : rangeCheck 0 24 f9_57 = true := concatenate 0 12 12 c9_57_0 c9_57_1
private theorem c9_57_m_36 : rangeCheck 0 36 f9_57 = true := concatenate 0 24 12 c9_57_m_24 c9_57_2
private theorem c9_57_m_48 : rangeCheck 0 48 f9_57 = true := concatenate 0 36 12 c9_57_m_36 c9_57_3
private theorem c9_57_m_58 : rangeCheck 0 58 f9_57 = true := concatenate 0 48 10 c9_57_m_48 c9_57_4
private theorem h9_57 : StepInput 57 p s8_57 d9_57 t9_57 s9_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_57_m_58 (by omega) (by omega)
private def d10_57 : Vec := f5Fixture 11 57 10
private def t10_57 : Vec := f5Fixture 12 57 10
private def s10_57 : Vec := f5Fixture 10 57 10
private def f10_57 : Nat → Bool := streamI 57 p s9_57 d10_57 t10_57 s10_57 colsGL
private theorem c10_57_0 : rangeCheck 0 12 f10_57 = true := by decide +kernel
private theorem c10_57_1 : rangeCheck 12 12 f10_57 = true := by decide +kernel
private theorem c10_57_2 : rangeCheck 24 12 f10_57 = true := by decide +kernel
private theorem c10_57_3 : rangeCheck 36 12 f10_57 = true := by decide +kernel
private theorem c10_57_4 : rangeCheck 48 10 f10_57 = true := by decide +kernel
private theorem c10_57_m_24 : rangeCheck 0 24 f10_57 = true := concatenate 0 12 12 c10_57_0 c10_57_1
private theorem c10_57_m_36 : rangeCheck 0 36 f10_57 = true := concatenate 0 24 12 c10_57_m_24 c10_57_2
private theorem c10_57_m_48 : rangeCheck 0 48 f10_57 = true := concatenate 0 36 12 c10_57_m_36 c10_57_3
private theorem c10_57_m_58 : rangeCheck 0 58 f10_57 = true := concatenate 0 48 10 c10_57_m_48 c10_57_4
private theorem h10_57 : StepInput 57 p s9_57 d10_57 t10_57 s10_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_57_m_58 (by omega) (by omega)
private def d11_57 : Vec := f5Fixture 11 57 11
private def t11_57 : Vec := f5Fixture 12 57 11
private def s11_57 : Vec := f5Fixture 10 57 11
private def f11_57 : Nat → Bool := streamI 57 p s10_57 d11_57 t11_57 s11_57 cols0
private theorem c11_57_0 : rangeCheck 0 12 f11_57 = true := by decide +kernel
private theorem c11_57_1 : rangeCheck 12 12 f11_57 = true := by decide +kernel
private theorem c11_57_2 : rangeCheck 24 12 f11_57 = true := by decide +kernel
private theorem c11_57_3 : rangeCheck 36 12 f11_57 = true := by decide +kernel
private theorem c11_57_4 : rangeCheck 48 10 f11_57 = true := by decide +kernel
private theorem c11_57_m_24 : rangeCheck 0 24 f11_57 = true := concatenate 0 12 12 c11_57_0 c11_57_1
private theorem c11_57_m_36 : rangeCheck 0 36 f11_57 = true := concatenate 0 24 12 c11_57_m_24 c11_57_2
private theorem c11_57_m_48 : rangeCheck 0 48 f11_57 = true := concatenate 0 36 12 c11_57_m_36 c11_57_3
private theorem c11_57_m_58 : rangeCheck 0 58 f11_57 = true := concatenate 0 48 10 c11_57_m_48 c11_57_4
private theorem h11_57 : StepInput 57 p s10_57 d11_57 t11_57 s11_57 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_57_m_58 (by omega) (by omega)
private def sums_57 : Vec := f5Fixture 13 57 0
private theorem rr_57_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_57 sums_57) = true := by decide +kernel
private theorem rr_57_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_57 sums_57) = true := by decide +kernel
private theorem rr_57_2 : rangeCheck 48 10 (fun z => rootRowOK z a s11_57 sums_57) = true := by decide +kernel
private theorem rr_57_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_57 sums_57) = true := concatenate 0 24 24 rr_57_0 rr_57_1
private theorem rr_57_m_58 : rangeCheck 0 58 (fun z => rootRowOK z a s11_57 sums_57) = true := concatenate 0 48 10 rr_57_m_48 rr_57_2
private theorem root_57 : rootRaw 57 p a s11_57 = 1231636543031819198218883425515640075111106 := by
  rw [root_rows 57 p a s11_57 sums_57 (fun z hz => checked_range rr_57_m_58 (by omega) (by omega))]; decide +kernel
private theorem rm_57_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_57.getD z 0)) = true := by decide +kernel
private theorem rm_57_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_57.getD z 0)) = true := by decide +kernel
private theorem rm_57_2 : rangeCheck 48 10 (fun z => rowMaxOK z (s5_57.getD z 0)) = true := by decide +kernel
private theorem rm_57_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_57.getD z 0)) = true := concatenate 0 24 24 rm_57_0 rm_57_1
private theorem rm_57_m_58 : rangeCheck 0 58 (fun z => rowMaxOK z (s5_57.getD z 0)) = true := concatenate 0 48 10 rm_57_m_48 rm_57_2
private theorem lo6val_57 : lower6Raw 57 p s5_57 = f5PredLo6 57 := by decide +kernel
private theorem state5_57 : f5State5 57 = matrix 57 s5_57 := by
  have ok := setup67.down (by decide : 57 ≤ 67)
  have hp : WeightsCorrect 57 (bins 16 57) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 57 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 57 s0_57 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_57_m_58 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 57 ≤ 113) _ _ p s0_57 d1_57 t1_57 s1_57 colsGL hp hkGL h1_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s1_57 d2_57 t2_57 s2_57 colsGL hp hkGL h2_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s2_57 d3_57 t3_57 s3_57 colsGL hp hkGL h3_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s3_57 d4_57 t4_57 s4_57 colsGL hp hkGL h4_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s4_57 d5_57 t5_57 s5_57 colsGL hp hkGL h5_57]
theorem lower6_57 (pick : Nat → Nat) (hpick : ∀ z ≤ 57, pick z ≤ z) :
    round (sum (57 + 1) fun z => read (bins 16 57) 57 z * read (f5State5 57) z (pick z)) ≤ f5PredLo6 57 := by
  have ok := setup67.down (by decide : 57 ≤ 67)
  rw [state5_57]
  exact (lower6_bound p s5_57 ok.weights (fun z hz => checked_range rm_57_m_58 (by omega) (by omega)) pick hpick).trans_eq lo6val_57
theorem replay_57 : f5Inside 57 = f5Predicted 57 := by
  have ok := setup67.down (by decide : 57 ≤ 67)
  have hp : WeightsCorrect 57 (bins 16 57) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 57 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 57 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 57 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_57]
  rw [mat_step (by decide : 57 ≤ 113) _ _ p s5_57 d6_57 t6_57 s6_57 colsG hp hkG h6_57]; simp only [iterate]
  rw [mat_step (by decide : 57 ≤ 113) _ _ p s6_57 d7_57 t7_57 s7_57 colsGL hp hkGL h7_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s7_57 d8_57 t8_57 s8_57 colsGL hp hkGL h8_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s8_57 d9_57 t9_57 s9_57 colsGL hp hkGL h9_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s9_57 d10_57 t10_57 s10_57 colsGL hp hkGL h10_57,
      mat_step (by decide : 57 ≤ 113) _ _ p s10_57 d11_57 t11_57 s11_57 cols0 hp hk0 h11_57]
  exact ((root_correct p a s11_57 ok.weights ok.initial).trans root_57).trans (by decide +kernel)
private def u0_57 : Vec := f5Fixture 14 57 0
private theorem ust_57_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_57.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_57_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_57.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_57_2 : rangeCheck 48 10 (fun z => fastStartOK z (u0_57.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_57_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_57.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_57_0 ust_57_1
private theorem ust_57_m_58 : rangeCheck 0 58 (fun z => fastStartOK z (u0_57.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 10 ust_57_m_48 ust_57_2
private def ud1_57 : Vec := f5Fixture 15 57 1
private def ut1_57 : Vec := f5Fixture 16 57 1
private def u1_57 : Vec := f5Fixture 14 57 1
private def uf1_57 : Nat → Bool := streamI 57 p u0_57 ud1_57 ut1_57 u1_57 colsGL
private theorem uc1_57_0 : rangeCheck 0 12 uf1_57 = true := by decide +kernel
private theorem uc1_57_1 : rangeCheck 12 12 uf1_57 = true := by decide +kernel
private theorem uc1_57_2 : rangeCheck 24 12 uf1_57 = true := by decide +kernel
private theorem uc1_57_3 : rangeCheck 36 12 uf1_57 = true := by decide +kernel
private theorem uc1_57_4 : rangeCheck 48 10 uf1_57 = true := by decide +kernel
private theorem uc1_57_m_24 : rangeCheck 0 24 uf1_57 = true := concatenate 0 12 12 uc1_57_0 uc1_57_1
private theorem uc1_57_m_36 : rangeCheck 0 36 uf1_57 = true := concatenate 0 24 12 uc1_57_m_24 uc1_57_2
private theorem uc1_57_m_48 : rangeCheck 0 48 uf1_57 = true := concatenate 0 36 12 uc1_57_m_36 uc1_57_3
private theorem uc1_57_m_58 : rangeCheck 0 58 uf1_57 = true := concatenate 0 48 10 uc1_57_m_48 uc1_57_4
private theorem uh1_57 : StepInput 57 p u0_57 ud1_57 ut1_57 u1_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_57_m_58 (by omega) (by omega)
private def ud2_57 : Vec := f5Fixture 15 57 2
private def ut2_57 : Vec := f5Fixture 16 57 2
private def u2_57 : Vec := f5Fixture 14 57 2
private def uf2_57 : Nat → Bool := streamI 57 p u1_57 ud2_57 ut2_57 u2_57 colsGL
private theorem uc2_57_0 : rangeCheck 0 12 uf2_57 = true := by decide +kernel
private theorem uc2_57_1 : rangeCheck 12 12 uf2_57 = true := by decide +kernel
private theorem uc2_57_2 : rangeCheck 24 12 uf2_57 = true := by decide +kernel
private theorem uc2_57_3 : rangeCheck 36 12 uf2_57 = true := by decide +kernel
private theorem uc2_57_4 : rangeCheck 48 10 uf2_57 = true := by decide +kernel
private theorem uc2_57_m_24 : rangeCheck 0 24 uf2_57 = true := concatenate 0 12 12 uc2_57_0 uc2_57_1
private theorem uc2_57_m_36 : rangeCheck 0 36 uf2_57 = true := concatenate 0 24 12 uc2_57_m_24 uc2_57_2
private theorem uc2_57_m_48 : rangeCheck 0 48 uf2_57 = true := concatenate 0 36 12 uc2_57_m_36 uc2_57_3
private theorem uc2_57_m_58 : rangeCheck 0 58 uf2_57 = true := concatenate 0 48 10 uc2_57_m_48 uc2_57_4
private theorem uh2_57 : StepInput 57 p u1_57 ud2_57 ut2_57 u2_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_57_m_58 (by omega) (by omega)
private def ud3_57 : Vec := f5Fixture 15 57 3
private def ut3_57 : Vec := f5Fixture 16 57 3
private def u3_57 : Vec := f5Fixture 14 57 3
private def uf3_57 : Nat → Bool := streamI 57 p u2_57 ud3_57 ut3_57 u3_57 colsGL
private theorem uc3_57_0 : rangeCheck 0 12 uf3_57 = true := by decide +kernel
private theorem uc3_57_1 : rangeCheck 12 12 uf3_57 = true := by decide +kernel
private theorem uc3_57_2 : rangeCheck 24 12 uf3_57 = true := by decide +kernel
private theorem uc3_57_3 : rangeCheck 36 12 uf3_57 = true := by decide +kernel
private theorem uc3_57_4 : rangeCheck 48 10 uf3_57 = true := by decide +kernel
private theorem uc3_57_m_24 : rangeCheck 0 24 uf3_57 = true := concatenate 0 12 12 uc3_57_0 uc3_57_1
private theorem uc3_57_m_36 : rangeCheck 0 36 uf3_57 = true := concatenate 0 24 12 uc3_57_m_24 uc3_57_2
private theorem uc3_57_m_48 : rangeCheck 0 48 uf3_57 = true := concatenate 0 36 12 uc3_57_m_36 uc3_57_3
private theorem uc3_57_m_58 : rangeCheck 0 58 uf3_57 = true := concatenate 0 48 10 uc3_57_m_48 uc3_57_4
private theorem uh3_57 : StepInput 57 p u2_57 ud3_57 ut3_57 u3_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_57_m_58 (by omega) (by omega)
private def ud4_57 : Vec := f5Fixture 15 57 4
private def ut4_57 : Vec := f5Fixture 16 57 4
private def u4_57 : Vec := f5Fixture 14 57 4
private def uf4_57 : Nat → Bool := streamI 57 p u3_57 ud4_57 ut4_57 u4_57 colsGL
private theorem uc4_57_0 : rangeCheck 0 12 uf4_57 = true := by decide +kernel
private theorem uc4_57_1 : rangeCheck 12 12 uf4_57 = true := by decide +kernel
private theorem uc4_57_2 : rangeCheck 24 12 uf4_57 = true := by decide +kernel
private theorem uc4_57_3 : rangeCheck 36 12 uf4_57 = true := by decide +kernel
private theorem uc4_57_4 : rangeCheck 48 10 uf4_57 = true := by decide +kernel
private theorem uc4_57_m_24 : rangeCheck 0 24 uf4_57 = true := concatenate 0 12 12 uc4_57_0 uc4_57_1
private theorem uc4_57_m_36 : rangeCheck 0 36 uf4_57 = true := concatenate 0 24 12 uc4_57_m_24 uc4_57_2
private theorem uc4_57_m_48 : rangeCheck 0 48 uf4_57 = true := concatenate 0 36 12 uc4_57_m_36 uc4_57_3
private theorem uc4_57_m_58 : rangeCheck 0 58 uf4_57 = true := concatenate 0 48 10 uc4_57_m_48 uc4_57_4
private theorem uh4_57 : StepInput 57 p u3_57 ud4_57 ut4_57 u4_57 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_57_m_58 (by omega) (by omega)
private def ud5_57 : Vec := f5Fixture 15 57 5
private def ut5_57 : Vec := f5Fixture 16 57 5
private def u5_57 : Vec := f5Fixture 14 57 5
private def uf5_57 : Nat → Bool := streamI 57 p u4_57 ud5_57 ut5_57 u5_57 cols0
private theorem uc5_57_0 : rangeCheck 0 12 uf5_57 = true := by decide +kernel
private theorem uc5_57_1 : rangeCheck 12 12 uf5_57 = true := by decide +kernel
private theorem uc5_57_2 : rangeCheck 24 12 uf5_57 = true := by decide +kernel
private theorem uc5_57_3 : rangeCheck 36 12 uf5_57 = true := by decide +kernel
private theorem uc5_57_4 : rangeCheck 48 10 uf5_57 = true := by decide +kernel
private theorem uc5_57_m_24 : rangeCheck 0 24 uf5_57 = true := concatenate 0 12 12 uc5_57_0 uc5_57_1
private theorem uc5_57_m_36 : rangeCheck 0 36 uf5_57 = true := concatenate 0 24 12 uc5_57_m_24 uc5_57_2
private theorem uc5_57_m_48 : rangeCheck 0 48 uf5_57 = true := concatenate 0 36 12 uc5_57_m_36 uc5_57_3
private theorem uc5_57_m_58 : rangeCheck 0 58 uf5_57 = true := concatenate 0 48 10 uc5_57_m_48 uc5_57_4
private theorem uh5_57 : StepInput 57 p u4_57 ud5_57 ut5_57 u5_57 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_57_m_58 (by omega) (by omega)
private def usums_57 : Vec := f5Fixture 17 57 0
private theorem urr_57_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_57 usums_57) = true := by decide +kernel
private theorem urr_57_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_57 usums_57) = true := by decide +kernel
private theorem urr_57_2 : rangeCheck 48 10 (fun z => rootRowOK z a u5_57 usums_57) = true := by decide +kernel
private theorem urr_57_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_57 usums_57) = true := concatenate 0 24 24 urr_57_0 urr_57_1
private theorem urr_57_m_58 : rangeCheck 0 58 (fun z => rootRowOK z a u5_57 usums_57) = true := concatenate 0 48 10 urr_57_m_48 urr_57_2
private theorem uroot_57 : rootRaw 57 p a u5_57 = 5054870612236170666600171053575562258742312711733281760 := by
  rw [root_rows 57 p a u5_57 usums_57 (fun z hz => checked_range urr_57_m_58 (by omega) (by omega))]; decide +kernel
theorem upper6_57 : f5InUpper6 57 = f5PredUp6 57 := by
  have ok := setup67.down (by decide : 57 ≤ 67)
  have hp : WeightsCorrect 57 (bins 16 57) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 57 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 57 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 57 u0_57 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_57_m_58 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 57 ≤ 113) _ _ p u0_57 ud1_57 ut1_57 u1_57 colsGL hp hkGL uh1_57,
      mat_step (by decide : 57 ≤ 113) _ _ p u1_57 ud2_57 ut2_57 u2_57 colsGL hp hkGL uh2_57,
      mat_step (by decide : 57 ≤ 113) _ _ p u2_57 ud3_57 ut3_57 u3_57 colsGL hp hkGL uh3_57,
      mat_step (by decide : 57 ≤ 113) _ _ p u3_57 ud4_57 ut4_57 u4_57 colsGL hp hkGL uh4_57,
      mat_step (by decide : 57 ≤ 113) _ _ p u4_57 ud5_57 ut5_57 u5_57 cols0 hp hk0 uh5_57]
  exact ((root_correct p a u5_57 ok.weights ok.initial).trans uroot_57).trans (by decide +kernel)
end Q57

section Q58
private def s0_58 : Vec := f5Fixture 10 58 0
private theorem st_58_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_58.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_58_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_58.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_58_2 : rangeCheck 48 11 (fun z => fastStartOK z (s0_58.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_58_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_58.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_58_0 st_58_1
private theorem st_58_m_59 : rangeCheck 0 59 (fun z => fastStartOK z (s0_58.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 11 st_58_m_48 st_58_2
private def d1_58 : Vec := f5Fixture 11 58 1
private def t1_58 : Vec := f5Fixture 12 58 1
private def s1_58 : Vec := f5Fixture 10 58 1
private def f1_58 : Nat → Bool := streamI 58 p s0_58 d1_58 t1_58 s1_58 colsGL
private theorem c1_58_0 : rangeCheck 0 12 f1_58 = true := by decide +kernel
private theorem c1_58_1 : rangeCheck 12 12 f1_58 = true := by decide +kernel
private theorem c1_58_2 : rangeCheck 24 12 f1_58 = true := by decide +kernel
private theorem c1_58_3 : rangeCheck 36 12 f1_58 = true := by decide +kernel
private theorem c1_58_4 : rangeCheck 48 11 f1_58 = true := by decide +kernel
private theorem c1_58_m_24 : rangeCheck 0 24 f1_58 = true := concatenate 0 12 12 c1_58_0 c1_58_1
private theorem c1_58_m_36 : rangeCheck 0 36 f1_58 = true := concatenate 0 24 12 c1_58_m_24 c1_58_2
private theorem c1_58_m_48 : rangeCheck 0 48 f1_58 = true := concatenate 0 36 12 c1_58_m_36 c1_58_3
private theorem c1_58_m_59 : rangeCheck 0 59 f1_58 = true := concatenate 0 48 11 c1_58_m_48 c1_58_4
private theorem h1_58 : StepInput 58 p s0_58 d1_58 t1_58 s1_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_58_m_59 (by omega) (by omega)
private def d2_58 : Vec := f5Fixture 11 58 2
private def t2_58 : Vec := f5Fixture 12 58 2
private def s2_58 : Vec := f5Fixture 10 58 2
private def f2_58 : Nat → Bool := streamI 58 p s1_58 d2_58 t2_58 s2_58 colsGL
private theorem c2_58_0 : rangeCheck 0 12 f2_58 = true := by decide +kernel
private theorem c2_58_1 : rangeCheck 12 12 f2_58 = true := by decide +kernel
private theorem c2_58_2 : rangeCheck 24 12 f2_58 = true := by decide +kernel
private theorem c2_58_3 : rangeCheck 36 12 f2_58 = true := by decide +kernel
private theorem c2_58_4 : rangeCheck 48 11 f2_58 = true := by decide +kernel
private theorem c2_58_m_24 : rangeCheck 0 24 f2_58 = true := concatenate 0 12 12 c2_58_0 c2_58_1
private theorem c2_58_m_36 : rangeCheck 0 36 f2_58 = true := concatenate 0 24 12 c2_58_m_24 c2_58_2
private theorem c2_58_m_48 : rangeCheck 0 48 f2_58 = true := concatenate 0 36 12 c2_58_m_36 c2_58_3
private theorem c2_58_m_59 : rangeCheck 0 59 f2_58 = true := concatenate 0 48 11 c2_58_m_48 c2_58_4
private theorem h2_58 : StepInput 58 p s1_58 d2_58 t2_58 s2_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_58_m_59 (by omega) (by omega)
private def d3_58 : Vec := f5Fixture 11 58 3
private def t3_58 : Vec := f5Fixture 12 58 3
private def s3_58 : Vec := f5Fixture 10 58 3
private def f3_58 : Nat → Bool := streamI 58 p s2_58 d3_58 t3_58 s3_58 colsGL
private theorem c3_58_0 : rangeCheck 0 12 f3_58 = true := by decide +kernel
private theorem c3_58_1 : rangeCheck 12 12 f3_58 = true := by decide +kernel
private theorem c3_58_2 : rangeCheck 24 12 f3_58 = true := by decide +kernel
private theorem c3_58_3 : rangeCheck 36 12 f3_58 = true := by decide +kernel
private theorem c3_58_4 : rangeCheck 48 11 f3_58 = true := by decide +kernel
private theorem c3_58_m_24 : rangeCheck 0 24 f3_58 = true := concatenate 0 12 12 c3_58_0 c3_58_1
private theorem c3_58_m_36 : rangeCheck 0 36 f3_58 = true := concatenate 0 24 12 c3_58_m_24 c3_58_2
private theorem c3_58_m_48 : rangeCheck 0 48 f3_58 = true := concatenate 0 36 12 c3_58_m_36 c3_58_3
private theorem c3_58_m_59 : rangeCheck 0 59 f3_58 = true := concatenate 0 48 11 c3_58_m_48 c3_58_4
private theorem h3_58 : StepInput 58 p s2_58 d3_58 t3_58 s3_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_58_m_59 (by omega) (by omega)
private def d4_58 : Vec := f5Fixture 11 58 4
private def t4_58 : Vec := f5Fixture 12 58 4
private def s4_58 : Vec := f5Fixture 10 58 4
private def f4_58 : Nat → Bool := streamI 58 p s3_58 d4_58 t4_58 s4_58 colsGL
private theorem c4_58_0 : rangeCheck 0 12 f4_58 = true := by decide +kernel
private theorem c4_58_1 : rangeCheck 12 12 f4_58 = true := by decide +kernel
private theorem c4_58_2 : rangeCheck 24 12 f4_58 = true := by decide +kernel
private theorem c4_58_3 : rangeCheck 36 12 f4_58 = true := by decide +kernel
private theorem c4_58_4 : rangeCheck 48 11 f4_58 = true := by decide +kernel
private theorem c4_58_m_24 : rangeCheck 0 24 f4_58 = true := concatenate 0 12 12 c4_58_0 c4_58_1
private theorem c4_58_m_36 : rangeCheck 0 36 f4_58 = true := concatenate 0 24 12 c4_58_m_24 c4_58_2
private theorem c4_58_m_48 : rangeCheck 0 48 f4_58 = true := concatenate 0 36 12 c4_58_m_36 c4_58_3
private theorem c4_58_m_59 : rangeCheck 0 59 f4_58 = true := concatenate 0 48 11 c4_58_m_48 c4_58_4
private theorem h4_58 : StepInput 58 p s3_58 d4_58 t4_58 s4_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_58_m_59 (by omega) (by omega)
private def d5_58 : Vec := f5Fixture 11 58 5
private def t5_58 : Vec := f5Fixture 12 58 5
private def s5_58 : Vec := f5Fixture 10 58 5
private def f5_58 : Nat → Bool := streamI 58 p s4_58 d5_58 t5_58 s5_58 colsGL
private theorem c5_58_0 : rangeCheck 0 12 f5_58 = true := by decide +kernel
private theorem c5_58_1 : rangeCheck 12 12 f5_58 = true := by decide +kernel
private theorem c5_58_2 : rangeCheck 24 12 f5_58 = true := by decide +kernel
private theorem c5_58_3 : rangeCheck 36 12 f5_58 = true := by decide +kernel
private theorem c5_58_4 : rangeCheck 48 11 f5_58 = true := by decide +kernel
private theorem c5_58_m_24 : rangeCheck 0 24 f5_58 = true := concatenate 0 12 12 c5_58_0 c5_58_1
private theorem c5_58_m_36 : rangeCheck 0 36 f5_58 = true := concatenate 0 24 12 c5_58_m_24 c5_58_2
private theorem c5_58_m_48 : rangeCheck 0 48 f5_58 = true := concatenate 0 36 12 c5_58_m_36 c5_58_3
private theorem c5_58_m_59 : rangeCheck 0 59 f5_58 = true := concatenate 0 48 11 c5_58_m_48 c5_58_4
private theorem h5_58 : StepInput 58 p s4_58 d5_58 t5_58 s5_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_58_m_59 (by omega) (by omega)
private def d6_58 : Vec := f5Fixture 11 58 6
private def t6_58 : Vec := f5Fixture 12 58 6
private def s6_58 : Vec := f5Fixture 10 58 6
private def f6_58 : Nat → Bool := streamI 58 p s5_58 d6_58 t6_58 s6_58 colsG
private theorem c6_58_0 : rangeCheck 0 12 f6_58 = true := by decide +kernel
private theorem c6_58_1 : rangeCheck 12 12 f6_58 = true := by decide +kernel
private theorem c6_58_2 : rangeCheck 24 12 f6_58 = true := by decide +kernel
private theorem c6_58_3 : rangeCheck 36 12 f6_58 = true := by decide +kernel
private theorem c6_58_4 : rangeCheck 48 11 f6_58 = true := by decide +kernel
private theorem c6_58_m_24 : rangeCheck 0 24 f6_58 = true := concatenate 0 12 12 c6_58_0 c6_58_1
private theorem c6_58_m_36 : rangeCheck 0 36 f6_58 = true := concatenate 0 24 12 c6_58_m_24 c6_58_2
private theorem c6_58_m_48 : rangeCheck 0 48 f6_58 = true := concatenate 0 36 12 c6_58_m_36 c6_58_3
private theorem c6_58_m_59 : rangeCheck 0 59 f6_58 = true := concatenate 0 48 11 c6_58_m_48 c6_58_4
private theorem h6_58 : StepInput 58 p s5_58 d6_58 t6_58 s6_58 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_58_m_59 (by omega) (by omega)
private def d7_58 : Vec := f5Fixture 11 58 7
private def t7_58 : Vec := f5Fixture 12 58 7
private def s7_58 : Vec := f5Fixture 10 58 7
private def f7_58 : Nat → Bool := streamI 58 p s6_58 d7_58 t7_58 s7_58 colsGL
private theorem c7_58_0 : rangeCheck 0 12 f7_58 = true := by decide +kernel
private theorem c7_58_1 : rangeCheck 12 12 f7_58 = true := by decide +kernel
private theorem c7_58_2 : rangeCheck 24 12 f7_58 = true := by decide +kernel
private theorem c7_58_3 : rangeCheck 36 12 f7_58 = true := by decide +kernel
private theorem c7_58_4 : rangeCheck 48 11 f7_58 = true := by decide +kernel
private theorem c7_58_m_24 : rangeCheck 0 24 f7_58 = true := concatenate 0 12 12 c7_58_0 c7_58_1
private theorem c7_58_m_36 : rangeCheck 0 36 f7_58 = true := concatenate 0 24 12 c7_58_m_24 c7_58_2
private theorem c7_58_m_48 : rangeCheck 0 48 f7_58 = true := concatenate 0 36 12 c7_58_m_36 c7_58_3
private theorem c7_58_m_59 : rangeCheck 0 59 f7_58 = true := concatenate 0 48 11 c7_58_m_48 c7_58_4
private theorem h7_58 : StepInput 58 p s6_58 d7_58 t7_58 s7_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_58_m_59 (by omega) (by omega)
private def d8_58 : Vec := f5Fixture 11 58 8
private def t8_58 : Vec := f5Fixture 12 58 8
private def s8_58 : Vec := f5Fixture 10 58 8
private def f8_58 : Nat → Bool := streamI 58 p s7_58 d8_58 t8_58 s8_58 colsGL
private theorem c8_58_0 : rangeCheck 0 12 f8_58 = true := by decide +kernel
private theorem c8_58_1 : rangeCheck 12 12 f8_58 = true := by decide +kernel
private theorem c8_58_2 : rangeCheck 24 12 f8_58 = true := by decide +kernel
private theorem c8_58_3 : rangeCheck 36 12 f8_58 = true := by decide +kernel
private theorem c8_58_4 : rangeCheck 48 11 f8_58 = true := by decide +kernel
private theorem c8_58_m_24 : rangeCheck 0 24 f8_58 = true := concatenate 0 12 12 c8_58_0 c8_58_1
private theorem c8_58_m_36 : rangeCheck 0 36 f8_58 = true := concatenate 0 24 12 c8_58_m_24 c8_58_2
private theorem c8_58_m_48 : rangeCheck 0 48 f8_58 = true := concatenate 0 36 12 c8_58_m_36 c8_58_3
private theorem c8_58_m_59 : rangeCheck 0 59 f8_58 = true := concatenate 0 48 11 c8_58_m_48 c8_58_4
private theorem h8_58 : StepInput 58 p s7_58 d8_58 t8_58 s8_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_58_m_59 (by omega) (by omega)
private def d9_58 : Vec := f5Fixture 11 58 9
private def t9_58 : Vec := f5Fixture 12 58 9
private def s9_58 : Vec := f5Fixture 10 58 9
private def f9_58 : Nat → Bool := streamI 58 p s8_58 d9_58 t9_58 s9_58 colsGL
private theorem c9_58_0 : rangeCheck 0 12 f9_58 = true := by decide +kernel
private theorem c9_58_1 : rangeCheck 12 12 f9_58 = true := by decide +kernel
private theorem c9_58_2 : rangeCheck 24 12 f9_58 = true := by decide +kernel
private theorem c9_58_3 : rangeCheck 36 12 f9_58 = true := by decide +kernel
private theorem c9_58_4 : rangeCheck 48 11 f9_58 = true := by decide +kernel
private theorem c9_58_m_24 : rangeCheck 0 24 f9_58 = true := concatenate 0 12 12 c9_58_0 c9_58_1
private theorem c9_58_m_36 : rangeCheck 0 36 f9_58 = true := concatenate 0 24 12 c9_58_m_24 c9_58_2
private theorem c9_58_m_48 : rangeCheck 0 48 f9_58 = true := concatenate 0 36 12 c9_58_m_36 c9_58_3
private theorem c9_58_m_59 : rangeCheck 0 59 f9_58 = true := concatenate 0 48 11 c9_58_m_48 c9_58_4
private theorem h9_58 : StepInput 58 p s8_58 d9_58 t9_58 s9_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_58_m_59 (by omega) (by omega)
private def d10_58 : Vec := f5Fixture 11 58 10
private def t10_58 : Vec := f5Fixture 12 58 10
private def s10_58 : Vec := f5Fixture 10 58 10
private def f10_58 : Nat → Bool := streamI 58 p s9_58 d10_58 t10_58 s10_58 colsGL
private theorem c10_58_0 : rangeCheck 0 12 f10_58 = true := by decide +kernel
private theorem c10_58_1 : rangeCheck 12 12 f10_58 = true := by decide +kernel
private theorem c10_58_2 : rangeCheck 24 12 f10_58 = true := by decide +kernel
private theorem c10_58_3 : rangeCheck 36 12 f10_58 = true := by decide +kernel
private theorem c10_58_4 : rangeCheck 48 11 f10_58 = true := by decide +kernel
private theorem c10_58_m_24 : rangeCheck 0 24 f10_58 = true := concatenate 0 12 12 c10_58_0 c10_58_1
private theorem c10_58_m_36 : rangeCheck 0 36 f10_58 = true := concatenate 0 24 12 c10_58_m_24 c10_58_2
private theorem c10_58_m_48 : rangeCheck 0 48 f10_58 = true := concatenate 0 36 12 c10_58_m_36 c10_58_3
private theorem c10_58_m_59 : rangeCheck 0 59 f10_58 = true := concatenate 0 48 11 c10_58_m_48 c10_58_4
private theorem h10_58 : StepInput 58 p s9_58 d10_58 t10_58 s10_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_58_m_59 (by omega) (by omega)
private def d11_58 : Vec := f5Fixture 11 58 11
private def t11_58 : Vec := f5Fixture 12 58 11
private def s11_58 : Vec := f5Fixture 10 58 11
private def f11_58 : Nat → Bool := streamI 58 p s10_58 d11_58 t11_58 s11_58 cols0
private theorem c11_58_0 : rangeCheck 0 12 f11_58 = true := by decide +kernel
private theorem c11_58_1 : rangeCheck 12 12 f11_58 = true := by decide +kernel
private theorem c11_58_2 : rangeCheck 24 12 f11_58 = true := by decide +kernel
private theorem c11_58_3 : rangeCheck 36 12 f11_58 = true := by decide +kernel
private theorem c11_58_4 : rangeCheck 48 11 f11_58 = true := by decide +kernel
private theorem c11_58_m_24 : rangeCheck 0 24 f11_58 = true := concatenate 0 12 12 c11_58_0 c11_58_1
private theorem c11_58_m_36 : rangeCheck 0 36 f11_58 = true := concatenate 0 24 12 c11_58_m_24 c11_58_2
private theorem c11_58_m_48 : rangeCheck 0 48 f11_58 = true := concatenate 0 36 12 c11_58_m_36 c11_58_3
private theorem c11_58_m_59 : rangeCheck 0 59 f11_58 = true := concatenate 0 48 11 c11_58_m_48 c11_58_4
private theorem h11_58 : StepInput 58 p s10_58 d11_58 t11_58 s11_58 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_58_m_59 (by omega) (by omega)
private def sums_58 : Vec := f5Fixture 13 58 0
private theorem rr_58_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_58 sums_58) = true := by decide +kernel
private theorem rr_58_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_58 sums_58) = true := by decide +kernel
private theorem rr_58_2 : rangeCheck 48 11 (fun z => rootRowOK z a s11_58 sums_58) = true := by decide +kernel
private theorem rr_58_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_58 sums_58) = true := concatenate 0 24 24 rr_58_0 rr_58_1
private theorem rr_58_m_59 : rangeCheck 0 59 (fun z => rootRowOK z a s11_58 sums_58) = true := concatenate 0 48 11 rr_58_m_48 rr_58_2
private theorem root_58 : rootRaw 58 p a s11_58 = 1636350480476007833515183564192756564392950 := by
  rw [root_rows 58 p a s11_58 sums_58 (fun z hz => checked_range rr_58_m_59 (by omega) (by omega))]; decide +kernel
private theorem rm_58_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_58.getD z 0)) = true := by decide +kernel
private theorem rm_58_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_58.getD z 0)) = true := by decide +kernel
private theorem rm_58_2 : rangeCheck 48 11 (fun z => rowMaxOK z (s5_58.getD z 0)) = true := by decide +kernel
private theorem rm_58_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_58.getD z 0)) = true := concatenate 0 24 24 rm_58_0 rm_58_1
private theorem rm_58_m_59 : rangeCheck 0 59 (fun z => rowMaxOK z (s5_58.getD z 0)) = true := concatenate 0 48 11 rm_58_m_48 rm_58_2
private theorem lo6val_58 : lower6Raw 58 p s5_58 = f5PredLo6 58 := by decide +kernel
private theorem state5_58 : f5State5 58 = matrix 58 s5_58 := by
  have ok := setup67.down (by decide : 58 ≤ 67)
  have hp : WeightsCorrect 58 (bins 16 58) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 58 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 58 s0_58 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_58_m_59 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 58 ≤ 113) _ _ p s0_58 d1_58 t1_58 s1_58 colsGL hp hkGL h1_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s1_58 d2_58 t2_58 s2_58 colsGL hp hkGL h2_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s2_58 d3_58 t3_58 s3_58 colsGL hp hkGL h3_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s3_58 d4_58 t4_58 s4_58 colsGL hp hkGL h4_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s4_58 d5_58 t5_58 s5_58 colsGL hp hkGL h5_58]
theorem lower6_58 (pick : Nat → Nat) (hpick : ∀ z ≤ 58, pick z ≤ z) :
    round (sum (58 + 1) fun z => read (bins 16 58) 58 z * read (f5State5 58) z (pick z)) ≤ f5PredLo6 58 := by
  have ok := setup67.down (by decide : 58 ≤ 67)
  rw [state5_58]
  exact (lower6_bound p s5_58 ok.weights (fun z hz => checked_range rm_58_m_59 (by omega) (by omega)) pick hpick).trans_eq lo6val_58
theorem replay_58 : f5Inside 58 = f5Predicted 58 := by
  have ok := setup67.down (by decide : 58 ≤ 67)
  have hp : WeightsCorrect 58 (bins 16 58) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 58 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 58 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 58 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_58]
  rw [mat_step (by decide : 58 ≤ 113) _ _ p s5_58 d6_58 t6_58 s6_58 colsG hp hkG h6_58]; simp only [iterate]
  rw [mat_step (by decide : 58 ≤ 113) _ _ p s6_58 d7_58 t7_58 s7_58 colsGL hp hkGL h7_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s7_58 d8_58 t8_58 s8_58 colsGL hp hkGL h8_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s8_58 d9_58 t9_58 s9_58 colsGL hp hkGL h9_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s9_58 d10_58 t10_58 s10_58 colsGL hp hkGL h10_58,
      mat_step (by decide : 58 ≤ 113) _ _ p s10_58 d11_58 t11_58 s11_58 cols0 hp hk0 h11_58]
  exact ((root_correct p a s11_58 ok.weights ok.initial).trans root_58).trans (by decide +kernel)
private def u0_58 : Vec := f5Fixture 14 58 0
private theorem ust_58_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_58.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_58_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_58.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_58_2 : rangeCheck 48 11 (fun z => fastStartOK z (u0_58.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_58_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_58.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_58_0 ust_58_1
private theorem ust_58_m_59 : rangeCheck 0 59 (fun z => fastStartOK z (u0_58.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 11 ust_58_m_48 ust_58_2
private def ud1_58 : Vec := f5Fixture 15 58 1
private def ut1_58 : Vec := f5Fixture 16 58 1
private def u1_58 : Vec := f5Fixture 14 58 1
private def uf1_58 : Nat → Bool := streamI 58 p u0_58 ud1_58 ut1_58 u1_58 colsGL
private theorem uc1_58_0 : rangeCheck 0 12 uf1_58 = true := by decide +kernel
private theorem uc1_58_1 : rangeCheck 12 12 uf1_58 = true := by decide +kernel
private theorem uc1_58_2 : rangeCheck 24 12 uf1_58 = true := by decide +kernel
private theorem uc1_58_3 : rangeCheck 36 12 uf1_58 = true := by decide +kernel
private theorem uc1_58_4 : rangeCheck 48 11 uf1_58 = true := by decide +kernel
private theorem uc1_58_m_24 : rangeCheck 0 24 uf1_58 = true := concatenate 0 12 12 uc1_58_0 uc1_58_1
private theorem uc1_58_m_36 : rangeCheck 0 36 uf1_58 = true := concatenate 0 24 12 uc1_58_m_24 uc1_58_2
private theorem uc1_58_m_48 : rangeCheck 0 48 uf1_58 = true := concatenate 0 36 12 uc1_58_m_36 uc1_58_3
private theorem uc1_58_m_59 : rangeCheck 0 59 uf1_58 = true := concatenate 0 48 11 uc1_58_m_48 uc1_58_4
private theorem uh1_58 : StepInput 58 p u0_58 ud1_58 ut1_58 u1_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_58_m_59 (by omega) (by omega)
private def ud2_58 : Vec := f5Fixture 15 58 2
private def ut2_58 : Vec := f5Fixture 16 58 2
private def u2_58 : Vec := f5Fixture 14 58 2
private def uf2_58 : Nat → Bool := streamI 58 p u1_58 ud2_58 ut2_58 u2_58 colsGL
private theorem uc2_58_0 : rangeCheck 0 12 uf2_58 = true := by decide +kernel
private theorem uc2_58_1 : rangeCheck 12 12 uf2_58 = true := by decide +kernel
private theorem uc2_58_2 : rangeCheck 24 12 uf2_58 = true := by decide +kernel
private theorem uc2_58_3 : rangeCheck 36 12 uf2_58 = true := by decide +kernel
private theorem uc2_58_4 : rangeCheck 48 11 uf2_58 = true := by decide +kernel
private theorem uc2_58_m_24 : rangeCheck 0 24 uf2_58 = true := concatenate 0 12 12 uc2_58_0 uc2_58_1
private theorem uc2_58_m_36 : rangeCheck 0 36 uf2_58 = true := concatenate 0 24 12 uc2_58_m_24 uc2_58_2
private theorem uc2_58_m_48 : rangeCheck 0 48 uf2_58 = true := concatenate 0 36 12 uc2_58_m_36 uc2_58_3
private theorem uc2_58_m_59 : rangeCheck 0 59 uf2_58 = true := concatenate 0 48 11 uc2_58_m_48 uc2_58_4
private theorem uh2_58 : StepInput 58 p u1_58 ud2_58 ut2_58 u2_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_58_m_59 (by omega) (by omega)
private def ud3_58 : Vec := f5Fixture 15 58 3
private def ut3_58 : Vec := f5Fixture 16 58 3
private def u3_58 : Vec := f5Fixture 14 58 3
private def uf3_58 : Nat → Bool := streamI 58 p u2_58 ud3_58 ut3_58 u3_58 colsGL
private theorem uc3_58_0 : rangeCheck 0 12 uf3_58 = true := by decide +kernel
private theorem uc3_58_1 : rangeCheck 12 12 uf3_58 = true := by decide +kernel
private theorem uc3_58_2 : rangeCheck 24 12 uf3_58 = true := by decide +kernel
private theorem uc3_58_3 : rangeCheck 36 12 uf3_58 = true := by decide +kernel
private theorem uc3_58_4 : rangeCheck 48 11 uf3_58 = true := by decide +kernel
private theorem uc3_58_m_24 : rangeCheck 0 24 uf3_58 = true := concatenate 0 12 12 uc3_58_0 uc3_58_1
private theorem uc3_58_m_36 : rangeCheck 0 36 uf3_58 = true := concatenate 0 24 12 uc3_58_m_24 uc3_58_2
private theorem uc3_58_m_48 : rangeCheck 0 48 uf3_58 = true := concatenate 0 36 12 uc3_58_m_36 uc3_58_3
private theorem uc3_58_m_59 : rangeCheck 0 59 uf3_58 = true := concatenate 0 48 11 uc3_58_m_48 uc3_58_4
private theorem uh3_58 : StepInput 58 p u2_58 ud3_58 ut3_58 u3_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_58_m_59 (by omega) (by omega)
private def ud4_58 : Vec := f5Fixture 15 58 4
private def ut4_58 : Vec := f5Fixture 16 58 4
private def u4_58 : Vec := f5Fixture 14 58 4
private def uf4_58 : Nat → Bool := streamI 58 p u3_58 ud4_58 ut4_58 u4_58 colsGL
private theorem uc4_58_0 : rangeCheck 0 12 uf4_58 = true := by decide +kernel
private theorem uc4_58_1 : rangeCheck 12 12 uf4_58 = true := by decide +kernel
private theorem uc4_58_2 : rangeCheck 24 12 uf4_58 = true := by decide +kernel
private theorem uc4_58_3 : rangeCheck 36 12 uf4_58 = true := by decide +kernel
private theorem uc4_58_4 : rangeCheck 48 11 uf4_58 = true := by decide +kernel
private theorem uc4_58_m_24 : rangeCheck 0 24 uf4_58 = true := concatenate 0 12 12 uc4_58_0 uc4_58_1
private theorem uc4_58_m_36 : rangeCheck 0 36 uf4_58 = true := concatenate 0 24 12 uc4_58_m_24 uc4_58_2
private theorem uc4_58_m_48 : rangeCheck 0 48 uf4_58 = true := concatenate 0 36 12 uc4_58_m_36 uc4_58_3
private theorem uc4_58_m_59 : rangeCheck 0 59 uf4_58 = true := concatenate 0 48 11 uc4_58_m_48 uc4_58_4
private theorem uh4_58 : StepInput 58 p u3_58 ud4_58 ut4_58 u4_58 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_58_m_59 (by omega) (by omega)
private def ud5_58 : Vec := f5Fixture 15 58 5
private def ut5_58 : Vec := f5Fixture 16 58 5
private def u5_58 : Vec := f5Fixture 14 58 5
private def uf5_58 : Nat → Bool := streamI 58 p u4_58 ud5_58 ut5_58 u5_58 cols0
private theorem uc5_58_0 : rangeCheck 0 12 uf5_58 = true := by decide +kernel
private theorem uc5_58_1 : rangeCheck 12 12 uf5_58 = true := by decide +kernel
private theorem uc5_58_2 : rangeCheck 24 12 uf5_58 = true := by decide +kernel
private theorem uc5_58_3 : rangeCheck 36 12 uf5_58 = true := by decide +kernel
private theorem uc5_58_4 : rangeCheck 48 11 uf5_58 = true := by decide +kernel
private theorem uc5_58_m_24 : rangeCheck 0 24 uf5_58 = true := concatenate 0 12 12 uc5_58_0 uc5_58_1
private theorem uc5_58_m_36 : rangeCheck 0 36 uf5_58 = true := concatenate 0 24 12 uc5_58_m_24 uc5_58_2
private theorem uc5_58_m_48 : rangeCheck 0 48 uf5_58 = true := concatenate 0 36 12 uc5_58_m_36 uc5_58_3
private theorem uc5_58_m_59 : rangeCheck 0 59 uf5_58 = true := concatenate 0 48 11 uc5_58_m_48 uc5_58_4
private theorem uh5_58 : StepInput 58 p u4_58 ud5_58 ut5_58 u5_58 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_58_m_59 (by omega) (by omega)
private def usums_58 : Vec := f5Fixture 17 58 0
private theorem urr_58_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_58 usums_58) = true := by decide +kernel
private theorem urr_58_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_58 usums_58) = true := by decide +kernel
private theorem urr_58_2 : rangeCheck 48 11 (fun z => rootRowOK z a u5_58 usums_58) = true := by decide +kernel
private theorem urr_58_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_58 usums_58) = true := concatenate 0 24 24 urr_58_0 urr_58_1
private theorem urr_58_m_59 : rangeCheck 0 59 (fun z => rootRowOK z a u5_58 usums_58) = true := concatenate 0 48 11 urr_58_m_48 urr_58_2
private theorem uroot_58 : rootRaw 58 p a u5_58 = 5863563945226922169128592123722929589075417216140343374 := by
  rw [root_rows 58 p a u5_58 usums_58 (fun z hz => checked_range urr_58_m_59 (by omega) (by omega))]; decide +kernel
theorem upper6_58 : f5InUpper6 58 = f5PredUp6 58 := by
  have ok := setup67.down (by decide : 58 ≤ 67)
  have hp : WeightsCorrect 58 (bins 16 58) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 58 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 58 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 58 u0_58 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_58_m_59 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 58 ≤ 113) _ _ p u0_58 ud1_58 ut1_58 u1_58 colsGL hp hkGL uh1_58,
      mat_step (by decide : 58 ≤ 113) _ _ p u1_58 ud2_58 ut2_58 u2_58 colsGL hp hkGL uh2_58,
      mat_step (by decide : 58 ≤ 113) _ _ p u2_58 ud3_58 ut3_58 u3_58 colsGL hp hkGL uh3_58,
      mat_step (by decide : 58 ≤ 113) _ _ p u3_58 ud4_58 ut4_58 u4_58 colsGL hp hkGL uh4_58,
      mat_step (by decide : 58 ≤ 113) _ _ p u4_58 ud5_58 ut5_58 u5_58 cols0 hp hk0 uh5_58]
  exact ((root_correct p a u5_58 ok.weights ok.initial).trans uroot_58).trans (by decide +kernel)
end Q58

end ShrincsGolfCandidate.F5_2871.OccReplay6
