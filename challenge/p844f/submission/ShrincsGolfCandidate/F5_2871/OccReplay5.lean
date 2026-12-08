import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay5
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

section Q54
private def s0_54 : Vec := f5Fixture 10 54 0
private theorem st_54_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_54.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_54_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_54.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_54_2 : rangeCheck 48 7 (fun z => fastStartOK z (s0_54.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_54_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_54.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_54_0 st_54_1
private theorem st_54_m_55 : rangeCheck 0 55 (fun z => fastStartOK z (s0_54.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 7 st_54_m_48 st_54_2
private def d1_54 : Vec := f5Fixture 11 54 1
private def t1_54 : Vec := f5Fixture 12 54 1
private def s1_54 : Vec := f5Fixture 10 54 1
private def f1_54 : Nat → Bool := streamI 54 p s0_54 d1_54 t1_54 s1_54 colsGL
private theorem c1_54_0 : rangeCheck 0 12 f1_54 = true := by decide +kernel
private theorem c1_54_1 : rangeCheck 12 12 f1_54 = true := by decide +kernel
private theorem c1_54_2 : rangeCheck 24 12 f1_54 = true := by decide +kernel
private theorem c1_54_3 : rangeCheck 36 12 f1_54 = true := by decide +kernel
private theorem c1_54_4 : rangeCheck 48 7 f1_54 = true := by decide +kernel
private theorem c1_54_m_24 : rangeCheck 0 24 f1_54 = true := concatenate 0 12 12 c1_54_0 c1_54_1
private theorem c1_54_m_36 : rangeCheck 0 36 f1_54 = true := concatenate 0 24 12 c1_54_m_24 c1_54_2
private theorem c1_54_m_48 : rangeCheck 0 48 f1_54 = true := concatenate 0 36 12 c1_54_m_36 c1_54_3
private theorem c1_54_m_55 : rangeCheck 0 55 f1_54 = true := concatenate 0 48 7 c1_54_m_48 c1_54_4
private theorem h1_54 : StepInput 54 p s0_54 d1_54 t1_54 s1_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_54_m_55 (by omega) (by omega)
private def d2_54 : Vec := f5Fixture 11 54 2
private def t2_54 : Vec := f5Fixture 12 54 2
private def s2_54 : Vec := f5Fixture 10 54 2
private def f2_54 : Nat → Bool := streamI 54 p s1_54 d2_54 t2_54 s2_54 colsGL
private theorem c2_54_0 : rangeCheck 0 12 f2_54 = true := by decide +kernel
private theorem c2_54_1 : rangeCheck 12 12 f2_54 = true := by decide +kernel
private theorem c2_54_2 : rangeCheck 24 12 f2_54 = true := by decide +kernel
private theorem c2_54_3 : rangeCheck 36 12 f2_54 = true := by decide +kernel
private theorem c2_54_4 : rangeCheck 48 7 f2_54 = true := by decide +kernel
private theorem c2_54_m_24 : rangeCheck 0 24 f2_54 = true := concatenate 0 12 12 c2_54_0 c2_54_1
private theorem c2_54_m_36 : rangeCheck 0 36 f2_54 = true := concatenate 0 24 12 c2_54_m_24 c2_54_2
private theorem c2_54_m_48 : rangeCheck 0 48 f2_54 = true := concatenate 0 36 12 c2_54_m_36 c2_54_3
private theorem c2_54_m_55 : rangeCheck 0 55 f2_54 = true := concatenate 0 48 7 c2_54_m_48 c2_54_4
private theorem h2_54 : StepInput 54 p s1_54 d2_54 t2_54 s2_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_54_m_55 (by omega) (by omega)
private def d3_54 : Vec := f5Fixture 11 54 3
private def t3_54 : Vec := f5Fixture 12 54 3
private def s3_54 : Vec := f5Fixture 10 54 3
private def f3_54 : Nat → Bool := streamI 54 p s2_54 d3_54 t3_54 s3_54 colsGL
private theorem c3_54_0 : rangeCheck 0 12 f3_54 = true := by decide +kernel
private theorem c3_54_1 : rangeCheck 12 12 f3_54 = true := by decide +kernel
private theorem c3_54_2 : rangeCheck 24 12 f3_54 = true := by decide +kernel
private theorem c3_54_3 : rangeCheck 36 12 f3_54 = true := by decide +kernel
private theorem c3_54_4 : rangeCheck 48 7 f3_54 = true := by decide +kernel
private theorem c3_54_m_24 : rangeCheck 0 24 f3_54 = true := concatenate 0 12 12 c3_54_0 c3_54_1
private theorem c3_54_m_36 : rangeCheck 0 36 f3_54 = true := concatenate 0 24 12 c3_54_m_24 c3_54_2
private theorem c3_54_m_48 : rangeCheck 0 48 f3_54 = true := concatenate 0 36 12 c3_54_m_36 c3_54_3
private theorem c3_54_m_55 : rangeCheck 0 55 f3_54 = true := concatenate 0 48 7 c3_54_m_48 c3_54_4
private theorem h3_54 : StepInput 54 p s2_54 d3_54 t3_54 s3_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_54_m_55 (by omega) (by omega)
private def d4_54 : Vec := f5Fixture 11 54 4
private def t4_54 : Vec := f5Fixture 12 54 4
private def s4_54 : Vec := f5Fixture 10 54 4
private def f4_54 : Nat → Bool := streamI 54 p s3_54 d4_54 t4_54 s4_54 colsGL
private theorem c4_54_0 : rangeCheck 0 12 f4_54 = true := by decide +kernel
private theorem c4_54_1 : rangeCheck 12 12 f4_54 = true := by decide +kernel
private theorem c4_54_2 : rangeCheck 24 12 f4_54 = true := by decide +kernel
private theorem c4_54_3 : rangeCheck 36 12 f4_54 = true := by decide +kernel
private theorem c4_54_4 : rangeCheck 48 7 f4_54 = true := by decide +kernel
private theorem c4_54_m_24 : rangeCheck 0 24 f4_54 = true := concatenate 0 12 12 c4_54_0 c4_54_1
private theorem c4_54_m_36 : rangeCheck 0 36 f4_54 = true := concatenate 0 24 12 c4_54_m_24 c4_54_2
private theorem c4_54_m_48 : rangeCheck 0 48 f4_54 = true := concatenate 0 36 12 c4_54_m_36 c4_54_3
private theorem c4_54_m_55 : rangeCheck 0 55 f4_54 = true := concatenate 0 48 7 c4_54_m_48 c4_54_4
private theorem h4_54 : StepInput 54 p s3_54 d4_54 t4_54 s4_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_54_m_55 (by omega) (by omega)
private def d5_54 : Vec := f5Fixture 11 54 5
private def t5_54 : Vec := f5Fixture 12 54 5
private def s5_54 : Vec := f5Fixture 10 54 5
private def f5_54 : Nat → Bool := streamI 54 p s4_54 d5_54 t5_54 s5_54 colsGL
private theorem c5_54_0 : rangeCheck 0 12 f5_54 = true := by decide +kernel
private theorem c5_54_1 : rangeCheck 12 12 f5_54 = true := by decide +kernel
private theorem c5_54_2 : rangeCheck 24 12 f5_54 = true := by decide +kernel
private theorem c5_54_3 : rangeCheck 36 12 f5_54 = true := by decide +kernel
private theorem c5_54_4 : rangeCheck 48 7 f5_54 = true := by decide +kernel
private theorem c5_54_m_24 : rangeCheck 0 24 f5_54 = true := concatenate 0 12 12 c5_54_0 c5_54_1
private theorem c5_54_m_36 : rangeCheck 0 36 f5_54 = true := concatenate 0 24 12 c5_54_m_24 c5_54_2
private theorem c5_54_m_48 : rangeCheck 0 48 f5_54 = true := concatenate 0 36 12 c5_54_m_36 c5_54_3
private theorem c5_54_m_55 : rangeCheck 0 55 f5_54 = true := concatenate 0 48 7 c5_54_m_48 c5_54_4
private theorem h5_54 : StepInput 54 p s4_54 d5_54 t5_54 s5_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_54_m_55 (by omega) (by omega)
private def d6_54 : Vec := f5Fixture 11 54 6
private def t6_54 : Vec := f5Fixture 12 54 6
private def s6_54 : Vec := f5Fixture 10 54 6
private def f6_54 : Nat → Bool := streamI 54 p s5_54 d6_54 t6_54 s6_54 colsG
private theorem c6_54_0 : rangeCheck 0 12 f6_54 = true := by decide +kernel
private theorem c6_54_1 : rangeCheck 12 12 f6_54 = true := by decide +kernel
private theorem c6_54_2 : rangeCheck 24 12 f6_54 = true := by decide +kernel
private theorem c6_54_3 : rangeCheck 36 12 f6_54 = true := by decide +kernel
private theorem c6_54_4 : rangeCheck 48 7 f6_54 = true := by decide +kernel
private theorem c6_54_m_24 : rangeCheck 0 24 f6_54 = true := concatenate 0 12 12 c6_54_0 c6_54_1
private theorem c6_54_m_36 : rangeCheck 0 36 f6_54 = true := concatenate 0 24 12 c6_54_m_24 c6_54_2
private theorem c6_54_m_48 : rangeCheck 0 48 f6_54 = true := concatenate 0 36 12 c6_54_m_36 c6_54_3
private theorem c6_54_m_55 : rangeCheck 0 55 f6_54 = true := concatenate 0 48 7 c6_54_m_48 c6_54_4
private theorem h6_54 : StepInput 54 p s5_54 d6_54 t6_54 s6_54 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_54_m_55 (by omega) (by omega)
private def d7_54 : Vec := f5Fixture 11 54 7
private def t7_54 : Vec := f5Fixture 12 54 7
private def s7_54 : Vec := f5Fixture 10 54 7
private def f7_54 : Nat → Bool := streamI 54 p s6_54 d7_54 t7_54 s7_54 colsGL
private theorem c7_54_0 : rangeCheck 0 12 f7_54 = true := by decide +kernel
private theorem c7_54_1 : rangeCheck 12 12 f7_54 = true := by decide +kernel
private theorem c7_54_2 : rangeCheck 24 12 f7_54 = true := by decide +kernel
private theorem c7_54_3 : rangeCheck 36 12 f7_54 = true := by decide +kernel
private theorem c7_54_4 : rangeCheck 48 7 f7_54 = true := by decide +kernel
private theorem c7_54_m_24 : rangeCheck 0 24 f7_54 = true := concatenate 0 12 12 c7_54_0 c7_54_1
private theorem c7_54_m_36 : rangeCheck 0 36 f7_54 = true := concatenate 0 24 12 c7_54_m_24 c7_54_2
private theorem c7_54_m_48 : rangeCheck 0 48 f7_54 = true := concatenate 0 36 12 c7_54_m_36 c7_54_3
private theorem c7_54_m_55 : rangeCheck 0 55 f7_54 = true := concatenate 0 48 7 c7_54_m_48 c7_54_4
private theorem h7_54 : StepInput 54 p s6_54 d7_54 t7_54 s7_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_54_m_55 (by omega) (by omega)
private def d8_54 : Vec := f5Fixture 11 54 8
private def t8_54 : Vec := f5Fixture 12 54 8
private def s8_54 : Vec := f5Fixture 10 54 8
private def f8_54 : Nat → Bool := streamI 54 p s7_54 d8_54 t8_54 s8_54 colsGL
private theorem c8_54_0 : rangeCheck 0 12 f8_54 = true := by decide +kernel
private theorem c8_54_1 : rangeCheck 12 12 f8_54 = true := by decide +kernel
private theorem c8_54_2 : rangeCheck 24 12 f8_54 = true := by decide +kernel
private theorem c8_54_3 : rangeCheck 36 12 f8_54 = true := by decide +kernel
private theorem c8_54_4 : rangeCheck 48 7 f8_54 = true := by decide +kernel
private theorem c8_54_m_24 : rangeCheck 0 24 f8_54 = true := concatenate 0 12 12 c8_54_0 c8_54_1
private theorem c8_54_m_36 : rangeCheck 0 36 f8_54 = true := concatenate 0 24 12 c8_54_m_24 c8_54_2
private theorem c8_54_m_48 : rangeCheck 0 48 f8_54 = true := concatenate 0 36 12 c8_54_m_36 c8_54_3
private theorem c8_54_m_55 : rangeCheck 0 55 f8_54 = true := concatenate 0 48 7 c8_54_m_48 c8_54_4
private theorem h8_54 : StepInput 54 p s7_54 d8_54 t8_54 s8_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_54_m_55 (by omega) (by omega)
private def d9_54 : Vec := f5Fixture 11 54 9
private def t9_54 : Vec := f5Fixture 12 54 9
private def s9_54 : Vec := f5Fixture 10 54 9
private def f9_54 : Nat → Bool := streamI 54 p s8_54 d9_54 t9_54 s9_54 colsGL
private theorem c9_54_0 : rangeCheck 0 12 f9_54 = true := by decide +kernel
private theorem c9_54_1 : rangeCheck 12 12 f9_54 = true := by decide +kernel
private theorem c9_54_2 : rangeCheck 24 12 f9_54 = true := by decide +kernel
private theorem c9_54_3 : rangeCheck 36 12 f9_54 = true := by decide +kernel
private theorem c9_54_4 : rangeCheck 48 7 f9_54 = true := by decide +kernel
private theorem c9_54_m_24 : rangeCheck 0 24 f9_54 = true := concatenate 0 12 12 c9_54_0 c9_54_1
private theorem c9_54_m_36 : rangeCheck 0 36 f9_54 = true := concatenate 0 24 12 c9_54_m_24 c9_54_2
private theorem c9_54_m_48 : rangeCheck 0 48 f9_54 = true := concatenate 0 36 12 c9_54_m_36 c9_54_3
private theorem c9_54_m_55 : rangeCheck 0 55 f9_54 = true := concatenate 0 48 7 c9_54_m_48 c9_54_4
private theorem h9_54 : StepInput 54 p s8_54 d9_54 t9_54 s9_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_54_m_55 (by omega) (by omega)
private def d10_54 : Vec := f5Fixture 11 54 10
private def t10_54 : Vec := f5Fixture 12 54 10
private def s10_54 : Vec := f5Fixture 10 54 10
private def f10_54 : Nat → Bool := streamI 54 p s9_54 d10_54 t10_54 s10_54 colsGL
private theorem c10_54_0 : rangeCheck 0 12 f10_54 = true := by decide +kernel
private theorem c10_54_1 : rangeCheck 12 12 f10_54 = true := by decide +kernel
private theorem c10_54_2 : rangeCheck 24 12 f10_54 = true := by decide +kernel
private theorem c10_54_3 : rangeCheck 36 12 f10_54 = true := by decide +kernel
private theorem c10_54_4 : rangeCheck 48 7 f10_54 = true := by decide +kernel
private theorem c10_54_m_24 : rangeCheck 0 24 f10_54 = true := concatenate 0 12 12 c10_54_0 c10_54_1
private theorem c10_54_m_36 : rangeCheck 0 36 f10_54 = true := concatenate 0 24 12 c10_54_m_24 c10_54_2
private theorem c10_54_m_48 : rangeCheck 0 48 f10_54 = true := concatenate 0 36 12 c10_54_m_36 c10_54_3
private theorem c10_54_m_55 : rangeCheck 0 55 f10_54 = true := concatenate 0 48 7 c10_54_m_48 c10_54_4
private theorem h10_54 : StepInput 54 p s9_54 d10_54 t10_54 s10_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_54_m_55 (by omega) (by omega)
private def d11_54 : Vec := f5Fixture 11 54 11
private def t11_54 : Vec := f5Fixture 12 54 11
private def s11_54 : Vec := f5Fixture 10 54 11
private def f11_54 : Nat → Bool := streamI 54 p s10_54 d11_54 t11_54 s11_54 cols0
private theorem c11_54_0 : rangeCheck 0 12 f11_54 = true := by decide +kernel
private theorem c11_54_1 : rangeCheck 12 12 f11_54 = true := by decide +kernel
private theorem c11_54_2 : rangeCheck 24 12 f11_54 = true := by decide +kernel
private theorem c11_54_3 : rangeCheck 36 12 f11_54 = true := by decide +kernel
private theorem c11_54_4 : rangeCheck 48 7 f11_54 = true := by decide +kernel
private theorem c11_54_m_24 : rangeCheck 0 24 f11_54 = true := concatenate 0 12 12 c11_54_0 c11_54_1
private theorem c11_54_m_36 : rangeCheck 0 36 f11_54 = true := concatenate 0 24 12 c11_54_m_24 c11_54_2
private theorem c11_54_m_48 : rangeCheck 0 48 f11_54 = true := concatenate 0 36 12 c11_54_m_36 c11_54_3
private theorem c11_54_m_55 : rangeCheck 0 55 f11_54 = true := concatenate 0 48 7 c11_54_m_48 c11_54_4
private theorem h11_54 : StepInput 54 p s10_54 d11_54 t11_54 s11_54 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_54_m_55 (by omega) (by omega)
private def sums_54 : Vec := f5Fixture 13 54 0
private theorem rr_54_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_54 sums_54) = true := by decide +kernel
private theorem rr_54_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_54 sums_54) = true := by decide +kernel
private theorem rr_54_2 : rangeCheck 48 7 (fun z => rootRowOK z a s11_54 sums_54) = true := by decide +kernel
private theorem rr_54_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_54 sums_54) = true := concatenate 0 24 24 rr_54_0 rr_54_1
private theorem rr_54_m_55 : rangeCheck 0 55 (fun z => rootRowOK z a s11_54 sums_54) = true := concatenate 0 48 7 rr_54_m_48 rr_54_2
private theorem root_54 : rootRaw 54 p a s11_54 = 513929240383627491596250053945901601334251 := by
  rw [root_rows 54 p a s11_54 sums_54 (fun z hz => checked_range rr_54_m_55 (by omega) (by omega))]; decide +kernel
private theorem rm_54_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_54.getD z 0)) = true := by decide +kernel
private theorem rm_54_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_54.getD z 0)) = true := by decide +kernel
private theorem rm_54_2 : rangeCheck 48 7 (fun z => rowMaxOK z (s5_54.getD z 0)) = true := by decide +kernel
private theorem rm_54_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_54.getD z 0)) = true := concatenate 0 24 24 rm_54_0 rm_54_1
private theorem rm_54_m_55 : rangeCheck 0 55 (fun z => rowMaxOK z (s5_54.getD z 0)) = true := concatenate 0 48 7 rm_54_m_48 rm_54_2
private theorem lo6val_54 : lower6Raw 54 p s5_54 = f5PredLo6 54 := by decide +kernel
private theorem state5_54 : f5State5 54 = matrix 54 s5_54 := by
  have ok := setup67.down (by decide : 54 ≤ 67)
  have hp : WeightsCorrect 54 (bins 16 54) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 54 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 54 s0_54 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_54_m_55 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 54 ≤ 113) _ _ p s0_54 d1_54 t1_54 s1_54 colsGL hp hkGL h1_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s1_54 d2_54 t2_54 s2_54 colsGL hp hkGL h2_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s2_54 d3_54 t3_54 s3_54 colsGL hp hkGL h3_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s3_54 d4_54 t4_54 s4_54 colsGL hp hkGL h4_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s4_54 d5_54 t5_54 s5_54 colsGL hp hkGL h5_54]
theorem lower6_54 (pick : Nat → Nat) (hpick : ∀ z ≤ 54, pick z ≤ z) :
    round (sum (54 + 1) fun z => read (bins 16 54) 54 z * read (f5State5 54) z (pick z)) ≤ f5PredLo6 54 := by
  have ok := setup67.down (by decide : 54 ≤ 67)
  rw [state5_54]
  exact (lower6_bound p s5_54 ok.weights (fun z hz => checked_range rm_54_m_55 (by omega) (by omega)) pick hpick).trans_eq lo6val_54
theorem replay_54 : f5Inside 54 = f5Predicted 54 := by
  have ok := setup67.down (by decide : 54 ≤ 67)
  have hp : WeightsCorrect 54 (bins 16 54) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 54 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 54 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 54 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_54]
  rw [mat_step (by decide : 54 ≤ 113) _ _ p s5_54 d6_54 t6_54 s6_54 colsG hp hkG h6_54]; simp only [iterate]
  rw [mat_step (by decide : 54 ≤ 113) _ _ p s6_54 d7_54 t7_54 s7_54 colsGL hp hkGL h7_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s7_54 d8_54 t8_54 s8_54 colsGL hp hkGL h8_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s8_54 d9_54 t9_54 s9_54 colsGL hp hkGL h9_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s9_54 d10_54 t10_54 s10_54 colsGL hp hkGL h10_54,
      mat_step (by decide : 54 ≤ 113) _ _ p s10_54 d11_54 t11_54 s11_54 cols0 hp hk0 h11_54]
  exact ((root_correct p a s11_54 ok.weights ok.initial).trans root_54).trans (by decide +kernel)
private def u0_54 : Vec := f5Fixture 14 54 0
private theorem ust_54_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_54.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_54_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_54.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_54_2 : rangeCheck 48 7 (fun z => fastStartOK z (u0_54.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_54_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_54.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_54_0 ust_54_1
private theorem ust_54_m_55 : rangeCheck 0 55 (fun z => fastStartOK z (u0_54.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 7 ust_54_m_48 ust_54_2
private def ud1_54 : Vec := f5Fixture 15 54 1
private def ut1_54 : Vec := f5Fixture 16 54 1
private def u1_54 : Vec := f5Fixture 14 54 1
private def uf1_54 : Nat → Bool := streamI 54 p u0_54 ud1_54 ut1_54 u1_54 colsGL
private theorem uc1_54_0 : rangeCheck 0 12 uf1_54 = true := by decide +kernel
private theorem uc1_54_1 : rangeCheck 12 12 uf1_54 = true := by decide +kernel
private theorem uc1_54_2 : rangeCheck 24 12 uf1_54 = true := by decide +kernel
private theorem uc1_54_3 : rangeCheck 36 12 uf1_54 = true := by decide +kernel
private theorem uc1_54_4 : rangeCheck 48 7 uf1_54 = true := by decide +kernel
private theorem uc1_54_m_24 : rangeCheck 0 24 uf1_54 = true := concatenate 0 12 12 uc1_54_0 uc1_54_1
private theorem uc1_54_m_36 : rangeCheck 0 36 uf1_54 = true := concatenate 0 24 12 uc1_54_m_24 uc1_54_2
private theorem uc1_54_m_48 : rangeCheck 0 48 uf1_54 = true := concatenate 0 36 12 uc1_54_m_36 uc1_54_3
private theorem uc1_54_m_55 : rangeCheck 0 55 uf1_54 = true := concatenate 0 48 7 uc1_54_m_48 uc1_54_4
private theorem uh1_54 : StepInput 54 p u0_54 ud1_54 ut1_54 u1_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_54_m_55 (by omega) (by omega)
private def ud2_54 : Vec := f5Fixture 15 54 2
private def ut2_54 : Vec := f5Fixture 16 54 2
private def u2_54 : Vec := f5Fixture 14 54 2
private def uf2_54 : Nat → Bool := streamI 54 p u1_54 ud2_54 ut2_54 u2_54 colsGL
private theorem uc2_54_0 : rangeCheck 0 12 uf2_54 = true := by decide +kernel
private theorem uc2_54_1 : rangeCheck 12 12 uf2_54 = true := by decide +kernel
private theorem uc2_54_2 : rangeCheck 24 12 uf2_54 = true := by decide +kernel
private theorem uc2_54_3 : rangeCheck 36 12 uf2_54 = true := by decide +kernel
private theorem uc2_54_4 : rangeCheck 48 7 uf2_54 = true := by decide +kernel
private theorem uc2_54_m_24 : rangeCheck 0 24 uf2_54 = true := concatenate 0 12 12 uc2_54_0 uc2_54_1
private theorem uc2_54_m_36 : rangeCheck 0 36 uf2_54 = true := concatenate 0 24 12 uc2_54_m_24 uc2_54_2
private theorem uc2_54_m_48 : rangeCheck 0 48 uf2_54 = true := concatenate 0 36 12 uc2_54_m_36 uc2_54_3
private theorem uc2_54_m_55 : rangeCheck 0 55 uf2_54 = true := concatenate 0 48 7 uc2_54_m_48 uc2_54_4
private theorem uh2_54 : StepInput 54 p u1_54 ud2_54 ut2_54 u2_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_54_m_55 (by omega) (by omega)
private def ud3_54 : Vec := f5Fixture 15 54 3
private def ut3_54 : Vec := f5Fixture 16 54 3
private def u3_54 : Vec := f5Fixture 14 54 3
private def uf3_54 : Nat → Bool := streamI 54 p u2_54 ud3_54 ut3_54 u3_54 colsGL
private theorem uc3_54_0 : rangeCheck 0 12 uf3_54 = true := by decide +kernel
private theorem uc3_54_1 : rangeCheck 12 12 uf3_54 = true := by decide +kernel
private theorem uc3_54_2 : rangeCheck 24 12 uf3_54 = true := by decide +kernel
private theorem uc3_54_3 : rangeCheck 36 12 uf3_54 = true := by decide +kernel
private theorem uc3_54_4 : rangeCheck 48 7 uf3_54 = true := by decide +kernel
private theorem uc3_54_m_24 : rangeCheck 0 24 uf3_54 = true := concatenate 0 12 12 uc3_54_0 uc3_54_1
private theorem uc3_54_m_36 : rangeCheck 0 36 uf3_54 = true := concatenate 0 24 12 uc3_54_m_24 uc3_54_2
private theorem uc3_54_m_48 : rangeCheck 0 48 uf3_54 = true := concatenate 0 36 12 uc3_54_m_36 uc3_54_3
private theorem uc3_54_m_55 : rangeCheck 0 55 uf3_54 = true := concatenate 0 48 7 uc3_54_m_48 uc3_54_4
private theorem uh3_54 : StepInput 54 p u2_54 ud3_54 ut3_54 u3_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_54_m_55 (by omega) (by omega)
private def ud4_54 : Vec := f5Fixture 15 54 4
private def ut4_54 : Vec := f5Fixture 16 54 4
private def u4_54 : Vec := f5Fixture 14 54 4
private def uf4_54 : Nat → Bool := streamI 54 p u3_54 ud4_54 ut4_54 u4_54 colsGL
private theorem uc4_54_0 : rangeCheck 0 12 uf4_54 = true := by decide +kernel
private theorem uc4_54_1 : rangeCheck 12 12 uf4_54 = true := by decide +kernel
private theorem uc4_54_2 : rangeCheck 24 12 uf4_54 = true := by decide +kernel
private theorem uc4_54_3 : rangeCheck 36 12 uf4_54 = true := by decide +kernel
private theorem uc4_54_4 : rangeCheck 48 7 uf4_54 = true := by decide +kernel
private theorem uc4_54_m_24 : rangeCheck 0 24 uf4_54 = true := concatenate 0 12 12 uc4_54_0 uc4_54_1
private theorem uc4_54_m_36 : rangeCheck 0 36 uf4_54 = true := concatenate 0 24 12 uc4_54_m_24 uc4_54_2
private theorem uc4_54_m_48 : rangeCheck 0 48 uf4_54 = true := concatenate 0 36 12 uc4_54_m_36 uc4_54_3
private theorem uc4_54_m_55 : rangeCheck 0 55 uf4_54 = true := concatenate 0 48 7 uc4_54_m_48 uc4_54_4
private theorem uh4_54 : StepInput 54 p u3_54 ud4_54 ut4_54 u4_54 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_54_m_55 (by omega) (by omega)
private def ud5_54 : Vec := f5Fixture 15 54 5
private def ut5_54 : Vec := f5Fixture 16 54 5
private def u5_54 : Vec := f5Fixture 14 54 5
private def uf5_54 : Nat → Bool := streamI 54 p u4_54 ud5_54 ut5_54 u5_54 cols0
private theorem uc5_54_0 : rangeCheck 0 12 uf5_54 = true := by decide +kernel
private theorem uc5_54_1 : rangeCheck 12 12 uf5_54 = true := by decide +kernel
private theorem uc5_54_2 : rangeCheck 24 12 uf5_54 = true := by decide +kernel
private theorem uc5_54_3 : rangeCheck 36 12 uf5_54 = true := by decide +kernel
private theorem uc5_54_4 : rangeCheck 48 7 uf5_54 = true := by decide +kernel
private theorem uc5_54_m_24 : rangeCheck 0 24 uf5_54 = true := concatenate 0 12 12 uc5_54_0 uc5_54_1
private theorem uc5_54_m_36 : rangeCheck 0 36 uf5_54 = true := concatenate 0 24 12 uc5_54_m_24 uc5_54_2
private theorem uc5_54_m_48 : rangeCheck 0 48 uf5_54 = true := concatenate 0 36 12 uc5_54_m_36 uc5_54_3
private theorem uc5_54_m_55 : rangeCheck 0 55 uf5_54 = true := concatenate 0 48 7 uc5_54_m_48 uc5_54_4
private theorem uh5_54 : StepInput 54 p u4_54 ud5_54 ut5_54 u5_54 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_54_m_55 (by omega) (by omega)
private def usums_54 : Vec := f5Fixture 17 54 0
private theorem urr_54_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_54 usums_54) = true := by decide +kernel
private theorem urr_54_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_54 usums_54) = true := by decide +kernel
private theorem urr_54_2 : rangeCheck 48 7 (fun z => rootRowOK z a u5_54 usums_54) = true := by decide +kernel
private theorem urr_54_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_54 usums_54) = true := concatenate 0 24 24 urr_54_0 urr_54_1
private theorem urr_54_m_55 : rangeCheck 0 55 (fun z => rootRowOK z a u5_54 usums_54) = true := concatenate 0 48 7 urr_54_m_48 urr_54_2
private theorem uroot_54 : rootRaw 54 p a u5_54 = 3199993952516748348245063246732704952629184069777750807 := by
  rw [root_rows 54 p a u5_54 usums_54 (fun z hz => checked_range urr_54_m_55 (by omega) (by omega))]; decide +kernel
theorem upper6_54 : f5InUpper6 54 = f5PredUp6 54 := by
  have ok := setup67.down (by decide : 54 ≤ 67)
  have hp : WeightsCorrect 54 (bins 16 54) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 54 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 54 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 54 u0_54 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_54_m_55 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 54 ≤ 113) _ _ p u0_54 ud1_54 ut1_54 u1_54 colsGL hp hkGL uh1_54,
      mat_step (by decide : 54 ≤ 113) _ _ p u1_54 ud2_54 ut2_54 u2_54 colsGL hp hkGL uh2_54,
      mat_step (by decide : 54 ≤ 113) _ _ p u2_54 ud3_54 ut3_54 u3_54 colsGL hp hkGL uh3_54,
      mat_step (by decide : 54 ≤ 113) _ _ p u3_54 ud4_54 ut4_54 u4_54 colsGL hp hkGL uh4_54,
      mat_step (by decide : 54 ≤ 113) _ _ p u4_54 ud5_54 ut5_54 u5_54 cols0 hp hk0 uh5_54]
  exact ((root_correct p a u5_54 ok.weights ok.initial).trans uroot_54).trans (by decide +kernel)
end Q54

section Q55
private def s0_55 : Vec := f5Fixture 10 55 0
private theorem st_55_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_55.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_55_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_55.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_55_2 : rangeCheck 48 8 (fun z => fastStartOK z (s0_55.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_55_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_55.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_55_0 st_55_1
private theorem st_55_m_56 : rangeCheck 0 56 (fun z => fastStartOK z (s0_55.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 8 st_55_m_48 st_55_2
private def d1_55 : Vec := f5Fixture 11 55 1
private def t1_55 : Vec := f5Fixture 12 55 1
private def s1_55 : Vec := f5Fixture 10 55 1
private def f1_55 : Nat → Bool := streamI 55 p s0_55 d1_55 t1_55 s1_55 colsGL
private theorem c1_55_0 : rangeCheck 0 12 f1_55 = true := by decide +kernel
private theorem c1_55_1 : rangeCheck 12 12 f1_55 = true := by decide +kernel
private theorem c1_55_2 : rangeCheck 24 12 f1_55 = true := by decide +kernel
private theorem c1_55_3 : rangeCheck 36 12 f1_55 = true := by decide +kernel
private theorem c1_55_4 : rangeCheck 48 8 f1_55 = true := by decide +kernel
private theorem c1_55_m_24 : rangeCheck 0 24 f1_55 = true := concatenate 0 12 12 c1_55_0 c1_55_1
private theorem c1_55_m_36 : rangeCheck 0 36 f1_55 = true := concatenate 0 24 12 c1_55_m_24 c1_55_2
private theorem c1_55_m_48 : rangeCheck 0 48 f1_55 = true := concatenate 0 36 12 c1_55_m_36 c1_55_3
private theorem c1_55_m_56 : rangeCheck 0 56 f1_55 = true := concatenate 0 48 8 c1_55_m_48 c1_55_4
private theorem h1_55 : StepInput 55 p s0_55 d1_55 t1_55 s1_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_55_m_56 (by omega) (by omega)
private def d2_55 : Vec := f5Fixture 11 55 2
private def t2_55 : Vec := f5Fixture 12 55 2
private def s2_55 : Vec := f5Fixture 10 55 2
private def f2_55 : Nat → Bool := streamI 55 p s1_55 d2_55 t2_55 s2_55 colsGL
private theorem c2_55_0 : rangeCheck 0 12 f2_55 = true := by decide +kernel
private theorem c2_55_1 : rangeCheck 12 12 f2_55 = true := by decide +kernel
private theorem c2_55_2 : rangeCheck 24 12 f2_55 = true := by decide +kernel
private theorem c2_55_3 : rangeCheck 36 12 f2_55 = true := by decide +kernel
private theorem c2_55_4 : rangeCheck 48 8 f2_55 = true := by decide +kernel
private theorem c2_55_m_24 : rangeCheck 0 24 f2_55 = true := concatenate 0 12 12 c2_55_0 c2_55_1
private theorem c2_55_m_36 : rangeCheck 0 36 f2_55 = true := concatenate 0 24 12 c2_55_m_24 c2_55_2
private theorem c2_55_m_48 : rangeCheck 0 48 f2_55 = true := concatenate 0 36 12 c2_55_m_36 c2_55_3
private theorem c2_55_m_56 : rangeCheck 0 56 f2_55 = true := concatenate 0 48 8 c2_55_m_48 c2_55_4
private theorem h2_55 : StepInput 55 p s1_55 d2_55 t2_55 s2_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_55_m_56 (by omega) (by omega)
private def d3_55 : Vec := f5Fixture 11 55 3
private def t3_55 : Vec := f5Fixture 12 55 3
private def s3_55 : Vec := f5Fixture 10 55 3
private def f3_55 : Nat → Bool := streamI 55 p s2_55 d3_55 t3_55 s3_55 colsGL
private theorem c3_55_0 : rangeCheck 0 12 f3_55 = true := by decide +kernel
private theorem c3_55_1 : rangeCheck 12 12 f3_55 = true := by decide +kernel
private theorem c3_55_2 : rangeCheck 24 12 f3_55 = true := by decide +kernel
private theorem c3_55_3 : rangeCheck 36 12 f3_55 = true := by decide +kernel
private theorem c3_55_4 : rangeCheck 48 8 f3_55 = true := by decide +kernel
private theorem c3_55_m_24 : rangeCheck 0 24 f3_55 = true := concatenate 0 12 12 c3_55_0 c3_55_1
private theorem c3_55_m_36 : rangeCheck 0 36 f3_55 = true := concatenate 0 24 12 c3_55_m_24 c3_55_2
private theorem c3_55_m_48 : rangeCheck 0 48 f3_55 = true := concatenate 0 36 12 c3_55_m_36 c3_55_3
private theorem c3_55_m_56 : rangeCheck 0 56 f3_55 = true := concatenate 0 48 8 c3_55_m_48 c3_55_4
private theorem h3_55 : StepInput 55 p s2_55 d3_55 t3_55 s3_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_55_m_56 (by omega) (by omega)
private def d4_55 : Vec := f5Fixture 11 55 4
private def t4_55 : Vec := f5Fixture 12 55 4
private def s4_55 : Vec := f5Fixture 10 55 4
private def f4_55 : Nat → Bool := streamI 55 p s3_55 d4_55 t4_55 s4_55 colsGL
private theorem c4_55_0 : rangeCheck 0 12 f4_55 = true := by decide +kernel
private theorem c4_55_1 : rangeCheck 12 12 f4_55 = true := by decide +kernel
private theorem c4_55_2 : rangeCheck 24 12 f4_55 = true := by decide +kernel
private theorem c4_55_3 : rangeCheck 36 12 f4_55 = true := by decide +kernel
private theorem c4_55_4 : rangeCheck 48 8 f4_55 = true := by decide +kernel
private theorem c4_55_m_24 : rangeCheck 0 24 f4_55 = true := concatenate 0 12 12 c4_55_0 c4_55_1
private theorem c4_55_m_36 : rangeCheck 0 36 f4_55 = true := concatenate 0 24 12 c4_55_m_24 c4_55_2
private theorem c4_55_m_48 : rangeCheck 0 48 f4_55 = true := concatenate 0 36 12 c4_55_m_36 c4_55_3
private theorem c4_55_m_56 : rangeCheck 0 56 f4_55 = true := concatenate 0 48 8 c4_55_m_48 c4_55_4
private theorem h4_55 : StepInput 55 p s3_55 d4_55 t4_55 s4_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_55_m_56 (by omega) (by omega)
private def d5_55 : Vec := f5Fixture 11 55 5
private def t5_55 : Vec := f5Fixture 12 55 5
private def s5_55 : Vec := f5Fixture 10 55 5
private def f5_55 : Nat → Bool := streamI 55 p s4_55 d5_55 t5_55 s5_55 colsGL
private theorem c5_55_0 : rangeCheck 0 12 f5_55 = true := by decide +kernel
private theorem c5_55_1 : rangeCheck 12 12 f5_55 = true := by decide +kernel
private theorem c5_55_2 : rangeCheck 24 12 f5_55 = true := by decide +kernel
private theorem c5_55_3 : rangeCheck 36 12 f5_55 = true := by decide +kernel
private theorem c5_55_4 : rangeCheck 48 8 f5_55 = true := by decide +kernel
private theorem c5_55_m_24 : rangeCheck 0 24 f5_55 = true := concatenate 0 12 12 c5_55_0 c5_55_1
private theorem c5_55_m_36 : rangeCheck 0 36 f5_55 = true := concatenate 0 24 12 c5_55_m_24 c5_55_2
private theorem c5_55_m_48 : rangeCheck 0 48 f5_55 = true := concatenate 0 36 12 c5_55_m_36 c5_55_3
private theorem c5_55_m_56 : rangeCheck 0 56 f5_55 = true := concatenate 0 48 8 c5_55_m_48 c5_55_4
private theorem h5_55 : StepInput 55 p s4_55 d5_55 t5_55 s5_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_55_m_56 (by omega) (by omega)
private def d6_55 : Vec := f5Fixture 11 55 6
private def t6_55 : Vec := f5Fixture 12 55 6
private def s6_55 : Vec := f5Fixture 10 55 6
private def f6_55 : Nat → Bool := streamI 55 p s5_55 d6_55 t6_55 s6_55 colsG
private theorem c6_55_0 : rangeCheck 0 12 f6_55 = true := by decide +kernel
private theorem c6_55_1 : rangeCheck 12 12 f6_55 = true := by decide +kernel
private theorem c6_55_2 : rangeCheck 24 12 f6_55 = true := by decide +kernel
private theorem c6_55_3 : rangeCheck 36 12 f6_55 = true := by decide +kernel
private theorem c6_55_4 : rangeCheck 48 8 f6_55 = true := by decide +kernel
private theorem c6_55_m_24 : rangeCheck 0 24 f6_55 = true := concatenate 0 12 12 c6_55_0 c6_55_1
private theorem c6_55_m_36 : rangeCheck 0 36 f6_55 = true := concatenate 0 24 12 c6_55_m_24 c6_55_2
private theorem c6_55_m_48 : rangeCheck 0 48 f6_55 = true := concatenate 0 36 12 c6_55_m_36 c6_55_3
private theorem c6_55_m_56 : rangeCheck 0 56 f6_55 = true := concatenate 0 48 8 c6_55_m_48 c6_55_4
private theorem h6_55 : StepInput 55 p s5_55 d6_55 t6_55 s6_55 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_55_m_56 (by omega) (by omega)
private def d7_55 : Vec := f5Fixture 11 55 7
private def t7_55 : Vec := f5Fixture 12 55 7
private def s7_55 : Vec := f5Fixture 10 55 7
private def f7_55 : Nat → Bool := streamI 55 p s6_55 d7_55 t7_55 s7_55 colsGL
private theorem c7_55_0 : rangeCheck 0 12 f7_55 = true := by decide +kernel
private theorem c7_55_1 : rangeCheck 12 12 f7_55 = true := by decide +kernel
private theorem c7_55_2 : rangeCheck 24 12 f7_55 = true := by decide +kernel
private theorem c7_55_3 : rangeCheck 36 12 f7_55 = true := by decide +kernel
private theorem c7_55_4 : rangeCheck 48 8 f7_55 = true := by decide +kernel
private theorem c7_55_m_24 : rangeCheck 0 24 f7_55 = true := concatenate 0 12 12 c7_55_0 c7_55_1
private theorem c7_55_m_36 : rangeCheck 0 36 f7_55 = true := concatenate 0 24 12 c7_55_m_24 c7_55_2
private theorem c7_55_m_48 : rangeCheck 0 48 f7_55 = true := concatenate 0 36 12 c7_55_m_36 c7_55_3
private theorem c7_55_m_56 : rangeCheck 0 56 f7_55 = true := concatenate 0 48 8 c7_55_m_48 c7_55_4
private theorem h7_55 : StepInput 55 p s6_55 d7_55 t7_55 s7_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_55_m_56 (by omega) (by omega)
private def d8_55 : Vec := f5Fixture 11 55 8
private def t8_55 : Vec := f5Fixture 12 55 8
private def s8_55 : Vec := f5Fixture 10 55 8
private def f8_55 : Nat → Bool := streamI 55 p s7_55 d8_55 t8_55 s8_55 colsGL
private theorem c8_55_0 : rangeCheck 0 12 f8_55 = true := by decide +kernel
private theorem c8_55_1 : rangeCheck 12 12 f8_55 = true := by decide +kernel
private theorem c8_55_2 : rangeCheck 24 12 f8_55 = true := by decide +kernel
private theorem c8_55_3 : rangeCheck 36 12 f8_55 = true := by decide +kernel
private theorem c8_55_4 : rangeCheck 48 8 f8_55 = true := by decide +kernel
private theorem c8_55_m_24 : rangeCheck 0 24 f8_55 = true := concatenate 0 12 12 c8_55_0 c8_55_1
private theorem c8_55_m_36 : rangeCheck 0 36 f8_55 = true := concatenate 0 24 12 c8_55_m_24 c8_55_2
private theorem c8_55_m_48 : rangeCheck 0 48 f8_55 = true := concatenate 0 36 12 c8_55_m_36 c8_55_3
private theorem c8_55_m_56 : rangeCheck 0 56 f8_55 = true := concatenate 0 48 8 c8_55_m_48 c8_55_4
private theorem h8_55 : StepInput 55 p s7_55 d8_55 t8_55 s8_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_55_m_56 (by omega) (by omega)
private def d9_55 : Vec := f5Fixture 11 55 9
private def t9_55 : Vec := f5Fixture 12 55 9
private def s9_55 : Vec := f5Fixture 10 55 9
private def f9_55 : Nat → Bool := streamI 55 p s8_55 d9_55 t9_55 s9_55 colsGL
private theorem c9_55_0 : rangeCheck 0 12 f9_55 = true := by decide +kernel
private theorem c9_55_1 : rangeCheck 12 12 f9_55 = true := by decide +kernel
private theorem c9_55_2 : rangeCheck 24 12 f9_55 = true := by decide +kernel
private theorem c9_55_3 : rangeCheck 36 12 f9_55 = true := by decide +kernel
private theorem c9_55_4 : rangeCheck 48 8 f9_55 = true := by decide +kernel
private theorem c9_55_m_24 : rangeCheck 0 24 f9_55 = true := concatenate 0 12 12 c9_55_0 c9_55_1
private theorem c9_55_m_36 : rangeCheck 0 36 f9_55 = true := concatenate 0 24 12 c9_55_m_24 c9_55_2
private theorem c9_55_m_48 : rangeCheck 0 48 f9_55 = true := concatenate 0 36 12 c9_55_m_36 c9_55_3
private theorem c9_55_m_56 : rangeCheck 0 56 f9_55 = true := concatenate 0 48 8 c9_55_m_48 c9_55_4
private theorem h9_55 : StepInput 55 p s8_55 d9_55 t9_55 s9_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_55_m_56 (by omega) (by omega)
private def d10_55 : Vec := f5Fixture 11 55 10
private def t10_55 : Vec := f5Fixture 12 55 10
private def s10_55 : Vec := f5Fixture 10 55 10
private def f10_55 : Nat → Bool := streamI 55 p s9_55 d10_55 t10_55 s10_55 colsGL
private theorem c10_55_0 : rangeCheck 0 12 f10_55 = true := by decide +kernel
private theorem c10_55_1 : rangeCheck 12 12 f10_55 = true := by decide +kernel
private theorem c10_55_2 : rangeCheck 24 12 f10_55 = true := by decide +kernel
private theorem c10_55_3 : rangeCheck 36 12 f10_55 = true := by decide +kernel
private theorem c10_55_4 : rangeCheck 48 8 f10_55 = true := by decide +kernel
private theorem c10_55_m_24 : rangeCheck 0 24 f10_55 = true := concatenate 0 12 12 c10_55_0 c10_55_1
private theorem c10_55_m_36 : rangeCheck 0 36 f10_55 = true := concatenate 0 24 12 c10_55_m_24 c10_55_2
private theorem c10_55_m_48 : rangeCheck 0 48 f10_55 = true := concatenate 0 36 12 c10_55_m_36 c10_55_3
private theorem c10_55_m_56 : rangeCheck 0 56 f10_55 = true := concatenate 0 48 8 c10_55_m_48 c10_55_4
private theorem h10_55 : StepInput 55 p s9_55 d10_55 t10_55 s10_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_55_m_56 (by omega) (by omega)
private def d11_55 : Vec := f5Fixture 11 55 11
private def t11_55 : Vec := f5Fixture 12 55 11
private def s11_55 : Vec := f5Fixture 10 55 11
private def f11_55 : Nat → Bool := streamI 55 p s10_55 d11_55 t11_55 s11_55 cols0
private theorem c11_55_0 : rangeCheck 0 12 f11_55 = true := by decide +kernel
private theorem c11_55_1 : rangeCheck 12 12 f11_55 = true := by decide +kernel
private theorem c11_55_2 : rangeCheck 24 12 f11_55 = true := by decide +kernel
private theorem c11_55_3 : rangeCheck 36 12 f11_55 = true := by decide +kernel
private theorem c11_55_4 : rangeCheck 48 8 f11_55 = true := by decide +kernel
private theorem c11_55_m_24 : rangeCheck 0 24 f11_55 = true := concatenate 0 12 12 c11_55_0 c11_55_1
private theorem c11_55_m_36 : rangeCheck 0 36 f11_55 = true := concatenate 0 24 12 c11_55_m_24 c11_55_2
private theorem c11_55_m_48 : rangeCheck 0 48 f11_55 = true := concatenate 0 36 12 c11_55_m_36 c11_55_3
private theorem c11_55_m_56 : rangeCheck 0 56 f11_55 = true := concatenate 0 48 8 c11_55_m_48 c11_55_4
private theorem h11_55 : StepInput 55 p s10_55 d11_55 t11_55 s11_55 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_55_m_56 (by omega) (by omega)
private def sums_55 : Vec := f5Fixture 13 55 0
private theorem rr_55_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_55 sums_55) = true := by decide +kernel
private theorem rr_55_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_55 sums_55) = true := by decide +kernel
private theorem rr_55_2 : rangeCheck 48 8 (fun z => rootRowOK z a s11_55 sums_55) = true := by decide +kernel
private theorem rr_55_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_55 sums_55) = true := concatenate 0 24 24 rr_55_0 rr_55_1
private theorem rr_55_m_56 : rangeCheck 0 56 (fun z => rootRowOK z a s11_55 sums_55) = true := concatenate 0 48 8 rr_55_m_48 rr_55_2
private theorem root_55 : rootRaw 55 p a s11_55 = 690310488580404371171705751999499873412206 := by
  rw [root_rows 55 p a s11_55 sums_55 (fun z hz => checked_range rr_55_m_56 (by omega) (by omega))]; decide +kernel
private theorem rm_55_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_55.getD z 0)) = true := by decide +kernel
private theorem rm_55_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_55.getD z 0)) = true := by decide +kernel
private theorem rm_55_2 : rangeCheck 48 8 (fun z => rowMaxOK z (s5_55.getD z 0)) = true := by decide +kernel
private theorem rm_55_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_55.getD z 0)) = true := concatenate 0 24 24 rm_55_0 rm_55_1
private theorem rm_55_m_56 : rangeCheck 0 56 (fun z => rowMaxOK z (s5_55.getD z 0)) = true := concatenate 0 48 8 rm_55_m_48 rm_55_2
private theorem lo6val_55 : lower6Raw 55 p s5_55 = f5PredLo6 55 := by decide +kernel
private theorem state5_55 : f5State5 55 = matrix 55 s5_55 := by
  have ok := setup67.down (by decide : 55 ≤ 67)
  have hp : WeightsCorrect 55 (bins 16 55) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 55 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 55 s0_55 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_55_m_56 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 55 ≤ 113) _ _ p s0_55 d1_55 t1_55 s1_55 colsGL hp hkGL h1_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s1_55 d2_55 t2_55 s2_55 colsGL hp hkGL h2_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s2_55 d3_55 t3_55 s3_55 colsGL hp hkGL h3_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s3_55 d4_55 t4_55 s4_55 colsGL hp hkGL h4_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s4_55 d5_55 t5_55 s5_55 colsGL hp hkGL h5_55]
theorem lower6_55 (pick : Nat → Nat) (hpick : ∀ z ≤ 55, pick z ≤ z) :
    round (sum (55 + 1) fun z => read (bins 16 55) 55 z * read (f5State5 55) z (pick z)) ≤ f5PredLo6 55 := by
  have ok := setup67.down (by decide : 55 ≤ 67)
  rw [state5_55]
  exact (lower6_bound p s5_55 ok.weights (fun z hz => checked_range rm_55_m_56 (by omega) (by omega)) pick hpick).trans_eq lo6val_55
theorem replay_55 : f5Inside 55 = f5Predicted 55 := by
  have ok := setup67.down (by decide : 55 ≤ 67)
  have hp : WeightsCorrect 55 (bins 16 55) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 55 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 55 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 55 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_55]
  rw [mat_step (by decide : 55 ≤ 113) _ _ p s5_55 d6_55 t6_55 s6_55 colsG hp hkG h6_55]; simp only [iterate]
  rw [mat_step (by decide : 55 ≤ 113) _ _ p s6_55 d7_55 t7_55 s7_55 colsGL hp hkGL h7_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s7_55 d8_55 t8_55 s8_55 colsGL hp hkGL h8_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s8_55 d9_55 t9_55 s9_55 colsGL hp hkGL h9_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s9_55 d10_55 t10_55 s10_55 colsGL hp hkGL h10_55,
      mat_step (by decide : 55 ≤ 113) _ _ p s10_55 d11_55 t11_55 s11_55 cols0 hp hk0 h11_55]
  exact ((root_correct p a s11_55 ok.weights ok.initial).trans root_55).trans (by decide +kernel)
private def u0_55 : Vec := f5Fixture 14 55 0
private theorem ust_55_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_55.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_55_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_55.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_55_2 : rangeCheck 48 8 (fun z => fastStartOK z (u0_55.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_55_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_55.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_55_0 ust_55_1
private theorem ust_55_m_56 : rangeCheck 0 56 (fun z => fastStartOK z (u0_55.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 8 ust_55_m_48 ust_55_2
private def ud1_55 : Vec := f5Fixture 15 55 1
private def ut1_55 : Vec := f5Fixture 16 55 1
private def u1_55 : Vec := f5Fixture 14 55 1
private def uf1_55 : Nat → Bool := streamI 55 p u0_55 ud1_55 ut1_55 u1_55 colsGL
private theorem uc1_55_0 : rangeCheck 0 12 uf1_55 = true := by decide +kernel
private theorem uc1_55_1 : rangeCheck 12 12 uf1_55 = true := by decide +kernel
private theorem uc1_55_2 : rangeCheck 24 12 uf1_55 = true := by decide +kernel
private theorem uc1_55_3 : rangeCheck 36 12 uf1_55 = true := by decide +kernel
private theorem uc1_55_4 : rangeCheck 48 8 uf1_55 = true := by decide +kernel
private theorem uc1_55_m_24 : rangeCheck 0 24 uf1_55 = true := concatenate 0 12 12 uc1_55_0 uc1_55_1
private theorem uc1_55_m_36 : rangeCheck 0 36 uf1_55 = true := concatenate 0 24 12 uc1_55_m_24 uc1_55_2
private theorem uc1_55_m_48 : rangeCheck 0 48 uf1_55 = true := concatenate 0 36 12 uc1_55_m_36 uc1_55_3
private theorem uc1_55_m_56 : rangeCheck 0 56 uf1_55 = true := concatenate 0 48 8 uc1_55_m_48 uc1_55_4
private theorem uh1_55 : StepInput 55 p u0_55 ud1_55 ut1_55 u1_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_55_m_56 (by omega) (by omega)
private def ud2_55 : Vec := f5Fixture 15 55 2
private def ut2_55 : Vec := f5Fixture 16 55 2
private def u2_55 : Vec := f5Fixture 14 55 2
private def uf2_55 : Nat → Bool := streamI 55 p u1_55 ud2_55 ut2_55 u2_55 colsGL
private theorem uc2_55_0 : rangeCheck 0 12 uf2_55 = true := by decide +kernel
private theorem uc2_55_1 : rangeCheck 12 12 uf2_55 = true := by decide +kernel
private theorem uc2_55_2 : rangeCheck 24 12 uf2_55 = true := by decide +kernel
private theorem uc2_55_3 : rangeCheck 36 12 uf2_55 = true := by decide +kernel
private theorem uc2_55_4 : rangeCheck 48 8 uf2_55 = true := by decide +kernel
private theorem uc2_55_m_24 : rangeCheck 0 24 uf2_55 = true := concatenate 0 12 12 uc2_55_0 uc2_55_1
private theorem uc2_55_m_36 : rangeCheck 0 36 uf2_55 = true := concatenate 0 24 12 uc2_55_m_24 uc2_55_2
private theorem uc2_55_m_48 : rangeCheck 0 48 uf2_55 = true := concatenate 0 36 12 uc2_55_m_36 uc2_55_3
private theorem uc2_55_m_56 : rangeCheck 0 56 uf2_55 = true := concatenate 0 48 8 uc2_55_m_48 uc2_55_4
private theorem uh2_55 : StepInput 55 p u1_55 ud2_55 ut2_55 u2_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_55_m_56 (by omega) (by omega)
private def ud3_55 : Vec := f5Fixture 15 55 3
private def ut3_55 : Vec := f5Fixture 16 55 3
private def u3_55 : Vec := f5Fixture 14 55 3
private def uf3_55 : Nat → Bool := streamI 55 p u2_55 ud3_55 ut3_55 u3_55 colsGL
private theorem uc3_55_0 : rangeCheck 0 12 uf3_55 = true := by decide +kernel
private theorem uc3_55_1 : rangeCheck 12 12 uf3_55 = true := by decide +kernel
private theorem uc3_55_2 : rangeCheck 24 12 uf3_55 = true := by decide +kernel
private theorem uc3_55_3 : rangeCheck 36 12 uf3_55 = true := by decide +kernel
private theorem uc3_55_4 : rangeCheck 48 8 uf3_55 = true := by decide +kernel
private theorem uc3_55_m_24 : rangeCheck 0 24 uf3_55 = true := concatenate 0 12 12 uc3_55_0 uc3_55_1
private theorem uc3_55_m_36 : rangeCheck 0 36 uf3_55 = true := concatenate 0 24 12 uc3_55_m_24 uc3_55_2
private theorem uc3_55_m_48 : rangeCheck 0 48 uf3_55 = true := concatenate 0 36 12 uc3_55_m_36 uc3_55_3
private theorem uc3_55_m_56 : rangeCheck 0 56 uf3_55 = true := concatenate 0 48 8 uc3_55_m_48 uc3_55_4
private theorem uh3_55 : StepInput 55 p u2_55 ud3_55 ut3_55 u3_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_55_m_56 (by omega) (by omega)
private def ud4_55 : Vec := f5Fixture 15 55 4
private def ut4_55 : Vec := f5Fixture 16 55 4
private def u4_55 : Vec := f5Fixture 14 55 4
private def uf4_55 : Nat → Bool := streamI 55 p u3_55 ud4_55 ut4_55 u4_55 colsGL
private theorem uc4_55_0 : rangeCheck 0 12 uf4_55 = true := by decide +kernel
private theorem uc4_55_1 : rangeCheck 12 12 uf4_55 = true := by decide +kernel
private theorem uc4_55_2 : rangeCheck 24 12 uf4_55 = true := by decide +kernel
private theorem uc4_55_3 : rangeCheck 36 12 uf4_55 = true := by decide +kernel
private theorem uc4_55_4 : rangeCheck 48 8 uf4_55 = true := by decide +kernel
private theorem uc4_55_m_24 : rangeCheck 0 24 uf4_55 = true := concatenate 0 12 12 uc4_55_0 uc4_55_1
private theorem uc4_55_m_36 : rangeCheck 0 36 uf4_55 = true := concatenate 0 24 12 uc4_55_m_24 uc4_55_2
private theorem uc4_55_m_48 : rangeCheck 0 48 uf4_55 = true := concatenate 0 36 12 uc4_55_m_36 uc4_55_3
private theorem uc4_55_m_56 : rangeCheck 0 56 uf4_55 = true := concatenate 0 48 8 uc4_55_m_48 uc4_55_4
private theorem uh4_55 : StepInput 55 p u3_55 ud4_55 ut4_55 u4_55 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_55_m_56 (by omega) (by omega)
private def ud5_55 : Vec := f5Fixture 15 55 5
private def ut5_55 : Vec := f5Fixture 16 55 5
private def u5_55 : Vec := f5Fixture 14 55 5
private def uf5_55 : Nat → Bool := streamI 55 p u4_55 ud5_55 ut5_55 u5_55 cols0
private theorem uc5_55_0 : rangeCheck 0 12 uf5_55 = true := by decide +kernel
private theorem uc5_55_1 : rangeCheck 12 12 uf5_55 = true := by decide +kernel
private theorem uc5_55_2 : rangeCheck 24 12 uf5_55 = true := by decide +kernel
private theorem uc5_55_3 : rangeCheck 36 12 uf5_55 = true := by decide +kernel
private theorem uc5_55_4 : rangeCheck 48 8 uf5_55 = true := by decide +kernel
private theorem uc5_55_m_24 : rangeCheck 0 24 uf5_55 = true := concatenate 0 12 12 uc5_55_0 uc5_55_1
private theorem uc5_55_m_36 : rangeCheck 0 36 uf5_55 = true := concatenate 0 24 12 uc5_55_m_24 uc5_55_2
private theorem uc5_55_m_48 : rangeCheck 0 48 uf5_55 = true := concatenate 0 36 12 uc5_55_m_36 uc5_55_3
private theorem uc5_55_m_56 : rangeCheck 0 56 uf5_55 = true := concatenate 0 48 8 uc5_55_m_48 uc5_55_4
private theorem uh5_55 : StepInput 55 p u4_55 ud5_55 ut5_55 u5_55 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_55_m_56 (by omega) (by omega)
private def usums_55 : Vec := f5Fixture 17 55 0
private theorem urr_55_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_55 usums_55) = true := by decide +kernel
private theorem urr_55_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_55 usums_55) = true := by decide +kernel
private theorem urr_55_2 : rangeCheck 48 8 (fun z => rootRowOK z a u5_55 usums_55) = true := by decide +kernel
private theorem urr_55_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_55 usums_55) = true := concatenate 0 24 24 urr_55_0 urr_55_1
private theorem urr_55_m_56 : rangeCheck 0 56 (fun z => rootRowOK z a u5_55 usums_55) = true := concatenate 0 48 8 urr_55_m_48 urr_55_2
private theorem uroot_55 : rootRaw 55 p a u5_55 = 3734493345474252208418298629041866124054569118359629961 := by
  rw [root_rows 55 p a u5_55 usums_55 (fun z hz => checked_range urr_55_m_56 (by omega) (by omega))]; decide +kernel
theorem upper6_55 : f5InUpper6 55 = f5PredUp6 55 := by
  have ok := setup67.down (by decide : 55 ≤ 67)
  have hp : WeightsCorrect 55 (bins 16 55) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 55 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 55 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 55 u0_55 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_55_m_56 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 55 ≤ 113) _ _ p u0_55 ud1_55 ut1_55 u1_55 colsGL hp hkGL uh1_55,
      mat_step (by decide : 55 ≤ 113) _ _ p u1_55 ud2_55 ut2_55 u2_55 colsGL hp hkGL uh2_55,
      mat_step (by decide : 55 ≤ 113) _ _ p u2_55 ud3_55 ut3_55 u3_55 colsGL hp hkGL uh3_55,
      mat_step (by decide : 55 ≤ 113) _ _ p u3_55 ud4_55 ut4_55 u4_55 colsGL hp hkGL uh4_55,
      mat_step (by decide : 55 ≤ 113) _ _ p u4_55 ud5_55 ut5_55 u5_55 cols0 hp hk0 uh5_55]
  exact ((root_correct p a u5_55 ok.weights ok.initial).trans uroot_55).trans (by decide +kernel)
end Q55

section Q56
private def s0_56 : Vec := f5Fixture 10 56 0
private theorem st_56_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_56.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_56_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_56.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_56_2 : rangeCheck 48 9 (fun z => fastStartOK z (s0_56.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_56_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_56.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_56_0 st_56_1
private theorem st_56_m_57 : rangeCheck 0 57 (fun z => fastStartOK z (s0_56.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 9 st_56_m_48 st_56_2
private def d1_56 : Vec := f5Fixture 11 56 1
private def t1_56 : Vec := f5Fixture 12 56 1
private def s1_56 : Vec := f5Fixture 10 56 1
private def f1_56 : Nat → Bool := streamI 56 p s0_56 d1_56 t1_56 s1_56 colsGL
private theorem c1_56_0 : rangeCheck 0 12 f1_56 = true := by decide +kernel
private theorem c1_56_1 : rangeCheck 12 12 f1_56 = true := by decide +kernel
private theorem c1_56_2 : rangeCheck 24 12 f1_56 = true := by decide +kernel
private theorem c1_56_3 : rangeCheck 36 12 f1_56 = true := by decide +kernel
private theorem c1_56_4 : rangeCheck 48 9 f1_56 = true := by decide +kernel
private theorem c1_56_m_24 : rangeCheck 0 24 f1_56 = true := concatenate 0 12 12 c1_56_0 c1_56_1
private theorem c1_56_m_36 : rangeCheck 0 36 f1_56 = true := concatenate 0 24 12 c1_56_m_24 c1_56_2
private theorem c1_56_m_48 : rangeCheck 0 48 f1_56 = true := concatenate 0 36 12 c1_56_m_36 c1_56_3
private theorem c1_56_m_57 : rangeCheck 0 57 f1_56 = true := concatenate 0 48 9 c1_56_m_48 c1_56_4
private theorem h1_56 : StepInput 56 p s0_56 d1_56 t1_56 s1_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_56_m_57 (by omega) (by omega)
private def d2_56 : Vec := f5Fixture 11 56 2
private def t2_56 : Vec := f5Fixture 12 56 2
private def s2_56 : Vec := f5Fixture 10 56 2
private def f2_56 : Nat → Bool := streamI 56 p s1_56 d2_56 t2_56 s2_56 colsGL
private theorem c2_56_0 : rangeCheck 0 12 f2_56 = true := by decide +kernel
private theorem c2_56_1 : rangeCheck 12 12 f2_56 = true := by decide +kernel
private theorem c2_56_2 : rangeCheck 24 12 f2_56 = true := by decide +kernel
private theorem c2_56_3 : rangeCheck 36 12 f2_56 = true := by decide +kernel
private theorem c2_56_4 : rangeCheck 48 9 f2_56 = true := by decide +kernel
private theorem c2_56_m_24 : rangeCheck 0 24 f2_56 = true := concatenate 0 12 12 c2_56_0 c2_56_1
private theorem c2_56_m_36 : rangeCheck 0 36 f2_56 = true := concatenate 0 24 12 c2_56_m_24 c2_56_2
private theorem c2_56_m_48 : rangeCheck 0 48 f2_56 = true := concatenate 0 36 12 c2_56_m_36 c2_56_3
private theorem c2_56_m_57 : rangeCheck 0 57 f2_56 = true := concatenate 0 48 9 c2_56_m_48 c2_56_4
private theorem h2_56 : StepInput 56 p s1_56 d2_56 t2_56 s2_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_56_m_57 (by omega) (by omega)
private def d3_56 : Vec := f5Fixture 11 56 3
private def t3_56 : Vec := f5Fixture 12 56 3
private def s3_56 : Vec := f5Fixture 10 56 3
private def f3_56 : Nat → Bool := streamI 56 p s2_56 d3_56 t3_56 s3_56 colsGL
private theorem c3_56_0 : rangeCheck 0 12 f3_56 = true := by decide +kernel
private theorem c3_56_1 : rangeCheck 12 12 f3_56 = true := by decide +kernel
private theorem c3_56_2 : rangeCheck 24 12 f3_56 = true := by decide +kernel
private theorem c3_56_3 : rangeCheck 36 12 f3_56 = true := by decide +kernel
private theorem c3_56_4 : rangeCheck 48 9 f3_56 = true := by decide +kernel
private theorem c3_56_m_24 : rangeCheck 0 24 f3_56 = true := concatenate 0 12 12 c3_56_0 c3_56_1
private theorem c3_56_m_36 : rangeCheck 0 36 f3_56 = true := concatenate 0 24 12 c3_56_m_24 c3_56_2
private theorem c3_56_m_48 : rangeCheck 0 48 f3_56 = true := concatenate 0 36 12 c3_56_m_36 c3_56_3
private theorem c3_56_m_57 : rangeCheck 0 57 f3_56 = true := concatenate 0 48 9 c3_56_m_48 c3_56_4
private theorem h3_56 : StepInput 56 p s2_56 d3_56 t3_56 s3_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_56_m_57 (by omega) (by omega)
private def d4_56 : Vec := f5Fixture 11 56 4
private def t4_56 : Vec := f5Fixture 12 56 4
private def s4_56 : Vec := f5Fixture 10 56 4
private def f4_56 : Nat → Bool := streamI 56 p s3_56 d4_56 t4_56 s4_56 colsGL
private theorem c4_56_0 : rangeCheck 0 12 f4_56 = true := by decide +kernel
private theorem c4_56_1 : rangeCheck 12 12 f4_56 = true := by decide +kernel
private theorem c4_56_2 : rangeCheck 24 12 f4_56 = true := by decide +kernel
private theorem c4_56_3 : rangeCheck 36 12 f4_56 = true := by decide +kernel
private theorem c4_56_4 : rangeCheck 48 9 f4_56 = true := by decide +kernel
private theorem c4_56_m_24 : rangeCheck 0 24 f4_56 = true := concatenate 0 12 12 c4_56_0 c4_56_1
private theorem c4_56_m_36 : rangeCheck 0 36 f4_56 = true := concatenate 0 24 12 c4_56_m_24 c4_56_2
private theorem c4_56_m_48 : rangeCheck 0 48 f4_56 = true := concatenate 0 36 12 c4_56_m_36 c4_56_3
private theorem c4_56_m_57 : rangeCheck 0 57 f4_56 = true := concatenate 0 48 9 c4_56_m_48 c4_56_4
private theorem h4_56 : StepInput 56 p s3_56 d4_56 t4_56 s4_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_56_m_57 (by omega) (by omega)
private def d5_56 : Vec := f5Fixture 11 56 5
private def t5_56 : Vec := f5Fixture 12 56 5
private def s5_56 : Vec := f5Fixture 10 56 5
private def f5_56 : Nat → Bool := streamI 56 p s4_56 d5_56 t5_56 s5_56 colsGL
private theorem c5_56_0 : rangeCheck 0 12 f5_56 = true := by decide +kernel
private theorem c5_56_1 : rangeCheck 12 12 f5_56 = true := by decide +kernel
private theorem c5_56_2 : rangeCheck 24 12 f5_56 = true := by decide +kernel
private theorem c5_56_3 : rangeCheck 36 12 f5_56 = true := by decide +kernel
private theorem c5_56_4 : rangeCheck 48 9 f5_56 = true := by decide +kernel
private theorem c5_56_m_24 : rangeCheck 0 24 f5_56 = true := concatenate 0 12 12 c5_56_0 c5_56_1
private theorem c5_56_m_36 : rangeCheck 0 36 f5_56 = true := concatenate 0 24 12 c5_56_m_24 c5_56_2
private theorem c5_56_m_48 : rangeCheck 0 48 f5_56 = true := concatenate 0 36 12 c5_56_m_36 c5_56_3
private theorem c5_56_m_57 : rangeCheck 0 57 f5_56 = true := concatenate 0 48 9 c5_56_m_48 c5_56_4
private theorem h5_56 : StepInput 56 p s4_56 d5_56 t5_56 s5_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_56_m_57 (by omega) (by omega)
private def d6_56 : Vec := f5Fixture 11 56 6
private def t6_56 : Vec := f5Fixture 12 56 6
private def s6_56 : Vec := f5Fixture 10 56 6
private def f6_56 : Nat → Bool := streamI 56 p s5_56 d6_56 t6_56 s6_56 colsG
private theorem c6_56_0 : rangeCheck 0 12 f6_56 = true := by decide +kernel
private theorem c6_56_1 : rangeCheck 12 12 f6_56 = true := by decide +kernel
private theorem c6_56_2 : rangeCheck 24 12 f6_56 = true := by decide +kernel
private theorem c6_56_3 : rangeCheck 36 12 f6_56 = true := by decide +kernel
private theorem c6_56_4 : rangeCheck 48 9 f6_56 = true := by decide +kernel
private theorem c6_56_m_24 : rangeCheck 0 24 f6_56 = true := concatenate 0 12 12 c6_56_0 c6_56_1
private theorem c6_56_m_36 : rangeCheck 0 36 f6_56 = true := concatenate 0 24 12 c6_56_m_24 c6_56_2
private theorem c6_56_m_48 : rangeCheck 0 48 f6_56 = true := concatenate 0 36 12 c6_56_m_36 c6_56_3
private theorem c6_56_m_57 : rangeCheck 0 57 f6_56 = true := concatenate 0 48 9 c6_56_m_48 c6_56_4
private theorem h6_56 : StepInput 56 p s5_56 d6_56 t6_56 s6_56 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_56_m_57 (by omega) (by omega)
private def d7_56 : Vec := f5Fixture 11 56 7
private def t7_56 : Vec := f5Fixture 12 56 7
private def s7_56 : Vec := f5Fixture 10 56 7
private def f7_56 : Nat → Bool := streamI 56 p s6_56 d7_56 t7_56 s7_56 colsGL
private theorem c7_56_0 : rangeCheck 0 12 f7_56 = true := by decide +kernel
private theorem c7_56_1 : rangeCheck 12 12 f7_56 = true := by decide +kernel
private theorem c7_56_2 : rangeCheck 24 12 f7_56 = true := by decide +kernel
private theorem c7_56_3 : rangeCheck 36 12 f7_56 = true := by decide +kernel
private theorem c7_56_4 : rangeCheck 48 9 f7_56 = true := by decide +kernel
private theorem c7_56_m_24 : rangeCheck 0 24 f7_56 = true := concatenate 0 12 12 c7_56_0 c7_56_1
private theorem c7_56_m_36 : rangeCheck 0 36 f7_56 = true := concatenate 0 24 12 c7_56_m_24 c7_56_2
private theorem c7_56_m_48 : rangeCheck 0 48 f7_56 = true := concatenate 0 36 12 c7_56_m_36 c7_56_3
private theorem c7_56_m_57 : rangeCheck 0 57 f7_56 = true := concatenate 0 48 9 c7_56_m_48 c7_56_4
private theorem h7_56 : StepInput 56 p s6_56 d7_56 t7_56 s7_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_56_m_57 (by omega) (by omega)
private def d8_56 : Vec := f5Fixture 11 56 8
private def t8_56 : Vec := f5Fixture 12 56 8
private def s8_56 : Vec := f5Fixture 10 56 8
private def f8_56 : Nat → Bool := streamI 56 p s7_56 d8_56 t8_56 s8_56 colsGL
private theorem c8_56_0 : rangeCheck 0 12 f8_56 = true := by decide +kernel
private theorem c8_56_1 : rangeCheck 12 12 f8_56 = true := by decide +kernel
private theorem c8_56_2 : rangeCheck 24 12 f8_56 = true := by decide +kernel
private theorem c8_56_3 : rangeCheck 36 12 f8_56 = true := by decide +kernel
private theorem c8_56_4 : rangeCheck 48 9 f8_56 = true := by decide +kernel
private theorem c8_56_m_24 : rangeCheck 0 24 f8_56 = true := concatenate 0 12 12 c8_56_0 c8_56_1
private theorem c8_56_m_36 : rangeCheck 0 36 f8_56 = true := concatenate 0 24 12 c8_56_m_24 c8_56_2
private theorem c8_56_m_48 : rangeCheck 0 48 f8_56 = true := concatenate 0 36 12 c8_56_m_36 c8_56_3
private theorem c8_56_m_57 : rangeCheck 0 57 f8_56 = true := concatenate 0 48 9 c8_56_m_48 c8_56_4
private theorem h8_56 : StepInput 56 p s7_56 d8_56 t8_56 s8_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_56_m_57 (by omega) (by omega)
private def d9_56 : Vec := f5Fixture 11 56 9
private def t9_56 : Vec := f5Fixture 12 56 9
private def s9_56 : Vec := f5Fixture 10 56 9
private def f9_56 : Nat → Bool := streamI 56 p s8_56 d9_56 t9_56 s9_56 colsGL
private theorem c9_56_0 : rangeCheck 0 12 f9_56 = true := by decide +kernel
private theorem c9_56_1 : rangeCheck 12 12 f9_56 = true := by decide +kernel
private theorem c9_56_2 : rangeCheck 24 12 f9_56 = true := by decide +kernel
private theorem c9_56_3 : rangeCheck 36 12 f9_56 = true := by decide +kernel
private theorem c9_56_4 : rangeCheck 48 9 f9_56 = true := by decide +kernel
private theorem c9_56_m_24 : rangeCheck 0 24 f9_56 = true := concatenate 0 12 12 c9_56_0 c9_56_1
private theorem c9_56_m_36 : rangeCheck 0 36 f9_56 = true := concatenate 0 24 12 c9_56_m_24 c9_56_2
private theorem c9_56_m_48 : rangeCheck 0 48 f9_56 = true := concatenate 0 36 12 c9_56_m_36 c9_56_3
private theorem c9_56_m_57 : rangeCheck 0 57 f9_56 = true := concatenate 0 48 9 c9_56_m_48 c9_56_4
private theorem h9_56 : StepInput 56 p s8_56 d9_56 t9_56 s9_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_56_m_57 (by omega) (by omega)
private def d10_56 : Vec := f5Fixture 11 56 10
private def t10_56 : Vec := f5Fixture 12 56 10
private def s10_56 : Vec := f5Fixture 10 56 10
private def f10_56 : Nat → Bool := streamI 56 p s9_56 d10_56 t10_56 s10_56 colsGL
private theorem c10_56_0 : rangeCheck 0 12 f10_56 = true := by decide +kernel
private theorem c10_56_1 : rangeCheck 12 12 f10_56 = true := by decide +kernel
private theorem c10_56_2 : rangeCheck 24 12 f10_56 = true := by decide +kernel
private theorem c10_56_3 : rangeCheck 36 12 f10_56 = true := by decide +kernel
private theorem c10_56_4 : rangeCheck 48 9 f10_56 = true := by decide +kernel
private theorem c10_56_m_24 : rangeCheck 0 24 f10_56 = true := concatenate 0 12 12 c10_56_0 c10_56_1
private theorem c10_56_m_36 : rangeCheck 0 36 f10_56 = true := concatenate 0 24 12 c10_56_m_24 c10_56_2
private theorem c10_56_m_48 : rangeCheck 0 48 f10_56 = true := concatenate 0 36 12 c10_56_m_36 c10_56_3
private theorem c10_56_m_57 : rangeCheck 0 57 f10_56 = true := concatenate 0 48 9 c10_56_m_48 c10_56_4
private theorem h10_56 : StepInput 56 p s9_56 d10_56 t10_56 s10_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_56_m_57 (by omega) (by omega)
private def d11_56 : Vec := f5Fixture 11 56 11
private def t11_56 : Vec := f5Fixture 12 56 11
private def s11_56 : Vec := f5Fixture 10 56 11
private def f11_56 : Nat → Bool := streamI 56 p s10_56 d11_56 t11_56 s11_56 cols0
private theorem c11_56_0 : rangeCheck 0 12 f11_56 = true := by decide +kernel
private theorem c11_56_1 : rangeCheck 12 12 f11_56 = true := by decide +kernel
private theorem c11_56_2 : rangeCheck 24 12 f11_56 = true := by decide +kernel
private theorem c11_56_3 : rangeCheck 36 12 f11_56 = true := by decide +kernel
private theorem c11_56_4 : rangeCheck 48 9 f11_56 = true := by decide +kernel
private theorem c11_56_m_24 : rangeCheck 0 24 f11_56 = true := concatenate 0 12 12 c11_56_0 c11_56_1
private theorem c11_56_m_36 : rangeCheck 0 36 f11_56 = true := concatenate 0 24 12 c11_56_m_24 c11_56_2
private theorem c11_56_m_48 : rangeCheck 0 48 f11_56 = true := concatenate 0 36 12 c11_56_m_36 c11_56_3
private theorem c11_56_m_57 : rangeCheck 0 57 f11_56 = true := concatenate 0 48 9 c11_56_m_48 c11_56_4
private theorem h11_56 : StepInput 56 p s10_56 d11_56 t11_56 s11_56 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_56_m_57 (by omega) (by omega)
private def sums_56 : Vec := f5Fixture 13 56 0
private theorem rr_56_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_56 sums_56) = true := by decide +kernel
private theorem rr_56_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_56 sums_56) = true := by decide +kernel
private theorem rr_56_2 : rangeCheck 48 9 (fun z => rootRowOK z a s11_56 sums_56) = true := by decide +kernel
private theorem rr_56_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_56 sums_56) = true := concatenate 0 24 24 rr_56_0 rr_56_1
private theorem rr_56_m_57 : rangeCheck 0 57 (fun z => rootRowOK z a s11_56 sums_56) = true := concatenate 0 48 9 rr_56_m_48 rr_56_2
private theorem root_56 : rootRaw 56 p a s11_56 = 923749798675311742129913509966417292745168 := by
  rw [root_rows 56 p a s11_56 sums_56 (fun z hz => checked_range rr_56_m_57 (by omega) (by omega))]; decide +kernel
private theorem rm_56_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_56.getD z 0)) = true := by decide +kernel
private theorem rm_56_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_56.getD z 0)) = true := by decide +kernel
private theorem rm_56_2 : rangeCheck 48 9 (fun z => rowMaxOK z (s5_56.getD z 0)) = true := by decide +kernel
private theorem rm_56_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_56.getD z 0)) = true := concatenate 0 24 24 rm_56_0 rm_56_1
private theorem rm_56_m_57 : rangeCheck 0 57 (fun z => rowMaxOK z (s5_56.getD z 0)) = true := concatenate 0 48 9 rm_56_m_48 rm_56_2
private theorem lo6val_56 : lower6Raw 56 p s5_56 = f5PredLo6 56 := by decide +kernel
private theorem state5_56 : f5State5 56 = matrix 56 s5_56 := by
  have ok := setup67.down (by decide : 56 ≤ 67)
  have hp : WeightsCorrect 56 (bins 16 56) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 56 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 56 s0_56 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_56_m_57 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 56 ≤ 113) _ _ p s0_56 d1_56 t1_56 s1_56 colsGL hp hkGL h1_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s1_56 d2_56 t2_56 s2_56 colsGL hp hkGL h2_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s2_56 d3_56 t3_56 s3_56 colsGL hp hkGL h3_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s3_56 d4_56 t4_56 s4_56 colsGL hp hkGL h4_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s4_56 d5_56 t5_56 s5_56 colsGL hp hkGL h5_56]
theorem lower6_56 (pick : Nat → Nat) (hpick : ∀ z ≤ 56, pick z ≤ z) :
    round (sum (56 + 1) fun z => read (bins 16 56) 56 z * read (f5State5 56) z (pick z)) ≤ f5PredLo6 56 := by
  have ok := setup67.down (by decide : 56 ≤ 67)
  rw [state5_56]
  exact (lower6_bound p s5_56 ok.weights (fun z hz => checked_range rm_56_m_57 (by omega) (by omega)) pick hpick).trans_eq lo6val_56
theorem replay_56 : f5Inside 56 = f5Predicted 56 := by
  have ok := setup67.down (by decide : 56 ≤ 67)
  have hp : WeightsCorrect 56 (bins 16 56) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 56 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 56 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 56 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_56]
  rw [mat_step (by decide : 56 ≤ 113) _ _ p s5_56 d6_56 t6_56 s6_56 colsG hp hkG h6_56]; simp only [iterate]
  rw [mat_step (by decide : 56 ≤ 113) _ _ p s6_56 d7_56 t7_56 s7_56 colsGL hp hkGL h7_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s7_56 d8_56 t8_56 s8_56 colsGL hp hkGL h8_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s8_56 d9_56 t9_56 s9_56 colsGL hp hkGL h9_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s9_56 d10_56 t10_56 s10_56 colsGL hp hkGL h10_56,
      mat_step (by decide : 56 ≤ 113) _ _ p s10_56 d11_56 t11_56 s11_56 cols0 hp hk0 h11_56]
  exact ((root_correct p a s11_56 ok.weights ok.initial).trans root_56).trans (by decide +kernel)
private def u0_56 : Vec := f5Fixture 14 56 0
private theorem ust_56_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_56.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_56_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_56.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_56_2 : rangeCheck 48 9 (fun z => fastStartOK z (u0_56.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_56_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_56.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_56_0 ust_56_1
private theorem ust_56_m_57 : rangeCheck 0 57 (fun z => fastStartOK z (u0_56.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 9 ust_56_m_48 ust_56_2
private def ud1_56 : Vec := f5Fixture 15 56 1
private def ut1_56 : Vec := f5Fixture 16 56 1
private def u1_56 : Vec := f5Fixture 14 56 1
private def uf1_56 : Nat → Bool := streamI 56 p u0_56 ud1_56 ut1_56 u1_56 colsGL
private theorem uc1_56_0 : rangeCheck 0 12 uf1_56 = true := by decide +kernel
private theorem uc1_56_1 : rangeCheck 12 12 uf1_56 = true := by decide +kernel
private theorem uc1_56_2 : rangeCheck 24 12 uf1_56 = true := by decide +kernel
private theorem uc1_56_3 : rangeCheck 36 12 uf1_56 = true := by decide +kernel
private theorem uc1_56_4 : rangeCheck 48 9 uf1_56 = true := by decide +kernel
private theorem uc1_56_m_24 : rangeCheck 0 24 uf1_56 = true := concatenate 0 12 12 uc1_56_0 uc1_56_1
private theorem uc1_56_m_36 : rangeCheck 0 36 uf1_56 = true := concatenate 0 24 12 uc1_56_m_24 uc1_56_2
private theorem uc1_56_m_48 : rangeCheck 0 48 uf1_56 = true := concatenate 0 36 12 uc1_56_m_36 uc1_56_3
private theorem uc1_56_m_57 : rangeCheck 0 57 uf1_56 = true := concatenate 0 48 9 uc1_56_m_48 uc1_56_4
private theorem uh1_56 : StepInput 56 p u0_56 ud1_56 ut1_56 u1_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_56_m_57 (by omega) (by omega)
private def ud2_56 : Vec := f5Fixture 15 56 2
private def ut2_56 : Vec := f5Fixture 16 56 2
private def u2_56 : Vec := f5Fixture 14 56 2
private def uf2_56 : Nat → Bool := streamI 56 p u1_56 ud2_56 ut2_56 u2_56 colsGL
private theorem uc2_56_0 : rangeCheck 0 12 uf2_56 = true := by decide +kernel
private theorem uc2_56_1 : rangeCheck 12 12 uf2_56 = true := by decide +kernel
private theorem uc2_56_2 : rangeCheck 24 12 uf2_56 = true := by decide +kernel
private theorem uc2_56_3 : rangeCheck 36 12 uf2_56 = true := by decide +kernel
private theorem uc2_56_4 : rangeCheck 48 9 uf2_56 = true := by decide +kernel
private theorem uc2_56_m_24 : rangeCheck 0 24 uf2_56 = true := concatenate 0 12 12 uc2_56_0 uc2_56_1
private theorem uc2_56_m_36 : rangeCheck 0 36 uf2_56 = true := concatenate 0 24 12 uc2_56_m_24 uc2_56_2
private theorem uc2_56_m_48 : rangeCheck 0 48 uf2_56 = true := concatenate 0 36 12 uc2_56_m_36 uc2_56_3
private theorem uc2_56_m_57 : rangeCheck 0 57 uf2_56 = true := concatenate 0 48 9 uc2_56_m_48 uc2_56_4
private theorem uh2_56 : StepInput 56 p u1_56 ud2_56 ut2_56 u2_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_56_m_57 (by omega) (by omega)
private def ud3_56 : Vec := f5Fixture 15 56 3
private def ut3_56 : Vec := f5Fixture 16 56 3
private def u3_56 : Vec := f5Fixture 14 56 3
private def uf3_56 : Nat → Bool := streamI 56 p u2_56 ud3_56 ut3_56 u3_56 colsGL
private theorem uc3_56_0 : rangeCheck 0 12 uf3_56 = true := by decide +kernel
private theorem uc3_56_1 : rangeCheck 12 12 uf3_56 = true := by decide +kernel
private theorem uc3_56_2 : rangeCheck 24 12 uf3_56 = true := by decide +kernel
private theorem uc3_56_3 : rangeCheck 36 12 uf3_56 = true := by decide +kernel
private theorem uc3_56_4 : rangeCheck 48 9 uf3_56 = true := by decide +kernel
private theorem uc3_56_m_24 : rangeCheck 0 24 uf3_56 = true := concatenate 0 12 12 uc3_56_0 uc3_56_1
private theorem uc3_56_m_36 : rangeCheck 0 36 uf3_56 = true := concatenate 0 24 12 uc3_56_m_24 uc3_56_2
private theorem uc3_56_m_48 : rangeCheck 0 48 uf3_56 = true := concatenate 0 36 12 uc3_56_m_36 uc3_56_3
private theorem uc3_56_m_57 : rangeCheck 0 57 uf3_56 = true := concatenate 0 48 9 uc3_56_m_48 uc3_56_4
private theorem uh3_56 : StepInput 56 p u2_56 ud3_56 ut3_56 u3_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_56_m_57 (by omega) (by omega)
private def ud4_56 : Vec := f5Fixture 15 56 4
private def ut4_56 : Vec := f5Fixture 16 56 4
private def u4_56 : Vec := f5Fixture 14 56 4
private def uf4_56 : Nat → Bool := streamI 56 p u3_56 ud4_56 ut4_56 u4_56 colsGL
private theorem uc4_56_0 : rangeCheck 0 12 uf4_56 = true := by decide +kernel
private theorem uc4_56_1 : rangeCheck 12 12 uf4_56 = true := by decide +kernel
private theorem uc4_56_2 : rangeCheck 24 12 uf4_56 = true := by decide +kernel
private theorem uc4_56_3 : rangeCheck 36 12 uf4_56 = true := by decide +kernel
private theorem uc4_56_4 : rangeCheck 48 9 uf4_56 = true := by decide +kernel
private theorem uc4_56_m_24 : rangeCheck 0 24 uf4_56 = true := concatenate 0 12 12 uc4_56_0 uc4_56_1
private theorem uc4_56_m_36 : rangeCheck 0 36 uf4_56 = true := concatenate 0 24 12 uc4_56_m_24 uc4_56_2
private theorem uc4_56_m_48 : rangeCheck 0 48 uf4_56 = true := concatenate 0 36 12 uc4_56_m_36 uc4_56_3
private theorem uc4_56_m_57 : rangeCheck 0 57 uf4_56 = true := concatenate 0 48 9 uc4_56_m_48 uc4_56_4
private theorem uh4_56 : StepInput 56 p u3_56 ud4_56 ut4_56 u4_56 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_56_m_57 (by omega) (by omega)
private def ud5_56 : Vec := f5Fixture 15 56 5
private def ut5_56 : Vec := f5Fixture 16 56 5
private def u5_56 : Vec := f5Fixture 14 56 5
private def uf5_56 : Nat → Bool := streamI 56 p u4_56 ud5_56 ut5_56 u5_56 cols0
private theorem uc5_56_0 : rangeCheck 0 12 uf5_56 = true := by decide +kernel
private theorem uc5_56_1 : rangeCheck 12 12 uf5_56 = true := by decide +kernel
private theorem uc5_56_2 : rangeCheck 24 12 uf5_56 = true := by decide +kernel
private theorem uc5_56_3 : rangeCheck 36 12 uf5_56 = true := by decide +kernel
private theorem uc5_56_4 : rangeCheck 48 9 uf5_56 = true := by decide +kernel
private theorem uc5_56_m_24 : rangeCheck 0 24 uf5_56 = true := concatenate 0 12 12 uc5_56_0 uc5_56_1
private theorem uc5_56_m_36 : rangeCheck 0 36 uf5_56 = true := concatenate 0 24 12 uc5_56_m_24 uc5_56_2
private theorem uc5_56_m_48 : rangeCheck 0 48 uf5_56 = true := concatenate 0 36 12 uc5_56_m_36 uc5_56_3
private theorem uc5_56_m_57 : rangeCheck 0 57 uf5_56 = true := concatenate 0 48 9 uc5_56_m_48 uc5_56_4
private theorem uh5_56 : StepInput 56 p u4_56 ud5_56 ut5_56 u5_56 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_56_m_57 (by omega) (by omega)
private def usums_56 : Vec := f5Fixture 17 56 0
private theorem urr_56_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_56 usums_56) = true := by decide +kernel
private theorem urr_56_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_56 usums_56) = true := by decide +kernel
private theorem urr_56_2 : rangeCheck 48 9 (fun z => rootRowOK z a u5_56 usums_56) = true := by decide +kernel
private theorem urr_56_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_56 usums_56) = true := concatenate 0 24 24 urr_56_0 urr_56_1
private theorem urr_56_m_57 : rangeCheck 0 57 (fun z => rootRowOK z a u5_56 usums_56) = true := concatenate 0 48 9 urr_56_m_48 urr_56_2
private theorem uroot_56 : rootRaw 56 p a u5_56 = 4349197402811310010857218665927812875527989165859197417 := by
  rw [root_rows 56 p a u5_56 usums_56 (fun z hz => checked_range urr_56_m_57 (by omega) (by omega))]; decide +kernel
theorem upper6_56 : f5InUpper6 56 = f5PredUp6 56 := by
  have ok := setup67.down (by decide : 56 ≤ 67)
  have hp : WeightsCorrect 56 (bins 16 56) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 56 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 56 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 56 u0_56 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_56_m_57 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 56 ≤ 113) _ _ p u0_56 ud1_56 ut1_56 u1_56 colsGL hp hkGL uh1_56,
      mat_step (by decide : 56 ≤ 113) _ _ p u1_56 ud2_56 ut2_56 u2_56 colsGL hp hkGL uh2_56,
      mat_step (by decide : 56 ≤ 113) _ _ p u2_56 ud3_56 ut3_56 u3_56 colsGL hp hkGL uh3_56,
      mat_step (by decide : 56 ≤ 113) _ _ p u3_56 ud4_56 ut4_56 u4_56 colsGL hp hkGL uh4_56,
      mat_step (by decide : 56 ≤ 113) _ _ p u4_56 ud5_56 ut5_56 u5_56 cols0 hp hk0 uh5_56]
  exact ((root_correct p a u5_56 ok.weights ok.initial).trans uroot_56).trans (by decide +kernel)
end Q56

end ShrincsGolfCandidate.F5_2871.OccReplay5
