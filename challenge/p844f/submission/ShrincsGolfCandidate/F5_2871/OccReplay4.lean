import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay4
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

section Q51
private def s0_51 : Vec := f5Fixture 10 51 0
private theorem st_51_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_51.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_51_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_51.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_51_2 : rangeCheck 48 4 (fun z => fastStartOK z (s0_51.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_51_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_51.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_51_0 st_51_1
private theorem st_51_m_52 : rangeCheck 0 52 (fun z => fastStartOK z (s0_51.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 4 st_51_m_48 st_51_2
private def d1_51 : Vec := f5Fixture 11 51 1
private def t1_51 : Vec := f5Fixture 12 51 1
private def s1_51 : Vec := f5Fixture 10 51 1
private def f1_51 : Nat → Bool := streamI 51 p s0_51 d1_51 t1_51 s1_51 colsGL
private theorem c1_51_0 : rangeCheck 0 12 f1_51 = true := by decide +kernel
private theorem c1_51_1 : rangeCheck 12 12 f1_51 = true := by decide +kernel
private theorem c1_51_2 : rangeCheck 24 12 f1_51 = true := by decide +kernel
private theorem c1_51_3 : rangeCheck 36 12 f1_51 = true := by decide +kernel
private theorem c1_51_4 : rangeCheck 48 4 f1_51 = true := by decide +kernel
private theorem c1_51_m_24 : rangeCheck 0 24 f1_51 = true := concatenate 0 12 12 c1_51_0 c1_51_1
private theorem c1_51_m_36 : rangeCheck 0 36 f1_51 = true := concatenate 0 24 12 c1_51_m_24 c1_51_2
private theorem c1_51_m_48 : rangeCheck 0 48 f1_51 = true := concatenate 0 36 12 c1_51_m_36 c1_51_3
private theorem c1_51_m_52 : rangeCheck 0 52 f1_51 = true := concatenate 0 48 4 c1_51_m_48 c1_51_4
private theorem h1_51 : StepInput 51 p s0_51 d1_51 t1_51 s1_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_51_m_52 (by omega) (by omega)
private def d2_51 : Vec := f5Fixture 11 51 2
private def t2_51 : Vec := f5Fixture 12 51 2
private def s2_51 : Vec := f5Fixture 10 51 2
private def f2_51 : Nat → Bool := streamI 51 p s1_51 d2_51 t2_51 s2_51 colsGL
private theorem c2_51_0 : rangeCheck 0 12 f2_51 = true := by decide +kernel
private theorem c2_51_1 : rangeCheck 12 12 f2_51 = true := by decide +kernel
private theorem c2_51_2 : rangeCheck 24 12 f2_51 = true := by decide +kernel
private theorem c2_51_3 : rangeCheck 36 12 f2_51 = true := by decide +kernel
private theorem c2_51_4 : rangeCheck 48 4 f2_51 = true := by decide +kernel
private theorem c2_51_m_24 : rangeCheck 0 24 f2_51 = true := concatenate 0 12 12 c2_51_0 c2_51_1
private theorem c2_51_m_36 : rangeCheck 0 36 f2_51 = true := concatenate 0 24 12 c2_51_m_24 c2_51_2
private theorem c2_51_m_48 : rangeCheck 0 48 f2_51 = true := concatenate 0 36 12 c2_51_m_36 c2_51_3
private theorem c2_51_m_52 : rangeCheck 0 52 f2_51 = true := concatenate 0 48 4 c2_51_m_48 c2_51_4
private theorem h2_51 : StepInput 51 p s1_51 d2_51 t2_51 s2_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_51_m_52 (by omega) (by omega)
private def d3_51 : Vec := f5Fixture 11 51 3
private def t3_51 : Vec := f5Fixture 12 51 3
private def s3_51 : Vec := f5Fixture 10 51 3
private def f3_51 : Nat → Bool := streamI 51 p s2_51 d3_51 t3_51 s3_51 colsGL
private theorem c3_51_0 : rangeCheck 0 12 f3_51 = true := by decide +kernel
private theorem c3_51_1 : rangeCheck 12 12 f3_51 = true := by decide +kernel
private theorem c3_51_2 : rangeCheck 24 12 f3_51 = true := by decide +kernel
private theorem c3_51_3 : rangeCheck 36 12 f3_51 = true := by decide +kernel
private theorem c3_51_4 : rangeCheck 48 4 f3_51 = true := by decide +kernel
private theorem c3_51_m_24 : rangeCheck 0 24 f3_51 = true := concatenate 0 12 12 c3_51_0 c3_51_1
private theorem c3_51_m_36 : rangeCheck 0 36 f3_51 = true := concatenate 0 24 12 c3_51_m_24 c3_51_2
private theorem c3_51_m_48 : rangeCheck 0 48 f3_51 = true := concatenate 0 36 12 c3_51_m_36 c3_51_3
private theorem c3_51_m_52 : rangeCheck 0 52 f3_51 = true := concatenate 0 48 4 c3_51_m_48 c3_51_4
private theorem h3_51 : StepInput 51 p s2_51 d3_51 t3_51 s3_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_51_m_52 (by omega) (by omega)
private def d4_51 : Vec := f5Fixture 11 51 4
private def t4_51 : Vec := f5Fixture 12 51 4
private def s4_51 : Vec := f5Fixture 10 51 4
private def f4_51 : Nat → Bool := streamI 51 p s3_51 d4_51 t4_51 s4_51 colsGL
private theorem c4_51_0 : rangeCheck 0 12 f4_51 = true := by decide +kernel
private theorem c4_51_1 : rangeCheck 12 12 f4_51 = true := by decide +kernel
private theorem c4_51_2 : rangeCheck 24 12 f4_51 = true := by decide +kernel
private theorem c4_51_3 : rangeCheck 36 12 f4_51 = true := by decide +kernel
private theorem c4_51_4 : rangeCheck 48 4 f4_51 = true := by decide +kernel
private theorem c4_51_m_24 : rangeCheck 0 24 f4_51 = true := concatenate 0 12 12 c4_51_0 c4_51_1
private theorem c4_51_m_36 : rangeCheck 0 36 f4_51 = true := concatenate 0 24 12 c4_51_m_24 c4_51_2
private theorem c4_51_m_48 : rangeCheck 0 48 f4_51 = true := concatenate 0 36 12 c4_51_m_36 c4_51_3
private theorem c4_51_m_52 : rangeCheck 0 52 f4_51 = true := concatenate 0 48 4 c4_51_m_48 c4_51_4
private theorem h4_51 : StepInput 51 p s3_51 d4_51 t4_51 s4_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_51_m_52 (by omega) (by omega)
private def d5_51 : Vec := f5Fixture 11 51 5
private def t5_51 : Vec := f5Fixture 12 51 5
private def s5_51 : Vec := f5Fixture 10 51 5
private def f5_51 : Nat → Bool := streamI 51 p s4_51 d5_51 t5_51 s5_51 colsGL
private theorem c5_51_0 : rangeCheck 0 12 f5_51 = true := by decide +kernel
private theorem c5_51_1 : rangeCheck 12 12 f5_51 = true := by decide +kernel
private theorem c5_51_2 : rangeCheck 24 12 f5_51 = true := by decide +kernel
private theorem c5_51_3 : rangeCheck 36 12 f5_51 = true := by decide +kernel
private theorem c5_51_4 : rangeCheck 48 4 f5_51 = true := by decide +kernel
private theorem c5_51_m_24 : rangeCheck 0 24 f5_51 = true := concatenate 0 12 12 c5_51_0 c5_51_1
private theorem c5_51_m_36 : rangeCheck 0 36 f5_51 = true := concatenate 0 24 12 c5_51_m_24 c5_51_2
private theorem c5_51_m_48 : rangeCheck 0 48 f5_51 = true := concatenate 0 36 12 c5_51_m_36 c5_51_3
private theorem c5_51_m_52 : rangeCheck 0 52 f5_51 = true := concatenate 0 48 4 c5_51_m_48 c5_51_4
private theorem h5_51 : StepInput 51 p s4_51 d5_51 t5_51 s5_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_51_m_52 (by omega) (by omega)
private def d6_51 : Vec := f5Fixture 11 51 6
private def t6_51 : Vec := f5Fixture 12 51 6
private def s6_51 : Vec := f5Fixture 10 51 6
private def f6_51 : Nat → Bool := streamI 51 p s5_51 d6_51 t6_51 s6_51 colsG
private theorem c6_51_0 : rangeCheck 0 12 f6_51 = true := by decide +kernel
private theorem c6_51_1 : rangeCheck 12 12 f6_51 = true := by decide +kernel
private theorem c6_51_2 : rangeCheck 24 12 f6_51 = true := by decide +kernel
private theorem c6_51_3 : rangeCheck 36 12 f6_51 = true := by decide +kernel
private theorem c6_51_4 : rangeCheck 48 4 f6_51 = true := by decide +kernel
private theorem c6_51_m_24 : rangeCheck 0 24 f6_51 = true := concatenate 0 12 12 c6_51_0 c6_51_1
private theorem c6_51_m_36 : rangeCheck 0 36 f6_51 = true := concatenate 0 24 12 c6_51_m_24 c6_51_2
private theorem c6_51_m_48 : rangeCheck 0 48 f6_51 = true := concatenate 0 36 12 c6_51_m_36 c6_51_3
private theorem c6_51_m_52 : rangeCheck 0 52 f6_51 = true := concatenate 0 48 4 c6_51_m_48 c6_51_4
private theorem h6_51 : StepInput 51 p s5_51 d6_51 t6_51 s6_51 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_51_m_52 (by omega) (by omega)
private def d7_51 : Vec := f5Fixture 11 51 7
private def t7_51 : Vec := f5Fixture 12 51 7
private def s7_51 : Vec := f5Fixture 10 51 7
private def f7_51 : Nat → Bool := streamI 51 p s6_51 d7_51 t7_51 s7_51 colsGL
private theorem c7_51_0 : rangeCheck 0 12 f7_51 = true := by decide +kernel
private theorem c7_51_1 : rangeCheck 12 12 f7_51 = true := by decide +kernel
private theorem c7_51_2 : rangeCheck 24 12 f7_51 = true := by decide +kernel
private theorem c7_51_3 : rangeCheck 36 12 f7_51 = true := by decide +kernel
private theorem c7_51_4 : rangeCheck 48 4 f7_51 = true := by decide +kernel
private theorem c7_51_m_24 : rangeCheck 0 24 f7_51 = true := concatenate 0 12 12 c7_51_0 c7_51_1
private theorem c7_51_m_36 : rangeCheck 0 36 f7_51 = true := concatenate 0 24 12 c7_51_m_24 c7_51_2
private theorem c7_51_m_48 : rangeCheck 0 48 f7_51 = true := concatenate 0 36 12 c7_51_m_36 c7_51_3
private theorem c7_51_m_52 : rangeCheck 0 52 f7_51 = true := concatenate 0 48 4 c7_51_m_48 c7_51_4
private theorem h7_51 : StepInput 51 p s6_51 d7_51 t7_51 s7_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_51_m_52 (by omega) (by omega)
private def d8_51 : Vec := f5Fixture 11 51 8
private def t8_51 : Vec := f5Fixture 12 51 8
private def s8_51 : Vec := f5Fixture 10 51 8
private def f8_51 : Nat → Bool := streamI 51 p s7_51 d8_51 t8_51 s8_51 colsGL
private theorem c8_51_0 : rangeCheck 0 12 f8_51 = true := by decide +kernel
private theorem c8_51_1 : rangeCheck 12 12 f8_51 = true := by decide +kernel
private theorem c8_51_2 : rangeCheck 24 12 f8_51 = true := by decide +kernel
private theorem c8_51_3 : rangeCheck 36 12 f8_51 = true := by decide +kernel
private theorem c8_51_4 : rangeCheck 48 4 f8_51 = true := by decide +kernel
private theorem c8_51_m_24 : rangeCheck 0 24 f8_51 = true := concatenate 0 12 12 c8_51_0 c8_51_1
private theorem c8_51_m_36 : rangeCheck 0 36 f8_51 = true := concatenate 0 24 12 c8_51_m_24 c8_51_2
private theorem c8_51_m_48 : rangeCheck 0 48 f8_51 = true := concatenate 0 36 12 c8_51_m_36 c8_51_3
private theorem c8_51_m_52 : rangeCheck 0 52 f8_51 = true := concatenate 0 48 4 c8_51_m_48 c8_51_4
private theorem h8_51 : StepInput 51 p s7_51 d8_51 t8_51 s8_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_51_m_52 (by omega) (by omega)
private def d9_51 : Vec := f5Fixture 11 51 9
private def t9_51 : Vec := f5Fixture 12 51 9
private def s9_51 : Vec := f5Fixture 10 51 9
private def f9_51 : Nat → Bool := streamI 51 p s8_51 d9_51 t9_51 s9_51 colsGL
private theorem c9_51_0 : rangeCheck 0 12 f9_51 = true := by decide +kernel
private theorem c9_51_1 : rangeCheck 12 12 f9_51 = true := by decide +kernel
private theorem c9_51_2 : rangeCheck 24 12 f9_51 = true := by decide +kernel
private theorem c9_51_3 : rangeCheck 36 12 f9_51 = true := by decide +kernel
private theorem c9_51_4 : rangeCheck 48 4 f9_51 = true := by decide +kernel
private theorem c9_51_m_24 : rangeCheck 0 24 f9_51 = true := concatenate 0 12 12 c9_51_0 c9_51_1
private theorem c9_51_m_36 : rangeCheck 0 36 f9_51 = true := concatenate 0 24 12 c9_51_m_24 c9_51_2
private theorem c9_51_m_48 : rangeCheck 0 48 f9_51 = true := concatenate 0 36 12 c9_51_m_36 c9_51_3
private theorem c9_51_m_52 : rangeCheck 0 52 f9_51 = true := concatenate 0 48 4 c9_51_m_48 c9_51_4
private theorem h9_51 : StepInput 51 p s8_51 d9_51 t9_51 s9_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_51_m_52 (by omega) (by omega)
private def d10_51 : Vec := f5Fixture 11 51 10
private def t10_51 : Vec := f5Fixture 12 51 10
private def s10_51 : Vec := f5Fixture 10 51 10
private def f10_51 : Nat → Bool := streamI 51 p s9_51 d10_51 t10_51 s10_51 colsGL
private theorem c10_51_0 : rangeCheck 0 12 f10_51 = true := by decide +kernel
private theorem c10_51_1 : rangeCheck 12 12 f10_51 = true := by decide +kernel
private theorem c10_51_2 : rangeCheck 24 12 f10_51 = true := by decide +kernel
private theorem c10_51_3 : rangeCheck 36 12 f10_51 = true := by decide +kernel
private theorem c10_51_4 : rangeCheck 48 4 f10_51 = true := by decide +kernel
private theorem c10_51_m_24 : rangeCheck 0 24 f10_51 = true := concatenate 0 12 12 c10_51_0 c10_51_1
private theorem c10_51_m_36 : rangeCheck 0 36 f10_51 = true := concatenate 0 24 12 c10_51_m_24 c10_51_2
private theorem c10_51_m_48 : rangeCheck 0 48 f10_51 = true := concatenate 0 36 12 c10_51_m_36 c10_51_3
private theorem c10_51_m_52 : rangeCheck 0 52 f10_51 = true := concatenate 0 48 4 c10_51_m_48 c10_51_4
private theorem h10_51 : StepInput 51 p s9_51 d10_51 t10_51 s10_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_51_m_52 (by omega) (by omega)
private def d11_51 : Vec := f5Fixture 11 51 11
private def t11_51 : Vec := f5Fixture 12 51 11
private def s11_51 : Vec := f5Fixture 10 51 11
private def f11_51 : Nat → Bool := streamI 51 p s10_51 d11_51 t11_51 s11_51 cols0
private theorem c11_51_0 : rangeCheck 0 12 f11_51 = true := by decide +kernel
private theorem c11_51_1 : rangeCheck 12 12 f11_51 = true := by decide +kernel
private theorem c11_51_2 : rangeCheck 24 12 f11_51 = true := by decide +kernel
private theorem c11_51_3 : rangeCheck 36 12 f11_51 = true := by decide +kernel
private theorem c11_51_4 : rangeCheck 48 4 f11_51 = true := by decide +kernel
private theorem c11_51_m_24 : rangeCheck 0 24 f11_51 = true := concatenate 0 12 12 c11_51_0 c11_51_1
private theorem c11_51_m_36 : rangeCheck 0 36 f11_51 = true := concatenate 0 24 12 c11_51_m_24 c11_51_2
private theorem c11_51_m_48 : rangeCheck 0 48 f11_51 = true := concatenate 0 36 12 c11_51_m_36 c11_51_3
private theorem c11_51_m_52 : rangeCheck 0 52 f11_51 = true := concatenate 0 48 4 c11_51_m_48 c11_51_4
private theorem h11_51 : StepInput 51 p s10_51 d11_51 t11_51 s11_51 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_51_m_52 (by omega) (by omega)
private def sums_51 : Vec := f5Fixture 13 51 0
private theorem rr_51_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_51 sums_51) = true := by decide +kernel
private theorem rr_51_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_51 sums_51) = true := by decide +kernel
private theorem rr_51_2 : rangeCheck 48 4 (fun z => rootRowOK z a s11_51 sums_51) = true := by decide +kernel
private theorem rr_51_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_51 sums_51) = true := concatenate 0 24 24 rr_51_0 rr_51_1
private theorem rr_51_m_52 : rangeCheck 0 52 (fun z => rootRowOK z a s11_51 sums_51) = true := concatenate 0 48 4 rr_51_m_48 rr_51_2
private theorem root_51 : rootRaw 51 p a s11_51 = 207089320145789843577110631727096742779276 := by
  rw [root_rows 51 p a s11_51 sums_51 (fun z hz => checked_range rr_51_m_52 (by omega) (by omega))]; decide +kernel
private theorem rm_51_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_51.getD z 0)) = true := by decide +kernel
private theorem rm_51_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_51.getD z 0)) = true := by decide +kernel
private theorem rm_51_2 : rangeCheck 48 4 (fun z => rowMaxOK z (s5_51.getD z 0)) = true := by decide +kernel
private theorem rm_51_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_51.getD z 0)) = true := concatenate 0 24 24 rm_51_0 rm_51_1
private theorem rm_51_m_52 : rangeCheck 0 52 (fun z => rowMaxOK z (s5_51.getD z 0)) = true := concatenate 0 48 4 rm_51_m_48 rm_51_2
private theorem lo6val_51 : lower6Raw 51 p s5_51 = f5PredLo6 51 := by decide +kernel
private theorem state5_51 : f5State5 51 = matrix 51 s5_51 := by
  have ok := setup67.down (by decide : 51 ≤ 67)
  have hp : WeightsCorrect 51 (bins 16 51) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 51 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 51 s0_51 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_51_m_52 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 51 ≤ 113) _ _ p s0_51 d1_51 t1_51 s1_51 colsGL hp hkGL h1_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s1_51 d2_51 t2_51 s2_51 colsGL hp hkGL h2_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s2_51 d3_51 t3_51 s3_51 colsGL hp hkGL h3_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s3_51 d4_51 t4_51 s4_51 colsGL hp hkGL h4_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s4_51 d5_51 t5_51 s5_51 colsGL hp hkGL h5_51]
theorem lower6_51 (pick : Nat → Nat) (hpick : ∀ z ≤ 51, pick z ≤ z) :
    round (sum (51 + 1) fun z => read (bins 16 51) 51 z * read (f5State5 51) z (pick z)) ≤ f5PredLo6 51 := by
  have ok := setup67.down (by decide : 51 ≤ 67)
  rw [state5_51]
  exact (lower6_bound p s5_51 ok.weights (fun z hz => checked_range rm_51_m_52 (by omega) (by omega)) pick hpick).trans_eq lo6val_51
theorem replay_51 : f5Inside 51 = f5Predicted 51 := by
  have ok := setup67.down (by decide : 51 ≤ 67)
  have hp : WeightsCorrect 51 (bins 16 51) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 51 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 51 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 51 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_51]
  rw [mat_step (by decide : 51 ≤ 113) _ _ p s5_51 d6_51 t6_51 s6_51 colsG hp hkG h6_51]; simp only [iterate]
  rw [mat_step (by decide : 51 ≤ 113) _ _ p s6_51 d7_51 t7_51 s7_51 colsGL hp hkGL h7_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s7_51 d8_51 t8_51 s8_51 colsGL hp hkGL h8_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s8_51 d9_51 t9_51 s9_51 colsGL hp hkGL h9_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s9_51 d10_51 t10_51 s10_51 colsGL hp hkGL h10_51,
      mat_step (by decide : 51 ≤ 113) _ _ p s10_51 d11_51 t11_51 s11_51 cols0 hp hk0 h11_51]
  exact ((root_correct p a s11_51 ok.weights ok.initial).trans root_51).trans (by decide +kernel)
private def u0_51 : Vec := f5Fixture 14 51 0
private theorem ust_51_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_51.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_51_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_51.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_51_2 : rangeCheck 48 4 (fun z => fastStartOK z (u0_51.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_51_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_51.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_51_0 ust_51_1
private theorem ust_51_m_52 : rangeCheck 0 52 (fun z => fastStartOK z (u0_51.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 4 ust_51_m_48 ust_51_2
private def ud1_51 : Vec := f5Fixture 15 51 1
private def ut1_51 : Vec := f5Fixture 16 51 1
private def u1_51 : Vec := f5Fixture 14 51 1
private def uf1_51 : Nat → Bool := streamI 51 p u0_51 ud1_51 ut1_51 u1_51 colsGL
private theorem uc1_51_0 : rangeCheck 0 12 uf1_51 = true := by decide +kernel
private theorem uc1_51_1 : rangeCheck 12 12 uf1_51 = true := by decide +kernel
private theorem uc1_51_2 : rangeCheck 24 12 uf1_51 = true := by decide +kernel
private theorem uc1_51_3 : rangeCheck 36 12 uf1_51 = true := by decide +kernel
private theorem uc1_51_4 : rangeCheck 48 4 uf1_51 = true := by decide +kernel
private theorem uc1_51_m_24 : rangeCheck 0 24 uf1_51 = true := concatenate 0 12 12 uc1_51_0 uc1_51_1
private theorem uc1_51_m_36 : rangeCheck 0 36 uf1_51 = true := concatenate 0 24 12 uc1_51_m_24 uc1_51_2
private theorem uc1_51_m_48 : rangeCheck 0 48 uf1_51 = true := concatenate 0 36 12 uc1_51_m_36 uc1_51_3
private theorem uc1_51_m_52 : rangeCheck 0 52 uf1_51 = true := concatenate 0 48 4 uc1_51_m_48 uc1_51_4
private theorem uh1_51 : StepInput 51 p u0_51 ud1_51 ut1_51 u1_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_51_m_52 (by omega) (by omega)
private def ud2_51 : Vec := f5Fixture 15 51 2
private def ut2_51 : Vec := f5Fixture 16 51 2
private def u2_51 : Vec := f5Fixture 14 51 2
private def uf2_51 : Nat → Bool := streamI 51 p u1_51 ud2_51 ut2_51 u2_51 colsGL
private theorem uc2_51_0 : rangeCheck 0 12 uf2_51 = true := by decide +kernel
private theorem uc2_51_1 : rangeCheck 12 12 uf2_51 = true := by decide +kernel
private theorem uc2_51_2 : rangeCheck 24 12 uf2_51 = true := by decide +kernel
private theorem uc2_51_3 : rangeCheck 36 12 uf2_51 = true := by decide +kernel
private theorem uc2_51_4 : rangeCheck 48 4 uf2_51 = true := by decide +kernel
private theorem uc2_51_m_24 : rangeCheck 0 24 uf2_51 = true := concatenate 0 12 12 uc2_51_0 uc2_51_1
private theorem uc2_51_m_36 : rangeCheck 0 36 uf2_51 = true := concatenate 0 24 12 uc2_51_m_24 uc2_51_2
private theorem uc2_51_m_48 : rangeCheck 0 48 uf2_51 = true := concatenate 0 36 12 uc2_51_m_36 uc2_51_3
private theorem uc2_51_m_52 : rangeCheck 0 52 uf2_51 = true := concatenate 0 48 4 uc2_51_m_48 uc2_51_4
private theorem uh2_51 : StepInput 51 p u1_51 ud2_51 ut2_51 u2_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_51_m_52 (by omega) (by omega)
private def ud3_51 : Vec := f5Fixture 15 51 3
private def ut3_51 : Vec := f5Fixture 16 51 3
private def u3_51 : Vec := f5Fixture 14 51 3
private def uf3_51 : Nat → Bool := streamI 51 p u2_51 ud3_51 ut3_51 u3_51 colsGL
private theorem uc3_51_0 : rangeCheck 0 12 uf3_51 = true := by decide +kernel
private theorem uc3_51_1 : rangeCheck 12 12 uf3_51 = true := by decide +kernel
private theorem uc3_51_2 : rangeCheck 24 12 uf3_51 = true := by decide +kernel
private theorem uc3_51_3 : rangeCheck 36 12 uf3_51 = true := by decide +kernel
private theorem uc3_51_4 : rangeCheck 48 4 uf3_51 = true := by decide +kernel
private theorem uc3_51_m_24 : rangeCheck 0 24 uf3_51 = true := concatenate 0 12 12 uc3_51_0 uc3_51_1
private theorem uc3_51_m_36 : rangeCheck 0 36 uf3_51 = true := concatenate 0 24 12 uc3_51_m_24 uc3_51_2
private theorem uc3_51_m_48 : rangeCheck 0 48 uf3_51 = true := concatenate 0 36 12 uc3_51_m_36 uc3_51_3
private theorem uc3_51_m_52 : rangeCheck 0 52 uf3_51 = true := concatenate 0 48 4 uc3_51_m_48 uc3_51_4
private theorem uh3_51 : StepInput 51 p u2_51 ud3_51 ut3_51 u3_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_51_m_52 (by omega) (by omega)
private def ud4_51 : Vec := f5Fixture 15 51 4
private def ut4_51 : Vec := f5Fixture 16 51 4
private def u4_51 : Vec := f5Fixture 14 51 4
private def uf4_51 : Nat → Bool := streamI 51 p u3_51 ud4_51 ut4_51 u4_51 colsGL
private theorem uc4_51_0 : rangeCheck 0 12 uf4_51 = true := by decide +kernel
private theorem uc4_51_1 : rangeCheck 12 12 uf4_51 = true := by decide +kernel
private theorem uc4_51_2 : rangeCheck 24 12 uf4_51 = true := by decide +kernel
private theorem uc4_51_3 : rangeCheck 36 12 uf4_51 = true := by decide +kernel
private theorem uc4_51_4 : rangeCheck 48 4 uf4_51 = true := by decide +kernel
private theorem uc4_51_m_24 : rangeCheck 0 24 uf4_51 = true := concatenate 0 12 12 uc4_51_0 uc4_51_1
private theorem uc4_51_m_36 : rangeCheck 0 36 uf4_51 = true := concatenate 0 24 12 uc4_51_m_24 uc4_51_2
private theorem uc4_51_m_48 : rangeCheck 0 48 uf4_51 = true := concatenate 0 36 12 uc4_51_m_36 uc4_51_3
private theorem uc4_51_m_52 : rangeCheck 0 52 uf4_51 = true := concatenate 0 48 4 uc4_51_m_48 uc4_51_4
private theorem uh4_51 : StepInput 51 p u3_51 ud4_51 ut4_51 u4_51 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_51_m_52 (by omega) (by omega)
private def ud5_51 : Vec := f5Fixture 15 51 5
private def ut5_51 : Vec := f5Fixture 16 51 5
private def u5_51 : Vec := f5Fixture 14 51 5
private def uf5_51 : Nat → Bool := streamI 51 p u4_51 ud5_51 ut5_51 u5_51 cols0
private theorem uc5_51_0 : rangeCheck 0 12 uf5_51 = true := by decide +kernel
private theorem uc5_51_1 : rangeCheck 12 12 uf5_51 = true := by decide +kernel
private theorem uc5_51_2 : rangeCheck 24 12 uf5_51 = true := by decide +kernel
private theorem uc5_51_3 : rangeCheck 36 12 uf5_51 = true := by decide +kernel
private theorem uc5_51_4 : rangeCheck 48 4 uf5_51 = true := by decide +kernel
private theorem uc5_51_m_24 : rangeCheck 0 24 uf5_51 = true := concatenate 0 12 12 uc5_51_0 uc5_51_1
private theorem uc5_51_m_36 : rangeCheck 0 36 uf5_51 = true := concatenate 0 24 12 uc5_51_m_24 uc5_51_2
private theorem uc5_51_m_48 : rangeCheck 0 48 uf5_51 = true := concatenate 0 36 12 uc5_51_m_36 uc5_51_3
private theorem uc5_51_m_52 : rangeCheck 0 52 uf5_51 = true := concatenate 0 48 4 uc5_51_m_48 uc5_51_4
private theorem uh5_51 : StepInput 51 p u4_51 ud5_51 ut5_51 u5_51 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_51_m_52 (by omega) (by omega)
private def usums_51 : Vec := f5Fixture 17 51 0
private theorem urr_51_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_51 usums_51) = true := by decide +kernel
private theorem urr_51_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_51 usums_51) = true := by decide +kernel
private theorem urr_51_2 : rangeCheck 48 4 (fun z => rootRowOK z a u5_51 usums_51) = true := by decide +kernel
private theorem urr_51_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_51 usums_51) = true := concatenate 0 24 24 urr_51_0 urr_51_1
private theorem urr_51_m_52 : rangeCheck 0 52 (fun z => rootRowOK z a u5_51 usums_51) = true := concatenate 0 48 4 urr_51_m_48 urr_51_2
private theorem uroot_51 : rootRaw 51 p a u5_51 = 1986836190216240993540415573322685298390547378196418563 := by
  rw [root_rows 51 p a u5_51 usums_51 (fun z hz => checked_range urr_51_m_52 (by omega) (by omega))]; decide +kernel
theorem upper6_51 : f5InUpper6 51 = f5PredUp6 51 := by
  have ok := setup67.down (by decide : 51 ≤ 67)
  have hp : WeightsCorrect 51 (bins 16 51) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 51 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 51 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 51 u0_51 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_51_m_52 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 51 ≤ 113) _ _ p u0_51 ud1_51 ut1_51 u1_51 colsGL hp hkGL uh1_51,
      mat_step (by decide : 51 ≤ 113) _ _ p u1_51 ud2_51 ut2_51 u2_51 colsGL hp hkGL uh2_51,
      mat_step (by decide : 51 ≤ 113) _ _ p u2_51 ud3_51 ut3_51 u3_51 colsGL hp hkGL uh3_51,
      mat_step (by decide : 51 ≤ 113) _ _ p u3_51 ud4_51 ut4_51 u4_51 colsGL hp hkGL uh4_51,
      mat_step (by decide : 51 ≤ 113) _ _ p u4_51 ud5_51 ut5_51 u5_51 cols0 hp hk0 uh5_51]
  exact ((root_correct p a u5_51 ok.weights ok.initial).trans uroot_51).trans (by decide +kernel)
end Q51

section Q52
private def s0_52 : Vec := f5Fixture 10 52 0
private theorem st_52_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_52.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_52_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_52.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_52_2 : rangeCheck 48 5 (fun z => fastStartOK z (s0_52.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_52_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_52.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_52_0 st_52_1
private theorem st_52_m_53 : rangeCheck 0 53 (fun z => fastStartOK z (s0_52.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 5 st_52_m_48 st_52_2
private def d1_52 : Vec := f5Fixture 11 52 1
private def t1_52 : Vec := f5Fixture 12 52 1
private def s1_52 : Vec := f5Fixture 10 52 1
private def f1_52 : Nat → Bool := streamI 52 p s0_52 d1_52 t1_52 s1_52 colsGL
private theorem c1_52_0 : rangeCheck 0 12 f1_52 = true := by decide +kernel
private theorem c1_52_1 : rangeCheck 12 12 f1_52 = true := by decide +kernel
private theorem c1_52_2 : rangeCheck 24 12 f1_52 = true := by decide +kernel
private theorem c1_52_3 : rangeCheck 36 12 f1_52 = true := by decide +kernel
private theorem c1_52_4 : rangeCheck 48 5 f1_52 = true := by decide +kernel
private theorem c1_52_m_24 : rangeCheck 0 24 f1_52 = true := concatenate 0 12 12 c1_52_0 c1_52_1
private theorem c1_52_m_36 : rangeCheck 0 36 f1_52 = true := concatenate 0 24 12 c1_52_m_24 c1_52_2
private theorem c1_52_m_48 : rangeCheck 0 48 f1_52 = true := concatenate 0 36 12 c1_52_m_36 c1_52_3
private theorem c1_52_m_53 : rangeCheck 0 53 f1_52 = true := concatenate 0 48 5 c1_52_m_48 c1_52_4
private theorem h1_52 : StepInput 52 p s0_52 d1_52 t1_52 s1_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_52_m_53 (by omega) (by omega)
private def d2_52 : Vec := f5Fixture 11 52 2
private def t2_52 : Vec := f5Fixture 12 52 2
private def s2_52 : Vec := f5Fixture 10 52 2
private def f2_52 : Nat → Bool := streamI 52 p s1_52 d2_52 t2_52 s2_52 colsGL
private theorem c2_52_0 : rangeCheck 0 12 f2_52 = true := by decide +kernel
private theorem c2_52_1 : rangeCheck 12 12 f2_52 = true := by decide +kernel
private theorem c2_52_2 : rangeCheck 24 12 f2_52 = true := by decide +kernel
private theorem c2_52_3 : rangeCheck 36 12 f2_52 = true := by decide +kernel
private theorem c2_52_4 : rangeCheck 48 5 f2_52 = true := by decide +kernel
private theorem c2_52_m_24 : rangeCheck 0 24 f2_52 = true := concatenate 0 12 12 c2_52_0 c2_52_1
private theorem c2_52_m_36 : rangeCheck 0 36 f2_52 = true := concatenate 0 24 12 c2_52_m_24 c2_52_2
private theorem c2_52_m_48 : rangeCheck 0 48 f2_52 = true := concatenate 0 36 12 c2_52_m_36 c2_52_3
private theorem c2_52_m_53 : rangeCheck 0 53 f2_52 = true := concatenate 0 48 5 c2_52_m_48 c2_52_4
private theorem h2_52 : StepInput 52 p s1_52 d2_52 t2_52 s2_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_52_m_53 (by omega) (by omega)
private def d3_52 : Vec := f5Fixture 11 52 3
private def t3_52 : Vec := f5Fixture 12 52 3
private def s3_52 : Vec := f5Fixture 10 52 3
private def f3_52 : Nat → Bool := streamI 52 p s2_52 d3_52 t3_52 s3_52 colsGL
private theorem c3_52_0 : rangeCheck 0 12 f3_52 = true := by decide +kernel
private theorem c3_52_1 : rangeCheck 12 12 f3_52 = true := by decide +kernel
private theorem c3_52_2 : rangeCheck 24 12 f3_52 = true := by decide +kernel
private theorem c3_52_3 : rangeCheck 36 12 f3_52 = true := by decide +kernel
private theorem c3_52_4 : rangeCheck 48 5 f3_52 = true := by decide +kernel
private theorem c3_52_m_24 : rangeCheck 0 24 f3_52 = true := concatenate 0 12 12 c3_52_0 c3_52_1
private theorem c3_52_m_36 : rangeCheck 0 36 f3_52 = true := concatenate 0 24 12 c3_52_m_24 c3_52_2
private theorem c3_52_m_48 : rangeCheck 0 48 f3_52 = true := concatenate 0 36 12 c3_52_m_36 c3_52_3
private theorem c3_52_m_53 : rangeCheck 0 53 f3_52 = true := concatenate 0 48 5 c3_52_m_48 c3_52_4
private theorem h3_52 : StepInput 52 p s2_52 d3_52 t3_52 s3_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_52_m_53 (by omega) (by omega)
private def d4_52 : Vec := f5Fixture 11 52 4
private def t4_52 : Vec := f5Fixture 12 52 4
private def s4_52 : Vec := f5Fixture 10 52 4
private def f4_52 : Nat → Bool := streamI 52 p s3_52 d4_52 t4_52 s4_52 colsGL
private theorem c4_52_0 : rangeCheck 0 12 f4_52 = true := by decide +kernel
private theorem c4_52_1 : rangeCheck 12 12 f4_52 = true := by decide +kernel
private theorem c4_52_2 : rangeCheck 24 12 f4_52 = true := by decide +kernel
private theorem c4_52_3 : rangeCheck 36 12 f4_52 = true := by decide +kernel
private theorem c4_52_4 : rangeCheck 48 5 f4_52 = true := by decide +kernel
private theorem c4_52_m_24 : rangeCheck 0 24 f4_52 = true := concatenate 0 12 12 c4_52_0 c4_52_1
private theorem c4_52_m_36 : rangeCheck 0 36 f4_52 = true := concatenate 0 24 12 c4_52_m_24 c4_52_2
private theorem c4_52_m_48 : rangeCheck 0 48 f4_52 = true := concatenate 0 36 12 c4_52_m_36 c4_52_3
private theorem c4_52_m_53 : rangeCheck 0 53 f4_52 = true := concatenate 0 48 5 c4_52_m_48 c4_52_4
private theorem h4_52 : StepInput 52 p s3_52 d4_52 t4_52 s4_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_52_m_53 (by omega) (by omega)
private def d5_52 : Vec := f5Fixture 11 52 5
private def t5_52 : Vec := f5Fixture 12 52 5
private def s5_52 : Vec := f5Fixture 10 52 5
private def f5_52 : Nat → Bool := streamI 52 p s4_52 d5_52 t5_52 s5_52 colsGL
private theorem c5_52_0 : rangeCheck 0 12 f5_52 = true := by decide +kernel
private theorem c5_52_1 : rangeCheck 12 12 f5_52 = true := by decide +kernel
private theorem c5_52_2 : rangeCheck 24 12 f5_52 = true := by decide +kernel
private theorem c5_52_3 : rangeCheck 36 12 f5_52 = true := by decide +kernel
private theorem c5_52_4 : rangeCheck 48 5 f5_52 = true := by decide +kernel
private theorem c5_52_m_24 : rangeCheck 0 24 f5_52 = true := concatenate 0 12 12 c5_52_0 c5_52_1
private theorem c5_52_m_36 : rangeCheck 0 36 f5_52 = true := concatenate 0 24 12 c5_52_m_24 c5_52_2
private theorem c5_52_m_48 : rangeCheck 0 48 f5_52 = true := concatenate 0 36 12 c5_52_m_36 c5_52_3
private theorem c5_52_m_53 : rangeCheck 0 53 f5_52 = true := concatenate 0 48 5 c5_52_m_48 c5_52_4
private theorem h5_52 : StepInput 52 p s4_52 d5_52 t5_52 s5_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_52_m_53 (by omega) (by omega)
private def d6_52 : Vec := f5Fixture 11 52 6
private def t6_52 : Vec := f5Fixture 12 52 6
private def s6_52 : Vec := f5Fixture 10 52 6
private def f6_52 : Nat → Bool := streamI 52 p s5_52 d6_52 t6_52 s6_52 colsG
private theorem c6_52_0 : rangeCheck 0 12 f6_52 = true := by decide +kernel
private theorem c6_52_1 : rangeCheck 12 12 f6_52 = true := by decide +kernel
private theorem c6_52_2 : rangeCheck 24 12 f6_52 = true := by decide +kernel
private theorem c6_52_3 : rangeCheck 36 12 f6_52 = true := by decide +kernel
private theorem c6_52_4 : rangeCheck 48 5 f6_52 = true := by decide +kernel
private theorem c6_52_m_24 : rangeCheck 0 24 f6_52 = true := concatenate 0 12 12 c6_52_0 c6_52_1
private theorem c6_52_m_36 : rangeCheck 0 36 f6_52 = true := concatenate 0 24 12 c6_52_m_24 c6_52_2
private theorem c6_52_m_48 : rangeCheck 0 48 f6_52 = true := concatenate 0 36 12 c6_52_m_36 c6_52_3
private theorem c6_52_m_53 : rangeCheck 0 53 f6_52 = true := concatenate 0 48 5 c6_52_m_48 c6_52_4
private theorem h6_52 : StepInput 52 p s5_52 d6_52 t6_52 s6_52 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_52_m_53 (by omega) (by omega)
private def d7_52 : Vec := f5Fixture 11 52 7
private def t7_52 : Vec := f5Fixture 12 52 7
private def s7_52 : Vec := f5Fixture 10 52 7
private def f7_52 : Nat → Bool := streamI 52 p s6_52 d7_52 t7_52 s7_52 colsGL
private theorem c7_52_0 : rangeCheck 0 12 f7_52 = true := by decide +kernel
private theorem c7_52_1 : rangeCheck 12 12 f7_52 = true := by decide +kernel
private theorem c7_52_2 : rangeCheck 24 12 f7_52 = true := by decide +kernel
private theorem c7_52_3 : rangeCheck 36 12 f7_52 = true := by decide +kernel
private theorem c7_52_4 : rangeCheck 48 5 f7_52 = true := by decide +kernel
private theorem c7_52_m_24 : rangeCheck 0 24 f7_52 = true := concatenate 0 12 12 c7_52_0 c7_52_1
private theorem c7_52_m_36 : rangeCheck 0 36 f7_52 = true := concatenate 0 24 12 c7_52_m_24 c7_52_2
private theorem c7_52_m_48 : rangeCheck 0 48 f7_52 = true := concatenate 0 36 12 c7_52_m_36 c7_52_3
private theorem c7_52_m_53 : rangeCheck 0 53 f7_52 = true := concatenate 0 48 5 c7_52_m_48 c7_52_4
private theorem h7_52 : StepInput 52 p s6_52 d7_52 t7_52 s7_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_52_m_53 (by omega) (by omega)
private def d8_52 : Vec := f5Fixture 11 52 8
private def t8_52 : Vec := f5Fixture 12 52 8
private def s8_52 : Vec := f5Fixture 10 52 8
private def f8_52 : Nat → Bool := streamI 52 p s7_52 d8_52 t8_52 s8_52 colsGL
private theorem c8_52_0 : rangeCheck 0 12 f8_52 = true := by decide +kernel
private theorem c8_52_1 : rangeCheck 12 12 f8_52 = true := by decide +kernel
private theorem c8_52_2 : rangeCheck 24 12 f8_52 = true := by decide +kernel
private theorem c8_52_3 : rangeCheck 36 12 f8_52 = true := by decide +kernel
private theorem c8_52_4 : rangeCheck 48 5 f8_52 = true := by decide +kernel
private theorem c8_52_m_24 : rangeCheck 0 24 f8_52 = true := concatenate 0 12 12 c8_52_0 c8_52_1
private theorem c8_52_m_36 : rangeCheck 0 36 f8_52 = true := concatenate 0 24 12 c8_52_m_24 c8_52_2
private theorem c8_52_m_48 : rangeCheck 0 48 f8_52 = true := concatenate 0 36 12 c8_52_m_36 c8_52_3
private theorem c8_52_m_53 : rangeCheck 0 53 f8_52 = true := concatenate 0 48 5 c8_52_m_48 c8_52_4
private theorem h8_52 : StepInput 52 p s7_52 d8_52 t8_52 s8_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_52_m_53 (by omega) (by omega)
private def d9_52 : Vec := f5Fixture 11 52 9
private def t9_52 : Vec := f5Fixture 12 52 9
private def s9_52 : Vec := f5Fixture 10 52 9
private def f9_52 : Nat → Bool := streamI 52 p s8_52 d9_52 t9_52 s9_52 colsGL
private theorem c9_52_0 : rangeCheck 0 12 f9_52 = true := by decide +kernel
private theorem c9_52_1 : rangeCheck 12 12 f9_52 = true := by decide +kernel
private theorem c9_52_2 : rangeCheck 24 12 f9_52 = true := by decide +kernel
private theorem c9_52_3 : rangeCheck 36 12 f9_52 = true := by decide +kernel
private theorem c9_52_4 : rangeCheck 48 5 f9_52 = true := by decide +kernel
private theorem c9_52_m_24 : rangeCheck 0 24 f9_52 = true := concatenate 0 12 12 c9_52_0 c9_52_1
private theorem c9_52_m_36 : rangeCheck 0 36 f9_52 = true := concatenate 0 24 12 c9_52_m_24 c9_52_2
private theorem c9_52_m_48 : rangeCheck 0 48 f9_52 = true := concatenate 0 36 12 c9_52_m_36 c9_52_3
private theorem c9_52_m_53 : rangeCheck 0 53 f9_52 = true := concatenate 0 48 5 c9_52_m_48 c9_52_4
private theorem h9_52 : StepInput 52 p s8_52 d9_52 t9_52 s9_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_52_m_53 (by omega) (by omega)
private def d10_52 : Vec := f5Fixture 11 52 10
private def t10_52 : Vec := f5Fixture 12 52 10
private def s10_52 : Vec := f5Fixture 10 52 10
private def f10_52 : Nat → Bool := streamI 52 p s9_52 d10_52 t10_52 s10_52 colsGL
private theorem c10_52_0 : rangeCheck 0 12 f10_52 = true := by decide +kernel
private theorem c10_52_1 : rangeCheck 12 12 f10_52 = true := by decide +kernel
private theorem c10_52_2 : rangeCheck 24 12 f10_52 = true := by decide +kernel
private theorem c10_52_3 : rangeCheck 36 12 f10_52 = true := by decide +kernel
private theorem c10_52_4 : rangeCheck 48 5 f10_52 = true := by decide +kernel
private theorem c10_52_m_24 : rangeCheck 0 24 f10_52 = true := concatenate 0 12 12 c10_52_0 c10_52_1
private theorem c10_52_m_36 : rangeCheck 0 36 f10_52 = true := concatenate 0 24 12 c10_52_m_24 c10_52_2
private theorem c10_52_m_48 : rangeCheck 0 48 f10_52 = true := concatenate 0 36 12 c10_52_m_36 c10_52_3
private theorem c10_52_m_53 : rangeCheck 0 53 f10_52 = true := concatenate 0 48 5 c10_52_m_48 c10_52_4
private theorem h10_52 : StepInput 52 p s9_52 d10_52 t10_52 s10_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_52_m_53 (by omega) (by omega)
private def d11_52 : Vec := f5Fixture 11 52 11
private def t11_52 : Vec := f5Fixture 12 52 11
private def s11_52 : Vec := f5Fixture 10 52 11
private def f11_52 : Nat → Bool := streamI 52 p s10_52 d11_52 t11_52 s11_52 cols0
private theorem c11_52_0 : rangeCheck 0 12 f11_52 = true := by decide +kernel
private theorem c11_52_1 : rangeCheck 12 12 f11_52 = true := by decide +kernel
private theorem c11_52_2 : rangeCheck 24 12 f11_52 = true := by decide +kernel
private theorem c11_52_3 : rangeCheck 36 12 f11_52 = true := by decide +kernel
private theorem c11_52_4 : rangeCheck 48 5 f11_52 = true := by decide +kernel
private theorem c11_52_m_24 : rangeCheck 0 24 f11_52 = true := concatenate 0 12 12 c11_52_0 c11_52_1
private theorem c11_52_m_36 : rangeCheck 0 36 f11_52 = true := concatenate 0 24 12 c11_52_m_24 c11_52_2
private theorem c11_52_m_48 : rangeCheck 0 48 f11_52 = true := concatenate 0 36 12 c11_52_m_36 c11_52_3
private theorem c11_52_m_53 : rangeCheck 0 53 f11_52 = true := concatenate 0 48 5 c11_52_m_48 c11_52_4
private theorem h11_52 : StepInput 52 p s10_52 d11_52 t11_52 s11_52 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_52_m_53 (by omega) (by omega)
private def sums_52 : Vec := f5Fixture 13 52 0
private theorem rr_52_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_52 sums_52) = true := by decide +kernel
private theorem rr_52_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_52 sums_52) = true := by decide +kernel
private theorem rr_52_2 : rangeCheck 48 5 (fun z => rootRowOK z a s11_52 sums_52) = true := by decide +kernel
private theorem rr_52_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_52 sums_52) = true := concatenate 0 24 24 rr_52_0 rr_52_1
private theorem rr_52_m_53 : rangeCheck 0 53 (fun z => rootRowOK z a s11_52 sums_52) = true := concatenate 0 48 5 rr_52_m_48 rr_52_2
private theorem root_52 : rootRaw 52 p a s11_52 = 281524484291778103451909797264122732020739 := by
  rw [root_rows 52 p a s11_52 sums_52 (fun z hz => checked_range rr_52_m_53 (by omega) (by omega))]; decide +kernel
private theorem rm_52_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_52.getD z 0)) = true := by decide +kernel
private theorem rm_52_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_52.getD z 0)) = true := by decide +kernel
private theorem rm_52_2 : rangeCheck 48 5 (fun z => rowMaxOK z (s5_52.getD z 0)) = true := by decide +kernel
private theorem rm_52_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_52.getD z 0)) = true := concatenate 0 24 24 rm_52_0 rm_52_1
private theorem rm_52_m_53 : rangeCheck 0 53 (fun z => rowMaxOK z (s5_52.getD z 0)) = true := concatenate 0 48 5 rm_52_m_48 rm_52_2
private theorem lo6val_52 : lower6Raw 52 p s5_52 = f5PredLo6 52 := by decide +kernel
private theorem state5_52 : f5State5 52 = matrix 52 s5_52 := by
  have ok := setup67.down (by decide : 52 ≤ 67)
  have hp : WeightsCorrect 52 (bins 16 52) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 52 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 52 s0_52 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_52_m_53 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 52 ≤ 113) _ _ p s0_52 d1_52 t1_52 s1_52 colsGL hp hkGL h1_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s1_52 d2_52 t2_52 s2_52 colsGL hp hkGL h2_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s2_52 d3_52 t3_52 s3_52 colsGL hp hkGL h3_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s3_52 d4_52 t4_52 s4_52 colsGL hp hkGL h4_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s4_52 d5_52 t5_52 s5_52 colsGL hp hkGL h5_52]
theorem lower6_52 (pick : Nat → Nat) (hpick : ∀ z ≤ 52, pick z ≤ z) :
    round (sum (52 + 1) fun z => read (bins 16 52) 52 z * read (f5State5 52) z (pick z)) ≤ f5PredLo6 52 := by
  have ok := setup67.down (by decide : 52 ≤ 67)
  rw [state5_52]
  exact (lower6_bound p s5_52 ok.weights (fun z hz => checked_range rm_52_m_53 (by omega) (by omega)) pick hpick).trans_eq lo6val_52
theorem replay_52 : f5Inside 52 = f5Predicted 52 := by
  have ok := setup67.down (by decide : 52 ≤ 67)
  have hp : WeightsCorrect 52 (bins 16 52) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 52 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 52 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 52 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_52]
  rw [mat_step (by decide : 52 ≤ 113) _ _ p s5_52 d6_52 t6_52 s6_52 colsG hp hkG h6_52]; simp only [iterate]
  rw [mat_step (by decide : 52 ≤ 113) _ _ p s6_52 d7_52 t7_52 s7_52 colsGL hp hkGL h7_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s7_52 d8_52 t8_52 s8_52 colsGL hp hkGL h8_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s8_52 d9_52 t9_52 s9_52 colsGL hp hkGL h9_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s9_52 d10_52 t10_52 s10_52 colsGL hp hkGL h10_52,
      mat_step (by decide : 52 ≤ 113) _ _ p s10_52 d11_52 t11_52 s11_52 cols0 hp hk0 h11_52]
  exact ((root_correct p a s11_52 ok.weights ok.initial).trans root_52).trans (by decide +kernel)
private def u0_52 : Vec := f5Fixture 14 52 0
private theorem ust_52_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_52.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_52_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_52.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_52_2 : rangeCheck 48 5 (fun z => fastStartOK z (u0_52.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_52_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_52.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_52_0 ust_52_1
private theorem ust_52_m_53 : rangeCheck 0 53 (fun z => fastStartOK z (u0_52.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 5 ust_52_m_48 ust_52_2
private def ud1_52 : Vec := f5Fixture 15 52 1
private def ut1_52 : Vec := f5Fixture 16 52 1
private def u1_52 : Vec := f5Fixture 14 52 1
private def uf1_52 : Nat → Bool := streamI 52 p u0_52 ud1_52 ut1_52 u1_52 colsGL
private theorem uc1_52_0 : rangeCheck 0 12 uf1_52 = true := by decide +kernel
private theorem uc1_52_1 : rangeCheck 12 12 uf1_52 = true := by decide +kernel
private theorem uc1_52_2 : rangeCheck 24 12 uf1_52 = true := by decide +kernel
private theorem uc1_52_3 : rangeCheck 36 12 uf1_52 = true := by decide +kernel
private theorem uc1_52_4 : rangeCheck 48 5 uf1_52 = true := by decide +kernel
private theorem uc1_52_m_24 : rangeCheck 0 24 uf1_52 = true := concatenate 0 12 12 uc1_52_0 uc1_52_1
private theorem uc1_52_m_36 : rangeCheck 0 36 uf1_52 = true := concatenate 0 24 12 uc1_52_m_24 uc1_52_2
private theorem uc1_52_m_48 : rangeCheck 0 48 uf1_52 = true := concatenate 0 36 12 uc1_52_m_36 uc1_52_3
private theorem uc1_52_m_53 : rangeCheck 0 53 uf1_52 = true := concatenate 0 48 5 uc1_52_m_48 uc1_52_4
private theorem uh1_52 : StepInput 52 p u0_52 ud1_52 ut1_52 u1_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_52_m_53 (by omega) (by omega)
private def ud2_52 : Vec := f5Fixture 15 52 2
private def ut2_52 : Vec := f5Fixture 16 52 2
private def u2_52 : Vec := f5Fixture 14 52 2
private def uf2_52 : Nat → Bool := streamI 52 p u1_52 ud2_52 ut2_52 u2_52 colsGL
private theorem uc2_52_0 : rangeCheck 0 12 uf2_52 = true := by decide +kernel
private theorem uc2_52_1 : rangeCheck 12 12 uf2_52 = true := by decide +kernel
private theorem uc2_52_2 : rangeCheck 24 12 uf2_52 = true := by decide +kernel
private theorem uc2_52_3 : rangeCheck 36 12 uf2_52 = true := by decide +kernel
private theorem uc2_52_4 : rangeCheck 48 5 uf2_52 = true := by decide +kernel
private theorem uc2_52_m_24 : rangeCheck 0 24 uf2_52 = true := concatenate 0 12 12 uc2_52_0 uc2_52_1
private theorem uc2_52_m_36 : rangeCheck 0 36 uf2_52 = true := concatenate 0 24 12 uc2_52_m_24 uc2_52_2
private theorem uc2_52_m_48 : rangeCheck 0 48 uf2_52 = true := concatenate 0 36 12 uc2_52_m_36 uc2_52_3
private theorem uc2_52_m_53 : rangeCheck 0 53 uf2_52 = true := concatenate 0 48 5 uc2_52_m_48 uc2_52_4
private theorem uh2_52 : StepInput 52 p u1_52 ud2_52 ut2_52 u2_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_52_m_53 (by omega) (by omega)
private def ud3_52 : Vec := f5Fixture 15 52 3
private def ut3_52 : Vec := f5Fixture 16 52 3
private def u3_52 : Vec := f5Fixture 14 52 3
private def uf3_52 : Nat → Bool := streamI 52 p u2_52 ud3_52 ut3_52 u3_52 colsGL
private theorem uc3_52_0 : rangeCheck 0 12 uf3_52 = true := by decide +kernel
private theorem uc3_52_1 : rangeCheck 12 12 uf3_52 = true := by decide +kernel
private theorem uc3_52_2 : rangeCheck 24 12 uf3_52 = true := by decide +kernel
private theorem uc3_52_3 : rangeCheck 36 12 uf3_52 = true := by decide +kernel
private theorem uc3_52_4 : rangeCheck 48 5 uf3_52 = true := by decide +kernel
private theorem uc3_52_m_24 : rangeCheck 0 24 uf3_52 = true := concatenate 0 12 12 uc3_52_0 uc3_52_1
private theorem uc3_52_m_36 : rangeCheck 0 36 uf3_52 = true := concatenate 0 24 12 uc3_52_m_24 uc3_52_2
private theorem uc3_52_m_48 : rangeCheck 0 48 uf3_52 = true := concatenate 0 36 12 uc3_52_m_36 uc3_52_3
private theorem uc3_52_m_53 : rangeCheck 0 53 uf3_52 = true := concatenate 0 48 5 uc3_52_m_48 uc3_52_4
private theorem uh3_52 : StepInput 52 p u2_52 ud3_52 ut3_52 u3_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_52_m_53 (by omega) (by omega)
private def ud4_52 : Vec := f5Fixture 15 52 4
private def ut4_52 : Vec := f5Fixture 16 52 4
private def u4_52 : Vec := f5Fixture 14 52 4
private def uf4_52 : Nat → Bool := streamI 52 p u3_52 ud4_52 ut4_52 u4_52 colsGL
private theorem uc4_52_0 : rangeCheck 0 12 uf4_52 = true := by decide +kernel
private theorem uc4_52_1 : rangeCheck 12 12 uf4_52 = true := by decide +kernel
private theorem uc4_52_2 : rangeCheck 24 12 uf4_52 = true := by decide +kernel
private theorem uc4_52_3 : rangeCheck 36 12 uf4_52 = true := by decide +kernel
private theorem uc4_52_4 : rangeCheck 48 5 uf4_52 = true := by decide +kernel
private theorem uc4_52_m_24 : rangeCheck 0 24 uf4_52 = true := concatenate 0 12 12 uc4_52_0 uc4_52_1
private theorem uc4_52_m_36 : rangeCheck 0 36 uf4_52 = true := concatenate 0 24 12 uc4_52_m_24 uc4_52_2
private theorem uc4_52_m_48 : rangeCheck 0 48 uf4_52 = true := concatenate 0 36 12 uc4_52_m_36 uc4_52_3
private theorem uc4_52_m_53 : rangeCheck 0 53 uf4_52 = true := concatenate 0 48 5 uc4_52_m_48 uc4_52_4
private theorem uh4_52 : StepInput 52 p u3_52 ud4_52 ut4_52 u4_52 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_52_m_53 (by omega) (by omega)
private def ud5_52 : Vec := f5Fixture 15 52 5
private def ut5_52 : Vec := f5Fixture 16 52 5
private def u5_52 : Vec := f5Fixture 14 52 5
private def uf5_52 : Nat → Bool := streamI 52 p u4_52 ud5_52 ut5_52 u5_52 cols0
private theorem uc5_52_0 : rangeCheck 0 12 uf5_52 = true := by decide +kernel
private theorem uc5_52_1 : rangeCheck 12 12 uf5_52 = true := by decide +kernel
private theorem uc5_52_2 : rangeCheck 24 12 uf5_52 = true := by decide +kernel
private theorem uc5_52_3 : rangeCheck 36 12 uf5_52 = true := by decide +kernel
private theorem uc5_52_4 : rangeCheck 48 5 uf5_52 = true := by decide +kernel
private theorem uc5_52_m_24 : rangeCheck 0 24 uf5_52 = true := concatenate 0 12 12 uc5_52_0 uc5_52_1
private theorem uc5_52_m_36 : rangeCheck 0 36 uf5_52 = true := concatenate 0 24 12 uc5_52_m_24 uc5_52_2
private theorem uc5_52_m_48 : rangeCheck 0 48 uf5_52 = true := concatenate 0 36 12 uc5_52_m_36 uc5_52_3
private theorem uc5_52_m_53 : rangeCheck 0 53 uf5_52 = true := concatenate 0 48 5 uc5_52_m_48 uc5_52_4
private theorem uh5_52 : StepInput 52 p u4_52 ud5_52 ut5_52 u5_52 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_52_m_53 (by omega) (by omega)
private def usums_52 : Vec := f5Fixture 17 52 0
private theorem urr_52_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_52 usums_52) = true := by decide +kernel
private theorem urr_52_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_52 usums_52) = true := by decide +kernel
private theorem urr_52_2 : rangeCheck 48 5 (fun z => rootRowOK z a u5_52 usums_52) = true := by decide +kernel
private theorem urr_52_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_52 usums_52) = true := concatenate 0 24 24 urr_52_0 urr_52_1
private theorem urr_52_m_53 : rangeCheck 0 53 (fun z => rootRowOK z a u5_52 usums_52) = true := concatenate 0 48 5 urr_52_m_48 urr_52_2
private theorem uroot_52 : rootRaw 52 p a u5_52 = 2334247315968982687705807631882996444419709104285864902 := by
  rw [root_rows 52 p a u5_52 usums_52 (fun z hz => checked_range urr_52_m_53 (by omega) (by omega))]; decide +kernel
theorem upper6_52 : f5InUpper6 52 = f5PredUp6 52 := by
  have ok := setup67.down (by decide : 52 ≤ 67)
  have hp : WeightsCorrect 52 (bins 16 52) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 52 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 52 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 52 u0_52 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_52_m_53 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 52 ≤ 113) _ _ p u0_52 ud1_52 ut1_52 u1_52 colsGL hp hkGL uh1_52,
      mat_step (by decide : 52 ≤ 113) _ _ p u1_52 ud2_52 ut2_52 u2_52 colsGL hp hkGL uh2_52,
      mat_step (by decide : 52 ≤ 113) _ _ p u2_52 ud3_52 ut3_52 u3_52 colsGL hp hkGL uh3_52,
      mat_step (by decide : 52 ≤ 113) _ _ p u3_52 ud4_52 ut4_52 u4_52 colsGL hp hkGL uh4_52,
      mat_step (by decide : 52 ≤ 113) _ _ p u4_52 ud5_52 ut5_52 u5_52 cols0 hp hk0 uh5_52]
  exact ((root_correct p a u5_52 ok.weights ok.initial).trans uroot_52).trans (by decide +kernel)
end Q52

section Q53
private def s0_53 : Vec := f5Fixture 10 53 0
private theorem st_53_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_53.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_53_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_53.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_53_2 : rangeCheck 48 6 (fun z => fastStartOK z (s0_53.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_53_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_53.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_53_0 st_53_1
private theorem st_53_m_54 : rangeCheck 0 54 (fun z => fastStartOK z (s0_53.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 6 st_53_m_48 st_53_2
private def d1_53 : Vec := f5Fixture 11 53 1
private def t1_53 : Vec := f5Fixture 12 53 1
private def s1_53 : Vec := f5Fixture 10 53 1
private def f1_53 : Nat → Bool := streamI 53 p s0_53 d1_53 t1_53 s1_53 colsGL
private theorem c1_53_0 : rangeCheck 0 12 f1_53 = true := by decide +kernel
private theorem c1_53_1 : rangeCheck 12 12 f1_53 = true := by decide +kernel
private theorem c1_53_2 : rangeCheck 24 12 f1_53 = true := by decide +kernel
private theorem c1_53_3 : rangeCheck 36 12 f1_53 = true := by decide +kernel
private theorem c1_53_4 : rangeCheck 48 6 f1_53 = true := by decide +kernel
private theorem c1_53_m_24 : rangeCheck 0 24 f1_53 = true := concatenate 0 12 12 c1_53_0 c1_53_1
private theorem c1_53_m_36 : rangeCheck 0 36 f1_53 = true := concatenate 0 24 12 c1_53_m_24 c1_53_2
private theorem c1_53_m_48 : rangeCheck 0 48 f1_53 = true := concatenate 0 36 12 c1_53_m_36 c1_53_3
private theorem c1_53_m_54 : rangeCheck 0 54 f1_53 = true := concatenate 0 48 6 c1_53_m_48 c1_53_4
private theorem h1_53 : StepInput 53 p s0_53 d1_53 t1_53 s1_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_53_m_54 (by omega) (by omega)
private def d2_53 : Vec := f5Fixture 11 53 2
private def t2_53 : Vec := f5Fixture 12 53 2
private def s2_53 : Vec := f5Fixture 10 53 2
private def f2_53 : Nat → Bool := streamI 53 p s1_53 d2_53 t2_53 s2_53 colsGL
private theorem c2_53_0 : rangeCheck 0 12 f2_53 = true := by decide +kernel
private theorem c2_53_1 : rangeCheck 12 12 f2_53 = true := by decide +kernel
private theorem c2_53_2 : rangeCheck 24 12 f2_53 = true := by decide +kernel
private theorem c2_53_3 : rangeCheck 36 12 f2_53 = true := by decide +kernel
private theorem c2_53_4 : rangeCheck 48 6 f2_53 = true := by decide +kernel
private theorem c2_53_m_24 : rangeCheck 0 24 f2_53 = true := concatenate 0 12 12 c2_53_0 c2_53_1
private theorem c2_53_m_36 : rangeCheck 0 36 f2_53 = true := concatenate 0 24 12 c2_53_m_24 c2_53_2
private theorem c2_53_m_48 : rangeCheck 0 48 f2_53 = true := concatenate 0 36 12 c2_53_m_36 c2_53_3
private theorem c2_53_m_54 : rangeCheck 0 54 f2_53 = true := concatenate 0 48 6 c2_53_m_48 c2_53_4
private theorem h2_53 : StepInput 53 p s1_53 d2_53 t2_53 s2_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_53_m_54 (by omega) (by omega)
private def d3_53 : Vec := f5Fixture 11 53 3
private def t3_53 : Vec := f5Fixture 12 53 3
private def s3_53 : Vec := f5Fixture 10 53 3
private def f3_53 : Nat → Bool := streamI 53 p s2_53 d3_53 t3_53 s3_53 colsGL
private theorem c3_53_0 : rangeCheck 0 12 f3_53 = true := by decide +kernel
private theorem c3_53_1 : rangeCheck 12 12 f3_53 = true := by decide +kernel
private theorem c3_53_2 : rangeCheck 24 12 f3_53 = true := by decide +kernel
private theorem c3_53_3 : rangeCheck 36 12 f3_53 = true := by decide +kernel
private theorem c3_53_4 : rangeCheck 48 6 f3_53 = true := by decide +kernel
private theorem c3_53_m_24 : rangeCheck 0 24 f3_53 = true := concatenate 0 12 12 c3_53_0 c3_53_1
private theorem c3_53_m_36 : rangeCheck 0 36 f3_53 = true := concatenate 0 24 12 c3_53_m_24 c3_53_2
private theorem c3_53_m_48 : rangeCheck 0 48 f3_53 = true := concatenate 0 36 12 c3_53_m_36 c3_53_3
private theorem c3_53_m_54 : rangeCheck 0 54 f3_53 = true := concatenate 0 48 6 c3_53_m_48 c3_53_4
private theorem h3_53 : StepInput 53 p s2_53 d3_53 t3_53 s3_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_53_m_54 (by omega) (by omega)
private def d4_53 : Vec := f5Fixture 11 53 4
private def t4_53 : Vec := f5Fixture 12 53 4
private def s4_53 : Vec := f5Fixture 10 53 4
private def f4_53 : Nat → Bool := streamI 53 p s3_53 d4_53 t4_53 s4_53 colsGL
private theorem c4_53_0 : rangeCheck 0 12 f4_53 = true := by decide +kernel
private theorem c4_53_1 : rangeCheck 12 12 f4_53 = true := by decide +kernel
private theorem c4_53_2 : rangeCheck 24 12 f4_53 = true := by decide +kernel
private theorem c4_53_3 : rangeCheck 36 12 f4_53 = true := by decide +kernel
private theorem c4_53_4 : rangeCheck 48 6 f4_53 = true := by decide +kernel
private theorem c4_53_m_24 : rangeCheck 0 24 f4_53 = true := concatenate 0 12 12 c4_53_0 c4_53_1
private theorem c4_53_m_36 : rangeCheck 0 36 f4_53 = true := concatenate 0 24 12 c4_53_m_24 c4_53_2
private theorem c4_53_m_48 : rangeCheck 0 48 f4_53 = true := concatenate 0 36 12 c4_53_m_36 c4_53_3
private theorem c4_53_m_54 : rangeCheck 0 54 f4_53 = true := concatenate 0 48 6 c4_53_m_48 c4_53_4
private theorem h4_53 : StepInput 53 p s3_53 d4_53 t4_53 s4_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_53_m_54 (by omega) (by omega)
private def d5_53 : Vec := f5Fixture 11 53 5
private def t5_53 : Vec := f5Fixture 12 53 5
private def s5_53 : Vec := f5Fixture 10 53 5
private def f5_53 : Nat → Bool := streamI 53 p s4_53 d5_53 t5_53 s5_53 colsGL
private theorem c5_53_0 : rangeCheck 0 12 f5_53 = true := by decide +kernel
private theorem c5_53_1 : rangeCheck 12 12 f5_53 = true := by decide +kernel
private theorem c5_53_2 : rangeCheck 24 12 f5_53 = true := by decide +kernel
private theorem c5_53_3 : rangeCheck 36 12 f5_53 = true := by decide +kernel
private theorem c5_53_4 : rangeCheck 48 6 f5_53 = true := by decide +kernel
private theorem c5_53_m_24 : rangeCheck 0 24 f5_53 = true := concatenate 0 12 12 c5_53_0 c5_53_1
private theorem c5_53_m_36 : rangeCheck 0 36 f5_53 = true := concatenate 0 24 12 c5_53_m_24 c5_53_2
private theorem c5_53_m_48 : rangeCheck 0 48 f5_53 = true := concatenate 0 36 12 c5_53_m_36 c5_53_3
private theorem c5_53_m_54 : rangeCheck 0 54 f5_53 = true := concatenate 0 48 6 c5_53_m_48 c5_53_4
private theorem h5_53 : StepInput 53 p s4_53 d5_53 t5_53 s5_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_53_m_54 (by omega) (by omega)
private def d6_53 : Vec := f5Fixture 11 53 6
private def t6_53 : Vec := f5Fixture 12 53 6
private def s6_53 : Vec := f5Fixture 10 53 6
private def f6_53 : Nat → Bool := streamI 53 p s5_53 d6_53 t6_53 s6_53 colsG
private theorem c6_53_0 : rangeCheck 0 12 f6_53 = true := by decide +kernel
private theorem c6_53_1 : rangeCheck 12 12 f6_53 = true := by decide +kernel
private theorem c6_53_2 : rangeCheck 24 12 f6_53 = true := by decide +kernel
private theorem c6_53_3 : rangeCheck 36 12 f6_53 = true := by decide +kernel
private theorem c6_53_4 : rangeCheck 48 6 f6_53 = true := by decide +kernel
private theorem c6_53_m_24 : rangeCheck 0 24 f6_53 = true := concatenate 0 12 12 c6_53_0 c6_53_1
private theorem c6_53_m_36 : rangeCheck 0 36 f6_53 = true := concatenate 0 24 12 c6_53_m_24 c6_53_2
private theorem c6_53_m_48 : rangeCheck 0 48 f6_53 = true := concatenate 0 36 12 c6_53_m_36 c6_53_3
private theorem c6_53_m_54 : rangeCheck 0 54 f6_53 = true := concatenate 0 48 6 c6_53_m_48 c6_53_4
private theorem h6_53 : StepInput 53 p s5_53 d6_53 t6_53 s6_53 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_53_m_54 (by omega) (by omega)
private def d7_53 : Vec := f5Fixture 11 53 7
private def t7_53 : Vec := f5Fixture 12 53 7
private def s7_53 : Vec := f5Fixture 10 53 7
private def f7_53 : Nat → Bool := streamI 53 p s6_53 d7_53 t7_53 s7_53 colsGL
private theorem c7_53_0 : rangeCheck 0 12 f7_53 = true := by decide +kernel
private theorem c7_53_1 : rangeCheck 12 12 f7_53 = true := by decide +kernel
private theorem c7_53_2 : rangeCheck 24 12 f7_53 = true := by decide +kernel
private theorem c7_53_3 : rangeCheck 36 12 f7_53 = true := by decide +kernel
private theorem c7_53_4 : rangeCheck 48 6 f7_53 = true := by decide +kernel
private theorem c7_53_m_24 : rangeCheck 0 24 f7_53 = true := concatenate 0 12 12 c7_53_0 c7_53_1
private theorem c7_53_m_36 : rangeCheck 0 36 f7_53 = true := concatenate 0 24 12 c7_53_m_24 c7_53_2
private theorem c7_53_m_48 : rangeCheck 0 48 f7_53 = true := concatenate 0 36 12 c7_53_m_36 c7_53_3
private theorem c7_53_m_54 : rangeCheck 0 54 f7_53 = true := concatenate 0 48 6 c7_53_m_48 c7_53_4
private theorem h7_53 : StepInput 53 p s6_53 d7_53 t7_53 s7_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_53_m_54 (by omega) (by omega)
private def d8_53 : Vec := f5Fixture 11 53 8
private def t8_53 : Vec := f5Fixture 12 53 8
private def s8_53 : Vec := f5Fixture 10 53 8
private def f8_53 : Nat → Bool := streamI 53 p s7_53 d8_53 t8_53 s8_53 colsGL
private theorem c8_53_0 : rangeCheck 0 12 f8_53 = true := by decide +kernel
private theorem c8_53_1 : rangeCheck 12 12 f8_53 = true := by decide +kernel
private theorem c8_53_2 : rangeCheck 24 12 f8_53 = true := by decide +kernel
private theorem c8_53_3 : rangeCheck 36 12 f8_53 = true := by decide +kernel
private theorem c8_53_4 : rangeCheck 48 6 f8_53 = true := by decide +kernel
private theorem c8_53_m_24 : rangeCheck 0 24 f8_53 = true := concatenate 0 12 12 c8_53_0 c8_53_1
private theorem c8_53_m_36 : rangeCheck 0 36 f8_53 = true := concatenate 0 24 12 c8_53_m_24 c8_53_2
private theorem c8_53_m_48 : rangeCheck 0 48 f8_53 = true := concatenate 0 36 12 c8_53_m_36 c8_53_3
private theorem c8_53_m_54 : rangeCheck 0 54 f8_53 = true := concatenate 0 48 6 c8_53_m_48 c8_53_4
private theorem h8_53 : StepInput 53 p s7_53 d8_53 t8_53 s8_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_53_m_54 (by omega) (by omega)
private def d9_53 : Vec := f5Fixture 11 53 9
private def t9_53 : Vec := f5Fixture 12 53 9
private def s9_53 : Vec := f5Fixture 10 53 9
private def f9_53 : Nat → Bool := streamI 53 p s8_53 d9_53 t9_53 s9_53 colsGL
private theorem c9_53_0 : rangeCheck 0 12 f9_53 = true := by decide +kernel
private theorem c9_53_1 : rangeCheck 12 12 f9_53 = true := by decide +kernel
private theorem c9_53_2 : rangeCheck 24 12 f9_53 = true := by decide +kernel
private theorem c9_53_3 : rangeCheck 36 12 f9_53 = true := by decide +kernel
private theorem c9_53_4 : rangeCheck 48 6 f9_53 = true := by decide +kernel
private theorem c9_53_m_24 : rangeCheck 0 24 f9_53 = true := concatenate 0 12 12 c9_53_0 c9_53_1
private theorem c9_53_m_36 : rangeCheck 0 36 f9_53 = true := concatenate 0 24 12 c9_53_m_24 c9_53_2
private theorem c9_53_m_48 : rangeCheck 0 48 f9_53 = true := concatenate 0 36 12 c9_53_m_36 c9_53_3
private theorem c9_53_m_54 : rangeCheck 0 54 f9_53 = true := concatenate 0 48 6 c9_53_m_48 c9_53_4
private theorem h9_53 : StepInput 53 p s8_53 d9_53 t9_53 s9_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_53_m_54 (by omega) (by omega)
private def d10_53 : Vec := f5Fixture 11 53 10
private def t10_53 : Vec := f5Fixture 12 53 10
private def s10_53 : Vec := f5Fixture 10 53 10
private def f10_53 : Nat → Bool := streamI 53 p s9_53 d10_53 t10_53 s10_53 colsGL
private theorem c10_53_0 : rangeCheck 0 12 f10_53 = true := by decide +kernel
private theorem c10_53_1 : rangeCheck 12 12 f10_53 = true := by decide +kernel
private theorem c10_53_2 : rangeCheck 24 12 f10_53 = true := by decide +kernel
private theorem c10_53_3 : rangeCheck 36 12 f10_53 = true := by decide +kernel
private theorem c10_53_4 : rangeCheck 48 6 f10_53 = true := by decide +kernel
private theorem c10_53_m_24 : rangeCheck 0 24 f10_53 = true := concatenate 0 12 12 c10_53_0 c10_53_1
private theorem c10_53_m_36 : rangeCheck 0 36 f10_53 = true := concatenate 0 24 12 c10_53_m_24 c10_53_2
private theorem c10_53_m_48 : rangeCheck 0 48 f10_53 = true := concatenate 0 36 12 c10_53_m_36 c10_53_3
private theorem c10_53_m_54 : rangeCheck 0 54 f10_53 = true := concatenate 0 48 6 c10_53_m_48 c10_53_4
private theorem h10_53 : StepInput 53 p s9_53 d10_53 t10_53 s10_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_53_m_54 (by omega) (by omega)
private def d11_53 : Vec := f5Fixture 11 53 11
private def t11_53 : Vec := f5Fixture 12 53 11
private def s11_53 : Vec := f5Fixture 10 53 11
private def f11_53 : Nat → Bool := streamI 53 p s10_53 d11_53 t11_53 s11_53 cols0
private theorem c11_53_0 : rangeCheck 0 12 f11_53 = true := by decide +kernel
private theorem c11_53_1 : rangeCheck 12 12 f11_53 = true := by decide +kernel
private theorem c11_53_2 : rangeCheck 24 12 f11_53 = true := by decide +kernel
private theorem c11_53_3 : rangeCheck 36 12 f11_53 = true := by decide +kernel
private theorem c11_53_4 : rangeCheck 48 6 f11_53 = true := by decide +kernel
private theorem c11_53_m_24 : rangeCheck 0 24 f11_53 = true := concatenate 0 12 12 c11_53_0 c11_53_1
private theorem c11_53_m_36 : rangeCheck 0 36 f11_53 = true := concatenate 0 24 12 c11_53_m_24 c11_53_2
private theorem c11_53_m_48 : rangeCheck 0 48 f11_53 = true := concatenate 0 36 12 c11_53_m_36 c11_53_3
private theorem c11_53_m_54 : rangeCheck 0 54 f11_53 = true := concatenate 0 48 6 c11_53_m_48 c11_53_4
private theorem h11_53 : StepInput 53 p s10_53 d11_53 t11_53 s11_53 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_53_m_54 (by omega) (by omega)
private def sums_53 : Vec := f5Fixture 13 53 0
private theorem rr_53_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_53 sums_53) = true := by decide +kernel
private theorem rr_53_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_53 sums_53) = true := by decide +kernel
private theorem rr_53_2 : rangeCheck 48 6 (fun z => rootRowOK z a s11_53 sums_53) = true := by decide +kernel
private theorem rr_53_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_53 sums_53) = true := concatenate 0 24 24 rr_53_0 rr_53_1
private theorem rr_53_m_54 : rangeCheck 0 54 (fun z => rootRowOK z a s11_53 sums_53) = true := concatenate 0 48 6 rr_53_m_48 rr_53_2
private theorem root_53 : rootRaw 53 p a s11_53 = 381134992859039368697481590068909822099002 := by
  rw [root_rows 53 p a s11_53 sums_53 (fun z hz => checked_range rr_53_m_54 (by omega) (by omega))]; decide +kernel
private theorem rm_53_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_53.getD z 0)) = true := by decide +kernel
private theorem rm_53_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_53.getD z 0)) = true := by decide +kernel
private theorem rm_53_2 : rangeCheck 48 6 (fun z => rowMaxOK z (s5_53.getD z 0)) = true := by decide +kernel
private theorem rm_53_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_53.getD z 0)) = true := concatenate 0 24 24 rm_53_0 rm_53_1
private theorem rm_53_m_54 : rangeCheck 0 54 (fun z => rowMaxOK z (s5_53.getD z 0)) = true := concatenate 0 48 6 rm_53_m_48 rm_53_2
private theorem lo6val_53 : lower6Raw 53 p s5_53 = f5PredLo6 53 := by decide +kernel
private theorem state5_53 : f5State5 53 = matrix 53 s5_53 := by
  have ok := setup67.down (by decide : 53 ≤ 67)
  have hp : WeightsCorrect 53 (bins 16 53) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 53 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 53 s0_53 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_53_m_54 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 53 ≤ 113) _ _ p s0_53 d1_53 t1_53 s1_53 colsGL hp hkGL h1_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s1_53 d2_53 t2_53 s2_53 colsGL hp hkGL h2_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s2_53 d3_53 t3_53 s3_53 colsGL hp hkGL h3_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s3_53 d4_53 t4_53 s4_53 colsGL hp hkGL h4_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s4_53 d5_53 t5_53 s5_53 colsGL hp hkGL h5_53]
theorem lower6_53 (pick : Nat → Nat) (hpick : ∀ z ≤ 53, pick z ≤ z) :
    round (sum (53 + 1) fun z => read (bins 16 53) 53 z * read (f5State5 53) z (pick z)) ≤ f5PredLo6 53 := by
  have ok := setup67.down (by decide : 53 ≤ 67)
  rw [state5_53]
  exact (lower6_bound p s5_53 ok.weights (fun z hz => checked_range rm_53_m_54 (by omega) (by omega)) pick hpick).trans_eq lo6val_53
theorem replay_53 : f5Inside 53 = f5Predicted 53 := by
  have ok := setup67.down (by decide : 53 ≤ 67)
  have hp : WeightsCorrect 53 (bins 16 53) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 53 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 53 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 53 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_53]
  rw [mat_step (by decide : 53 ≤ 113) _ _ p s5_53 d6_53 t6_53 s6_53 colsG hp hkG h6_53]; simp only [iterate]
  rw [mat_step (by decide : 53 ≤ 113) _ _ p s6_53 d7_53 t7_53 s7_53 colsGL hp hkGL h7_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s7_53 d8_53 t8_53 s8_53 colsGL hp hkGL h8_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s8_53 d9_53 t9_53 s9_53 colsGL hp hkGL h9_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s9_53 d10_53 t10_53 s10_53 colsGL hp hkGL h10_53,
      mat_step (by decide : 53 ≤ 113) _ _ p s10_53 d11_53 t11_53 s11_53 cols0 hp hk0 h11_53]
  exact ((root_correct p a s11_53 ok.weights ok.initial).trans root_53).trans (by decide +kernel)
private def u0_53 : Vec := f5Fixture 14 53 0
private theorem ust_53_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_53.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_53_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_53.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_53_2 : rangeCheck 48 6 (fun z => fastStartOK z (u0_53.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_53_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_53.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_53_0 ust_53_1
private theorem ust_53_m_54 : rangeCheck 0 54 (fun z => fastStartOK z (u0_53.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 6 ust_53_m_48 ust_53_2
private def ud1_53 : Vec := f5Fixture 15 53 1
private def ut1_53 : Vec := f5Fixture 16 53 1
private def u1_53 : Vec := f5Fixture 14 53 1
private def uf1_53 : Nat → Bool := streamI 53 p u0_53 ud1_53 ut1_53 u1_53 colsGL
private theorem uc1_53_0 : rangeCheck 0 12 uf1_53 = true := by decide +kernel
private theorem uc1_53_1 : rangeCheck 12 12 uf1_53 = true := by decide +kernel
private theorem uc1_53_2 : rangeCheck 24 12 uf1_53 = true := by decide +kernel
private theorem uc1_53_3 : rangeCheck 36 12 uf1_53 = true := by decide +kernel
private theorem uc1_53_4 : rangeCheck 48 6 uf1_53 = true := by decide +kernel
private theorem uc1_53_m_24 : rangeCheck 0 24 uf1_53 = true := concatenate 0 12 12 uc1_53_0 uc1_53_1
private theorem uc1_53_m_36 : rangeCheck 0 36 uf1_53 = true := concatenate 0 24 12 uc1_53_m_24 uc1_53_2
private theorem uc1_53_m_48 : rangeCheck 0 48 uf1_53 = true := concatenate 0 36 12 uc1_53_m_36 uc1_53_3
private theorem uc1_53_m_54 : rangeCheck 0 54 uf1_53 = true := concatenate 0 48 6 uc1_53_m_48 uc1_53_4
private theorem uh1_53 : StepInput 53 p u0_53 ud1_53 ut1_53 u1_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_53_m_54 (by omega) (by omega)
private def ud2_53 : Vec := f5Fixture 15 53 2
private def ut2_53 : Vec := f5Fixture 16 53 2
private def u2_53 : Vec := f5Fixture 14 53 2
private def uf2_53 : Nat → Bool := streamI 53 p u1_53 ud2_53 ut2_53 u2_53 colsGL
private theorem uc2_53_0 : rangeCheck 0 12 uf2_53 = true := by decide +kernel
private theorem uc2_53_1 : rangeCheck 12 12 uf2_53 = true := by decide +kernel
private theorem uc2_53_2 : rangeCheck 24 12 uf2_53 = true := by decide +kernel
private theorem uc2_53_3 : rangeCheck 36 12 uf2_53 = true := by decide +kernel
private theorem uc2_53_4 : rangeCheck 48 6 uf2_53 = true := by decide +kernel
private theorem uc2_53_m_24 : rangeCheck 0 24 uf2_53 = true := concatenate 0 12 12 uc2_53_0 uc2_53_1
private theorem uc2_53_m_36 : rangeCheck 0 36 uf2_53 = true := concatenate 0 24 12 uc2_53_m_24 uc2_53_2
private theorem uc2_53_m_48 : rangeCheck 0 48 uf2_53 = true := concatenate 0 36 12 uc2_53_m_36 uc2_53_3
private theorem uc2_53_m_54 : rangeCheck 0 54 uf2_53 = true := concatenate 0 48 6 uc2_53_m_48 uc2_53_4
private theorem uh2_53 : StepInput 53 p u1_53 ud2_53 ut2_53 u2_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_53_m_54 (by omega) (by omega)
private def ud3_53 : Vec := f5Fixture 15 53 3
private def ut3_53 : Vec := f5Fixture 16 53 3
private def u3_53 : Vec := f5Fixture 14 53 3
private def uf3_53 : Nat → Bool := streamI 53 p u2_53 ud3_53 ut3_53 u3_53 colsGL
private theorem uc3_53_0 : rangeCheck 0 12 uf3_53 = true := by decide +kernel
private theorem uc3_53_1 : rangeCheck 12 12 uf3_53 = true := by decide +kernel
private theorem uc3_53_2 : rangeCheck 24 12 uf3_53 = true := by decide +kernel
private theorem uc3_53_3 : rangeCheck 36 12 uf3_53 = true := by decide +kernel
private theorem uc3_53_4 : rangeCheck 48 6 uf3_53 = true := by decide +kernel
private theorem uc3_53_m_24 : rangeCheck 0 24 uf3_53 = true := concatenate 0 12 12 uc3_53_0 uc3_53_1
private theorem uc3_53_m_36 : rangeCheck 0 36 uf3_53 = true := concatenate 0 24 12 uc3_53_m_24 uc3_53_2
private theorem uc3_53_m_48 : rangeCheck 0 48 uf3_53 = true := concatenate 0 36 12 uc3_53_m_36 uc3_53_3
private theorem uc3_53_m_54 : rangeCheck 0 54 uf3_53 = true := concatenate 0 48 6 uc3_53_m_48 uc3_53_4
private theorem uh3_53 : StepInput 53 p u2_53 ud3_53 ut3_53 u3_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_53_m_54 (by omega) (by omega)
private def ud4_53 : Vec := f5Fixture 15 53 4
private def ut4_53 : Vec := f5Fixture 16 53 4
private def u4_53 : Vec := f5Fixture 14 53 4
private def uf4_53 : Nat → Bool := streamI 53 p u3_53 ud4_53 ut4_53 u4_53 colsGL
private theorem uc4_53_0 : rangeCheck 0 12 uf4_53 = true := by decide +kernel
private theorem uc4_53_1 : rangeCheck 12 12 uf4_53 = true := by decide +kernel
private theorem uc4_53_2 : rangeCheck 24 12 uf4_53 = true := by decide +kernel
private theorem uc4_53_3 : rangeCheck 36 12 uf4_53 = true := by decide +kernel
private theorem uc4_53_4 : rangeCheck 48 6 uf4_53 = true := by decide +kernel
private theorem uc4_53_m_24 : rangeCheck 0 24 uf4_53 = true := concatenate 0 12 12 uc4_53_0 uc4_53_1
private theorem uc4_53_m_36 : rangeCheck 0 36 uf4_53 = true := concatenate 0 24 12 uc4_53_m_24 uc4_53_2
private theorem uc4_53_m_48 : rangeCheck 0 48 uf4_53 = true := concatenate 0 36 12 uc4_53_m_36 uc4_53_3
private theorem uc4_53_m_54 : rangeCheck 0 54 uf4_53 = true := concatenate 0 48 6 uc4_53_m_48 uc4_53_4
private theorem uh4_53 : StepInput 53 p u3_53 ud4_53 ut4_53 u4_53 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_53_m_54 (by omega) (by omega)
private def ud5_53 : Vec := f5Fixture 15 53 5
private def ut5_53 : Vec := f5Fixture 16 53 5
private def u5_53 : Vec := f5Fixture 14 53 5
private def uf5_53 : Nat → Bool := streamI 53 p u4_53 ud5_53 ut5_53 u5_53 cols0
private theorem uc5_53_0 : rangeCheck 0 12 uf5_53 = true := by decide +kernel
private theorem uc5_53_1 : rangeCheck 12 12 uf5_53 = true := by decide +kernel
private theorem uc5_53_2 : rangeCheck 24 12 uf5_53 = true := by decide +kernel
private theorem uc5_53_3 : rangeCheck 36 12 uf5_53 = true := by decide +kernel
private theorem uc5_53_4 : rangeCheck 48 6 uf5_53 = true := by decide +kernel
private theorem uc5_53_m_24 : rangeCheck 0 24 uf5_53 = true := concatenate 0 12 12 uc5_53_0 uc5_53_1
private theorem uc5_53_m_36 : rangeCheck 0 36 uf5_53 = true := concatenate 0 24 12 uc5_53_m_24 uc5_53_2
private theorem uc5_53_m_48 : rangeCheck 0 48 uf5_53 = true := concatenate 0 36 12 uc5_53_m_36 uc5_53_3
private theorem uc5_53_m_54 : rangeCheck 0 54 uf5_53 = true := concatenate 0 48 6 uc5_53_m_48 uc5_53_4
private theorem uh5_53 : StepInput 53 p u4_53 ud5_53 ut5_53 u5_53 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_53_m_54 (by omega) (by omega)
private def usums_53 : Vec := f5Fixture 17 53 0
private theorem urr_53_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_53 usums_53) = true := by decide +kernel
private theorem urr_53_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_53 usums_53) = true := by decide +kernel
private theorem urr_53_2 : rangeCheck 48 6 (fun z => rootRowOK z a u5_53 usums_53) = true := by decide +kernel
private theorem urr_53_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_53 usums_53) = true := concatenate 0 24 24 urr_53_0 urr_53_1
private theorem urr_53_m_54 : rangeCheck 0 54 (fun z => rootRowOK z a u5_53 usums_53) = true := concatenate 0 48 6 urr_53_m_48 urr_53_2
private theorem uroot_53 : rootRaw 53 p a u5_53 = 2736096692490664595528982939831022555585008199062050465 := by
  rw [root_rows 53 p a u5_53 usums_53 (fun z hz => checked_range urr_53_m_54 (by omega) (by omega))]; decide +kernel
theorem upper6_53 : f5InUpper6 53 = f5PredUp6 53 := by
  have ok := setup67.down (by decide : 53 ≤ 67)
  have hp : WeightsCorrect 53 (bins 16 53) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 53 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 53 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 53 u0_53 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_53_m_54 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 53 ≤ 113) _ _ p u0_53 ud1_53 ut1_53 u1_53 colsGL hp hkGL uh1_53,
      mat_step (by decide : 53 ≤ 113) _ _ p u1_53 ud2_53 ut2_53 u2_53 colsGL hp hkGL uh2_53,
      mat_step (by decide : 53 ≤ 113) _ _ p u2_53 ud3_53 ut3_53 u3_53 colsGL hp hkGL uh3_53,
      mat_step (by decide : 53 ≤ 113) _ _ p u3_53 ud4_53 ut4_53 u4_53 colsGL hp hkGL uh4_53,
      mat_step (by decide : 53 ≤ 113) _ _ p u4_53 ud5_53 ut5_53 u5_53 cols0 hp hk0 uh5_53]
  exact ((root_correct p a u5_53 ok.weights ok.initial).trans uroot_53).trans (by decide +kernel)
end Q53

end ShrincsGolfCandidate.F5_2871.OccReplay4
