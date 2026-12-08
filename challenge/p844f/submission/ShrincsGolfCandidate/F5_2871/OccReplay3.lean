import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay3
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

section Q47
private def s0_47 : Vec := f5Fixture 10 47 0
private theorem st_47_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_47.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_47_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_47.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_47_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_47.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_47_0 st_47_1
private def d1_47 : Vec := f5Fixture 11 47 1
private def t1_47 : Vec := f5Fixture 12 47 1
private def s1_47 : Vec := f5Fixture 10 47 1
private def f1_47 : Nat → Bool := streamI 47 p s0_47 d1_47 t1_47 s1_47 colsGL
private theorem c1_47_0 : rangeCheck 0 12 f1_47 = true := by decide +kernel
private theorem c1_47_1 : rangeCheck 12 12 f1_47 = true := by decide +kernel
private theorem c1_47_2 : rangeCheck 24 12 f1_47 = true := by decide +kernel
private theorem c1_47_3 : rangeCheck 36 12 f1_47 = true := by decide +kernel
private theorem c1_47_m_24 : rangeCheck 0 24 f1_47 = true := concatenate 0 12 12 c1_47_0 c1_47_1
private theorem c1_47_m_36 : rangeCheck 0 36 f1_47 = true := concatenate 0 24 12 c1_47_m_24 c1_47_2
private theorem c1_47_m_48 : rangeCheck 0 48 f1_47 = true := concatenate 0 36 12 c1_47_m_36 c1_47_3
private theorem h1_47 : StepInput 47 p s0_47 d1_47 t1_47 s1_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_47_m_48 (by omega) (by omega)
private def d2_47 : Vec := f5Fixture 11 47 2
private def t2_47 : Vec := f5Fixture 12 47 2
private def s2_47 : Vec := f5Fixture 10 47 2
private def f2_47 : Nat → Bool := streamI 47 p s1_47 d2_47 t2_47 s2_47 colsGL
private theorem c2_47_0 : rangeCheck 0 12 f2_47 = true := by decide +kernel
private theorem c2_47_1 : rangeCheck 12 12 f2_47 = true := by decide +kernel
private theorem c2_47_2 : rangeCheck 24 12 f2_47 = true := by decide +kernel
private theorem c2_47_3 : rangeCheck 36 12 f2_47 = true := by decide +kernel
private theorem c2_47_m_24 : rangeCheck 0 24 f2_47 = true := concatenate 0 12 12 c2_47_0 c2_47_1
private theorem c2_47_m_36 : rangeCheck 0 36 f2_47 = true := concatenate 0 24 12 c2_47_m_24 c2_47_2
private theorem c2_47_m_48 : rangeCheck 0 48 f2_47 = true := concatenate 0 36 12 c2_47_m_36 c2_47_3
private theorem h2_47 : StepInput 47 p s1_47 d2_47 t2_47 s2_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_47_m_48 (by omega) (by omega)
private def d3_47 : Vec := f5Fixture 11 47 3
private def t3_47 : Vec := f5Fixture 12 47 3
private def s3_47 : Vec := f5Fixture 10 47 3
private def f3_47 : Nat → Bool := streamI 47 p s2_47 d3_47 t3_47 s3_47 colsGL
private theorem c3_47_0 : rangeCheck 0 12 f3_47 = true := by decide +kernel
private theorem c3_47_1 : rangeCheck 12 12 f3_47 = true := by decide +kernel
private theorem c3_47_2 : rangeCheck 24 12 f3_47 = true := by decide +kernel
private theorem c3_47_3 : rangeCheck 36 12 f3_47 = true := by decide +kernel
private theorem c3_47_m_24 : rangeCheck 0 24 f3_47 = true := concatenate 0 12 12 c3_47_0 c3_47_1
private theorem c3_47_m_36 : rangeCheck 0 36 f3_47 = true := concatenate 0 24 12 c3_47_m_24 c3_47_2
private theorem c3_47_m_48 : rangeCheck 0 48 f3_47 = true := concatenate 0 36 12 c3_47_m_36 c3_47_3
private theorem h3_47 : StepInput 47 p s2_47 d3_47 t3_47 s3_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_47_m_48 (by omega) (by omega)
private def d4_47 : Vec := f5Fixture 11 47 4
private def t4_47 : Vec := f5Fixture 12 47 4
private def s4_47 : Vec := f5Fixture 10 47 4
private def f4_47 : Nat → Bool := streamI 47 p s3_47 d4_47 t4_47 s4_47 colsGL
private theorem c4_47_0 : rangeCheck 0 12 f4_47 = true := by decide +kernel
private theorem c4_47_1 : rangeCheck 12 12 f4_47 = true := by decide +kernel
private theorem c4_47_2 : rangeCheck 24 12 f4_47 = true := by decide +kernel
private theorem c4_47_3 : rangeCheck 36 12 f4_47 = true := by decide +kernel
private theorem c4_47_m_24 : rangeCheck 0 24 f4_47 = true := concatenate 0 12 12 c4_47_0 c4_47_1
private theorem c4_47_m_36 : rangeCheck 0 36 f4_47 = true := concatenate 0 24 12 c4_47_m_24 c4_47_2
private theorem c4_47_m_48 : rangeCheck 0 48 f4_47 = true := concatenate 0 36 12 c4_47_m_36 c4_47_3
private theorem h4_47 : StepInput 47 p s3_47 d4_47 t4_47 s4_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_47_m_48 (by omega) (by omega)
private def d5_47 : Vec := f5Fixture 11 47 5
private def t5_47 : Vec := f5Fixture 12 47 5
private def s5_47 : Vec := f5Fixture 10 47 5
private def f5_47 : Nat → Bool := streamI 47 p s4_47 d5_47 t5_47 s5_47 colsGL
private theorem c5_47_0 : rangeCheck 0 12 f5_47 = true := by decide +kernel
private theorem c5_47_1 : rangeCheck 12 12 f5_47 = true := by decide +kernel
private theorem c5_47_2 : rangeCheck 24 12 f5_47 = true := by decide +kernel
private theorem c5_47_3 : rangeCheck 36 12 f5_47 = true := by decide +kernel
private theorem c5_47_m_24 : rangeCheck 0 24 f5_47 = true := concatenate 0 12 12 c5_47_0 c5_47_1
private theorem c5_47_m_36 : rangeCheck 0 36 f5_47 = true := concatenate 0 24 12 c5_47_m_24 c5_47_2
private theorem c5_47_m_48 : rangeCheck 0 48 f5_47 = true := concatenate 0 36 12 c5_47_m_36 c5_47_3
private theorem h5_47 : StepInput 47 p s4_47 d5_47 t5_47 s5_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_47_m_48 (by omega) (by omega)
private def d6_47 : Vec := f5Fixture 11 47 6
private def t6_47 : Vec := f5Fixture 12 47 6
private def s6_47 : Vec := f5Fixture 10 47 6
private def f6_47 : Nat → Bool := streamI 47 p s5_47 d6_47 t6_47 s6_47 colsG
private theorem c6_47_0 : rangeCheck 0 12 f6_47 = true := by decide +kernel
private theorem c6_47_1 : rangeCheck 12 12 f6_47 = true := by decide +kernel
private theorem c6_47_2 : rangeCheck 24 12 f6_47 = true := by decide +kernel
private theorem c6_47_3 : rangeCheck 36 12 f6_47 = true := by decide +kernel
private theorem c6_47_m_24 : rangeCheck 0 24 f6_47 = true := concatenate 0 12 12 c6_47_0 c6_47_1
private theorem c6_47_m_36 : rangeCheck 0 36 f6_47 = true := concatenate 0 24 12 c6_47_m_24 c6_47_2
private theorem c6_47_m_48 : rangeCheck 0 48 f6_47 = true := concatenate 0 36 12 c6_47_m_36 c6_47_3
private theorem h6_47 : StepInput 47 p s5_47 d6_47 t6_47 s6_47 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_47_m_48 (by omega) (by omega)
private def d7_47 : Vec := f5Fixture 11 47 7
private def t7_47 : Vec := f5Fixture 12 47 7
private def s7_47 : Vec := f5Fixture 10 47 7
private def f7_47 : Nat → Bool := streamI 47 p s6_47 d7_47 t7_47 s7_47 colsGL
private theorem c7_47_0 : rangeCheck 0 12 f7_47 = true := by decide +kernel
private theorem c7_47_1 : rangeCheck 12 12 f7_47 = true := by decide +kernel
private theorem c7_47_2 : rangeCheck 24 12 f7_47 = true := by decide +kernel
private theorem c7_47_3 : rangeCheck 36 12 f7_47 = true := by decide +kernel
private theorem c7_47_m_24 : rangeCheck 0 24 f7_47 = true := concatenate 0 12 12 c7_47_0 c7_47_1
private theorem c7_47_m_36 : rangeCheck 0 36 f7_47 = true := concatenate 0 24 12 c7_47_m_24 c7_47_2
private theorem c7_47_m_48 : rangeCheck 0 48 f7_47 = true := concatenate 0 36 12 c7_47_m_36 c7_47_3
private theorem h7_47 : StepInput 47 p s6_47 d7_47 t7_47 s7_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_47_m_48 (by omega) (by omega)
private def d8_47 : Vec := f5Fixture 11 47 8
private def t8_47 : Vec := f5Fixture 12 47 8
private def s8_47 : Vec := f5Fixture 10 47 8
private def f8_47 : Nat → Bool := streamI 47 p s7_47 d8_47 t8_47 s8_47 colsGL
private theorem c8_47_0 : rangeCheck 0 12 f8_47 = true := by decide +kernel
private theorem c8_47_1 : rangeCheck 12 12 f8_47 = true := by decide +kernel
private theorem c8_47_2 : rangeCheck 24 12 f8_47 = true := by decide +kernel
private theorem c8_47_3 : rangeCheck 36 12 f8_47 = true := by decide +kernel
private theorem c8_47_m_24 : rangeCheck 0 24 f8_47 = true := concatenate 0 12 12 c8_47_0 c8_47_1
private theorem c8_47_m_36 : rangeCheck 0 36 f8_47 = true := concatenate 0 24 12 c8_47_m_24 c8_47_2
private theorem c8_47_m_48 : rangeCheck 0 48 f8_47 = true := concatenate 0 36 12 c8_47_m_36 c8_47_3
private theorem h8_47 : StepInput 47 p s7_47 d8_47 t8_47 s8_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_47_m_48 (by omega) (by omega)
private def d9_47 : Vec := f5Fixture 11 47 9
private def t9_47 : Vec := f5Fixture 12 47 9
private def s9_47 : Vec := f5Fixture 10 47 9
private def f9_47 : Nat → Bool := streamI 47 p s8_47 d9_47 t9_47 s9_47 colsGL
private theorem c9_47_0 : rangeCheck 0 12 f9_47 = true := by decide +kernel
private theorem c9_47_1 : rangeCheck 12 12 f9_47 = true := by decide +kernel
private theorem c9_47_2 : rangeCheck 24 12 f9_47 = true := by decide +kernel
private theorem c9_47_3 : rangeCheck 36 12 f9_47 = true := by decide +kernel
private theorem c9_47_m_24 : rangeCheck 0 24 f9_47 = true := concatenate 0 12 12 c9_47_0 c9_47_1
private theorem c9_47_m_36 : rangeCheck 0 36 f9_47 = true := concatenate 0 24 12 c9_47_m_24 c9_47_2
private theorem c9_47_m_48 : rangeCheck 0 48 f9_47 = true := concatenate 0 36 12 c9_47_m_36 c9_47_3
private theorem h9_47 : StepInput 47 p s8_47 d9_47 t9_47 s9_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_47_m_48 (by omega) (by omega)
private def d10_47 : Vec := f5Fixture 11 47 10
private def t10_47 : Vec := f5Fixture 12 47 10
private def s10_47 : Vec := f5Fixture 10 47 10
private def f10_47 : Nat → Bool := streamI 47 p s9_47 d10_47 t10_47 s10_47 colsGL
private theorem c10_47_0 : rangeCheck 0 12 f10_47 = true := by decide +kernel
private theorem c10_47_1 : rangeCheck 12 12 f10_47 = true := by decide +kernel
private theorem c10_47_2 : rangeCheck 24 12 f10_47 = true := by decide +kernel
private theorem c10_47_3 : rangeCheck 36 12 f10_47 = true := by decide +kernel
private theorem c10_47_m_24 : rangeCheck 0 24 f10_47 = true := concatenate 0 12 12 c10_47_0 c10_47_1
private theorem c10_47_m_36 : rangeCheck 0 36 f10_47 = true := concatenate 0 24 12 c10_47_m_24 c10_47_2
private theorem c10_47_m_48 : rangeCheck 0 48 f10_47 = true := concatenate 0 36 12 c10_47_m_36 c10_47_3
private theorem h10_47 : StepInput 47 p s9_47 d10_47 t10_47 s10_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_47_m_48 (by omega) (by omega)
private def d11_47 : Vec := f5Fixture 11 47 11
private def t11_47 : Vec := f5Fixture 12 47 11
private def s11_47 : Vec := f5Fixture 10 47 11
private def f11_47 : Nat → Bool := streamI 47 p s10_47 d11_47 t11_47 s11_47 cols0
private theorem c11_47_0 : rangeCheck 0 12 f11_47 = true := by decide +kernel
private theorem c11_47_1 : rangeCheck 12 12 f11_47 = true := by decide +kernel
private theorem c11_47_2 : rangeCheck 24 12 f11_47 = true := by decide +kernel
private theorem c11_47_3 : rangeCheck 36 12 f11_47 = true := by decide +kernel
private theorem c11_47_m_24 : rangeCheck 0 24 f11_47 = true := concatenate 0 12 12 c11_47_0 c11_47_1
private theorem c11_47_m_36 : rangeCheck 0 36 f11_47 = true := concatenate 0 24 12 c11_47_m_24 c11_47_2
private theorem c11_47_m_48 : rangeCheck 0 48 f11_47 = true := concatenate 0 36 12 c11_47_m_36 c11_47_3
private theorem h11_47 : StepInput 47 p s10_47 d11_47 t11_47 s11_47 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_47_m_48 (by omega) (by omega)
private def sums_47 : Vec := f5Fixture 13 47 0
private theorem rr_47_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_47 sums_47) = true := by decide +kernel
private theorem rr_47_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_47 sums_47) = true := by decide +kernel
private theorem rr_47_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_47 sums_47) = true := concatenate 0 24 24 rr_47_0 rr_47_1
private theorem root_47 : rootRaw 47 p a s11_47 = 58009542783176507855813290693313045613708 := by
  rw [root_rows 47 p a s11_47 sums_47 (fun z hz => checked_range rr_47_m_48 (by omega) (by omega))]; decide +kernel
private theorem rm_47_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_47.getD z 0)) = true := by decide +kernel
private theorem rm_47_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_47.getD z 0)) = true := by decide +kernel
private theorem rm_47_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_47.getD z 0)) = true := concatenate 0 24 24 rm_47_0 rm_47_1
private theorem lo6val_47 : lower6Raw 47 p s5_47 = f5PredLo6 47 := by decide +kernel
private theorem state5_47 : f5State5 47 = matrix 47 s5_47 := by
  have ok := setup67.down (by decide : 47 ≤ 67)
  have hp : WeightsCorrect 47 (bins 16 47) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 47 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 47 s0_47 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_47_m_48 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 47 ≤ 113) _ _ p s0_47 d1_47 t1_47 s1_47 colsGL hp hkGL h1_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s1_47 d2_47 t2_47 s2_47 colsGL hp hkGL h2_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s2_47 d3_47 t3_47 s3_47 colsGL hp hkGL h3_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s3_47 d4_47 t4_47 s4_47 colsGL hp hkGL h4_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s4_47 d5_47 t5_47 s5_47 colsGL hp hkGL h5_47]
theorem lower6_47 (pick : Nat → Nat) (hpick : ∀ z ≤ 47, pick z ≤ z) :
    round (sum (47 + 1) fun z => read (bins 16 47) 47 z * read (f5State5 47) z (pick z)) ≤ f5PredLo6 47 := by
  have ok := setup67.down (by decide : 47 ≤ 67)
  rw [state5_47]
  exact (lower6_bound p s5_47 ok.weights (fun z hz => checked_range rm_47_m_48 (by omega) (by omega)) pick hpick).trans_eq lo6val_47
theorem replay_47 : f5Inside 47 = f5Predicted 47 := by
  have ok := setup67.down (by decide : 47 ≤ 67)
  have hp : WeightsCorrect 47 (bins 16 47) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 47 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 47 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 47 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_47]
  rw [mat_step (by decide : 47 ≤ 113) _ _ p s5_47 d6_47 t6_47 s6_47 colsG hp hkG h6_47]; simp only [iterate]
  rw [mat_step (by decide : 47 ≤ 113) _ _ p s6_47 d7_47 t7_47 s7_47 colsGL hp hkGL h7_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s7_47 d8_47 t8_47 s8_47 colsGL hp hkGL h8_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s8_47 d9_47 t9_47 s9_47 colsGL hp hkGL h9_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s9_47 d10_47 t10_47 s10_47 colsGL hp hkGL h10_47,
      mat_step (by decide : 47 ≤ 113) _ _ p s10_47 d11_47 t11_47 s11_47 cols0 hp hk0 h11_47]
  exact ((root_correct p a s11_47 ok.weights ok.initial).trans root_47).trans (by decide +kernel)
private def u0_47 : Vec := f5Fixture 14 47 0
private theorem ust_47_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_47.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_47_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_47.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_47_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_47.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_47_0 ust_47_1
private def ud1_47 : Vec := f5Fixture 15 47 1
private def ut1_47 : Vec := f5Fixture 16 47 1
private def u1_47 : Vec := f5Fixture 14 47 1
private def uf1_47 : Nat → Bool := streamI 47 p u0_47 ud1_47 ut1_47 u1_47 colsGL
private theorem uc1_47_0 : rangeCheck 0 12 uf1_47 = true := by decide +kernel
private theorem uc1_47_1 : rangeCheck 12 12 uf1_47 = true := by decide +kernel
private theorem uc1_47_2 : rangeCheck 24 12 uf1_47 = true := by decide +kernel
private theorem uc1_47_3 : rangeCheck 36 12 uf1_47 = true := by decide +kernel
private theorem uc1_47_m_24 : rangeCheck 0 24 uf1_47 = true := concatenate 0 12 12 uc1_47_0 uc1_47_1
private theorem uc1_47_m_36 : rangeCheck 0 36 uf1_47 = true := concatenate 0 24 12 uc1_47_m_24 uc1_47_2
private theorem uc1_47_m_48 : rangeCheck 0 48 uf1_47 = true := concatenate 0 36 12 uc1_47_m_36 uc1_47_3
private theorem uh1_47 : StepInput 47 p u0_47 ud1_47 ut1_47 u1_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_47_m_48 (by omega) (by omega)
private def ud2_47 : Vec := f5Fixture 15 47 2
private def ut2_47 : Vec := f5Fixture 16 47 2
private def u2_47 : Vec := f5Fixture 14 47 2
private def uf2_47 : Nat → Bool := streamI 47 p u1_47 ud2_47 ut2_47 u2_47 colsGL
private theorem uc2_47_0 : rangeCheck 0 12 uf2_47 = true := by decide +kernel
private theorem uc2_47_1 : rangeCheck 12 12 uf2_47 = true := by decide +kernel
private theorem uc2_47_2 : rangeCheck 24 12 uf2_47 = true := by decide +kernel
private theorem uc2_47_3 : rangeCheck 36 12 uf2_47 = true := by decide +kernel
private theorem uc2_47_m_24 : rangeCheck 0 24 uf2_47 = true := concatenate 0 12 12 uc2_47_0 uc2_47_1
private theorem uc2_47_m_36 : rangeCheck 0 36 uf2_47 = true := concatenate 0 24 12 uc2_47_m_24 uc2_47_2
private theorem uc2_47_m_48 : rangeCheck 0 48 uf2_47 = true := concatenate 0 36 12 uc2_47_m_36 uc2_47_3
private theorem uh2_47 : StepInput 47 p u1_47 ud2_47 ut2_47 u2_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_47_m_48 (by omega) (by omega)
private def ud3_47 : Vec := f5Fixture 15 47 3
private def ut3_47 : Vec := f5Fixture 16 47 3
private def u3_47 : Vec := f5Fixture 14 47 3
private def uf3_47 : Nat → Bool := streamI 47 p u2_47 ud3_47 ut3_47 u3_47 colsGL
private theorem uc3_47_0 : rangeCheck 0 12 uf3_47 = true := by decide +kernel
private theorem uc3_47_1 : rangeCheck 12 12 uf3_47 = true := by decide +kernel
private theorem uc3_47_2 : rangeCheck 24 12 uf3_47 = true := by decide +kernel
private theorem uc3_47_3 : rangeCheck 36 12 uf3_47 = true := by decide +kernel
private theorem uc3_47_m_24 : rangeCheck 0 24 uf3_47 = true := concatenate 0 12 12 uc3_47_0 uc3_47_1
private theorem uc3_47_m_36 : rangeCheck 0 36 uf3_47 = true := concatenate 0 24 12 uc3_47_m_24 uc3_47_2
private theorem uc3_47_m_48 : rangeCheck 0 48 uf3_47 = true := concatenate 0 36 12 uc3_47_m_36 uc3_47_3
private theorem uh3_47 : StepInput 47 p u2_47 ud3_47 ut3_47 u3_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_47_m_48 (by omega) (by omega)
private def ud4_47 : Vec := f5Fixture 15 47 4
private def ut4_47 : Vec := f5Fixture 16 47 4
private def u4_47 : Vec := f5Fixture 14 47 4
private def uf4_47 : Nat → Bool := streamI 47 p u3_47 ud4_47 ut4_47 u4_47 colsGL
private theorem uc4_47_0 : rangeCheck 0 12 uf4_47 = true := by decide +kernel
private theorem uc4_47_1 : rangeCheck 12 12 uf4_47 = true := by decide +kernel
private theorem uc4_47_2 : rangeCheck 24 12 uf4_47 = true := by decide +kernel
private theorem uc4_47_3 : rangeCheck 36 12 uf4_47 = true := by decide +kernel
private theorem uc4_47_m_24 : rangeCheck 0 24 uf4_47 = true := concatenate 0 12 12 uc4_47_0 uc4_47_1
private theorem uc4_47_m_36 : rangeCheck 0 36 uf4_47 = true := concatenate 0 24 12 uc4_47_m_24 uc4_47_2
private theorem uc4_47_m_48 : rangeCheck 0 48 uf4_47 = true := concatenate 0 36 12 uc4_47_m_36 uc4_47_3
private theorem uh4_47 : StepInput 47 p u3_47 ud4_47 ut4_47 u4_47 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_47_m_48 (by omega) (by omega)
private def ud5_47 : Vec := f5Fixture 15 47 5
private def ut5_47 : Vec := f5Fixture 16 47 5
private def u5_47 : Vec := f5Fixture 14 47 5
private def uf5_47 : Nat → Bool := streamI 47 p u4_47 ud5_47 ut5_47 u5_47 cols0
private theorem uc5_47_0 : rangeCheck 0 12 uf5_47 = true := by decide +kernel
private theorem uc5_47_1 : rangeCheck 12 12 uf5_47 = true := by decide +kernel
private theorem uc5_47_2 : rangeCheck 24 12 uf5_47 = true := by decide +kernel
private theorem uc5_47_3 : rangeCheck 36 12 uf5_47 = true := by decide +kernel
private theorem uc5_47_m_24 : rangeCheck 0 24 uf5_47 = true := concatenate 0 12 12 uc5_47_0 uc5_47_1
private theorem uc5_47_m_36 : rangeCheck 0 36 uf5_47 = true := concatenate 0 24 12 uc5_47_m_24 uc5_47_2
private theorem uc5_47_m_48 : rangeCheck 0 48 uf5_47 = true := concatenate 0 36 12 uc5_47_m_36 uc5_47_3
private theorem uh5_47 : StepInput 47 p u4_47 ud5_47 ut5_47 u5_47 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_47_m_48 (by omega) (by omega)
private def usums_47 : Vec := f5Fixture 17 47 0
private theorem urr_47_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_47 usums_47) = true := by decide +kernel
private theorem urr_47_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_47 usums_47) = true := by decide +kernel
private theorem urr_47_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_47 usums_47) = true := concatenate 0 24 24 urr_47_0 urr_47_1
private theorem uroot_47 : rootRaw 47 p a u5_47 = 1017386651171585425991672362009096177464777744686513434 := by
  rw [root_rows 47 p a u5_47 usums_47 (fun z hz => checked_range urr_47_m_48 (by omega) (by omega))]; decide +kernel
theorem upper6_47 : f5InUpper6 47 = f5PredUp6 47 := by
  have ok := setup67.down (by decide : 47 ≤ 67)
  have hp : WeightsCorrect 47 (bins 16 47) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 47 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 47 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 47 u0_47 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_47_m_48 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 47 ≤ 113) _ _ p u0_47 ud1_47 ut1_47 u1_47 colsGL hp hkGL uh1_47,
      mat_step (by decide : 47 ≤ 113) _ _ p u1_47 ud2_47 ut2_47 u2_47 colsGL hp hkGL uh2_47,
      mat_step (by decide : 47 ≤ 113) _ _ p u2_47 ud3_47 ut3_47 u3_47 colsGL hp hkGL uh3_47,
      mat_step (by decide : 47 ≤ 113) _ _ p u3_47 ud4_47 ut4_47 u4_47 colsGL hp hkGL uh4_47,
      mat_step (by decide : 47 ≤ 113) _ _ p u4_47 ud5_47 ut5_47 u5_47 cols0 hp hk0 uh5_47]
  exact ((root_correct p a u5_47 ok.weights ok.initial).trans uroot_47).trans (by decide +kernel)
end Q47

section Q48
private def s0_48 : Vec := f5Fixture 10 48 0
private theorem st_48_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_48.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_48_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_48.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_48_2 : rangeCheck 48 1 (fun z => fastStartOK z (s0_48.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_48_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_48.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_48_0 st_48_1
private theorem st_48_m_49 : rangeCheck 0 49 (fun z => fastStartOK z (s0_48.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 1 st_48_m_48 st_48_2
private def d1_48 : Vec := f5Fixture 11 48 1
private def t1_48 : Vec := f5Fixture 12 48 1
private def s1_48 : Vec := f5Fixture 10 48 1
private def f1_48 : Nat → Bool := streamI 48 p s0_48 d1_48 t1_48 s1_48 colsGL
private theorem c1_48_0 : rangeCheck 0 12 f1_48 = true := by decide +kernel
private theorem c1_48_1 : rangeCheck 12 12 f1_48 = true := by decide +kernel
private theorem c1_48_2 : rangeCheck 24 12 f1_48 = true := by decide +kernel
private theorem c1_48_3 : rangeCheck 36 12 f1_48 = true := by decide +kernel
private theorem c1_48_4 : rangeCheck 48 1 f1_48 = true := by decide +kernel
private theorem c1_48_m_24 : rangeCheck 0 24 f1_48 = true := concatenate 0 12 12 c1_48_0 c1_48_1
private theorem c1_48_m_36 : rangeCheck 0 36 f1_48 = true := concatenate 0 24 12 c1_48_m_24 c1_48_2
private theorem c1_48_m_48 : rangeCheck 0 48 f1_48 = true := concatenate 0 36 12 c1_48_m_36 c1_48_3
private theorem c1_48_m_49 : rangeCheck 0 49 f1_48 = true := concatenate 0 48 1 c1_48_m_48 c1_48_4
private theorem h1_48 : StepInput 48 p s0_48 d1_48 t1_48 s1_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_48_m_49 (by omega) (by omega)
private def d2_48 : Vec := f5Fixture 11 48 2
private def t2_48 : Vec := f5Fixture 12 48 2
private def s2_48 : Vec := f5Fixture 10 48 2
private def f2_48 : Nat → Bool := streamI 48 p s1_48 d2_48 t2_48 s2_48 colsGL
private theorem c2_48_0 : rangeCheck 0 12 f2_48 = true := by decide +kernel
private theorem c2_48_1 : rangeCheck 12 12 f2_48 = true := by decide +kernel
private theorem c2_48_2 : rangeCheck 24 12 f2_48 = true := by decide +kernel
private theorem c2_48_3 : rangeCheck 36 12 f2_48 = true := by decide +kernel
private theorem c2_48_4 : rangeCheck 48 1 f2_48 = true := by decide +kernel
private theorem c2_48_m_24 : rangeCheck 0 24 f2_48 = true := concatenate 0 12 12 c2_48_0 c2_48_1
private theorem c2_48_m_36 : rangeCheck 0 36 f2_48 = true := concatenate 0 24 12 c2_48_m_24 c2_48_2
private theorem c2_48_m_48 : rangeCheck 0 48 f2_48 = true := concatenate 0 36 12 c2_48_m_36 c2_48_3
private theorem c2_48_m_49 : rangeCheck 0 49 f2_48 = true := concatenate 0 48 1 c2_48_m_48 c2_48_4
private theorem h2_48 : StepInput 48 p s1_48 d2_48 t2_48 s2_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_48_m_49 (by omega) (by omega)
private def d3_48 : Vec := f5Fixture 11 48 3
private def t3_48 : Vec := f5Fixture 12 48 3
private def s3_48 : Vec := f5Fixture 10 48 3
private def f3_48 : Nat → Bool := streamI 48 p s2_48 d3_48 t3_48 s3_48 colsGL
private theorem c3_48_0 : rangeCheck 0 12 f3_48 = true := by decide +kernel
private theorem c3_48_1 : rangeCheck 12 12 f3_48 = true := by decide +kernel
private theorem c3_48_2 : rangeCheck 24 12 f3_48 = true := by decide +kernel
private theorem c3_48_3 : rangeCheck 36 12 f3_48 = true := by decide +kernel
private theorem c3_48_4 : rangeCheck 48 1 f3_48 = true := by decide +kernel
private theorem c3_48_m_24 : rangeCheck 0 24 f3_48 = true := concatenate 0 12 12 c3_48_0 c3_48_1
private theorem c3_48_m_36 : rangeCheck 0 36 f3_48 = true := concatenate 0 24 12 c3_48_m_24 c3_48_2
private theorem c3_48_m_48 : rangeCheck 0 48 f3_48 = true := concatenate 0 36 12 c3_48_m_36 c3_48_3
private theorem c3_48_m_49 : rangeCheck 0 49 f3_48 = true := concatenate 0 48 1 c3_48_m_48 c3_48_4
private theorem h3_48 : StepInput 48 p s2_48 d3_48 t3_48 s3_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_48_m_49 (by omega) (by omega)
private def d4_48 : Vec := f5Fixture 11 48 4
private def t4_48 : Vec := f5Fixture 12 48 4
private def s4_48 : Vec := f5Fixture 10 48 4
private def f4_48 : Nat → Bool := streamI 48 p s3_48 d4_48 t4_48 s4_48 colsGL
private theorem c4_48_0 : rangeCheck 0 12 f4_48 = true := by decide +kernel
private theorem c4_48_1 : rangeCheck 12 12 f4_48 = true := by decide +kernel
private theorem c4_48_2 : rangeCheck 24 12 f4_48 = true := by decide +kernel
private theorem c4_48_3 : rangeCheck 36 12 f4_48 = true := by decide +kernel
private theorem c4_48_4 : rangeCheck 48 1 f4_48 = true := by decide +kernel
private theorem c4_48_m_24 : rangeCheck 0 24 f4_48 = true := concatenate 0 12 12 c4_48_0 c4_48_1
private theorem c4_48_m_36 : rangeCheck 0 36 f4_48 = true := concatenate 0 24 12 c4_48_m_24 c4_48_2
private theorem c4_48_m_48 : rangeCheck 0 48 f4_48 = true := concatenate 0 36 12 c4_48_m_36 c4_48_3
private theorem c4_48_m_49 : rangeCheck 0 49 f4_48 = true := concatenate 0 48 1 c4_48_m_48 c4_48_4
private theorem h4_48 : StepInput 48 p s3_48 d4_48 t4_48 s4_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_48_m_49 (by omega) (by omega)
private def d5_48 : Vec := f5Fixture 11 48 5
private def t5_48 : Vec := f5Fixture 12 48 5
private def s5_48 : Vec := f5Fixture 10 48 5
private def f5_48 : Nat → Bool := streamI 48 p s4_48 d5_48 t5_48 s5_48 colsGL
private theorem c5_48_0 : rangeCheck 0 12 f5_48 = true := by decide +kernel
private theorem c5_48_1 : rangeCheck 12 12 f5_48 = true := by decide +kernel
private theorem c5_48_2 : rangeCheck 24 12 f5_48 = true := by decide +kernel
private theorem c5_48_3 : rangeCheck 36 12 f5_48 = true := by decide +kernel
private theorem c5_48_4 : rangeCheck 48 1 f5_48 = true := by decide +kernel
private theorem c5_48_m_24 : rangeCheck 0 24 f5_48 = true := concatenate 0 12 12 c5_48_0 c5_48_1
private theorem c5_48_m_36 : rangeCheck 0 36 f5_48 = true := concatenate 0 24 12 c5_48_m_24 c5_48_2
private theorem c5_48_m_48 : rangeCheck 0 48 f5_48 = true := concatenate 0 36 12 c5_48_m_36 c5_48_3
private theorem c5_48_m_49 : rangeCheck 0 49 f5_48 = true := concatenate 0 48 1 c5_48_m_48 c5_48_4
private theorem h5_48 : StepInput 48 p s4_48 d5_48 t5_48 s5_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_48_m_49 (by omega) (by omega)
private def d6_48 : Vec := f5Fixture 11 48 6
private def t6_48 : Vec := f5Fixture 12 48 6
private def s6_48 : Vec := f5Fixture 10 48 6
private def f6_48 : Nat → Bool := streamI 48 p s5_48 d6_48 t6_48 s6_48 colsG
private theorem c6_48_0 : rangeCheck 0 12 f6_48 = true := by decide +kernel
private theorem c6_48_1 : rangeCheck 12 12 f6_48 = true := by decide +kernel
private theorem c6_48_2 : rangeCheck 24 12 f6_48 = true := by decide +kernel
private theorem c6_48_3 : rangeCheck 36 12 f6_48 = true := by decide +kernel
private theorem c6_48_4 : rangeCheck 48 1 f6_48 = true := by decide +kernel
private theorem c6_48_m_24 : rangeCheck 0 24 f6_48 = true := concatenate 0 12 12 c6_48_0 c6_48_1
private theorem c6_48_m_36 : rangeCheck 0 36 f6_48 = true := concatenate 0 24 12 c6_48_m_24 c6_48_2
private theorem c6_48_m_48 : rangeCheck 0 48 f6_48 = true := concatenate 0 36 12 c6_48_m_36 c6_48_3
private theorem c6_48_m_49 : rangeCheck 0 49 f6_48 = true := concatenate 0 48 1 c6_48_m_48 c6_48_4
private theorem h6_48 : StepInput 48 p s5_48 d6_48 t6_48 s6_48 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_48_m_49 (by omega) (by omega)
private def d7_48 : Vec := f5Fixture 11 48 7
private def t7_48 : Vec := f5Fixture 12 48 7
private def s7_48 : Vec := f5Fixture 10 48 7
private def f7_48 : Nat → Bool := streamI 48 p s6_48 d7_48 t7_48 s7_48 colsGL
private theorem c7_48_0 : rangeCheck 0 12 f7_48 = true := by decide +kernel
private theorem c7_48_1 : rangeCheck 12 12 f7_48 = true := by decide +kernel
private theorem c7_48_2 : rangeCheck 24 12 f7_48 = true := by decide +kernel
private theorem c7_48_3 : rangeCheck 36 12 f7_48 = true := by decide +kernel
private theorem c7_48_4 : rangeCheck 48 1 f7_48 = true := by decide +kernel
private theorem c7_48_m_24 : rangeCheck 0 24 f7_48 = true := concatenate 0 12 12 c7_48_0 c7_48_1
private theorem c7_48_m_36 : rangeCheck 0 36 f7_48 = true := concatenate 0 24 12 c7_48_m_24 c7_48_2
private theorem c7_48_m_48 : rangeCheck 0 48 f7_48 = true := concatenate 0 36 12 c7_48_m_36 c7_48_3
private theorem c7_48_m_49 : rangeCheck 0 49 f7_48 = true := concatenate 0 48 1 c7_48_m_48 c7_48_4
private theorem h7_48 : StepInput 48 p s6_48 d7_48 t7_48 s7_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_48_m_49 (by omega) (by omega)
private def d8_48 : Vec := f5Fixture 11 48 8
private def t8_48 : Vec := f5Fixture 12 48 8
private def s8_48 : Vec := f5Fixture 10 48 8
private def f8_48 : Nat → Bool := streamI 48 p s7_48 d8_48 t8_48 s8_48 colsGL
private theorem c8_48_0 : rangeCheck 0 12 f8_48 = true := by decide +kernel
private theorem c8_48_1 : rangeCheck 12 12 f8_48 = true := by decide +kernel
private theorem c8_48_2 : rangeCheck 24 12 f8_48 = true := by decide +kernel
private theorem c8_48_3 : rangeCheck 36 12 f8_48 = true := by decide +kernel
private theorem c8_48_4 : rangeCheck 48 1 f8_48 = true := by decide +kernel
private theorem c8_48_m_24 : rangeCheck 0 24 f8_48 = true := concatenate 0 12 12 c8_48_0 c8_48_1
private theorem c8_48_m_36 : rangeCheck 0 36 f8_48 = true := concatenate 0 24 12 c8_48_m_24 c8_48_2
private theorem c8_48_m_48 : rangeCheck 0 48 f8_48 = true := concatenate 0 36 12 c8_48_m_36 c8_48_3
private theorem c8_48_m_49 : rangeCheck 0 49 f8_48 = true := concatenate 0 48 1 c8_48_m_48 c8_48_4
private theorem h8_48 : StepInput 48 p s7_48 d8_48 t8_48 s8_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_48_m_49 (by omega) (by omega)
private def d9_48 : Vec := f5Fixture 11 48 9
private def t9_48 : Vec := f5Fixture 12 48 9
private def s9_48 : Vec := f5Fixture 10 48 9
private def f9_48 : Nat → Bool := streamI 48 p s8_48 d9_48 t9_48 s9_48 colsGL
private theorem c9_48_0 : rangeCheck 0 12 f9_48 = true := by decide +kernel
private theorem c9_48_1 : rangeCheck 12 12 f9_48 = true := by decide +kernel
private theorem c9_48_2 : rangeCheck 24 12 f9_48 = true := by decide +kernel
private theorem c9_48_3 : rangeCheck 36 12 f9_48 = true := by decide +kernel
private theorem c9_48_4 : rangeCheck 48 1 f9_48 = true := by decide +kernel
private theorem c9_48_m_24 : rangeCheck 0 24 f9_48 = true := concatenate 0 12 12 c9_48_0 c9_48_1
private theorem c9_48_m_36 : rangeCheck 0 36 f9_48 = true := concatenate 0 24 12 c9_48_m_24 c9_48_2
private theorem c9_48_m_48 : rangeCheck 0 48 f9_48 = true := concatenate 0 36 12 c9_48_m_36 c9_48_3
private theorem c9_48_m_49 : rangeCheck 0 49 f9_48 = true := concatenate 0 48 1 c9_48_m_48 c9_48_4
private theorem h9_48 : StepInput 48 p s8_48 d9_48 t9_48 s9_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_48_m_49 (by omega) (by omega)
private def d10_48 : Vec := f5Fixture 11 48 10
private def t10_48 : Vec := f5Fixture 12 48 10
private def s10_48 : Vec := f5Fixture 10 48 10
private def f10_48 : Nat → Bool := streamI 48 p s9_48 d10_48 t10_48 s10_48 colsGL
private theorem c10_48_0 : rangeCheck 0 12 f10_48 = true := by decide +kernel
private theorem c10_48_1 : rangeCheck 12 12 f10_48 = true := by decide +kernel
private theorem c10_48_2 : rangeCheck 24 12 f10_48 = true := by decide +kernel
private theorem c10_48_3 : rangeCheck 36 12 f10_48 = true := by decide +kernel
private theorem c10_48_4 : rangeCheck 48 1 f10_48 = true := by decide +kernel
private theorem c10_48_m_24 : rangeCheck 0 24 f10_48 = true := concatenate 0 12 12 c10_48_0 c10_48_1
private theorem c10_48_m_36 : rangeCheck 0 36 f10_48 = true := concatenate 0 24 12 c10_48_m_24 c10_48_2
private theorem c10_48_m_48 : rangeCheck 0 48 f10_48 = true := concatenate 0 36 12 c10_48_m_36 c10_48_3
private theorem c10_48_m_49 : rangeCheck 0 49 f10_48 = true := concatenate 0 48 1 c10_48_m_48 c10_48_4
private theorem h10_48 : StepInput 48 p s9_48 d10_48 t10_48 s10_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_48_m_49 (by omega) (by omega)
private def d11_48 : Vec := f5Fixture 11 48 11
private def t11_48 : Vec := f5Fixture 12 48 11
private def s11_48 : Vec := f5Fixture 10 48 11
private def f11_48 : Nat → Bool := streamI 48 p s10_48 d11_48 t11_48 s11_48 cols0
private theorem c11_48_0 : rangeCheck 0 12 f11_48 = true := by decide +kernel
private theorem c11_48_1 : rangeCheck 12 12 f11_48 = true := by decide +kernel
private theorem c11_48_2 : rangeCheck 24 12 f11_48 = true := by decide +kernel
private theorem c11_48_3 : rangeCheck 36 12 f11_48 = true := by decide +kernel
private theorem c11_48_4 : rangeCheck 48 1 f11_48 = true := by decide +kernel
private theorem c11_48_m_24 : rangeCheck 0 24 f11_48 = true := concatenate 0 12 12 c11_48_0 c11_48_1
private theorem c11_48_m_36 : rangeCheck 0 36 f11_48 = true := concatenate 0 24 12 c11_48_m_24 c11_48_2
private theorem c11_48_m_48 : rangeCheck 0 48 f11_48 = true := concatenate 0 36 12 c11_48_m_36 c11_48_3
private theorem c11_48_m_49 : rangeCheck 0 49 f11_48 = true := concatenate 0 48 1 c11_48_m_48 c11_48_4
private theorem h11_48 : StepInput 48 p s10_48 d11_48 t11_48 s11_48 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_48_m_49 (by omega) (by omega)
private def sums_48 : Vec := f5Fixture 13 48 0
private theorem rr_48_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_48 sums_48) = true := by decide +kernel
private theorem rr_48_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_48 sums_48) = true := by decide +kernel
private theorem rr_48_2 : rangeCheck 48 1 (fun z => rootRowOK z a s11_48 sums_48) = true := by decide +kernel
private theorem rr_48_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_48 sums_48) = true := concatenate 0 24 24 rr_48_0 rr_48_1
private theorem rr_48_m_49 : rangeCheck 0 49 (fun z => rootRowOK z a s11_48 sums_48) = true := concatenate 0 48 1 rr_48_m_48 rr_48_2
private theorem root_48 : rootRaw 48 p a s11_48 = 80293995323864140350578343697971333784418 := by
  rw [root_rows 48 p a s11_48 sums_48 (fun z hz => checked_range rr_48_m_49 (by omega) (by omega))]; decide +kernel
private theorem rm_48_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_48.getD z 0)) = true := by decide +kernel
private theorem rm_48_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_48.getD z 0)) = true := by decide +kernel
private theorem rm_48_2 : rangeCheck 48 1 (fun z => rowMaxOK z (s5_48.getD z 0)) = true := by decide +kernel
private theorem rm_48_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_48.getD z 0)) = true := concatenate 0 24 24 rm_48_0 rm_48_1
private theorem rm_48_m_49 : rangeCheck 0 49 (fun z => rowMaxOK z (s5_48.getD z 0)) = true := concatenate 0 48 1 rm_48_m_48 rm_48_2
private theorem lo6val_48 : lower6Raw 48 p s5_48 = f5PredLo6 48 := by decide +kernel
private theorem state5_48 : f5State5 48 = matrix 48 s5_48 := by
  have ok := setup67.down (by decide : 48 ≤ 67)
  have hp : WeightsCorrect 48 (bins 16 48) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 48 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 48 s0_48 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_48_m_49 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 48 ≤ 113) _ _ p s0_48 d1_48 t1_48 s1_48 colsGL hp hkGL h1_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s1_48 d2_48 t2_48 s2_48 colsGL hp hkGL h2_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s2_48 d3_48 t3_48 s3_48 colsGL hp hkGL h3_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s3_48 d4_48 t4_48 s4_48 colsGL hp hkGL h4_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s4_48 d5_48 t5_48 s5_48 colsGL hp hkGL h5_48]
theorem lower6_48 (pick : Nat → Nat) (hpick : ∀ z ≤ 48, pick z ≤ z) :
    round (sum (48 + 1) fun z => read (bins 16 48) 48 z * read (f5State5 48) z (pick z)) ≤ f5PredLo6 48 := by
  have ok := setup67.down (by decide : 48 ≤ 67)
  rw [state5_48]
  exact (lower6_bound p s5_48 ok.weights (fun z hz => checked_range rm_48_m_49 (by omega) (by omega)) pick hpick).trans_eq lo6val_48
theorem replay_48 : f5Inside 48 = f5Predicted 48 := by
  have ok := setup67.down (by decide : 48 ≤ 67)
  have hp : WeightsCorrect 48 (bins 16 48) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 48 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 48 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 48 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_48]
  rw [mat_step (by decide : 48 ≤ 113) _ _ p s5_48 d6_48 t6_48 s6_48 colsG hp hkG h6_48]; simp only [iterate]
  rw [mat_step (by decide : 48 ≤ 113) _ _ p s6_48 d7_48 t7_48 s7_48 colsGL hp hkGL h7_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s7_48 d8_48 t8_48 s8_48 colsGL hp hkGL h8_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s8_48 d9_48 t9_48 s9_48 colsGL hp hkGL h9_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s9_48 d10_48 t10_48 s10_48 colsGL hp hkGL h10_48,
      mat_step (by decide : 48 ≤ 113) _ _ p s10_48 d11_48 t11_48 s11_48 cols0 hp hk0 h11_48]
  exact ((root_correct p a s11_48 ok.weights ok.initial).trans root_48).trans (by decide +kernel)
private def u0_48 : Vec := f5Fixture 14 48 0
private theorem ust_48_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_48.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_48_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_48.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_48_2 : rangeCheck 48 1 (fun z => fastStartOK z (u0_48.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_48_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_48.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_48_0 ust_48_1
private theorem ust_48_m_49 : rangeCheck 0 49 (fun z => fastStartOK z (u0_48.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 1 ust_48_m_48 ust_48_2
private def ud1_48 : Vec := f5Fixture 15 48 1
private def ut1_48 : Vec := f5Fixture 16 48 1
private def u1_48 : Vec := f5Fixture 14 48 1
private def uf1_48 : Nat → Bool := streamI 48 p u0_48 ud1_48 ut1_48 u1_48 colsGL
private theorem uc1_48_0 : rangeCheck 0 12 uf1_48 = true := by decide +kernel
private theorem uc1_48_1 : rangeCheck 12 12 uf1_48 = true := by decide +kernel
private theorem uc1_48_2 : rangeCheck 24 12 uf1_48 = true := by decide +kernel
private theorem uc1_48_3 : rangeCheck 36 12 uf1_48 = true := by decide +kernel
private theorem uc1_48_4 : rangeCheck 48 1 uf1_48 = true := by decide +kernel
private theorem uc1_48_m_24 : rangeCheck 0 24 uf1_48 = true := concatenate 0 12 12 uc1_48_0 uc1_48_1
private theorem uc1_48_m_36 : rangeCheck 0 36 uf1_48 = true := concatenate 0 24 12 uc1_48_m_24 uc1_48_2
private theorem uc1_48_m_48 : rangeCheck 0 48 uf1_48 = true := concatenate 0 36 12 uc1_48_m_36 uc1_48_3
private theorem uc1_48_m_49 : rangeCheck 0 49 uf1_48 = true := concatenate 0 48 1 uc1_48_m_48 uc1_48_4
private theorem uh1_48 : StepInput 48 p u0_48 ud1_48 ut1_48 u1_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_48_m_49 (by omega) (by omega)
private def ud2_48 : Vec := f5Fixture 15 48 2
private def ut2_48 : Vec := f5Fixture 16 48 2
private def u2_48 : Vec := f5Fixture 14 48 2
private def uf2_48 : Nat → Bool := streamI 48 p u1_48 ud2_48 ut2_48 u2_48 colsGL
private theorem uc2_48_0 : rangeCheck 0 12 uf2_48 = true := by decide +kernel
private theorem uc2_48_1 : rangeCheck 12 12 uf2_48 = true := by decide +kernel
private theorem uc2_48_2 : rangeCheck 24 12 uf2_48 = true := by decide +kernel
private theorem uc2_48_3 : rangeCheck 36 12 uf2_48 = true := by decide +kernel
private theorem uc2_48_4 : rangeCheck 48 1 uf2_48 = true := by decide +kernel
private theorem uc2_48_m_24 : rangeCheck 0 24 uf2_48 = true := concatenate 0 12 12 uc2_48_0 uc2_48_1
private theorem uc2_48_m_36 : rangeCheck 0 36 uf2_48 = true := concatenate 0 24 12 uc2_48_m_24 uc2_48_2
private theorem uc2_48_m_48 : rangeCheck 0 48 uf2_48 = true := concatenate 0 36 12 uc2_48_m_36 uc2_48_3
private theorem uc2_48_m_49 : rangeCheck 0 49 uf2_48 = true := concatenate 0 48 1 uc2_48_m_48 uc2_48_4
private theorem uh2_48 : StepInput 48 p u1_48 ud2_48 ut2_48 u2_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_48_m_49 (by omega) (by omega)
private def ud3_48 : Vec := f5Fixture 15 48 3
private def ut3_48 : Vec := f5Fixture 16 48 3
private def u3_48 : Vec := f5Fixture 14 48 3
private def uf3_48 : Nat → Bool := streamI 48 p u2_48 ud3_48 ut3_48 u3_48 colsGL
private theorem uc3_48_0 : rangeCheck 0 12 uf3_48 = true := by decide +kernel
private theorem uc3_48_1 : rangeCheck 12 12 uf3_48 = true := by decide +kernel
private theorem uc3_48_2 : rangeCheck 24 12 uf3_48 = true := by decide +kernel
private theorem uc3_48_3 : rangeCheck 36 12 uf3_48 = true := by decide +kernel
private theorem uc3_48_4 : rangeCheck 48 1 uf3_48 = true := by decide +kernel
private theorem uc3_48_m_24 : rangeCheck 0 24 uf3_48 = true := concatenate 0 12 12 uc3_48_0 uc3_48_1
private theorem uc3_48_m_36 : rangeCheck 0 36 uf3_48 = true := concatenate 0 24 12 uc3_48_m_24 uc3_48_2
private theorem uc3_48_m_48 : rangeCheck 0 48 uf3_48 = true := concatenate 0 36 12 uc3_48_m_36 uc3_48_3
private theorem uc3_48_m_49 : rangeCheck 0 49 uf3_48 = true := concatenate 0 48 1 uc3_48_m_48 uc3_48_4
private theorem uh3_48 : StepInput 48 p u2_48 ud3_48 ut3_48 u3_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_48_m_49 (by omega) (by omega)
private def ud4_48 : Vec := f5Fixture 15 48 4
private def ut4_48 : Vec := f5Fixture 16 48 4
private def u4_48 : Vec := f5Fixture 14 48 4
private def uf4_48 : Nat → Bool := streamI 48 p u3_48 ud4_48 ut4_48 u4_48 colsGL
private theorem uc4_48_0 : rangeCheck 0 12 uf4_48 = true := by decide +kernel
private theorem uc4_48_1 : rangeCheck 12 12 uf4_48 = true := by decide +kernel
private theorem uc4_48_2 : rangeCheck 24 12 uf4_48 = true := by decide +kernel
private theorem uc4_48_3 : rangeCheck 36 12 uf4_48 = true := by decide +kernel
private theorem uc4_48_4 : rangeCheck 48 1 uf4_48 = true := by decide +kernel
private theorem uc4_48_m_24 : rangeCheck 0 24 uf4_48 = true := concatenate 0 12 12 uc4_48_0 uc4_48_1
private theorem uc4_48_m_36 : rangeCheck 0 36 uf4_48 = true := concatenate 0 24 12 uc4_48_m_24 uc4_48_2
private theorem uc4_48_m_48 : rangeCheck 0 48 uf4_48 = true := concatenate 0 36 12 uc4_48_m_36 uc4_48_3
private theorem uc4_48_m_49 : rangeCheck 0 49 uf4_48 = true := concatenate 0 48 1 uc4_48_m_48 uc4_48_4
private theorem uh4_48 : StepInput 48 p u3_48 ud4_48 ut4_48 u4_48 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_48_m_49 (by omega) (by omega)
private def ud5_48 : Vec := f5Fixture 15 48 5
private def ut5_48 : Vec := f5Fixture 16 48 5
private def u5_48 : Vec := f5Fixture 14 48 5
private def uf5_48 : Nat → Bool := streamI 48 p u4_48 ud5_48 ut5_48 u5_48 cols0
private theorem uc5_48_0 : rangeCheck 0 12 uf5_48 = true := by decide +kernel
private theorem uc5_48_1 : rangeCheck 12 12 uf5_48 = true := by decide +kernel
private theorem uc5_48_2 : rangeCheck 24 12 uf5_48 = true := by decide +kernel
private theorem uc5_48_3 : rangeCheck 36 12 uf5_48 = true := by decide +kernel
private theorem uc5_48_4 : rangeCheck 48 1 uf5_48 = true := by decide +kernel
private theorem uc5_48_m_24 : rangeCheck 0 24 uf5_48 = true := concatenate 0 12 12 uc5_48_0 uc5_48_1
private theorem uc5_48_m_36 : rangeCheck 0 36 uf5_48 = true := concatenate 0 24 12 uc5_48_m_24 uc5_48_2
private theorem uc5_48_m_48 : rangeCheck 0 48 uf5_48 = true := concatenate 0 36 12 uc5_48_m_36 uc5_48_3
private theorem uc5_48_m_49 : rangeCheck 0 49 uf5_48 = true := concatenate 0 48 1 uc5_48_m_48 uc5_48_4
private theorem uh5_48 : StepInput 48 p u4_48 ud5_48 ut5_48 u5_48 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_48_m_49 (by omega) (by omega)
private def usums_48 : Vec := f5Fixture 17 48 0
private theorem urr_48_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_48 usums_48) = true := by decide +kernel
private theorem urr_48_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_48 usums_48) = true := by decide +kernel
private theorem urr_48_2 : rangeCheck 48 1 (fun z => rootRowOK z a u5_48 usums_48) = true := by decide +kernel
private theorem urr_48_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_48 usums_48) = true := concatenate 0 24 24 urr_48_0 urr_48_1
private theorem urr_48_m_49 : rangeCheck 0 49 (fun z => rootRowOK z a u5_48 usums_48) = true := concatenate 0 48 1 urr_48_m_48 urr_48_2
private theorem uroot_48 : rootRaw 48 p a u5_48 = 1207380690589025281503145532751355398666219587163150551 := by
  rw [root_rows 48 p a u5_48 usums_48 (fun z hz => checked_range urr_48_m_49 (by omega) (by omega))]; decide +kernel
theorem upper6_48 : f5InUpper6 48 = f5PredUp6 48 := by
  have ok := setup67.down (by decide : 48 ≤ 67)
  have hp : WeightsCorrect 48 (bins 16 48) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 48 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 48 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 48 u0_48 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_48_m_49 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 48 ≤ 113) _ _ p u0_48 ud1_48 ut1_48 u1_48 colsGL hp hkGL uh1_48,
      mat_step (by decide : 48 ≤ 113) _ _ p u1_48 ud2_48 ut2_48 u2_48 colsGL hp hkGL uh2_48,
      mat_step (by decide : 48 ≤ 113) _ _ p u2_48 ud3_48 ut3_48 u3_48 colsGL hp hkGL uh3_48,
      mat_step (by decide : 48 ≤ 113) _ _ p u3_48 ud4_48 ut4_48 u4_48 colsGL hp hkGL uh4_48,
      mat_step (by decide : 48 ≤ 113) _ _ p u4_48 ud5_48 ut5_48 u5_48 cols0 hp hk0 uh5_48]
  exact ((root_correct p a u5_48 ok.weights ok.initial).trans uroot_48).trans (by decide +kernel)
end Q48

section Q49
private def s0_49 : Vec := f5Fixture 10 49 0
private theorem st_49_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_49.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_49_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_49.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_49_2 : rangeCheck 48 2 (fun z => fastStartOK z (s0_49.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_49_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_49.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_49_0 st_49_1
private theorem st_49_m_50 : rangeCheck 0 50 (fun z => fastStartOK z (s0_49.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 2 st_49_m_48 st_49_2
private def d1_49 : Vec := f5Fixture 11 49 1
private def t1_49 : Vec := f5Fixture 12 49 1
private def s1_49 : Vec := f5Fixture 10 49 1
private def f1_49 : Nat → Bool := streamI 49 p s0_49 d1_49 t1_49 s1_49 colsGL
private theorem c1_49_0 : rangeCheck 0 12 f1_49 = true := by decide +kernel
private theorem c1_49_1 : rangeCheck 12 12 f1_49 = true := by decide +kernel
private theorem c1_49_2 : rangeCheck 24 12 f1_49 = true := by decide +kernel
private theorem c1_49_3 : rangeCheck 36 12 f1_49 = true := by decide +kernel
private theorem c1_49_4 : rangeCheck 48 2 f1_49 = true := by decide +kernel
private theorem c1_49_m_24 : rangeCheck 0 24 f1_49 = true := concatenate 0 12 12 c1_49_0 c1_49_1
private theorem c1_49_m_36 : rangeCheck 0 36 f1_49 = true := concatenate 0 24 12 c1_49_m_24 c1_49_2
private theorem c1_49_m_48 : rangeCheck 0 48 f1_49 = true := concatenate 0 36 12 c1_49_m_36 c1_49_3
private theorem c1_49_m_50 : rangeCheck 0 50 f1_49 = true := concatenate 0 48 2 c1_49_m_48 c1_49_4
private theorem h1_49 : StepInput 49 p s0_49 d1_49 t1_49 s1_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_49_m_50 (by omega) (by omega)
private def d2_49 : Vec := f5Fixture 11 49 2
private def t2_49 : Vec := f5Fixture 12 49 2
private def s2_49 : Vec := f5Fixture 10 49 2
private def f2_49 : Nat → Bool := streamI 49 p s1_49 d2_49 t2_49 s2_49 colsGL
private theorem c2_49_0 : rangeCheck 0 12 f2_49 = true := by decide +kernel
private theorem c2_49_1 : rangeCheck 12 12 f2_49 = true := by decide +kernel
private theorem c2_49_2 : rangeCheck 24 12 f2_49 = true := by decide +kernel
private theorem c2_49_3 : rangeCheck 36 12 f2_49 = true := by decide +kernel
private theorem c2_49_4 : rangeCheck 48 2 f2_49 = true := by decide +kernel
private theorem c2_49_m_24 : rangeCheck 0 24 f2_49 = true := concatenate 0 12 12 c2_49_0 c2_49_1
private theorem c2_49_m_36 : rangeCheck 0 36 f2_49 = true := concatenate 0 24 12 c2_49_m_24 c2_49_2
private theorem c2_49_m_48 : rangeCheck 0 48 f2_49 = true := concatenate 0 36 12 c2_49_m_36 c2_49_3
private theorem c2_49_m_50 : rangeCheck 0 50 f2_49 = true := concatenate 0 48 2 c2_49_m_48 c2_49_4
private theorem h2_49 : StepInput 49 p s1_49 d2_49 t2_49 s2_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_49_m_50 (by omega) (by omega)
private def d3_49 : Vec := f5Fixture 11 49 3
private def t3_49 : Vec := f5Fixture 12 49 3
private def s3_49 : Vec := f5Fixture 10 49 3
private def f3_49 : Nat → Bool := streamI 49 p s2_49 d3_49 t3_49 s3_49 colsGL
private theorem c3_49_0 : rangeCheck 0 12 f3_49 = true := by decide +kernel
private theorem c3_49_1 : rangeCheck 12 12 f3_49 = true := by decide +kernel
private theorem c3_49_2 : rangeCheck 24 12 f3_49 = true := by decide +kernel
private theorem c3_49_3 : rangeCheck 36 12 f3_49 = true := by decide +kernel
private theorem c3_49_4 : rangeCheck 48 2 f3_49 = true := by decide +kernel
private theorem c3_49_m_24 : rangeCheck 0 24 f3_49 = true := concatenate 0 12 12 c3_49_0 c3_49_1
private theorem c3_49_m_36 : rangeCheck 0 36 f3_49 = true := concatenate 0 24 12 c3_49_m_24 c3_49_2
private theorem c3_49_m_48 : rangeCheck 0 48 f3_49 = true := concatenate 0 36 12 c3_49_m_36 c3_49_3
private theorem c3_49_m_50 : rangeCheck 0 50 f3_49 = true := concatenate 0 48 2 c3_49_m_48 c3_49_4
private theorem h3_49 : StepInput 49 p s2_49 d3_49 t3_49 s3_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_49_m_50 (by omega) (by omega)
private def d4_49 : Vec := f5Fixture 11 49 4
private def t4_49 : Vec := f5Fixture 12 49 4
private def s4_49 : Vec := f5Fixture 10 49 4
private def f4_49 : Nat → Bool := streamI 49 p s3_49 d4_49 t4_49 s4_49 colsGL
private theorem c4_49_0 : rangeCheck 0 12 f4_49 = true := by decide +kernel
private theorem c4_49_1 : rangeCheck 12 12 f4_49 = true := by decide +kernel
private theorem c4_49_2 : rangeCheck 24 12 f4_49 = true := by decide +kernel
private theorem c4_49_3 : rangeCheck 36 12 f4_49 = true := by decide +kernel
private theorem c4_49_4 : rangeCheck 48 2 f4_49 = true := by decide +kernel
private theorem c4_49_m_24 : rangeCheck 0 24 f4_49 = true := concatenate 0 12 12 c4_49_0 c4_49_1
private theorem c4_49_m_36 : rangeCheck 0 36 f4_49 = true := concatenate 0 24 12 c4_49_m_24 c4_49_2
private theorem c4_49_m_48 : rangeCheck 0 48 f4_49 = true := concatenate 0 36 12 c4_49_m_36 c4_49_3
private theorem c4_49_m_50 : rangeCheck 0 50 f4_49 = true := concatenate 0 48 2 c4_49_m_48 c4_49_4
private theorem h4_49 : StepInput 49 p s3_49 d4_49 t4_49 s4_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_49_m_50 (by omega) (by omega)
private def d5_49 : Vec := f5Fixture 11 49 5
private def t5_49 : Vec := f5Fixture 12 49 5
private def s5_49 : Vec := f5Fixture 10 49 5
private def f5_49 : Nat → Bool := streamI 49 p s4_49 d5_49 t5_49 s5_49 colsGL
private theorem c5_49_0 : rangeCheck 0 12 f5_49 = true := by decide +kernel
private theorem c5_49_1 : rangeCheck 12 12 f5_49 = true := by decide +kernel
private theorem c5_49_2 : rangeCheck 24 12 f5_49 = true := by decide +kernel
private theorem c5_49_3 : rangeCheck 36 12 f5_49 = true := by decide +kernel
private theorem c5_49_4 : rangeCheck 48 2 f5_49 = true := by decide +kernel
private theorem c5_49_m_24 : rangeCheck 0 24 f5_49 = true := concatenate 0 12 12 c5_49_0 c5_49_1
private theorem c5_49_m_36 : rangeCheck 0 36 f5_49 = true := concatenate 0 24 12 c5_49_m_24 c5_49_2
private theorem c5_49_m_48 : rangeCheck 0 48 f5_49 = true := concatenate 0 36 12 c5_49_m_36 c5_49_3
private theorem c5_49_m_50 : rangeCheck 0 50 f5_49 = true := concatenate 0 48 2 c5_49_m_48 c5_49_4
private theorem h5_49 : StepInput 49 p s4_49 d5_49 t5_49 s5_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_49_m_50 (by omega) (by omega)
private def d6_49 : Vec := f5Fixture 11 49 6
private def t6_49 : Vec := f5Fixture 12 49 6
private def s6_49 : Vec := f5Fixture 10 49 6
private def f6_49 : Nat → Bool := streamI 49 p s5_49 d6_49 t6_49 s6_49 colsG
private theorem c6_49_0 : rangeCheck 0 12 f6_49 = true := by decide +kernel
private theorem c6_49_1 : rangeCheck 12 12 f6_49 = true := by decide +kernel
private theorem c6_49_2 : rangeCheck 24 12 f6_49 = true := by decide +kernel
private theorem c6_49_3 : rangeCheck 36 12 f6_49 = true := by decide +kernel
private theorem c6_49_4 : rangeCheck 48 2 f6_49 = true := by decide +kernel
private theorem c6_49_m_24 : rangeCheck 0 24 f6_49 = true := concatenate 0 12 12 c6_49_0 c6_49_1
private theorem c6_49_m_36 : rangeCheck 0 36 f6_49 = true := concatenate 0 24 12 c6_49_m_24 c6_49_2
private theorem c6_49_m_48 : rangeCheck 0 48 f6_49 = true := concatenate 0 36 12 c6_49_m_36 c6_49_3
private theorem c6_49_m_50 : rangeCheck 0 50 f6_49 = true := concatenate 0 48 2 c6_49_m_48 c6_49_4
private theorem h6_49 : StepInput 49 p s5_49 d6_49 t6_49 s6_49 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_49_m_50 (by omega) (by omega)
private def d7_49 : Vec := f5Fixture 11 49 7
private def t7_49 : Vec := f5Fixture 12 49 7
private def s7_49 : Vec := f5Fixture 10 49 7
private def f7_49 : Nat → Bool := streamI 49 p s6_49 d7_49 t7_49 s7_49 colsGL
private theorem c7_49_0 : rangeCheck 0 12 f7_49 = true := by decide +kernel
private theorem c7_49_1 : rangeCheck 12 12 f7_49 = true := by decide +kernel
private theorem c7_49_2 : rangeCheck 24 12 f7_49 = true := by decide +kernel
private theorem c7_49_3 : rangeCheck 36 12 f7_49 = true := by decide +kernel
private theorem c7_49_4 : rangeCheck 48 2 f7_49 = true := by decide +kernel
private theorem c7_49_m_24 : rangeCheck 0 24 f7_49 = true := concatenate 0 12 12 c7_49_0 c7_49_1
private theorem c7_49_m_36 : rangeCheck 0 36 f7_49 = true := concatenate 0 24 12 c7_49_m_24 c7_49_2
private theorem c7_49_m_48 : rangeCheck 0 48 f7_49 = true := concatenate 0 36 12 c7_49_m_36 c7_49_3
private theorem c7_49_m_50 : rangeCheck 0 50 f7_49 = true := concatenate 0 48 2 c7_49_m_48 c7_49_4
private theorem h7_49 : StepInput 49 p s6_49 d7_49 t7_49 s7_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_49_m_50 (by omega) (by omega)
private def d8_49 : Vec := f5Fixture 11 49 8
private def t8_49 : Vec := f5Fixture 12 49 8
private def s8_49 : Vec := f5Fixture 10 49 8
private def f8_49 : Nat → Bool := streamI 49 p s7_49 d8_49 t8_49 s8_49 colsGL
private theorem c8_49_0 : rangeCheck 0 12 f8_49 = true := by decide +kernel
private theorem c8_49_1 : rangeCheck 12 12 f8_49 = true := by decide +kernel
private theorem c8_49_2 : rangeCheck 24 12 f8_49 = true := by decide +kernel
private theorem c8_49_3 : rangeCheck 36 12 f8_49 = true := by decide +kernel
private theorem c8_49_4 : rangeCheck 48 2 f8_49 = true := by decide +kernel
private theorem c8_49_m_24 : rangeCheck 0 24 f8_49 = true := concatenate 0 12 12 c8_49_0 c8_49_1
private theorem c8_49_m_36 : rangeCheck 0 36 f8_49 = true := concatenate 0 24 12 c8_49_m_24 c8_49_2
private theorem c8_49_m_48 : rangeCheck 0 48 f8_49 = true := concatenate 0 36 12 c8_49_m_36 c8_49_3
private theorem c8_49_m_50 : rangeCheck 0 50 f8_49 = true := concatenate 0 48 2 c8_49_m_48 c8_49_4
private theorem h8_49 : StepInput 49 p s7_49 d8_49 t8_49 s8_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_49_m_50 (by omega) (by omega)
private def d9_49 : Vec := f5Fixture 11 49 9
private def t9_49 : Vec := f5Fixture 12 49 9
private def s9_49 : Vec := f5Fixture 10 49 9
private def f9_49 : Nat → Bool := streamI 49 p s8_49 d9_49 t9_49 s9_49 colsGL
private theorem c9_49_0 : rangeCheck 0 12 f9_49 = true := by decide +kernel
private theorem c9_49_1 : rangeCheck 12 12 f9_49 = true := by decide +kernel
private theorem c9_49_2 : rangeCheck 24 12 f9_49 = true := by decide +kernel
private theorem c9_49_3 : rangeCheck 36 12 f9_49 = true := by decide +kernel
private theorem c9_49_4 : rangeCheck 48 2 f9_49 = true := by decide +kernel
private theorem c9_49_m_24 : rangeCheck 0 24 f9_49 = true := concatenate 0 12 12 c9_49_0 c9_49_1
private theorem c9_49_m_36 : rangeCheck 0 36 f9_49 = true := concatenate 0 24 12 c9_49_m_24 c9_49_2
private theorem c9_49_m_48 : rangeCheck 0 48 f9_49 = true := concatenate 0 36 12 c9_49_m_36 c9_49_3
private theorem c9_49_m_50 : rangeCheck 0 50 f9_49 = true := concatenate 0 48 2 c9_49_m_48 c9_49_4
private theorem h9_49 : StepInput 49 p s8_49 d9_49 t9_49 s9_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_49_m_50 (by omega) (by omega)
private def d10_49 : Vec := f5Fixture 11 49 10
private def t10_49 : Vec := f5Fixture 12 49 10
private def s10_49 : Vec := f5Fixture 10 49 10
private def f10_49 : Nat → Bool := streamI 49 p s9_49 d10_49 t10_49 s10_49 colsGL
private theorem c10_49_0 : rangeCheck 0 12 f10_49 = true := by decide +kernel
private theorem c10_49_1 : rangeCheck 12 12 f10_49 = true := by decide +kernel
private theorem c10_49_2 : rangeCheck 24 12 f10_49 = true := by decide +kernel
private theorem c10_49_3 : rangeCheck 36 12 f10_49 = true := by decide +kernel
private theorem c10_49_4 : rangeCheck 48 2 f10_49 = true := by decide +kernel
private theorem c10_49_m_24 : rangeCheck 0 24 f10_49 = true := concatenate 0 12 12 c10_49_0 c10_49_1
private theorem c10_49_m_36 : rangeCheck 0 36 f10_49 = true := concatenate 0 24 12 c10_49_m_24 c10_49_2
private theorem c10_49_m_48 : rangeCheck 0 48 f10_49 = true := concatenate 0 36 12 c10_49_m_36 c10_49_3
private theorem c10_49_m_50 : rangeCheck 0 50 f10_49 = true := concatenate 0 48 2 c10_49_m_48 c10_49_4
private theorem h10_49 : StepInput 49 p s9_49 d10_49 t10_49 s10_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_49_m_50 (by omega) (by omega)
private def d11_49 : Vec := f5Fixture 11 49 11
private def t11_49 : Vec := f5Fixture 12 49 11
private def s11_49 : Vec := f5Fixture 10 49 11
private def f11_49 : Nat → Bool := streamI 49 p s10_49 d11_49 t11_49 s11_49 cols0
private theorem c11_49_0 : rangeCheck 0 12 f11_49 = true := by decide +kernel
private theorem c11_49_1 : rangeCheck 12 12 f11_49 = true := by decide +kernel
private theorem c11_49_2 : rangeCheck 24 12 f11_49 = true := by decide +kernel
private theorem c11_49_3 : rangeCheck 36 12 f11_49 = true := by decide +kernel
private theorem c11_49_4 : rangeCheck 48 2 f11_49 = true := by decide +kernel
private theorem c11_49_m_24 : rangeCheck 0 24 f11_49 = true := concatenate 0 12 12 c11_49_0 c11_49_1
private theorem c11_49_m_36 : rangeCheck 0 36 f11_49 = true := concatenate 0 24 12 c11_49_m_24 c11_49_2
private theorem c11_49_m_48 : rangeCheck 0 48 f11_49 = true := concatenate 0 36 12 c11_49_m_36 c11_49_3
private theorem c11_49_m_50 : rangeCheck 0 50 f11_49 = true := concatenate 0 48 2 c11_49_m_48 c11_49_4
private theorem h11_49 : StepInput 49 p s10_49 d11_49 t11_49 s11_49 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_49_m_50 (by omega) (by omega)
private def sums_49 : Vec := f5Fixture 13 49 0
private theorem rr_49_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_49 sums_49) = true := by decide +kernel
private theorem rr_49_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_49 sums_49) = true := by decide +kernel
private theorem rr_49_2 : rangeCheck 48 2 (fun z => rootRowOK z a s11_49 sums_49) = true := by decide +kernel
private theorem rr_49_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_49 sums_49) = true := concatenate 0 24 24 rr_49_0 rr_49_1
private theorem rr_49_m_50 : rangeCheck 0 50 (fun z => rootRowOK z a s11_49 sums_49) = true := concatenate 0 48 2 rr_49_m_48 rr_49_2
private theorem root_49 : rootRaw 49 p a s11_49 = 110613209195418924914599539467886733235970 := by
  rw [root_rows 49 p a s11_49 sums_49 (fun z hz => checked_range rr_49_m_50 (by omega) (by omega))]; decide +kernel
private theorem rm_49_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_49.getD z 0)) = true := by decide +kernel
private theorem rm_49_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_49.getD z 0)) = true := by decide +kernel
private theorem rm_49_2 : rangeCheck 48 2 (fun z => rowMaxOK z (s5_49.getD z 0)) = true := by decide +kernel
private theorem rm_49_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_49.getD z 0)) = true := concatenate 0 24 24 rm_49_0 rm_49_1
private theorem rm_49_m_50 : rangeCheck 0 50 (fun z => rowMaxOK z (s5_49.getD z 0)) = true := concatenate 0 48 2 rm_49_m_48 rm_49_2
private theorem lo6val_49 : lower6Raw 49 p s5_49 = f5PredLo6 49 := by decide +kernel
private theorem state5_49 : f5State5 49 = matrix 49 s5_49 := by
  have ok := setup67.down (by decide : 49 ≤ 67)
  have hp : WeightsCorrect 49 (bins 16 49) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 49 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 49 s0_49 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_49_m_50 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 49 ≤ 113) _ _ p s0_49 d1_49 t1_49 s1_49 colsGL hp hkGL h1_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s1_49 d2_49 t2_49 s2_49 colsGL hp hkGL h2_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s2_49 d3_49 t3_49 s3_49 colsGL hp hkGL h3_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s3_49 d4_49 t4_49 s4_49 colsGL hp hkGL h4_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s4_49 d5_49 t5_49 s5_49 colsGL hp hkGL h5_49]
theorem lower6_49 (pick : Nat → Nat) (hpick : ∀ z ≤ 49, pick z ≤ z) :
    round (sum (49 + 1) fun z => read (bins 16 49) 49 z * read (f5State5 49) z (pick z)) ≤ f5PredLo6 49 := by
  have ok := setup67.down (by decide : 49 ≤ 67)
  rw [state5_49]
  exact (lower6_bound p s5_49 ok.weights (fun z hz => checked_range rm_49_m_50 (by omega) (by omega)) pick hpick).trans_eq lo6val_49
theorem replay_49 : f5Inside 49 = f5Predicted 49 := by
  have ok := setup67.down (by decide : 49 ≤ 67)
  have hp : WeightsCorrect 49 (bins 16 49) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 49 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 49 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 49 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_49]
  rw [mat_step (by decide : 49 ≤ 113) _ _ p s5_49 d6_49 t6_49 s6_49 colsG hp hkG h6_49]; simp only [iterate]
  rw [mat_step (by decide : 49 ≤ 113) _ _ p s6_49 d7_49 t7_49 s7_49 colsGL hp hkGL h7_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s7_49 d8_49 t8_49 s8_49 colsGL hp hkGL h8_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s8_49 d9_49 t9_49 s9_49 colsGL hp hkGL h9_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s9_49 d10_49 t10_49 s10_49 colsGL hp hkGL h10_49,
      mat_step (by decide : 49 ≤ 113) _ _ p s10_49 d11_49 t11_49 s11_49 cols0 hp hk0 h11_49]
  exact ((root_correct p a s11_49 ok.weights ok.initial).trans root_49).trans (by decide +kernel)
private def u0_49 : Vec := f5Fixture 14 49 0
private theorem ust_49_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_49.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_49_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_49.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_49_2 : rangeCheck 48 2 (fun z => fastStartOK z (u0_49.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_49_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_49.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_49_0 ust_49_1
private theorem ust_49_m_50 : rangeCheck 0 50 (fun z => fastStartOK z (u0_49.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 2 ust_49_m_48 ust_49_2
private def ud1_49 : Vec := f5Fixture 15 49 1
private def ut1_49 : Vec := f5Fixture 16 49 1
private def u1_49 : Vec := f5Fixture 14 49 1
private def uf1_49 : Nat → Bool := streamI 49 p u0_49 ud1_49 ut1_49 u1_49 colsGL
private theorem uc1_49_0 : rangeCheck 0 12 uf1_49 = true := by decide +kernel
private theorem uc1_49_1 : rangeCheck 12 12 uf1_49 = true := by decide +kernel
private theorem uc1_49_2 : rangeCheck 24 12 uf1_49 = true := by decide +kernel
private theorem uc1_49_3 : rangeCheck 36 12 uf1_49 = true := by decide +kernel
private theorem uc1_49_4 : rangeCheck 48 2 uf1_49 = true := by decide +kernel
private theorem uc1_49_m_24 : rangeCheck 0 24 uf1_49 = true := concatenate 0 12 12 uc1_49_0 uc1_49_1
private theorem uc1_49_m_36 : rangeCheck 0 36 uf1_49 = true := concatenate 0 24 12 uc1_49_m_24 uc1_49_2
private theorem uc1_49_m_48 : rangeCheck 0 48 uf1_49 = true := concatenate 0 36 12 uc1_49_m_36 uc1_49_3
private theorem uc1_49_m_50 : rangeCheck 0 50 uf1_49 = true := concatenate 0 48 2 uc1_49_m_48 uc1_49_4
private theorem uh1_49 : StepInput 49 p u0_49 ud1_49 ut1_49 u1_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_49_m_50 (by omega) (by omega)
private def ud2_49 : Vec := f5Fixture 15 49 2
private def ut2_49 : Vec := f5Fixture 16 49 2
private def u2_49 : Vec := f5Fixture 14 49 2
private def uf2_49 : Nat → Bool := streamI 49 p u1_49 ud2_49 ut2_49 u2_49 colsGL
private theorem uc2_49_0 : rangeCheck 0 12 uf2_49 = true := by decide +kernel
private theorem uc2_49_1 : rangeCheck 12 12 uf2_49 = true := by decide +kernel
private theorem uc2_49_2 : rangeCheck 24 12 uf2_49 = true := by decide +kernel
private theorem uc2_49_3 : rangeCheck 36 12 uf2_49 = true := by decide +kernel
private theorem uc2_49_4 : rangeCheck 48 2 uf2_49 = true := by decide +kernel
private theorem uc2_49_m_24 : rangeCheck 0 24 uf2_49 = true := concatenate 0 12 12 uc2_49_0 uc2_49_1
private theorem uc2_49_m_36 : rangeCheck 0 36 uf2_49 = true := concatenate 0 24 12 uc2_49_m_24 uc2_49_2
private theorem uc2_49_m_48 : rangeCheck 0 48 uf2_49 = true := concatenate 0 36 12 uc2_49_m_36 uc2_49_3
private theorem uc2_49_m_50 : rangeCheck 0 50 uf2_49 = true := concatenate 0 48 2 uc2_49_m_48 uc2_49_4
private theorem uh2_49 : StepInput 49 p u1_49 ud2_49 ut2_49 u2_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_49_m_50 (by omega) (by omega)
private def ud3_49 : Vec := f5Fixture 15 49 3
private def ut3_49 : Vec := f5Fixture 16 49 3
private def u3_49 : Vec := f5Fixture 14 49 3
private def uf3_49 : Nat → Bool := streamI 49 p u2_49 ud3_49 ut3_49 u3_49 colsGL
private theorem uc3_49_0 : rangeCheck 0 12 uf3_49 = true := by decide +kernel
private theorem uc3_49_1 : rangeCheck 12 12 uf3_49 = true := by decide +kernel
private theorem uc3_49_2 : rangeCheck 24 12 uf3_49 = true := by decide +kernel
private theorem uc3_49_3 : rangeCheck 36 12 uf3_49 = true := by decide +kernel
private theorem uc3_49_4 : rangeCheck 48 2 uf3_49 = true := by decide +kernel
private theorem uc3_49_m_24 : rangeCheck 0 24 uf3_49 = true := concatenate 0 12 12 uc3_49_0 uc3_49_1
private theorem uc3_49_m_36 : rangeCheck 0 36 uf3_49 = true := concatenate 0 24 12 uc3_49_m_24 uc3_49_2
private theorem uc3_49_m_48 : rangeCheck 0 48 uf3_49 = true := concatenate 0 36 12 uc3_49_m_36 uc3_49_3
private theorem uc3_49_m_50 : rangeCheck 0 50 uf3_49 = true := concatenate 0 48 2 uc3_49_m_48 uc3_49_4
private theorem uh3_49 : StepInput 49 p u2_49 ud3_49 ut3_49 u3_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_49_m_50 (by omega) (by omega)
private def ud4_49 : Vec := f5Fixture 15 49 4
private def ut4_49 : Vec := f5Fixture 16 49 4
private def u4_49 : Vec := f5Fixture 14 49 4
private def uf4_49 : Nat → Bool := streamI 49 p u3_49 ud4_49 ut4_49 u4_49 colsGL
private theorem uc4_49_0 : rangeCheck 0 12 uf4_49 = true := by decide +kernel
private theorem uc4_49_1 : rangeCheck 12 12 uf4_49 = true := by decide +kernel
private theorem uc4_49_2 : rangeCheck 24 12 uf4_49 = true := by decide +kernel
private theorem uc4_49_3 : rangeCheck 36 12 uf4_49 = true := by decide +kernel
private theorem uc4_49_4 : rangeCheck 48 2 uf4_49 = true := by decide +kernel
private theorem uc4_49_m_24 : rangeCheck 0 24 uf4_49 = true := concatenate 0 12 12 uc4_49_0 uc4_49_1
private theorem uc4_49_m_36 : rangeCheck 0 36 uf4_49 = true := concatenate 0 24 12 uc4_49_m_24 uc4_49_2
private theorem uc4_49_m_48 : rangeCheck 0 48 uf4_49 = true := concatenate 0 36 12 uc4_49_m_36 uc4_49_3
private theorem uc4_49_m_50 : rangeCheck 0 50 uf4_49 = true := concatenate 0 48 2 uc4_49_m_48 uc4_49_4
private theorem uh4_49 : StepInput 49 p u3_49 ud4_49 ut4_49 u4_49 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_49_m_50 (by omega) (by omega)
private def ud5_49 : Vec := f5Fixture 15 49 5
private def ut5_49 : Vec := f5Fixture 16 49 5
private def u5_49 : Vec := f5Fixture 14 49 5
private def uf5_49 : Nat → Bool := streamI 49 p u4_49 ud5_49 ut5_49 u5_49 cols0
private theorem uc5_49_0 : rangeCheck 0 12 uf5_49 = true := by decide +kernel
private theorem uc5_49_1 : rangeCheck 12 12 uf5_49 = true := by decide +kernel
private theorem uc5_49_2 : rangeCheck 24 12 uf5_49 = true := by decide +kernel
private theorem uc5_49_3 : rangeCheck 36 12 uf5_49 = true := by decide +kernel
private theorem uc5_49_4 : rangeCheck 48 2 uf5_49 = true := by decide +kernel
private theorem uc5_49_m_24 : rangeCheck 0 24 uf5_49 = true := concatenate 0 12 12 uc5_49_0 uc5_49_1
private theorem uc5_49_m_36 : rangeCheck 0 36 uf5_49 = true := concatenate 0 24 12 uc5_49_m_24 uc5_49_2
private theorem uc5_49_m_48 : rangeCheck 0 48 uf5_49 = true := concatenate 0 36 12 uc5_49_m_36 uc5_49_3
private theorem uc5_49_m_50 : rangeCheck 0 50 uf5_49 = true := concatenate 0 48 2 uc5_49_m_48 uc5_49_4
private theorem uh5_49 : StepInput 49 p u4_49 ud5_49 ut5_49 u5_49 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_49_m_50 (by omega) (by omega)
private def usums_49 : Vec := f5Fixture 17 49 0
private theorem urr_49_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_49 usums_49) = true := by decide +kernel
private theorem urr_49_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_49 usums_49) = true := by decide +kernel
private theorem urr_49_2 : rangeCheck 48 2 (fun z => rootRowOK z a u5_49 usums_49) = true := by decide +kernel
private theorem urr_49_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_49 usums_49) = true := concatenate 0 24 24 urr_49_0 urr_49_1
private theorem urr_49_m_50 : rangeCheck 0 50 (fun z => rootRowOK z a u5_49 usums_49) = true := concatenate 0 48 2 urr_49_m_48 urr_49_2
private theorem uroot_49 : rootRaw 49 p a u5_49 = 1429055076292271750176070128590747422556591357979741536 := by
  rw [root_rows 49 p a u5_49 usums_49 (fun z hz => checked_range urr_49_m_50 (by omega) (by omega))]; decide +kernel
theorem upper6_49 : f5InUpper6 49 = f5PredUp6 49 := by
  have ok := setup67.down (by decide : 49 ≤ 67)
  have hp : WeightsCorrect 49 (bins 16 49) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 49 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 49 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 49 u0_49 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_49_m_50 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 49 ≤ 113) _ _ p u0_49 ud1_49 ut1_49 u1_49 colsGL hp hkGL uh1_49,
      mat_step (by decide : 49 ≤ 113) _ _ p u1_49 ud2_49 ut2_49 u2_49 colsGL hp hkGL uh2_49,
      mat_step (by decide : 49 ≤ 113) _ _ p u2_49 ud3_49 ut3_49 u3_49 colsGL hp hkGL uh3_49,
      mat_step (by decide : 49 ≤ 113) _ _ p u3_49 ud4_49 ut4_49 u4_49 colsGL hp hkGL uh4_49,
      mat_step (by decide : 49 ≤ 113) _ _ p u4_49 ud5_49 ut5_49 u5_49 cols0 hp hk0 uh5_49]
  exact ((root_correct p a u5_49 ok.weights ok.initial).trans uroot_49).trans (by decide +kernel)
end Q49

section Q50
private def s0_50 : Vec := f5Fixture 10 50 0
private theorem st_50_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_50.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_50_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_50.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_50_2 : rangeCheck 48 3 (fun z => fastStartOK z (s0_50.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_50_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_50.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_50_0 st_50_1
private theorem st_50_m_51 : rangeCheck 0 51 (fun z => fastStartOK z (s0_50.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 3 st_50_m_48 st_50_2
private def d1_50 : Vec := f5Fixture 11 50 1
private def t1_50 : Vec := f5Fixture 12 50 1
private def s1_50 : Vec := f5Fixture 10 50 1
private def f1_50 : Nat → Bool := streamI 50 p s0_50 d1_50 t1_50 s1_50 colsGL
private theorem c1_50_0 : rangeCheck 0 12 f1_50 = true := by decide +kernel
private theorem c1_50_1 : rangeCheck 12 12 f1_50 = true := by decide +kernel
private theorem c1_50_2 : rangeCheck 24 12 f1_50 = true := by decide +kernel
private theorem c1_50_3 : rangeCheck 36 12 f1_50 = true := by decide +kernel
private theorem c1_50_4 : rangeCheck 48 3 f1_50 = true := by decide +kernel
private theorem c1_50_m_24 : rangeCheck 0 24 f1_50 = true := concatenate 0 12 12 c1_50_0 c1_50_1
private theorem c1_50_m_36 : rangeCheck 0 36 f1_50 = true := concatenate 0 24 12 c1_50_m_24 c1_50_2
private theorem c1_50_m_48 : rangeCheck 0 48 f1_50 = true := concatenate 0 36 12 c1_50_m_36 c1_50_3
private theorem c1_50_m_51 : rangeCheck 0 51 f1_50 = true := concatenate 0 48 3 c1_50_m_48 c1_50_4
private theorem h1_50 : StepInput 50 p s0_50 d1_50 t1_50 s1_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_50_m_51 (by omega) (by omega)
private def d2_50 : Vec := f5Fixture 11 50 2
private def t2_50 : Vec := f5Fixture 12 50 2
private def s2_50 : Vec := f5Fixture 10 50 2
private def f2_50 : Nat → Bool := streamI 50 p s1_50 d2_50 t2_50 s2_50 colsGL
private theorem c2_50_0 : rangeCheck 0 12 f2_50 = true := by decide +kernel
private theorem c2_50_1 : rangeCheck 12 12 f2_50 = true := by decide +kernel
private theorem c2_50_2 : rangeCheck 24 12 f2_50 = true := by decide +kernel
private theorem c2_50_3 : rangeCheck 36 12 f2_50 = true := by decide +kernel
private theorem c2_50_4 : rangeCheck 48 3 f2_50 = true := by decide +kernel
private theorem c2_50_m_24 : rangeCheck 0 24 f2_50 = true := concatenate 0 12 12 c2_50_0 c2_50_1
private theorem c2_50_m_36 : rangeCheck 0 36 f2_50 = true := concatenate 0 24 12 c2_50_m_24 c2_50_2
private theorem c2_50_m_48 : rangeCheck 0 48 f2_50 = true := concatenate 0 36 12 c2_50_m_36 c2_50_3
private theorem c2_50_m_51 : rangeCheck 0 51 f2_50 = true := concatenate 0 48 3 c2_50_m_48 c2_50_4
private theorem h2_50 : StepInput 50 p s1_50 d2_50 t2_50 s2_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_50_m_51 (by omega) (by omega)
private def d3_50 : Vec := f5Fixture 11 50 3
private def t3_50 : Vec := f5Fixture 12 50 3
private def s3_50 : Vec := f5Fixture 10 50 3
private def f3_50 : Nat → Bool := streamI 50 p s2_50 d3_50 t3_50 s3_50 colsGL
private theorem c3_50_0 : rangeCheck 0 12 f3_50 = true := by decide +kernel
private theorem c3_50_1 : rangeCheck 12 12 f3_50 = true := by decide +kernel
private theorem c3_50_2 : rangeCheck 24 12 f3_50 = true := by decide +kernel
private theorem c3_50_3 : rangeCheck 36 12 f3_50 = true := by decide +kernel
private theorem c3_50_4 : rangeCheck 48 3 f3_50 = true := by decide +kernel
private theorem c3_50_m_24 : rangeCheck 0 24 f3_50 = true := concatenate 0 12 12 c3_50_0 c3_50_1
private theorem c3_50_m_36 : rangeCheck 0 36 f3_50 = true := concatenate 0 24 12 c3_50_m_24 c3_50_2
private theorem c3_50_m_48 : rangeCheck 0 48 f3_50 = true := concatenate 0 36 12 c3_50_m_36 c3_50_3
private theorem c3_50_m_51 : rangeCheck 0 51 f3_50 = true := concatenate 0 48 3 c3_50_m_48 c3_50_4
private theorem h3_50 : StepInput 50 p s2_50 d3_50 t3_50 s3_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_50_m_51 (by omega) (by omega)
private def d4_50 : Vec := f5Fixture 11 50 4
private def t4_50 : Vec := f5Fixture 12 50 4
private def s4_50 : Vec := f5Fixture 10 50 4
private def f4_50 : Nat → Bool := streamI 50 p s3_50 d4_50 t4_50 s4_50 colsGL
private theorem c4_50_0 : rangeCheck 0 12 f4_50 = true := by decide +kernel
private theorem c4_50_1 : rangeCheck 12 12 f4_50 = true := by decide +kernel
private theorem c4_50_2 : rangeCheck 24 12 f4_50 = true := by decide +kernel
private theorem c4_50_3 : rangeCheck 36 12 f4_50 = true := by decide +kernel
private theorem c4_50_4 : rangeCheck 48 3 f4_50 = true := by decide +kernel
private theorem c4_50_m_24 : rangeCheck 0 24 f4_50 = true := concatenate 0 12 12 c4_50_0 c4_50_1
private theorem c4_50_m_36 : rangeCheck 0 36 f4_50 = true := concatenate 0 24 12 c4_50_m_24 c4_50_2
private theorem c4_50_m_48 : rangeCheck 0 48 f4_50 = true := concatenate 0 36 12 c4_50_m_36 c4_50_3
private theorem c4_50_m_51 : rangeCheck 0 51 f4_50 = true := concatenate 0 48 3 c4_50_m_48 c4_50_4
private theorem h4_50 : StepInput 50 p s3_50 d4_50 t4_50 s4_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_50_m_51 (by omega) (by omega)
private def d5_50 : Vec := f5Fixture 11 50 5
private def t5_50 : Vec := f5Fixture 12 50 5
private def s5_50 : Vec := f5Fixture 10 50 5
private def f5_50 : Nat → Bool := streamI 50 p s4_50 d5_50 t5_50 s5_50 colsGL
private theorem c5_50_0 : rangeCheck 0 12 f5_50 = true := by decide +kernel
private theorem c5_50_1 : rangeCheck 12 12 f5_50 = true := by decide +kernel
private theorem c5_50_2 : rangeCheck 24 12 f5_50 = true := by decide +kernel
private theorem c5_50_3 : rangeCheck 36 12 f5_50 = true := by decide +kernel
private theorem c5_50_4 : rangeCheck 48 3 f5_50 = true := by decide +kernel
private theorem c5_50_m_24 : rangeCheck 0 24 f5_50 = true := concatenate 0 12 12 c5_50_0 c5_50_1
private theorem c5_50_m_36 : rangeCheck 0 36 f5_50 = true := concatenate 0 24 12 c5_50_m_24 c5_50_2
private theorem c5_50_m_48 : rangeCheck 0 48 f5_50 = true := concatenate 0 36 12 c5_50_m_36 c5_50_3
private theorem c5_50_m_51 : rangeCheck 0 51 f5_50 = true := concatenate 0 48 3 c5_50_m_48 c5_50_4
private theorem h5_50 : StepInput 50 p s4_50 d5_50 t5_50 s5_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_50_m_51 (by omega) (by omega)
private def d6_50 : Vec := f5Fixture 11 50 6
private def t6_50 : Vec := f5Fixture 12 50 6
private def s6_50 : Vec := f5Fixture 10 50 6
private def f6_50 : Nat → Bool := streamI 50 p s5_50 d6_50 t6_50 s6_50 colsG
private theorem c6_50_0 : rangeCheck 0 12 f6_50 = true := by decide +kernel
private theorem c6_50_1 : rangeCheck 12 12 f6_50 = true := by decide +kernel
private theorem c6_50_2 : rangeCheck 24 12 f6_50 = true := by decide +kernel
private theorem c6_50_3 : rangeCheck 36 12 f6_50 = true := by decide +kernel
private theorem c6_50_4 : rangeCheck 48 3 f6_50 = true := by decide +kernel
private theorem c6_50_m_24 : rangeCheck 0 24 f6_50 = true := concatenate 0 12 12 c6_50_0 c6_50_1
private theorem c6_50_m_36 : rangeCheck 0 36 f6_50 = true := concatenate 0 24 12 c6_50_m_24 c6_50_2
private theorem c6_50_m_48 : rangeCheck 0 48 f6_50 = true := concatenate 0 36 12 c6_50_m_36 c6_50_3
private theorem c6_50_m_51 : rangeCheck 0 51 f6_50 = true := concatenate 0 48 3 c6_50_m_48 c6_50_4
private theorem h6_50 : StepInput 50 p s5_50 d6_50 t6_50 s6_50 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_50_m_51 (by omega) (by omega)
private def d7_50 : Vec := f5Fixture 11 50 7
private def t7_50 : Vec := f5Fixture 12 50 7
private def s7_50 : Vec := f5Fixture 10 50 7
private def f7_50 : Nat → Bool := streamI 50 p s6_50 d7_50 t7_50 s7_50 colsGL
private theorem c7_50_0 : rangeCheck 0 12 f7_50 = true := by decide +kernel
private theorem c7_50_1 : rangeCheck 12 12 f7_50 = true := by decide +kernel
private theorem c7_50_2 : rangeCheck 24 12 f7_50 = true := by decide +kernel
private theorem c7_50_3 : rangeCheck 36 12 f7_50 = true := by decide +kernel
private theorem c7_50_4 : rangeCheck 48 3 f7_50 = true := by decide +kernel
private theorem c7_50_m_24 : rangeCheck 0 24 f7_50 = true := concatenate 0 12 12 c7_50_0 c7_50_1
private theorem c7_50_m_36 : rangeCheck 0 36 f7_50 = true := concatenate 0 24 12 c7_50_m_24 c7_50_2
private theorem c7_50_m_48 : rangeCheck 0 48 f7_50 = true := concatenate 0 36 12 c7_50_m_36 c7_50_3
private theorem c7_50_m_51 : rangeCheck 0 51 f7_50 = true := concatenate 0 48 3 c7_50_m_48 c7_50_4
private theorem h7_50 : StepInput 50 p s6_50 d7_50 t7_50 s7_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_50_m_51 (by omega) (by omega)
private def d8_50 : Vec := f5Fixture 11 50 8
private def t8_50 : Vec := f5Fixture 12 50 8
private def s8_50 : Vec := f5Fixture 10 50 8
private def f8_50 : Nat → Bool := streamI 50 p s7_50 d8_50 t8_50 s8_50 colsGL
private theorem c8_50_0 : rangeCheck 0 12 f8_50 = true := by decide +kernel
private theorem c8_50_1 : rangeCheck 12 12 f8_50 = true := by decide +kernel
private theorem c8_50_2 : rangeCheck 24 12 f8_50 = true := by decide +kernel
private theorem c8_50_3 : rangeCheck 36 12 f8_50 = true := by decide +kernel
private theorem c8_50_4 : rangeCheck 48 3 f8_50 = true := by decide +kernel
private theorem c8_50_m_24 : rangeCheck 0 24 f8_50 = true := concatenate 0 12 12 c8_50_0 c8_50_1
private theorem c8_50_m_36 : rangeCheck 0 36 f8_50 = true := concatenate 0 24 12 c8_50_m_24 c8_50_2
private theorem c8_50_m_48 : rangeCheck 0 48 f8_50 = true := concatenate 0 36 12 c8_50_m_36 c8_50_3
private theorem c8_50_m_51 : rangeCheck 0 51 f8_50 = true := concatenate 0 48 3 c8_50_m_48 c8_50_4
private theorem h8_50 : StepInput 50 p s7_50 d8_50 t8_50 s8_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_50_m_51 (by omega) (by omega)
private def d9_50 : Vec := f5Fixture 11 50 9
private def t9_50 : Vec := f5Fixture 12 50 9
private def s9_50 : Vec := f5Fixture 10 50 9
private def f9_50 : Nat → Bool := streamI 50 p s8_50 d9_50 t9_50 s9_50 colsGL
private theorem c9_50_0 : rangeCheck 0 12 f9_50 = true := by decide +kernel
private theorem c9_50_1 : rangeCheck 12 12 f9_50 = true := by decide +kernel
private theorem c9_50_2 : rangeCheck 24 12 f9_50 = true := by decide +kernel
private theorem c9_50_3 : rangeCheck 36 12 f9_50 = true := by decide +kernel
private theorem c9_50_4 : rangeCheck 48 3 f9_50 = true := by decide +kernel
private theorem c9_50_m_24 : rangeCheck 0 24 f9_50 = true := concatenate 0 12 12 c9_50_0 c9_50_1
private theorem c9_50_m_36 : rangeCheck 0 36 f9_50 = true := concatenate 0 24 12 c9_50_m_24 c9_50_2
private theorem c9_50_m_48 : rangeCheck 0 48 f9_50 = true := concatenate 0 36 12 c9_50_m_36 c9_50_3
private theorem c9_50_m_51 : rangeCheck 0 51 f9_50 = true := concatenate 0 48 3 c9_50_m_48 c9_50_4
private theorem h9_50 : StepInput 50 p s8_50 d9_50 t9_50 s9_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_50_m_51 (by omega) (by omega)
private def d10_50 : Vec := f5Fixture 11 50 10
private def t10_50 : Vec := f5Fixture 12 50 10
private def s10_50 : Vec := f5Fixture 10 50 10
private def f10_50 : Nat → Bool := streamI 50 p s9_50 d10_50 t10_50 s10_50 colsGL
private theorem c10_50_0 : rangeCheck 0 12 f10_50 = true := by decide +kernel
private theorem c10_50_1 : rangeCheck 12 12 f10_50 = true := by decide +kernel
private theorem c10_50_2 : rangeCheck 24 12 f10_50 = true := by decide +kernel
private theorem c10_50_3 : rangeCheck 36 12 f10_50 = true := by decide +kernel
private theorem c10_50_4 : rangeCheck 48 3 f10_50 = true := by decide +kernel
private theorem c10_50_m_24 : rangeCheck 0 24 f10_50 = true := concatenate 0 12 12 c10_50_0 c10_50_1
private theorem c10_50_m_36 : rangeCheck 0 36 f10_50 = true := concatenate 0 24 12 c10_50_m_24 c10_50_2
private theorem c10_50_m_48 : rangeCheck 0 48 f10_50 = true := concatenate 0 36 12 c10_50_m_36 c10_50_3
private theorem c10_50_m_51 : rangeCheck 0 51 f10_50 = true := concatenate 0 48 3 c10_50_m_48 c10_50_4
private theorem h10_50 : StepInput 50 p s9_50 d10_50 t10_50 s10_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_50_m_51 (by omega) (by omega)
private def d11_50 : Vec := f5Fixture 11 50 11
private def t11_50 : Vec := f5Fixture 12 50 11
private def s11_50 : Vec := f5Fixture 10 50 11
private def f11_50 : Nat → Bool := streamI 50 p s10_50 d11_50 t11_50 s11_50 cols0
private theorem c11_50_0 : rangeCheck 0 12 f11_50 = true := by decide +kernel
private theorem c11_50_1 : rangeCheck 12 12 f11_50 = true := by decide +kernel
private theorem c11_50_2 : rangeCheck 24 12 f11_50 = true := by decide +kernel
private theorem c11_50_3 : rangeCheck 36 12 f11_50 = true := by decide +kernel
private theorem c11_50_4 : rangeCheck 48 3 f11_50 = true := by decide +kernel
private theorem c11_50_m_24 : rangeCheck 0 24 f11_50 = true := concatenate 0 12 12 c11_50_0 c11_50_1
private theorem c11_50_m_36 : rangeCheck 0 36 f11_50 = true := concatenate 0 24 12 c11_50_m_24 c11_50_2
private theorem c11_50_m_48 : rangeCheck 0 48 f11_50 = true := concatenate 0 36 12 c11_50_m_36 c11_50_3
private theorem c11_50_m_51 : rangeCheck 0 51 f11_50 = true := concatenate 0 48 3 c11_50_m_48 c11_50_4
private theorem h11_50 : StepInput 50 p s10_50 d11_50 t11_50 s11_50 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_50_m_51 (by omega) (by omega)
private def sums_50 : Vec := f5Fixture 13 50 0
private theorem rr_50_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_50 sums_50) = true := by decide +kernel
private theorem rr_50_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_50 sums_50) = true := by decide +kernel
private theorem rr_50_2 : rangeCheck 48 3 (fun z => rootRowOK z a s11_50 sums_50) = true := by decide +kernel
private theorem rr_50_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_50 sums_50) = true := concatenate 0 24 24 rr_50_0 rr_50_1
private theorem rr_50_m_51 : rangeCheck 0 51 (fun z => rootRowOK z a s11_50 sums_50) = true := concatenate 0 48 3 rr_50_m_48 rr_50_2
private theorem root_50 : rootRaw 50 p a s11_50 = 151685009728722728107473587872360682127370 := by
  rw [root_rows 50 p a s11_50 sums_50 (fun z hz => checked_range rr_50_m_51 (by omega) (by omega))]; decide +kernel
private theorem rm_50_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_50.getD z 0)) = true := by decide +kernel
private theorem rm_50_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_50.getD z 0)) = true := by decide +kernel
private theorem rm_50_2 : rangeCheck 48 3 (fun z => rowMaxOK z (s5_50.getD z 0)) = true := by decide +kernel
private theorem rm_50_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_50.getD z 0)) = true := concatenate 0 24 24 rm_50_0 rm_50_1
private theorem rm_50_m_51 : rangeCheck 0 51 (fun z => rowMaxOK z (s5_50.getD z 0)) = true := concatenate 0 48 3 rm_50_m_48 rm_50_2
private theorem lo6val_50 : lower6Raw 50 p s5_50 = f5PredLo6 50 := by decide +kernel
private theorem state5_50 : f5State5 50 = matrix 50 s5_50 := by
  have ok := setup67.down (by decide : 50 ≤ 67)
  have hp : WeightsCorrect 50 (bins 16 50) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 50 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 50 s0_50 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_50_m_51 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 50 ≤ 113) _ _ p s0_50 d1_50 t1_50 s1_50 colsGL hp hkGL h1_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s1_50 d2_50 t2_50 s2_50 colsGL hp hkGL h2_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s2_50 d3_50 t3_50 s3_50 colsGL hp hkGL h3_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s3_50 d4_50 t4_50 s4_50 colsGL hp hkGL h4_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s4_50 d5_50 t5_50 s5_50 colsGL hp hkGL h5_50]
theorem lower6_50 (pick : Nat → Nat) (hpick : ∀ z ≤ 50, pick z ≤ z) :
    round (sum (50 + 1) fun z => read (bins 16 50) 50 z * read (f5State5 50) z (pick z)) ≤ f5PredLo6 50 := by
  have ok := setup67.down (by decide : 50 ≤ 67)
  rw [state5_50]
  exact (lower6_bound p s5_50 ok.weights (fun z hz => checked_range rm_50_m_51 (by omega) (by omega)) pick hpick).trans_eq lo6val_50
theorem replay_50 : f5Inside 50 = f5Predicted 50 := by
  have ok := setup67.down (by decide : 50 ≤ 67)
  have hp : WeightsCorrect 50 (bins 16 50) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 50 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 50 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 50 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_50]
  rw [mat_step (by decide : 50 ≤ 113) _ _ p s5_50 d6_50 t6_50 s6_50 colsG hp hkG h6_50]; simp only [iterate]
  rw [mat_step (by decide : 50 ≤ 113) _ _ p s6_50 d7_50 t7_50 s7_50 colsGL hp hkGL h7_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s7_50 d8_50 t8_50 s8_50 colsGL hp hkGL h8_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s8_50 d9_50 t9_50 s9_50 colsGL hp hkGL h9_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s9_50 d10_50 t10_50 s10_50 colsGL hp hkGL h10_50,
      mat_step (by decide : 50 ≤ 113) _ _ p s10_50 d11_50 t11_50 s11_50 cols0 hp hk0 h11_50]
  exact ((root_correct p a s11_50 ok.weights ok.initial).trans root_50).trans (by decide +kernel)
private def u0_50 : Vec := f5Fixture 14 50 0
private theorem ust_50_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_50.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_50_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_50.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_50_2 : rangeCheck 48 3 (fun z => fastStartOK z (u0_50.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_50_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_50.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_50_0 ust_50_1
private theorem ust_50_m_51 : rangeCheck 0 51 (fun z => fastStartOK z (u0_50.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 3 ust_50_m_48 ust_50_2
private def ud1_50 : Vec := f5Fixture 15 50 1
private def ut1_50 : Vec := f5Fixture 16 50 1
private def u1_50 : Vec := f5Fixture 14 50 1
private def uf1_50 : Nat → Bool := streamI 50 p u0_50 ud1_50 ut1_50 u1_50 colsGL
private theorem uc1_50_0 : rangeCheck 0 12 uf1_50 = true := by decide +kernel
private theorem uc1_50_1 : rangeCheck 12 12 uf1_50 = true := by decide +kernel
private theorem uc1_50_2 : rangeCheck 24 12 uf1_50 = true := by decide +kernel
private theorem uc1_50_3 : rangeCheck 36 12 uf1_50 = true := by decide +kernel
private theorem uc1_50_4 : rangeCheck 48 3 uf1_50 = true := by decide +kernel
private theorem uc1_50_m_24 : rangeCheck 0 24 uf1_50 = true := concatenate 0 12 12 uc1_50_0 uc1_50_1
private theorem uc1_50_m_36 : rangeCheck 0 36 uf1_50 = true := concatenate 0 24 12 uc1_50_m_24 uc1_50_2
private theorem uc1_50_m_48 : rangeCheck 0 48 uf1_50 = true := concatenate 0 36 12 uc1_50_m_36 uc1_50_3
private theorem uc1_50_m_51 : rangeCheck 0 51 uf1_50 = true := concatenate 0 48 3 uc1_50_m_48 uc1_50_4
private theorem uh1_50 : StepInput 50 p u0_50 ud1_50 ut1_50 u1_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_50_m_51 (by omega) (by omega)
private def ud2_50 : Vec := f5Fixture 15 50 2
private def ut2_50 : Vec := f5Fixture 16 50 2
private def u2_50 : Vec := f5Fixture 14 50 2
private def uf2_50 : Nat → Bool := streamI 50 p u1_50 ud2_50 ut2_50 u2_50 colsGL
private theorem uc2_50_0 : rangeCheck 0 12 uf2_50 = true := by decide +kernel
private theorem uc2_50_1 : rangeCheck 12 12 uf2_50 = true := by decide +kernel
private theorem uc2_50_2 : rangeCheck 24 12 uf2_50 = true := by decide +kernel
private theorem uc2_50_3 : rangeCheck 36 12 uf2_50 = true := by decide +kernel
private theorem uc2_50_4 : rangeCheck 48 3 uf2_50 = true := by decide +kernel
private theorem uc2_50_m_24 : rangeCheck 0 24 uf2_50 = true := concatenate 0 12 12 uc2_50_0 uc2_50_1
private theorem uc2_50_m_36 : rangeCheck 0 36 uf2_50 = true := concatenate 0 24 12 uc2_50_m_24 uc2_50_2
private theorem uc2_50_m_48 : rangeCheck 0 48 uf2_50 = true := concatenate 0 36 12 uc2_50_m_36 uc2_50_3
private theorem uc2_50_m_51 : rangeCheck 0 51 uf2_50 = true := concatenate 0 48 3 uc2_50_m_48 uc2_50_4
private theorem uh2_50 : StepInput 50 p u1_50 ud2_50 ut2_50 u2_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_50_m_51 (by omega) (by omega)
private def ud3_50 : Vec := f5Fixture 15 50 3
private def ut3_50 : Vec := f5Fixture 16 50 3
private def u3_50 : Vec := f5Fixture 14 50 3
private def uf3_50 : Nat → Bool := streamI 50 p u2_50 ud3_50 ut3_50 u3_50 colsGL
private theorem uc3_50_0 : rangeCheck 0 12 uf3_50 = true := by decide +kernel
private theorem uc3_50_1 : rangeCheck 12 12 uf3_50 = true := by decide +kernel
private theorem uc3_50_2 : rangeCheck 24 12 uf3_50 = true := by decide +kernel
private theorem uc3_50_3 : rangeCheck 36 12 uf3_50 = true := by decide +kernel
private theorem uc3_50_4 : rangeCheck 48 3 uf3_50 = true := by decide +kernel
private theorem uc3_50_m_24 : rangeCheck 0 24 uf3_50 = true := concatenate 0 12 12 uc3_50_0 uc3_50_1
private theorem uc3_50_m_36 : rangeCheck 0 36 uf3_50 = true := concatenate 0 24 12 uc3_50_m_24 uc3_50_2
private theorem uc3_50_m_48 : rangeCheck 0 48 uf3_50 = true := concatenate 0 36 12 uc3_50_m_36 uc3_50_3
private theorem uc3_50_m_51 : rangeCheck 0 51 uf3_50 = true := concatenate 0 48 3 uc3_50_m_48 uc3_50_4
private theorem uh3_50 : StepInput 50 p u2_50 ud3_50 ut3_50 u3_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_50_m_51 (by omega) (by omega)
private def ud4_50 : Vec := f5Fixture 15 50 4
private def ut4_50 : Vec := f5Fixture 16 50 4
private def u4_50 : Vec := f5Fixture 14 50 4
private def uf4_50 : Nat → Bool := streamI 50 p u3_50 ud4_50 ut4_50 u4_50 colsGL
private theorem uc4_50_0 : rangeCheck 0 12 uf4_50 = true := by decide +kernel
private theorem uc4_50_1 : rangeCheck 12 12 uf4_50 = true := by decide +kernel
private theorem uc4_50_2 : rangeCheck 24 12 uf4_50 = true := by decide +kernel
private theorem uc4_50_3 : rangeCheck 36 12 uf4_50 = true := by decide +kernel
private theorem uc4_50_4 : rangeCheck 48 3 uf4_50 = true := by decide +kernel
private theorem uc4_50_m_24 : rangeCheck 0 24 uf4_50 = true := concatenate 0 12 12 uc4_50_0 uc4_50_1
private theorem uc4_50_m_36 : rangeCheck 0 36 uf4_50 = true := concatenate 0 24 12 uc4_50_m_24 uc4_50_2
private theorem uc4_50_m_48 : rangeCheck 0 48 uf4_50 = true := concatenate 0 36 12 uc4_50_m_36 uc4_50_3
private theorem uc4_50_m_51 : rangeCheck 0 51 uf4_50 = true := concatenate 0 48 3 uc4_50_m_48 uc4_50_4
private theorem uh4_50 : StepInput 50 p u3_50 ud4_50 ut4_50 u4_50 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_50_m_51 (by omega) (by omega)
private def ud5_50 : Vec := f5Fixture 15 50 5
private def ut5_50 : Vec := f5Fixture 16 50 5
private def u5_50 : Vec := f5Fixture 14 50 5
private def uf5_50 : Nat → Bool := streamI 50 p u4_50 ud5_50 ut5_50 u5_50 cols0
private theorem uc5_50_0 : rangeCheck 0 12 uf5_50 = true := by decide +kernel
private theorem uc5_50_1 : rangeCheck 12 12 uf5_50 = true := by decide +kernel
private theorem uc5_50_2 : rangeCheck 24 12 uf5_50 = true := by decide +kernel
private theorem uc5_50_3 : rangeCheck 36 12 uf5_50 = true := by decide +kernel
private theorem uc5_50_4 : rangeCheck 48 3 uf5_50 = true := by decide +kernel
private theorem uc5_50_m_24 : rangeCheck 0 24 uf5_50 = true := concatenate 0 12 12 uc5_50_0 uc5_50_1
private theorem uc5_50_m_36 : rangeCheck 0 36 uf5_50 = true := concatenate 0 24 12 uc5_50_m_24 uc5_50_2
private theorem uc5_50_m_48 : rangeCheck 0 48 uf5_50 = true := concatenate 0 36 12 uc5_50_m_36 uc5_50_3
private theorem uc5_50_m_51 : rangeCheck 0 51 uf5_50 = true := concatenate 0 48 3 uc5_50_m_48 uc5_50_4
private theorem uh5_50 : StepInput 50 p u4_50 ud5_50 ut5_50 u5_50 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_50_m_51 (by omega) (by omega)
private def usums_50 : Vec := f5Fixture 17 50 0
private theorem urr_50_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_50 usums_50) = true := by decide +kernel
private theorem urr_50_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_50 usums_50) = true := by decide +kernel
private theorem urr_50_2 : rangeCheck 48 3 (fun z => rootRowOK z a u5_50 usums_50) = true := by decide +kernel
private theorem urr_50_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_50 usums_50) = true := concatenate 0 24 24 urr_50_0 urr_50_1
private theorem urr_50_m_51 : rangeCheck 0 51 (fun z => rootRowOK z a u5_50 usums_50) = true := concatenate 0 48 3 urr_50_m_48 urr_50_2
private theorem uroot_50 : rootRaw 50 p a u5_50 = 1687103856258319587563020374655289526782417828273120181 := by
  rw [root_rows 50 p a u5_50 usums_50 (fun z hz => checked_range urr_50_m_51 (by omega) (by omega))]; decide +kernel
theorem upper6_50 : f5InUpper6 50 = f5PredUp6 50 := by
  have ok := setup67.down (by decide : 50 ≤ 67)
  have hp : WeightsCorrect 50 (bins 16 50) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 50 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 50 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 50 u0_50 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_50_m_51 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 50 ≤ 113) _ _ p u0_50 ud1_50 ut1_50 u1_50 colsGL hp hkGL uh1_50,
      mat_step (by decide : 50 ≤ 113) _ _ p u1_50 ud2_50 ut2_50 u2_50 colsGL hp hkGL uh2_50,
      mat_step (by decide : 50 ≤ 113) _ _ p u2_50 ud3_50 ut3_50 u3_50 colsGL hp hkGL uh3_50,
      mat_step (by decide : 50 ≤ 113) _ _ p u3_50 ud4_50 ut4_50 u4_50 colsGL hp hkGL uh4_50,
      mat_step (by decide : 50 ≤ 113) _ _ p u4_50 ud5_50 ut5_50 u5_50 cols0 hp hk0 uh5_50]
  exact ((root_correct p a u5_50 ok.weights ok.initial).trans uroot_50).trans (by decide +kernel)
end Q50

end ShrincsGolfCandidate.F5_2871.OccReplay3
