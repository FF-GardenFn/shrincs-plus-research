import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay1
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

section Q32
private def s0_32 : Vec := f5Fixture 10 32 0
private theorem st_32_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_32.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_32_1 : rangeCheck 24 9 (fun z => fastStartOK z (s0_32.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_32_m_33 : rangeCheck 0 33 (fun z => fastStartOK z (s0_32.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 9 st_32_0 st_32_1
private def d1_32 : Vec := f5Fixture 11 32 1
private def t1_32 : Vec := f5Fixture 12 32 1
private def s1_32 : Vec := f5Fixture 10 32 1
private def f1_32 : Nat → Bool := streamI 32 p s0_32 d1_32 t1_32 s1_32 colsGL
private theorem c1_32_0 : rangeCheck 0 12 f1_32 = true := by decide +kernel
private theorem c1_32_1 : rangeCheck 12 12 f1_32 = true := by decide +kernel
private theorem c1_32_2 : rangeCheck 24 9 f1_32 = true := by decide +kernel
private theorem c1_32_m_24 : rangeCheck 0 24 f1_32 = true := concatenate 0 12 12 c1_32_0 c1_32_1
private theorem c1_32_m_33 : rangeCheck 0 33 f1_32 = true := concatenate 0 24 9 c1_32_m_24 c1_32_2
private theorem h1_32 : StepInput 32 p s0_32 d1_32 t1_32 s1_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_32_m_33 (by omega) (by omega)
private def d2_32 : Vec := f5Fixture 11 32 2
private def t2_32 : Vec := f5Fixture 12 32 2
private def s2_32 : Vec := f5Fixture 10 32 2
private def f2_32 : Nat → Bool := streamI 32 p s1_32 d2_32 t2_32 s2_32 colsGL
private theorem c2_32_0 : rangeCheck 0 12 f2_32 = true := by decide +kernel
private theorem c2_32_1 : rangeCheck 12 12 f2_32 = true := by decide +kernel
private theorem c2_32_2 : rangeCheck 24 9 f2_32 = true := by decide +kernel
private theorem c2_32_m_24 : rangeCheck 0 24 f2_32 = true := concatenate 0 12 12 c2_32_0 c2_32_1
private theorem c2_32_m_33 : rangeCheck 0 33 f2_32 = true := concatenate 0 24 9 c2_32_m_24 c2_32_2
private theorem h2_32 : StepInput 32 p s1_32 d2_32 t2_32 s2_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_32_m_33 (by omega) (by omega)
private def d3_32 : Vec := f5Fixture 11 32 3
private def t3_32 : Vec := f5Fixture 12 32 3
private def s3_32 : Vec := f5Fixture 10 32 3
private def f3_32 : Nat → Bool := streamI 32 p s2_32 d3_32 t3_32 s3_32 colsGL
private theorem c3_32_0 : rangeCheck 0 12 f3_32 = true := by decide +kernel
private theorem c3_32_1 : rangeCheck 12 12 f3_32 = true := by decide +kernel
private theorem c3_32_2 : rangeCheck 24 9 f3_32 = true := by decide +kernel
private theorem c3_32_m_24 : rangeCheck 0 24 f3_32 = true := concatenate 0 12 12 c3_32_0 c3_32_1
private theorem c3_32_m_33 : rangeCheck 0 33 f3_32 = true := concatenate 0 24 9 c3_32_m_24 c3_32_2
private theorem h3_32 : StepInput 32 p s2_32 d3_32 t3_32 s3_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_32_m_33 (by omega) (by omega)
private def d4_32 : Vec := f5Fixture 11 32 4
private def t4_32 : Vec := f5Fixture 12 32 4
private def s4_32 : Vec := f5Fixture 10 32 4
private def f4_32 : Nat → Bool := streamI 32 p s3_32 d4_32 t4_32 s4_32 colsGL
private theorem c4_32_0 : rangeCheck 0 12 f4_32 = true := by decide +kernel
private theorem c4_32_1 : rangeCheck 12 12 f4_32 = true := by decide +kernel
private theorem c4_32_2 : rangeCheck 24 9 f4_32 = true := by decide +kernel
private theorem c4_32_m_24 : rangeCheck 0 24 f4_32 = true := concatenate 0 12 12 c4_32_0 c4_32_1
private theorem c4_32_m_33 : rangeCheck 0 33 f4_32 = true := concatenate 0 24 9 c4_32_m_24 c4_32_2
private theorem h4_32 : StepInput 32 p s3_32 d4_32 t4_32 s4_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_32_m_33 (by omega) (by omega)
private def d5_32 : Vec := f5Fixture 11 32 5
private def t5_32 : Vec := f5Fixture 12 32 5
private def s5_32 : Vec := f5Fixture 10 32 5
private def f5_32 : Nat → Bool := streamI 32 p s4_32 d5_32 t5_32 s5_32 colsGL
private theorem c5_32_0 : rangeCheck 0 12 f5_32 = true := by decide +kernel
private theorem c5_32_1 : rangeCheck 12 12 f5_32 = true := by decide +kernel
private theorem c5_32_2 : rangeCheck 24 9 f5_32 = true := by decide +kernel
private theorem c5_32_m_24 : rangeCheck 0 24 f5_32 = true := concatenate 0 12 12 c5_32_0 c5_32_1
private theorem c5_32_m_33 : rangeCheck 0 33 f5_32 = true := concatenate 0 24 9 c5_32_m_24 c5_32_2
private theorem h5_32 : StepInput 32 p s4_32 d5_32 t5_32 s5_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_32_m_33 (by omega) (by omega)
private def d6_32 : Vec := f5Fixture 11 32 6
private def t6_32 : Vec := f5Fixture 12 32 6
private def s6_32 : Vec := f5Fixture 10 32 6
private def f6_32 : Nat → Bool := streamI 32 p s5_32 d6_32 t6_32 s6_32 colsG
private theorem c6_32_0 : rangeCheck 0 12 f6_32 = true := by decide +kernel
private theorem c6_32_1 : rangeCheck 12 12 f6_32 = true := by decide +kernel
private theorem c6_32_2 : rangeCheck 24 9 f6_32 = true := by decide +kernel
private theorem c6_32_m_24 : rangeCheck 0 24 f6_32 = true := concatenate 0 12 12 c6_32_0 c6_32_1
private theorem c6_32_m_33 : rangeCheck 0 33 f6_32 = true := concatenate 0 24 9 c6_32_m_24 c6_32_2
private theorem h6_32 : StepInput 32 p s5_32 d6_32 t6_32 s6_32 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_32_m_33 (by omega) (by omega)
private def d7_32 : Vec := f5Fixture 11 32 7
private def t7_32 : Vec := f5Fixture 12 32 7
private def s7_32 : Vec := f5Fixture 10 32 7
private def f7_32 : Nat → Bool := streamI 32 p s6_32 d7_32 t7_32 s7_32 colsGL
private theorem c7_32_0 : rangeCheck 0 12 f7_32 = true := by decide +kernel
private theorem c7_32_1 : rangeCheck 12 12 f7_32 = true := by decide +kernel
private theorem c7_32_2 : rangeCheck 24 9 f7_32 = true := by decide +kernel
private theorem c7_32_m_24 : rangeCheck 0 24 f7_32 = true := concatenate 0 12 12 c7_32_0 c7_32_1
private theorem c7_32_m_33 : rangeCheck 0 33 f7_32 = true := concatenate 0 24 9 c7_32_m_24 c7_32_2
private theorem h7_32 : StepInput 32 p s6_32 d7_32 t7_32 s7_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_32_m_33 (by omega) (by omega)
private def d8_32 : Vec := f5Fixture 11 32 8
private def t8_32 : Vec := f5Fixture 12 32 8
private def s8_32 : Vec := f5Fixture 10 32 8
private def f8_32 : Nat → Bool := streamI 32 p s7_32 d8_32 t8_32 s8_32 colsGL
private theorem c8_32_0 : rangeCheck 0 12 f8_32 = true := by decide +kernel
private theorem c8_32_1 : rangeCheck 12 12 f8_32 = true := by decide +kernel
private theorem c8_32_2 : rangeCheck 24 9 f8_32 = true := by decide +kernel
private theorem c8_32_m_24 : rangeCheck 0 24 f8_32 = true := concatenate 0 12 12 c8_32_0 c8_32_1
private theorem c8_32_m_33 : rangeCheck 0 33 f8_32 = true := concatenate 0 24 9 c8_32_m_24 c8_32_2
private theorem h8_32 : StepInput 32 p s7_32 d8_32 t8_32 s8_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_32_m_33 (by omega) (by omega)
private def d9_32 : Vec := f5Fixture 11 32 9
private def t9_32 : Vec := f5Fixture 12 32 9
private def s9_32 : Vec := f5Fixture 10 32 9
private def f9_32 : Nat → Bool := streamI 32 p s8_32 d9_32 t9_32 s9_32 colsGL
private theorem c9_32_0 : rangeCheck 0 12 f9_32 = true := by decide +kernel
private theorem c9_32_1 : rangeCheck 12 12 f9_32 = true := by decide +kernel
private theorem c9_32_2 : rangeCheck 24 9 f9_32 = true := by decide +kernel
private theorem c9_32_m_24 : rangeCheck 0 24 f9_32 = true := concatenate 0 12 12 c9_32_0 c9_32_1
private theorem c9_32_m_33 : rangeCheck 0 33 f9_32 = true := concatenate 0 24 9 c9_32_m_24 c9_32_2
private theorem h9_32 : StepInput 32 p s8_32 d9_32 t9_32 s9_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_32_m_33 (by omega) (by omega)
private def d10_32 : Vec := f5Fixture 11 32 10
private def t10_32 : Vec := f5Fixture 12 32 10
private def s10_32 : Vec := f5Fixture 10 32 10
private def f10_32 : Nat → Bool := streamI 32 p s9_32 d10_32 t10_32 s10_32 colsGL
private theorem c10_32_0 : rangeCheck 0 12 f10_32 = true := by decide +kernel
private theorem c10_32_1 : rangeCheck 12 12 f10_32 = true := by decide +kernel
private theorem c10_32_2 : rangeCheck 24 9 f10_32 = true := by decide +kernel
private theorem c10_32_m_24 : rangeCheck 0 24 f10_32 = true := concatenate 0 12 12 c10_32_0 c10_32_1
private theorem c10_32_m_33 : rangeCheck 0 33 f10_32 = true := concatenate 0 24 9 c10_32_m_24 c10_32_2
private theorem h10_32 : StepInput 32 p s9_32 d10_32 t10_32 s10_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_32_m_33 (by omega) (by omega)
private def d11_32 : Vec := f5Fixture 11 32 11
private def t11_32 : Vec := f5Fixture 12 32 11
private def s11_32 : Vec := f5Fixture 10 32 11
private def f11_32 : Nat → Bool := streamI 32 p s10_32 d11_32 t11_32 s11_32 cols0
private theorem c11_32_0 : rangeCheck 0 12 f11_32 = true := by decide +kernel
private theorem c11_32_1 : rangeCheck 12 12 f11_32 = true := by decide +kernel
private theorem c11_32_2 : rangeCheck 24 9 f11_32 = true := by decide +kernel
private theorem c11_32_m_24 : rangeCheck 0 24 f11_32 = true := concatenate 0 12 12 c11_32_0 c11_32_1
private theorem c11_32_m_33 : rangeCheck 0 33 f11_32 = true := concatenate 0 24 9 c11_32_m_24 c11_32_2
private theorem h11_32 : StepInput 32 p s10_32 d11_32 t11_32 s11_32 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_32_m_33 (by omega) (by omega)
private def sums_32 : Vec := f5Fixture 13 32 0
private theorem rr_32_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_32 sums_32) = true := by decide +kernel
private theorem rr_32_1 : rangeCheck 24 9 (fun z => rootRowOK z a s11_32 sums_32) = true := by decide +kernel
private theorem rr_32_m_33 : rangeCheck 0 33 (fun z => rootRowOK z a s11_32 sums_32) = true := concatenate 0 24 9 rr_32_0 rr_32_1
private theorem root_32 : rootRaw 32 p a s11_32 = 215656593970014532980717370564641892404 := by
  rw [root_rows 32 p a s11_32 sums_32 (fun z hz => checked_range rr_32_m_33 (by omega) (by omega))]; decide +kernel
private theorem rm_32_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_32.getD z 0)) = true := by decide +kernel
private theorem rm_32_1 : rangeCheck 24 9 (fun z => rowMaxOK z (s5_32.getD z 0)) = true := by decide +kernel
private theorem rm_32_m_33 : rangeCheck 0 33 (fun z => rowMaxOK z (s5_32.getD z 0)) = true := concatenate 0 24 9 rm_32_0 rm_32_1
private theorem lo6val_32 : lower6Raw 32 p s5_32 = f5PredLo6 32 := by decide +kernel
private theorem state5_32 : f5State5 32 = matrix 32 s5_32 := by
  have ok := setup67.down (by decide : 32 ≤ 67)
  have hp : WeightsCorrect 32 (bins 16 32) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 32 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 32 s0_32 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_32_m_33 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 32 ≤ 113) _ _ p s0_32 d1_32 t1_32 s1_32 colsGL hp hkGL h1_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s1_32 d2_32 t2_32 s2_32 colsGL hp hkGL h2_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s2_32 d3_32 t3_32 s3_32 colsGL hp hkGL h3_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s3_32 d4_32 t4_32 s4_32 colsGL hp hkGL h4_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s4_32 d5_32 t5_32 s5_32 colsGL hp hkGL h5_32]
theorem lower6_32 (pick : Nat → Nat) (hpick : ∀ z ≤ 32, pick z ≤ z) :
    round (sum (32 + 1) fun z => read (bins 16 32) 32 z * read (f5State5 32) z (pick z)) ≤ f5PredLo6 32 := by
  have ok := setup67.down (by decide : 32 ≤ 67)
  rw [state5_32]
  exact (lower6_bound p s5_32 ok.weights (fun z hz => checked_range rm_32_m_33 (by omega) (by omega)) pick hpick).trans_eq lo6val_32
theorem replay_32 : f5Inside 32 = f5Predicted 32 := by
  have ok := setup67.down (by decide : 32 ≤ 67)
  have hp : WeightsCorrect 32 (bins 16 32) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 32 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 32 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 32 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_32]
  rw [mat_step (by decide : 32 ≤ 113) _ _ p s5_32 d6_32 t6_32 s6_32 colsG hp hkG h6_32]; simp only [iterate]
  rw [mat_step (by decide : 32 ≤ 113) _ _ p s6_32 d7_32 t7_32 s7_32 colsGL hp hkGL h7_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s7_32 d8_32 t8_32 s8_32 colsGL hp hkGL h8_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s8_32 d9_32 t9_32 s9_32 colsGL hp hkGL h9_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s9_32 d10_32 t10_32 s10_32 colsGL hp hkGL h10_32,
      mat_step (by decide : 32 ≤ 113) _ _ p s10_32 d11_32 t11_32 s11_32 cols0 hp hk0 h11_32]
  exact ((root_correct p a s11_32 ok.weights ok.initial).trans root_32).trans (by decide +kernel)
private def u0_32 : Vec := f5Fixture 14 32 0
private theorem ust_32_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_32.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_32_1 : rangeCheck 24 9 (fun z => fastStartOK z (u0_32.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_32_m_33 : rangeCheck 0 33 (fun z => fastStartOK z (u0_32.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 9 ust_32_0 ust_32_1
private def ud1_32 : Vec := f5Fixture 15 32 1
private def ut1_32 : Vec := f5Fixture 16 32 1
private def u1_32 : Vec := f5Fixture 14 32 1
private def uf1_32 : Nat → Bool := streamI 32 p u0_32 ud1_32 ut1_32 u1_32 colsGL
private theorem uc1_32_0 : rangeCheck 0 12 uf1_32 = true := by decide +kernel
private theorem uc1_32_1 : rangeCheck 12 12 uf1_32 = true := by decide +kernel
private theorem uc1_32_2 : rangeCheck 24 9 uf1_32 = true := by decide +kernel
private theorem uc1_32_m_24 : rangeCheck 0 24 uf1_32 = true := concatenate 0 12 12 uc1_32_0 uc1_32_1
private theorem uc1_32_m_33 : rangeCheck 0 33 uf1_32 = true := concatenate 0 24 9 uc1_32_m_24 uc1_32_2
private theorem uh1_32 : StepInput 32 p u0_32 ud1_32 ut1_32 u1_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_32_m_33 (by omega) (by omega)
private def ud2_32 : Vec := f5Fixture 15 32 2
private def ut2_32 : Vec := f5Fixture 16 32 2
private def u2_32 : Vec := f5Fixture 14 32 2
private def uf2_32 : Nat → Bool := streamI 32 p u1_32 ud2_32 ut2_32 u2_32 colsGL
private theorem uc2_32_0 : rangeCheck 0 12 uf2_32 = true := by decide +kernel
private theorem uc2_32_1 : rangeCheck 12 12 uf2_32 = true := by decide +kernel
private theorem uc2_32_2 : rangeCheck 24 9 uf2_32 = true := by decide +kernel
private theorem uc2_32_m_24 : rangeCheck 0 24 uf2_32 = true := concatenate 0 12 12 uc2_32_0 uc2_32_1
private theorem uc2_32_m_33 : rangeCheck 0 33 uf2_32 = true := concatenate 0 24 9 uc2_32_m_24 uc2_32_2
private theorem uh2_32 : StepInput 32 p u1_32 ud2_32 ut2_32 u2_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_32_m_33 (by omega) (by omega)
private def ud3_32 : Vec := f5Fixture 15 32 3
private def ut3_32 : Vec := f5Fixture 16 32 3
private def u3_32 : Vec := f5Fixture 14 32 3
private def uf3_32 : Nat → Bool := streamI 32 p u2_32 ud3_32 ut3_32 u3_32 colsGL
private theorem uc3_32_0 : rangeCheck 0 12 uf3_32 = true := by decide +kernel
private theorem uc3_32_1 : rangeCheck 12 12 uf3_32 = true := by decide +kernel
private theorem uc3_32_2 : rangeCheck 24 9 uf3_32 = true := by decide +kernel
private theorem uc3_32_m_24 : rangeCheck 0 24 uf3_32 = true := concatenate 0 12 12 uc3_32_0 uc3_32_1
private theorem uc3_32_m_33 : rangeCheck 0 33 uf3_32 = true := concatenate 0 24 9 uc3_32_m_24 uc3_32_2
private theorem uh3_32 : StepInput 32 p u2_32 ud3_32 ut3_32 u3_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_32_m_33 (by omega) (by omega)
private def ud4_32 : Vec := f5Fixture 15 32 4
private def ut4_32 : Vec := f5Fixture 16 32 4
private def u4_32 : Vec := f5Fixture 14 32 4
private def uf4_32 : Nat → Bool := streamI 32 p u3_32 ud4_32 ut4_32 u4_32 colsGL
private theorem uc4_32_0 : rangeCheck 0 12 uf4_32 = true := by decide +kernel
private theorem uc4_32_1 : rangeCheck 12 12 uf4_32 = true := by decide +kernel
private theorem uc4_32_2 : rangeCheck 24 9 uf4_32 = true := by decide +kernel
private theorem uc4_32_m_24 : rangeCheck 0 24 uf4_32 = true := concatenate 0 12 12 uc4_32_0 uc4_32_1
private theorem uc4_32_m_33 : rangeCheck 0 33 uf4_32 = true := concatenate 0 24 9 uc4_32_m_24 uc4_32_2
private theorem uh4_32 : StepInput 32 p u3_32 ud4_32 ut4_32 u4_32 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_32_m_33 (by omega) (by omega)
private def ud5_32 : Vec := f5Fixture 15 32 5
private def ut5_32 : Vec := f5Fixture 16 32 5
private def u5_32 : Vec := f5Fixture 14 32 5
private def uf5_32 : Nat → Bool := streamI 32 p u4_32 ud5_32 ut5_32 u5_32 cols0
private theorem uc5_32_0 : rangeCheck 0 12 uf5_32 = true := by decide +kernel
private theorem uc5_32_1 : rangeCheck 12 12 uf5_32 = true := by decide +kernel
private theorem uc5_32_2 : rangeCheck 24 9 uf5_32 = true := by decide +kernel
private theorem uc5_32_m_24 : rangeCheck 0 24 uf5_32 = true := concatenate 0 12 12 uc5_32_0 uc5_32_1
private theorem uc5_32_m_33 : rangeCheck 0 33 uf5_32 = true := concatenate 0 24 9 uc5_32_m_24 uc5_32_2
private theorem uh5_32 : StepInput 32 p u4_32 ud5_32 ut5_32 u5_32 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_32_m_33 (by omega) (by omega)
private def usums_32 : Vec := f5Fixture 17 32 0
private theorem urr_32_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_32 usums_32) = true := by decide +kernel
private theorem urr_32_1 : rangeCheck 24 9 (fun z => rootRowOK z a u5_32 usums_32) = true := by decide +kernel
private theorem urr_32_m_33 : rangeCheck 0 33 (fun z => rootRowOK z a u5_32 usums_32) = true := concatenate 0 24 9 urr_32_0 urr_32_1
private theorem uroot_32 : rootRaw 32 p a u5_32 = 51965140874323688038430234100838991939005245313836286 := by
  rw [root_rows 32 p a u5_32 usums_32 (fun z hz => checked_range urr_32_m_33 (by omega) (by omega))]; decide +kernel
theorem upper6_32 : f5InUpper6 32 = f5PredUp6 32 := by
  have ok := setup67.down (by decide : 32 ≤ 67)
  have hp : WeightsCorrect 32 (bins 16 32) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 32 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 32 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 32 u0_32 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_32_m_33 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 32 ≤ 113) _ _ p u0_32 ud1_32 ut1_32 u1_32 colsGL hp hkGL uh1_32,
      mat_step (by decide : 32 ≤ 113) _ _ p u1_32 ud2_32 ut2_32 u2_32 colsGL hp hkGL uh2_32,
      mat_step (by decide : 32 ≤ 113) _ _ p u2_32 ud3_32 ut3_32 u3_32 colsGL hp hkGL uh3_32,
      mat_step (by decide : 32 ≤ 113) _ _ p u3_32 ud4_32 ut4_32 u4_32 colsGL hp hkGL uh4_32,
      mat_step (by decide : 32 ≤ 113) _ _ p u4_32 ud5_32 ut5_32 u5_32 cols0 hp hk0 uh5_32]
  exact ((root_correct p a u5_32 ok.weights ok.initial).trans uroot_32).trans (by decide +kernel)
end Q32

section Q33
private def s0_33 : Vec := f5Fixture 10 33 0
private theorem st_33_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_33.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_33_1 : rangeCheck 24 10 (fun z => fastStartOK z (s0_33.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_33_m_34 : rangeCheck 0 34 (fun z => fastStartOK z (s0_33.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 10 st_33_0 st_33_1
private def d1_33 : Vec := f5Fixture 11 33 1
private def t1_33 : Vec := f5Fixture 12 33 1
private def s1_33 : Vec := f5Fixture 10 33 1
private def f1_33 : Nat → Bool := streamI 33 p s0_33 d1_33 t1_33 s1_33 colsGL
private theorem c1_33_0 : rangeCheck 0 12 f1_33 = true := by decide +kernel
private theorem c1_33_1 : rangeCheck 12 12 f1_33 = true := by decide +kernel
private theorem c1_33_2 : rangeCheck 24 10 f1_33 = true := by decide +kernel
private theorem c1_33_m_24 : rangeCheck 0 24 f1_33 = true := concatenate 0 12 12 c1_33_0 c1_33_1
private theorem c1_33_m_34 : rangeCheck 0 34 f1_33 = true := concatenate 0 24 10 c1_33_m_24 c1_33_2
private theorem h1_33 : StepInput 33 p s0_33 d1_33 t1_33 s1_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_33_m_34 (by omega) (by omega)
private def d2_33 : Vec := f5Fixture 11 33 2
private def t2_33 : Vec := f5Fixture 12 33 2
private def s2_33 : Vec := f5Fixture 10 33 2
private def f2_33 : Nat → Bool := streamI 33 p s1_33 d2_33 t2_33 s2_33 colsGL
private theorem c2_33_0 : rangeCheck 0 12 f2_33 = true := by decide +kernel
private theorem c2_33_1 : rangeCheck 12 12 f2_33 = true := by decide +kernel
private theorem c2_33_2 : rangeCheck 24 10 f2_33 = true := by decide +kernel
private theorem c2_33_m_24 : rangeCheck 0 24 f2_33 = true := concatenate 0 12 12 c2_33_0 c2_33_1
private theorem c2_33_m_34 : rangeCheck 0 34 f2_33 = true := concatenate 0 24 10 c2_33_m_24 c2_33_2
private theorem h2_33 : StepInput 33 p s1_33 d2_33 t2_33 s2_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_33_m_34 (by omega) (by omega)
private def d3_33 : Vec := f5Fixture 11 33 3
private def t3_33 : Vec := f5Fixture 12 33 3
private def s3_33 : Vec := f5Fixture 10 33 3
private def f3_33 : Nat → Bool := streamI 33 p s2_33 d3_33 t3_33 s3_33 colsGL
private theorem c3_33_0 : rangeCheck 0 12 f3_33 = true := by decide +kernel
private theorem c3_33_1 : rangeCheck 12 12 f3_33 = true := by decide +kernel
private theorem c3_33_2 : rangeCheck 24 10 f3_33 = true := by decide +kernel
private theorem c3_33_m_24 : rangeCheck 0 24 f3_33 = true := concatenate 0 12 12 c3_33_0 c3_33_1
private theorem c3_33_m_34 : rangeCheck 0 34 f3_33 = true := concatenate 0 24 10 c3_33_m_24 c3_33_2
private theorem h3_33 : StepInput 33 p s2_33 d3_33 t3_33 s3_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_33_m_34 (by omega) (by omega)
private def d4_33 : Vec := f5Fixture 11 33 4
private def t4_33 : Vec := f5Fixture 12 33 4
private def s4_33 : Vec := f5Fixture 10 33 4
private def f4_33 : Nat → Bool := streamI 33 p s3_33 d4_33 t4_33 s4_33 colsGL
private theorem c4_33_0 : rangeCheck 0 12 f4_33 = true := by decide +kernel
private theorem c4_33_1 : rangeCheck 12 12 f4_33 = true := by decide +kernel
private theorem c4_33_2 : rangeCheck 24 10 f4_33 = true := by decide +kernel
private theorem c4_33_m_24 : rangeCheck 0 24 f4_33 = true := concatenate 0 12 12 c4_33_0 c4_33_1
private theorem c4_33_m_34 : rangeCheck 0 34 f4_33 = true := concatenate 0 24 10 c4_33_m_24 c4_33_2
private theorem h4_33 : StepInput 33 p s3_33 d4_33 t4_33 s4_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_33_m_34 (by omega) (by omega)
private def d5_33 : Vec := f5Fixture 11 33 5
private def t5_33 : Vec := f5Fixture 12 33 5
private def s5_33 : Vec := f5Fixture 10 33 5
private def f5_33 : Nat → Bool := streamI 33 p s4_33 d5_33 t5_33 s5_33 colsGL
private theorem c5_33_0 : rangeCheck 0 12 f5_33 = true := by decide +kernel
private theorem c5_33_1 : rangeCheck 12 12 f5_33 = true := by decide +kernel
private theorem c5_33_2 : rangeCheck 24 10 f5_33 = true := by decide +kernel
private theorem c5_33_m_24 : rangeCheck 0 24 f5_33 = true := concatenate 0 12 12 c5_33_0 c5_33_1
private theorem c5_33_m_34 : rangeCheck 0 34 f5_33 = true := concatenate 0 24 10 c5_33_m_24 c5_33_2
private theorem h5_33 : StepInput 33 p s4_33 d5_33 t5_33 s5_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_33_m_34 (by omega) (by omega)
private def d6_33 : Vec := f5Fixture 11 33 6
private def t6_33 : Vec := f5Fixture 12 33 6
private def s6_33 : Vec := f5Fixture 10 33 6
private def f6_33 : Nat → Bool := streamI 33 p s5_33 d6_33 t6_33 s6_33 colsG
private theorem c6_33_0 : rangeCheck 0 12 f6_33 = true := by decide +kernel
private theorem c6_33_1 : rangeCheck 12 12 f6_33 = true := by decide +kernel
private theorem c6_33_2 : rangeCheck 24 10 f6_33 = true := by decide +kernel
private theorem c6_33_m_24 : rangeCheck 0 24 f6_33 = true := concatenate 0 12 12 c6_33_0 c6_33_1
private theorem c6_33_m_34 : rangeCheck 0 34 f6_33 = true := concatenate 0 24 10 c6_33_m_24 c6_33_2
private theorem h6_33 : StepInput 33 p s5_33 d6_33 t6_33 s6_33 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_33_m_34 (by omega) (by omega)
private def d7_33 : Vec := f5Fixture 11 33 7
private def t7_33 : Vec := f5Fixture 12 33 7
private def s7_33 : Vec := f5Fixture 10 33 7
private def f7_33 : Nat → Bool := streamI 33 p s6_33 d7_33 t7_33 s7_33 colsGL
private theorem c7_33_0 : rangeCheck 0 12 f7_33 = true := by decide +kernel
private theorem c7_33_1 : rangeCheck 12 12 f7_33 = true := by decide +kernel
private theorem c7_33_2 : rangeCheck 24 10 f7_33 = true := by decide +kernel
private theorem c7_33_m_24 : rangeCheck 0 24 f7_33 = true := concatenate 0 12 12 c7_33_0 c7_33_1
private theorem c7_33_m_34 : rangeCheck 0 34 f7_33 = true := concatenate 0 24 10 c7_33_m_24 c7_33_2
private theorem h7_33 : StepInput 33 p s6_33 d7_33 t7_33 s7_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_33_m_34 (by omega) (by omega)
private def d8_33 : Vec := f5Fixture 11 33 8
private def t8_33 : Vec := f5Fixture 12 33 8
private def s8_33 : Vec := f5Fixture 10 33 8
private def f8_33 : Nat → Bool := streamI 33 p s7_33 d8_33 t8_33 s8_33 colsGL
private theorem c8_33_0 : rangeCheck 0 12 f8_33 = true := by decide +kernel
private theorem c8_33_1 : rangeCheck 12 12 f8_33 = true := by decide +kernel
private theorem c8_33_2 : rangeCheck 24 10 f8_33 = true := by decide +kernel
private theorem c8_33_m_24 : rangeCheck 0 24 f8_33 = true := concatenate 0 12 12 c8_33_0 c8_33_1
private theorem c8_33_m_34 : rangeCheck 0 34 f8_33 = true := concatenate 0 24 10 c8_33_m_24 c8_33_2
private theorem h8_33 : StepInput 33 p s7_33 d8_33 t8_33 s8_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_33_m_34 (by omega) (by omega)
private def d9_33 : Vec := f5Fixture 11 33 9
private def t9_33 : Vec := f5Fixture 12 33 9
private def s9_33 : Vec := f5Fixture 10 33 9
private def f9_33 : Nat → Bool := streamI 33 p s8_33 d9_33 t9_33 s9_33 colsGL
private theorem c9_33_0 : rangeCheck 0 12 f9_33 = true := by decide +kernel
private theorem c9_33_1 : rangeCheck 12 12 f9_33 = true := by decide +kernel
private theorem c9_33_2 : rangeCheck 24 10 f9_33 = true := by decide +kernel
private theorem c9_33_m_24 : rangeCheck 0 24 f9_33 = true := concatenate 0 12 12 c9_33_0 c9_33_1
private theorem c9_33_m_34 : rangeCheck 0 34 f9_33 = true := concatenate 0 24 10 c9_33_m_24 c9_33_2
private theorem h9_33 : StepInput 33 p s8_33 d9_33 t9_33 s9_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_33_m_34 (by omega) (by omega)
private def d10_33 : Vec := f5Fixture 11 33 10
private def t10_33 : Vec := f5Fixture 12 33 10
private def s10_33 : Vec := f5Fixture 10 33 10
private def f10_33 : Nat → Bool := streamI 33 p s9_33 d10_33 t10_33 s10_33 colsGL
private theorem c10_33_0 : rangeCheck 0 12 f10_33 = true := by decide +kernel
private theorem c10_33_1 : rangeCheck 12 12 f10_33 = true := by decide +kernel
private theorem c10_33_2 : rangeCheck 24 10 f10_33 = true := by decide +kernel
private theorem c10_33_m_24 : rangeCheck 0 24 f10_33 = true := concatenate 0 12 12 c10_33_0 c10_33_1
private theorem c10_33_m_34 : rangeCheck 0 34 f10_33 = true := concatenate 0 24 10 c10_33_m_24 c10_33_2
private theorem h10_33 : StepInput 33 p s9_33 d10_33 t10_33 s10_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_33_m_34 (by omega) (by omega)
private def d11_33 : Vec := f5Fixture 11 33 11
private def t11_33 : Vec := f5Fixture 12 33 11
private def s11_33 : Vec := f5Fixture 10 33 11
private def f11_33 : Nat → Bool := streamI 33 p s10_33 d11_33 t11_33 s11_33 cols0
private theorem c11_33_0 : rangeCheck 0 12 f11_33 = true := by decide +kernel
private theorem c11_33_1 : rangeCheck 12 12 f11_33 = true := by decide +kernel
private theorem c11_33_2 : rangeCheck 24 10 f11_33 = true := by decide +kernel
private theorem c11_33_m_24 : rangeCheck 0 24 f11_33 = true := concatenate 0 12 12 c11_33_0 c11_33_1
private theorem c11_33_m_34 : rangeCheck 0 34 f11_33 = true := concatenate 0 24 10 c11_33_m_24 c11_33_2
private theorem h11_33 : StepInput 33 p s10_33 d11_33 t11_33 s11_33 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_33_m_34 (by omega) (by omega)
private def sums_33 : Vec := f5Fixture 13 33 0
private theorem rr_33_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_33 sums_33) = true := by decide +kernel
private theorem rr_33_1 : rangeCheck 24 10 (fun z => rootRowOK z a s11_33 sums_33) = true := by decide +kernel
private theorem rr_33_m_34 : rangeCheck 0 34 (fun z => rootRowOK z a s11_33 sums_33) = true := concatenate 0 24 10 rr_33_0 rr_33_1
private theorem root_33 : rootRaw 33 p a s11_33 = 329822535949205953751625302821531554391 := by
  rw [root_rows 33 p a s11_33 sums_33 (fun z hz => checked_range rr_33_m_34 (by omega) (by omega))]; decide +kernel
private theorem rm_33_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_33.getD z 0)) = true := by decide +kernel
private theorem rm_33_1 : rangeCheck 24 10 (fun z => rowMaxOK z (s5_33.getD z 0)) = true := by decide +kernel
private theorem rm_33_m_34 : rangeCheck 0 34 (fun z => rowMaxOK z (s5_33.getD z 0)) = true := concatenate 0 24 10 rm_33_0 rm_33_1
private theorem lo6val_33 : lower6Raw 33 p s5_33 = f5PredLo6 33 := by decide +kernel
private theorem state5_33 : f5State5 33 = matrix 33 s5_33 := by
  have ok := setup67.down (by decide : 33 ≤ 67)
  have hp : WeightsCorrect 33 (bins 16 33) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 33 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 33 s0_33 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_33_m_34 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 33 ≤ 113) _ _ p s0_33 d1_33 t1_33 s1_33 colsGL hp hkGL h1_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s1_33 d2_33 t2_33 s2_33 colsGL hp hkGL h2_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s2_33 d3_33 t3_33 s3_33 colsGL hp hkGL h3_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s3_33 d4_33 t4_33 s4_33 colsGL hp hkGL h4_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s4_33 d5_33 t5_33 s5_33 colsGL hp hkGL h5_33]
theorem lower6_33 (pick : Nat → Nat) (hpick : ∀ z ≤ 33, pick z ≤ z) :
    round (sum (33 + 1) fun z => read (bins 16 33) 33 z * read (f5State5 33) z (pick z)) ≤ f5PredLo6 33 := by
  have ok := setup67.down (by decide : 33 ≤ 67)
  rw [state5_33]
  exact (lower6_bound p s5_33 ok.weights (fun z hz => checked_range rm_33_m_34 (by omega) (by omega)) pick hpick).trans_eq lo6val_33
theorem replay_33 : f5Inside 33 = f5Predicted 33 := by
  have ok := setup67.down (by decide : 33 ≤ 67)
  have hp : WeightsCorrect 33 (bins 16 33) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 33 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 33 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 33 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_33]
  rw [mat_step (by decide : 33 ≤ 113) _ _ p s5_33 d6_33 t6_33 s6_33 colsG hp hkG h6_33]; simp only [iterate]
  rw [mat_step (by decide : 33 ≤ 113) _ _ p s6_33 d7_33 t7_33 s7_33 colsGL hp hkGL h7_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s7_33 d8_33 t8_33 s8_33 colsGL hp hkGL h8_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s8_33 d9_33 t9_33 s9_33 colsGL hp hkGL h9_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s9_33 d10_33 t10_33 s10_33 colsGL hp hkGL h10_33,
      mat_step (by decide : 33 ≤ 113) _ _ p s10_33 d11_33 t11_33 s11_33 cols0 hp hk0 h11_33]
  exact ((root_correct p a s11_33 ok.weights ok.initial).trans root_33).trans (by decide +kernel)
private def u0_33 : Vec := f5Fixture 14 33 0
private theorem ust_33_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_33.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_33_1 : rangeCheck 24 10 (fun z => fastStartOK z (u0_33.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_33_m_34 : rangeCheck 0 34 (fun z => fastStartOK z (u0_33.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 10 ust_33_0 ust_33_1
private def ud1_33 : Vec := f5Fixture 15 33 1
private def ut1_33 : Vec := f5Fixture 16 33 1
private def u1_33 : Vec := f5Fixture 14 33 1
private def uf1_33 : Nat → Bool := streamI 33 p u0_33 ud1_33 ut1_33 u1_33 colsGL
private theorem uc1_33_0 : rangeCheck 0 12 uf1_33 = true := by decide +kernel
private theorem uc1_33_1 : rangeCheck 12 12 uf1_33 = true := by decide +kernel
private theorem uc1_33_2 : rangeCheck 24 10 uf1_33 = true := by decide +kernel
private theorem uc1_33_m_24 : rangeCheck 0 24 uf1_33 = true := concatenate 0 12 12 uc1_33_0 uc1_33_1
private theorem uc1_33_m_34 : rangeCheck 0 34 uf1_33 = true := concatenate 0 24 10 uc1_33_m_24 uc1_33_2
private theorem uh1_33 : StepInput 33 p u0_33 ud1_33 ut1_33 u1_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_33_m_34 (by omega) (by omega)
private def ud2_33 : Vec := f5Fixture 15 33 2
private def ut2_33 : Vec := f5Fixture 16 33 2
private def u2_33 : Vec := f5Fixture 14 33 2
private def uf2_33 : Nat → Bool := streamI 33 p u1_33 ud2_33 ut2_33 u2_33 colsGL
private theorem uc2_33_0 : rangeCheck 0 12 uf2_33 = true := by decide +kernel
private theorem uc2_33_1 : rangeCheck 12 12 uf2_33 = true := by decide +kernel
private theorem uc2_33_2 : rangeCheck 24 10 uf2_33 = true := by decide +kernel
private theorem uc2_33_m_24 : rangeCheck 0 24 uf2_33 = true := concatenate 0 12 12 uc2_33_0 uc2_33_1
private theorem uc2_33_m_34 : rangeCheck 0 34 uf2_33 = true := concatenate 0 24 10 uc2_33_m_24 uc2_33_2
private theorem uh2_33 : StepInput 33 p u1_33 ud2_33 ut2_33 u2_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_33_m_34 (by omega) (by omega)
private def ud3_33 : Vec := f5Fixture 15 33 3
private def ut3_33 : Vec := f5Fixture 16 33 3
private def u3_33 : Vec := f5Fixture 14 33 3
private def uf3_33 : Nat → Bool := streamI 33 p u2_33 ud3_33 ut3_33 u3_33 colsGL
private theorem uc3_33_0 : rangeCheck 0 12 uf3_33 = true := by decide +kernel
private theorem uc3_33_1 : rangeCheck 12 12 uf3_33 = true := by decide +kernel
private theorem uc3_33_2 : rangeCheck 24 10 uf3_33 = true := by decide +kernel
private theorem uc3_33_m_24 : rangeCheck 0 24 uf3_33 = true := concatenate 0 12 12 uc3_33_0 uc3_33_1
private theorem uc3_33_m_34 : rangeCheck 0 34 uf3_33 = true := concatenate 0 24 10 uc3_33_m_24 uc3_33_2
private theorem uh3_33 : StepInput 33 p u2_33 ud3_33 ut3_33 u3_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_33_m_34 (by omega) (by omega)
private def ud4_33 : Vec := f5Fixture 15 33 4
private def ut4_33 : Vec := f5Fixture 16 33 4
private def u4_33 : Vec := f5Fixture 14 33 4
private def uf4_33 : Nat → Bool := streamI 33 p u3_33 ud4_33 ut4_33 u4_33 colsGL
private theorem uc4_33_0 : rangeCheck 0 12 uf4_33 = true := by decide +kernel
private theorem uc4_33_1 : rangeCheck 12 12 uf4_33 = true := by decide +kernel
private theorem uc4_33_2 : rangeCheck 24 10 uf4_33 = true := by decide +kernel
private theorem uc4_33_m_24 : rangeCheck 0 24 uf4_33 = true := concatenate 0 12 12 uc4_33_0 uc4_33_1
private theorem uc4_33_m_34 : rangeCheck 0 34 uf4_33 = true := concatenate 0 24 10 uc4_33_m_24 uc4_33_2
private theorem uh4_33 : StepInput 33 p u3_33 ud4_33 ut4_33 u4_33 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_33_m_34 (by omega) (by omega)
private def ud5_33 : Vec := f5Fixture 15 33 5
private def ut5_33 : Vec := f5Fixture 16 33 5
private def u5_33 : Vec := f5Fixture 14 33 5
private def uf5_33 : Nat → Bool := streamI 33 p u4_33 ud5_33 ut5_33 u5_33 cols0
private theorem uc5_33_0 : rangeCheck 0 12 uf5_33 = true := by decide +kernel
private theorem uc5_33_1 : rangeCheck 12 12 uf5_33 = true := by decide +kernel
private theorem uc5_33_2 : rangeCheck 24 10 uf5_33 = true := by decide +kernel
private theorem uc5_33_m_24 : rangeCheck 0 24 uf5_33 = true := concatenate 0 12 12 uc5_33_0 uc5_33_1
private theorem uc5_33_m_34 : rangeCheck 0 34 uf5_33 = true := concatenate 0 24 10 uc5_33_m_24 uc5_33_2
private theorem uh5_33 : StepInput 33 p u4_33 ud5_33 ut5_33 u5_33 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_33_m_34 (by omega) (by omega)
private def usums_33 : Vec := f5Fixture 17 33 0
private theorem urr_33_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_33 usums_33) = true := by decide +kernel
private theorem urr_33_1 : rangeCheck 24 10 (fun z => rootRowOK z a u5_33 usums_33) = true := by decide +kernel
private theorem urr_33_m_34 : rangeCheck 0 34 (fun z => rootRowOK z a u5_33 usums_33) = true := concatenate 0 24 10 urr_33_0 urr_33_1
private theorem uroot_33 : rootRaw 33 p a u5_33 = 65264773484126497871952359844962820085880926912084688 := by
  rw [root_rows 33 p a u5_33 usums_33 (fun z hz => checked_range urr_33_m_34 (by omega) (by omega))]; decide +kernel
theorem upper6_33 : f5InUpper6 33 = f5PredUp6 33 := by
  have ok := setup67.down (by decide : 33 ≤ 67)
  have hp : WeightsCorrect 33 (bins 16 33) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 33 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 33 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 33 u0_33 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_33_m_34 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 33 ≤ 113) _ _ p u0_33 ud1_33 ut1_33 u1_33 colsGL hp hkGL uh1_33,
      mat_step (by decide : 33 ≤ 113) _ _ p u1_33 ud2_33 ut2_33 u2_33 colsGL hp hkGL uh2_33,
      mat_step (by decide : 33 ≤ 113) _ _ p u2_33 ud3_33 ut3_33 u3_33 colsGL hp hkGL uh3_33,
      mat_step (by decide : 33 ≤ 113) _ _ p u3_33 ud4_33 ut4_33 u4_33 colsGL hp hkGL uh4_33,
      mat_step (by decide : 33 ≤ 113) _ _ p u4_33 ud5_33 ut5_33 u5_33 cols0 hp hk0 uh5_33]
  exact ((root_correct p a u5_33 ok.weights ok.initial).trans uroot_33).trans (by decide +kernel)
end Q33

section Q34
private def s0_34 : Vec := f5Fixture 10 34 0
private theorem st_34_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_34.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_34_1 : rangeCheck 24 11 (fun z => fastStartOK z (s0_34.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_34_m_35 : rangeCheck 0 35 (fun z => fastStartOK z (s0_34.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 11 st_34_0 st_34_1
private def d1_34 : Vec := f5Fixture 11 34 1
private def t1_34 : Vec := f5Fixture 12 34 1
private def s1_34 : Vec := f5Fixture 10 34 1
private def f1_34 : Nat → Bool := streamI 34 p s0_34 d1_34 t1_34 s1_34 colsGL
private theorem c1_34_0 : rangeCheck 0 12 f1_34 = true := by decide +kernel
private theorem c1_34_1 : rangeCheck 12 12 f1_34 = true := by decide +kernel
private theorem c1_34_2 : rangeCheck 24 11 f1_34 = true := by decide +kernel
private theorem c1_34_m_24 : rangeCheck 0 24 f1_34 = true := concatenate 0 12 12 c1_34_0 c1_34_1
private theorem c1_34_m_35 : rangeCheck 0 35 f1_34 = true := concatenate 0 24 11 c1_34_m_24 c1_34_2
private theorem h1_34 : StepInput 34 p s0_34 d1_34 t1_34 s1_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_34_m_35 (by omega) (by omega)
private def d2_34 : Vec := f5Fixture 11 34 2
private def t2_34 : Vec := f5Fixture 12 34 2
private def s2_34 : Vec := f5Fixture 10 34 2
private def f2_34 : Nat → Bool := streamI 34 p s1_34 d2_34 t2_34 s2_34 colsGL
private theorem c2_34_0 : rangeCheck 0 12 f2_34 = true := by decide +kernel
private theorem c2_34_1 : rangeCheck 12 12 f2_34 = true := by decide +kernel
private theorem c2_34_2 : rangeCheck 24 11 f2_34 = true := by decide +kernel
private theorem c2_34_m_24 : rangeCheck 0 24 f2_34 = true := concatenate 0 12 12 c2_34_0 c2_34_1
private theorem c2_34_m_35 : rangeCheck 0 35 f2_34 = true := concatenate 0 24 11 c2_34_m_24 c2_34_2
private theorem h2_34 : StepInput 34 p s1_34 d2_34 t2_34 s2_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_34_m_35 (by omega) (by omega)
private def d3_34 : Vec := f5Fixture 11 34 3
private def t3_34 : Vec := f5Fixture 12 34 3
private def s3_34 : Vec := f5Fixture 10 34 3
private def f3_34 : Nat → Bool := streamI 34 p s2_34 d3_34 t3_34 s3_34 colsGL
private theorem c3_34_0 : rangeCheck 0 12 f3_34 = true := by decide +kernel
private theorem c3_34_1 : rangeCheck 12 12 f3_34 = true := by decide +kernel
private theorem c3_34_2 : rangeCheck 24 11 f3_34 = true := by decide +kernel
private theorem c3_34_m_24 : rangeCheck 0 24 f3_34 = true := concatenate 0 12 12 c3_34_0 c3_34_1
private theorem c3_34_m_35 : rangeCheck 0 35 f3_34 = true := concatenate 0 24 11 c3_34_m_24 c3_34_2
private theorem h3_34 : StepInput 34 p s2_34 d3_34 t3_34 s3_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_34_m_35 (by omega) (by omega)
private def d4_34 : Vec := f5Fixture 11 34 4
private def t4_34 : Vec := f5Fixture 12 34 4
private def s4_34 : Vec := f5Fixture 10 34 4
private def f4_34 : Nat → Bool := streamI 34 p s3_34 d4_34 t4_34 s4_34 colsGL
private theorem c4_34_0 : rangeCheck 0 12 f4_34 = true := by decide +kernel
private theorem c4_34_1 : rangeCheck 12 12 f4_34 = true := by decide +kernel
private theorem c4_34_2 : rangeCheck 24 11 f4_34 = true := by decide +kernel
private theorem c4_34_m_24 : rangeCheck 0 24 f4_34 = true := concatenate 0 12 12 c4_34_0 c4_34_1
private theorem c4_34_m_35 : rangeCheck 0 35 f4_34 = true := concatenate 0 24 11 c4_34_m_24 c4_34_2
private theorem h4_34 : StepInput 34 p s3_34 d4_34 t4_34 s4_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_34_m_35 (by omega) (by omega)
private def d5_34 : Vec := f5Fixture 11 34 5
private def t5_34 : Vec := f5Fixture 12 34 5
private def s5_34 : Vec := f5Fixture 10 34 5
private def f5_34 : Nat → Bool := streamI 34 p s4_34 d5_34 t5_34 s5_34 colsGL
private theorem c5_34_0 : rangeCheck 0 12 f5_34 = true := by decide +kernel
private theorem c5_34_1 : rangeCheck 12 12 f5_34 = true := by decide +kernel
private theorem c5_34_2 : rangeCheck 24 11 f5_34 = true := by decide +kernel
private theorem c5_34_m_24 : rangeCheck 0 24 f5_34 = true := concatenate 0 12 12 c5_34_0 c5_34_1
private theorem c5_34_m_35 : rangeCheck 0 35 f5_34 = true := concatenate 0 24 11 c5_34_m_24 c5_34_2
private theorem h5_34 : StepInput 34 p s4_34 d5_34 t5_34 s5_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_34_m_35 (by omega) (by omega)
private def d6_34 : Vec := f5Fixture 11 34 6
private def t6_34 : Vec := f5Fixture 12 34 6
private def s6_34 : Vec := f5Fixture 10 34 6
private def f6_34 : Nat → Bool := streamI 34 p s5_34 d6_34 t6_34 s6_34 colsG
private theorem c6_34_0 : rangeCheck 0 12 f6_34 = true := by decide +kernel
private theorem c6_34_1 : rangeCheck 12 12 f6_34 = true := by decide +kernel
private theorem c6_34_2 : rangeCheck 24 11 f6_34 = true := by decide +kernel
private theorem c6_34_m_24 : rangeCheck 0 24 f6_34 = true := concatenate 0 12 12 c6_34_0 c6_34_1
private theorem c6_34_m_35 : rangeCheck 0 35 f6_34 = true := concatenate 0 24 11 c6_34_m_24 c6_34_2
private theorem h6_34 : StepInput 34 p s5_34 d6_34 t6_34 s6_34 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_34_m_35 (by omega) (by omega)
private def d7_34 : Vec := f5Fixture 11 34 7
private def t7_34 : Vec := f5Fixture 12 34 7
private def s7_34 : Vec := f5Fixture 10 34 7
private def f7_34 : Nat → Bool := streamI 34 p s6_34 d7_34 t7_34 s7_34 colsGL
private theorem c7_34_0 : rangeCheck 0 12 f7_34 = true := by decide +kernel
private theorem c7_34_1 : rangeCheck 12 12 f7_34 = true := by decide +kernel
private theorem c7_34_2 : rangeCheck 24 11 f7_34 = true := by decide +kernel
private theorem c7_34_m_24 : rangeCheck 0 24 f7_34 = true := concatenate 0 12 12 c7_34_0 c7_34_1
private theorem c7_34_m_35 : rangeCheck 0 35 f7_34 = true := concatenate 0 24 11 c7_34_m_24 c7_34_2
private theorem h7_34 : StepInput 34 p s6_34 d7_34 t7_34 s7_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_34_m_35 (by omega) (by omega)
private def d8_34 : Vec := f5Fixture 11 34 8
private def t8_34 : Vec := f5Fixture 12 34 8
private def s8_34 : Vec := f5Fixture 10 34 8
private def f8_34 : Nat → Bool := streamI 34 p s7_34 d8_34 t8_34 s8_34 colsGL
private theorem c8_34_0 : rangeCheck 0 12 f8_34 = true := by decide +kernel
private theorem c8_34_1 : rangeCheck 12 12 f8_34 = true := by decide +kernel
private theorem c8_34_2 : rangeCheck 24 11 f8_34 = true := by decide +kernel
private theorem c8_34_m_24 : rangeCheck 0 24 f8_34 = true := concatenate 0 12 12 c8_34_0 c8_34_1
private theorem c8_34_m_35 : rangeCheck 0 35 f8_34 = true := concatenate 0 24 11 c8_34_m_24 c8_34_2
private theorem h8_34 : StepInput 34 p s7_34 d8_34 t8_34 s8_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_34_m_35 (by omega) (by omega)
private def d9_34 : Vec := f5Fixture 11 34 9
private def t9_34 : Vec := f5Fixture 12 34 9
private def s9_34 : Vec := f5Fixture 10 34 9
private def f9_34 : Nat → Bool := streamI 34 p s8_34 d9_34 t9_34 s9_34 colsGL
private theorem c9_34_0 : rangeCheck 0 12 f9_34 = true := by decide +kernel
private theorem c9_34_1 : rangeCheck 12 12 f9_34 = true := by decide +kernel
private theorem c9_34_2 : rangeCheck 24 11 f9_34 = true := by decide +kernel
private theorem c9_34_m_24 : rangeCheck 0 24 f9_34 = true := concatenate 0 12 12 c9_34_0 c9_34_1
private theorem c9_34_m_35 : rangeCheck 0 35 f9_34 = true := concatenate 0 24 11 c9_34_m_24 c9_34_2
private theorem h9_34 : StepInput 34 p s8_34 d9_34 t9_34 s9_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_34_m_35 (by omega) (by omega)
private def d10_34 : Vec := f5Fixture 11 34 10
private def t10_34 : Vec := f5Fixture 12 34 10
private def s10_34 : Vec := f5Fixture 10 34 10
private def f10_34 : Nat → Bool := streamI 34 p s9_34 d10_34 t10_34 s10_34 colsGL
private theorem c10_34_0 : rangeCheck 0 12 f10_34 = true := by decide +kernel
private theorem c10_34_1 : rangeCheck 12 12 f10_34 = true := by decide +kernel
private theorem c10_34_2 : rangeCheck 24 11 f10_34 = true := by decide +kernel
private theorem c10_34_m_24 : rangeCheck 0 24 f10_34 = true := concatenate 0 12 12 c10_34_0 c10_34_1
private theorem c10_34_m_35 : rangeCheck 0 35 f10_34 = true := concatenate 0 24 11 c10_34_m_24 c10_34_2
private theorem h10_34 : StepInput 34 p s9_34 d10_34 t10_34 s10_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_34_m_35 (by omega) (by omega)
private def d11_34 : Vec := f5Fixture 11 34 11
private def t11_34 : Vec := f5Fixture 12 34 11
private def s11_34 : Vec := f5Fixture 10 34 11
private def f11_34 : Nat → Bool := streamI 34 p s10_34 d11_34 t11_34 s11_34 cols0
private theorem c11_34_0 : rangeCheck 0 12 f11_34 = true := by decide +kernel
private theorem c11_34_1 : rangeCheck 12 12 f11_34 = true := by decide +kernel
private theorem c11_34_2 : rangeCheck 24 11 f11_34 = true := by decide +kernel
private theorem c11_34_m_24 : rangeCheck 0 24 f11_34 = true := concatenate 0 12 12 c11_34_0 c11_34_1
private theorem c11_34_m_35 : rangeCheck 0 35 f11_34 = true := concatenate 0 24 11 c11_34_m_24 c11_34_2
private theorem h11_34 : StepInput 34 p s10_34 d11_34 t11_34 s11_34 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_34_m_35 (by omega) (by omega)
private def sums_34 : Vec := f5Fixture 13 34 0
private theorem rr_34_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_34 sums_34) = true := by decide +kernel
private theorem rr_34_1 : rangeCheck 24 11 (fun z => rootRowOK z a s11_34 sums_34) = true := by decide +kernel
private theorem rr_34_m_35 : rangeCheck 0 35 (fun z => rootRowOK z a s11_34 sums_34) = true := concatenate 0 24 11 rr_34_0 rr_34_1
private theorem root_34 : rootRaw 34 p a s11_34 = 499919805071455985245984064923473299011 := by
  rw [root_rows 34 p a s11_34 sums_34 (fun z hz => checked_range rr_34_m_35 (by omega) (by omega))]; decide +kernel
private theorem rm_34_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_34.getD z 0)) = true := by decide +kernel
private theorem rm_34_1 : rangeCheck 24 11 (fun z => rowMaxOK z (s5_34.getD z 0)) = true := by decide +kernel
private theorem rm_34_m_35 : rangeCheck 0 35 (fun z => rowMaxOK z (s5_34.getD z 0)) = true := concatenate 0 24 11 rm_34_0 rm_34_1
private theorem lo6val_34 : lower6Raw 34 p s5_34 = f5PredLo6 34 := by decide +kernel
private theorem state5_34 : f5State5 34 = matrix 34 s5_34 := by
  have ok := setup67.down (by decide : 34 ≤ 67)
  have hp : WeightsCorrect 34 (bins 16 34) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 34 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 34 s0_34 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_34_m_35 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 34 ≤ 113) _ _ p s0_34 d1_34 t1_34 s1_34 colsGL hp hkGL h1_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s1_34 d2_34 t2_34 s2_34 colsGL hp hkGL h2_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s2_34 d3_34 t3_34 s3_34 colsGL hp hkGL h3_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s3_34 d4_34 t4_34 s4_34 colsGL hp hkGL h4_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s4_34 d5_34 t5_34 s5_34 colsGL hp hkGL h5_34]
theorem lower6_34 (pick : Nat → Nat) (hpick : ∀ z ≤ 34, pick z ≤ z) :
    round (sum (34 + 1) fun z => read (bins 16 34) 34 z * read (f5State5 34) z (pick z)) ≤ f5PredLo6 34 := by
  have ok := setup67.down (by decide : 34 ≤ 67)
  rw [state5_34]
  exact (lower6_bound p s5_34 ok.weights (fun z hz => checked_range rm_34_m_35 (by omega) (by omega)) pick hpick).trans_eq lo6val_34
theorem replay_34 : f5Inside 34 = f5Predicted 34 := by
  have ok := setup67.down (by decide : 34 ≤ 67)
  have hp : WeightsCorrect 34 (bins 16 34) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 34 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 34 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 34 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_34]
  rw [mat_step (by decide : 34 ≤ 113) _ _ p s5_34 d6_34 t6_34 s6_34 colsG hp hkG h6_34]; simp only [iterate]
  rw [mat_step (by decide : 34 ≤ 113) _ _ p s6_34 d7_34 t7_34 s7_34 colsGL hp hkGL h7_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s7_34 d8_34 t8_34 s8_34 colsGL hp hkGL h8_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s8_34 d9_34 t9_34 s9_34 colsGL hp hkGL h9_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s9_34 d10_34 t10_34 s10_34 colsGL hp hkGL h10_34,
      mat_step (by decide : 34 ≤ 113) _ _ p s10_34 d11_34 t11_34 s11_34 cols0 hp hk0 h11_34]
  exact ((root_correct p a s11_34 ok.weights ok.initial).trans root_34).trans (by decide +kernel)
private def u0_34 : Vec := f5Fixture 14 34 0
private theorem ust_34_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_34.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_34_1 : rangeCheck 24 11 (fun z => fastStartOK z (u0_34.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_34_m_35 : rangeCheck 0 35 (fun z => fastStartOK z (u0_34.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 11 ust_34_0 ust_34_1
private def ud1_34 : Vec := f5Fixture 15 34 1
private def ut1_34 : Vec := f5Fixture 16 34 1
private def u1_34 : Vec := f5Fixture 14 34 1
private def uf1_34 : Nat → Bool := streamI 34 p u0_34 ud1_34 ut1_34 u1_34 colsGL
private theorem uc1_34_0 : rangeCheck 0 12 uf1_34 = true := by decide +kernel
private theorem uc1_34_1 : rangeCheck 12 12 uf1_34 = true := by decide +kernel
private theorem uc1_34_2 : rangeCheck 24 11 uf1_34 = true := by decide +kernel
private theorem uc1_34_m_24 : rangeCheck 0 24 uf1_34 = true := concatenate 0 12 12 uc1_34_0 uc1_34_1
private theorem uc1_34_m_35 : rangeCheck 0 35 uf1_34 = true := concatenate 0 24 11 uc1_34_m_24 uc1_34_2
private theorem uh1_34 : StepInput 34 p u0_34 ud1_34 ut1_34 u1_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_34_m_35 (by omega) (by omega)
private def ud2_34 : Vec := f5Fixture 15 34 2
private def ut2_34 : Vec := f5Fixture 16 34 2
private def u2_34 : Vec := f5Fixture 14 34 2
private def uf2_34 : Nat → Bool := streamI 34 p u1_34 ud2_34 ut2_34 u2_34 colsGL
private theorem uc2_34_0 : rangeCheck 0 12 uf2_34 = true := by decide +kernel
private theorem uc2_34_1 : rangeCheck 12 12 uf2_34 = true := by decide +kernel
private theorem uc2_34_2 : rangeCheck 24 11 uf2_34 = true := by decide +kernel
private theorem uc2_34_m_24 : rangeCheck 0 24 uf2_34 = true := concatenate 0 12 12 uc2_34_0 uc2_34_1
private theorem uc2_34_m_35 : rangeCheck 0 35 uf2_34 = true := concatenate 0 24 11 uc2_34_m_24 uc2_34_2
private theorem uh2_34 : StepInput 34 p u1_34 ud2_34 ut2_34 u2_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_34_m_35 (by omega) (by omega)
private def ud3_34 : Vec := f5Fixture 15 34 3
private def ut3_34 : Vec := f5Fixture 16 34 3
private def u3_34 : Vec := f5Fixture 14 34 3
private def uf3_34 : Nat → Bool := streamI 34 p u2_34 ud3_34 ut3_34 u3_34 colsGL
private theorem uc3_34_0 : rangeCheck 0 12 uf3_34 = true := by decide +kernel
private theorem uc3_34_1 : rangeCheck 12 12 uf3_34 = true := by decide +kernel
private theorem uc3_34_2 : rangeCheck 24 11 uf3_34 = true := by decide +kernel
private theorem uc3_34_m_24 : rangeCheck 0 24 uf3_34 = true := concatenate 0 12 12 uc3_34_0 uc3_34_1
private theorem uc3_34_m_35 : rangeCheck 0 35 uf3_34 = true := concatenate 0 24 11 uc3_34_m_24 uc3_34_2
private theorem uh3_34 : StepInput 34 p u2_34 ud3_34 ut3_34 u3_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_34_m_35 (by omega) (by omega)
private def ud4_34 : Vec := f5Fixture 15 34 4
private def ut4_34 : Vec := f5Fixture 16 34 4
private def u4_34 : Vec := f5Fixture 14 34 4
private def uf4_34 : Nat → Bool := streamI 34 p u3_34 ud4_34 ut4_34 u4_34 colsGL
private theorem uc4_34_0 : rangeCheck 0 12 uf4_34 = true := by decide +kernel
private theorem uc4_34_1 : rangeCheck 12 12 uf4_34 = true := by decide +kernel
private theorem uc4_34_2 : rangeCheck 24 11 uf4_34 = true := by decide +kernel
private theorem uc4_34_m_24 : rangeCheck 0 24 uf4_34 = true := concatenate 0 12 12 uc4_34_0 uc4_34_1
private theorem uc4_34_m_35 : rangeCheck 0 35 uf4_34 = true := concatenate 0 24 11 uc4_34_m_24 uc4_34_2
private theorem uh4_34 : StepInput 34 p u3_34 ud4_34 ut4_34 u4_34 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_34_m_35 (by omega) (by omega)
private def ud5_34 : Vec := f5Fixture 15 34 5
private def ut5_34 : Vec := f5Fixture 16 34 5
private def u5_34 : Vec := f5Fixture 14 34 5
private def uf5_34 : Nat → Bool := streamI 34 p u4_34 ud5_34 ut5_34 u5_34 cols0
private theorem uc5_34_0 : rangeCheck 0 12 uf5_34 = true := by decide +kernel
private theorem uc5_34_1 : rangeCheck 12 12 uf5_34 = true := by decide +kernel
private theorem uc5_34_2 : rangeCheck 24 11 uf5_34 = true := by decide +kernel
private theorem uc5_34_m_24 : rangeCheck 0 24 uf5_34 = true := concatenate 0 12 12 uc5_34_0 uc5_34_1
private theorem uc5_34_m_35 : rangeCheck 0 35 uf5_34 = true := concatenate 0 24 11 uc5_34_m_24 uc5_34_2
private theorem uh5_34 : StepInput 34 p u4_34 ud5_34 ut5_34 u5_34 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_34_m_35 (by omega) (by omega)
private def usums_34 : Vec := f5Fixture 17 34 0
private theorem urr_34_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_34 usums_34) = true := by decide +kernel
private theorem urr_34_1 : rangeCheck 24 11 (fun z => rootRowOK z a u5_34 usums_34) = true := by decide +kernel
private theorem urr_34_m_35 : rangeCheck 0 35 (fun z => rootRowOK z a u5_34 usums_34) = true := concatenate 0 24 11 urr_34_0 urr_34_1
private theorem uroot_34 : rootRaw 34 p a u5_34 = 81546905854807224713351468257241389942333435359192262 := by
  rw [root_rows 34 p a u5_34 usums_34 (fun z hz => checked_range urr_34_m_35 (by omega) (by omega))]; decide +kernel
theorem upper6_34 : f5InUpper6 34 = f5PredUp6 34 := by
  have ok := setup67.down (by decide : 34 ≤ 67)
  have hp : WeightsCorrect 34 (bins 16 34) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 34 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 34 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 34 u0_34 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_34_m_35 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 34 ≤ 113) _ _ p u0_34 ud1_34 ut1_34 u1_34 colsGL hp hkGL uh1_34,
      mat_step (by decide : 34 ≤ 113) _ _ p u1_34 ud2_34 ut2_34 u2_34 colsGL hp hkGL uh2_34,
      mat_step (by decide : 34 ≤ 113) _ _ p u2_34 ud3_34 ut3_34 u3_34 colsGL hp hkGL uh3_34,
      mat_step (by decide : 34 ≤ 113) _ _ p u3_34 ud4_34 ut4_34 u4_34 colsGL hp hkGL uh4_34,
      mat_step (by decide : 34 ≤ 113) _ _ p u4_34 ud5_34 ut5_34 u5_34 cols0 hp hk0 uh5_34]
  exact ((root_correct p a u5_34 ok.weights ok.initial).trans uroot_34).trans (by decide +kernel)
end Q34

section Q35
private def s0_35 : Vec := f5Fixture 10 35 0
private theorem st_35_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_35.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_35_1 : rangeCheck 24 12 (fun z => fastStartOK z (s0_35.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_35_m_36 : rangeCheck 0 36 (fun z => fastStartOK z (s0_35.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 12 st_35_0 st_35_1
private def d1_35 : Vec := f5Fixture 11 35 1
private def t1_35 : Vec := f5Fixture 12 35 1
private def s1_35 : Vec := f5Fixture 10 35 1
private def f1_35 : Nat → Bool := streamI 35 p s0_35 d1_35 t1_35 s1_35 colsGL
private theorem c1_35_0 : rangeCheck 0 12 f1_35 = true := by decide +kernel
private theorem c1_35_1 : rangeCheck 12 12 f1_35 = true := by decide +kernel
private theorem c1_35_2 : rangeCheck 24 12 f1_35 = true := by decide +kernel
private theorem c1_35_m_24 : rangeCheck 0 24 f1_35 = true := concatenate 0 12 12 c1_35_0 c1_35_1
private theorem c1_35_m_36 : rangeCheck 0 36 f1_35 = true := concatenate 0 24 12 c1_35_m_24 c1_35_2
private theorem h1_35 : StepInput 35 p s0_35 d1_35 t1_35 s1_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_35_m_36 (by omega) (by omega)
private def d2_35 : Vec := f5Fixture 11 35 2
private def t2_35 : Vec := f5Fixture 12 35 2
private def s2_35 : Vec := f5Fixture 10 35 2
private def f2_35 : Nat → Bool := streamI 35 p s1_35 d2_35 t2_35 s2_35 colsGL
private theorem c2_35_0 : rangeCheck 0 12 f2_35 = true := by decide +kernel
private theorem c2_35_1 : rangeCheck 12 12 f2_35 = true := by decide +kernel
private theorem c2_35_2 : rangeCheck 24 12 f2_35 = true := by decide +kernel
private theorem c2_35_m_24 : rangeCheck 0 24 f2_35 = true := concatenate 0 12 12 c2_35_0 c2_35_1
private theorem c2_35_m_36 : rangeCheck 0 36 f2_35 = true := concatenate 0 24 12 c2_35_m_24 c2_35_2
private theorem h2_35 : StepInput 35 p s1_35 d2_35 t2_35 s2_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_35_m_36 (by omega) (by omega)
private def d3_35 : Vec := f5Fixture 11 35 3
private def t3_35 : Vec := f5Fixture 12 35 3
private def s3_35 : Vec := f5Fixture 10 35 3
private def f3_35 : Nat → Bool := streamI 35 p s2_35 d3_35 t3_35 s3_35 colsGL
private theorem c3_35_0 : rangeCheck 0 12 f3_35 = true := by decide +kernel
private theorem c3_35_1 : rangeCheck 12 12 f3_35 = true := by decide +kernel
private theorem c3_35_2 : rangeCheck 24 12 f3_35 = true := by decide +kernel
private theorem c3_35_m_24 : rangeCheck 0 24 f3_35 = true := concatenate 0 12 12 c3_35_0 c3_35_1
private theorem c3_35_m_36 : rangeCheck 0 36 f3_35 = true := concatenate 0 24 12 c3_35_m_24 c3_35_2
private theorem h3_35 : StepInput 35 p s2_35 d3_35 t3_35 s3_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_35_m_36 (by omega) (by omega)
private def d4_35 : Vec := f5Fixture 11 35 4
private def t4_35 : Vec := f5Fixture 12 35 4
private def s4_35 : Vec := f5Fixture 10 35 4
private def f4_35 : Nat → Bool := streamI 35 p s3_35 d4_35 t4_35 s4_35 colsGL
private theorem c4_35_0 : rangeCheck 0 12 f4_35 = true := by decide +kernel
private theorem c4_35_1 : rangeCheck 12 12 f4_35 = true := by decide +kernel
private theorem c4_35_2 : rangeCheck 24 12 f4_35 = true := by decide +kernel
private theorem c4_35_m_24 : rangeCheck 0 24 f4_35 = true := concatenate 0 12 12 c4_35_0 c4_35_1
private theorem c4_35_m_36 : rangeCheck 0 36 f4_35 = true := concatenate 0 24 12 c4_35_m_24 c4_35_2
private theorem h4_35 : StepInput 35 p s3_35 d4_35 t4_35 s4_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_35_m_36 (by omega) (by omega)
private def d5_35 : Vec := f5Fixture 11 35 5
private def t5_35 : Vec := f5Fixture 12 35 5
private def s5_35 : Vec := f5Fixture 10 35 5
private def f5_35 : Nat → Bool := streamI 35 p s4_35 d5_35 t5_35 s5_35 colsGL
private theorem c5_35_0 : rangeCheck 0 12 f5_35 = true := by decide +kernel
private theorem c5_35_1 : rangeCheck 12 12 f5_35 = true := by decide +kernel
private theorem c5_35_2 : rangeCheck 24 12 f5_35 = true := by decide +kernel
private theorem c5_35_m_24 : rangeCheck 0 24 f5_35 = true := concatenate 0 12 12 c5_35_0 c5_35_1
private theorem c5_35_m_36 : rangeCheck 0 36 f5_35 = true := concatenate 0 24 12 c5_35_m_24 c5_35_2
private theorem h5_35 : StepInput 35 p s4_35 d5_35 t5_35 s5_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_35_m_36 (by omega) (by omega)
private def d6_35 : Vec := f5Fixture 11 35 6
private def t6_35 : Vec := f5Fixture 12 35 6
private def s6_35 : Vec := f5Fixture 10 35 6
private def f6_35 : Nat → Bool := streamI 35 p s5_35 d6_35 t6_35 s6_35 colsG
private theorem c6_35_0 : rangeCheck 0 12 f6_35 = true := by decide +kernel
private theorem c6_35_1 : rangeCheck 12 12 f6_35 = true := by decide +kernel
private theorem c6_35_2 : rangeCheck 24 12 f6_35 = true := by decide +kernel
private theorem c6_35_m_24 : rangeCheck 0 24 f6_35 = true := concatenate 0 12 12 c6_35_0 c6_35_1
private theorem c6_35_m_36 : rangeCheck 0 36 f6_35 = true := concatenate 0 24 12 c6_35_m_24 c6_35_2
private theorem h6_35 : StepInput 35 p s5_35 d6_35 t6_35 s6_35 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_35_m_36 (by omega) (by omega)
private def d7_35 : Vec := f5Fixture 11 35 7
private def t7_35 : Vec := f5Fixture 12 35 7
private def s7_35 : Vec := f5Fixture 10 35 7
private def f7_35 : Nat → Bool := streamI 35 p s6_35 d7_35 t7_35 s7_35 colsGL
private theorem c7_35_0 : rangeCheck 0 12 f7_35 = true := by decide +kernel
private theorem c7_35_1 : rangeCheck 12 12 f7_35 = true := by decide +kernel
private theorem c7_35_2 : rangeCheck 24 12 f7_35 = true := by decide +kernel
private theorem c7_35_m_24 : rangeCheck 0 24 f7_35 = true := concatenate 0 12 12 c7_35_0 c7_35_1
private theorem c7_35_m_36 : rangeCheck 0 36 f7_35 = true := concatenate 0 24 12 c7_35_m_24 c7_35_2
private theorem h7_35 : StepInput 35 p s6_35 d7_35 t7_35 s7_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_35_m_36 (by omega) (by omega)
private def d8_35 : Vec := f5Fixture 11 35 8
private def t8_35 : Vec := f5Fixture 12 35 8
private def s8_35 : Vec := f5Fixture 10 35 8
private def f8_35 : Nat → Bool := streamI 35 p s7_35 d8_35 t8_35 s8_35 colsGL
private theorem c8_35_0 : rangeCheck 0 12 f8_35 = true := by decide +kernel
private theorem c8_35_1 : rangeCheck 12 12 f8_35 = true := by decide +kernel
private theorem c8_35_2 : rangeCheck 24 12 f8_35 = true := by decide +kernel
private theorem c8_35_m_24 : rangeCheck 0 24 f8_35 = true := concatenate 0 12 12 c8_35_0 c8_35_1
private theorem c8_35_m_36 : rangeCheck 0 36 f8_35 = true := concatenate 0 24 12 c8_35_m_24 c8_35_2
private theorem h8_35 : StepInput 35 p s7_35 d8_35 t8_35 s8_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_35_m_36 (by omega) (by omega)
private def d9_35 : Vec := f5Fixture 11 35 9
private def t9_35 : Vec := f5Fixture 12 35 9
private def s9_35 : Vec := f5Fixture 10 35 9
private def f9_35 : Nat → Bool := streamI 35 p s8_35 d9_35 t9_35 s9_35 colsGL
private theorem c9_35_0 : rangeCheck 0 12 f9_35 = true := by decide +kernel
private theorem c9_35_1 : rangeCheck 12 12 f9_35 = true := by decide +kernel
private theorem c9_35_2 : rangeCheck 24 12 f9_35 = true := by decide +kernel
private theorem c9_35_m_24 : rangeCheck 0 24 f9_35 = true := concatenate 0 12 12 c9_35_0 c9_35_1
private theorem c9_35_m_36 : rangeCheck 0 36 f9_35 = true := concatenate 0 24 12 c9_35_m_24 c9_35_2
private theorem h9_35 : StepInput 35 p s8_35 d9_35 t9_35 s9_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_35_m_36 (by omega) (by omega)
private def d10_35 : Vec := f5Fixture 11 35 10
private def t10_35 : Vec := f5Fixture 12 35 10
private def s10_35 : Vec := f5Fixture 10 35 10
private def f10_35 : Nat → Bool := streamI 35 p s9_35 d10_35 t10_35 s10_35 colsGL
private theorem c10_35_0 : rangeCheck 0 12 f10_35 = true := by decide +kernel
private theorem c10_35_1 : rangeCheck 12 12 f10_35 = true := by decide +kernel
private theorem c10_35_2 : rangeCheck 24 12 f10_35 = true := by decide +kernel
private theorem c10_35_m_24 : rangeCheck 0 24 f10_35 = true := concatenate 0 12 12 c10_35_0 c10_35_1
private theorem c10_35_m_36 : rangeCheck 0 36 f10_35 = true := concatenate 0 24 12 c10_35_m_24 c10_35_2
private theorem h10_35 : StepInput 35 p s9_35 d10_35 t10_35 s10_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_35_m_36 (by omega) (by omega)
private def d11_35 : Vec := f5Fixture 11 35 11
private def t11_35 : Vec := f5Fixture 12 35 11
private def s11_35 : Vec := f5Fixture 10 35 11
private def f11_35 : Nat → Bool := streamI 35 p s10_35 d11_35 t11_35 s11_35 cols0
private theorem c11_35_0 : rangeCheck 0 12 f11_35 = true := by decide +kernel
private theorem c11_35_1 : rangeCheck 12 12 f11_35 = true := by decide +kernel
private theorem c11_35_2 : rangeCheck 24 12 f11_35 = true := by decide +kernel
private theorem c11_35_m_24 : rangeCheck 0 24 f11_35 = true := concatenate 0 12 12 c11_35_0 c11_35_1
private theorem c11_35_m_36 : rangeCheck 0 36 f11_35 = true := concatenate 0 24 12 c11_35_m_24 c11_35_2
private theorem h11_35 : StepInput 35 p s10_35 d11_35 t11_35 s11_35 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_35_m_36 (by omega) (by omega)
private def sums_35 : Vec := f5Fixture 13 35 0
private theorem rr_35_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_35 sums_35) = true := by decide +kernel
private theorem rr_35_1 : rangeCheck 24 12 (fun z => rootRowOK z a s11_35 sums_35) = true := by decide +kernel
private theorem rr_35_m_36 : rangeCheck 0 36 (fun z => rootRowOK z a s11_35 sums_35) = true := concatenate 0 24 12 rr_35_0 rr_35_1
private theorem root_35 : rootRaw 35 p a s11_35 = 751302179948339694536459406178653269366 := by
  rw [root_rows 35 p a s11_35 sums_35 (fun z hz => checked_range rr_35_m_36 (by omega) (by omega))]; decide +kernel
private theorem rm_35_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_35.getD z 0)) = true := by decide +kernel
private theorem rm_35_1 : rangeCheck 24 12 (fun z => rowMaxOK z (s5_35.getD z 0)) = true := by decide +kernel
private theorem rm_35_m_36 : rangeCheck 0 36 (fun z => rowMaxOK z (s5_35.getD z 0)) = true := concatenate 0 24 12 rm_35_0 rm_35_1
private theorem lo6val_35 : lower6Raw 35 p s5_35 = f5PredLo6 35 := by decide +kernel
private theorem state5_35 : f5State5 35 = matrix 35 s5_35 := by
  have ok := setup67.down (by decide : 35 ≤ 67)
  have hp : WeightsCorrect 35 (bins 16 35) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 35 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 35 s0_35 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_35_m_36 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 35 ≤ 113) _ _ p s0_35 d1_35 t1_35 s1_35 colsGL hp hkGL h1_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s1_35 d2_35 t2_35 s2_35 colsGL hp hkGL h2_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s2_35 d3_35 t3_35 s3_35 colsGL hp hkGL h3_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s3_35 d4_35 t4_35 s4_35 colsGL hp hkGL h4_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s4_35 d5_35 t5_35 s5_35 colsGL hp hkGL h5_35]
theorem lower6_35 (pick : Nat → Nat) (hpick : ∀ z ≤ 35, pick z ≤ z) :
    round (sum (35 + 1) fun z => read (bins 16 35) 35 z * read (f5State5 35) z (pick z)) ≤ f5PredLo6 35 := by
  have ok := setup67.down (by decide : 35 ≤ 67)
  rw [state5_35]
  exact (lower6_bound p s5_35 ok.weights (fun z hz => checked_range rm_35_m_36 (by omega) (by omega)) pick hpick).trans_eq lo6val_35
theorem replay_35 : f5Inside 35 = f5Predicted 35 := by
  have ok := setup67.down (by decide : 35 ≤ 67)
  have hp : WeightsCorrect 35 (bins 16 35) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 35 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 35 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 35 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_35]
  rw [mat_step (by decide : 35 ≤ 113) _ _ p s5_35 d6_35 t6_35 s6_35 colsG hp hkG h6_35]; simp only [iterate]
  rw [mat_step (by decide : 35 ≤ 113) _ _ p s6_35 d7_35 t7_35 s7_35 colsGL hp hkGL h7_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s7_35 d8_35 t8_35 s8_35 colsGL hp hkGL h8_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s8_35 d9_35 t9_35 s9_35 colsGL hp hkGL h9_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s9_35 d10_35 t10_35 s10_35 colsGL hp hkGL h10_35,
      mat_step (by decide : 35 ≤ 113) _ _ p s10_35 d11_35 t11_35 s11_35 cols0 hp hk0 h11_35]
  exact ((root_correct p a s11_35 ok.weights ok.initial).trans root_35).trans (by decide +kernel)
private def u0_35 : Vec := f5Fixture 14 35 0
private theorem ust_35_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_35.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_35_1 : rangeCheck 24 12 (fun z => fastStartOK z (u0_35.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_35_m_36 : rangeCheck 0 36 (fun z => fastStartOK z (u0_35.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 12 ust_35_0 ust_35_1
private def ud1_35 : Vec := f5Fixture 15 35 1
private def ut1_35 : Vec := f5Fixture 16 35 1
private def u1_35 : Vec := f5Fixture 14 35 1
private def uf1_35 : Nat → Bool := streamI 35 p u0_35 ud1_35 ut1_35 u1_35 colsGL
private theorem uc1_35_0 : rangeCheck 0 12 uf1_35 = true := by decide +kernel
private theorem uc1_35_1 : rangeCheck 12 12 uf1_35 = true := by decide +kernel
private theorem uc1_35_2 : rangeCheck 24 12 uf1_35 = true := by decide +kernel
private theorem uc1_35_m_24 : rangeCheck 0 24 uf1_35 = true := concatenate 0 12 12 uc1_35_0 uc1_35_1
private theorem uc1_35_m_36 : rangeCheck 0 36 uf1_35 = true := concatenate 0 24 12 uc1_35_m_24 uc1_35_2
private theorem uh1_35 : StepInput 35 p u0_35 ud1_35 ut1_35 u1_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_35_m_36 (by omega) (by omega)
private def ud2_35 : Vec := f5Fixture 15 35 2
private def ut2_35 : Vec := f5Fixture 16 35 2
private def u2_35 : Vec := f5Fixture 14 35 2
private def uf2_35 : Nat → Bool := streamI 35 p u1_35 ud2_35 ut2_35 u2_35 colsGL
private theorem uc2_35_0 : rangeCheck 0 12 uf2_35 = true := by decide +kernel
private theorem uc2_35_1 : rangeCheck 12 12 uf2_35 = true := by decide +kernel
private theorem uc2_35_2 : rangeCheck 24 12 uf2_35 = true := by decide +kernel
private theorem uc2_35_m_24 : rangeCheck 0 24 uf2_35 = true := concatenate 0 12 12 uc2_35_0 uc2_35_1
private theorem uc2_35_m_36 : rangeCheck 0 36 uf2_35 = true := concatenate 0 24 12 uc2_35_m_24 uc2_35_2
private theorem uh2_35 : StepInput 35 p u1_35 ud2_35 ut2_35 u2_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_35_m_36 (by omega) (by omega)
private def ud3_35 : Vec := f5Fixture 15 35 3
private def ut3_35 : Vec := f5Fixture 16 35 3
private def u3_35 : Vec := f5Fixture 14 35 3
private def uf3_35 : Nat → Bool := streamI 35 p u2_35 ud3_35 ut3_35 u3_35 colsGL
private theorem uc3_35_0 : rangeCheck 0 12 uf3_35 = true := by decide +kernel
private theorem uc3_35_1 : rangeCheck 12 12 uf3_35 = true := by decide +kernel
private theorem uc3_35_2 : rangeCheck 24 12 uf3_35 = true := by decide +kernel
private theorem uc3_35_m_24 : rangeCheck 0 24 uf3_35 = true := concatenate 0 12 12 uc3_35_0 uc3_35_1
private theorem uc3_35_m_36 : rangeCheck 0 36 uf3_35 = true := concatenate 0 24 12 uc3_35_m_24 uc3_35_2
private theorem uh3_35 : StepInput 35 p u2_35 ud3_35 ut3_35 u3_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_35_m_36 (by omega) (by omega)
private def ud4_35 : Vec := f5Fixture 15 35 4
private def ut4_35 : Vec := f5Fixture 16 35 4
private def u4_35 : Vec := f5Fixture 14 35 4
private def uf4_35 : Nat → Bool := streamI 35 p u3_35 ud4_35 ut4_35 u4_35 colsGL
private theorem uc4_35_0 : rangeCheck 0 12 uf4_35 = true := by decide +kernel
private theorem uc4_35_1 : rangeCheck 12 12 uf4_35 = true := by decide +kernel
private theorem uc4_35_2 : rangeCheck 24 12 uf4_35 = true := by decide +kernel
private theorem uc4_35_m_24 : rangeCheck 0 24 uf4_35 = true := concatenate 0 12 12 uc4_35_0 uc4_35_1
private theorem uc4_35_m_36 : rangeCheck 0 36 uf4_35 = true := concatenate 0 24 12 uc4_35_m_24 uc4_35_2
private theorem uh4_35 : StepInput 35 p u3_35 ud4_35 ut4_35 u4_35 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_35_m_36 (by omega) (by omega)
private def ud5_35 : Vec := f5Fixture 15 35 5
private def ut5_35 : Vec := f5Fixture 16 35 5
private def u5_35 : Vec := f5Fixture 14 35 5
private def uf5_35 : Nat → Bool := streamI 35 p u4_35 ud5_35 ut5_35 u5_35 cols0
private theorem uc5_35_0 : rangeCheck 0 12 uf5_35 = true := by decide +kernel
private theorem uc5_35_1 : rangeCheck 12 12 uf5_35 = true := by decide +kernel
private theorem uc5_35_2 : rangeCheck 24 12 uf5_35 = true := by decide +kernel
private theorem uc5_35_m_24 : rangeCheck 0 24 uf5_35 = true := concatenate 0 12 12 uc5_35_0 uc5_35_1
private theorem uc5_35_m_36 : rangeCheck 0 36 uf5_35 = true := concatenate 0 24 12 uc5_35_m_24 uc5_35_2
private theorem uh5_35 : StepInput 35 p u4_35 ud5_35 ut5_35 u5_35 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_35_m_36 (by omega) (by omega)
private def usums_35 : Vec := f5Fixture 17 35 0
private theorem urr_35_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_35 usums_35) = true := by decide +kernel
private theorem urr_35_1 : rangeCheck 24 12 (fun z => rootRowOK z a u5_35 usums_35) = true := by decide +kernel
private theorem urr_35_m_36 : rangeCheck 0 36 (fun z => rootRowOK z a u5_35 usums_35) = true := concatenate 0 24 12 urr_35_0 urr_35_1
private theorem uroot_35 : rootRaw 35 p a u5_35 = 101394064641261324429079131687936249394979684218346884 := by
  rw [root_rows 35 p a u5_35 usums_35 (fun z hz => checked_range urr_35_m_36 (by omega) (by omega))]; decide +kernel
theorem upper6_35 : f5InUpper6 35 = f5PredUp6 35 := by
  have ok := setup67.down (by decide : 35 ≤ 67)
  have hp : WeightsCorrect 35 (bins 16 35) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 35 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 35 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 35 u0_35 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_35_m_36 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 35 ≤ 113) _ _ p u0_35 ud1_35 ut1_35 u1_35 colsGL hp hkGL uh1_35,
      mat_step (by decide : 35 ≤ 113) _ _ p u1_35 ud2_35 ut2_35 u2_35 colsGL hp hkGL uh2_35,
      mat_step (by decide : 35 ≤ 113) _ _ p u2_35 ud3_35 ut3_35 u3_35 colsGL hp hkGL uh3_35,
      mat_step (by decide : 35 ≤ 113) _ _ p u3_35 ud4_35 ut4_35 u4_35 colsGL hp hkGL uh4_35,
      mat_step (by decide : 35 ≤ 113) _ _ p u4_35 ud5_35 ut5_35 u5_35 cols0 hp hk0 uh5_35]
  exact ((root_correct p a u5_35 ok.weights ok.initial).trans uroot_35).trans (by decide +kernel)
end Q35

section Q36
private def s0_36 : Vec := f5Fixture 10 36 0
private theorem st_36_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_36.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_36_1 : rangeCheck 24 13 (fun z => fastStartOK z (s0_36.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_36_m_37 : rangeCheck 0 37 (fun z => fastStartOK z (s0_36.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 13 st_36_0 st_36_1
private def d1_36 : Vec := f5Fixture 11 36 1
private def t1_36 : Vec := f5Fixture 12 36 1
private def s1_36 : Vec := f5Fixture 10 36 1
private def f1_36 : Nat → Bool := streamI 36 p s0_36 d1_36 t1_36 s1_36 colsGL
private theorem c1_36_0 : rangeCheck 0 12 f1_36 = true := by decide +kernel
private theorem c1_36_1 : rangeCheck 12 12 f1_36 = true := by decide +kernel
private theorem c1_36_2 : rangeCheck 24 12 f1_36 = true := by decide +kernel
private theorem c1_36_3 : rangeCheck 36 1 f1_36 = true := by decide +kernel
private theorem c1_36_m_24 : rangeCheck 0 24 f1_36 = true := concatenate 0 12 12 c1_36_0 c1_36_1
private theorem c1_36_m_36 : rangeCheck 0 36 f1_36 = true := concatenate 0 24 12 c1_36_m_24 c1_36_2
private theorem c1_36_m_37 : rangeCheck 0 37 f1_36 = true := concatenate 0 36 1 c1_36_m_36 c1_36_3
private theorem h1_36 : StepInput 36 p s0_36 d1_36 t1_36 s1_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_36_m_37 (by omega) (by omega)
private def d2_36 : Vec := f5Fixture 11 36 2
private def t2_36 : Vec := f5Fixture 12 36 2
private def s2_36 : Vec := f5Fixture 10 36 2
private def f2_36 : Nat → Bool := streamI 36 p s1_36 d2_36 t2_36 s2_36 colsGL
private theorem c2_36_0 : rangeCheck 0 12 f2_36 = true := by decide +kernel
private theorem c2_36_1 : rangeCheck 12 12 f2_36 = true := by decide +kernel
private theorem c2_36_2 : rangeCheck 24 12 f2_36 = true := by decide +kernel
private theorem c2_36_3 : rangeCheck 36 1 f2_36 = true := by decide +kernel
private theorem c2_36_m_24 : rangeCheck 0 24 f2_36 = true := concatenate 0 12 12 c2_36_0 c2_36_1
private theorem c2_36_m_36 : rangeCheck 0 36 f2_36 = true := concatenate 0 24 12 c2_36_m_24 c2_36_2
private theorem c2_36_m_37 : rangeCheck 0 37 f2_36 = true := concatenate 0 36 1 c2_36_m_36 c2_36_3
private theorem h2_36 : StepInput 36 p s1_36 d2_36 t2_36 s2_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_36_m_37 (by omega) (by omega)
private def d3_36 : Vec := f5Fixture 11 36 3
private def t3_36 : Vec := f5Fixture 12 36 3
private def s3_36 : Vec := f5Fixture 10 36 3
private def f3_36 : Nat → Bool := streamI 36 p s2_36 d3_36 t3_36 s3_36 colsGL
private theorem c3_36_0 : rangeCheck 0 12 f3_36 = true := by decide +kernel
private theorem c3_36_1 : rangeCheck 12 12 f3_36 = true := by decide +kernel
private theorem c3_36_2 : rangeCheck 24 12 f3_36 = true := by decide +kernel
private theorem c3_36_3 : rangeCheck 36 1 f3_36 = true := by decide +kernel
private theorem c3_36_m_24 : rangeCheck 0 24 f3_36 = true := concatenate 0 12 12 c3_36_0 c3_36_1
private theorem c3_36_m_36 : rangeCheck 0 36 f3_36 = true := concatenate 0 24 12 c3_36_m_24 c3_36_2
private theorem c3_36_m_37 : rangeCheck 0 37 f3_36 = true := concatenate 0 36 1 c3_36_m_36 c3_36_3
private theorem h3_36 : StepInput 36 p s2_36 d3_36 t3_36 s3_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_36_m_37 (by omega) (by omega)
private def d4_36 : Vec := f5Fixture 11 36 4
private def t4_36 : Vec := f5Fixture 12 36 4
private def s4_36 : Vec := f5Fixture 10 36 4
private def f4_36 : Nat → Bool := streamI 36 p s3_36 d4_36 t4_36 s4_36 colsGL
private theorem c4_36_0 : rangeCheck 0 12 f4_36 = true := by decide +kernel
private theorem c4_36_1 : rangeCheck 12 12 f4_36 = true := by decide +kernel
private theorem c4_36_2 : rangeCheck 24 12 f4_36 = true := by decide +kernel
private theorem c4_36_3 : rangeCheck 36 1 f4_36 = true := by decide +kernel
private theorem c4_36_m_24 : rangeCheck 0 24 f4_36 = true := concatenate 0 12 12 c4_36_0 c4_36_1
private theorem c4_36_m_36 : rangeCheck 0 36 f4_36 = true := concatenate 0 24 12 c4_36_m_24 c4_36_2
private theorem c4_36_m_37 : rangeCheck 0 37 f4_36 = true := concatenate 0 36 1 c4_36_m_36 c4_36_3
private theorem h4_36 : StepInput 36 p s3_36 d4_36 t4_36 s4_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_36_m_37 (by omega) (by omega)
private def d5_36 : Vec := f5Fixture 11 36 5
private def t5_36 : Vec := f5Fixture 12 36 5
private def s5_36 : Vec := f5Fixture 10 36 5
private def f5_36 : Nat → Bool := streamI 36 p s4_36 d5_36 t5_36 s5_36 colsGL
private theorem c5_36_0 : rangeCheck 0 12 f5_36 = true := by decide +kernel
private theorem c5_36_1 : rangeCheck 12 12 f5_36 = true := by decide +kernel
private theorem c5_36_2 : rangeCheck 24 12 f5_36 = true := by decide +kernel
private theorem c5_36_3 : rangeCheck 36 1 f5_36 = true := by decide +kernel
private theorem c5_36_m_24 : rangeCheck 0 24 f5_36 = true := concatenate 0 12 12 c5_36_0 c5_36_1
private theorem c5_36_m_36 : rangeCheck 0 36 f5_36 = true := concatenate 0 24 12 c5_36_m_24 c5_36_2
private theorem c5_36_m_37 : rangeCheck 0 37 f5_36 = true := concatenate 0 36 1 c5_36_m_36 c5_36_3
private theorem h5_36 : StepInput 36 p s4_36 d5_36 t5_36 s5_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_36_m_37 (by omega) (by omega)
private def d6_36 : Vec := f5Fixture 11 36 6
private def t6_36 : Vec := f5Fixture 12 36 6
private def s6_36 : Vec := f5Fixture 10 36 6
private def f6_36 : Nat → Bool := streamI 36 p s5_36 d6_36 t6_36 s6_36 colsG
private theorem c6_36_0 : rangeCheck 0 12 f6_36 = true := by decide +kernel
private theorem c6_36_1 : rangeCheck 12 12 f6_36 = true := by decide +kernel
private theorem c6_36_2 : rangeCheck 24 12 f6_36 = true := by decide +kernel
private theorem c6_36_3 : rangeCheck 36 1 f6_36 = true := by decide +kernel
private theorem c6_36_m_24 : rangeCheck 0 24 f6_36 = true := concatenate 0 12 12 c6_36_0 c6_36_1
private theorem c6_36_m_36 : rangeCheck 0 36 f6_36 = true := concatenate 0 24 12 c6_36_m_24 c6_36_2
private theorem c6_36_m_37 : rangeCheck 0 37 f6_36 = true := concatenate 0 36 1 c6_36_m_36 c6_36_3
private theorem h6_36 : StepInput 36 p s5_36 d6_36 t6_36 s6_36 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_36_m_37 (by omega) (by omega)
private def d7_36 : Vec := f5Fixture 11 36 7
private def t7_36 : Vec := f5Fixture 12 36 7
private def s7_36 : Vec := f5Fixture 10 36 7
private def f7_36 : Nat → Bool := streamI 36 p s6_36 d7_36 t7_36 s7_36 colsGL
private theorem c7_36_0 : rangeCheck 0 12 f7_36 = true := by decide +kernel
private theorem c7_36_1 : rangeCheck 12 12 f7_36 = true := by decide +kernel
private theorem c7_36_2 : rangeCheck 24 12 f7_36 = true := by decide +kernel
private theorem c7_36_3 : rangeCheck 36 1 f7_36 = true := by decide +kernel
private theorem c7_36_m_24 : rangeCheck 0 24 f7_36 = true := concatenate 0 12 12 c7_36_0 c7_36_1
private theorem c7_36_m_36 : rangeCheck 0 36 f7_36 = true := concatenate 0 24 12 c7_36_m_24 c7_36_2
private theorem c7_36_m_37 : rangeCheck 0 37 f7_36 = true := concatenate 0 36 1 c7_36_m_36 c7_36_3
private theorem h7_36 : StepInput 36 p s6_36 d7_36 t7_36 s7_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_36_m_37 (by omega) (by omega)
private def d8_36 : Vec := f5Fixture 11 36 8
private def t8_36 : Vec := f5Fixture 12 36 8
private def s8_36 : Vec := f5Fixture 10 36 8
private def f8_36 : Nat → Bool := streamI 36 p s7_36 d8_36 t8_36 s8_36 colsGL
private theorem c8_36_0 : rangeCheck 0 12 f8_36 = true := by decide +kernel
private theorem c8_36_1 : rangeCheck 12 12 f8_36 = true := by decide +kernel
private theorem c8_36_2 : rangeCheck 24 12 f8_36 = true := by decide +kernel
private theorem c8_36_3 : rangeCheck 36 1 f8_36 = true := by decide +kernel
private theorem c8_36_m_24 : rangeCheck 0 24 f8_36 = true := concatenate 0 12 12 c8_36_0 c8_36_1
private theorem c8_36_m_36 : rangeCheck 0 36 f8_36 = true := concatenate 0 24 12 c8_36_m_24 c8_36_2
private theorem c8_36_m_37 : rangeCheck 0 37 f8_36 = true := concatenate 0 36 1 c8_36_m_36 c8_36_3
private theorem h8_36 : StepInput 36 p s7_36 d8_36 t8_36 s8_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_36_m_37 (by omega) (by omega)
private def d9_36 : Vec := f5Fixture 11 36 9
private def t9_36 : Vec := f5Fixture 12 36 9
private def s9_36 : Vec := f5Fixture 10 36 9
private def f9_36 : Nat → Bool := streamI 36 p s8_36 d9_36 t9_36 s9_36 colsGL
private theorem c9_36_0 : rangeCheck 0 12 f9_36 = true := by decide +kernel
private theorem c9_36_1 : rangeCheck 12 12 f9_36 = true := by decide +kernel
private theorem c9_36_2 : rangeCheck 24 12 f9_36 = true := by decide +kernel
private theorem c9_36_3 : rangeCheck 36 1 f9_36 = true := by decide +kernel
private theorem c9_36_m_24 : rangeCheck 0 24 f9_36 = true := concatenate 0 12 12 c9_36_0 c9_36_1
private theorem c9_36_m_36 : rangeCheck 0 36 f9_36 = true := concatenate 0 24 12 c9_36_m_24 c9_36_2
private theorem c9_36_m_37 : rangeCheck 0 37 f9_36 = true := concatenate 0 36 1 c9_36_m_36 c9_36_3
private theorem h9_36 : StepInput 36 p s8_36 d9_36 t9_36 s9_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_36_m_37 (by omega) (by omega)
private def d10_36 : Vec := f5Fixture 11 36 10
private def t10_36 : Vec := f5Fixture 12 36 10
private def s10_36 : Vec := f5Fixture 10 36 10
private def f10_36 : Nat → Bool := streamI 36 p s9_36 d10_36 t10_36 s10_36 colsGL
private theorem c10_36_0 : rangeCheck 0 12 f10_36 = true := by decide +kernel
private theorem c10_36_1 : rangeCheck 12 12 f10_36 = true := by decide +kernel
private theorem c10_36_2 : rangeCheck 24 12 f10_36 = true := by decide +kernel
private theorem c10_36_3 : rangeCheck 36 1 f10_36 = true := by decide +kernel
private theorem c10_36_m_24 : rangeCheck 0 24 f10_36 = true := concatenate 0 12 12 c10_36_0 c10_36_1
private theorem c10_36_m_36 : rangeCheck 0 36 f10_36 = true := concatenate 0 24 12 c10_36_m_24 c10_36_2
private theorem c10_36_m_37 : rangeCheck 0 37 f10_36 = true := concatenate 0 36 1 c10_36_m_36 c10_36_3
private theorem h10_36 : StepInput 36 p s9_36 d10_36 t10_36 s10_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_36_m_37 (by omega) (by omega)
private def d11_36 : Vec := f5Fixture 11 36 11
private def t11_36 : Vec := f5Fixture 12 36 11
private def s11_36 : Vec := f5Fixture 10 36 11
private def f11_36 : Nat → Bool := streamI 36 p s10_36 d11_36 t11_36 s11_36 cols0
private theorem c11_36_0 : rangeCheck 0 12 f11_36 = true := by decide +kernel
private theorem c11_36_1 : rangeCheck 12 12 f11_36 = true := by decide +kernel
private theorem c11_36_2 : rangeCheck 24 12 f11_36 = true := by decide +kernel
private theorem c11_36_3 : rangeCheck 36 1 f11_36 = true := by decide +kernel
private theorem c11_36_m_24 : rangeCheck 0 24 f11_36 = true := concatenate 0 12 12 c11_36_0 c11_36_1
private theorem c11_36_m_36 : rangeCheck 0 36 f11_36 = true := concatenate 0 24 12 c11_36_m_24 c11_36_2
private theorem c11_36_m_37 : rangeCheck 0 37 f11_36 = true := concatenate 0 36 1 c11_36_m_36 c11_36_3
private theorem h11_36 : StepInput 36 p s10_36 d11_36 t11_36 s11_36 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_36_m_37 (by omega) (by omega)
private def sums_36 : Vec := f5Fixture 13 36 0
private theorem rr_36_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_36 sums_36) = true := by decide +kernel
private theorem rr_36_1 : rangeCheck 24 13 (fun z => rootRowOK z a s11_36 sums_36) = true := by decide +kernel
private theorem rr_36_m_37 : rangeCheck 0 37 (fun z => rootRowOK z a s11_36 sums_36) = true := concatenate 0 24 13 rr_36_0 rr_36_1
private theorem root_36 : rootRaw 36 p a s11_36 = 1119955384698131724985416066508470855752 := by
  rw [root_rows 36 p a s11_36 sums_36 (fun z hz => checked_range rr_36_m_37 (by omega) (by omega))]; decide +kernel
private theorem rm_36_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_36.getD z 0)) = true := by decide +kernel
private theorem rm_36_1 : rangeCheck 24 13 (fun z => rowMaxOK z (s5_36.getD z 0)) = true := by decide +kernel
private theorem rm_36_m_37 : rangeCheck 0 37 (fun z => rowMaxOK z (s5_36.getD z 0)) = true := concatenate 0 24 13 rm_36_0 rm_36_1
private theorem lo6val_36 : lower6Raw 36 p s5_36 = f5PredLo6 36 := by decide +kernel
private theorem state5_36 : f5State5 36 = matrix 36 s5_36 := by
  have ok := setup67.down (by decide : 36 ≤ 67)
  have hp : WeightsCorrect 36 (bins 16 36) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 36 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 36 s0_36 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_36_m_37 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 36 ≤ 113) _ _ p s0_36 d1_36 t1_36 s1_36 colsGL hp hkGL h1_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s1_36 d2_36 t2_36 s2_36 colsGL hp hkGL h2_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s2_36 d3_36 t3_36 s3_36 colsGL hp hkGL h3_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s3_36 d4_36 t4_36 s4_36 colsGL hp hkGL h4_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s4_36 d5_36 t5_36 s5_36 colsGL hp hkGL h5_36]
theorem lower6_36 (pick : Nat → Nat) (hpick : ∀ z ≤ 36, pick z ≤ z) :
    round (sum (36 + 1) fun z => read (bins 16 36) 36 z * read (f5State5 36) z (pick z)) ≤ f5PredLo6 36 := by
  have ok := setup67.down (by decide : 36 ≤ 67)
  rw [state5_36]
  exact (lower6_bound p s5_36 ok.weights (fun z hz => checked_range rm_36_m_37 (by omega) (by omega)) pick hpick).trans_eq lo6val_36
theorem replay_36 : f5Inside 36 = f5Predicted 36 := by
  have ok := setup67.down (by decide : 36 ≤ 67)
  have hp : WeightsCorrect 36 (bins 16 36) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 36 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 36 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 36 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_36]
  rw [mat_step (by decide : 36 ≤ 113) _ _ p s5_36 d6_36 t6_36 s6_36 colsG hp hkG h6_36]; simp only [iterate]
  rw [mat_step (by decide : 36 ≤ 113) _ _ p s6_36 d7_36 t7_36 s7_36 colsGL hp hkGL h7_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s7_36 d8_36 t8_36 s8_36 colsGL hp hkGL h8_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s8_36 d9_36 t9_36 s9_36 colsGL hp hkGL h9_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s9_36 d10_36 t10_36 s10_36 colsGL hp hkGL h10_36,
      mat_step (by decide : 36 ≤ 113) _ _ p s10_36 d11_36 t11_36 s11_36 cols0 hp hk0 h11_36]
  exact ((root_correct p a s11_36 ok.weights ok.initial).trans root_36).trans (by decide +kernel)
private def u0_36 : Vec := f5Fixture 14 36 0
private theorem ust_36_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_36.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_36_1 : rangeCheck 24 13 (fun z => fastStartOK z (u0_36.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_36_m_37 : rangeCheck 0 37 (fun z => fastStartOK z (u0_36.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 13 ust_36_0 ust_36_1
private def ud1_36 : Vec := f5Fixture 15 36 1
private def ut1_36 : Vec := f5Fixture 16 36 1
private def u1_36 : Vec := f5Fixture 14 36 1
private def uf1_36 : Nat → Bool := streamI 36 p u0_36 ud1_36 ut1_36 u1_36 colsGL
private theorem uc1_36_0 : rangeCheck 0 12 uf1_36 = true := by decide +kernel
private theorem uc1_36_1 : rangeCheck 12 12 uf1_36 = true := by decide +kernel
private theorem uc1_36_2 : rangeCheck 24 12 uf1_36 = true := by decide +kernel
private theorem uc1_36_3 : rangeCheck 36 1 uf1_36 = true := by decide +kernel
private theorem uc1_36_m_24 : rangeCheck 0 24 uf1_36 = true := concatenate 0 12 12 uc1_36_0 uc1_36_1
private theorem uc1_36_m_36 : rangeCheck 0 36 uf1_36 = true := concatenate 0 24 12 uc1_36_m_24 uc1_36_2
private theorem uc1_36_m_37 : rangeCheck 0 37 uf1_36 = true := concatenate 0 36 1 uc1_36_m_36 uc1_36_3
private theorem uh1_36 : StepInput 36 p u0_36 ud1_36 ut1_36 u1_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_36_m_37 (by omega) (by omega)
private def ud2_36 : Vec := f5Fixture 15 36 2
private def ut2_36 : Vec := f5Fixture 16 36 2
private def u2_36 : Vec := f5Fixture 14 36 2
private def uf2_36 : Nat → Bool := streamI 36 p u1_36 ud2_36 ut2_36 u2_36 colsGL
private theorem uc2_36_0 : rangeCheck 0 12 uf2_36 = true := by decide +kernel
private theorem uc2_36_1 : rangeCheck 12 12 uf2_36 = true := by decide +kernel
private theorem uc2_36_2 : rangeCheck 24 12 uf2_36 = true := by decide +kernel
private theorem uc2_36_3 : rangeCheck 36 1 uf2_36 = true := by decide +kernel
private theorem uc2_36_m_24 : rangeCheck 0 24 uf2_36 = true := concatenate 0 12 12 uc2_36_0 uc2_36_1
private theorem uc2_36_m_36 : rangeCheck 0 36 uf2_36 = true := concatenate 0 24 12 uc2_36_m_24 uc2_36_2
private theorem uc2_36_m_37 : rangeCheck 0 37 uf2_36 = true := concatenate 0 36 1 uc2_36_m_36 uc2_36_3
private theorem uh2_36 : StepInput 36 p u1_36 ud2_36 ut2_36 u2_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_36_m_37 (by omega) (by omega)
private def ud3_36 : Vec := f5Fixture 15 36 3
private def ut3_36 : Vec := f5Fixture 16 36 3
private def u3_36 : Vec := f5Fixture 14 36 3
private def uf3_36 : Nat → Bool := streamI 36 p u2_36 ud3_36 ut3_36 u3_36 colsGL
private theorem uc3_36_0 : rangeCheck 0 12 uf3_36 = true := by decide +kernel
private theorem uc3_36_1 : rangeCheck 12 12 uf3_36 = true := by decide +kernel
private theorem uc3_36_2 : rangeCheck 24 12 uf3_36 = true := by decide +kernel
private theorem uc3_36_3 : rangeCheck 36 1 uf3_36 = true := by decide +kernel
private theorem uc3_36_m_24 : rangeCheck 0 24 uf3_36 = true := concatenate 0 12 12 uc3_36_0 uc3_36_1
private theorem uc3_36_m_36 : rangeCheck 0 36 uf3_36 = true := concatenate 0 24 12 uc3_36_m_24 uc3_36_2
private theorem uc3_36_m_37 : rangeCheck 0 37 uf3_36 = true := concatenate 0 36 1 uc3_36_m_36 uc3_36_3
private theorem uh3_36 : StepInput 36 p u2_36 ud3_36 ut3_36 u3_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_36_m_37 (by omega) (by omega)
private def ud4_36 : Vec := f5Fixture 15 36 4
private def ut4_36 : Vec := f5Fixture 16 36 4
private def u4_36 : Vec := f5Fixture 14 36 4
private def uf4_36 : Nat → Bool := streamI 36 p u3_36 ud4_36 ut4_36 u4_36 colsGL
private theorem uc4_36_0 : rangeCheck 0 12 uf4_36 = true := by decide +kernel
private theorem uc4_36_1 : rangeCheck 12 12 uf4_36 = true := by decide +kernel
private theorem uc4_36_2 : rangeCheck 24 12 uf4_36 = true := by decide +kernel
private theorem uc4_36_3 : rangeCheck 36 1 uf4_36 = true := by decide +kernel
private theorem uc4_36_m_24 : rangeCheck 0 24 uf4_36 = true := concatenate 0 12 12 uc4_36_0 uc4_36_1
private theorem uc4_36_m_36 : rangeCheck 0 36 uf4_36 = true := concatenate 0 24 12 uc4_36_m_24 uc4_36_2
private theorem uc4_36_m_37 : rangeCheck 0 37 uf4_36 = true := concatenate 0 36 1 uc4_36_m_36 uc4_36_3
private theorem uh4_36 : StepInput 36 p u3_36 ud4_36 ut4_36 u4_36 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_36_m_37 (by omega) (by omega)
private def ud5_36 : Vec := f5Fixture 15 36 5
private def ut5_36 : Vec := f5Fixture 16 36 5
private def u5_36 : Vec := f5Fixture 14 36 5
private def uf5_36 : Nat → Bool := streamI 36 p u4_36 ud5_36 ut5_36 u5_36 cols0
private theorem uc5_36_0 : rangeCheck 0 12 uf5_36 = true := by decide +kernel
private theorem uc5_36_1 : rangeCheck 12 12 uf5_36 = true := by decide +kernel
private theorem uc5_36_2 : rangeCheck 24 12 uf5_36 = true := by decide +kernel
private theorem uc5_36_3 : rangeCheck 36 1 uf5_36 = true := by decide +kernel
private theorem uc5_36_m_24 : rangeCheck 0 24 uf5_36 = true := concatenate 0 12 12 uc5_36_0 uc5_36_1
private theorem uc5_36_m_36 : rangeCheck 0 36 uf5_36 = true := concatenate 0 24 12 uc5_36_m_24 uc5_36_2
private theorem uc5_36_m_37 : rangeCheck 0 37 uf5_36 = true := concatenate 0 36 1 uc5_36_m_36 uc5_36_3
private theorem uh5_36 : StepInput 36 p u4_36 ud5_36 ut5_36 u5_36 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_36_m_37 (by omega) (by omega)
private def usums_36 : Vec := f5Fixture 17 36 0
private theorem urr_36_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_36 usums_36) = true := by decide +kernel
private theorem urr_36_1 : rangeCheck 24 13 (fun z => rootRowOK z a u5_36 usums_36) = true := by decide +kernel
private theorem urr_36_m_37 : rangeCheck 0 37 (fun z => rootRowOK z a u5_36 usums_36) = true := concatenate 0 24 13 urr_36_0 urr_36_1
private theorem uroot_36 : rootRaw 36 p a u5_36 = 125487255704516273035005788953395834972432621282776914 := by
  rw [root_rows 36 p a u5_36 usums_36 (fun z hz => checked_range urr_36_m_37 (by omega) (by omega))]; decide +kernel
theorem upper6_36 : f5InUpper6 36 = f5PredUp6 36 := by
  have ok := setup67.down (by decide : 36 ≤ 67)
  have hp : WeightsCorrect 36 (bins 16 36) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 36 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 36 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 36 u0_36 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_36_m_37 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 36 ≤ 113) _ _ p u0_36 ud1_36 ut1_36 u1_36 colsGL hp hkGL uh1_36,
      mat_step (by decide : 36 ≤ 113) _ _ p u1_36 ud2_36 ut2_36 u2_36 colsGL hp hkGL uh2_36,
      mat_step (by decide : 36 ≤ 113) _ _ p u2_36 ud3_36 ut3_36 u3_36 colsGL hp hkGL uh3_36,
      mat_step (by decide : 36 ≤ 113) _ _ p u3_36 ud4_36 ut4_36 u4_36 colsGL hp hkGL uh4_36,
      mat_step (by decide : 36 ≤ 113) _ _ p u4_36 ud5_36 ut5_36 u5_36 cols0 hp hk0 uh5_36]
  exact ((root_correct p a u5_36 ok.weights ok.initial).trans uroot_36).trans (by decide +kernel)
end Q36

section Q37
private def s0_37 : Vec := f5Fixture 10 37 0
private theorem st_37_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_37.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_37_1 : rangeCheck 24 14 (fun z => fastStartOK z (s0_37.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_37_m_38 : rangeCheck 0 38 (fun z => fastStartOK z (s0_37.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 14 st_37_0 st_37_1
private def d1_37 : Vec := f5Fixture 11 37 1
private def t1_37 : Vec := f5Fixture 12 37 1
private def s1_37 : Vec := f5Fixture 10 37 1
private def f1_37 : Nat → Bool := streamI 37 p s0_37 d1_37 t1_37 s1_37 colsGL
private theorem c1_37_0 : rangeCheck 0 12 f1_37 = true := by decide +kernel
private theorem c1_37_1 : rangeCheck 12 12 f1_37 = true := by decide +kernel
private theorem c1_37_2 : rangeCheck 24 12 f1_37 = true := by decide +kernel
private theorem c1_37_3 : rangeCheck 36 2 f1_37 = true := by decide +kernel
private theorem c1_37_m_24 : rangeCheck 0 24 f1_37 = true := concatenate 0 12 12 c1_37_0 c1_37_1
private theorem c1_37_m_36 : rangeCheck 0 36 f1_37 = true := concatenate 0 24 12 c1_37_m_24 c1_37_2
private theorem c1_37_m_38 : rangeCheck 0 38 f1_37 = true := concatenate 0 36 2 c1_37_m_36 c1_37_3
private theorem h1_37 : StepInput 37 p s0_37 d1_37 t1_37 s1_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_37_m_38 (by omega) (by omega)
private def d2_37 : Vec := f5Fixture 11 37 2
private def t2_37 : Vec := f5Fixture 12 37 2
private def s2_37 : Vec := f5Fixture 10 37 2
private def f2_37 : Nat → Bool := streamI 37 p s1_37 d2_37 t2_37 s2_37 colsGL
private theorem c2_37_0 : rangeCheck 0 12 f2_37 = true := by decide +kernel
private theorem c2_37_1 : rangeCheck 12 12 f2_37 = true := by decide +kernel
private theorem c2_37_2 : rangeCheck 24 12 f2_37 = true := by decide +kernel
private theorem c2_37_3 : rangeCheck 36 2 f2_37 = true := by decide +kernel
private theorem c2_37_m_24 : rangeCheck 0 24 f2_37 = true := concatenate 0 12 12 c2_37_0 c2_37_1
private theorem c2_37_m_36 : rangeCheck 0 36 f2_37 = true := concatenate 0 24 12 c2_37_m_24 c2_37_2
private theorem c2_37_m_38 : rangeCheck 0 38 f2_37 = true := concatenate 0 36 2 c2_37_m_36 c2_37_3
private theorem h2_37 : StepInput 37 p s1_37 d2_37 t2_37 s2_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_37_m_38 (by omega) (by omega)
private def d3_37 : Vec := f5Fixture 11 37 3
private def t3_37 : Vec := f5Fixture 12 37 3
private def s3_37 : Vec := f5Fixture 10 37 3
private def f3_37 : Nat → Bool := streamI 37 p s2_37 d3_37 t3_37 s3_37 colsGL
private theorem c3_37_0 : rangeCheck 0 12 f3_37 = true := by decide +kernel
private theorem c3_37_1 : rangeCheck 12 12 f3_37 = true := by decide +kernel
private theorem c3_37_2 : rangeCheck 24 12 f3_37 = true := by decide +kernel
private theorem c3_37_3 : rangeCheck 36 2 f3_37 = true := by decide +kernel
private theorem c3_37_m_24 : rangeCheck 0 24 f3_37 = true := concatenate 0 12 12 c3_37_0 c3_37_1
private theorem c3_37_m_36 : rangeCheck 0 36 f3_37 = true := concatenate 0 24 12 c3_37_m_24 c3_37_2
private theorem c3_37_m_38 : rangeCheck 0 38 f3_37 = true := concatenate 0 36 2 c3_37_m_36 c3_37_3
private theorem h3_37 : StepInput 37 p s2_37 d3_37 t3_37 s3_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_37_m_38 (by omega) (by omega)
private def d4_37 : Vec := f5Fixture 11 37 4
private def t4_37 : Vec := f5Fixture 12 37 4
private def s4_37 : Vec := f5Fixture 10 37 4
private def f4_37 : Nat → Bool := streamI 37 p s3_37 d4_37 t4_37 s4_37 colsGL
private theorem c4_37_0 : rangeCheck 0 12 f4_37 = true := by decide +kernel
private theorem c4_37_1 : rangeCheck 12 12 f4_37 = true := by decide +kernel
private theorem c4_37_2 : rangeCheck 24 12 f4_37 = true := by decide +kernel
private theorem c4_37_3 : rangeCheck 36 2 f4_37 = true := by decide +kernel
private theorem c4_37_m_24 : rangeCheck 0 24 f4_37 = true := concatenate 0 12 12 c4_37_0 c4_37_1
private theorem c4_37_m_36 : rangeCheck 0 36 f4_37 = true := concatenate 0 24 12 c4_37_m_24 c4_37_2
private theorem c4_37_m_38 : rangeCheck 0 38 f4_37 = true := concatenate 0 36 2 c4_37_m_36 c4_37_3
private theorem h4_37 : StepInput 37 p s3_37 d4_37 t4_37 s4_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_37_m_38 (by omega) (by omega)
private def d5_37 : Vec := f5Fixture 11 37 5
private def t5_37 : Vec := f5Fixture 12 37 5
private def s5_37 : Vec := f5Fixture 10 37 5
private def f5_37 : Nat → Bool := streamI 37 p s4_37 d5_37 t5_37 s5_37 colsGL
private theorem c5_37_0 : rangeCheck 0 12 f5_37 = true := by decide +kernel
private theorem c5_37_1 : rangeCheck 12 12 f5_37 = true := by decide +kernel
private theorem c5_37_2 : rangeCheck 24 12 f5_37 = true := by decide +kernel
private theorem c5_37_3 : rangeCheck 36 2 f5_37 = true := by decide +kernel
private theorem c5_37_m_24 : rangeCheck 0 24 f5_37 = true := concatenate 0 12 12 c5_37_0 c5_37_1
private theorem c5_37_m_36 : rangeCheck 0 36 f5_37 = true := concatenate 0 24 12 c5_37_m_24 c5_37_2
private theorem c5_37_m_38 : rangeCheck 0 38 f5_37 = true := concatenate 0 36 2 c5_37_m_36 c5_37_3
private theorem h5_37 : StepInput 37 p s4_37 d5_37 t5_37 s5_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_37_m_38 (by omega) (by omega)
private def d6_37 : Vec := f5Fixture 11 37 6
private def t6_37 : Vec := f5Fixture 12 37 6
private def s6_37 : Vec := f5Fixture 10 37 6
private def f6_37 : Nat → Bool := streamI 37 p s5_37 d6_37 t6_37 s6_37 colsG
private theorem c6_37_0 : rangeCheck 0 12 f6_37 = true := by decide +kernel
private theorem c6_37_1 : rangeCheck 12 12 f6_37 = true := by decide +kernel
private theorem c6_37_2 : rangeCheck 24 12 f6_37 = true := by decide +kernel
private theorem c6_37_3 : rangeCheck 36 2 f6_37 = true := by decide +kernel
private theorem c6_37_m_24 : rangeCheck 0 24 f6_37 = true := concatenate 0 12 12 c6_37_0 c6_37_1
private theorem c6_37_m_36 : rangeCheck 0 36 f6_37 = true := concatenate 0 24 12 c6_37_m_24 c6_37_2
private theorem c6_37_m_38 : rangeCheck 0 38 f6_37 = true := concatenate 0 36 2 c6_37_m_36 c6_37_3
private theorem h6_37 : StepInput 37 p s5_37 d6_37 t6_37 s6_37 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_37_m_38 (by omega) (by omega)
private def d7_37 : Vec := f5Fixture 11 37 7
private def t7_37 : Vec := f5Fixture 12 37 7
private def s7_37 : Vec := f5Fixture 10 37 7
private def f7_37 : Nat → Bool := streamI 37 p s6_37 d7_37 t7_37 s7_37 colsGL
private theorem c7_37_0 : rangeCheck 0 12 f7_37 = true := by decide +kernel
private theorem c7_37_1 : rangeCheck 12 12 f7_37 = true := by decide +kernel
private theorem c7_37_2 : rangeCheck 24 12 f7_37 = true := by decide +kernel
private theorem c7_37_3 : rangeCheck 36 2 f7_37 = true := by decide +kernel
private theorem c7_37_m_24 : rangeCheck 0 24 f7_37 = true := concatenate 0 12 12 c7_37_0 c7_37_1
private theorem c7_37_m_36 : rangeCheck 0 36 f7_37 = true := concatenate 0 24 12 c7_37_m_24 c7_37_2
private theorem c7_37_m_38 : rangeCheck 0 38 f7_37 = true := concatenate 0 36 2 c7_37_m_36 c7_37_3
private theorem h7_37 : StepInput 37 p s6_37 d7_37 t7_37 s7_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_37_m_38 (by omega) (by omega)
private def d8_37 : Vec := f5Fixture 11 37 8
private def t8_37 : Vec := f5Fixture 12 37 8
private def s8_37 : Vec := f5Fixture 10 37 8
private def f8_37 : Nat → Bool := streamI 37 p s7_37 d8_37 t8_37 s8_37 colsGL
private theorem c8_37_0 : rangeCheck 0 12 f8_37 = true := by decide +kernel
private theorem c8_37_1 : rangeCheck 12 12 f8_37 = true := by decide +kernel
private theorem c8_37_2 : rangeCheck 24 12 f8_37 = true := by decide +kernel
private theorem c8_37_3 : rangeCheck 36 2 f8_37 = true := by decide +kernel
private theorem c8_37_m_24 : rangeCheck 0 24 f8_37 = true := concatenate 0 12 12 c8_37_0 c8_37_1
private theorem c8_37_m_36 : rangeCheck 0 36 f8_37 = true := concatenate 0 24 12 c8_37_m_24 c8_37_2
private theorem c8_37_m_38 : rangeCheck 0 38 f8_37 = true := concatenate 0 36 2 c8_37_m_36 c8_37_3
private theorem h8_37 : StepInput 37 p s7_37 d8_37 t8_37 s8_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_37_m_38 (by omega) (by omega)
private def d9_37 : Vec := f5Fixture 11 37 9
private def t9_37 : Vec := f5Fixture 12 37 9
private def s9_37 : Vec := f5Fixture 10 37 9
private def f9_37 : Nat → Bool := streamI 37 p s8_37 d9_37 t9_37 s9_37 colsGL
private theorem c9_37_0 : rangeCheck 0 12 f9_37 = true := by decide +kernel
private theorem c9_37_1 : rangeCheck 12 12 f9_37 = true := by decide +kernel
private theorem c9_37_2 : rangeCheck 24 12 f9_37 = true := by decide +kernel
private theorem c9_37_3 : rangeCheck 36 2 f9_37 = true := by decide +kernel
private theorem c9_37_m_24 : rangeCheck 0 24 f9_37 = true := concatenate 0 12 12 c9_37_0 c9_37_1
private theorem c9_37_m_36 : rangeCheck 0 36 f9_37 = true := concatenate 0 24 12 c9_37_m_24 c9_37_2
private theorem c9_37_m_38 : rangeCheck 0 38 f9_37 = true := concatenate 0 36 2 c9_37_m_36 c9_37_3
private theorem h9_37 : StepInput 37 p s8_37 d9_37 t9_37 s9_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_37_m_38 (by omega) (by omega)
private def d10_37 : Vec := f5Fixture 11 37 10
private def t10_37 : Vec := f5Fixture 12 37 10
private def s10_37 : Vec := f5Fixture 10 37 10
private def f10_37 : Nat → Bool := streamI 37 p s9_37 d10_37 t10_37 s10_37 colsGL
private theorem c10_37_0 : rangeCheck 0 12 f10_37 = true := by decide +kernel
private theorem c10_37_1 : rangeCheck 12 12 f10_37 = true := by decide +kernel
private theorem c10_37_2 : rangeCheck 24 12 f10_37 = true := by decide +kernel
private theorem c10_37_3 : rangeCheck 36 2 f10_37 = true := by decide +kernel
private theorem c10_37_m_24 : rangeCheck 0 24 f10_37 = true := concatenate 0 12 12 c10_37_0 c10_37_1
private theorem c10_37_m_36 : rangeCheck 0 36 f10_37 = true := concatenate 0 24 12 c10_37_m_24 c10_37_2
private theorem c10_37_m_38 : rangeCheck 0 38 f10_37 = true := concatenate 0 36 2 c10_37_m_36 c10_37_3
private theorem h10_37 : StepInput 37 p s9_37 d10_37 t10_37 s10_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_37_m_38 (by omega) (by omega)
private def d11_37 : Vec := f5Fixture 11 37 11
private def t11_37 : Vec := f5Fixture 12 37 11
private def s11_37 : Vec := f5Fixture 10 37 11
private def f11_37 : Nat → Bool := streamI 37 p s10_37 d11_37 t11_37 s11_37 cols0
private theorem c11_37_0 : rangeCheck 0 12 f11_37 = true := by decide +kernel
private theorem c11_37_1 : rangeCheck 12 12 f11_37 = true := by decide +kernel
private theorem c11_37_2 : rangeCheck 24 12 f11_37 = true := by decide +kernel
private theorem c11_37_3 : rangeCheck 36 2 f11_37 = true := by decide +kernel
private theorem c11_37_m_24 : rangeCheck 0 24 f11_37 = true := concatenate 0 12 12 c11_37_0 c11_37_1
private theorem c11_37_m_36 : rangeCheck 0 36 f11_37 = true := concatenate 0 24 12 c11_37_m_24 c11_37_2
private theorem c11_37_m_38 : rangeCheck 0 38 f11_37 = true := concatenate 0 36 2 c11_37_m_36 c11_37_3
private theorem h11_37 : StepInput 37 p s10_37 d11_37 t11_37 s11_37 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_37_m_38 (by omega) (by omega)
private def sums_37 : Vec := f5Fixture 13 37 0
private theorem rr_37_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_37 sums_37) = true := by decide +kernel
private theorem rr_37_1 : rangeCheck 24 14 (fun z => rootRowOK z a s11_37 sums_37) = true := by decide +kernel
private theorem rr_37_m_38 : rangeCheck 0 38 (fun z => rootRowOK z a s11_37 sums_37) = true := concatenate 0 24 14 rr_37_0 rr_37_1
private theorem root_37 : rootRaw 37 p a s11_37 = 1656620702711213134485953034121960541502 := by
  rw [root_rows 37 p a s11_37 sums_37 (fun z hz => checked_range rr_37_m_38 (by omega) (by omega))]; decide +kernel
private theorem rm_37_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_37.getD z 0)) = true := by decide +kernel
private theorem rm_37_1 : rangeCheck 24 14 (fun z => rowMaxOK z (s5_37.getD z 0)) = true := by decide +kernel
private theorem rm_37_m_38 : rangeCheck 0 38 (fun z => rowMaxOK z (s5_37.getD z 0)) = true := concatenate 0 24 14 rm_37_0 rm_37_1
private theorem lo6val_37 : lower6Raw 37 p s5_37 = f5PredLo6 37 := by decide +kernel
private theorem state5_37 : f5State5 37 = matrix 37 s5_37 := by
  have ok := setup67.down (by decide : 37 ≤ 67)
  have hp : WeightsCorrect 37 (bins 16 37) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 37 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 37 s0_37 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_37_m_38 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 37 ≤ 113) _ _ p s0_37 d1_37 t1_37 s1_37 colsGL hp hkGL h1_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s1_37 d2_37 t2_37 s2_37 colsGL hp hkGL h2_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s2_37 d3_37 t3_37 s3_37 colsGL hp hkGL h3_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s3_37 d4_37 t4_37 s4_37 colsGL hp hkGL h4_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s4_37 d5_37 t5_37 s5_37 colsGL hp hkGL h5_37]
theorem lower6_37 (pick : Nat → Nat) (hpick : ∀ z ≤ 37, pick z ≤ z) :
    round (sum (37 + 1) fun z => read (bins 16 37) 37 z * read (f5State5 37) z (pick z)) ≤ f5PredLo6 37 := by
  have ok := setup67.down (by decide : 37 ≤ 67)
  rw [state5_37]
  exact (lower6_bound p s5_37 ok.weights (fun z hz => checked_range rm_37_m_38 (by omega) (by omega)) pick hpick).trans_eq lo6val_37
theorem replay_37 : f5Inside 37 = f5Predicted 37 := by
  have ok := setup67.down (by decide : 37 ≤ 67)
  have hp : WeightsCorrect 37 (bins 16 37) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 37 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 37 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 37 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_37]
  rw [mat_step (by decide : 37 ≤ 113) _ _ p s5_37 d6_37 t6_37 s6_37 colsG hp hkG h6_37]; simp only [iterate]
  rw [mat_step (by decide : 37 ≤ 113) _ _ p s6_37 d7_37 t7_37 s7_37 colsGL hp hkGL h7_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s7_37 d8_37 t8_37 s8_37 colsGL hp hkGL h8_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s8_37 d9_37 t9_37 s9_37 colsGL hp hkGL h9_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s9_37 d10_37 t10_37 s10_37 colsGL hp hkGL h10_37,
      mat_step (by decide : 37 ≤ 113) _ _ p s10_37 d11_37 t11_37 s11_37 cols0 hp hk0 h11_37]
  exact ((root_correct p a s11_37 ok.weights ok.initial).trans root_37).trans (by decide +kernel)
private def u0_37 : Vec := f5Fixture 14 37 0
private theorem ust_37_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_37.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_37_1 : rangeCheck 24 14 (fun z => fastStartOK z (u0_37.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_37_m_38 : rangeCheck 0 38 (fun z => fastStartOK z (u0_37.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 14 ust_37_0 ust_37_1
private def ud1_37 : Vec := f5Fixture 15 37 1
private def ut1_37 : Vec := f5Fixture 16 37 1
private def u1_37 : Vec := f5Fixture 14 37 1
private def uf1_37 : Nat → Bool := streamI 37 p u0_37 ud1_37 ut1_37 u1_37 colsGL
private theorem uc1_37_0 : rangeCheck 0 12 uf1_37 = true := by decide +kernel
private theorem uc1_37_1 : rangeCheck 12 12 uf1_37 = true := by decide +kernel
private theorem uc1_37_2 : rangeCheck 24 12 uf1_37 = true := by decide +kernel
private theorem uc1_37_3 : rangeCheck 36 2 uf1_37 = true := by decide +kernel
private theorem uc1_37_m_24 : rangeCheck 0 24 uf1_37 = true := concatenate 0 12 12 uc1_37_0 uc1_37_1
private theorem uc1_37_m_36 : rangeCheck 0 36 uf1_37 = true := concatenate 0 24 12 uc1_37_m_24 uc1_37_2
private theorem uc1_37_m_38 : rangeCheck 0 38 uf1_37 = true := concatenate 0 36 2 uc1_37_m_36 uc1_37_3
private theorem uh1_37 : StepInput 37 p u0_37 ud1_37 ut1_37 u1_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_37_m_38 (by omega) (by omega)
private def ud2_37 : Vec := f5Fixture 15 37 2
private def ut2_37 : Vec := f5Fixture 16 37 2
private def u2_37 : Vec := f5Fixture 14 37 2
private def uf2_37 : Nat → Bool := streamI 37 p u1_37 ud2_37 ut2_37 u2_37 colsGL
private theorem uc2_37_0 : rangeCheck 0 12 uf2_37 = true := by decide +kernel
private theorem uc2_37_1 : rangeCheck 12 12 uf2_37 = true := by decide +kernel
private theorem uc2_37_2 : rangeCheck 24 12 uf2_37 = true := by decide +kernel
private theorem uc2_37_3 : rangeCheck 36 2 uf2_37 = true := by decide +kernel
private theorem uc2_37_m_24 : rangeCheck 0 24 uf2_37 = true := concatenate 0 12 12 uc2_37_0 uc2_37_1
private theorem uc2_37_m_36 : rangeCheck 0 36 uf2_37 = true := concatenate 0 24 12 uc2_37_m_24 uc2_37_2
private theorem uc2_37_m_38 : rangeCheck 0 38 uf2_37 = true := concatenate 0 36 2 uc2_37_m_36 uc2_37_3
private theorem uh2_37 : StepInput 37 p u1_37 ud2_37 ut2_37 u2_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_37_m_38 (by omega) (by omega)
private def ud3_37 : Vec := f5Fixture 15 37 3
private def ut3_37 : Vec := f5Fixture 16 37 3
private def u3_37 : Vec := f5Fixture 14 37 3
private def uf3_37 : Nat → Bool := streamI 37 p u2_37 ud3_37 ut3_37 u3_37 colsGL
private theorem uc3_37_0 : rangeCheck 0 12 uf3_37 = true := by decide +kernel
private theorem uc3_37_1 : rangeCheck 12 12 uf3_37 = true := by decide +kernel
private theorem uc3_37_2 : rangeCheck 24 12 uf3_37 = true := by decide +kernel
private theorem uc3_37_3 : rangeCheck 36 2 uf3_37 = true := by decide +kernel
private theorem uc3_37_m_24 : rangeCheck 0 24 uf3_37 = true := concatenate 0 12 12 uc3_37_0 uc3_37_1
private theorem uc3_37_m_36 : rangeCheck 0 36 uf3_37 = true := concatenate 0 24 12 uc3_37_m_24 uc3_37_2
private theorem uc3_37_m_38 : rangeCheck 0 38 uf3_37 = true := concatenate 0 36 2 uc3_37_m_36 uc3_37_3
private theorem uh3_37 : StepInput 37 p u2_37 ud3_37 ut3_37 u3_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_37_m_38 (by omega) (by omega)
private def ud4_37 : Vec := f5Fixture 15 37 4
private def ut4_37 : Vec := f5Fixture 16 37 4
private def u4_37 : Vec := f5Fixture 14 37 4
private def uf4_37 : Nat → Bool := streamI 37 p u3_37 ud4_37 ut4_37 u4_37 colsGL
private theorem uc4_37_0 : rangeCheck 0 12 uf4_37 = true := by decide +kernel
private theorem uc4_37_1 : rangeCheck 12 12 uf4_37 = true := by decide +kernel
private theorem uc4_37_2 : rangeCheck 24 12 uf4_37 = true := by decide +kernel
private theorem uc4_37_3 : rangeCheck 36 2 uf4_37 = true := by decide +kernel
private theorem uc4_37_m_24 : rangeCheck 0 24 uf4_37 = true := concatenate 0 12 12 uc4_37_0 uc4_37_1
private theorem uc4_37_m_36 : rangeCheck 0 36 uf4_37 = true := concatenate 0 24 12 uc4_37_m_24 uc4_37_2
private theorem uc4_37_m_38 : rangeCheck 0 38 uf4_37 = true := concatenate 0 36 2 uc4_37_m_36 uc4_37_3
private theorem uh4_37 : StepInput 37 p u3_37 ud4_37 ut4_37 u4_37 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_37_m_38 (by omega) (by omega)
private def ud5_37 : Vec := f5Fixture 15 37 5
private def ut5_37 : Vec := f5Fixture 16 37 5
private def u5_37 : Vec := f5Fixture 14 37 5
private def uf5_37 : Nat → Bool := streamI 37 p u4_37 ud5_37 ut5_37 u5_37 cols0
private theorem uc5_37_0 : rangeCheck 0 12 uf5_37 = true := by decide +kernel
private theorem uc5_37_1 : rangeCheck 12 12 uf5_37 = true := by decide +kernel
private theorem uc5_37_2 : rangeCheck 24 12 uf5_37 = true := by decide +kernel
private theorem uc5_37_3 : rangeCheck 36 2 uf5_37 = true := by decide +kernel
private theorem uc5_37_m_24 : rangeCheck 0 24 uf5_37 = true := concatenate 0 12 12 uc5_37_0 uc5_37_1
private theorem uc5_37_m_36 : rangeCheck 0 36 uf5_37 = true := concatenate 0 24 12 uc5_37_m_24 uc5_37_2
private theorem uc5_37_m_38 : rangeCheck 0 38 uf5_37 = true := concatenate 0 36 2 uc5_37_m_36 uc5_37_3
private theorem uh5_37 : StepInput 37 p u4_37 ud5_37 ut5_37 u5_37 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_37_m_38 (by omega) (by omega)
private def usums_37 : Vec := f5Fixture 17 37 0
private theorem urr_37_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_37 usums_37) = true := by decide +kernel
private theorem urr_37_1 : rangeCheck 24 14 (fun z => rootRowOK z a u5_37 usums_37) = true := by decide +kernel
private theorem urr_37_m_38 : rangeCheck 0 38 (fun z => rootRowOK z a u5_37 usums_37) = true := concatenate 0 24 14 urr_37_0 urr_37_1
private theorem uroot_37 : rootRaw 37 p a u5_37 = 154620289522559701682040322086064925696183179225883212 := by
  rw [root_rows 37 p a u5_37 usums_37 (fun z hz => checked_range urr_37_m_38 (by omega) (by omega))]; decide +kernel
theorem upper6_37 : f5InUpper6 37 = f5PredUp6 37 := by
  have ok := setup67.down (by decide : 37 ≤ 67)
  have hp : WeightsCorrect 37 (bins 16 37) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 37 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 37 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 37 u0_37 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_37_m_38 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 37 ≤ 113) _ _ p u0_37 ud1_37 ut1_37 u1_37 colsGL hp hkGL uh1_37,
      mat_step (by decide : 37 ≤ 113) _ _ p u1_37 ud2_37 ut2_37 u2_37 colsGL hp hkGL uh2_37,
      mat_step (by decide : 37 ≤ 113) _ _ p u2_37 ud3_37 ut3_37 u3_37 colsGL hp hkGL uh3_37,
      mat_step (by decide : 37 ≤ 113) _ _ p u3_37 ud4_37 ut4_37 u4_37 colsGL hp hkGL uh4_37,
      mat_step (by decide : 37 ≤ 113) _ _ p u4_37 ud5_37 ut5_37 u5_37 cols0 hp hk0 uh5_37]
  exact ((root_correct p a u5_37 ok.weights ok.initial).trans uroot_37).trans (by decide +kernel)
end Q37

section Q38
private def s0_38 : Vec := f5Fixture 10 38 0
private theorem st_38_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_38.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_38_1 : rangeCheck 24 15 (fun z => fastStartOK z (s0_38.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_38_m_39 : rangeCheck 0 39 (fun z => fastStartOK z (s0_38.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 15 st_38_0 st_38_1
private def d1_38 : Vec := f5Fixture 11 38 1
private def t1_38 : Vec := f5Fixture 12 38 1
private def s1_38 : Vec := f5Fixture 10 38 1
private def f1_38 : Nat → Bool := streamI 38 p s0_38 d1_38 t1_38 s1_38 colsGL
private theorem c1_38_0 : rangeCheck 0 12 f1_38 = true := by decide +kernel
private theorem c1_38_1 : rangeCheck 12 12 f1_38 = true := by decide +kernel
private theorem c1_38_2 : rangeCheck 24 12 f1_38 = true := by decide +kernel
private theorem c1_38_3 : rangeCheck 36 3 f1_38 = true := by decide +kernel
private theorem c1_38_m_24 : rangeCheck 0 24 f1_38 = true := concatenate 0 12 12 c1_38_0 c1_38_1
private theorem c1_38_m_36 : rangeCheck 0 36 f1_38 = true := concatenate 0 24 12 c1_38_m_24 c1_38_2
private theorem c1_38_m_39 : rangeCheck 0 39 f1_38 = true := concatenate 0 36 3 c1_38_m_36 c1_38_3
private theorem h1_38 : StepInput 38 p s0_38 d1_38 t1_38 s1_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_38_m_39 (by omega) (by omega)
private def d2_38 : Vec := f5Fixture 11 38 2
private def t2_38 : Vec := f5Fixture 12 38 2
private def s2_38 : Vec := f5Fixture 10 38 2
private def f2_38 : Nat → Bool := streamI 38 p s1_38 d2_38 t2_38 s2_38 colsGL
private theorem c2_38_0 : rangeCheck 0 12 f2_38 = true := by decide +kernel
private theorem c2_38_1 : rangeCheck 12 12 f2_38 = true := by decide +kernel
private theorem c2_38_2 : rangeCheck 24 12 f2_38 = true := by decide +kernel
private theorem c2_38_3 : rangeCheck 36 3 f2_38 = true := by decide +kernel
private theorem c2_38_m_24 : rangeCheck 0 24 f2_38 = true := concatenate 0 12 12 c2_38_0 c2_38_1
private theorem c2_38_m_36 : rangeCheck 0 36 f2_38 = true := concatenate 0 24 12 c2_38_m_24 c2_38_2
private theorem c2_38_m_39 : rangeCheck 0 39 f2_38 = true := concatenate 0 36 3 c2_38_m_36 c2_38_3
private theorem h2_38 : StepInput 38 p s1_38 d2_38 t2_38 s2_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_38_m_39 (by omega) (by omega)
private def d3_38 : Vec := f5Fixture 11 38 3
private def t3_38 : Vec := f5Fixture 12 38 3
private def s3_38 : Vec := f5Fixture 10 38 3
private def f3_38 : Nat → Bool := streamI 38 p s2_38 d3_38 t3_38 s3_38 colsGL
private theorem c3_38_0 : rangeCheck 0 12 f3_38 = true := by decide +kernel
private theorem c3_38_1 : rangeCheck 12 12 f3_38 = true := by decide +kernel
private theorem c3_38_2 : rangeCheck 24 12 f3_38 = true := by decide +kernel
private theorem c3_38_3 : rangeCheck 36 3 f3_38 = true := by decide +kernel
private theorem c3_38_m_24 : rangeCheck 0 24 f3_38 = true := concatenate 0 12 12 c3_38_0 c3_38_1
private theorem c3_38_m_36 : rangeCheck 0 36 f3_38 = true := concatenate 0 24 12 c3_38_m_24 c3_38_2
private theorem c3_38_m_39 : rangeCheck 0 39 f3_38 = true := concatenate 0 36 3 c3_38_m_36 c3_38_3
private theorem h3_38 : StepInput 38 p s2_38 d3_38 t3_38 s3_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_38_m_39 (by omega) (by omega)
private def d4_38 : Vec := f5Fixture 11 38 4
private def t4_38 : Vec := f5Fixture 12 38 4
private def s4_38 : Vec := f5Fixture 10 38 4
private def f4_38 : Nat → Bool := streamI 38 p s3_38 d4_38 t4_38 s4_38 colsGL
private theorem c4_38_0 : rangeCheck 0 12 f4_38 = true := by decide +kernel
private theorem c4_38_1 : rangeCheck 12 12 f4_38 = true := by decide +kernel
private theorem c4_38_2 : rangeCheck 24 12 f4_38 = true := by decide +kernel
private theorem c4_38_3 : rangeCheck 36 3 f4_38 = true := by decide +kernel
private theorem c4_38_m_24 : rangeCheck 0 24 f4_38 = true := concatenate 0 12 12 c4_38_0 c4_38_1
private theorem c4_38_m_36 : rangeCheck 0 36 f4_38 = true := concatenate 0 24 12 c4_38_m_24 c4_38_2
private theorem c4_38_m_39 : rangeCheck 0 39 f4_38 = true := concatenate 0 36 3 c4_38_m_36 c4_38_3
private theorem h4_38 : StepInput 38 p s3_38 d4_38 t4_38 s4_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_38_m_39 (by omega) (by omega)
private def d5_38 : Vec := f5Fixture 11 38 5
private def t5_38 : Vec := f5Fixture 12 38 5
private def s5_38 : Vec := f5Fixture 10 38 5
private def f5_38 : Nat → Bool := streamI 38 p s4_38 d5_38 t5_38 s5_38 colsGL
private theorem c5_38_0 : rangeCheck 0 12 f5_38 = true := by decide +kernel
private theorem c5_38_1 : rangeCheck 12 12 f5_38 = true := by decide +kernel
private theorem c5_38_2 : rangeCheck 24 12 f5_38 = true := by decide +kernel
private theorem c5_38_3 : rangeCheck 36 3 f5_38 = true := by decide +kernel
private theorem c5_38_m_24 : rangeCheck 0 24 f5_38 = true := concatenate 0 12 12 c5_38_0 c5_38_1
private theorem c5_38_m_36 : rangeCheck 0 36 f5_38 = true := concatenate 0 24 12 c5_38_m_24 c5_38_2
private theorem c5_38_m_39 : rangeCheck 0 39 f5_38 = true := concatenate 0 36 3 c5_38_m_36 c5_38_3
private theorem h5_38 : StepInput 38 p s4_38 d5_38 t5_38 s5_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_38_m_39 (by omega) (by omega)
private def d6_38 : Vec := f5Fixture 11 38 6
private def t6_38 : Vec := f5Fixture 12 38 6
private def s6_38 : Vec := f5Fixture 10 38 6
private def f6_38 : Nat → Bool := streamI 38 p s5_38 d6_38 t6_38 s6_38 colsG
private theorem c6_38_0 : rangeCheck 0 12 f6_38 = true := by decide +kernel
private theorem c6_38_1 : rangeCheck 12 12 f6_38 = true := by decide +kernel
private theorem c6_38_2 : rangeCheck 24 12 f6_38 = true := by decide +kernel
private theorem c6_38_3 : rangeCheck 36 3 f6_38 = true := by decide +kernel
private theorem c6_38_m_24 : rangeCheck 0 24 f6_38 = true := concatenate 0 12 12 c6_38_0 c6_38_1
private theorem c6_38_m_36 : rangeCheck 0 36 f6_38 = true := concatenate 0 24 12 c6_38_m_24 c6_38_2
private theorem c6_38_m_39 : rangeCheck 0 39 f6_38 = true := concatenate 0 36 3 c6_38_m_36 c6_38_3
private theorem h6_38 : StepInput 38 p s5_38 d6_38 t6_38 s6_38 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_38_m_39 (by omega) (by omega)
private def d7_38 : Vec := f5Fixture 11 38 7
private def t7_38 : Vec := f5Fixture 12 38 7
private def s7_38 : Vec := f5Fixture 10 38 7
private def f7_38 : Nat → Bool := streamI 38 p s6_38 d7_38 t7_38 s7_38 colsGL
private theorem c7_38_0 : rangeCheck 0 12 f7_38 = true := by decide +kernel
private theorem c7_38_1 : rangeCheck 12 12 f7_38 = true := by decide +kernel
private theorem c7_38_2 : rangeCheck 24 12 f7_38 = true := by decide +kernel
private theorem c7_38_3 : rangeCheck 36 3 f7_38 = true := by decide +kernel
private theorem c7_38_m_24 : rangeCheck 0 24 f7_38 = true := concatenate 0 12 12 c7_38_0 c7_38_1
private theorem c7_38_m_36 : rangeCheck 0 36 f7_38 = true := concatenate 0 24 12 c7_38_m_24 c7_38_2
private theorem c7_38_m_39 : rangeCheck 0 39 f7_38 = true := concatenate 0 36 3 c7_38_m_36 c7_38_3
private theorem h7_38 : StepInput 38 p s6_38 d7_38 t7_38 s7_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_38_m_39 (by omega) (by omega)
private def d8_38 : Vec := f5Fixture 11 38 8
private def t8_38 : Vec := f5Fixture 12 38 8
private def s8_38 : Vec := f5Fixture 10 38 8
private def f8_38 : Nat → Bool := streamI 38 p s7_38 d8_38 t8_38 s8_38 colsGL
private theorem c8_38_0 : rangeCheck 0 12 f8_38 = true := by decide +kernel
private theorem c8_38_1 : rangeCheck 12 12 f8_38 = true := by decide +kernel
private theorem c8_38_2 : rangeCheck 24 12 f8_38 = true := by decide +kernel
private theorem c8_38_3 : rangeCheck 36 3 f8_38 = true := by decide +kernel
private theorem c8_38_m_24 : rangeCheck 0 24 f8_38 = true := concatenate 0 12 12 c8_38_0 c8_38_1
private theorem c8_38_m_36 : rangeCheck 0 36 f8_38 = true := concatenate 0 24 12 c8_38_m_24 c8_38_2
private theorem c8_38_m_39 : rangeCheck 0 39 f8_38 = true := concatenate 0 36 3 c8_38_m_36 c8_38_3
private theorem h8_38 : StepInput 38 p s7_38 d8_38 t8_38 s8_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_38_m_39 (by omega) (by omega)
private def d9_38 : Vec := f5Fixture 11 38 9
private def t9_38 : Vec := f5Fixture 12 38 9
private def s9_38 : Vec := f5Fixture 10 38 9
private def f9_38 : Nat → Bool := streamI 38 p s8_38 d9_38 t9_38 s9_38 colsGL
private theorem c9_38_0 : rangeCheck 0 12 f9_38 = true := by decide +kernel
private theorem c9_38_1 : rangeCheck 12 12 f9_38 = true := by decide +kernel
private theorem c9_38_2 : rangeCheck 24 12 f9_38 = true := by decide +kernel
private theorem c9_38_3 : rangeCheck 36 3 f9_38 = true := by decide +kernel
private theorem c9_38_m_24 : rangeCheck 0 24 f9_38 = true := concatenate 0 12 12 c9_38_0 c9_38_1
private theorem c9_38_m_36 : rangeCheck 0 36 f9_38 = true := concatenate 0 24 12 c9_38_m_24 c9_38_2
private theorem c9_38_m_39 : rangeCheck 0 39 f9_38 = true := concatenate 0 36 3 c9_38_m_36 c9_38_3
private theorem h9_38 : StepInput 38 p s8_38 d9_38 t9_38 s9_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_38_m_39 (by omega) (by omega)
private def d10_38 : Vec := f5Fixture 11 38 10
private def t10_38 : Vec := f5Fixture 12 38 10
private def s10_38 : Vec := f5Fixture 10 38 10
private def f10_38 : Nat → Bool := streamI 38 p s9_38 d10_38 t10_38 s10_38 colsGL
private theorem c10_38_0 : rangeCheck 0 12 f10_38 = true := by decide +kernel
private theorem c10_38_1 : rangeCheck 12 12 f10_38 = true := by decide +kernel
private theorem c10_38_2 : rangeCheck 24 12 f10_38 = true := by decide +kernel
private theorem c10_38_3 : rangeCheck 36 3 f10_38 = true := by decide +kernel
private theorem c10_38_m_24 : rangeCheck 0 24 f10_38 = true := concatenate 0 12 12 c10_38_0 c10_38_1
private theorem c10_38_m_36 : rangeCheck 0 36 f10_38 = true := concatenate 0 24 12 c10_38_m_24 c10_38_2
private theorem c10_38_m_39 : rangeCheck 0 39 f10_38 = true := concatenate 0 36 3 c10_38_m_36 c10_38_3
private theorem h10_38 : StepInput 38 p s9_38 d10_38 t10_38 s10_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_38_m_39 (by omega) (by omega)
private def d11_38 : Vec := f5Fixture 11 38 11
private def t11_38 : Vec := f5Fixture 12 38 11
private def s11_38 : Vec := f5Fixture 10 38 11
private def f11_38 : Nat → Bool := streamI 38 p s10_38 d11_38 t11_38 s11_38 cols0
private theorem c11_38_0 : rangeCheck 0 12 f11_38 = true := by decide +kernel
private theorem c11_38_1 : rangeCheck 12 12 f11_38 = true := by decide +kernel
private theorem c11_38_2 : rangeCheck 24 12 f11_38 = true := by decide +kernel
private theorem c11_38_3 : rangeCheck 36 3 f11_38 = true := by decide +kernel
private theorem c11_38_m_24 : rangeCheck 0 24 f11_38 = true := concatenate 0 12 12 c11_38_0 c11_38_1
private theorem c11_38_m_36 : rangeCheck 0 36 f11_38 = true := concatenate 0 24 12 c11_38_m_24 c11_38_2
private theorem c11_38_m_39 : rangeCheck 0 39 f11_38 = true := concatenate 0 36 3 c11_38_m_36 c11_38_3
private theorem h11_38 : StepInput 38 p s10_38 d11_38 t11_38 s11_38 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_38_m_39 (by omega) (by omega)
private def sums_38 : Vec := f5Fixture 13 38 0
private theorem rr_38_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_38 sums_38) = true := by decide +kernel
private theorem rr_38_1 : rangeCheck 24 15 (fun z => rootRowOK z a s11_38 sums_38) = true := by decide +kernel
private theorem rr_38_m_39 : rangeCheck 0 39 (fun z => rootRowOK z a s11_38 sums_38) = true := concatenate 0 24 15 rr_38_0 rr_38_1
private theorem root_38 : rootRaw 38 p a s11_38 = 2432397563874537712054555823608059348652 := by
  rw [root_rows 38 p a s11_38 sums_38 (fun z hz => checked_range rr_38_m_39 (by omega) (by omega))]; decide +kernel
private theorem rm_38_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_38.getD z 0)) = true := by decide +kernel
private theorem rm_38_1 : rangeCheck 24 15 (fun z => rowMaxOK z (s5_38.getD z 0)) = true := by decide +kernel
private theorem rm_38_m_39 : rangeCheck 0 39 (fun z => rowMaxOK z (s5_38.getD z 0)) = true := concatenate 0 24 15 rm_38_0 rm_38_1
private theorem lo6val_38 : lower6Raw 38 p s5_38 = f5PredLo6 38 := by decide +kernel
private theorem state5_38 : f5State5 38 = matrix 38 s5_38 := by
  have ok := setup67.down (by decide : 38 ≤ 67)
  have hp : WeightsCorrect 38 (bins 16 38) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 38 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 38 s0_38 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_38_m_39 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 38 ≤ 113) _ _ p s0_38 d1_38 t1_38 s1_38 colsGL hp hkGL h1_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s1_38 d2_38 t2_38 s2_38 colsGL hp hkGL h2_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s2_38 d3_38 t3_38 s3_38 colsGL hp hkGL h3_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s3_38 d4_38 t4_38 s4_38 colsGL hp hkGL h4_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s4_38 d5_38 t5_38 s5_38 colsGL hp hkGL h5_38]
theorem lower6_38 (pick : Nat → Nat) (hpick : ∀ z ≤ 38, pick z ≤ z) :
    round (sum (38 + 1) fun z => read (bins 16 38) 38 z * read (f5State5 38) z (pick z)) ≤ f5PredLo6 38 := by
  have ok := setup67.down (by decide : 38 ≤ 67)
  rw [state5_38]
  exact (lower6_bound p s5_38 ok.weights (fun z hz => checked_range rm_38_m_39 (by omega) (by omega)) pick hpick).trans_eq lo6val_38
theorem replay_38 : f5Inside 38 = f5Predicted 38 := by
  have ok := setup67.down (by decide : 38 ≤ 67)
  have hp : WeightsCorrect 38 (bins 16 38) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 38 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 38 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 38 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_38]
  rw [mat_step (by decide : 38 ≤ 113) _ _ p s5_38 d6_38 t6_38 s6_38 colsG hp hkG h6_38]; simp only [iterate]
  rw [mat_step (by decide : 38 ≤ 113) _ _ p s6_38 d7_38 t7_38 s7_38 colsGL hp hkGL h7_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s7_38 d8_38 t8_38 s8_38 colsGL hp hkGL h8_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s8_38 d9_38 t9_38 s9_38 colsGL hp hkGL h9_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s9_38 d10_38 t10_38 s10_38 colsGL hp hkGL h10_38,
      mat_step (by decide : 38 ≤ 113) _ _ p s10_38 d11_38 t11_38 s11_38 cols0 hp hk0 h11_38]
  exact ((root_correct p a s11_38 ok.weights ok.initial).trans root_38).trans (by decide +kernel)
private def u0_38 : Vec := f5Fixture 14 38 0
private theorem ust_38_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_38.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_38_1 : rangeCheck 24 15 (fun z => fastStartOK z (u0_38.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_38_m_39 : rangeCheck 0 39 (fun z => fastStartOK z (u0_38.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 15 ust_38_0 ust_38_1
private def ud1_38 : Vec := f5Fixture 15 38 1
private def ut1_38 : Vec := f5Fixture 16 38 1
private def u1_38 : Vec := f5Fixture 14 38 1
private def uf1_38 : Nat → Bool := streamI 38 p u0_38 ud1_38 ut1_38 u1_38 colsGL
private theorem uc1_38_0 : rangeCheck 0 12 uf1_38 = true := by decide +kernel
private theorem uc1_38_1 : rangeCheck 12 12 uf1_38 = true := by decide +kernel
private theorem uc1_38_2 : rangeCheck 24 12 uf1_38 = true := by decide +kernel
private theorem uc1_38_3 : rangeCheck 36 3 uf1_38 = true := by decide +kernel
private theorem uc1_38_m_24 : rangeCheck 0 24 uf1_38 = true := concatenate 0 12 12 uc1_38_0 uc1_38_1
private theorem uc1_38_m_36 : rangeCheck 0 36 uf1_38 = true := concatenate 0 24 12 uc1_38_m_24 uc1_38_2
private theorem uc1_38_m_39 : rangeCheck 0 39 uf1_38 = true := concatenate 0 36 3 uc1_38_m_36 uc1_38_3
private theorem uh1_38 : StepInput 38 p u0_38 ud1_38 ut1_38 u1_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_38_m_39 (by omega) (by omega)
private def ud2_38 : Vec := f5Fixture 15 38 2
private def ut2_38 : Vec := f5Fixture 16 38 2
private def u2_38 : Vec := f5Fixture 14 38 2
private def uf2_38 : Nat → Bool := streamI 38 p u1_38 ud2_38 ut2_38 u2_38 colsGL
private theorem uc2_38_0 : rangeCheck 0 12 uf2_38 = true := by decide +kernel
private theorem uc2_38_1 : rangeCheck 12 12 uf2_38 = true := by decide +kernel
private theorem uc2_38_2 : rangeCheck 24 12 uf2_38 = true := by decide +kernel
private theorem uc2_38_3 : rangeCheck 36 3 uf2_38 = true := by decide +kernel
private theorem uc2_38_m_24 : rangeCheck 0 24 uf2_38 = true := concatenate 0 12 12 uc2_38_0 uc2_38_1
private theorem uc2_38_m_36 : rangeCheck 0 36 uf2_38 = true := concatenate 0 24 12 uc2_38_m_24 uc2_38_2
private theorem uc2_38_m_39 : rangeCheck 0 39 uf2_38 = true := concatenate 0 36 3 uc2_38_m_36 uc2_38_3
private theorem uh2_38 : StepInput 38 p u1_38 ud2_38 ut2_38 u2_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_38_m_39 (by omega) (by omega)
private def ud3_38 : Vec := f5Fixture 15 38 3
private def ut3_38 : Vec := f5Fixture 16 38 3
private def u3_38 : Vec := f5Fixture 14 38 3
private def uf3_38 : Nat → Bool := streamI 38 p u2_38 ud3_38 ut3_38 u3_38 colsGL
private theorem uc3_38_0 : rangeCheck 0 12 uf3_38 = true := by decide +kernel
private theorem uc3_38_1 : rangeCheck 12 12 uf3_38 = true := by decide +kernel
private theorem uc3_38_2 : rangeCheck 24 12 uf3_38 = true := by decide +kernel
private theorem uc3_38_3 : rangeCheck 36 3 uf3_38 = true := by decide +kernel
private theorem uc3_38_m_24 : rangeCheck 0 24 uf3_38 = true := concatenate 0 12 12 uc3_38_0 uc3_38_1
private theorem uc3_38_m_36 : rangeCheck 0 36 uf3_38 = true := concatenate 0 24 12 uc3_38_m_24 uc3_38_2
private theorem uc3_38_m_39 : rangeCheck 0 39 uf3_38 = true := concatenate 0 36 3 uc3_38_m_36 uc3_38_3
private theorem uh3_38 : StepInput 38 p u2_38 ud3_38 ut3_38 u3_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_38_m_39 (by omega) (by omega)
private def ud4_38 : Vec := f5Fixture 15 38 4
private def ut4_38 : Vec := f5Fixture 16 38 4
private def u4_38 : Vec := f5Fixture 14 38 4
private def uf4_38 : Nat → Bool := streamI 38 p u3_38 ud4_38 ut4_38 u4_38 colsGL
private theorem uc4_38_0 : rangeCheck 0 12 uf4_38 = true := by decide +kernel
private theorem uc4_38_1 : rangeCheck 12 12 uf4_38 = true := by decide +kernel
private theorem uc4_38_2 : rangeCheck 24 12 uf4_38 = true := by decide +kernel
private theorem uc4_38_3 : rangeCheck 36 3 uf4_38 = true := by decide +kernel
private theorem uc4_38_m_24 : rangeCheck 0 24 uf4_38 = true := concatenate 0 12 12 uc4_38_0 uc4_38_1
private theorem uc4_38_m_36 : rangeCheck 0 36 uf4_38 = true := concatenate 0 24 12 uc4_38_m_24 uc4_38_2
private theorem uc4_38_m_39 : rangeCheck 0 39 uf4_38 = true := concatenate 0 36 3 uc4_38_m_36 uc4_38_3
private theorem uh4_38 : StepInput 38 p u3_38 ud4_38 ut4_38 u4_38 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_38_m_39 (by omega) (by omega)
private def ud5_38 : Vec := f5Fixture 15 38 5
private def ut5_38 : Vec := f5Fixture 16 38 5
private def u5_38 : Vec := f5Fixture 14 38 5
private def uf5_38 : Nat → Bool := streamI 38 p u4_38 ud5_38 ut5_38 u5_38 cols0
private theorem uc5_38_0 : rangeCheck 0 12 uf5_38 = true := by decide +kernel
private theorem uc5_38_1 : rangeCheck 12 12 uf5_38 = true := by decide +kernel
private theorem uc5_38_2 : rangeCheck 24 12 uf5_38 = true := by decide +kernel
private theorem uc5_38_3 : rangeCheck 36 3 uf5_38 = true := by decide +kernel
private theorem uc5_38_m_24 : rangeCheck 0 24 uf5_38 = true := concatenate 0 12 12 uc5_38_0 uc5_38_1
private theorem uc5_38_m_36 : rangeCheck 0 36 uf5_38 = true := concatenate 0 24 12 uc5_38_m_24 uc5_38_2
private theorem uc5_38_m_39 : rangeCheck 0 39 uf5_38 = true := concatenate 0 36 3 uc5_38_m_36 uc5_38_3
private theorem uh5_38 : StepInput 38 p u4_38 ud5_38 ut5_38 u5_38 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_38_m_39 (by omega) (by omega)
private def usums_38 : Vec := f5Fixture 17 38 0
private theorem urr_38_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_38 usums_38) = true := by decide +kernel
private theorem urr_38_1 : rangeCheck 24 15 (fun z => rootRowOK z a u5_38 usums_38) = true := by decide +kernel
private theorem urr_38_m_39 : rangeCheck 0 39 (fun z => rootRowOK z a u5_38 usums_38) = true := concatenate 0 24 15 urr_38_0 urr_38_1
private theorem uroot_38 : rootRaw 38 p a u5_38 = 189715891199186461031131463442541617852968243877336771 := by
  rw [root_rows 38 p a u5_38 usums_38 (fun z hz => checked_range urr_38_m_39 (by omega) (by omega))]; decide +kernel
theorem upper6_38 : f5InUpper6 38 = f5PredUp6 38 := by
  have ok := setup67.down (by decide : 38 ≤ 67)
  have hp : WeightsCorrect 38 (bins 16 38) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 38 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 38 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 38 u0_38 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_38_m_39 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 38 ≤ 113) _ _ p u0_38 ud1_38 ut1_38 u1_38 colsGL hp hkGL uh1_38,
      mat_step (by decide : 38 ≤ 113) _ _ p u1_38 ud2_38 ut2_38 u2_38 colsGL hp hkGL uh2_38,
      mat_step (by decide : 38 ≤ 113) _ _ p u2_38 ud3_38 ut3_38 u3_38 colsGL hp hkGL uh3_38,
      mat_step (by decide : 38 ≤ 113) _ _ p u3_38 ud4_38 ut4_38 u4_38 colsGL hp hkGL uh4_38,
      mat_step (by decide : 38 ≤ 113) _ _ p u4_38 ud5_38 ut5_38 u5_38 cols0 hp hk0 uh5_38]
  exact ((root_correct p a u5_38 ok.weights ok.initial).trans uroot_38).trans (by decide +kernel)
end Q38

section Q39
private def s0_39 : Vec := f5Fixture 10 39 0
private theorem st_39_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_39.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_39_1 : rangeCheck 24 16 (fun z => fastStartOK z (s0_39.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_39_m_40 : rangeCheck 0 40 (fun z => fastStartOK z (s0_39.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 16 st_39_0 st_39_1
private def d1_39 : Vec := f5Fixture 11 39 1
private def t1_39 : Vec := f5Fixture 12 39 1
private def s1_39 : Vec := f5Fixture 10 39 1
private def f1_39 : Nat → Bool := streamI 39 p s0_39 d1_39 t1_39 s1_39 colsGL
private theorem c1_39_0 : rangeCheck 0 12 f1_39 = true := by decide +kernel
private theorem c1_39_1 : rangeCheck 12 12 f1_39 = true := by decide +kernel
private theorem c1_39_2 : rangeCheck 24 12 f1_39 = true := by decide +kernel
private theorem c1_39_3 : rangeCheck 36 4 f1_39 = true := by decide +kernel
private theorem c1_39_m_24 : rangeCheck 0 24 f1_39 = true := concatenate 0 12 12 c1_39_0 c1_39_1
private theorem c1_39_m_36 : rangeCheck 0 36 f1_39 = true := concatenate 0 24 12 c1_39_m_24 c1_39_2
private theorem c1_39_m_40 : rangeCheck 0 40 f1_39 = true := concatenate 0 36 4 c1_39_m_36 c1_39_3
private theorem h1_39 : StepInput 39 p s0_39 d1_39 t1_39 s1_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_39_m_40 (by omega) (by omega)
private def d2_39 : Vec := f5Fixture 11 39 2
private def t2_39 : Vec := f5Fixture 12 39 2
private def s2_39 : Vec := f5Fixture 10 39 2
private def f2_39 : Nat → Bool := streamI 39 p s1_39 d2_39 t2_39 s2_39 colsGL
private theorem c2_39_0 : rangeCheck 0 12 f2_39 = true := by decide +kernel
private theorem c2_39_1 : rangeCheck 12 12 f2_39 = true := by decide +kernel
private theorem c2_39_2 : rangeCheck 24 12 f2_39 = true := by decide +kernel
private theorem c2_39_3 : rangeCheck 36 4 f2_39 = true := by decide +kernel
private theorem c2_39_m_24 : rangeCheck 0 24 f2_39 = true := concatenate 0 12 12 c2_39_0 c2_39_1
private theorem c2_39_m_36 : rangeCheck 0 36 f2_39 = true := concatenate 0 24 12 c2_39_m_24 c2_39_2
private theorem c2_39_m_40 : rangeCheck 0 40 f2_39 = true := concatenate 0 36 4 c2_39_m_36 c2_39_3
private theorem h2_39 : StepInput 39 p s1_39 d2_39 t2_39 s2_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_39_m_40 (by omega) (by omega)
private def d3_39 : Vec := f5Fixture 11 39 3
private def t3_39 : Vec := f5Fixture 12 39 3
private def s3_39 : Vec := f5Fixture 10 39 3
private def f3_39 : Nat → Bool := streamI 39 p s2_39 d3_39 t3_39 s3_39 colsGL
private theorem c3_39_0 : rangeCheck 0 12 f3_39 = true := by decide +kernel
private theorem c3_39_1 : rangeCheck 12 12 f3_39 = true := by decide +kernel
private theorem c3_39_2 : rangeCheck 24 12 f3_39 = true := by decide +kernel
private theorem c3_39_3 : rangeCheck 36 4 f3_39 = true := by decide +kernel
private theorem c3_39_m_24 : rangeCheck 0 24 f3_39 = true := concatenate 0 12 12 c3_39_0 c3_39_1
private theorem c3_39_m_36 : rangeCheck 0 36 f3_39 = true := concatenate 0 24 12 c3_39_m_24 c3_39_2
private theorem c3_39_m_40 : rangeCheck 0 40 f3_39 = true := concatenate 0 36 4 c3_39_m_36 c3_39_3
private theorem h3_39 : StepInput 39 p s2_39 d3_39 t3_39 s3_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_39_m_40 (by omega) (by omega)
private def d4_39 : Vec := f5Fixture 11 39 4
private def t4_39 : Vec := f5Fixture 12 39 4
private def s4_39 : Vec := f5Fixture 10 39 4
private def f4_39 : Nat → Bool := streamI 39 p s3_39 d4_39 t4_39 s4_39 colsGL
private theorem c4_39_0 : rangeCheck 0 12 f4_39 = true := by decide +kernel
private theorem c4_39_1 : rangeCheck 12 12 f4_39 = true := by decide +kernel
private theorem c4_39_2 : rangeCheck 24 12 f4_39 = true := by decide +kernel
private theorem c4_39_3 : rangeCheck 36 4 f4_39 = true := by decide +kernel
private theorem c4_39_m_24 : rangeCheck 0 24 f4_39 = true := concatenate 0 12 12 c4_39_0 c4_39_1
private theorem c4_39_m_36 : rangeCheck 0 36 f4_39 = true := concatenate 0 24 12 c4_39_m_24 c4_39_2
private theorem c4_39_m_40 : rangeCheck 0 40 f4_39 = true := concatenate 0 36 4 c4_39_m_36 c4_39_3
private theorem h4_39 : StepInput 39 p s3_39 d4_39 t4_39 s4_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_39_m_40 (by omega) (by omega)
private def d5_39 : Vec := f5Fixture 11 39 5
private def t5_39 : Vec := f5Fixture 12 39 5
private def s5_39 : Vec := f5Fixture 10 39 5
private def f5_39 : Nat → Bool := streamI 39 p s4_39 d5_39 t5_39 s5_39 colsGL
private theorem c5_39_0 : rangeCheck 0 12 f5_39 = true := by decide +kernel
private theorem c5_39_1 : rangeCheck 12 12 f5_39 = true := by decide +kernel
private theorem c5_39_2 : rangeCheck 24 12 f5_39 = true := by decide +kernel
private theorem c5_39_3 : rangeCheck 36 4 f5_39 = true := by decide +kernel
private theorem c5_39_m_24 : rangeCheck 0 24 f5_39 = true := concatenate 0 12 12 c5_39_0 c5_39_1
private theorem c5_39_m_36 : rangeCheck 0 36 f5_39 = true := concatenate 0 24 12 c5_39_m_24 c5_39_2
private theorem c5_39_m_40 : rangeCheck 0 40 f5_39 = true := concatenate 0 36 4 c5_39_m_36 c5_39_3
private theorem h5_39 : StepInput 39 p s4_39 d5_39 t5_39 s5_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_39_m_40 (by omega) (by omega)
private def d6_39 : Vec := f5Fixture 11 39 6
private def t6_39 : Vec := f5Fixture 12 39 6
private def s6_39 : Vec := f5Fixture 10 39 6
private def f6_39 : Nat → Bool := streamI 39 p s5_39 d6_39 t6_39 s6_39 colsG
private theorem c6_39_0 : rangeCheck 0 12 f6_39 = true := by decide +kernel
private theorem c6_39_1 : rangeCheck 12 12 f6_39 = true := by decide +kernel
private theorem c6_39_2 : rangeCheck 24 12 f6_39 = true := by decide +kernel
private theorem c6_39_3 : rangeCheck 36 4 f6_39 = true := by decide +kernel
private theorem c6_39_m_24 : rangeCheck 0 24 f6_39 = true := concatenate 0 12 12 c6_39_0 c6_39_1
private theorem c6_39_m_36 : rangeCheck 0 36 f6_39 = true := concatenate 0 24 12 c6_39_m_24 c6_39_2
private theorem c6_39_m_40 : rangeCheck 0 40 f6_39 = true := concatenate 0 36 4 c6_39_m_36 c6_39_3
private theorem h6_39 : StepInput 39 p s5_39 d6_39 t6_39 s6_39 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_39_m_40 (by omega) (by omega)
private def d7_39 : Vec := f5Fixture 11 39 7
private def t7_39 : Vec := f5Fixture 12 39 7
private def s7_39 : Vec := f5Fixture 10 39 7
private def f7_39 : Nat → Bool := streamI 39 p s6_39 d7_39 t7_39 s7_39 colsGL
private theorem c7_39_0 : rangeCheck 0 12 f7_39 = true := by decide +kernel
private theorem c7_39_1 : rangeCheck 12 12 f7_39 = true := by decide +kernel
private theorem c7_39_2 : rangeCheck 24 12 f7_39 = true := by decide +kernel
private theorem c7_39_3 : rangeCheck 36 4 f7_39 = true := by decide +kernel
private theorem c7_39_m_24 : rangeCheck 0 24 f7_39 = true := concatenate 0 12 12 c7_39_0 c7_39_1
private theorem c7_39_m_36 : rangeCheck 0 36 f7_39 = true := concatenate 0 24 12 c7_39_m_24 c7_39_2
private theorem c7_39_m_40 : rangeCheck 0 40 f7_39 = true := concatenate 0 36 4 c7_39_m_36 c7_39_3
private theorem h7_39 : StepInput 39 p s6_39 d7_39 t7_39 s7_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_39_m_40 (by omega) (by omega)
private def d8_39 : Vec := f5Fixture 11 39 8
private def t8_39 : Vec := f5Fixture 12 39 8
private def s8_39 : Vec := f5Fixture 10 39 8
private def f8_39 : Nat → Bool := streamI 39 p s7_39 d8_39 t8_39 s8_39 colsGL
private theorem c8_39_0 : rangeCheck 0 12 f8_39 = true := by decide +kernel
private theorem c8_39_1 : rangeCheck 12 12 f8_39 = true := by decide +kernel
private theorem c8_39_2 : rangeCheck 24 12 f8_39 = true := by decide +kernel
private theorem c8_39_3 : rangeCheck 36 4 f8_39 = true := by decide +kernel
private theorem c8_39_m_24 : rangeCheck 0 24 f8_39 = true := concatenate 0 12 12 c8_39_0 c8_39_1
private theorem c8_39_m_36 : rangeCheck 0 36 f8_39 = true := concatenate 0 24 12 c8_39_m_24 c8_39_2
private theorem c8_39_m_40 : rangeCheck 0 40 f8_39 = true := concatenate 0 36 4 c8_39_m_36 c8_39_3
private theorem h8_39 : StepInput 39 p s7_39 d8_39 t8_39 s8_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_39_m_40 (by omega) (by omega)
private def d9_39 : Vec := f5Fixture 11 39 9
private def t9_39 : Vec := f5Fixture 12 39 9
private def s9_39 : Vec := f5Fixture 10 39 9
private def f9_39 : Nat → Bool := streamI 39 p s8_39 d9_39 t9_39 s9_39 colsGL
private theorem c9_39_0 : rangeCheck 0 12 f9_39 = true := by decide +kernel
private theorem c9_39_1 : rangeCheck 12 12 f9_39 = true := by decide +kernel
private theorem c9_39_2 : rangeCheck 24 12 f9_39 = true := by decide +kernel
private theorem c9_39_3 : rangeCheck 36 4 f9_39 = true := by decide +kernel
private theorem c9_39_m_24 : rangeCheck 0 24 f9_39 = true := concatenate 0 12 12 c9_39_0 c9_39_1
private theorem c9_39_m_36 : rangeCheck 0 36 f9_39 = true := concatenate 0 24 12 c9_39_m_24 c9_39_2
private theorem c9_39_m_40 : rangeCheck 0 40 f9_39 = true := concatenate 0 36 4 c9_39_m_36 c9_39_3
private theorem h9_39 : StepInput 39 p s8_39 d9_39 t9_39 s9_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_39_m_40 (by omega) (by omega)
private def d10_39 : Vec := f5Fixture 11 39 10
private def t10_39 : Vec := f5Fixture 12 39 10
private def s10_39 : Vec := f5Fixture 10 39 10
private def f10_39 : Nat → Bool := streamI 39 p s9_39 d10_39 t10_39 s10_39 colsGL
private theorem c10_39_0 : rangeCheck 0 12 f10_39 = true := by decide +kernel
private theorem c10_39_1 : rangeCheck 12 12 f10_39 = true := by decide +kernel
private theorem c10_39_2 : rangeCheck 24 12 f10_39 = true := by decide +kernel
private theorem c10_39_3 : rangeCheck 36 4 f10_39 = true := by decide +kernel
private theorem c10_39_m_24 : rangeCheck 0 24 f10_39 = true := concatenate 0 12 12 c10_39_0 c10_39_1
private theorem c10_39_m_36 : rangeCheck 0 36 f10_39 = true := concatenate 0 24 12 c10_39_m_24 c10_39_2
private theorem c10_39_m_40 : rangeCheck 0 40 f10_39 = true := concatenate 0 36 4 c10_39_m_36 c10_39_3
private theorem h10_39 : StepInput 39 p s9_39 d10_39 t10_39 s10_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_39_m_40 (by omega) (by omega)
private def d11_39 : Vec := f5Fixture 11 39 11
private def t11_39 : Vec := f5Fixture 12 39 11
private def s11_39 : Vec := f5Fixture 10 39 11
private def f11_39 : Nat → Bool := streamI 39 p s10_39 d11_39 t11_39 s11_39 cols0
private theorem c11_39_0 : rangeCheck 0 12 f11_39 = true := by decide +kernel
private theorem c11_39_1 : rangeCheck 12 12 f11_39 = true := by decide +kernel
private theorem c11_39_2 : rangeCheck 24 12 f11_39 = true := by decide +kernel
private theorem c11_39_3 : rangeCheck 36 4 f11_39 = true := by decide +kernel
private theorem c11_39_m_24 : rangeCheck 0 24 f11_39 = true := concatenate 0 12 12 c11_39_0 c11_39_1
private theorem c11_39_m_36 : rangeCheck 0 36 f11_39 = true := concatenate 0 24 12 c11_39_m_24 c11_39_2
private theorem c11_39_m_40 : rangeCheck 0 40 f11_39 = true := concatenate 0 36 4 c11_39_m_36 c11_39_3
private theorem h11_39 : StepInput 39 p s10_39 d11_39 t11_39 s11_39 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_39_m_40 (by omega) (by omega)
private def sums_39 : Vec := f5Fixture 13 39 0
private theorem rr_39_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_39 sums_39) = true := by decide +kernel
private theorem rr_39_1 : rangeCheck 24 16 (fun z => rootRowOK z a s11_39 sums_39) = true := by decide +kernel
private theorem rr_39_m_40 : rangeCheck 0 40 (fun z => rootRowOK z a s11_39 sums_39) = true := concatenate 0 24 16 rr_39_0 rr_39_1
private theorem root_39 : rootRaw 39 p a s11_39 = 3546315561247528164253631354349834506614 := by
  rw [root_rows 39 p a s11_39 sums_39 (fun z hz => checked_range rr_39_m_40 (by omega) (by omega))]; decide +kernel
private theorem rm_39_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_39.getD z 0)) = true := by decide +kernel
private theorem rm_39_1 : rangeCheck 24 16 (fun z => rowMaxOK z (s5_39.getD z 0)) = true := by decide +kernel
private theorem rm_39_m_40 : rangeCheck 0 40 (fun z => rowMaxOK z (s5_39.getD z 0)) = true := concatenate 0 24 16 rm_39_0 rm_39_1
private theorem lo6val_39 : lower6Raw 39 p s5_39 = f5PredLo6 39 := by decide +kernel
private theorem state5_39 : f5State5 39 = matrix 39 s5_39 := by
  have ok := setup67.down (by decide : 39 ≤ 67)
  have hp : WeightsCorrect 39 (bins 16 39) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 39 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 39 s0_39 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_39_m_40 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 39 ≤ 113) _ _ p s0_39 d1_39 t1_39 s1_39 colsGL hp hkGL h1_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s1_39 d2_39 t2_39 s2_39 colsGL hp hkGL h2_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s2_39 d3_39 t3_39 s3_39 colsGL hp hkGL h3_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s3_39 d4_39 t4_39 s4_39 colsGL hp hkGL h4_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s4_39 d5_39 t5_39 s5_39 colsGL hp hkGL h5_39]
theorem lower6_39 (pick : Nat → Nat) (hpick : ∀ z ≤ 39, pick z ≤ z) :
    round (sum (39 + 1) fun z => read (bins 16 39) 39 z * read (f5State5 39) z (pick z)) ≤ f5PredLo6 39 := by
  have ok := setup67.down (by decide : 39 ≤ 67)
  rw [state5_39]
  exact (lower6_bound p s5_39 ok.weights (fun z hz => checked_range rm_39_m_40 (by omega) (by omega)) pick hpick).trans_eq lo6val_39
theorem replay_39 : f5Inside 39 = f5Predicted 39 := by
  have ok := setup67.down (by decide : 39 ≤ 67)
  have hp : WeightsCorrect 39 (bins 16 39) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 39 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 39 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 39 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_39]
  rw [mat_step (by decide : 39 ≤ 113) _ _ p s5_39 d6_39 t6_39 s6_39 colsG hp hkG h6_39]; simp only [iterate]
  rw [mat_step (by decide : 39 ≤ 113) _ _ p s6_39 d7_39 t7_39 s7_39 colsGL hp hkGL h7_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s7_39 d8_39 t8_39 s8_39 colsGL hp hkGL h8_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s8_39 d9_39 t9_39 s9_39 colsGL hp hkGL h9_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s9_39 d10_39 t10_39 s10_39 colsGL hp hkGL h10_39,
      mat_step (by decide : 39 ≤ 113) _ _ p s10_39 d11_39 t11_39 s11_39 cols0 hp hk0 h11_39]
  exact ((root_correct p a s11_39 ok.weights ok.initial).trans root_39).trans (by decide +kernel)
private def u0_39 : Vec := f5Fixture 14 39 0
private theorem ust_39_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_39.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_39_1 : rangeCheck 24 16 (fun z => fastStartOK z (u0_39.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_39_m_40 : rangeCheck 0 40 (fun z => fastStartOK z (u0_39.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 16 ust_39_0 ust_39_1
private def ud1_39 : Vec := f5Fixture 15 39 1
private def ut1_39 : Vec := f5Fixture 16 39 1
private def u1_39 : Vec := f5Fixture 14 39 1
private def uf1_39 : Nat → Bool := streamI 39 p u0_39 ud1_39 ut1_39 u1_39 colsGL
private theorem uc1_39_0 : rangeCheck 0 12 uf1_39 = true := by decide +kernel
private theorem uc1_39_1 : rangeCheck 12 12 uf1_39 = true := by decide +kernel
private theorem uc1_39_2 : rangeCheck 24 12 uf1_39 = true := by decide +kernel
private theorem uc1_39_3 : rangeCheck 36 4 uf1_39 = true := by decide +kernel
private theorem uc1_39_m_24 : rangeCheck 0 24 uf1_39 = true := concatenate 0 12 12 uc1_39_0 uc1_39_1
private theorem uc1_39_m_36 : rangeCheck 0 36 uf1_39 = true := concatenate 0 24 12 uc1_39_m_24 uc1_39_2
private theorem uc1_39_m_40 : rangeCheck 0 40 uf1_39 = true := concatenate 0 36 4 uc1_39_m_36 uc1_39_3
private theorem uh1_39 : StepInput 39 p u0_39 ud1_39 ut1_39 u1_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_39_m_40 (by omega) (by omega)
private def ud2_39 : Vec := f5Fixture 15 39 2
private def ut2_39 : Vec := f5Fixture 16 39 2
private def u2_39 : Vec := f5Fixture 14 39 2
private def uf2_39 : Nat → Bool := streamI 39 p u1_39 ud2_39 ut2_39 u2_39 colsGL
private theorem uc2_39_0 : rangeCheck 0 12 uf2_39 = true := by decide +kernel
private theorem uc2_39_1 : rangeCheck 12 12 uf2_39 = true := by decide +kernel
private theorem uc2_39_2 : rangeCheck 24 12 uf2_39 = true := by decide +kernel
private theorem uc2_39_3 : rangeCheck 36 4 uf2_39 = true := by decide +kernel
private theorem uc2_39_m_24 : rangeCheck 0 24 uf2_39 = true := concatenate 0 12 12 uc2_39_0 uc2_39_1
private theorem uc2_39_m_36 : rangeCheck 0 36 uf2_39 = true := concatenate 0 24 12 uc2_39_m_24 uc2_39_2
private theorem uc2_39_m_40 : rangeCheck 0 40 uf2_39 = true := concatenate 0 36 4 uc2_39_m_36 uc2_39_3
private theorem uh2_39 : StepInput 39 p u1_39 ud2_39 ut2_39 u2_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_39_m_40 (by omega) (by omega)
private def ud3_39 : Vec := f5Fixture 15 39 3
private def ut3_39 : Vec := f5Fixture 16 39 3
private def u3_39 : Vec := f5Fixture 14 39 3
private def uf3_39 : Nat → Bool := streamI 39 p u2_39 ud3_39 ut3_39 u3_39 colsGL
private theorem uc3_39_0 : rangeCheck 0 12 uf3_39 = true := by decide +kernel
private theorem uc3_39_1 : rangeCheck 12 12 uf3_39 = true := by decide +kernel
private theorem uc3_39_2 : rangeCheck 24 12 uf3_39 = true := by decide +kernel
private theorem uc3_39_3 : rangeCheck 36 4 uf3_39 = true := by decide +kernel
private theorem uc3_39_m_24 : rangeCheck 0 24 uf3_39 = true := concatenate 0 12 12 uc3_39_0 uc3_39_1
private theorem uc3_39_m_36 : rangeCheck 0 36 uf3_39 = true := concatenate 0 24 12 uc3_39_m_24 uc3_39_2
private theorem uc3_39_m_40 : rangeCheck 0 40 uf3_39 = true := concatenate 0 36 4 uc3_39_m_36 uc3_39_3
private theorem uh3_39 : StepInput 39 p u2_39 ud3_39 ut3_39 u3_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_39_m_40 (by omega) (by omega)
private def ud4_39 : Vec := f5Fixture 15 39 4
private def ut4_39 : Vec := f5Fixture 16 39 4
private def u4_39 : Vec := f5Fixture 14 39 4
private def uf4_39 : Nat → Bool := streamI 39 p u3_39 ud4_39 ut4_39 u4_39 colsGL
private theorem uc4_39_0 : rangeCheck 0 12 uf4_39 = true := by decide +kernel
private theorem uc4_39_1 : rangeCheck 12 12 uf4_39 = true := by decide +kernel
private theorem uc4_39_2 : rangeCheck 24 12 uf4_39 = true := by decide +kernel
private theorem uc4_39_3 : rangeCheck 36 4 uf4_39 = true := by decide +kernel
private theorem uc4_39_m_24 : rangeCheck 0 24 uf4_39 = true := concatenate 0 12 12 uc4_39_0 uc4_39_1
private theorem uc4_39_m_36 : rangeCheck 0 36 uf4_39 = true := concatenate 0 24 12 uc4_39_m_24 uc4_39_2
private theorem uc4_39_m_40 : rangeCheck 0 40 uf4_39 = true := concatenate 0 36 4 uc4_39_m_36 uc4_39_3
private theorem uh4_39 : StepInput 39 p u3_39 ud4_39 ut4_39 u4_39 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_39_m_40 (by omega) (by omega)
private def ud5_39 : Vec := f5Fixture 15 39 5
private def ut5_39 : Vec := f5Fixture 16 39 5
private def u5_39 : Vec := f5Fixture 14 39 5
private def uf5_39 : Nat → Bool := streamI 39 p u4_39 ud5_39 ut5_39 u5_39 cols0
private theorem uc5_39_0 : rangeCheck 0 12 uf5_39 = true := by decide +kernel
private theorem uc5_39_1 : rangeCheck 12 12 uf5_39 = true := by decide +kernel
private theorem uc5_39_2 : rangeCheck 24 12 uf5_39 = true := by decide +kernel
private theorem uc5_39_3 : rangeCheck 36 4 uf5_39 = true := by decide +kernel
private theorem uc5_39_m_24 : rangeCheck 0 24 uf5_39 = true := concatenate 0 12 12 uc5_39_0 uc5_39_1
private theorem uc5_39_m_36 : rangeCheck 0 36 uf5_39 = true := concatenate 0 24 12 uc5_39_m_24 uc5_39_2
private theorem uc5_39_m_40 : rangeCheck 0 40 uf5_39 = true := concatenate 0 36 4 uc5_39_m_36 uc5_39_3
private theorem uh5_39 : StepInput 39 p u4_39 ud5_39 ut5_39 u5_39 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_39_m_40 (by omega) (by omega)
private def usums_39 : Vec := f5Fixture 17 39 0
private theorem urr_39_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_39 usums_39) = true := by decide +kernel
private theorem urr_39_1 : rangeCheck 24 16 (fun z => rootRowOK z a u5_39 usums_39) = true := by decide +kernel
private theorem urr_39_m_40 : rangeCheck 0 40 (fun z => rootRowOK z a u5_39 usums_39) = true := concatenate 0 24 16 urr_39_0 urr_39_1
private theorem uroot_39 : rootRaw 39 p a u5_39 = 231843784944820930257648881306805632504759008424559373 := by
  rw [root_rows 39 p a u5_39 usums_39 (fun z hz => checked_range urr_39_m_40 (by omega) (by omega))]; decide +kernel
theorem upper6_39 : f5InUpper6 39 = f5PredUp6 39 := by
  have ok := setup67.down (by decide : 39 ≤ 67)
  have hp : WeightsCorrect 39 (bins 16 39) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 39 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 39 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 39 u0_39 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_39_m_40 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 39 ≤ 113) _ _ p u0_39 ud1_39 ut1_39 u1_39 colsGL hp hkGL uh1_39,
      mat_step (by decide : 39 ≤ 113) _ _ p u1_39 ud2_39 ut2_39 u2_39 colsGL hp hkGL uh2_39,
      mat_step (by decide : 39 ≤ 113) _ _ p u2_39 ud3_39 ut3_39 u3_39 colsGL hp hkGL uh3_39,
      mat_step (by decide : 39 ≤ 113) _ _ p u3_39 ud4_39 ut4_39 u4_39 colsGL hp hkGL uh4_39,
      mat_step (by decide : 39 ≤ 113) _ _ p u4_39 ud5_39 ut5_39 u5_39 cols0 hp hk0 uh5_39]
  exact ((root_correct p a u5_39 ok.weights ok.initial).trans uroot_39).trans (by decide +kernel)
end Q39

section Q40
private def s0_40 : Vec := f5Fixture 10 40 0
private theorem st_40_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_40.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_40_1 : rangeCheck 24 17 (fun z => fastStartOK z (s0_40.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_40_m_41 : rangeCheck 0 41 (fun z => fastStartOK z (s0_40.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 17 st_40_0 st_40_1
private def d1_40 : Vec := f5Fixture 11 40 1
private def t1_40 : Vec := f5Fixture 12 40 1
private def s1_40 : Vec := f5Fixture 10 40 1
private def f1_40 : Nat → Bool := streamI 40 p s0_40 d1_40 t1_40 s1_40 colsGL
private theorem c1_40_0 : rangeCheck 0 12 f1_40 = true := by decide +kernel
private theorem c1_40_1 : rangeCheck 12 12 f1_40 = true := by decide +kernel
private theorem c1_40_2 : rangeCheck 24 12 f1_40 = true := by decide +kernel
private theorem c1_40_3 : rangeCheck 36 5 f1_40 = true := by decide +kernel
private theorem c1_40_m_24 : rangeCheck 0 24 f1_40 = true := concatenate 0 12 12 c1_40_0 c1_40_1
private theorem c1_40_m_36 : rangeCheck 0 36 f1_40 = true := concatenate 0 24 12 c1_40_m_24 c1_40_2
private theorem c1_40_m_41 : rangeCheck 0 41 f1_40 = true := concatenate 0 36 5 c1_40_m_36 c1_40_3
private theorem h1_40 : StepInput 40 p s0_40 d1_40 t1_40 s1_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_40_m_41 (by omega) (by omega)
private def d2_40 : Vec := f5Fixture 11 40 2
private def t2_40 : Vec := f5Fixture 12 40 2
private def s2_40 : Vec := f5Fixture 10 40 2
private def f2_40 : Nat → Bool := streamI 40 p s1_40 d2_40 t2_40 s2_40 colsGL
private theorem c2_40_0 : rangeCheck 0 12 f2_40 = true := by decide +kernel
private theorem c2_40_1 : rangeCheck 12 12 f2_40 = true := by decide +kernel
private theorem c2_40_2 : rangeCheck 24 12 f2_40 = true := by decide +kernel
private theorem c2_40_3 : rangeCheck 36 5 f2_40 = true := by decide +kernel
private theorem c2_40_m_24 : rangeCheck 0 24 f2_40 = true := concatenate 0 12 12 c2_40_0 c2_40_1
private theorem c2_40_m_36 : rangeCheck 0 36 f2_40 = true := concatenate 0 24 12 c2_40_m_24 c2_40_2
private theorem c2_40_m_41 : rangeCheck 0 41 f2_40 = true := concatenate 0 36 5 c2_40_m_36 c2_40_3
private theorem h2_40 : StepInput 40 p s1_40 d2_40 t2_40 s2_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_40_m_41 (by omega) (by omega)
private def d3_40 : Vec := f5Fixture 11 40 3
private def t3_40 : Vec := f5Fixture 12 40 3
private def s3_40 : Vec := f5Fixture 10 40 3
private def f3_40 : Nat → Bool := streamI 40 p s2_40 d3_40 t3_40 s3_40 colsGL
private theorem c3_40_0 : rangeCheck 0 12 f3_40 = true := by decide +kernel
private theorem c3_40_1 : rangeCheck 12 12 f3_40 = true := by decide +kernel
private theorem c3_40_2 : rangeCheck 24 12 f3_40 = true := by decide +kernel
private theorem c3_40_3 : rangeCheck 36 5 f3_40 = true := by decide +kernel
private theorem c3_40_m_24 : rangeCheck 0 24 f3_40 = true := concatenate 0 12 12 c3_40_0 c3_40_1
private theorem c3_40_m_36 : rangeCheck 0 36 f3_40 = true := concatenate 0 24 12 c3_40_m_24 c3_40_2
private theorem c3_40_m_41 : rangeCheck 0 41 f3_40 = true := concatenate 0 36 5 c3_40_m_36 c3_40_3
private theorem h3_40 : StepInput 40 p s2_40 d3_40 t3_40 s3_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_40_m_41 (by omega) (by omega)
private def d4_40 : Vec := f5Fixture 11 40 4
private def t4_40 : Vec := f5Fixture 12 40 4
private def s4_40 : Vec := f5Fixture 10 40 4
private def f4_40 : Nat → Bool := streamI 40 p s3_40 d4_40 t4_40 s4_40 colsGL
private theorem c4_40_0 : rangeCheck 0 12 f4_40 = true := by decide +kernel
private theorem c4_40_1 : rangeCheck 12 12 f4_40 = true := by decide +kernel
private theorem c4_40_2 : rangeCheck 24 12 f4_40 = true := by decide +kernel
private theorem c4_40_3 : rangeCheck 36 5 f4_40 = true := by decide +kernel
private theorem c4_40_m_24 : rangeCheck 0 24 f4_40 = true := concatenate 0 12 12 c4_40_0 c4_40_1
private theorem c4_40_m_36 : rangeCheck 0 36 f4_40 = true := concatenate 0 24 12 c4_40_m_24 c4_40_2
private theorem c4_40_m_41 : rangeCheck 0 41 f4_40 = true := concatenate 0 36 5 c4_40_m_36 c4_40_3
private theorem h4_40 : StepInput 40 p s3_40 d4_40 t4_40 s4_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_40_m_41 (by omega) (by omega)
private def d5_40 : Vec := f5Fixture 11 40 5
private def t5_40 : Vec := f5Fixture 12 40 5
private def s5_40 : Vec := f5Fixture 10 40 5
private def f5_40 : Nat → Bool := streamI 40 p s4_40 d5_40 t5_40 s5_40 colsGL
private theorem c5_40_0 : rangeCheck 0 12 f5_40 = true := by decide +kernel
private theorem c5_40_1 : rangeCheck 12 12 f5_40 = true := by decide +kernel
private theorem c5_40_2 : rangeCheck 24 12 f5_40 = true := by decide +kernel
private theorem c5_40_3 : rangeCheck 36 5 f5_40 = true := by decide +kernel
private theorem c5_40_m_24 : rangeCheck 0 24 f5_40 = true := concatenate 0 12 12 c5_40_0 c5_40_1
private theorem c5_40_m_36 : rangeCheck 0 36 f5_40 = true := concatenate 0 24 12 c5_40_m_24 c5_40_2
private theorem c5_40_m_41 : rangeCheck 0 41 f5_40 = true := concatenate 0 36 5 c5_40_m_36 c5_40_3
private theorem h5_40 : StepInput 40 p s4_40 d5_40 t5_40 s5_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_40_m_41 (by omega) (by omega)
private def d6_40 : Vec := f5Fixture 11 40 6
private def t6_40 : Vec := f5Fixture 12 40 6
private def s6_40 : Vec := f5Fixture 10 40 6
private def f6_40 : Nat → Bool := streamI 40 p s5_40 d6_40 t6_40 s6_40 colsG
private theorem c6_40_0 : rangeCheck 0 12 f6_40 = true := by decide +kernel
private theorem c6_40_1 : rangeCheck 12 12 f6_40 = true := by decide +kernel
private theorem c6_40_2 : rangeCheck 24 12 f6_40 = true := by decide +kernel
private theorem c6_40_3 : rangeCheck 36 5 f6_40 = true := by decide +kernel
private theorem c6_40_m_24 : rangeCheck 0 24 f6_40 = true := concatenate 0 12 12 c6_40_0 c6_40_1
private theorem c6_40_m_36 : rangeCheck 0 36 f6_40 = true := concatenate 0 24 12 c6_40_m_24 c6_40_2
private theorem c6_40_m_41 : rangeCheck 0 41 f6_40 = true := concatenate 0 36 5 c6_40_m_36 c6_40_3
private theorem h6_40 : StepInput 40 p s5_40 d6_40 t6_40 s6_40 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_40_m_41 (by omega) (by omega)
private def d7_40 : Vec := f5Fixture 11 40 7
private def t7_40 : Vec := f5Fixture 12 40 7
private def s7_40 : Vec := f5Fixture 10 40 7
private def f7_40 : Nat → Bool := streamI 40 p s6_40 d7_40 t7_40 s7_40 colsGL
private theorem c7_40_0 : rangeCheck 0 12 f7_40 = true := by decide +kernel
private theorem c7_40_1 : rangeCheck 12 12 f7_40 = true := by decide +kernel
private theorem c7_40_2 : rangeCheck 24 12 f7_40 = true := by decide +kernel
private theorem c7_40_3 : rangeCheck 36 5 f7_40 = true := by decide +kernel
private theorem c7_40_m_24 : rangeCheck 0 24 f7_40 = true := concatenate 0 12 12 c7_40_0 c7_40_1
private theorem c7_40_m_36 : rangeCheck 0 36 f7_40 = true := concatenate 0 24 12 c7_40_m_24 c7_40_2
private theorem c7_40_m_41 : rangeCheck 0 41 f7_40 = true := concatenate 0 36 5 c7_40_m_36 c7_40_3
private theorem h7_40 : StepInput 40 p s6_40 d7_40 t7_40 s7_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_40_m_41 (by omega) (by omega)
private def d8_40 : Vec := f5Fixture 11 40 8
private def t8_40 : Vec := f5Fixture 12 40 8
private def s8_40 : Vec := f5Fixture 10 40 8
private def f8_40 : Nat → Bool := streamI 40 p s7_40 d8_40 t8_40 s8_40 colsGL
private theorem c8_40_0 : rangeCheck 0 12 f8_40 = true := by decide +kernel
private theorem c8_40_1 : rangeCheck 12 12 f8_40 = true := by decide +kernel
private theorem c8_40_2 : rangeCheck 24 12 f8_40 = true := by decide +kernel
private theorem c8_40_3 : rangeCheck 36 5 f8_40 = true := by decide +kernel
private theorem c8_40_m_24 : rangeCheck 0 24 f8_40 = true := concatenate 0 12 12 c8_40_0 c8_40_1
private theorem c8_40_m_36 : rangeCheck 0 36 f8_40 = true := concatenate 0 24 12 c8_40_m_24 c8_40_2
private theorem c8_40_m_41 : rangeCheck 0 41 f8_40 = true := concatenate 0 36 5 c8_40_m_36 c8_40_3
private theorem h8_40 : StepInput 40 p s7_40 d8_40 t8_40 s8_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_40_m_41 (by omega) (by omega)
private def d9_40 : Vec := f5Fixture 11 40 9
private def t9_40 : Vec := f5Fixture 12 40 9
private def s9_40 : Vec := f5Fixture 10 40 9
private def f9_40 : Nat → Bool := streamI 40 p s8_40 d9_40 t9_40 s9_40 colsGL
private theorem c9_40_0 : rangeCheck 0 12 f9_40 = true := by decide +kernel
private theorem c9_40_1 : rangeCheck 12 12 f9_40 = true := by decide +kernel
private theorem c9_40_2 : rangeCheck 24 12 f9_40 = true := by decide +kernel
private theorem c9_40_3 : rangeCheck 36 5 f9_40 = true := by decide +kernel
private theorem c9_40_m_24 : rangeCheck 0 24 f9_40 = true := concatenate 0 12 12 c9_40_0 c9_40_1
private theorem c9_40_m_36 : rangeCheck 0 36 f9_40 = true := concatenate 0 24 12 c9_40_m_24 c9_40_2
private theorem c9_40_m_41 : rangeCheck 0 41 f9_40 = true := concatenate 0 36 5 c9_40_m_36 c9_40_3
private theorem h9_40 : StepInput 40 p s8_40 d9_40 t9_40 s9_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_40_m_41 (by omega) (by omega)
private def d10_40 : Vec := f5Fixture 11 40 10
private def t10_40 : Vec := f5Fixture 12 40 10
private def s10_40 : Vec := f5Fixture 10 40 10
private def f10_40 : Nat → Bool := streamI 40 p s9_40 d10_40 t10_40 s10_40 colsGL
private theorem c10_40_0 : rangeCheck 0 12 f10_40 = true := by decide +kernel
private theorem c10_40_1 : rangeCheck 12 12 f10_40 = true := by decide +kernel
private theorem c10_40_2 : rangeCheck 24 12 f10_40 = true := by decide +kernel
private theorem c10_40_3 : rangeCheck 36 5 f10_40 = true := by decide +kernel
private theorem c10_40_m_24 : rangeCheck 0 24 f10_40 = true := concatenate 0 12 12 c10_40_0 c10_40_1
private theorem c10_40_m_36 : rangeCheck 0 36 f10_40 = true := concatenate 0 24 12 c10_40_m_24 c10_40_2
private theorem c10_40_m_41 : rangeCheck 0 41 f10_40 = true := concatenate 0 36 5 c10_40_m_36 c10_40_3
private theorem h10_40 : StepInput 40 p s9_40 d10_40 t10_40 s10_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_40_m_41 (by omega) (by omega)
private def d11_40 : Vec := f5Fixture 11 40 11
private def t11_40 : Vec := f5Fixture 12 40 11
private def s11_40 : Vec := f5Fixture 10 40 11
private def f11_40 : Nat → Bool := streamI 40 p s10_40 d11_40 t11_40 s11_40 cols0
private theorem c11_40_0 : rangeCheck 0 12 f11_40 = true := by decide +kernel
private theorem c11_40_1 : rangeCheck 12 12 f11_40 = true := by decide +kernel
private theorem c11_40_2 : rangeCheck 24 12 f11_40 = true := by decide +kernel
private theorem c11_40_3 : rangeCheck 36 5 f11_40 = true := by decide +kernel
private theorem c11_40_m_24 : rangeCheck 0 24 f11_40 = true := concatenate 0 12 12 c11_40_0 c11_40_1
private theorem c11_40_m_36 : rangeCheck 0 36 f11_40 = true := concatenate 0 24 12 c11_40_m_24 c11_40_2
private theorem c11_40_m_41 : rangeCheck 0 41 f11_40 = true := concatenate 0 36 5 c11_40_m_36 c11_40_3
private theorem h11_40 : StepInput 40 p s10_40 d11_40 t11_40 s11_40 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_40_m_41 (by omega) (by omega)
private def sums_40 : Vec := f5Fixture 13 40 0
private theorem rr_40_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_40 sums_40) = true := by decide +kernel
private theorem rr_40_1 : rangeCheck 24 17 (fun z => rootRowOK z a s11_40 sums_40) = true := by decide +kernel
private theorem rr_40_m_41 : rangeCheck 0 41 (fun z => rootRowOK z a s11_40 sums_40) = true := concatenate 0 24 17 rr_40_0 rr_40_1
private theorem root_40 : rootRaw 40 p a s11_40 = 5135516723098895159633222874464308834017 := by
  rw [root_rows 40 p a s11_40 sums_40 (fun z hz => checked_range rr_40_m_41 (by omega) (by omega))]; decide +kernel
private theorem rm_40_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_40.getD z 0)) = true := by decide +kernel
private theorem rm_40_1 : rangeCheck 24 17 (fun z => rowMaxOK z (s5_40.getD z 0)) = true := by decide +kernel
private theorem rm_40_m_41 : rangeCheck 0 41 (fun z => rowMaxOK z (s5_40.getD z 0)) = true := concatenate 0 24 17 rm_40_0 rm_40_1
private theorem lo6val_40 : lower6Raw 40 p s5_40 = f5PredLo6 40 := by decide +kernel
private theorem state5_40 : f5State5 40 = matrix 40 s5_40 := by
  have ok := setup67.down (by decide : 40 ≤ 67)
  have hp : WeightsCorrect 40 (bins 16 40) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 40 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 40 s0_40 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_40_m_41 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 40 ≤ 113) _ _ p s0_40 d1_40 t1_40 s1_40 colsGL hp hkGL h1_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s1_40 d2_40 t2_40 s2_40 colsGL hp hkGL h2_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s2_40 d3_40 t3_40 s3_40 colsGL hp hkGL h3_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s3_40 d4_40 t4_40 s4_40 colsGL hp hkGL h4_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s4_40 d5_40 t5_40 s5_40 colsGL hp hkGL h5_40]
theorem lower6_40 (pick : Nat → Nat) (hpick : ∀ z ≤ 40, pick z ≤ z) :
    round (sum (40 + 1) fun z => read (bins 16 40) 40 z * read (f5State5 40) z (pick z)) ≤ f5PredLo6 40 := by
  have ok := setup67.down (by decide : 40 ≤ 67)
  rw [state5_40]
  exact (lower6_bound p s5_40 ok.weights (fun z hz => checked_range rm_40_m_41 (by omega) (by omega)) pick hpick).trans_eq lo6val_40
theorem replay_40 : f5Inside 40 = f5Predicted 40 := by
  have ok := setup67.down (by decide : 40 ≤ 67)
  have hp : WeightsCorrect 40 (bins 16 40) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 40 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 40 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 40 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_40]
  rw [mat_step (by decide : 40 ≤ 113) _ _ p s5_40 d6_40 t6_40 s6_40 colsG hp hkG h6_40]; simp only [iterate]
  rw [mat_step (by decide : 40 ≤ 113) _ _ p s6_40 d7_40 t7_40 s7_40 colsGL hp hkGL h7_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s7_40 d8_40 t8_40 s8_40 colsGL hp hkGL h8_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s8_40 d9_40 t9_40 s9_40 colsGL hp hkGL h9_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s9_40 d10_40 t10_40 s10_40 colsGL hp hkGL h10_40,
      mat_step (by decide : 40 ≤ 113) _ _ p s10_40 d11_40 t11_40 s11_40 cols0 hp hk0 h11_40]
  exact ((root_correct p a s11_40 ok.weights ok.initial).trans root_40).trans (by decide +kernel)
private def u0_40 : Vec := f5Fixture 14 40 0
private theorem ust_40_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_40.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_40_1 : rangeCheck 24 17 (fun z => fastStartOK z (u0_40.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_40_m_41 : rangeCheck 0 41 (fun z => fastStartOK z (u0_40.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 17 ust_40_0 ust_40_1
private def ud1_40 : Vec := f5Fixture 15 40 1
private def ut1_40 : Vec := f5Fixture 16 40 1
private def u1_40 : Vec := f5Fixture 14 40 1
private def uf1_40 : Nat → Bool := streamI 40 p u0_40 ud1_40 ut1_40 u1_40 colsGL
private theorem uc1_40_0 : rangeCheck 0 12 uf1_40 = true := by decide +kernel
private theorem uc1_40_1 : rangeCheck 12 12 uf1_40 = true := by decide +kernel
private theorem uc1_40_2 : rangeCheck 24 12 uf1_40 = true := by decide +kernel
private theorem uc1_40_3 : rangeCheck 36 5 uf1_40 = true := by decide +kernel
private theorem uc1_40_m_24 : rangeCheck 0 24 uf1_40 = true := concatenate 0 12 12 uc1_40_0 uc1_40_1
private theorem uc1_40_m_36 : rangeCheck 0 36 uf1_40 = true := concatenate 0 24 12 uc1_40_m_24 uc1_40_2
private theorem uc1_40_m_41 : rangeCheck 0 41 uf1_40 = true := concatenate 0 36 5 uc1_40_m_36 uc1_40_3
private theorem uh1_40 : StepInput 40 p u0_40 ud1_40 ut1_40 u1_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_40_m_41 (by omega) (by omega)
private def ud2_40 : Vec := f5Fixture 15 40 2
private def ut2_40 : Vec := f5Fixture 16 40 2
private def u2_40 : Vec := f5Fixture 14 40 2
private def uf2_40 : Nat → Bool := streamI 40 p u1_40 ud2_40 ut2_40 u2_40 colsGL
private theorem uc2_40_0 : rangeCheck 0 12 uf2_40 = true := by decide +kernel
private theorem uc2_40_1 : rangeCheck 12 12 uf2_40 = true := by decide +kernel
private theorem uc2_40_2 : rangeCheck 24 12 uf2_40 = true := by decide +kernel
private theorem uc2_40_3 : rangeCheck 36 5 uf2_40 = true := by decide +kernel
private theorem uc2_40_m_24 : rangeCheck 0 24 uf2_40 = true := concatenate 0 12 12 uc2_40_0 uc2_40_1
private theorem uc2_40_m_36 : rangeCheck 0 36 uf2_40 = true := concatenate 0 24 12 uc2_40_m_24 uc2_40_2
private theorem uc2_40_m_41 : rangeCheck 0 41 uf2_40 = true := concatenate 0 36 5 uc2_40_m_36 uc2_40_3
private theorem uh2_40 : StepInput 40 p u1_40 ud2_40 ut2_40 u2_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_40_m_41 (by omega) (by omega)
private def ud3_40 : Vec := f5Fixture 15 40 3
private def ut3_40 : Vec := f5Fixture 16 40 3
private def u3_40 : Vec := f5Fixture 14 40 3
private def uf3_40 : Nat → Bool := streamI 40 p u2_40 ud3_40 ut3_40 u3_40 colsGL
private theorem uc3_40_0 : rangeCheck 0 12 uf3_40 = true := by decide +kernel
private theorem uc3_40_1 : rangeCheck 12 12 uf3_40 = true := by decide +kernel
private theorem uc3_40_2 : rangeCheck 24 12 uf3_40 = true := by decide +kernel
private theorem uc3_40_3 : rangeCheck 36 5 uf3_40 = true := by decide +kernel
private theorem uc3_40_m_24 : rangeCheck 0 24 uf3_40 = true := concatenate 0 12 12 uc3_40_0 uc3_40_1
private theorem uc3_40_m_36 : rangeCheck 0 36 uf3_40 = true := concatenate 0 24 12 uc3_40_m_24 uc3_40_2
private theorem uc3_40_m_41 : rangeCheck 0 41 uf3_40 = true := concatenate 0 36 5 uc3_40_m_36 uc3_40_3
private theorem uh3_40 : StepInput 40 p u2_40 ud3_40 ut3_40 u3_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_40_m_41 (by omega) (by omega)
private def ud4_40 : Vec := f5Fixture 15 40 4
private def ut4_40 : Vec := f5Fixture 16 40 4
private def u4_40 : Vec := f5Fixture 14 40 4
private def uf4_40 : Nat → Bool := streamI 40 p u3_40 ud4_40 ut4_40 u4_40 colsGL
private theorem uc4_40_0 : rangeCheck 0 12 uf4_40 = true := by decide +kernel
private theorem uc4_40_1 : rangeCheck 12 12 uf4_40 = true := by decide +kernel
private theorem uc4_40_2 : rangeCheck 24 12 uf4_40 = true := by decide +kernel
private theorem uc4_40_3 : rangeCheck 36 5 uf4_40 = true := by decide +kernel
private theorem uc4_40_m_24 : rangeCheck 0 24 uf4_40 = true := concatenate 0 12 12 uc4_40_0 uc4_40_1
private theorem uc4_40_m_36 : rangeCheck 0 36 uf4_40 = true := concatenate 0 24 12 uc4_40_m_24 uc4_40_2
private theorem uc4_40_m_41 : rangeCheck 0 41 uf4_40 = true := concatenate 0 36 5 uc4_40_m_36 uc4_40_3
private theorem uh4_40 : StepInput 40 p u3_40 ud4_40 ut4_40 u4_40 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_40_m_41 (by omega) (by omega)
private def ud5_40 : Vec := f5Fixture 15 40 5
private def ut5_40 : Vec := f5Fixture 16 40 5
private def u5_40 : Vec := f5Fixture 14 40 5
private def uf5_40 : Nat → Bool := streamI 40 p u4_40 ud5_40 ut5_40 u5_40 cols0
private theorem uc5_40_0 : rangeCheck 0 12 uf5_40 = true := by decide +kernel
private theorem uc5_40_1 : rangeCheck 12 12 uf5_40 = true := by decide +kernel
private theorem uc5_40_2 : rangeCheck 24 12 uf5_40 = true := by decide +kernel
private theorem uc5_40_3 : rangeCheck 36 5 uf5_40 = true := by decide +kernel
private theorem uc5_40_m_24 : rangeCheck 0 24 uf5_40 = true := concatenate 0 12 12 uc5_40_0 uc5_40_1
private theorem uc5_40_m_36 : rangeCheck 0 36 uf5_40 = true := concatenate 0 24 12 uc5_40_m_24 uc5_40_2
private theorem uc5_40_m_41 : rangeCheck 0 41 uf5_40 = true := concatenate 0 36 5 uc5_40_m_36 uc5_40_3
private theorem uh5_40 : StepInput 40 p u4_40 ud5_40 ut5_40 u5_40 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_40_m_41 (by omega) (by omega)
private def usums_40 : Vec := f5Fixture 17 40 0
private theorem urr_40_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_40 usums_40) = true := by decide +kernel
private theorem urr_40_1 : rangeCheck 24 17 (fun z => rootRowOK z a u5_40 usums_40) = true := by decide +kernel
private theorem urr_40_m_41 : rangeCheck 0 41 (fun z => rootRowOK z a u5_40 usums_40) = true := concatenate 0 24 17 urr_40_0 urr_40_1
private theorem uroot_40 : rootRaw 40 p a u5_40 = 282240960140910533291149535435220674584807595353418911 := by
  rw [root_rows 40 p a u5_40 usums_40 (fun z hz => checked_range urr_40_m_41 (by omega) (by omega))]; decide +kernel
theorem upper6_40 : f5InUpper6 40 = f5PredUp6 40 := by
  have ok := setup67.down (by decide : 40 ≤ 67)
  have hp : WeightsCorrect 40 (bins 16 40) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 40 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 40 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 40 u0_40 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_40_m_41 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 40 ≤ 113) _ _ p u0_40 ud1_40 ut1_40 u1_40 colsGL hp hkGL uh1_40,
      mat_step (by decide : 40 ≤ 113) _ _ p u1_40 ud2_40 ut2_40 u2_40 colsGL hp hkGL uh2_40,
      mat_step (by decide : 40 ≤ 113) _ _ p u2_40 ud3_40 ut3_40 u3_40 colsGL hp hkGL uh3_40,
      mat_step (by decide : 40 ≤ 113) _ _ p u3_40 ud4_40 ut4_40 u4_40 colsGL hp hkGL uh4_40,
      mat_step (by decide : 40 ≤ 113) _ _ p u4_40 ud5_40 ut5_40 u5_40 cols0 hp hk0 uh5_40]
  exact ((root_correct p a u5_40 ok.weights ok.initial).trans uroot_40).trans (by decide +kernel)
end Q40

end ShrincsGolfCandidate.F5_2871.OccReplay1
