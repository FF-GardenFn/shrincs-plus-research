import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay11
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

section Q67
private def s0_67 : Vec := f5Fixture 10 67 0
private theorem st_67_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_67.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_67_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_67.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_67_2 : rangeCheck 48 20 (fun z => fastStartOK z (s0_67.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_67_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_67.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_67_0 st_67_1
private theorem st_67_m_68 : rangeCheck 0 68 (fun z => fastStartOK z (s0_67.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 20 st_67_m_48 st_67_2
private def d1_67 : Vec := f5Fixture 11 67 1
private def t1_67 : Vec := f5Fixture 12 67 1
private def s1_67 : Vec := f5Fixture 10 67 1
private def f1_67 : Nat → Bool := streamI 67 p s0_67 d1_67 t1_67 s1_67 colsGL
private theorem c1_67_0 : rangeCheck 0 12 f1_67 = true := by decide +kernel
private theorem c1_67_1 : rangeCheck 12 12 f1_67 = true := by decide +kernel
private theorem c1_67_2 : rangeCheck 24 12 f1_67 = true := by decide +kernel
private theorem c1_67_3 : rangeCheck 36 12 f1_67 = true := by decide +kernel
private theorem c1_67_4 : rangeCheck 48 12 f1_67 = true := by decide +kernel
private theorem c1_67_5 : rangeCheck 60 8 f1_67 = true := by decide +kernel
private theorem c1_67_m_24 : rangeCheck 0 24 f1_67 = true := concatenate 0 12 12 c1_67_0 c1_67_1
private theorem c1_67_m_36 : rangeCheck 0 36 f1_67 = true := concatenate 0 24 12 c1_67_m_24 c1_67_2
private theorem c1_67_m_48 : rangeCheck 0 48 f1_67 = true := concatenate 0 36 12 c1_67_m_36 c1_67_3
private theorem c1_67_m_60 : rangeCheck 0 60 f1_67 = true := concatenate 0 48 12 c1_67_m_48 c1_67_4
private theorem c1_67_m_68 : rangeCheck 0 68 f1_67 = true := concatenate 0 60 8 c1_67_m_60 c1_67_5
private theorem h1_67 : StepInput 67 p s0_67 d1_67 t1_67 s1_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_67_m_68 (by omega) (by omega)
private def d2_67 : Vec := f5Fixture 11 67 2
private def t2_67 : Vec := f5Fixture 12 67 2
private def s2_67 : Vec := f5Fixture 10 67 2
private def f2_67 : Nat → Bool := streamI 67 p s1_67 d2_67 t2_67 s2_67 colsGL
private theorem c2_67_0 : rangeCheck 0 12 f2_67 = true := by decide +kernel
private theorem c2_67_1 : rangeCheck 12 12 f2_67 = true := by decide +kernel
private theorem c2_67_2 : rangeCheck 24 12 f2_67 = true := by decide +kernel
private theorem c2_67_3 : rangeCheck 36 12 f2_67 = true := by decide +kernel
private theorem c2_67_4 : rangeCheck 48 12 f2_67 = true := by decide +kernel
private theorem c2_67_5 : rangeCheck 60 8 f2_67 = true := by decide +kernel
private theorem c2_67_m_24 : rangeCheck 0 24 f2_67 = true := concatenate 0 12 12 c2_67_0 c2_67_1
private theorem c2_67_m_36 : rangeCheck 0 36 f2_67 = true := concatenate 0 24 12 c2_67_m_24 c2_67_2
private theorem c2_67_m_48 : rangeCheck 0 48 f2_67 = true := concatenate 0 36 12 c2_67_m_36 c2_67_3
private theorem c2_67_m_60 : rangeCheck 0 60 f2_67 = true := concatenate 0 48 12 c2_67_m_48 c2_67_4
private theorem c2_67_m_68 : rangeCheck 0 68 f2_67 = true := concatenate 0 60 8 c2_67_m_60 c2_67_5
private theorem h2_67 : StepInput 67 p s1_67 d2_67 t2_67 s2_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_67_m_68 (by omega) (by omega)
private def d3_67 : Vec := f5Fixture 11 67 3
private def t3_67 : Vec := f5Fixture 12 67 3
private def s3_67 : Vec := f5Fixture 10 67 3
private def f3_67 : Nat → Bool := streamI 67 p s2_67 d3_67 t3_67 s3_67 colsGL
private theorem c3_67_0 : rangeCheck 0 12 f3_67 = true := by decide +kernel
private theorem c3_67_1 : rangeCheck 12 12 f3_67 = true := by decide +kernel
private theorem c3_67_2 : rangeCheck 24 12 f3_67 = true := by decide +kernel
private theorem c3_67_3 : rangeCheck 36 12 f3_67 = true := by decide +kernel
private theorem c3_67_4 : rangeCheck 48 12 f3_67 = true := by decide +kernel
private theorem c3_67_5 : rangeCheck 60 8 f3_67 = true := by decide +kernel
private theorem c3_67_m_24 : rangeCheck 0 24 f3_67 = true := concatenate 0 12 12 c3_67_0 c3_67_1
private theorem c3_67_m_36 : rangeCheck 0 36 f3_67 = true := concatenate 0 24 12 c3_67_m_24 c3_67_2
private theorem c3_67_m_48 : rangeCheck 0 48 f3_67 = true := concatenate 0 36 12 c3_67_m_36 c3_67_3
private theorem c3_67_m_60 : rangeCheck 0 60 f3_67 = true := concatenate 0 48 12 c3_67_m_48 c3_67_4
private theorem c3_67_m_68 : rangeCheck 0 68 f3_67 = true := concatenate 0 60 8 c3_67_m_60 c3_67_5
private theorem h3_67 : StepInput 67 p s2_67 d3_67 t3_67 s3_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_67_m_68 (by omega) (by omega)
private def d4_67 : Vec := f5Fixture 11 67 4
private def t4_67 : Vec := f5Fixture 12 67 4
private def s4_67 : Vec := f5Fixture 10 67 4
private def f4_67 : Nat → Bool := streamI 67 p s3_67 d4_67 t4_67 s4_67 colsGL
private theorem c4_67_0 : rangeCheck 0 12 f4_67 = true := by decide +kernel
private theorem c4_67_1 : rangeCheck 12 12 f4_67 = true := by decide +kernel
private theorem c4_67_2 : rangeCheck 24 12 f4_67 = true := by decide +kernel
private theorem c4_67_3 : rangeCheck 36 12 f4_67 = true := by decide +kernel
private theorem c4_67_4 : rangeCheck 48 12 f4_67 = true := by decide +kernel
private theorem c4_67_5 : rangeCheck 60 8 f4_67 = true := by decide +kernel
private theorem c4_67_m_24 : rangeCheck 0 24 f4_67 = true := concatenate 0 12 12 c4_67_0 c4_67_1
private theorem c4_67_m_36 : rangeCheck 0 36 f4_67 = true := concatenate 0 24 12 c4_67_m_24 c4_67_2
private theorem c4_67_m_48 : rangeCheck 0 48 f4_67 = true := concatenate 0 36 12 c4_67_m_36 c4_67_3
private theorem c4_67_m_60 : rangeCheck 0 60 f4_67 = true := concatenate 0 48 12 c4_67_m_48 c4_67_4
private theorem c4_67_m_68 : rangeCheck 0 68 f4_67 = true := concatenate 0 60 8 c4_67_m_60 c4_67_5
private theorem h4_67 : StepInput 67 p s3_67 d4_67 t4_67 s4_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_67_m_68 (by omega) (by omega)
private def d5_67 : Vec := f5Fixture 11 67 5
private def t5_67 : Vec := f5Fixture 12 67 5
private def s5_67 : Vec := f5Fixture 10 67 5
private def f5_67 : Nat → Bool := streamI 67 p s4_67 d5_67 t5_67 s5_67 colsGL
private theorem c5_67_0 : rangeCheck 0 12 f5_67 = true := by decide +kernel
private theorem c5_67_1 : rangeCheck 12 12 f5_67 = true := by decide +kernel
private theorem c5_67_2 : rangeCheck 24 12 f5_67 = true := by decide +kernel
private theorem c5_67_3 : rangeCheck 36 12 f5_67 = true := by decide +kernel
private theorem c5_67_4 : rangeCheck 48 12 f5_67 = true := by decide +kernel
private theorem c5_67_5 : rangeCheck 60 8 f5_67 = true := by decide +kernel
private theorem c5_67_m_24 : rangeCheck 0 24 f5_67 = true := concatenate 0 12 12 c5_67_0 c5_67_1
private theorem c5_67_m_36 : rangeCheck 0 36 f5_67 = true := concatenate 0 24 12 c5_67_m_24 c5_67_2
private theorem c5_67_m_48 : rangeCheck 0 48 f5_67 = true := concatenate 0 36 12 c5_67_m_36 c5_67_3
private theorem c5_67_m_60 : rangeCheck 0 60 f5_67 = true := concatenate 0 48 12 c5_67_m_48 c5_67_4
private theorem c5_67_m_68 : rangeCheck 0 68 f5_67 = true := concatenate 0 60 8 c5_67_m_60 c5_67_5
private theorem h5_67 : StepInput 67 p s4_67 d5_67 t5_67 s5_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_67_m_68 (by omega) (by omega)
private def d6_67 : Vec := f5Fixture 11 67 6
private def t6_67 : Vec := f5Fixture 12 67 6
private def s6_67 : Vec := f5Fixture 10 67 6
private def f6_67 : Nat → Bool := streamI 67 p s5_67 d6_67 t6_67 s6_67 colsG
private theorem c6_67_0 : rangeCheck 0 12 f6_67 = true := by decide +kernel
private theorem c6_67_1 : rangeCheck 12 12 f6_67 = true := by decide +kernel
private theorem c6_67_2 : rangeCheck 24 12 f6_67 = true := by decide +kernel
private theorem c6_67_3 : rangeCheck 36 12 f6_67 = true := by decide +kernel
private theorem c6_67_4 : rangeCheck 48 12 f6_67 = true := by decide +kernel
private theorem c6_67_5 : rangeCheck 60 8 f6_67 = true := by decide +kernel
private theorem c6_67_m_24 : rangeCheck 0 24 f6_67 = true := concatenate 0 12 12 c6_67_0 c6_67_1
private theorem c6_67_m_36 : rangeCheck 0 36 f6_67 = true := concatenate 0 24 12 c6_67_m_24 c6_67_2
private theorem c6_67_m_48 : rangeCheck 0 48 f6_67 = true := concatenate 0 36 12 c6_67_m_36 c6_67_3
private theorem c6_67_m_60 : rangeCheck 0 60 f6_67 = true := concatenate 0 48 12 c6_67_m_48 c6_67_4
private theorem c6_67_m_68 : rangeCheck 0 68 f6_67 = true := concatenate 0 60 8 c6_67_m_60 c6_67_5
private theorem h6_67 : StepInput 67 p s5_67 d6_67 t6_67 s6_67 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_67_m_68 (by omega) (by omega)
private def d7_67 : Vec := f5Fixture 11 67 7
private def t7_67 : Vec := f5Fixture 12 67 7
private def s7_67 : Vec := f5Fixture 10 67 7
private def f7_67 : Nat → Bool := streamI 67 p s6_67 d7_67 t7_67 s7_67 colsGL
private theorem c7_67_0 : rangeCheck 0 12 f7_67 = true := by decide +kernel
private theorem c7_67_1 : rangeCheck 12 12 f7_67 = true := by decide +kernel
private theorem c7_67_2 : rangeCheck 24 12 f7_67 = true := by decide +kernel
private theorem c7_67_3 : rangeCheck 36 12 f7_67 = true := by decide +kernel
private theorem c7_67_4 : rangeCheck 48 12 f7_67 = true := by decide +kernel
private theorem c7_67_5 : rangeCheck 60 8 f7_67 = true := by decide +kernel
private theorem c7_67_m_24 : rangeCheck 0 24 f7_67 = true := concatenate 0 12 12 c7_67_0 c7_67_1
private theorem c7_67_m_36 : rangeCheck 0 36 f7_67 = true := concatenate 0 24 12 c7_67_m_24 c7_67_2
private theorem c7_67_m_48 : rangeCheck 0 48 f7_67 = true := concatenate 0 36 12 c7_67_m_36 c7_67_3
private theorem c7_67_m_60 : rangeCheck 0 60 f7_67 = true := concatenate 0 48 12 c7_67_m_48 c7_67_4
private theorem c7_67_m_68 : rangeCheck 0 68 f7_67 = true := concatenate 0 60 8 c7_67_m_60 c7_67_5
private theorem h7_67 : StepInput 67 p s6_67 d7_67 t7_67 s7_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_67_m_68 (by omega) (by omega)
private def d8_67 : Vec := f5Fixture 11 67 8
private def t8_67 : Vec := f5Fixture 12 67 8
private def s8_67 : Vec := f5Fixture 10 67 8
private def f8_67 : Nat → Bool := streamI 67 p s7_67 d8_67 t8_67 s8_67 colsGL
private theorem c8_67_0 : rangeCheck 0 12 f8_67 = true := by decide +kernel
private theorem c8_67_1 : rangeCheck 12 12 f8_67 = true := by decide +kernel
private theorem c8_67_2 : rangeCheck 24 12 f8_67 = true := by decide +kernel
private theorem c8_67_3 : rangeCheck 36 12 f8_67 = true := by decide +kernel
private theorem c8_67_4 : rangeCheck 48 12 f8_67 = true := by decide +kernel
private theorem c8_67_5 : rangeCheck 60 8 f8_67 = true := by decide +kernel
private theorem c8_67_m_24 : rangeCheck 0 24 f8_67 = true := concatenate 0 12 12 c8_67_0 c8_67_1
private theorem c8_67_m_36 : rangeCheck 0 36 f8_67 = true := concatenate 0 24 12 c8_67_m_24 c8_67_2
private theorem c8_67_m_48 : rangeCheck 0 48 f8_67 = true := concatenate 0 36 12 c8_67_m_36 c8_67_3
private theorem c8_67_m_60 : rangeCheck 0 60 f8_67 = true := concatenate 0 48 12 c8_67_m_48 c8_67_4
private theorem c8_67_m_68 : rangeCheck 0 68 f8_67 = true := concatenate 0 60 8 c8_67_m_60 c8_67_5
private theorem h8_67 : StepInput 67 p s7_67 d8_67 t8_67 s8_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_67_m_68 (by omega) (by omega)
private def d9_67 : Vec := f5Fixture 11 67 9
private def t9_67 : Vec := f5Fixture 12 67 9
private def s9_67 : Vec := f5Fixture 10 67 9
private def f9_67 : Nat → Bool := streamI 67 p s8_67 d9_67 t9_67 s9_67 colsGL
private theorem c9_67_0 : rangeCheck 0 12 f9_67 = true := by decide +kernel
private theorem c9_67_1 : rangeCheck 12 12 f9_67 = true := by decide +kernel
private theorem c9_67_2 : rangeCheck 24 12 f9_67 = true := by decide +kernel
private theorem c9_67_3 : rangeCheck 36 12 f9_67 = true := by decide +kernel
private theorem c9_67_4 : rangeCheck 48 12 f9_67 = true := by decide +kernel
private theorem c9_67_5 : rangeCheck 60 8 f9_67 = true := by decide +kernel
private theorem c9_67_m_24 : rangeCheck 0 24 f9_67 = true := concatenate 0 12 12 c9_67_0 c9_67_1
private theorem c9_67_m_36 : rangeCheck 0 36 f9_67 = true := concatenate 0 24 12 c9_67_m_24 c9_67_2
private theorem c9_67_m_48 : rangeCheck 0 48 f9_67 = true := concatenate 0 36 12 c9_67_m_36 c9_67_3
private theorem c9_67_m_60 : rangeCheck 0 60 f9_67 = true := concatenate 0 48 12 c9_67_m_48 c9_67_4
private theorem c9_67_m_68 : rangeCheck 0 68 f9_67 = true := concatenate 0 60 8 c9_67_m_60 c9_67_5
private theorem h9_67 : StepInput 67 p s8_67 d9_67 t9_67 s9_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_67_m_68 (by omega) (by omega)
private def d10_67 : Vec := f5Fixture 11 67 10
private def t10_67 : Vec := f5Fixture 12 67 10
private def s10_67 : Vec := f5Fixture 10 67 10
private def f10_67 : Nat → Bool := streamI 67 p s9_67 d10_67 t10_67 s10_67 colsGL
private theorem c10_67_0 : rangeCheck 0 12 f10_67 = true := by decide +kernel
private theorem c10_67_1 : rangeCheck 12 12 f10_67 = true := by decide +kernel
private theorem c10_67_2 : rangeCheck 24 12 f10_67 = true := by decide +kernel
private theorem c10_67_3 : rangeCheck 36 12 f10_67 = true := by decide +kernel
private theorem c10_67_4 : rangeCheck 48 12 f10_67 = true := by decide +kernel
private theorem c10_67_5 : rangeCheck 60 8 f10_67 = true := by decide +kernel
private theorem c10_67_m_24 : rangeCheck 0 24 f10_67 = true := concatenate 0 12 12 c10_67_0 c10_67_1
private theorem c10_67_m_36 : rangeCheck 0 36 f10_67 = true := concatenate 0 24 12 c10_67_m_24 c10_67_2
private theorem c10_67_m_48 : rangeCheck 0 48 f10_67 = true := concatenate 0 36 12 c10_67_m_36 c10_67_3
private theorem c10_67_m_60 : rangeCheck 0 60 f10_67 = true := concatenate 0 48 12 c10_67_m_48 c10_67_4
private theorem c10_67_m_68 : rangeCheck 0 68 f10_67 = true := concatenate 0 60 8 c10_67_m_60 c10_67_5
private theorem h10_67 : StepInput 67 p s9_67 d10_67 t10_67 s10_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_67_m_68 (by omega) (by omega)
private def d11_67 : Vec := f5Fixture 11 67 11
private def t11_67 : Vec := f5Fixture 12 67 11
private def s11_67 : Vec := f5Fixture 10 67 11
private def f11_67 : Nat → Bool := streamI 67 p s10_67 d11_67 t11_67 s11_67 cols0
private theorem c11_67_0 : rangeCheck 0 12 f11_67 = true := by decide +kernel
private theorem c11_67_1 : rangeCheck 12 12 f11_67 = true := by decide +kernel
private theorem c11_67_2 : rangeCheck 24 12 f11_67 = true := by decide +kernel
private theorem c11_67_3 : rangeCheck 36 12 f11_67 = true := by decide +kernel
private theorem c11_67_4 : rangeCheck 48 12 f11_67 = true := by decide +kernel
private theorem c11_67_5 : rangeCheck 60 8 f11_67 = true := by decide +kernel
private theorem c11_67_m_24 : rangeCheck 0 24 f11_67 = true := concatenate 0 12 12 c11_67_0 c11_67_1
private theorem c11_67_m_36 : rangeCheck 0 36 f11_67 = true := concatenate 0 24 12 c11_67_m_24 c11_67_2
private theorem c11_67_m_48 : rangeCheck 0 48 f11_67 = true := concatenate 0 36 12 c11_67_m_36 c11_67_3
private theorem c11_67_m_60 : rangeCheck 0 60 f11_67 = true := concatenate 0 48 12 c11_67_m_48 c11_67_4
private theorem c11_67_m_68 : rangeCheck 0 68 f11_67 = true := concatenate 0 60 8 c11_67_m_60 c11_67_5
private theorem h11_67 : StepInput 67 p s10_67 d11_67 t11_67 s11_67 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_67_m_68 (by omega) (by omega)
private def sums_67 : Vec := f5Fixture 13 67 0
private theorem rr_67_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_67 sums_67) = true := by decide +kernel
private theorem rr_67_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_67 sums_67) = true := by decide +kernel
private theorem rr_67_2 : rangeCheck 48 20 (fun z => rootRowOK z a s11_67 sums_67) = true := by decide +kernel
private theorem rr_67_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_67 sums_67) = true := concatenate 0 24 24 rr_67_0 rr_67_1
private theorem rr_67_m_68 : rangeCheck 0 68 (fun z => rootRowOK z a s11_67 sums_67) = true := concatenate 0 48 20 rr_67_m_48 rr_67_2
private theorem root_67 : rootRaw 67 p a s11_67 = 18288069169859073312917953594271908922686064 := by
  rw [root_rows 67 p a s11_67 sums_67 (fun z hz => checked_range rr_67_m_68 (by omega) (by omega))]; decide +kernel
private theorem rm_67_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_67.getD z 0)) = true := by decide +kernel
private theorem rm_67_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_67.getD z 0)) = true := by decide +kernel
private theorem rm_67_2 : rangeCheck 48 20 (fun z => rowMaxOK z (s5_67.getD z 0)) = true := by decide +kernel
private theorem rm_67_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_67.getD z 0)) = true := concatenate 0 24 24 rm_67_0 rm_67_1
private theorem rm_67_m_68 : rangeCheck 0 68 (fun z => rowMaxOK z (s5_67.getD z 0)) = true := concatenate 0 48 20 rm_67_m_48 rm_67_2
private theorem lo6val_67 : lower6Raw 67 p s5_67 = f5PredLo6 67 := by decide +kernel
private theorem state5_67 : f5State5 67 = matrix 67 s5_67 := by
  have ok := setup67.down (by decide : 67 ≤ 67)
  have hp : WeightsCorrect 67 (bins 16 67) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 67 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 67 s0_67 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_67_m_68 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 67 ≤ 113) _ _ p s0_67 d1_67 t1_67 s1_67 colsGL hp hkGL h1_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s1_67 d2_67 t2_67 s2_67 colsGL hp hkGL h2_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s2_67 d3_67 t3_67 s3_67 colsGL hp hkGL h3_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s3_67 d4_67 t4_67 s4_67 colsGL hp hkGL h4_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s4_67 d5_67 t5_67 s5_67 colsGL hp hkGL h5_67]
theorem lower6_67 (pick : Nat → Nat) (hpick : ∀ z ≤ 67, pick z ≤ z) :
    round (sum (67 + 1) fun z => read (bins 16 67) 67 z * read (f5State5 67) z (pick z)) ≤ f5PredLo6 67 := by
  have ok := setup67.down (by decide : 67 ≤ 67)
  rw [state5_67]
  exact (lower6_bound p s5_67 ok.weights (fun z hz => checked_range rm_67_m_68 (by omega) (by omega)) pick hpick).trans_eq lo6val_67
theorem replay_67 : f5Inside 67 = f5Predicted 67 := by
  have ok := setup67.down (by decide : 67 ≤ 67)
  have hp : WeightsCorrect 67 (bins 16 67) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 67 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 67 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 67 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_67]
  rw [mat_step (by decide : 67 ≤ 113) _ _ p s5_67 d6_67 t6_67 s6_67 colsG hp hkG h6_67]; simp only [iterate]
  rw [mat_step (by decide : 67 ≤ 113) _ _ p s6_67 d7_67 t7_67 s7_67 colsGL hp hkGL h7_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s7_67 d8_67 t8_67 s8_67 colsGL hp hkGL h8_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s8_67 d9_67 t9_67 s9_67 colsGL hp hkGL h9_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s9_67 d10_67 t10_67 s10_67 colsGL hp hkGL h10_67,
      mat_step (by decide : 67 ≤ 113) _ _ p s10_67 d11_67 t11_67 s11_67 cols0 hp hk0 h11_67]
  exact ((root_correct p a s11_67 ok.weights ok.initial).trans root_67).trans (by decide +kernel)
private def u0_67 : Vec := f5Fixture 14 67 0
private theorem ust_67_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_67.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_67_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_67.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_67_2 : rangeCheck 48 20 (fun z => fastStartOK z (u0_67.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_67_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_67.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_67_0 ust_67_1
private theorem ust_67_m_68 : rangeCheck 0 68 (fun z => fastStartOK z (u0_67.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 20 ust_67_m_48 ust_67_2
private def ud1_67 : Vec := f5Fixture 15 67 1
private def ut1_67 : Vec := f5Fixture 16 67 1
private def u1_67 : Vec := f5Fixture 14 67 1
private def uf1_67 : Nat → Bool := streamI 67 p u0_67 ud1_67 ut1_67 u1_67 colsGL
private theorem uc1_67_0 : rangeCheck 0 12 uf1_67 = true := by decide +kernel
private theorem uc1_67_1 : rangeCheck 12 12 uf1_67 = true := by decide +kernel
private theorem uc1_67_2 : rangeCheck 24 12 uf1_67 = true := by decide +kernel
private theorem uc1_67_3 : rangeCheck 36 12 uf1_67 = true := by decide +kernel
private theorem uc1_67_4 : rangeCheck 48 12 uf1_67 = true := by decide +kernel
private theorem uc1_67_5 : rangeCheck 60 8 uf1_67 = true := by decide +kernel
private theorem uc1_67_m_24 : rangeCheck 0 24 uf1_67 = true := concatenate 0 12 12 uc1_67_0 uc1_67_1
private theorem uc1_67_m_36 : rangeCheck 0 36 uf1_67 = true := concatenate 0 24 12 uc1_67_m_24 uc1_67_2
private theorem uc1_67_m_48 : rangeCheck 0 48 uf1_67 = true := concatenate 0 36 12 uc1_67_m_36 uc1_67_3
private theorem uc1_67_m_60 : rangeCheck 0 60 uf1_67 = true := concatenate 0 48 12 uc1_67_m_48 uc1_67_4
private theorem uc1_67_m_68 : rangeCheck 0 68 uf1_67 = true := concatenate 0 60 8 uc1_67_m_60 uc1_67_5
private theorem uh1_67 : StepInput 67 p u0_67 ud1_67 ut1_67 u1_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_67_m_68 (by omega) (by omega)
private def ud2_67 : Vec := f5Fixture 15 67 2
private def ut2_67 : Vec := f5Fixture 16 67 2
private def u2_67 : Vec := f5Fixture 14 67 2
private def uf2_67 : Nat → Bool := streamI 67 p u1_67 ud2_67 ut2_67 u2_67 colsGL
private theorem uc2_67_0 : rangeCheck 0 12 uf2_67 = true := by decide +kernel
private theorem uc2_67_1 : rangeCheck 12 12 uf2_67 = true := by decide +kernel
private theorem uc2_67_2 : rangeCheck 24 12 uf2_67 = true := by decide +kernel
private theorem uc2_67_3 : rangeCheck 36 12 uf2_67 = true := by decide +kernel
private theorem uc2_67_4 : rangeCheck 48 12 uf2_67 = true := by decide +kernel
private theorem uc2_67_5 : rangeCheck 60 8 uf2_67 = true := by decide +kernel
private theorem uc2_67_m_24 : rangeCheck 0 24 uf2_67 = true := concatenate 0 12 12 uc2_67_0 uc2_67_1
private theorem uc2_67_m_36 : rangeCheck 0 36 uf2_67 = true := concatenate 0 24 12 uc2_67_m_24 uc2_67_2
private theorem uc2_67_m_48 : rangeCheck 0 48 uf2_67 = true := concatenate 0 36 12 uc2_67_m_36 uc2_67_3
private theorem uc2_67_m_60 : rangeCheck 0 60 uf2_67 = true := concatenate 0 48 12 uc2_67_m_48 uc2_67_4
private theorem uc2_67_m_68 : rangeCheck 0 68 uf2_67 = true := concatenate 0 60 8 uc2_67_m_60 uc2_67_5
private theorem uh2_67 : StepInput 67 p u1_67 ud2_67 ut2_67 u2_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_67_m_68 (by omega) (by omega)
private def ud3_67 : Vec := f5Fixture 15 67 3
private def ut3_67 : Vec := f5Fixture 16 67 3
private def u3_67 : Vec := f5Fixture 14 67 3
private def uf3_67 : Nat → Bool := streamI 67 p u2_67 ud3_67 ut3_67 u3_67 colsGL
private theorem uc3_67_0 : rangeCheck 0 12 uf3_67 = true := by decide +kernel
private theorem uc3_67_1 : rangeCheck 12 12 uf3_67 = true := by decide +kernel
private theorem uc3_67_2 : rangeCheck 24 12 uf3_67 = true := by decide +kernel
private theorem uc3_67_3 : rangeCheck 36 12 uf3_67 = true := by decide +kernel
private theorem uc3_67_4 : rangeCheck 48 12 uf3_67 = true := by decide +kernel
private theorem uc3_67_5 : rangeCheck 60 8 uf3_67 = true := by decide +kernel
private theorem uc3_67_m_24 : rangeCheck 0 24 uf3_67 = true := concatenate 0 12 12 uc3_67_0 uc3_67_1
private theorem uc3_67_m_36 : rangeCheck 0 36 uf3_67 = true := concatenate 0 24 12 uc3_67_m_24 uc3_67_2
private theorem uc3_67_m_48 : rangeCheck 0 48 uf3_67 = true := concatenate 0 36 12 uc3_67_m_36 uc3_67_3
private theorem uc3_67_m_60 : rangeCheck 0 60 uf3_67 = true := concatenate 0 48 12 uc3_67_m_48 uc3_67_4
private theorem uc3_67_m_68 : rangeCheck 0 68 uf3_67 = true := concatenate 0 60 8 uc3_67_m_60 uc3_67_5
private theorem uh3_67 : StepInput 67 p u2_67 ud3_67 ut3_67 u3_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_67_m_68 (by omega) (by omega)
private def ud4_67 : Vec := f5Fixture 15 67 4
private def ut4_67 : Vec := f5Fixture 16 67 4
private def u4_67 : Vec := f5Fixture 14 67 4
private def uf4_67 : Nat → Bool := streamI 67 p u3_67 ud4_67 ut4_67 u4_67 colsGL
private theorem uc4_67_0 : rangeCheck 0 12 uf4_67 = true := by decide +kernel
private theorem uc4_67_1 : rangeCheck 12 12 uf4_67 = true := by decide +kernel
private theorem uc4_67_2 : rangeCheck 24 12 uf4_67 = true := by decide +kernel
private theorem uc4_67_3 : rangeCheck 36 12 uf4_67 = true := by decide +kernel
private theorem uc4_67_4 : rangeCheck 48 12 uf4_67 = true := by decide +kernel
private theorem uc4_67_5 : rangeCheck 60 8 uf4_67 = true := by decide +kernel
private theorem uc4_67_m_24 : rangeCheck 0 24 uf4_67 = true := concatenate 0 12 12 uc4_67_0 uc4_67_1
private theorem uc4_67_m_36 : rangeCheck 0 36 uf4_67 = true := concatenate 0 24 12 uc4_67_m_24 uc4_67_2
private theorem uc4_67_m_48 : rangeCheck 0 48 uf4_67 = true := concatenate 0 36 12 uc4_67_m_36 uc4_67_3
private theorem uc4_67_m_60 : rangeCheck 0 60 uf4_67 = true := concatenate 0 48 12 uc4_67_m_48 uc4_67_4
private theorem uc4_67_m_68 : rangeCheck 0 68 uf4_67 = true := concatenate 0 60 8 uc4_67_m_60 uc4_67_5
private theorem uh4_67 : StepInput 67 p u3_67 ud4_67 ut4_67 u4_67 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_67_m_68 (by omega) (by omega)
private def ud5_67 : Vec := f5Fixture 15 67 5
private def ut5_67 : Vec := f5Fixture 16 67 5
private def u5_67 : Vec := f5Fixture 14 67 5
private def uf5_67 : Nat → Bool := streamI 67 p u4_67 ud5_67 ut5_67 u5_67 cols0
private theorem uc5_67_0 : rangeCheck 0 12 uf5_67 = true := by decide +kernel
private theorem uc5_67_1 : rangeCheck 12 12 uf5_67 = true := by decide +kernel
private theorem uc5_67_2 : rangeCheck 24 12 uf5_67 = true := by decide +kernel
private theorem uc5_67_3 : rangeCheck 36 12 uf5_67 = true := by decide +kernel
private theorem uc5_67_4 : rangeCheck 48 12 uf5_67 = true := by decide +kernel
private theorem uc5_67_5 : rangeCheck 60 8 uf5_67 = true := by decide +kernel
private theorem uc5_67_m_24 : rangeCheck 0 24 uf5_67 = true := concatenate 0 12 12 uc5_67_0 uc5_67_1
private theorem uc5_67_m_36 : rangeCheck 0 36 uf5_67 = true := concatenate 0 24 12 uc5_67_m_24 uc5_67_2
private theorem uc5_67_m_48 : rangeCheck 0 48 uf5_67 = true := concatenate 0 36 12 uc5_67_m_36 uc5_67_3
private theorem uc5_67_m_60 : rangeCheck 0 60 uf5_67 = true := concatenate 0 48 12 uc5_67_m_48 uc5_67_4
private theorem uc5_67_m_68 : rangeCheck 0 68 uf5_67 = true := concatenate 0 60 8 uc5_67_m_60 uc5_67_5
private theorem uh5_67 : StepInput 67 p u4_67 ud5_67 ut5_67 u5_67 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_67_m_68 (by omega) (by omega)
private def usums_67 : Vec := f5Fixture 17 67 0
private theorem urr_67_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_67 usums_67) = true := by decide +kernel
private theorem urr_67_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_67 usums_67) = true := by decide +kernel
private theorem urr_67_2 : rangeCheck 48 20 (fun z => rootRowOK z a u5_67 usums_67) = true := by decide +kernel
private theorem urr_67_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_67 usums_67) = true := concatenate 0 24 24 urr_67_0 urr_67_1
private theorem urr_67_m_68 : rangeCheck 0 68 (fun z => rootRowOK z a u5_67 usums_67) = true := concatenate 0 48 20 urr_67_m_48 urr_67_2
private theorem uroot_67 : rootRaw 67 p a u5_67 = 20602056703024949171434688881106839435665219665557713354 := by
  rw [root_rows 67 p a u5_67 usums_67 (fun z hz => checked_range urr_67_m_68 (by omega) (by omega))]; decide +kernel
theorem upper6_67 : f5InUpper6 67 = f5PredUp6 67 := by
  have ok := setup67.down (by decide : 67 ≤ 67)
  have hp : WeightsCorrect 67 (bins 16 67) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 67 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 67 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 67 u0_67 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_67_m_68 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 67 ≤ 113) _ _ p u0_67 ud1_67 ut1_67 u1_67 colsGL hp hkGL uh1_67,
      mat_step (by decide : 67 ≤ 113) _ _ p u1_67 ud2_67 ut2_67 u2_67 colsGL hp hkGL uh2_67,
      mat_step (by decide : 67 ≤ 113) _ _ p u2_67 ud3_67 ut3_67 u3_67 colsGL hp hkGL uh3_67,
      mat_step (by decide : 67 ≤ 113) _ _ p u3_67 ud4_67 ut4_67 u4_67 colsGL hp hkGL uh4_67,
      mat_step (by decide : 67 ≤ 113) _ _ p u4_67 ud5_67 ut5_67 u5_67 cols0 hp hk0 uh5_67]
  exact ((root_correct p a u5_67 ok.weights ok.initial).trans uroot_67).trans (by decide +kernel)
end Q67

end ShrincsGolfCandidate.F5_2871.OccReplay11
