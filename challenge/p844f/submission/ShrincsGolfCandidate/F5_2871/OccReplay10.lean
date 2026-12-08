import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay10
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

section Q65
private def s0_65 : Vec := f5Fixture 10 65 0
private theorem st_65_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_65.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_65_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_65.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_65_2 : rangeCheck 48 18 (fun z => fastStartOK z (s0_65.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_65_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_65.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_65_0 st_65_1
private theorem st_65_m_66 : rangeCheck 0 66 (fun z => fastStartOK z (s0_65.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 18 st_65_m_48 st_65_2
private def d1_65 : Vec := f5Fixture 11 65 1
private def t1_65 : Vec := f5Fixture 12 65 1
private def s1_65 : Vec := f5Fixture 10 65 1
private def f1_65 : Nat → Bool := streamI 65 p s0_65 d1_65 t1_65 s1_65 colsGL
private theorem c1_65_0 : rangeCheck 0 12 f1_65 = true := by decide +kernel
private theorem c1_65_1 : rangeCheck 12 12 f1_65 = true := by decide +kernel
private theorem c1_65_2 : rangeCheck 24 12 f1_65 = true := by decide +kernel
private theorem c1_65_3 : rangeCheck 36 12 f1_65 = true := by decide +kernel
private theorem c1_65_4 : rangeCheck 48 12 f1_65 = true := by decide +kernel
private theorem c1_65_5 : rangeCheck 60 6 f1_65 = true := by decide +kernel
private theorem c1_65_m_24 : rangeCheck 0 24 f1_65 = true := concatenate 0 12 12 c1_65_0 c1_65_1
private theorem c1_65_m_36 : rangeCheck 0 36 f1_65 = true := concatenate 0 24 12 c1_65_m_24 c1_65_2
private theorem c1_65_m_48 : rangeCheck 0 48 f1_65 = true := concatenate 0 36 12 c1_65_m_36 c1_65_3
private theorem c1_65_m_60 : rangeCheck 0 60 f1_65 = true := concatenate 0 48 12 c1_65_m_48 c1_65_4
private theorem c1_65_m_66 : rangeCheck 0 66 f1_65 = true := concatenate 0 60 6 c1_65_m_60 c1_65_5
private theorem h1_65 : StepInput 65 p s0_65 d1_65 t1_65 s1_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_65_m_66 (by omega) (by omega)
private def d2_65 : Vec := f5Fixture 11 65 2
private def t2_65 : Vec := f5Fixture 12 65 2
private def s2_65 : Vec := f5Fixture 10 65 2
private def f2_65 : Nat → Bool := streamI 65 p s1_65 d2_65 t2_65 s2_65 colsGL
private theorem c2_65_0 : rangeCheck 0 12 f2_65 = true := by decide +kernel
private theorem c2_65_1 : rangeCheck 12 12 f2_65 = true := by decide +kernel
private theorem c2_65_2 : rangeCheck 24 12 f2_65 = true := by decide +kernel
private theorem c2_65_3 : rangeCheck 36 12 f2_65 = true := by decide +kernel
private theorem c2_65_4 : rangeCheck 48 12 f2_65 = true := by decide +kernel
private theorem c2_65_5 : rangeCheck 60 6 f2_65 = true := by decide +kernel
private theorem c2_65_m_24 : rangeCheck 0 24 f2_65 = true := concatenate 0 12 12 c2_65_0 c2_65_1
private theorem c2_65_m_36 : rangeCheck 0 36 f2_65 = true := concatenate 0 24 12 c2_65_m_24 c2_65_2
private theorem c2_65_m_48 : rangeCheck 0 48 f2_65 = true := concatenate 0 36 12 c2_65_m_36 c2_65_3
private theorem c2_65_m_60 : rangeCheck 0 60 f2_65 = true := concatenate 0 48 12 c2_65_m_48 c2_65_4
private theorem c2_65_m_66 : rangeCheck 0 66 f2_65 = true := concatenate 0 60 6 c2_65_m_60 c2_65_5
private theorem h2_65 : StepInput 65 p s1_65 d2_65 t2_65 s2_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_65_m_66 (by omega) (by omega)
private def d3_65 : Vec := f5Fixture 11 65 3
private def t3_65 : Vec := f5Fixture 12 65 3
private def s3_65 : Vec := f5Fixture 10 65 3
private def f3_65 : Nat → Bool := streamI 65 p s2_65 d3_65 t3_65 s3_65 colsGL
private theorem c3_65_0 : rangeCheck 0 12 f3_65 = true := by decide +kernel
private theorem c3_65_1 : rangeCheck 12 12 f3_65 = true := by decide +kernel
private theorem c3_65_2 : rangeCheck 24 12 f3_65 = true := by decide +kernel
private theorem c3_65_3 : rangeCheck 36 12 f3_65 = true := by decide +kernel
private theorem c3_65_4 : rangeCheck 48 12 f3_65 = true := by decide +kernel
private theorem c3_65_5 : rangeCheck 60 6 f3_65 = true := by decide +kernel
private theorem c3_65_m_24 : rangeCheck 0 24 f3_65 = true := concatenate 0 12 12 c3_65_0 c3_65_1
private theorem c3_65_m_36 : rangeCheck 0 36 f3_65 = true := concatenate 0 24 12 c3_65_m_24 c3_65_2
private theorem c3_65_m_48 : rangeCheck 0 48 f3_65 = true := concatenate 0 36 12 c3_65_m_36 c3_65_3
private theorem c3_65_m_60 : rangeCheck 0 60 f3_65 = true := concatenate 0 48 12 c3_65_m_48 c3_65_4
private theorem c3_65_m_66 : rangeCheck 0 66 f3_65 = true := concatenate 0 60 6 c3_65_m_60 c3_65_5
private theorem h3_65 : StepInput 65 p s2_65 d3_65 t3_65 s3_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_65_m_66 (by omega) (by omega)
private def d4_65 : Vec := f5Fixture 11 65 4
private def t4_65 : Vec := f5Fixture 12 65 4
private def s4_65 : Vec := f5Fixture 10 65 4
private def f4_65 : Nat → Bool := streamI 65 p s3_65 d4_65 t4_65 s4_65 colsGL
private theorem c4_65_0 : rangeCheck 0 12 f4_65 = true := by decide +kernel
private theorem c4_65_1 : rangeCheck 12 12 f4_65 = true := by decide +kernel
private theorem c4_65_2 : rangeCheck 24 12 f4_65 = true := by decide +kernel
private theorem c4_65_3 : rangeCheck 36 12 f4_65 = true := by decide +kernel
private theorem c4_65_4 : rangeCheck 48 12 f4_65 = true := by decide +kernel
private theorem c4_65_5 : rangeCheck 60 6 f4_65 = true := by decide +kernel
private theorem c4_65_m_24 : rangeCheck 0 24 f4_65 = true := concatenate 0 12 12 c4_65_0 c4_65_1
private theorem c4_65_m_36 : rangeCheck 0 36 f4_65 = true := concatenate 0 24 12 c4_65_m_24 c4_65_2
private theorem c4_65_m_48 : rangeCheck 0 48 f4_65 = true := concatenate 0 36 12 c4_65_m_36 c4_65_3
private theorem c4_65_m_60 : rangeCheck 0 60 f4_65 = true := concatenate 0 48 12 c4_65_m_48 c4_65_4
private theorem c4_65_m_66 : rangeCheck 0 66 f4_65 = true := concatenate 0 60 6 c4_65_m_60 c4_65_5
private theorem h4_65 : StepInput 65 p s3_65 d4_65 t4_65 s4_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_65_m_66 (by omega) (by omega)
private def d5_65 : Vec := f5Fixture 11 65 5
private def t5_65 : Vec := f5Fixture 12 65 5
private def s5_65 : Vec := f5Fixture 10 65 5
private def f5_65 : Nat → Bool := streamI 65 p s4_65 d5_65 t5_65 s5_65 colsGL
private theorem c5_65_0 : rangeCheck 0 12 f5_65 = true := by decide +kernel
private theorem c5_65_1 : rangeCheck 12 12 f5_65 = true := by decide +kernel
private theorem c5_65_2 : rangeCheck 24 12 f5_65 = true := by decide +kernel
private theorem c5_65_3 : rangeCheck 36 12 f5_65 = true := by decide +kernel
private theorem c5_65_4 : rangeCheck 48 12 f5_65 = true := by decide +kernel
private theorem c5_65_5 : rangeCheck 60 6 f5_65 = true := by decide +kernel
private theorem c5_65_m_24 : rangeCheck 0 24 f5_65 = true := concatenate 0 12 12 c5_65_0 c5_65_1
private theorem c5_65_m_36 : rangeCheck 0 36 f5_65 = true := concatenate 0 24 12 c5_65_m_24 c5_65_2
private theorem c5_65_m_48 : rangeCheck 0 48 f5_65 = true := concatenate 0 36 12 c5_65_m_36 c5_65_3
private theorem c5_65_m_60 : rangeCheck 0 60 f5_65 = true := concatenate 0 48 12 c5_65_m_48 c5_65_4
private theorem c5_65_m_66 : rangeCheck 0 66 f5_65 = true := concatenate 0 60 6 c5_65_m_60 c5_65_5
private theorem h5_65 : StepInput 65 p s4_65 d5_65 t5_65 s5_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_65_m_66 (by omega) (by omega)
private def d6_65 : Vec := f5Fixture 11 65 6
private def t6_65 : Vec := f5Fixture 12 65 6
private def s6_65 : Vec := f5Fixture 10 65 6
private def f6_65 : Nat → Bool := streamI 65 p s5_65 d6_65 t6_65 s6_65 colsG
private theorem c6_65_0 : rangeCheck 0 12 f6_65 = true := by decide +kernel
private theorem c6_65_1 : rangeCheck 12 12 f6_65 = true := by decide +kernel
private theorem c6_65_2 : rangeCheck 24 12 f6_65 = true := by decide +kernel
private theorem c6_65_3 : rangeCheck 36 12 f6_65 = true := by decide +kernel
private theorem c6_65_4 : rangeCheck 48 12 f6_65 = true := by decide +kernel
private theorem c6_65_5 : rangeCheck 60 6 f6_65 = true := by decide +kernel
private theorem c6_65_m_24 : rangeCheck 0 24 f6_65 = true := concatenate 0 12 12 c6_65_0 c6_65_1
private theorem c6_65_m_36 : rangeCheck 0 36 f6_65 = true := concatenate 0 24 12 c6_65_m_24 c6_65_2
private theorem c6_65_m_48 : rangeCheck 0 48 f6_65 = true := concatenate 0 36 12 c6_65_m_36 c6_65_3
private theorem c6_65_m_60 : rangeCheck 0 60 f6_65 = true := concatenate 0 48 12 c6_65_m_48 c6_65_4
private theorem c6_65_m_66 : rangeCheck 0 66 f6_65 = true := concatenate 0 60 6 c6_65_m_60 c6_65_5
private theorem h6_65 : StepInput 65 p s5_65 d6_65 t6_65 s6_65 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_65_m_66 (by omega) (by omega)
private def d7_65 : Vec := f5Fixture 11 65 7
private def t7_65 : Vec := f5Fixture 12 65 7
private def s7_65 : Vec := f5Fixture 10 65 7
private def f7_65 : Nat → Bool := streamI 65 p s6_65 d7_65 t7_65 s7_65 colsGL
private theorem c7_65_0 : rangeCheck 0 12 f7_65 = true := by decide +kernel
private theorem c7_65_1 : rangeCheck 12 12 f7_65 = true := by decide +kernel
private theorem c7_65_2 : rangeCheck 24 12 f7_65 = true := by decide +kernel
private theorem c7_65_3 : rangeCheck 36 12 f7_65 = true := by decide +kernel
private theorem c7_65_4 : rangeCheck 48 12 f7_65 = true := by decide +kernel
private theorem c7_65_5 : rangeCheck 60 6 f7_65 = true := by decide +kernel
private theorem c7_65_m_24 : rangeCheck 0 24 f7_65 = true := concatenate 0 12 12 c7_65_0 c7_65_1
private theorem c7_65_m_36 : rangeCheck 0 36 f7_65 = true := concatenate 0 24 12 c7_65_m_24 c7_65_2
private theorem c7_65_m_48 : rangeCheck 0 48 f7_65 = true := concatenate 0 36 12 c7_65_m_36 c7_65_3
private theorem c7_65_m_60 : rangeCheck 0 60 f7_65 = true := concatenate 0 48 12 c7_65_m_48 c7_65_4
private theorem c7_65_m_66 : rangeCheck 0 66 f7_65 = true := concatenate 0 60 6 c7_65_m_60 c7_65_5
private theorem h7_65 : StepInput 65 p s6_65 d7_65 t7_65 s7_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_65_m_66 (by omega) (by omega)
private def d8_65 : Vec := f5Fixture 11 65 8
private def t8_65 : Vec := f5Fixture 12 65 8
private def s8_65 : Vec := f5Fixture 10 65 8
private def f8_65 : Nat → Bool := streamI 65 p s7_65 d8_65 t8_65 s8_65 colsGL
private theorem c8_65_0 : rangeCheck 0 12 f8_65 = true := by decide +kernel
private theorem c8_65_1 : rangeCheck 12 12 f8_65 = true := by decide +kernel
private theorem c8_65_2 : rangeCheck 24 12 f8_65 = true := by decide +kernel
private theorem c8_65_3 : rangeCheck 36 12 f8_65 = true := by decide +kernel
private theorem c8_65_4 : rangeCheck 48 12 f8_65 = true := by decide +kernel
private theorem c8_65_5 : rangeCheck 60 6 f8_65 = true := by decide +kernel
private theorem c8_65_m_24 : rangeCheck 0 24 f8_65 = true := concatenate 0 12 12 c8_65_0 c8_65_1
private theorem c8_65_m_36 : rangeCheck 0 36 f8_65 = true := concatenate 0 24 12 c8_65_m_24 c8_65_2
private theorem c8_65_m_48 : rangeCheck 0 48 f8_65 = true := concatenate 0 36 12 c8_65_m_36 c8_65_3
private theorem c8_65_m_60 : rangeCheck 0 60 f8_65 = true := concatenate 0 48 12 c8_65_m_48 c8_65_4
private theorem c8_65_m_66 : rangeCheck 0 66 f8_65 = true := concatenate 0 60 6 c8_65_m_60 c8_65_5
private theorem h8_65 : StepInput 65 p s7_65 d8_65 t8_65 s8_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_65_m_66 (by omega) (by omega)
private def d9_65 : Vec := f5Fixture 11 65 9
private def t9_65 : Vec := f5Fixture 12 65 9
private def s9_65 : Vec := f5Fixture 10 65 9
private def f9_65 : Nat → Bool := streamI 65 p s8_65 d9_65 t9_65 s9_65 colsGL
private theorem c9_65_0 : rangeCheck 0 12 f9_65 = true := by decide +kernel
private theorem c9_65_1 : rangeCheck 12 12 f9_65 = true := by decide +kernel
private theorem c9_65_2 : rangeCheck 24 12 f9_65 = true := by decide +kernel
private theorem c9_65_3 : rangeCheck 36 12 f9_65 = true := by decide +kernel
private theorem c9_65_4 : rangeCheck 48 12 f9_65 = true := by decide +kernel
private theorem c9_65_5 : rangeCheck 60 6 f9_65 = true := by decide +kernel
private theorem c9_65_m_24 : rangeCheck 0 24 f9_65 = true := concatenate 0 12 12 c9_65_0 c9_65_1
private theorem c9_65_m_36 : rangeCheck 0 36 f9_65 = true := concatenate 0 24 12 c9_65_m_24 c9_65_2
private theorem c9_65_m_48 : rangeCheck 0 48 f9_65 = true := concatenate 0 36 12 c9_65_m_36 c9_65_3
private theorem c9_65_m_60 : rangeCheck 0 60 f9_65 = true := concatenate 0 48 12 c9_65_m_48 c9_65_4
private theorem c9_65_m_66 : rangeCheck 0 66 f9_65 = true := concatenate 0 60 6 c9_65_m_60 c9_65_5
private theorem h9_65 : StepInput 65 p s8_65 d9_65 t9_65 s9_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_65_m_66 (by omega) (by omega)
private def d10_65 : Vec := f5Fixture 11 65 10
private def t10_65 : Vec := f5Fixture 12 65 10
private def s10_65 : Vec := f5Fixture 10 65 10
private def f10_65 : Nat → Bool := streamI 65 p s9_65 d10_65 t10_65 s10_65 colsGL
private theorem c10_65_0 : rangeCheck 0 12 f10_65 = true := by decide +kernel
private theorem c10_65_1 : rangeCheck 12 12 f10_65 = true := by decide +kernel
private theorem c10_65_2 : rangeCheck 24 12 f10_65 = true := by decide +kernel
private theorem c10_65_3 : rangeCheck 36 12 f10_65 = true := by decide +kernel
private theorem c10_65_4 : rangeCheck 48 12 f10_65 = true := by decide +kernel
private theorem c10_65_5 : rangeCheck 60 6 f10_65 = true := by decide +kernel
private theorem c10_65_m_24 : rangeCheck 0 24 f10_65 = true := concatenate 0 12 12 c10_65_0 c10_65_1
private theorem c10_65_m_36 : rangeCheck 0 36 f10_65 = true := concatenate 0 24 12 c10_65_m_24 c10_65_2
private theorem c10_65_m_48 : rangeCheck 0 48 f10_65 = true := concatenate 0 36 12 c10_65_m_36 c10_65_3
private theorem c10_65_m_60 : rangeCheck 0 60 f10_65 = true := concatenate 0 48 12 c10_65_m_48 c10_65_4
private theorem c10_65_m_66 : rangeCheck 0 66 f10_65 = true := concatenate 0 60 6 c10_65_m_60 c10_65_5
private theorem h10_65 : StepInput 65 p s9_65 d10_65 t10_65 s10_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_65_m_66 (by omega) (by omega)
private def d11_65 : Vec := f5Fixture 11 65 11
private def t11_65 : Vec := f5Fixture 12 65 11
private def s11_65 : Vec := f5Fixture 10 65 11
private def f11_65 : Nat → Bool := streamI 65 p s10_65 d11_65 t11_65 s11_65 cols0
private theorem c11_65_0 : rangeCheck 0 12 f11_65 = true := by decide +kernel
private theorem c11_65_1 : rangeCheck 12 12 f11_65 = true := by decide +kernel
private theorem c11_65_2 : rangeCheck 24 12 f11_65 = true := by decide +kernel
private theorem c11_65_3 : rangeCheck 36 12 f11_65 = true := by decide +kernel
private theorem c11_65_4 : rangeCheck 48 12 f11_65 = true := by decide +kernel
private theorem c11_65_5 : rangeCheck 60 6 f11_65 = true := by decide +kernel
private theorem c11_65_m_24 : rangeCheck 0 24 f11_65 = true := concatenate 0 12 12 c11_65_0 c11_65_1
private theorem c11_65_m_36 : rangeCheck 0 36 f11_65 = true := concatenate 0 24 12 c11_65_m_24 c11_65_2
private theorem c11_65_m_48 : rangeCheck 0 48 f11_65 = true := concatenate 0 36 12 c11_65_m_36 c11_65_3
private theorem c11_65_m_60 : rangeCheck 0 60 f11_65 = true := concatenate 0 48 12 c11_65_m_48 c11_65_4
private theorem c11_65_m_66 : rangeCheck 0 66 f11_65 = true := concatenate 0 60 6 c11_65_m_60 c11_65_5
private theorem h11_65 : StepInput 65 p s10_65 d11_65 t11_65 s11_65 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_65_m_66 (by omega) (by omega)
private def sums_65 : Vec := f5Fixture 13 65 0
private theorem rr_65_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_65 sums_65) = true := by decide +kernel
private theorem rr_65_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_65 sums_65) = true := by decide +kernel
private theorem rr_65_2 : rangeCheck 48 18 (fun z => rootRowOK z a s11_65 sums_65) = true := by decide +kernel
private theorem rr_65_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_65 sums_65) = true := concatenate 0 24 24 rr_65_0 rr_65_1
private theorem rr_65_m_66 : rangeCheck 0 66 (fun z => rootRowOK z a s11_65 sums_65) = true := concatenate 0 48 18 rr_65_m_48 rr_65_2
private theorem root_65 : rootRaw 65 p a s11_65 = 10919520168249625399561674414397387965857069 := by
  rw [root_rows 65 p a s11_65 sums_65 (fun z hz => checked_range rr_65_m_66 (by omega) (by omega))]; decide +kernel
private theorem rm_65_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_65.getD z 0)) = true := by decide +kernel
private theorem rm_65_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_65.getD z 0)) = true := by decide +kernel
private theorem rm_65_2 : rangeCheck 48 18 (fun z => rowMaxOK z (s5_65.getD z 0)) = true := by decide +kernel
private theorem rm_65_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_65.getD z 0)) = true := concatenate 0 24 24 rm_65_0 rm_65_1
private theorem rm_65_m_66 : rangeCheck 0 66 (fun z => rowMaxOK z (s5_65.getD z 0)) = true := concatenate 0 48 18 rm_65_m_48 rm_65_2
private theorem lo6val_65 : lower6Raw 65 p s5_65 = f5PredLo6 65 := by decide +kernel
private theorem state5_65 : f5State5 65 = matrix 65 s5_65 := by
  have ok := setup67.down (by decide : 65 ≤ 67)
  have hp : WeightsCorrect 65 (bins 16 65) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 65 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 65 s0_65 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_65_m_66 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 65 ≤ 113) _ _ p s0_65 d1_65 t1_65 s1_65 colsGL hp hkGL h1_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s1_65 d2_65 t2_65 s2_65 colsGL hp hkGL h2_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s2_65 d3_65 t3_65 s3_65 colsGL hp hkGL h3_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s3_65 d4_65 t4_65 s4_65 colsGL hp hkGL h4_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s4_65 d5_65 t5_65 s5_65 colsGL hp hkGL h5_65]
theorem lower6_65 (pick : Nat → Nat) (hpick : ∀ z ≤ 65, pick z ≤ z) :
    round (sum (65 + 1) fun z => read (bins 16 65) 65 z * read (f5State5 65) z (pick z)) ≤ f5PredLo6 65 := by
  have ok := setup67.down (by decide : 65 ≤ 67)
  rw [state5_65]
  exact (lower6_bound p s5_65 ok.weights (fun z hz => checked_range rm_65_m_66 (by omega) (by omega)) pick hpick).trans_eq lo6val_65
theorem replay_65 : f5Inside 65 = f5Predicted 65 := by
  have ok := setup67.down (by decide : 65 ≤ 67)
  have hp : WeightsCorrect 65 (bins 16 65) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 65 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 65 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 65 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_65]
  rw [mat_step (by decide : 65 ≤ 113) _ _ p s5_65 d6_65 t6_65 s6_65 colsG hp hkG h6_65]; simp only [iterate]
  rw [mat_step (by decide : 65 ≤ 113) _ _ p s6_65 d7_65 t7_65 s7_65 colsGL hp hkGL h7_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s7_65 d8_65 t8_65 s8_65 colsGL hp hkGL h8_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s8_65 d9_65 t9_65 s9_65 colsGL hp hkGL h9_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s9_65 d10_65 t10_65 s10_65 colsGL hp hkGL h10_65,
      mat_step (by decide : 65 ≤ 113) _ _ p s10_65 d11_65 t11_65 s11_65 cols0 hp hk0 h11_65]
  exact ((root_correct p a s11_65 ok.weights ok.initial).trans root_65).trans (by decide +kernel)
private def u0_65 : Vec := f5Fixture 14 65 0
private theorem ust_65_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_65.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_65_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_65.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_65_2 : rangeCheck 48 18 (fun z => fastStartOK z (u0_65.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_65_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_65.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_65_0 ust_65_1
private theorem ust_65_m_66 : rangeCheck 0 66 (fun z => fastStartOK z (u0_65.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 18 ust_65_m_48 ust_65_2
private def ud1_65 : Vec := f5Fixture 15 65 1
private def ut1_65 : Vec := f5Fixture 16 65 1
private def u1_65 : Vec := f5Fixture 14 65 1
private def uf1_65 : Nat → Bool := streamI 65 p u0_65 ud1_65 ut1_65 u1_65 colsGL
private theorem uc1_65_0 : rangeCheck 0 12 uf1_65 = true := by decide +kernel
private theorem uc1_65_1 : rangeCheck 12 12 uf1_65 = true := by decide +kernel
private theorem uc1_65_2 : rangeCheck 24 12 uf1_65 = true := by decide +kernel
private theorem uc1_65_3 : rangeCheck 36 12 uf1_65 = true := by decide +kernel
private theorem uc1_65_4 : rangeCheck 48 12 uf1_65 = true := by decide +kernel
private theorem uc1_65_5 : rangeCheck 60 6 uf1_65 = true := by decide +kernel
private theorem uc1_65_m_24 : rangeCheck 0 24 uf1_65 = true := concatenate 0 12 12 uc1_65_0 uc1_65_1
private theorem uc1_65_m_36 : rangeCheck 0 36 uf1_65 = true := concatenate 0 24 12 uc1_65_m_24 uc1_65_2
private theorem uc1_65_m_48 : rangeCheck 0 48 uf1_65 = true := concatenate 0 36 12 uc1_65_m_36 uc1_65_3
private theorem uc1_65_m_60 : rangeCheck 0 60 uf1_65 = true := concatenate 0 48 12 uc1_65_m_48 uc1_65_4
private theorem uc1_65_m_66 : rangeCheck 0 66 uf1_65 = true := concatenate 0 60 6 uc1_65_m_60 uc1_65_5
private theorem uh1_65 : StepInput 65 p u0_65 ud1_65 ut1_65 u1_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_65_m_66 (by omega) (by omega)
private def ud2_65 : Vec := f5Fixture 15 65 2
private def ut2_65 : Vec := f5Fixture 16 65 2
private def u2_65 : Vec := f5Fixture 14 65 2
private def uf2_65 : Nat → Bool := streamI 65 p u1_65 ud2_65 ut2_65 u2_65 colsGL
private theorem uc2_65_0 : rangeCheck 0 12 uf2_65 = true := by decide +kernel
private theorem uc2_65_1 : rangeCheck 12 12 uf2_65 = true := by decide +kernel
private theorem uc2_65_2 : rangeCheck 24 12 uf2_65 = true := by decide +kernel
private theorem uc2_65_3 : rangeCheck 36 12 uf2_65 = true := by decide +kernel
private theorem uc2_65_4 : rangeCheck 48 12 uf2_65 = true := by decide +kernel
private theorem uc2_65_5 : rangeCheck 60 6 uf2_65 = true := by decide +kernel
private theorem uc2_65_m_24 : rangeCheck 0 24 uf2_65 = true := concatenate 0 12 12 uc2_65_0 uc2_65_1
private theorem uc2_65_m_36 : rangeCheck 0 36 uf2_65 = true := concatenate 0 24 12 uc2_65_m_24 uc2_65_2
private theorem uc2_65_m_48 : rangeCheck 0 48 uf2_65 = true := concatenate 0 36 12 uc2_65_m_36 uc2_65_3
private theorem uc2_65_m_60 : rangeCheck 0 60 uf2_65 = true := concatenate 0 48 12 uc2_65_m_48 uc2_65_4
private theorem uc2_65_m_66 : rangeCheck 0 66 uf2_65 = true := concatenate 0 60 6 uc2_65_m_60 uc2_65_5
private theorem uh2_65 : StepInput 65 p u1_65 ud2_65 ut2_65 u2_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_65_m_66 (by omega) (by omega)
private def ud3_65 : Vec := f5Fixture 15 65 3
private def ut3_65 : Vec := f5Fixture 16 65 3
private def u3_65 : Vec := f5Fixture 14 65 3
private def uf3_65 : Nat → Bool := streamI 65 p u2_65 ud3_65 ut3_65 u3_65 colsGL
private theorem uc3_65_0 : rangeCheck 0 12 uf3_65 = true := by decide +kernel
private theorem uc3_65_1 : rangeCheck 12 12 uf3_65 = true := by decide +kernel
private theorem uc3_65_2 : rangeCheck 24 12 uf3_65 = true := by decide +kernel
private theorem uc3_65_3 : rangeCheck 36 12 uf3_65 = true := by decide +kernel
private theorem uc3_65_4 : rangeCheck 48 12 uf3_65 = true := by decide +kernel
private theorem uc3_65_5 : rangeCheck 60 6 uf3_65 = true := by decide +kernel
private theorem uc3_65_m_24 : rangeCheck 0 24 uf3_65 = true := concatenate 0 12 12 uc3_65_0 uc3_65_1
private theorem uc3_65_m_36 : rangeCheck 0 36 uf3_65 = true := concatenate 0 24 12 uc3_65_m_24 uc3_65_2
private theorem uc3_65_m_48 : rangeCheck 0 48 uf3_65 = true := concatenate 0 36 12 uc3_65_m_36 uc3_65_3
private theorem uc3_65_m_60 : rangeCheck 0 60 uf3_65 = true := concatenate 0 48 12 uc3_65_m_48 uc3_65_4
private theorem uc3_65_m_66 : rangeCheck 0 66 uf3_65 = true := concatenate 0 60 6 uc3_65_m_60 uc3_65_5
private theorem uh3_65 : StepInput 65 p u2_65 ud3_65 ut3_65 u3_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_65_m_66 (by omega) (by omega)
private def ud4_65 : Vec := f5Fixture 15 65 4
private def ut4_65 : Vec := f5Fixture 16 65 4
private def u4_65 : Vec := f5Fixture 14 65 4
private def uf4_65 : Nat → Bool := streamI 65 p u3_65 ud4_65 ut4_65 u4_65 colsGL
private theorem uc4_65_0 : rangeCheck 0 12 uf4_65 = true := by decide +kernel
private theorem uc4_65_1 : rangeCheck 12 12 uf4_65 = true := by decide +kernel
private theorem uc4_65_2 : rangeCheck 24 12 uf4_65 = true := by decide +kernel
private theorem uc4_65_3 : rangeCheck 36 12 uf4_65 = true := by decide +kernel
private theorem uc4_65_4 : rangeCheck 48 12 uf4_65 = true := by decide +kernel
private theorem uc4_65_5 : rangeCheck 60 6 uf4_65 = true := by decide +kernel
private theorem uc4_65_m_24 : rangeCheck 0 24 uf4_65 = true := concatenate 0 12 12 uc4_65_0 uc4_65_1
private theorem uc4_65_m_36 : rangeCheck 0 36 uf4_65 = true := concatenate 0 24 12 uc4_65_m_24 uc4_65_2
private theorem uc4_65_m_48 : rangeCheck 0 48 uf4_65 = true := concatenate 0 36 12 uc4_65_m_36 uc4_65_3
private theorem uc4_65_m_60 : rangeCheck 0 60 uf4_65 = true := concatenate 0 48 12 uc4_65_m_48 uc4_65_4
private theorem uc4_65_m_66 : rangeCheck 0 66 uf4_65 = true := concatenate 0 60 6 uc4_65_m_60 uc4_65_5
private theorem uh4_65 : StepInput 65 p u3_65 ud4_65 ut4_65 u4_65 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_65_m_66 (by omega) (by omega)
private def ud5_65 : Vec := f5Fixture 15 65 5
private def ut5_65 : Vec := f5Fixture 16 65 5
private def u5_65 : Vec := f5Fixture 14 65 5
private def uf5_65 : Nat → Bool := streamI 65 p u4_65 ud5_65 ut5_65 u5_65 cols0
private theorem uc5_65_0 : rangeCheck 0 12 uf5_65 = true := by decide +kernel
private theorem uc5_65_1 : rangeCheck 12 12 uf5_65 = true := by decide +kernel
private theorem uc5_65_2 : rangeCheck 24 12 uf5_65 = true := by decide +kernel
private theorem uc5_65_3 : rangeCheck 36 12 uf5_65 = true := by decide +kernel
private theorem uc5_65_4 : rangeCheck 48 12 uf5_65 = true := by decide +kernel
private theorem uc5_65_5 : rangeCheck 60 6 uf5_65 = true := by decide +kernel
private theorem uc5_65_m_24 : rangeCheck 0 24 uf5_65 = true := concatenate 0 12 12 uc5_65_0 uc5_65_1
private theorem uc5_65_m_36 : rangeCheck 0 36 uf5_65 = true := concatenate 0 24 12 uc5_65_m_24 uc5_65_2
private theorem uc5_65_m_48 : rangeCheck 0 48 uf5_65 = true := concatenate 0 36 12 uc5_65_m_36 uc5_65_3
private theorem uc5_65_m_60 : rangeCheck 0 60 uf5_65 = true := concatenate 0 48 12 uc5_65_m_48 uc5_65_4
private theorem uc5_65_m_66 : rangeCheck 0 66 uf5_65 = true := concatenate 0 60 6 uc5_65_m_60 uc5_65_5
private theorem uh5_65 : StepInput 65 p u4_65 ud5_65 ut5_65 u5_65 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_65_m_66 (by omega) (by omega)
private def usums_65 : Vec := f5Fixture 17 65 0
private theorem urr_65_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_65 usums_65) = true := by decide +kernel
private theorem urr_65_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_65 usums_65) = true := by decide +kernel
private theorem urr_65_2 : rangeCheck 48 18 (fun z => rootRowOK z a u5_65 usums_65) = true := by decide +kernel
private theorem urr_65_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_65 usums_65) = true := concatenate 0 24 24 urr_65_0 urr_65_1
private theorem urr_65_m_66 : rangeCheck 0 66 (fun z => rootRowOK z a u5_65 usums_65) = true := concatenate 0 48 18 urr_65_m_48 urr_65_2
private theorem uroot_65 : rootRaw 65 p a u5_65 = 15760625096100321605279626091558498086253814711502367585 := by
  rw [root_rows 65 p a u5_65 usums_65 (fun z hz => checked_range urr_65_m_66 (by omega) (by omega))]; decide +kernel
theorem upper6_65 : f5InUpper6 65 = f5PredUp6 65 := by
  have ok := setup67.down (by decide : 65 ≤ 67)
  have hp : WeightsCorrect 65 (bins 16 65) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 65 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 65 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 65 u0_65 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_65_m_66 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 65 ≤ 113) _ _ p u0_65 ud1_65 ut1_65 u1_65 colsGL hp hkGL uh1_65,
      mat_step (by decide : 65 ≤ 113) _ _ p u1_65 ud2_65 ut2_65 u2_65 colsGL hp hkGL uh2_65,
      mat_step (by decide : 65 ≤ 113) _ _ p u2_65 ud3_65 ut3_65 u3_65 colsGL hp hkGL uh3_65,
      mat_step (by decide : 65 ≤ 113) _ _ p u3_65 ud4_65 ut4_65 u4_65 colsGL hp hkGL uh4_65,
      mat_step (by decide : 65 ≤ 113) _ _ p u4_65 ud5_65 ut5_65 u5_65 cols0 hp hk0 uh5_65]
  exact ((root_correct p a u5_65 ok.weights ok.initial).trans uroot_65).trans (by decide +kernel)
end Q65

section Q66
private def s0_66 : Vec := f5Fixture 10 66 0
private theorem st_66_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_66.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_66_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_66.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_66_2 : rangeCheck 48 19 (fun z => fastStartOK z (s0_66.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_66_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_66.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_66_0 st_66_1
private theorem st_66_m_67 : rangeCheck 0 67 (fun z => fastStartOK z (s0_66.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 19 st_66_m_48 st_66_2
private def d1_66 : Vec := f5Fixture 11 66 1
private def t1_66 : Vec := f5Fixture 12 66 1
private def s1_66 : Vec := f5Fixture 10 66 1
private def f1_66 : Nat → Bool := streamI 66 p s0_66 d1_66 t1_66 s1_66 colsGL
private theorem c1_66_0 : rangeCheck 0 12 f1_66 = true := by decide +kernel
private theorem c1_66_1 : rangeCheck 12 12 f1_66 = true := by decide +kernel
private theorem c1_66_2 : rangeCheck 24 12 f1_66 = true := by decide +kernel
private theorem c1_66_3 : rangeCheck 36 12 f1_66 = true := by decide +kernel
private theorem c1_66_4 : rangeCheck 48 12 f1_66 = true := by decide +kernel
private theorem c1_66_5 : rangeCheck 60 7 f1_66 = true := by decide +kernel
private theorem c1_66_m_24 : rangeCheck 0 24 f1_66 = true := concatenate 0 12 12 c1_66_0 c1_66_1
private theorem c1_66_m_36 : rangeCheck 0 36 f1_66 = true := concatenate 0 24 12 c1_66_m_24 c1_66_2
private theorem c1_66_m_48 : rangeCheck 0 48 f1_66 = true := concatenate 0 36 12 c1_66_m_36 c1_66_3
private theorem c1_66_m_60 : rangeCheck 0 60 f1_66 = true := concatenate 0 48 12 c1_66_m_48 c1_66_4
private theorem c1_66_m_67 : rangeCheck 0 67 f1_66 = true := concatenate 0 60 7 c1_66_m_60 c1_66_5
private theorem h1_66 : StepInput 66 p s0_66 d1_66 t1_66 s1_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_66_m_67 (by omega) (by omega)
private def d2_66 : Vec := f5Fixture 11 66 2
private def t2_66 : Vec := f5Fixture 12 66 2
private def s2_66 : Vec := f5Fixture 10 66 2
private def f2_66 : Nat → Bool := streamI 66 p s1_66 d2_66 t2_66 s2_66 colsGL
private theorem c2_66_0 : rangeCheck 0 12 f2_66 = true := by decide +kernel
private theorem c2_66_1 : rangeCheck 12 12 f2_66 = true := by decide +kernel
private theorem c2_66_2 : rangeCheck 24 12 f2_66 = true := by decide +kernel
private theorem c2_66_3 : rangeCheck 36 12 f2_66 = true := by decide +kernel
private theorem c2_66_4 : rangeCheck 48 12 f2_66 = true := by decide +kernel
private theorem c2_66_5 : rangeCheck 60 7 f2_66 = true := by decide +kernel
private theorem c2_66_m_24 : rangeCheck 0 24 f2_66 = true := concatenate 0 12 12 c2_66_0 c2_66_1
private theorem c2_66_m_36 : rangeCheck 0 36 f2_66 = true := concatenate 0 24 12 c2_66_m_24 c2_66_2
private theorem c2_66_m_48 : rangeCheck 0 48 f2_66 = true := concatenate 0 36 12 c2_66_m_36 c2_66_3
private theorem c2_66_m_60 : rangeCheck 0 60 f2_66 = true := concatenate 0 48 12 c2_66_m_48 c2_66_4
private theorem c2_66_m_67 : rangeCheck 0 67 f2_66 = true := concatenate 0 60 7 c2_66_m_60 c2_66_5
private theorem h2_66 : StepInput 66 p s1_66 d2_66 t2_66 s2_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_66_m_67 (by omega) (by omega)
private def d3_66 : Vec := f5Fixture 11 66 3
private def t3_66 : Vec := f5Fixture 12 66 3
private def s3_66 : Vec := f5Fixture 10 66 3
private def f3_66 : Nat → Bool := streamI 66 p s2_66 d3_66 t3_66 s3_66 colsGL
private theorem c3_66_0 : rangeCheck 0 12 f3_66 = true := by decide +kernel
private theorem c3_66_1 : rangeCheck 12 12 f3_66 = true := by decide +kernel
private theorem c3_66_2 : rangeCheck 24 12 f3_66 = true := by decide +kernel
private theorem c3_66_3 : rangeCheck 36 12 f3_66 = true := by decide +kernel
private theorem c3_66_4 : rangeCheck 48 12 f3_66 = true := by decide +kernel
private theorem c3_66_5 : rangeCheck 60 7 f3_66 = true := by decide +kernel
private theorem c3_66_m_24 : rangeCheck 0 24 f3_66 = true := concatenate 0 12 12 c3_66_0 c3_66_1
private theorem c3_66_m_36 : rangeCheck 0 36 f3_66 = true := concatenate 0 24 12 c3_66_m_24 c3_66_2
private theorem c3_66_m_48 : rangeCheck 0 48 f3_66 = true := concatenate 0 36 12 c3_66_m_36 c3_66_3
private theorem c3_66_m_60 : rangeCheck 0 60 f3_66 = true := concatenate 0 48 12 c3_66_m_48 c3_66_4
private theorem c3_66_m_67 : rangeCheck 0 67 f3_66 = true := concatenate 0 60 7 c3_66_m_60 c3_66_5
private theorem h3_66 : StepInput 66 p s2_66 d3_66 t3_66 s3_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_66_m_67 (by omega) (by omega)
private def d4_66 : Vec := f5Fixture 11 66 4
private def t4_66 : Vec := f5Fixture 12 66 4
private def s4_66 : Vec := f5Fixture 10 66 4
private def f4_66 : Nat → Bool := streamI 66 p s3_66 d4_66 t4_66 s4_66 colsGL
private theorem c4_66_0 : rangeCheck 0 12 f4_66 = true := by decide +kernel
private theorem c4_66_1 : rangeCheck 12 12 f4_66 = true := by decide +kernel
private theorem c4_66_2 : rangeCheck 24 12 f4_66 = true := by decide +kernel
private theorem c4_66_3 : rangeCheck 36 12 f4_66 = true := by decide +kernel
private theorem c4_66_4 : rangeCheck 48 12 f4_66 = true := by decide +kernel
private theorem c4_66_5 : rangeCheck 60 7 f4_66 = true := by decide +kernel
private theorem c4_66_m_24 : rangeCheck 0 24 f4_66 = true := concatenate 0 12 12 c4_66_0 c4_66_1
private theorem c4_66_m_36 : rangeCheck 0 36 f4_66 = true := concatenate 0 24 12 c4_66_m_24 c4_66_2
private theorem c4_66_m_48 : rangeCheck 0 48 f4_66 = true := concatenate 0 36 12 c4_66_m_36 c4_66_3
private theorem c4_66_m_60 : rangeCheck 0 60 f4_66 = true := concatenate 0 48 12 c4_66_m_48 c4_66_4
private theorem c4_66_m_67 : rangeCheck 0 67 f4_66 = true := concatenate 0 60 7 c4_66_m_60 c4_66_5
private theorem h4_66 : StepInput 66 p s3_66 d4_66 t4_66 s4_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_66_m_67 (by omega) (by omega)
private def d5_66 : Vec := f5Fixture 11 66 5
private def t5_66 : Vec := f5Fixture 12 66 5
private def s5_66 : Vec := f5Fixture 10 66 5
private def f5_66 : Nat → Bool := streamI 66 p s4_66 d5_66 t5_66 s5_66 colsGL
private theorem c5_66_0 : rangeCheck 0 12 f5_66 = true := by decide +kernel
private theorem c5_66_1 : rangeCheck 12 12 f5_66 = true := by decide +kernel
private theorem c5_66_2 : rangeCheck 24 12 f5_66 = true := by decide +kernel
private theorem c5_66_3 : rangeCheck 36 12 f5_66 = true := by decide +kernel
private theorem c5_66_4 : rangeCheck 48 12 f5_66 = true := by decide +kernel
private theorem c5_66_5 : rangeCheck 60 7 f5_66 = true := by decide +kernel
private theorem c5_66_m_24 : rangeCheck 0 24 f5_66 = true := concatenate 0 12 12 c5_66_0 c5_66_1
private theorem c5_66_m_36 : rangeCheck 0 36 f5_66 = true := concatenate 0 24 12 c5_66_m_24 c5_66_2
private theorem c5_66_m_48 : rangeCheck 0 48 f5_66 = true := concatenate 0 36 12 c5_66_m_36 c5_66_3
private theorem c5_66_m_60 : rangeCheck 0 60 f5_66 = true := concatenate 0 48 12 c5_66_m_48 c5_66_4
private theorem c5_66_m_67 : rangeCheck 0 67 f5_66 = true := concatenate 0 60 7 c5_66_m_60 c5_66_5
private theorem h5_66 : StepInput 66 p s4_66 d5_66 t5_66 s5_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_66_m_67 (by omega) (by omega)
private def d6_66 : Vec := f5Fixture 11 66 6
private def t6_66 : Vec := f5Fixture 12 66 6
private def s6_66 : Vec := f5Fixture 10 66 6
private def f6_66 : Nat → Bool := streamI 66 p s5_66 d6_66 t6_66 s6_66 colsG
private theorem c6_66_0 : rangeCheck 0 12 f6_66 = true := by decide +kernel
private theorem c6_66_1 : rangeCheck 12 12 f6_66 = true := by decide +kernel
private theorem c6_66_2 : rangeCheck 24 12 f6_66 = true := by decide +kernel
private theorem c6_66_3 : rangeCheck 36 12 f6_66 = true := by decide +kernel
private theorem c6_66_4 : rangeCheck 48 12 f6_66 = true := by decide +kernel
private theorem c6_66_5 : rangeCheck 60 7 f6_66 = true := by decide +kernel
private theorem c6_66_m_24 : rangeCheck 0 24 f6_66 = true := concatenate 0 12 12 c6_66_0 c6_66_1
private theorem c6_66_m_36 : rangeCheck 0 36 f6_66 = true := concatenate 0 24 12 c6_66_m_24 c6_66_2
private theorem c6_66_m_48 : rangeCheck 0 48 f6_66 = true := concatenate 0 36 12 c6_66_m_36 c6_66_3
private theorem c6_66_m_60 : rangeCheck 0 60 f6_66 = true := concatenate 0 48 12 c6_66_m_48 c6_66_4
private theorem c6_66_m_67 : rangeCheck 0 67 f6_66 = true := concatenate 0 60 7 c6_66_m_60 c6_66_5
private theorem h6_66 : StepInput 66 p s5_66 d6_66 t6_66 s6_66 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_66_m_67 (by omega) (by omega)
private def d7_66 : Vec := f5Fixture 11 66 7
private def t7_66 : Vec := f5Fixture 12 66 7
private def s7_66 : Vec := f5Fixture 10 66 7
private def f7_66 : Nat → Bool := streamI 66 p s6_66 d7_66 t7_66 s7_66 colsGL
private theorem c7_66_0 : rangeCheck 0 12 f7_66 = true := by decide +kernel
private theorem c7_66_1 : rangeCheck 12 12 f7_66 = true := by decide +kernel
private theorem c7_66_2 : rangeCheck 24 12 f7_66 = true := by decide +kernel
private theorem c7_66_3 : rangeCheck 36 12 f7_66 = true := by decide +kernel
private theorem c7_66_4 : rangeCheck 48 12 f7_66 = true := by decide +kernel
private theorem c7_66_5 : rangeCheck 60 7 f7_66 = true := by decide +kernel
private theorem c7_66_m_24 : rangeCheck 0 24 f7_66 = true := concatenate 0 12 12 c7_66_0 c7_66_1
private theorem c7_66_m_36 : rangeCheck 0 36 f7_66 = true := concatenate 0 24 12 c7_66_m_24 c7_66_2
private theorem c7_66_m_48 : rangeCheck 0 48 f7_66 = true := concatenate 0 36 12 c7_66_m_36 c7_66_3
private theorem c7_66_m_60 : rangeCheck 0 60 f7_66 = true := concatenate 0 48 12 c7_66_m_48 c7_66_4
private theorem c7_66_m_67 : rangeCheck 0 67 f7_66 = true := concatenate 0 60 7 c7_66_m_60 c7_66_5
private theorem h7_66 : StepInput 66 p s6_66 d7_66 t7_66 s7_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_66_m_67 (by omega) (by omega)
private def d8_66 : Vec := f5Fixture 11 66 8
private def t8_66 : Vec := f5Fixture 12 66 8
private def s8_66 : Vec := f5Fixture 10 66 8
private def f8_66 : Nat → Bool := streamI 66 p s7_66 d8_66 t8_66 s8_66 colsGL
private theorem c8_66_0 : rangeCheck 0 12 f8_66 = true := by decide +kernel
private theorem c8_66_1 : rangeCheck 12 12 f8_66 = true := by decide +kernel
private theorem c8_66_2 : rangeCheck 24 12 f8_66 = true := by decide +kernel
private theorem c8_66_3 : rangeCheck 36 12 f8_66 = true := by decide +kernel
private theorem c8_66_4 : rangeCheck 48 12 f8_66 = true := by decide +kernel
private theorem c8_66_5 : rangeCheck 60 7 f8_66 = true := by decide +kernel
private theorem c8_66_m_24 : rangeCheck 0 24 f8_66 = true := concatenate 0 12 12 c8_66_0 c8_66_1
private theorem c8_66_m_36 : rangeCheck 0 36 f8_66 = true := concatenate 0 24 12 c8_66_m_24 c8_66_2
private theorem c8_66_m_48 : rangeCheck 0 48 f8_66 = true := concatenate 0 36 12 c8_66_m_36 c8_66_3
private theorem c8_66_m_60 : rangeCheck 0 60 f8_66 = true := concatenate 0 48 12 c8_66_m_48 c8_66_4
private theorem c8_66_m_67 : rangeCheck 0 67 f8_66 = true := concatenate 0 60 7 c8_66_m_60 c8_66_5
private theorem h8_66 : StepInput 66 p s7_66 d8_66 t8_66 s8_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_66_m_67 (by omega) (by omega)
private def d9_66 : Vec := f5Fixture 11 66 9
private def t9_66 : Vec := f5Fixture 12 66 9
private def s9_66 : Vec := f5Fixture 10 66 9
private def f9_66 : Nat → Bool := streamI 66 p s8_66 d9_66 t9_66 s9_66 colsGL
private theorem c9_66_0 : rangeCheck 0 12 f9_66 = true := by decide +kernel
private theorem c9_66_1 : rangeCheck 12 12 f9_66 = true := by decide +kernel
private theorem c9_66_2 : rangeCheck 24 12 f9_66 = true := by decide +kernel
private theorem c9_66_3 : rangeCheck 36 12 f9_66 = true := by decide +kernel
private theorem c9_66_4 : rangeCheck 48 12 f9_66 = true := by decide +kernel
private theorem c9_66_5 : rangeCheck 60 7 f9_66 = true := by decide +kernel
private theorem c9_66_m_24 : rangeCheck 0 24 f9_66 = true := concatenate 0 12 12 c9_66_0 c9_66_1
private theorem c9_66_m_36 : rangeCheck 0 36 f9_66 = true := concatenate 0 24 12 c9_66_m_24 c9_66_2
private theorem c9_66_m_48 : rangeCheck 0 48 f9_66 = true := concatenate 0 36 12 c9_66_m_36 c9_66_3
private theorem c9_66_m_60 : rangeCheck 0 60 f9_66 = true := concatenate 0 48 12 c9_66_m_48 c9_66_4
private theorem c9_66_m_67 : rangeCheck 0 67 f9_66 = true := concatenate 0 60 7 c9_66_m_60 c9_66_5
private theorem h9_66 : StepInput 66 p s8_66 d9_66 t9_66 s9_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_66_m_67 (by omega) (by omega)
private def d10_66 : Vec := f5Fixture 11 66 10
private def t10_66 : Vec := f5Fixture 12 66 10
private def s10_66 : Vec := f5Fixture 10 66 10
private def f10_66 : Nat → Bool := streamI 66 p s9_66 d10_66 t10_66 s10_66 colsGL
private theorem c10_66_0 : rangeCheck 0 12 f10_66 = true := by decide +kernel
private theorem c10_66_1 : rangeCheck 12 12 f10_66 = true := by decide +kernel
private theorem c10_66_2 : rangeCheck 24 12 f10_66 = true := by decide +kernel
private theorem c10_66_3 : rangeCheck 36 12 f10_66 = true := by decide +kernel
private theorem c10_66_4 : rangeCheck 48 12 f10_66 = true := by decide +kernel
private theorem c10_66_5 : rangeCheck 60 7 f10_66 = true := by decide +kernel
private theorem c10_66_m_24 : rangeCheck 0 24 f10_66 = true := concatenate 0 12 12 c10_66_0 c10_66_1
private theorem c10_66_m_36 : rangeCheck 0 36 f10_66 = true := concatenate 0 24 12 c10_66_m_24 c10_66_2
private theorem c10_66_m_48 : rangeCheck 0 48 f10_66 = true := concatenate 0 36 12 c10_66_m_36 c10_66_3
private theorem c10_66_m_60 : rangeCheck 0 60 f10_66 = true := concatenate 0 48 12 c10_66_m_48 c10_66_4
private theorem c10_66_m_67 : rangeCheck 0 67 f10_66 = true := concatenate 0 60 7 c10_66_m_60 c10_66_5
private theorem h10_66 : StepInput 66 p s9_66 d10_66 t10_66 s10_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_66_m_67 (by omega) (by omega)
private def d11_66 : Vec := f5Fixture 11 66 11
private def t11_66 : Vec := f5Fixture 12 66 11
private def s11_66 : Vec := f5Fixture 10 66 11
private def f11_66 : Nat → Bool := streamI 66 p s10_66 d11_66 t11_66 s11_66 cols0
private theorem c11_66_0 : rangeCheck 0 12 f11_66 = true := by decide +kernel
private theorem c11_66_1 : rangeCheck 12 12 f11_66 = true := by decide +kernel
private theorem c11_66_2 : rangeCheck 24 12 f11_66 = true := by decide +kernel
private theorem c11_66_3 : rangeCheck 36 12 f11_66 = true := by decide +kernel
private theorem c11_66_4 : rangeCheck 48 12 f11_66 = true := by decide +kernel
private theorem c11_66_5 : rangeCheck 60 7 f11_66 = true := by decide +kernel
private theorem c11_66_m_24 : rangeCheck 0 24 f11_66 = true := concatenate 0 12 12 c11_66_0 c11_66_1
private theorem c11_66_m_36 : rangeCheck 0 36 f11_66 = true := concatenate 0 24 12 c11_66_m_24 c11_66_2
private theorem c11_66_m_48 : rangeCheck 0 48 f11_66 = true := concatenate 0 36 12 c11_66_m_36 c11_66_3
private theorem c11_66_m_60 : rangeCheck 0 60 f11_66 = true := concatenate 0 48 12 c11_66_m_48 c11_66_4
private theorem c11_66_m_67 : rangeCheck 0 67 f11_66 = true := concatenate 0 60 7 c11_66_m_60 c11_66_5
private theorem h11_66 : StepInput 66 p s10_66 d11_66 t11_66 s11_66 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_66_m_67 (by omega) (by omega)
private def sums_66 : Vec := f5Fixture 13 66 0
private theorem rr_66_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_66 sums_66) = true := by decide +kernel
private theorem rr_66_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_66 sums_66) = true := by decide +kernel
private theorem rr_66_2 : rangeCheck 48 19 (fun z => rootRowOK z a s11_66 sums_66) = true := by decide +kernel
private theorem rr_66_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_66 sums_66) = true := concatenate 0 24 24 rr_66_0 rr_66_1
private theorem rr_66_m_67 : rangeCheck 0 67 (fun z => rootRowOK z a s11_66 sums_66) = true := concatenate 0 48 19 rr_66_m_48 rr_66_2
private theorem root_66 : rootRaw 66 p a s11_66 = 14150863554581710375291948328423956849892928 := by
  rw [root_rows 66 p a s11_66 sums_66 (fun z hz => checked_range rr_66_m_67 (by omega) (by omega))]; decide +kernel
private theorem rm_66_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_66.getD z 0)) = true := by decide +kernel
private theorem rm_66_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_66.getD z 0)) = true := by decide +kernel
private theorem rm_66_2 : rangeCheck 48 19 (fun z => rowMaxOK z (s5_66.getD z 0)) = true := by decide +kernel
private theorem rm_66_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_66.getD z 0)) = true := concatenate 0 24 24 rm_66_0 rm_66_1
private theorem rm_66_m_67 : rangeCheck 0 67 (fun z => rowMaxOK z (s5_66.getD z 0)) = true := concatenate 0 48 19 rm_66_m_48 rm_66_2
private theorem lo6val_66 : lower6Raw 66 p s5_66 = f5PredLo6 66 := by decide +kernel
private theorem state5_66 : f5State5 66 = matrix 66 s5_66 := by
  have ok := setup67.down (by decide : 66 ≤ 67)
  have hp : WeightsCorrect 66 (bins 16 66) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 66 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 66 s0_66 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_66_m_67 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 66 ≤ 113) _ _ p s0_66 d1_66 t1_66 s1_66 colsGL hp hkGL h1_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s1_66 d2_66 t2_66 s2_66 colsGL hp hkGL h2_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s2_66 d3_66 t3_66 s3_66 colsGL hp hkGL h3_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s3_66 d4_66 t4_66 s4_66 colsGL hp hkGL h4_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s4_66 d5_66 t5_66 s5_66 colsGL hp hkGL h5_66]
theorem lower6_66 (pick : Nat → Nat) (hpick : ∀ z ≤ 66, pick z ≤ z) :
    round (sum (66 + 1) fun z => read (bins 16 66) 66 z * read (f5State5 66) z (pick z)) ≤ f5PredLo6 66 := by
  have ok := setup67.down (by decide : 66 ≤ 67)
  rw [state5_66]
  exact (lower6_bound p s5_66 ok.weights (fun z hz => checked_range rm_66_m_67 (by omega) (by omega)) pick hpick).trans_eq lo6val_66
theorem replay_66 : f5Inside 66 = f5Predicted 66 := by
  have ok := setup67.down (by decide : 66 ≤ 67)
  have hp : WeightsCorrect 66 (bins 16 66) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 66 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 66 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 66 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_66]
  rw [mat_step (by decide : 66 ≤ 113) _ _ p s5_66 d6_66 t6_66 s6_66 colsG hp hkG h6_66]; simp only [iterate]
  rw [mat_step (by decide : 66 ≤ 113) _ _ p s6_66 d7_66 t7_66 s7_66 colsGL hp hkGL h7_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s7_66 d8_66 t8_66 s8_66 colsGL hp hkGL h8_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s8_66 d9_66 t9_66 s9_66 colsGL hp hkGL h9_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s9_66 d10_66 t10_66 s10_66 colsGL hp hkGL h10_66,
      mat_step (by decide : 66 ≤ 113) _ _ p s10_66 d11_66 t11_66 s11_66 cols0 hp hk0 h11_66]
  exact ((root_correct p a s11_66 ok.weights ok.initial).trans root_66).trans (by decide +kernel)
private def u0_66 : Vec := f5Fixture 14 66 0
private theorem ust_66_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_66.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_66_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_66.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_66_2 : rangeCheck 48 19 (fun z => fastStartOK z (u0_66.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_66_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_66.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_66_0 ust_66_1
private theorem ust_66_m_67 : rangeCheck 0 67 (fun z => fastStartOK z (u0_66.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 19 ust_66_m_48 ust_66_2
private def ud1_66 : Vec := f5Fixture 15 66 1
private def ut1_66 : Vec := f5Fixture 16 66 1
private def u1_66 : Vec := f5Fixture 14 66 1
private def uf1_66 : Nat → Bool := streamI 66 p u0_66 ud1_66 ut1_66 u1_66 colsGL
private theorem uc1_66_0 : rangeCheck 0 12 uf1_66 = true := by decide +kernel
private theorem uc1_66_1 : rangeCheck 12 12 uf1_66 = true := by decide +kernel
private theorem uc1_66_2 : rangeCheck 24 12 uf1_66 = true := by decide +kernel
private theorem uc1_66_3 : rangeCheck 36 12 uf1_66 = true := by decide +kernel
private theorem uc1_66_4 : rangeCheck 48 12 uf1_66 = true := by decide +kernel
private theorem uc1_66_5 : rangeCheck 60 7 uf1_66 = true := by decide +kernel
private theorem uc1_66_m_24 : rangeCheck 0 24 uf1_66 = true := concatenate 0 12 12 uc1_66_0 uc1_66_1
private theorem uc1_66_m_36 : rangeCheck 0 36 uf1_66 = true := concatenate 0 24 12 uc1_66_m_24 uc1_66_2
private theorem uc1_66_m_48 : rangeCheck 0 48 uf1_66 = true := concatenate 0 36 12 uc1_66_m_36 uc1_66_3
private theorem uc1_66_m_60 : rangeCheck 0 60 uf1_66 = true := concatenate 0 48 12 uc1_66_m_48 uc1_66_4
private theorem uc1_66_m_67 : rangeCheck 0 67 uf1_66 = true := concatenate 0 60 7 uc1_66_m_60 uc1_66_5
private theorem uh1_66 : StepInput 66 p u0_66 ud1_66 ut1_66 u1_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_66_m_67 (by omega) (by omega)
private def ud2_66 : Vec := f5Fixture 15 66 2
private def ut2_66 : Vec := f5Fixture 16 66 2
private def u2_66 : Vec := f5Fixture 14 66 2
private def uf2_66 : Nat → Bool := streamI 66 p u1_66 ud2_66 ut2_66 u2_66 colsGL
private theorem uc2_66_0 : rangeCheck 0 12 uf2_66 = true := by decide +kernel
private theorem uc2_66_1 : rangeCheck 12 12 uf2_66 = true := by decide +kernel
private theorem uc2_66_2 : rangeCheck 24 12 uf2_66 = true := by decide +kernel
private theorem uc2_66_3 : rangeCheck 36 12 uf2_66 = true := by decide +kernel
private theorem uc2_66_4 : rangeCheck 48 12 uf2_66 = true := by decide +kernel
private theorem uc2_66_5 : rangeCheck 60 7 uf2_66 = true := by decide +kernel
private theorem uc2_66_m_24 : rangeCheck 0 24 uf2_66 = true := concatenate 0 12 12 uc2_66_0 uc2_66_1
private theorem uc2_66_m_36 : rangeCheck 0 36 uf2_66 = true := concatenate 0 24 12 uc2_66_m_24 uc2_66_2
private theorem uc2_66_m_48 : rangeCheck 0 48 uf2_66 = true := concatenate 0 36 12 uc2_66_m_36 uc2_66_3
private theorem uc2_66_m_60 : rangeCheck 0 60 uf2_66 = true := concatenate 0 48 12 uc2_66_m_48 uc2_66_4
private theorem uc2_66_m_67 : rangeCheck 0 67 uf2_66 = true := concatenate 0 60 7 uc2_66_m_60 uc2_66_5
private theorem uh2_66 : StepInput 66 p u1_66 ud2_66 ut2_66 u2_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_66_m_67 (by omega) (by omega)
private def ud3_66 : Vec := f5Fixture 15 66 3
private def ut3_66 : Vec := f5Fixture 16 66 3
private def u3_66 : Vec := f5Fixture 14 66 3
private def uf3_66 : Nat → Bool := streamI 66 p u2_66 ud3_66 ut3_66 u3_66 colsGL
private theorem uc3_66_0 : rangeCheck 0 12 uf3_66 = true := by decide +kernel
private theorem uc3_66_1 : rangeCheck 12 12 uf3_66 = true := by decide +kernel
private theorem uc3_66_2 : rangeCheck 24 12 uf3_66 = true := by decide +kernel
private theorem uc3_66_3 : rangeCheck 36 12 uf3_66 = true := by decide +kernel
private theorem uc3_66_4 : rangeCheck 48 12 uf3_66 = true := by decide +kernel
private theorem uc3_66_5 : rangeCheck 60 7 uf3_66 = true := by decide +kernel
private theorem uc3_66_m_24 : rangeCheck 0 24 uf3_66 = true := concatenate 0 12 12 uc3_66_0 uc3_66_1
private theorem uc3_66_m_36 : rangeCheck 0 36 uf3_66 = true := concatenate 0 24 12 uc3_66_m_24 uc3_66_2
private theorem uc3_66_m_48 : rangeCheck 0 48 uf3_66 = true := concatenate 0 36 12 uc3_66_m_36 uc3_66_3
private theorem uc3_66_m_60 : rangeCheck 0 60 uf3_66 = true := concatenate 0 48 12 uc3_66_m_48 uc3_66_4
private theorem uc3_66_m_67 : rangeCheck 0 67 uf3_66 = true := concatenate 0 60 7 uc3_66_m_60 uc3_66_5
private theorem uh3_66 : StepInput 66 p u2_66 ud3_66 ut3_66 u3_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_66_m_67 (by omega) (by omega)
private def ud4_66 : Vec := f5Fixture 15 66 4
private def ut4_66 : Vec := f5Fixture 16 66 4
private def u4_66 : Vec := f5Fixture 14 66 4
private def uf4_66 : Nat → Bool := streamI 66 p u3_66 ud4_66 ut4_66 u4_66 colsGL
private theorem uc4_66_0 : rangeCheck 0 12 uf4_66 = true := by decide +kernel
private theorem uc4_66_1 : rangeCheck 12 12 uf4_66 = true := by decide +kernel
private theorem uc4_66_2 : rangeCheck 24 12 uf4_66 = true := by decide +kernel
private theorem uc4_66_3 : rangeCheck 36 12 uf4_66 = true := by decide +kernel
private theorem uc4_66_4 : rangeCheck 48 12 uf4_66 = true := by decide +kernel
private theorem uc4_66_5 : rangeCheck 60 7 uf4_66 = true := by decide +kernel
private theorem uc4_66_m_24 : rangeCheck 0 24 uf4_66 = true := concatenate 0 12 12 uc4_66_0 uc4_66_1
private theorem uc4_66_m_36 : rangeCheck 0 36 uf4_66 = true := concatenate 0 24 12 uc4_66_m_24 uc4_66_2
private theorem uc4_66_m_48 : rangeCheck 0 48 uf4_66 = true := concatenate 0 36 12 uc4_66_m_36 uc4_66_3
private theorem uc4_66_m_60 : rangeCheck 0 60 uf4_66 = true := concatenate 0 48 12 uc4_66_m_48 uc4_66_4
private theorem uc4_66_m_67 : rangeCheck 0 67 uf4_66 = true := concatenate 0 60 7 uc4_66_m_60 uc4_66_5
private theorem uh4_66 : StepInput 66 p u3_66 ud4_66 ut4_66 u4_66 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_66_m_67 (by omega) (by omega)
private def ud5_66 : Vec := f5Fixture 15 66 5
private def ut5_66 : Vec := f5Fixture 16 66 5
private def u5_66 : Vec := f5Fixture 14 66 5
private def uf5_66 : Nat → Bool := streamI 66 p u4_66 ud5_66 ut5_66 u5_66 cols0
private theorem uc5_66_0 : rangeCheck 0 12 uf5_66 = true := by decide +kernel
private theorem uc5_66_1 : rangeCheck 12 12 uf5_66 = true := by decide +kernel
private theorem uc5_66_2 : rangeCheck 24 12 uf5_66 = true := by decide +kernel
private theorem uc5_66_3 : rangeCheck 36 12 uf5_66 = true := by decide +kernel
private theorem uc5_66_4 : rangeCheck 48 12 uf5_66 = true := by decide +kernel
private theorem uc5_66_5 : rangeCheck 60 7 uf5_66 = true := by decide +kernel
private theorem uc5_66_m_24 : rangeCheck 0 24 uf5_66 = true := concatenate 0 12 12 uc5_66_0 uc5_66_1
private theorem uc5_66_m_36 : rangeCheck 0 36 uf5_66 = true := concatenate 0 24 12 uc5_66_m_24 uc5_66_2
private theorem uc5_66_m_48 : rangeCheck 0 48 uf5_66 = true := concatenate 0 36 12 uc5_66_m_36 uc5_66_3
private theorem uc5_66_m_60 : rangeCheck 0 60 uf5_66 = true := concatenate 0 48 12 uc5_66_m_48 uc5_66_4
private theorem uc5_66_m_67 : rangeCheck 0 67 uf5_66 = true := concatenate 0 60 7 uc5_66_m_60 uc5_66_5
private theorem uh5_66 : StepInput 66 p u4_66 ud5_66 ut5_66 u5_66 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_66_m_67 (by omega) (by omega)
private def usums_66 : Vec := f5Fixture 17 66 0
private theorem urr_66_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_66 usums_66) = true := by decide +kernel
private theorem urr_66_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_66 usums_66) = true := by decide +kernel
private theorem urr_66_2 : rangeCheck 48 19 (fun z => rootRowOK z a u5_66 usums_66) = true := by decide +kernel
private theorem urr_66_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_66 usums_66) = true := concatenate 0 24 24 urr_66_0 urr_66_1
private theorem urr_66_m_67 : rangeCheck 0 67 (fun z => rootRowOK z a u5_66 usums_66) = true := concatenate 0 48 19 urr_66_m_48 urr_66_2
private theorem uroot_66 : rootRaw 66 p a u5_66 = 18033053619065894283119006742053280836571040468610772849 := by
  rw [root_rows 66 p a u5_66 usums_66 (fun z hz => checked_range urr_66_m_67 (by omega) (by omega))]; decide +kernel
theorem upper6_66 : f5InUpper6 66 = f5PredUp6 66 := by
  have ok := setup67.down (by decide : 66 ≤ 67)
  have hp : WeightsCorrect 66 (bins 16 66) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 66 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 66 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 66 u0_66 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_66_m_67 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 66 ≤ 113) _ _ p u0_66 ud1_66 ut1_66 u1_66 colsGL hp hkGL uh1_66,
      mat_step (by decide : 66 ≤ 113) _ _ p u1_66 ud2_66 ut2_66 u2_66 colsGL hp hkGL uh2_66,
      mat_step (by decide : 66 ≤ 113) _ _ p u2_66 ud3_66 ut3_66 u3_66 colsGL hp hkGL uh3_66,
      mat_step (by decide : 66 ≤ 113) _ _ p u3_66 ud4_66 ut4_66 u4_66 colsGL hp hkGL uh4_66,
      mat_step (by decide : 66 ≤ 113) _ _ p u4_66 ud5_66 ut5_66 u5_66 cols0 hp hk0 uh5_66]
  exact ((root_correct p a u5_66 ok.weights ok.initial).trans uroot_66).trans (by decide +kernel)
end Q66

end ShrincsGolfCandidate.F5_2871.OccReplay10
