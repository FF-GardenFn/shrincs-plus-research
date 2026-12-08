import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay8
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

section Q61
private def s0_61 : Vec := f5Fixture 10 61 0
private theorem st_61_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_61.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_61_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_61.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_61_2 : rangeCheck 48 14 (fun z => fastStartOK z (s0_61.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_61_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_61.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_61_0 st_61_1
private theorem st_61_m_62 : rangeCheck 0 62 (fun z => fastStartOK z (s0_61.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 14 st_61_m_48 st_61_2
private def d1_61 : Vec := f5Fixture 11 61 1
private def t1_61 : Vec := f5Fixture 12 61 1
private def s1_61 : Vec := f5Fixture 10 61 1
private def f1_61 : Nat → Bool := streamI 61 p s0_61 d1_61 t1_61 s1_61 colsGL
private theorem c1_61_0 : rangeCheck 0 12 f1_61 = true := by decide +kernel
private theorem c1_61_1 : rangeCheck 12 12 f1_61 = true := by decide +kernel
private theorem c1_61_2 : rangeCheck 24 12 f1_61 = true := by decide +kernel
private theorem c1_61_3 : rangeCheck 36 12 f1_61 = true := by decide +kernel
private theorem c1_61_4 : rangeCheck 48 12 f1_61 = true := by decide +kernel
private theorem c1_61_5 : rangeCheck 60 2 f1_61 = true := by decide +kernel
private theorem c1_61_m_24 : rangeCheck 0 24 f1_61 = true := concatenate 0 12 12 c1_61_0 c1_61_1
private theorem c1_61_m_36 : rangeCheck 0 36 f1_61 = true := concatenate 0 24 12 c1_61_m_24 c1_61_2
private theorem c1_61_m_48 : rangeCheck 0 48 f1_61 = true := concatenate 0 36 12 c1_61_m_36 c1_61_3
private theorem c1_61_m_60 : rangeCheck 0 60 f1_61 = true := concatenate 0 48 12 c1_61_m_48 c1_61_4
private theorem c1_61_m_62 : rangeCheck 0 62 f1_61 = true := concatenate 0 60 2 c1_61_m_60 c1_61_5
private theorem h1_61 : StepInput 61 p s0_61 d1_61 t1_61 s1_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_61_m_62 (by omega) (by omega)
private def d2_61 : Vec := f5Fixture 11 61 2
private def t2_61 : Vec := f5Fixture 12 61 2
private def s2_61 : Vec := f5Fixture 10 61 2
private def f2_61 : Nat → Bool := streamI 61 p s1_61 d2_61 t2_61 s2_61 colsGL
private theorem c2_61_0 : rangeCheck 0 12 f2_61 = true := by decide +kernel
private theorem c2_61_1 : rangeCheck 12 12 f2_61 = true := by decide +kernel
private theorem c2_61_2 : rangeCheck 24 12 f2_61 = true := by decide +kernel
private theorem c2_61_3 : rangeCheck 36 12 f2_61 = true := by decide +kernel
private theorem c2_61_4 : rangeCheck 48 12 f2_61 = true := by decide +kernel
private theorem c2_61_5 : rangeCheck 60 2 f2_61 = true := by decide +kernel
private theorem c2_61_m_24 : rangeCheck 0 24 f2_61 = true := concatenate 0 12 12 c2_61_0 c2_61_1
private theorem c2_61_m_36 : rangeCheck 0 36 f2_61 = true := concatenate 0 24 12 c2_61_m_24 c2_61_2
private theorem c2_61_m_48 : rangeCheck 0 48 f2_61 = true := concatenate 0 36 12 c2_61_m_36 c2_61_3
private theorem c2_61_m_60 : rangeCheck 0 60 f2_61 = true := concatenate 0 48 12 c2_61_m_48 c2_61_4
private theorem c2_61_m_62 : rangeCheck 0 62 f2_61 = true := concatenate 0 60 2 c2_61_m_60 c2_61_5
private theorem h2_61 : StepInput 61 p s1_61 d2_61 t2_61 s2_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_61_m_62 (by omega) (by omega)
private def d3_61 : Vec := f5Fixture 11 61 3
private def t3_61 : Vec := f5Fixture 12 61 3
private def s3_61 : Vec := f5Fixture 10 61 3
private def f3_61 : Nat → Bool := streamI 61 p s2_61 d3_61 t3_61 s3_61 colsGL
private theorem c3_61_0 : rangeCheck 0 12 f3_61 = true := by decide +kernel
private theorem c3_61_1 : rangeCheck 12 12 f3_61 = true := by decide +kernel
private theorem c3_61_2 : rangeCheck 24 12 f3_61 = true := by decide +kernel
private theorem c3_61_3 : rangeCheck 36 12 f3_61 = true := by decide +kernel
private theorem c3_61_4 : rangeCheck 48 12 f3_61 = true := by decide +kernel
private theorem c3_61_5 : rangeCheck 60 2 f3_61 = true := by decide +kernel
private theorem c3_61_m_24 : rangeCheck 0 24 f3_61 = true := concatenate 0 12 12 c3_61_0 c3_61_1
private theorem c3_61_m_36 : rangeCheck 0 36 f3_61 = true := concatenate 0 24 12 c3_61_m_24 c3_61_2
private theorem c3_61_m_48 : rangeCheck 0 48 f3_61 = true := concatenate 0 36 12 c3_61_m_36 c3_61_3
private theorem c3_61_m_60 : rangeCheck 0 60 f3_61 = true := concatenate 0 48 12 c3_61_m_48 c3_61_4
private theorem c3_61_m_62 : rangeCheck 0 62 f3_61 = true := concatenate 0 60 2 c3_61_m_60 c3_61_5
private theorem h3_61 : StepInput 61 p s2_61 d3_61 t3_61 s3_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_61_m_62 (by omega) (by omega)
private def d4_61 : Vec := f5Fixture 11 61 4
private def t4_61 : Vec := f5Fixture 12 61 4
private def s4_61 : Vec := f5Fixture 10 61 4
private def f4_61 : Nat → Bool := streamI 61 p s3_61 d4_61 t4_61 s4_61 colsGL
private theorem c4_61_0 : rangeCheck 0 12 f4_61 = true := by decide +kernel
private theorem c4_61_1 : rangeCheck 12 12 f4_61 = true := by decide +kernel
private theorem c4_61_2 : rangeCheck 24 12 f4_61 = true := by decide +kernel
private theorem c4_61_3 : rangeCheck 36 12 f4_61 = true := by decide +kernel
private theorem c4_61_4 : rangeCheck 48 12 f4_61 = true := by decide +kernel
private theorem c4_61_5 : rangeCheck 60 2 f4_61 = true := by decide +kernel
private theorem c4_61_m_24 : rangeCheck 0 24 f4_61 = true := concatenate 0 12 12 c4_61_0 c4_61_1
private theorem c4_61_m_36 : rangeCheck 0 36 f4_61 = true := concatenate 0 24 12 c4_61_m_24 c4_61_2
private theorem c4_61_m_48 : rangeCheck 0 48 f4_61 = true := concatenate 0 36 12 c4_61_m_36 c4_61_3
private theorem c4_61_m_60 : rangeCheck 0 60 f4_61 = true := concatenate 0 48 12 c4_61_m_48 c4_61_4
private theorem c4_61_m_62 : rangeCheck 0 62 f4_61 = true := concatenate 0 60 2 c4_61_m_60 c4_61_5
private theorem h4_61 : StepInput 61 p s3_61 d4_61 t4_61 s4_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_61_m_62 (by omega) (by omega)
private def d5_61 : Vec := f5Fixture 11 61 5
private def t5_61 : Vec := f5Fixture 12 61 5
private def s5_61 : Vec := f5Fixture 10 61 5
private def f5_61 : Nat → Bool := streamI 61 p s4_61 d5_61 t5_61 s5_61 colsGL
private theorem c5_61_0 : rangeCheck 0 12 f5_61 = true := by decide +kernel
private theorem c5_61_1 : rangeCheck 12 12 f5_61 = true := by decide +kernel
private theorem c5_61_2 : rangeCheck 24 12 f5_61 = true := by decide +kernel
private theorem c5_61_3 : rangeCheck 36 12 f5_61 = true := by decide +kernel
private theorem c5_61_4 : rangeCheck 48 12 f5_61 = true := by decide +kernel
private theorem c5_61_5 : rangeCheck 60 2 f5_61 = true := by decide +kernel
private theorem c5_61_m_24 : rangeCheck 0 24 f5_61 = true := concatenate 0 12 12 c5_61_0 c5_61_1
private theorem c5_61_m_36 : rangeCheck 0 36 f5_61 = true := concatenate 0 24 12 c5_61_m_24 c5_61_2
private theorem c5_61_m_48 : rangeCheck 0 48 f5_61 = true := concatenate 0 36 12 c5_61_m_36 c5_61_3
private theorem c5_61_m_60 : rangeCheck 0 60 f5_61 = true := concatenate 0 48 12 c5_61_m_48 c5_61_4
private theorem c5_61_m_62 : rangeCheck 0 62 f5_61 = true := concatenate 0 60 2 c5_61_m_60 c5_61_5
private theorem h5_61 : StepInput 61 p s4_61 d5_61 t5_61 s5_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_61_m_62 (by omega) (by omega)
private def d6_61 : Vec := f5Fixture 11 61 6
private def t6_61 : Vec := f5Fixture 12 61 6
private def s6_61 : Vec := f5Fixture 10 61 6
private def f6_61 : Nat → Bool := streamI 61 p s5_61 d6_61 t6_61 s6_61 colsG
private theorem c6_61_0 : rangeCheck 0 12 f6_61 = true := by decide +kernel
private theorem c6_61_1 : rangeCheck 12 12 f6_61 = true := by decide +kernel
private theorem c6_61_2 : rangeCheck 24 12 f6_61 = true := by decide +kernel
private theorem c6_61_3 : rangeCheck 36 12 f6_61 = true := by decide +kernel
private theorem c6_61_4 : rangeCheck 48 12 f6_61 = true := by decide +kernel
private theorem c6_61_5 : rangeCheck 60 2 f6_61 = true := by decide +kernel
private theorem c6_61_m_24 : rangeCheck 0 24 f6_61 = true := concatenate 0 12 12 c6_61_0 c6_61_1
private theorem c6_61_m_36 : rangeCheck 0 36 f6_61 = true := concatenate 0 24 12 c6_61_m_24 c6_61_2
private theorem c6_61_m_48 : rangeCheck 0 48 f6_61 = true := concatenate 0 36 12 c6_61_m_36 c6_61_3
private theorem c6_61_m_60 : rangeCheck 0 60 f6_61 = true := concatenate 0 48 12 c6_61_m_48 c6_61_4
private theorem c6_61_m_62 : rangeCheck 0 62 f6_61 = true := concatenate 0 60 2 c6_61_m_60 c6_61_5
private theorem h6_61 : StepInput 61 p s5_61 d6_61 t6_61 s6_61 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_61_m_62 (by omega) (by omega)
private def d7_61 : Vec := f5Fixture 11 61 7
private def t7_61 : Vec := f5Fixture 12 61 7
private def s7_61 : Vec := f5Fixture 10 61 7
private def f7_61 : Nat → Bool := streamI 61 p s6_61 d7_61 t7_61 s7_61 colsGL
private theorem c7_61_0 : rangeCheck 0 12 f7_61 = true := by decide +kernel
private theorem c7_61_1 : rangeCheck 12 12 f7_61 = true := by decide +kernel
private theorem c7_61_2 : rangeCheck 24 12 f7_61 = true := by decide +kernel
private theorem c7_61_3 : rangeCheck 36 12 f7_61 = true := by decide +kernel
private theorem c7_61_4 : rangeCheck 48 12 f7_61 = true := by decide +kernel
private theorem c7_61_5 : rangeCheck 60 2 f7_61 = true := by decide +kernel
private theorem c7_61_m_24 : rangeCheck 0 24 f7_61 = true := concatenate 0 12 12 c7_61_0 c7_61_1
private theorem c7_61_m_36 : rangeCheck 0 36 f7_61 = true := concatenate 0 24 12 c7_61_m_24 c7_61_2
private theorem c7_61_m_48 : rangeCheck 0 48 f7_61 = true := concatenate 0 36 12 c7_61_m_36 c7_61_3
private theorem c7_61_m_60 : rangeCheck 0 60 f7_61 = true := concatenate 0 48 12 c7_61_m_48 c7_61_4
private theorem c7_61_m_62 : rangeCheck 0 62 f7_61 = true := concatenate 0 60 2 c7_61_m_60 c7_61_5
private theorem h7_61 : StepInput 61 p s6_61 d7_61 t7_61 s7_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_61_m_62 (by omega) (by omega)
private def d8_61 : Vec := f5Fixture 11 61 8
private def t8_61 : Vec := f5Fixture 12 61 8
private def s8_61 : Vec := f5Fixture 10 61 8
private def f8_61 : Nat → Bool := streamI 61 p s7_61 d8_61 t8_61 s8_61 colsGL
private theorem c8_61_0 : rangeCheck 0 12 f8_61 = true := by decide +kernel
private theorem c8_61_1 : rangeCheck 12 12 f8_61 = true := by decide +kernel
private theorem c8_61_2 : rangeCheck 24 12 f8_61 = true := by decide +kernel
private theorem c8_61_3 : rangeCheck 36 12 f8_61 = true := by decide +kernel
private theorem c8_61_4 : rangeCheck 48 12 f8_61 = true := by decide +kernel
private theorem c8_61_5 : rangeCheck 60 2 f8_61 = true := by decide +kernel
private theorem c8_61_m_24 : rangeCheck 0 24 f8_61 = true := concatenate 0 12 12 c8_61_0 c8_61_1
private theorem c8_61_m_36 : rangeCheck 0 36 f8_61 = true := concatenate 0 24 12 c8_61_m_24 c8_61_2
private theorem c8_61_m_48 : rangeCheck 0 48 f8_61 = true := concatenate 0 36 12 c8_61_m_36 c8_61_3
private theorem c8_61_m_60 : rangeCheck 0 60 f8_61 = true := concatenate 0 48 12 c8_61_m_48 c8_61_4
private theorem c8_61_m_62 : rangeCheck 0 62 f8_61 = true := concatenate 0 60 2 c8_61_m_60 c8_61_5
private theorem h8_61 : StepInput 61 p s7_61 d8_61 t8_61 s8_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_61_m_62 (by omega) (by omega)
private def d9_61 : Vec := f5Fixture 11 61 9
private def t9_61 : Vec := f5Fixture 12 61 9
private def s9_61 : Vec := f5Fixture 10 61 9
private def f9_61 : Nat → Bool := streamI 61 p s8_61 d9_61 t9_61 s9_61 colsGL
private theorem c9_61_0 : rangeCheck 0 12 f9_61 = true := by decide +kernel
private theorem c9_61_1 : rangeCheck 12 12 f9_61 = true := by decide +kernel
private theorem c9_61_2 : rangeCheck 24 12 f9_61 = true := by decide +kernel
private theorem c9_61_3 : rangeCheck 36 12 f9_61 = true := by decide +kernel
private theorem c9_61_4 : rangeCheck 48 12 f9_61 = true := by decide +kernel
private theorem c9_61_5 : rangeCheck 60 2 f9_61 = true := by decide +kernel
private theorem c9_61_m_24 : rangeCheck 0 24 f9_61 = true := concatenate 0 12 12 c9_61_0 c9_61_1
private theorem c9_61_m_36 : rangeCheck 0 36 f9_61 = true := concatenate 0 24 12 c9_61_m_24 c9_61_2
private theorem c9_61_m_48 : rangeCheck 0 48 f9_61 = true := concatenate 0 36 12 c9_61_m_36 c9_61_3
private theorem c9_61_m_60 : rangeCheck 0 60 f9_61 = true := concatenate 0 48 12 c9_61_m_48 c9_61_4
private theorem c9_61_m_62 : rangeCheck 0 62 f9_61 = true := concatenate 0 60 2 c9_61_m_60 c9_61_5
private theorem h9_61 : StepInput 61 p s8_61 d9_61 t9_61 s9_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_61_m_62 (by omega) (by omega)
private def d10_61 : Vec := f5Fixture 11 61 10
private def t10_61 : Vec := f5Fixture 12 61 10
private def s10_61 : Vec := f5Fixture 10 61 10
private def f10_61 : Nat → Bool := streamI 61 p s9_61 d10_61 t10_61 s10_61 colsGL
private theorem c10_61_0 : rangeCheck 0 12 f10_61 = true := by decide +kernel
private theorem c10_61_1 : rangeCheck 12 12 f10_61 = true := by decide +kernel
private theorem c10_61_2 : rangeCheck 24 12 f10_61 = true := by decide +kernel
private theorem c10_61_3 : rangeCheck 36 12 f10_61 = true := by decide +kernel
private theorem c10_61_4 : rangeCheck 48 12 f10_61 = true := by decide +kernel
private theorem c10_61_5 : rangeCheck 60 2 f10_61 = true := by decide +kernel
private theorem c10_61_m_24 : rangeCheck 0 24 f10_61 = true := concatenate 0 12 12 c10_61_0 c10_61_1
private theorem c10_61_m_36 : rangeCheck 0 36 f10_61 = true := concatenate 0 24 12 c10_61_m_24 c10_61_2
private theorem c10_61_m_48 : rangeCheck 0 48 f10_61 = true := concatenate 0 36 12 c10_61_m_36 c10_61_3
private theorem c10_61_m_60 : rangeCheck 0 60 f10_61 = true := concatenate 0 48 12 c10_61_m_48 c10_61_4
private theorem c10_61_m_62 : rangeCheck 0 62 f10_61 = true := concatenate 0 60 2 c10_61_m_60 c10_61_5
private theorem h10_61 : StepInput 61 p s9_61 d10_61 t10_61 s10_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_61_m_62 (by omega) (by omega)
private def d11_61 : Vec := f5Fixture 11 61 11
private def t11_61 : Vec := f5Fixture 12 61 11
private def s11_61 : Vec := f5Fixture 10 61 11
private def f11_61 : Nat → Bool := streamI 61 p s10_61 d11_61 t11_61 s11_61 cols0
private theorem c11_61_0 : rangeCheck 0 12 f11_61 = true := by decide +kernel
private theorem c11_61_1 : rangeCheck 12 12 f11_61 = true := by decide +kernel
private theorem c11_61_2 : rangeCheck 24 12 f11_61 = true := by decide +kernel
private theorem c11_61_3 : rangeCheck 36 12 f11_61 = true := by decide +kernel
private theorem c11_61_4 : rangeCheck 48 12 f11_61 = true := by decide +kernel
private theorem c11_61_5 : rangeCheck 60 2 f11_61 = true := by decide +kernel
private theorem c11_61_m_24 : rangeCheck 0 24 f11_61 = true := concatenate 0 12 12 c11_61_0 c11_61_1
private theorem c11_61_m_36 : rangeCheck 0 36 f11_61 = true := concatenate 0 24 12 c11_61_m_24 c11_61_2
private theorem c11_61_m_48 : rangeCheck 0 48 f11_61 = true := concatenate 0 36 12 c11_61_m_36 c11_61_3
private theorem c11_61_m_60 : rangeCheck 0 60 f11_61 = true := concatenate 0 48 12 c11_61_m_48 c11_61_4
private theorem c11_61_m_62 : rangeCheck 0 62 f11_61 = true := concatenate 0 60 2 c11_61_m_60 c11_61_5
private theorem h11_61 : StepInput 61 p s10_61 d11_61 t11_61 s11_61 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_61_m_62 (by omega) (by omega)
private def sums_61 : Vec := f5Fixture 13 61 0
private theorem rr_61_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_61 sums_61) = true := by decide +kernel
private theorem rr_61_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_61 sums_61) = true := by decide +kernel
private theorem rr_61_2 : rangeCheck 48 14 (fun z => rootRowOK z a s11_61 sums_61) = true := by decide +kernel
private theorem rr_61_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_61 sums_61) = true := concatenate 0 24 24 rr_61_0 rr_61_1
private theorem rr_61_m_62 : rangeCheck 0 62 (fun z => rootRowOK z a s11_61 sums_61) = true := concatenate 0 48 14 rr_61_m_48 rr_61_2
private theorem root_61 : rootRaw 61 p a s11_61 = 3760892195059670178087134983671716388851836 := by
  rw [root_rows 61 p a s11_61 sums_61 (fun z hz => checked_range rr_61_m_62 (by omega) (by omega))]; decide +kernel
private theorem rm_61_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_61.getD z 0)) = true := by decide +kernel
private theorem rm_61_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_61.getD z 0)) = true := by decide +kernel
private theorem rm_61_2 : rangeCheck 48 14 (fun z => rowMaxOK z (s5_61.getD z 0)) = true := by decide +kernel
private theorem rm_61_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_61.getD z 0)) = true := concatenate 0 24 24 rm_61_0 rm_61_1
private theorem rm_61_m_62 : rangeCheck 0 62 (fun z => rowMaxOK z (s5_61.getD z 0)) = true := concatenate 0 48 14 rm_61_m_48 rm_61_2
private theorem lo6val_61 : lower6Raw 61 p s5_61 = f5PredLo6 61 := by decide +kernel
private theorem state5_61 : f5State5 61 = matrix 61 s5_61 := by
  have ok := setup67.down (by decide : 61 ≤ 67)
  have hp : WeightsCorrect 61 (bins 16 61) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 61 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 61 s0_61 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_61_m_62 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 61 ≤ 113) _ _ p s0_61 d1_61 t1_61 s1_61 colsGL hp hkGL h1_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s1_61 d2_61 t2_61 s2_61 colsGL hp hkGL h2_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s2_61 d3_61 t3_61 s3_61 colsGL hp hkGL h3_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s3_61 d4_61 t4_61 s4_61 colsGL hp hkGL h4_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s4_61 d5_61 t5_61 s5_61 colsGL hp hkGL h5_61]
theorem lower6_61 (pick : Nat → Nat) (hpick : ∀ z ≤ 61, pick z ≤ z) :
    round (sum (61 + 1) fun z => read (bins 16 61) 61 z * read (f5State5 61) z (pick z)) ≤ f5PredLo6 61 := by
  have ok := setup67.down (by decide : 61 ≤ 67)
  rw [state5_61]
  exact (lower6_bound p s5_61 ok.weights (fun z hz => checked_range rm_61_m_62 (by omega) (by omega)) pick hpick).trans_eq lo6val_61
theorem replay_61 : f5Inside 61 = f5Predicted 61 := by
  have ok := setup67.down (by decide : 61 ≤ 67)
  have hp : WeightsCorrect 61 (bins 16 61) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 61 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 61 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 61 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_61]
  rw [mat_step (by decide : 61 ≤ 113) _ _ p s5_61 d6_61 t6_61 s6_61 colsG hp hkG h6_61]; simp only [iterate]
  rw [mat_step (by decide : 61 ≤ 113) _ _ p s6_61 d7_61 t7_61 s7_61 colsGL hp hkGL h7_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s7_61 d8_61 t8_61 s8_61 colsGL hp hkGL h8_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s8_61 d9_61 t9_61 s9_61 colsGL hp hkGL h9_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s9_61 d10_61 t10_61 s10_61 colsGL hp hkGL h10_61,
      mat_step (by decide : 61 ≤ 113) _ _ p s10_61 d11_61 t11_61 s11_61 cols0 hp hk0 h11_61]
  exact ((root_correct p a s11_61 ok.weights ok.initial).trans root_61).trans (by decide +kernel)
private def u0_61 : Vec := f5Fixture 14 61 0
private theorem ust_61_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_61.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_61_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_61.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_61_2 : rangeCheck 48 14 (fun z => fastStartOK z (u0_61.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_61_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_61.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_61_0 ust_61_1
private theorem ust_61_m_62 : rangeCheck 0 62 (fun z => fastStartOK z (u0_61.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 14 ust_61_m_48 ust_61_2
private def ud1_61 : Vec := f5Fixture 15 61 1
private def ut1_61 : Vec := f5Fixture 16 61 1
private def u1_61 : Vec := f5Fixture 14 61 1
private def uf1_61 : Nat → Bool := streamI 61 p u0_61 ud1_61 ut1_61 u1_61 colsGL
private theorem uc1_61_0 : rangeCheck 0 12 uf1_61 = true := by decide +kernel
private theorem uc1_61_1 : rangeCheck 12 12 uf1_61 = true := by decide +kernel
private theorem uc1_61_2 : rangeCheck 24 12 uf1_61 = true := by decide +kernel
private theorem uc1_61_3 : rangeCheck 36 12 uf1_61 = true := by decide +kernel
private theorem uc1_61_4 : rangeCheck 48 12 uf1_61 = true := by decide +kernel
private theorem uc1_61_5 : rangeCheck 60 2 uf1_61 = true := by decide +kernel
private theorem uc1_61_m_24 : rangeCheck 0 24 uf1_61 = true := concatenate 0 12 12 uc1_61_0 uc1_61_1
private theorem uc1_61_m_36 : rangeCheck 0 36 uf1_61 = true := concatenate 0 24 12 uc1_61_m_24 uc1_61_2
private theorem uc1_61_m_48 : rangeCheck 0 48 uf1_61 = true := concatenate 0 36 12 uc1_61_m_36 uc1_61_3
private theorem uc1_61_m_60 : rangeCheck 0 60 uf1_61 = true := concatenate 0 48 12 uc1_61_m_48 uc1_61_4
private theorem uc1_61_m_62 : rangeCheck 0 62 uf1_61 = true := concatenate 0 60 2 uc1_61_m_60 uc1_61_5
private theorem uh1_61 : StepInput 61 p u0_61 ud1_61 ut1_61 u1_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_61_m_62 (by omega) (by omega)
private def ud2_61 : Vec := f5Fixture 15 61 2
private def ut2_61 : Vec := f5Fixture 16 61 2
private def u2_61 : Vec := f5Fixture 14 61 2
private def uf2_61 : Nat → Bool := streamI 61 p u1_61 ud2_61 ut2_61 u2_61 colsGL
private theorem uc2_61_0 : rangeCheck 0 12 uf2_61 = true := by decide +kernel
private theorem uc2_61_1 : rangeCheck 12 12 uf2_61 = true := by decide +kernel
private theorem uc2_61_2 : rangeCheck 24 12 uf2_61 = true := by decide +kernel
private theorem uc2_61_3 : rangeCheck 36 12 uf2_61 = true := by decide +kernel
private theorem uc2_61_4 : rangeCheck 48 12 uf2_61 = true := by decide +kernel
private theorem uc2_61_5 : rangeCheck 60 2 uf2_61 = true := by decide +kernel
private theorem uc2_61_m_24 : rangeCheck 0 24 uf2_61 = true := concatenate 0 12 12 uc2_61_0 uc2_61_1
private theorem uc2_61_m_36 : rangeCheck 0 36 uf2_61 = true := concatenate 0 24 12 uc2_61_m_24 uc2_61_2
private theorem uc2_61_m_48 : rangeCheck 0 48 uf2_61 = true := concatenate 0 36 12 uc2_61_m_36 uc2_61_3
private theorem uc2_61_m_60 : rangeCheck 0 60 uf2_61 = true := concatenate 0 48 12 uc2_61_m_48 uc2_61_4
private theorem uc2_61_m_62 : rangeCheck 0 62 uf2_61 = true := concatenate 0 60 2 uc2_61_m_60 uc2_61_5
private theorem uh2_61 : StepInput 61 p u1_61 ud2_61 ut2_61 u2_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_61_m_62 (by omega) (by omega)
private def ud3_61 : Vec := f5Fixture 15 61 3
private def ut3_61 : Vec := f5Fixture 16 61 3
private def u3_61 : Vec := f5Fixture 14 61 3
private def uf3_61 : Nat → Bool := streamI 61 p u2_61 ud3_61 ut3_61 u3_61 colsGL
private theorem uc3_61_0 : rangeCheck 0 12 uf3_61 = true := by decide +kernel
private theorem uc3_61_1 : rangeCheck 12 12 uf3_61 = true := by decide +kernel
private theorem uc3_61_2 : rangeCheck 24 12 uf3_61 = true := by decide +kernel
private theorem uc3_61_3 : rangeCheck 36 12 uf3_61 = true := by decide +kernel
private theorem uc3_61_4 : rangeCheck 48 12 uf3_61 = true := by decide +kernel
private theorem uc3_61_5 : rangeCheck 60 2 uf3_61 = true := by decide +kernel
private theorem uc3_61_m_24 : rangeCheck 0 24 uf3_61 = true := concatenate 0 12 12 uc3_61_0 uc3_61_1
private theorem uc3_61_m_36 : rangeCheck 0 36 uf3_61 = true := concatenate 0 24 12 uc3_61_m_24 uc3_61_2
private theorem uc3_61_m_48 : rangeCheck 0 48 uf3_61 = true := concatenate 0 36 12 uc3_61_m_36 uc3_61_3
private theorem uc3_61_m_60 : rangeCheck 0 60 uf3_61 = true := concatenate 0 48 12 uc3_61_m_48 uc3_61_4
private theorem uc3_61_m_62 : rangeCheck 0 62 uf3_61 = true := concatenate 0 60 2 uc3_61_m_60 uc3_61_5
private theorem uh3_61 : StepInput 61 p u2_61 ud3_61 ut3_61 u3_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_61_m_62 (by omega) (by omega)
private def ud4_61 : Vec := f5Fixture 15 61 4
private def ut4_61 : Vec := f5Fixture 16 61 4
private def u4_61 : Vec := f5Fixture 14 61 4
private def uf4_61 : Nat → Bool := streamI 61 p u3_61 ud4_61 ut4_61 u4_61 colsGL
private theorem uc4_61_0 : rangeCheck 0 12 uf4_61 = true := by decide +kernel
private theorem uc4_61_1 : rangeCheck 12 12 uf4_61 = true := by decide +kernel
private theorem uc4_61_2 : rangeCheck 24 12 uf4_61 = true := by decide +kernel
private theorem uc4_61_3 : rangeCheck 36 12 uf4_61 = true := by decide +kernel
private theorem uc4_61_4 : rangeCheck 48 12 uf4_61 = true := by decide +kernel
private theorem uc4_61_5 : rangeCheck 60 2 uf4_61 = true := by decide +kernel
private theorem uc4_61_m_24 : rangeCheck 0 24 uf4_61 = true := concatenate 0 12 12 uc4_61_0 uc4_61_1
private theorem uc4_61_m_36 : rangeCheck 0 36 uf4_61 = true := concatenate 0 24 12 uc4_61_m_24 uc4_61_2
private theorem uc4_61_m_48 : rangeCheck 0 48 uf4_61 = true := concatenate 0 36 12 uc4_61_m_36 uc4_61_3
private theorem uc4_61_m_60 : rangeCheck 0 60 uf4_61 = true := concatenate 0 48 12 uc4_61_m_48 uc4_61_4
private theorem uc4_61_m_62 : rangeCheck 0 62 uf4_61 = true := concatenate 0 60 2 uc4_61_m_60 uc4_61_5
private theorem uh4_61 : StepInput 61 p u3_61 ud4_61 ut4_61 u4_61 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_61_m_62 (by omega) (by omega)
private def ud5_61 : Vec := f5Fixture 15 61 5
private def ut5_61 : Vec := f5Fixture 16 61 5
private def u5_61 : Vec := f5Fixture 14 61 5
private def uf5_61 : Nat → Bool := streamI 61 p u4_61 ud5_61 ut5_61 u5_61 cols0
private theorem uc5_61_0 : rangeCheck 0 12 uf5_61 = true := by decide +kernel
private theorem uc5_61_1 : rangeCheck 12 12 uf5_61 = true := by decide +kernel
private theorem uc5_61_2 : rangeCheck 24 12 uf5_61 = true := by decide +kernel
private theorem uc5_61_3 : rangeCheck 36 12 uf5_61 = true := by decide +kernel
private theorem uc5_61_4 : rangeCheck 48 12 uf5_61 = true := by decide +kernel
private theorem uc5_61_5 : rangeCheck 60 2 uf5_61 = true := by decide +kernel
private theorem uc5_61_m_24 : rangeCheck 0 24 uf5_61 = true := concatenate 0 12 12 uc5_61_0 uc5_61_1
private theorem uc5_61_m_36 : rangeCheck 0 36 uf5_61 = true := concatenate 0 24 12 uc5_61_m_24 uc5_61_2
private theorem uc5_61_m_48 : rangeCheck 0 48 uf5_61 = true := concatenate 0 36 12 uc5_61_m_36 uc5_61_3
private theorem uc5_61_m_60 : rangeCheck 0 60 uf5_61 = true := concatenate 0 48 12 uc5_61_m_48 uc5_61_4
private theorem uc5_61_m_62 : rangeCheck 0 62 uf5_61 = true := concatenate 0 60 2 uc5_61_m_60 uc5_61_5
private theorem uh5_61 : StepInput 61 p u4_61 ud5_61 ut5_61 u5_61 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_61_m_62 (by omega) (by omega)
private def usums_61 : Vec := f5Fixture 17 61 0
private theorem urr_61_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_61 usums_61) = true := by decide +kernel
private theorem urr_61_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_61 usums_61) = true := by decide +kernel
private theorem urr_61_2 : rangeCheck 48 14 (fun z => rootRowOK z a u5_61 usums_61) = true := by decide +kernel
private theorem urr_61_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_61 usums_61) = true := concatenate 0 24 24 urr_61_0 urr_61_1
private theorem urr_61_m_62 : rangeCheck 0 62 (fun z => rootRowOK z a u5_61 usums_61) = true := concatenate 0 48 14 urr_61_m_48 urr_61_2
private theorem uroot_61 : rootRaw 61 p a u5_61 = 9050523824635226327308991774284620598669923725934444185 := by
  rw [root_rows 61 p a u5_61 usums_61 (fun z hz => checked_range urr_61_m_62 (by omega) (by omega))]; decide +kernel
theorem upper6_61 : f5InUpper6 61 = f5PredUp6 61 := by
  have ok := setup67.down (by decide : 61 ≤ 67)
  have hp : WeightsCorrect 61 (bins 16 61) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 61 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 61 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 61 u0_61 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_61_m_62 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 61 ≤ 113) _ _ p u0_61 ud1_61 ut1_61 u1_61 colsGL hp hkGL uh1_61,
      mat_step (by decide : 61 ≤ 113) _ _ p u1_61 ud2_61 ut2_61 u2_61 colsGL hp hkGL uh2_61,
      mat_step (by decide : 61 ≤ 113) _ _ p u2_61 ud3_61 ut3_61 u3_61 colsGL hp hkGL uh3_61,
      mat_step (by decide : 61 ≤ 113) _ _ p u3_61 ud4_61 ut4_61 u4_61 colsGL hp hkGL uh4_61,
      mat_step (by decide : 61 ≤ 113) _ _ p u4_61 ud5_61 ut5_61 u5_61 cols0 hp hk0 uh5_61]
  exact ((root_correct p a u5_61 ok.weights ok.initial).trans uroot_61).trans (by decide +kernel)
end Q61

section Q62
private def s0_62 : Vec := f5Fixture 10 62 0
private theorem st_62_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_62.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_62_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_62.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_62_2 : rangeCheck 48 15 (fun z => fastStartOK z (s0_62.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_62_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_62.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_62_0 st_62_1
private theorem st_62_m_63 : rangeCheck 0 63 (fun z => fastStartOK z (s0_62.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 15 st_62_m_48 st_62_2
private def d1_62 : Vec := f5Fixture 11 62 1
private def t1_62 : Vec := f5Fixture 12 62 1
private def s1_62 : Vec := f5Fixture 10 62 1
private def f1_62 : Nat → Bool := streamI 62 p s0_62 d1_62 t1_62 s1_62 colsGL
private theorem c1_62_0 : rangeCheck 0 12 f1_62 = true := by decide +kernel
private theorem c1_62_1 : rangeCheck 12 12 f1_62 = true := by decide +kernel
private theorem c1_62_2 : rangeCheck 24 12 f1_62 = true := by decide +kernel
private theorem c1_62_3 : rangeCheck 36 12 f1_62 = true := by decide +kernel
private theorem c1_62_4 : rangeCheck 48 12 f1_62 = true := by decide +kernel
private theorem c1_62_5 : rangeCheck 60 3 f1_62 = true := by decide +kernel
private theorem c1_62_m_24 : rangeCheck 0 24 f1_62 = true := concatenate 0 12 12 c1_62_0 c1_62_1
private theorem c1_62_m_36 : rangeCheck 0 36 f1_62 = true := concatenate 0 24 12 c1_62_m_24 c1_62_2
private theorem c1_62_m_48 : rangeCheck 0 48 f1_62 = true := concatenate 0 36 12 c1_62_m_36 c1_62_3
private theorem c1_62_m_60 : rangeCheck 0 60 f1_62 = true := concatenate 0 48 12 c1_62_m_48 c1_62_4
private theorem c1_62_m_63 : rangeCheck 0 63 f1_62 = true := concatenate 0 60 3 c1_62_m_60 c1_62_5
private theorem h1_62 : StepInput 62 p s0_62 d1_62 t1_62 s1_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_62_m_63 (by omega) (by omega)
private def d2_62 : Vec := f5Fixture 11 62 2
private def t2_62 : Vec := f5Fixture 12 62 2
private def s2_62 : Vec := f5Fixture 10 62 2
private def f2_62 : Nat → Bool := streamI 62 p s1_62 d2_62 t2_62 s2_62 colsGL
private theorem c2_62_0 : rangeCheck 0 12 f2_62 = true := by decide +kernel
private theorem c2_62_1 : rangeCheck 12 12 f2_62 = true := by decide +kernel
private theorem c2_62_2 : rangeCheck 24 12 f2_62 = true := by decide +kernel
private theorem c2_62_3 : rangeCheck 36 12 f2_62 = true := by decide +kernel
private theorem c2_62_4 : rangeCheck 48 12 f2_62 = true := by decide +kernel
private theorem c2_62_5 : rangeCheck 60 3 f2_62 = true := by decide +kernel
private theorem c2_62_m_24 : rangeCheck 0 24 f2_62 = true := concatenate 0 12 12 c2_62_0 c2_62_1
private theorem c2_62_m_36 : rangeCheck 0 36 f2_62 = true := concatenate 0 24 12 c2_62_m_24 c2_62_2
private theorem c2_62_m_48 : rangeCheck 0 48 f2_62 = true := concatenate 0 36 12 c2_62_m_36 c2_62_3
private theorem c2_62_m_60 : rangeCheck 0 60 f2_62 = true := concatenate 0 48 12 c2_62_m_48 c2_62_4
private theorem c2_62_m_63 : rangeCheck 0 63 f2_62 = true := concatenate 0 60 3 c2_62_m_60 c2_62_5
private theorem h2_62 : StepInput 62 p s1_62 d2_62 t2_62 s2_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_62_m_63 (by omega) (by omega)
private def d3_62 : Vec := f5Fixture 11 62 3
private def t3_62 : Vec := f5Fixture 12 62 3
private def s3_62 : Vec := f5Fixture 10 62 3
private def f3_62 : Nat → Bool := streamI 62 p s2_62 d3_62 t3_62 s3_62 colsGL
private theorem c3_62_0 : rangeCheck 0 12 f3_62 = true := by decide +kernel
private theorem c3_62_1 : rangeCheck 12 12 f3_62 = true := by decide +kernel
private theorem c3_62_2 : rangeCheck 24 12 f3_62 = true := by decide +kernel
private theorem c3_62_3 : rangeCheck 36 12 f3_62 = true := by decide +kernel
private theorem c3_62_4 : rangeCheck 48 12 f3_62 = true := by decide +kernel
private theorem c3_62_5 : rangeCheck 60 3 f3_62 = true := by decide +kernel
private theorem c3_62_m_24 : rangeCheck 0 24 f3_62 = true := concatenate 0 12 12 c3_62_0 c3_62_1
private theorem c3_62_m_36 : rangeCheck 0 36 f3_62 = true := concatenate 0 24 12 c3_62_m_24 c3_62_2
private theorem c3_62_m_48 : rangeCheck 0 48 f3_62 = true := concatenate 0 36 12 c3_62_m_36 c3_62_3
private theorem c3_62_m_60 : rangeCheck 0 60 f3_62 = true := concatenate 0 48 12 c3_62_m_48 c3_62_4
private theorem c3_62_m_63 : rangeCheck 0 63 f3_62 = true := concatenate 0 60 3 c3_62_m_60 c3_62_5
private theorem h3_62 : StepInput 62 p s2_62 d3_62 t3_62 s3_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_62_m_63 (by omega) (by omega)
private def d4_62 : Vec := f5Fixture 11 62 4
private def t4_62 : Vec := f5Fixture 12 62 4
private def s4_62 : Vec := f5Fixture 10 62 4
private def f4_62 : Nat → Bool := streamI 62 p s3_62 d4_62 t4_62 s4_62 colsGL
private theorem c4_62_0 : rangeCheck 0 12 f4_62 = true := by decide +kernel
private theorem c4_62_1 : rangeCheck 12 12 f4_62 = true := by decide +kernel
private theorem c4_62_2 : rangeCheck 24 12 f4_62 = true := by decide +kernel
private theorem c4_62_3 : rangeCheck 36 12 f4_62 = true := by decide +kernel
private theorem c4_62_4 : rangeCheck 48 12 f4_62 = true := by decide +kernel
private theorem c4_62_5 : rangeCheck 60 3 f4_62 = true := by decide +kernel
private theorem c4_62_m_24 : rangeCheck 0 24 f4_62 = true := concatenate 0 12 12 c4_62_0 c4_62_1
private theorem c4_62_m_36 : rangeCheck 0 36 f4_62 = true := concatenate 0 24 12 c4_62_m_24 c4_62_2
private theorem c4_62_m_48 : rangeCheck 0 48 f4_62 = true := concatenate 0 36 12 c4_62_m_36 c4_62_3
private theorem c4_62_m_60 : rangeCheck 0 60 f4_62 = true := concatenate 0 48 12 c4_62_m_48 c4_62_4
private theorem c4_62_m_63 : rangeCheck 0 63 f4_62 = true := concatenate 0 60 3 c4_62_m_60 c4_62_5
private theorem h4_62 : StepInput 62 p s3_62 d4_62 t4_62 s4_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_62_m_63 (by omega) (by omega)
private def d5_62 : Vec := f5Fixture 11 62 5
private def t5_62 : Vec := f5Fixture 12 62 5
private def s5_62 : Vec := f5Fixture 10 62 5
private def f5_62 : Nat → Bool := streamI 62 p s4_62 d5_62 t5_62 s5_62 colsGL
private theorem c5_62_0 : rangeCheck 0 12 f5_62 = true := by decide +kernel
private theorem c5_62_1 : rangeCheck 12 12 f5_62 = true := by decide +kernel
private theorem c5_62_2 : rangeCheck 24 12 f5_62 = true := by decide +kernel
private theorem c5_62_3 : rangeCheck 36 12 f5_62 = true := by decide +kernel
private theorem c5_62_4 : rangeCheck 48 12 f5_62 = true := by decide +kernel
private theorem c5_62_5 : rangeCheck 60 3 f5_62 = true := by decide +kernel
private theorem c5_62_m_24 : rangeCheck 0 24 f5_62 = true := concatenate 0 12 12 c5_62_0 c5_62_1
private theorem c5_62_m_36 : rangeCheck 0 36 f5_62 = true := concatenate 0 24 12 c5_62_m_24 c5_62_2
private theorem c5_62_m_48 : rangeCheck 0 48 f5_62 = true := concatenate 0 36 12 c5_62_m_36 c5_62_3
private theorem c5_62_m_60 : rangeCheck 0 60 f5_62 = true := concatenate 0 48 12 c5_62_m_48 c5_62_4
private theorem c5_62_m_63 : rangeCheck 0 63 f5_62 = true := concatenate 0 60 3 c5_62_m_60 c5_62_5
private theorem h5_62 : StepInput 62 p s4_62 d5_62 t5_62 s5_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_62_m_63 (by omega) (by omega)
private def d6_62 : Vec := f5Fixture 11 62 6
private def t6_62 : Vec := f5Fixture 12 62 6
private def s6_62 : Vec := f5Fixture 10 62 6
private def f6_62 : Nat → Bool := streamI 62 p s5_62 d6_62 t6_62 s6_62 colsG
private theorem c6_62_0 : rangeCheck 0 12 f6_62 = true := by decide +kernel
private theorem c6_62_1 : rangeCheck 12 12 f6_62 = true := by decide +kernel
private theorem c6_62_2 : rangeCheck 24 12 f6_62 = true := by decide +kernel
private theorem c6_62_3 : rangeCheck 36 12 f6_62 = true := by decide +kernel
private theorem c6_62_4 : rangeCheck 48 12 f6_62 = true := by decide +kernel
private theorem c6_62_5 : rangeCheck 60 3 f6_62 = true := by decide +kernel
private theorem c6_62_m_24 : rangeCheck 0 24 f6_62 = true := concatenate 0 12 12 c6_62_0 c6_62_1
private theorem c6_62_m_36 : rangeCheck 0 36 f6_62 = true := concatenate 0 24 12 c6_62_m_24 c6_62_2
private theorem c6_62_m_48 : rangeCheck 0 48 f6_62 = true := concatenate 0 36 12 c6_62_m_36 c6_62_3
private theorem c6_62_m_60 : rangeCheck 0 60 f6_62 = true := concatenate 0 48 12 c6_62_m_48 c6_62_4
private theorem c6_62_m_63 : rangeCheck 0 63 f6_62 = true := concatenate 0 60 3 c6_62_m_60 c6_62_5
private theorem h6_62 : StepInput 62 p s5_62 d6_62 t6_62 s6_62 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_62_m_63 (by omega) (by omega)
private def d7_62 : Vec := f5Fixture 11 62 7
private def t7_62 : Vec := f5Fixture 12 62 7
private def s7_62 : Vec := f5Fixture 10 62 7
private def f7_62 : Nat → Bool := streamI 62 p s6_62 d7_62 t7_62 s7_62 colsGL
private theorem c7_62_0 : rangeCheck 0 12 f7_62 = true := by decide +kernel
private theorem c7_62_1 : rangeCheck 12 12 f7_62 = true := by decide +kernel
private theorem c7_62_2 : rangeCheck 24 12 f7_62 = true := by decide +kernel
private theorem c7_62_3 : rangeCheck 36 12 f7_62 = true := by decide +kernel
private theorem c7_62_4 : rangeCheck 48 12 f7_62 = true := by decide +kernel
private theorem c7_62_5 : rangeCheck 60 3 f7_62 = true := by decide +kernel
private theorem c7_62_m_24 : rangeCheck 0 24 f7_62 = true := concatenate 0 12 12 c7_62_0 c7_62_1
private theorem c7_62_m_36 : rangeCheck 0 36 f7_62 = true := concatenate 0 24 12 c7_62_m_24 c7_62_2
private theorem c7_62_m_48 : rangeCheck 0 48 f7_62 = true := concatenate 0 36 12 c7_62_m_36 c7_62_3
private theorem c7_62_m_60 : rangeCheck 0 60 f7_62 = true := concatenate 0 48 12 c7_62_m_48 c7_62_4
private theorem c7_62_m_63 : rangeCheck 0 63 f7_62 = true := concatenate 0 60 3 c7_62_m_60 c7_62_5
private theorem h7_62 : StepInput 62 p s6_62 d7_62 t7_62 s7_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_62_m_63 (by omega) (by omega)
private def d8_62 : Vec := f5Fixture 11 62 8
private def t8_62 : Vec := f5Fixture 12 62 8
private def s8_62 : Vec := f5Fixture 10 62 8
private def f8_62 : Nat → Bool := streamI 62 p s7_62 d8_62 t8_62 s8_62 colsGL
private theorem c8_62_0 : rangeCheck 0 12 f8_62 = true := by decide +kernel
private theorem c8_62_1 : rangeCheck 12 12 f8_62 = true := by decide +kernel
private theorem c8_62_2 : rangeCheck 24 12 f8_62 = true := by decide +kernel
private theorem c8_62_3 : rangeCheck 36 12 f8_62 = true := by decide +kernel
private theorem c8_62_4 : rangeCheck 48 12 f8_62 = true := by decide +kernel
private theorem c8_62_5 : rangeCheck 60 3 f8_62 = true := by decide +kernel
private theorem c8_62_m_24 : rangeCheck 0 24 f8_62 = true := concatenate 0 12 12 c8_62_0 c8_62_1
private theorem c8_62_m_36 : rangeCheck 0 36 f8_62 = true := concatenate 0 24 12 c8_62_m_24 c8_62_2
private theorem c8_62_m_48 : rangeCheck 0 48 f8_62 = true := concatenate 0 36 12 c8_62_m_36 c8_62_3
private theorem c8_62_m_60 : rangeCheck 0 60 f8_62 = true := concatenate 0 48 12 c8_62_m_48 c8_62_4
private theorem c8_62_m_63 : rangeCheck 0 63 f8_62 = true := concatenate 0 60 3 c8_62_m_60 c8_62_5
private theorem h8_62 : StepInput 62 p s7_62 d8_62 t8_62 s8_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_62_m_63 (by omega) (by omega)
private def d9_62 : Vec := f5Fixture 11 62 9
private def t9_62 : Vec := f5Fixture 12 62 9
private def s9_62 : Vec := f5Fixture 10 62 9
private def f9_62 : Nat → Bool := streamI 62 p s8_62 d9_62 t9_62 s9_62 colsGL
private theorem c9_62_0 : rangeCheck 0 12 f9_62 = true := by decide +kernel
private theorem c9_62_1 : rangeCheck 12 12 f9_62 = true := by decide +kernel
private theorem c9_62_2 : rangeCheck 24 12 f9_62 = true := by decide +kernel
private theorem c9_62_3 : rangeCheck 36 12 f9_62 = true := by decide +kernel
private theorem c9_62_4 : rangeCheck 48 12 f9_62 = true := by decide +kernel
private theorem c9_62_5 : rangeCheck 60 3 f9_62 = true := by decide +kernel
private theorem c9_62_m_24 : rangeCheck 0 24 f9_62 = true := concatenate 0 12 12 c9_62_0 c9_62_1
private theorem c9_62_m_36 : rangeCheck 0 36 f9_62 = true := concatenate 0 24 12 c9_62_m_24 c9_62_2
private theorem c9_62_m_48 : rangeCheck 0 48 f9_62 = true := concatenate 0 36 12 c9_62_m_36 c9_62_3
private theorem c9_62_m_60 : rangeCheck 0 60 f9_62 = true := concatenate 0 48 12 c9_62_m_48 c9_62_4
private theorem c9_62_m_63 : rangeCheck 0 63 f9_62 = true := concatenate 0 60 3 c9_62_m_60 c9_62_5
private theorem h9_62 : StepInput 62 p s8_62 d9_62 t9_62 s9_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_62_m_63 (by omega) (by omega)
private def d10_62 : Vec := f5Fixture 11 62 10
private def t10_62 : Vec := f5Fixture 12 62 10
private def s10_62 : Vec := f5Fixture 10 62 10
private def f10_62 : Nat → Bool := streamI 62 p s9_62 d10_62 t10_62 s10_62 colsGL
private theorem c10_62_0 : rangeCheck 0 12 f10_62 = true := by decide +kernel
private theorem c10_62_1 : rangeCheck 12 12 f10_62 = true := by decide +kernel
private theorem c10_62_2 : rangeCheck 24 12 f10_62 = true := by decide +kernel
private theorem c10_62_3 : rangeCheck 36 12 f10_62 = true := by decide +kernel
private theorem c10_62_4 : rangeCheck 48 12 f10_62 = true := by decide +kernel
private theorem c10_62_5 : rangeCheck 60 3 f10_62 = true := by decide +kernel
private theorem c10_62_m_24 : rangeCheck 0 24 f10_62 = true := concatenate 0 12 12 c10_62_0 c10_62_1
private theorem c10_62_m_36 : rangeCheck 0 36 f10_62 = true := concatenate 0 24 12 c10_62_m_24 c10_62_2
private theorem c10_62_m_48 : rangeCheck 0 48 f10_62 = true := concatenate 0 36 12 c10_62_m_36 c10_62_3
private theorem c10_62_m_60 : rangeCheck 0 60 f10_62 = true := concatenate 0 48 12 c10_62_m_48 c10_62_4
private theorem c10_62_m_63 : rangeCheck 0 63 f10_62 = true := concatenate 0 60 3 c10_62_m_60 c10_62_5
private theorem h10_62 : StepInput 62 p s9_62 d10_62 t10_62 s10_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_62_m_63 (by omega) (by omega)
private def d11_62 : Vec := f5Fixture 11 62 11
private def t11_62 : Vec := f5Fixture 12 62 11
private def s11_62 : Vec := f5Fixture 10 62 11
private def f11_62 : Nat → Bool := streamI 62 p s10_62 d11_62 t11_62 s11_62 cols0
private theorem c11_62_0 : rangeCheck 0 12 f11_62 = true := by decide +kernel
private theorem c11_62_1 : rangeCheck 12 12 f11_62 = true := by decide +kernel
private theorem c11_62_2 : rangeCheck 24 12 f11_62 = true := by decide +kernel
private theorem c11_62_3 : rangeCheck 36 12 f11_62 = true := by decide +kernel
private theorem c11_62_4 : rangeCheck 48 12 f11_62 = true := by decide +kernel
private theorem c11_62_5 : rangeCheck 60 3 f11_62 = true := by decide +kernel
private theorem c11_62_m_24 : rangeCheck 0 24 f11_62 = true := concatenate 0 12 12 c11_62_0 c11_62_1
private theorem c11_62_m_36 : rangeCheck 0 36 f11_62 = true := concatenate 0 24 12 c11_62_m_24 c11_62_2
private theorem c11_62_m_48 : rangeCheck 0 48 f11_62 = true := concatenate 0 36 12 c11_62_m_36 c11_62_3
private theorem c11_62_m_60 : rangeCheck 0 60 f11_62 = true := concatenate 0 48 12 c11_62_m_48 c11_62_4
private theorem c11_62_m_63 : rangeCheck 0 63 f11_62 = true := concatenate 0 60 3 c11_62_m_60 c11_62_5
private theorem h11_62 : StepInput 62 p s10_62 d11_62 t11_62 s11_62 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_62_m_63 (by omega) (by omega)
private def sums_62 : Vec := f5Fixture 13 62 0
private theorem rr_62_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_62 sums_62) = true := by decide +kernel
private theorem rr_62_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_62 sums_62) = true := by decide +kernel
private theorem rr_62_2 : rangeCheck 48 15 (fun z => rootRowOK z a s11_62 sums_62) = true := by decide +kernel
private theorem rr_62_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_62 sums_62) = true := concatenate 0 24 24 rr_62_0 rr_62_1
private theorem rr_62_m_63 : rangeCheck 0 63 (fun z => rootRowOK z a s11_62 sums_62) = true := concatenate 0 48 15 rr_62_m_48 rr_62_2
private theorem root_62 : rootRaw 62 p a s11_62 = 4931476134400623282231300037658761682742308 := by
  rw [root_rows 62 p a s11_62 sums_62 (fun z hz => checked_range rr_62_m_63 (by omega) (by omega))]; decide +kernel
private theorem rm_62_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_62.getD z 0)) = true := by decide +kernel
private theorem rm_62_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_62.getD z 0)) = true := by decide +kernel
private theorem rm_62_2 : rangeCheck 48 15 (fun z => rowMaxOK z (s5_62.getD z 0)) = true := by decide +kernel
private theorem rm_62_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_62.getD z 0)) = true := concatenate 0 24 24 rm_62_0 rm_62_1
private theorem rm_62_m_63 : rangeCheck 0 63 (fun z => rowMaxOK z (s5_62.getD z 0)) = true := concatenate 0 48 15 rm_62_m_48 rm_62_2
private theorem lo6val_62 : lower6Raw 62 p s5_62 = f5PredLo6 62 := by decide +kernel
private theorem state5_62 : f5State5 62 = matrix 62 s5_62 := by
  have ok := setup67.down (by decide : 62 ≤ 67)
  have hp : WeightsCorrect 62 (bins 16 62) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 62 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 62 s0_62 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_62_m_63 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 62 ≤ 113) _ _ p s0_62 d1_62 t1_62 s1_62 colsGL hp hkGL h1_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s1_62 d2_62 t2_62 s2_62 colsGL hp hkGL h2_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s2_62 d3_62 t3_62 s3_62 colsGL hp hkGL h3_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s3_62 d4_62 t4_62 s4_62 colsGL hp hkGL h4_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s4_62 d5_62 t5_62 s5_62 colsGL hp hkGL h5_62]
theorem lower6_62 (pick : Nat → Nat) (hpick : ∀ z ≤ 62, pick z ≤ z) :
    round (sum (62 + 1) fun z => read (bins 16 62) 62 z * read (f5State5 62) z (pick z)) ≤ f5PredLo6 62 := by
  have ok := setup67.down (by decide : 62 ≤ 67)
  rw [state5_62]
  exact (lower6_bound p s5_62 ok.weights (fun z hz => checked_range rm_62_m_63 (by omega) (by omega)) pick hpick).trans_eq lo6val_62
theorem replay_62 : f5Inside 62 = f5Predicted 62 := by
  have ok := setup67.down (by decide : 62 ≤ 67)
  have hp : WeightsCorrect 62 (bins 16 62) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 62 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 62 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 62 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_62]
  rw [mat_step (by decide : 62 ≤ 113) _ _ p s5_62 d6_62 t6_62 s6_62 colsG hp hkG h6_62]; simp only [iterate]
  rw [mat_step (by decide : 62 ≤ 113) _ _ p s6_62 d7_62 t7_62 s7_62 colsGL hp hkGL h7_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s7_62 d8_62 t8_62 s8_62 colsGL hp hkGL h8_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s8_62 d9_62 t9_62 s9_62 colsGL hp hkGL h9_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s9_62 d10_62 t10_62 s10_62 colsGL hp hkGL h10_62,
      mat_step (by decide : 62 ≤ 113) _ _ p s10_62 d11_62 t11_62 s11_62 cols0 hp hk0 h11_62]
  exact ((root_correct p a s11_62 ok.weights ok.initial).trans root_62).trans (by decide +kernel)
private def u0_62 : Vec := f5Fixture 14 62 0
private theorem ust_62_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_62.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_62_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_62.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_62_2 : rangeCheck 48 15 (fun z => fastStartOK z (u0_62.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_62_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_62.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_62_0 ust_62_1
private theorem ust_62_m_63 : rangeCheck 0 63 (fun z => fastStartOK z (u0_62.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 15 ust_62_m_48 ust_62_2
private def ud1_62 : Vec := f5Fixture 15 62 1
private def ut1_62 : Vec := f5Fixture 16 62 1
private def u1_62 : Vec := f5Fixture 14 62 1
private def uf1_62 : Nat → Bool := streamI 62 p u0_62 ud1_62 ut1_62 u1_62 colsGL
private theorem uc1_62_0 : rangeCheck 0 12 uf1_62 = true := by decide +kernel
private theorem uc1_62_1 : rangeCheck 12 12 uf1_62 = true := by decide +kernel
private theorem uc1_62_2 : rangeCheck 24 12 uf1_62 = true := by decide +kernel
private theorem uc1_62_3 : rangeCheck 36 12 uf1_62 = true := by decide +kernel
private theorem uc1_62_4 : rangeCheck 48 12 uf1_62 = true := by decide +kernel
private theorem uc1_62_5 : rangeCheck 60 3 uf1_62 = true := by decide +kernel
private theorem uc1_62_m_24 : rangeCheck 0 24 uf1_62 = true := concatenate 0 12 12 uc1_62_0 uc1_62_1
private theorem uc1_62_m_36 : rangeCheck 0 36 uf1_62 = true := concatenate 0 24 12 uc1_62_m_24 uc1_62_2
private theorem uc1_62_m_48 : rangeCheck 0 48 uf1_62 = true := concatenate 0 36 12 uc1_62_m_36 uc1_62_3
private theorem uc1_62_m_60 : rangeCheck 0 60 uf1_62 = true := concatenate 0 48 12 uc1_62_m_48 uc1_62_4
private theorem uc1_62_m_63 : rangeCheck 0 63 uf1_62 = true := concatenate 0 60 3 uc1_62_m_60 uc1_62_5
private theorem uh1_62 : StepInput 62 p u0_62 ud1_62 ut1_62 u1_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_62_m_63 (by omega) (by omega)
private def ud2_62 : Vec := f5Fixture 15 62 2
private def ut2_62 : Vec := f5Fixture 16 62 2
private def u2_62 : Vec := f5Fixture 14 62 2
private def uf2_62 : Nat → Bool := streamI 62 p u1_62 ud2_62 ut2_62 u2_62 colsGL
private theorem uc2_62_0 : rangeCheck 0 12 uf2_62 = true := by decide +kernel
private theorem uc2_62_1 : rangeCheck 12 12 uf2_62 = true := by decide +kernel
private theorem uc2_62_2 : rangeCheck 24 12 uf2_62 = true := by decide +kernel
private theorem uc2_62_3 : rangeCheck 36 12 uf2_62 = true := by decide +kernel
private theorem uc2_62_4 : rangeCheck 48 12 uf2_62 = true := by decide +kernel
private theorem uc2_62_5 : rangeCheck 60 3 uf2_62 = true := by decide +kernel
private theorem uc2_62_m_24 : rangeCheck 0 24 uf2_62 = true := concatenate 0 12 12 uc2_62_0 uc2_62_1
private theorem uc2_62_m_36 : rangeCheck 0 36 uf2_62 = true := concatenate 0 24 12 uc2_62_m_24 uc2_62_2
private theorem uc2_62_m_48 : rangeCheck 0 48 uf2_62 = true := concatenate 0 36 12 uc2_62_m_36 uc2_62_3
private theorem uc2_62_m_60 : rangeCheck 0 60 uf2_62 = true := concatenate 0 48 12 uc2_62_m_48 uc2_62_4
private theorem uc2_62_m_63 : rangeCheck 0 63 uf2_62 = true := concatenate 0 60 3 uc2_62_m_60 uc2_62_5
private theorem uh2_62 : StepInput 62 p u1_62 ud2_62 ut2_62 u2_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_62_m_63 (by omega) (by omega)
private def ud3_62 : Vec := f5Fixture 15 62 3
private def ut3_62 : Vec := f5Fixture 16 62 3
private def u3_62 : Vec := f5Fixture 14 62 3
private def uf3_62 : Nat → Bool := streamI 62 p u2_62 ud3_62 ut3_62 u3_62 colsGL
private theorem uc3_62_0 : rangeCheck 0 12 uf3_62 = true := by decide +kernel
private theorem uc3_62_1 : rangeCheck 12 12 uf3_62 = true := by decide +kernel
private theorem uc3_62_2 : rangeCheck 24 12 uf3_62 = true := by decide +kernel
private theorem uc3_62_3 : rangeCheck 36 12 uf3_62 = true := by decide +kernel
private theorem uc3_62_4 : rangeCheck 48 12 uf3_62 = true := by decide +kernel
private theorem uc3_62_5 : rangeCheck 60 3 uf3_62 = true := by decide +kernel
private theorem uc3_62_m_24 : rangeCheck 0 24 uf3_62 = true := concatenate 0 12 12 uc3_62_0 uc3_62_1
private theorem uc3_62_m_36 : rangeCheck 0 36 uf3_62 = true := concatenate 0 24 12 uc3_62_m_24 uc3_62_2
private theorem uc3_62_m_48 : rangeCheck 0 48 uf3_62 = true := concatenate 0 36 12 uc3_62_m_36 uc3_62_3
private theorem uc3_62_m_60 : rangeCheck 0 60 uf3_62 = true := concatenate 0 48 12 uc3_62_m_48 uc3_62_4
private theorem uc3_62_m_63 : rangeCheck 0 63 uf3_62 = true := concatenate 0 60 3 uc3_62_m_60 uc3_62_5
private theorem uh3_62 : StepInput 62 p u2_62 ud3_62 ut3_62 u3_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_62_m_63 (by omega) (by omega)
private def ud4_62 : Vec := f5Fixture 15 62 4
private def ut4_62 : Vec := f5Fixture 16 62 4
private def u4_62 : Vec := f5Fixture 14 62 4
private def uf4_62 : Nat → Bool := streamI 62 p u3_62 ud4_62 ut4_62 u4_62 colsGL
private theorem uc4_62_0 : rangeCheck 0 12 uf4_62 = true := by decide +kernel
private theorem uc4_62_1 : rangeCheck 12 12 uf4_62 = true := by decide +kernel
private theorem uc4_62_2 : rangeCheck 24 12 uf4_62 = true := by decide +kernel
private theorem uc4_62_3 : rangeCheck 36 12 uf4_62 = true := by decide +kernel
private theorem uc4_62_4 : rangeCheck 48 12 uf4_62 = true := by decide +kernel
private theorem uc4_62_5 : rangeCheck 60 3 uf4_62 = true := by decide +kernel
private theorem uc4_62_m_24 : rangeCheck 0 24 uf4_62 = true := concatenate 0 12 12 uc4_62_0 uc4_62_1
private theorem uc4_62_m_36 : rangeCheck 0 36 uf4_62 = true := concatenate 0 24 12 uc4_62_m_24 uc4_62_2
private theorem uc4_62_m_48 : rangeCheck 0 48 uf4_62 = true := concatenate 0 36 12 uc4_62_m_36 uc4_62_3
private theorem uc4_62_m_60 : rangeCheck 0 60 uf4_62 = true := concatenate 0 48 12 uc4_62_m_48 uc4_62_4
private theorem uc4_62_m_63 : rangeCheck 0 63 uf4_62 = true := concatenate 0 60 3 uc4_62_m_60 uc4_62_5
private theorem uh4_62 : StepInput 62 p u3_62 ud4_62 ut4_62 u4_62 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_62_m_63 (by omega) (by omega)
private def ud5_62 : Vec := f5Fixture 15 62 5
private def ut5_62 : Vec := f5Fixture 16 62 5
private def u5_62 : Vec := f5Fixture 14 62 5
private def uf5_62 : Nat → Bool := streamI 62 p u4_62 ud5_62 ut5_62 u5_62 cols0
private theorem uc5_62_0 : rangeCheck 0 12 uf5_62 = true := by decide +kernel
private theorem uc5_62_1 : rangeCheck 12 12 uf5_62 = true := by decide +kernel
private theorem uc5_62_2 : rangeCheck 24 12 uf5_62 = true := by decide +kernel
private theorem uc5_62_3 : rangeCheck 36 12 uf5_62 = true := by decide +kernel
private theorem uc5_62_4 : rangeCheck 48 12 uf5_62 = true := by decide +kernel
private theorem uc5_62_5 : rangeCheck 60 3 uf5_62 = true := by decide +kernel
private theorem uc5_62_m_24 : rangeCheck 0 24 uf5_62 = true := concatenate 0 12 12 uc5_62_0 uc5_62_1
private theorem uc5_62_m_36 : rangeCheck 0 36 uf5_62 = true := concatenate 0 24 12 uc5_62_m_24 uc5_62_2
private theorem uc5_62_m_48 : rangeCheck 0 48 uf5_62 = true := concatenate 0 36 12 uc5_62_m_36 uc5_62_3
private theorem uc5_62_m_60 : rangeCheck 0 60 uf5_62 = true := concatenate 0 48 12 uc5_62_m_48 uc5_62_4
private theorem uc5_62_m_63 : rangeCheck 0 63 uf5_62 = true := concatenate 0 60 3 uc5_62_m_60 uc5_62_5
private theorem uh5_62 : StepInput 62 p u4_62 ud5_62 ut5_62 u5_62 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_62_m_63 (by omega) (by omega)
private def usums_62 : Vec := f5Fixture 17 62 0
private theorem urr_62_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_62 usums_62) = true := by decide +kernel
private theorem urr_62_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_62 usums_62) = true := by decide +kernel
private theorem urr_62_2 : rangeCheck 48 15 (fun z => rootRowOK z a u5_62 usums_62) = true := by decide +kernel
private theorem urr_62_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_62 usums_62) = true := concatenate 0 24 24 urr_62_0 urr_62_1
private theorem urr_62_m_63 : rangeCheck 0 63 (fun z => rootRowOK z a u5_62 usums_62) = true := concatenate 0 48 15 urr_62_m_48 urr_62_2
private theorem uroot_62 : rootRaw 62 p a u5_62 = 10422581754755579528818784239996968276335381353592931910 := by
  rw [root_rows 62 p a u5_62 usums_62 (fun z hz => checked_range urr_62_m_63 (by omega) (by omega))]; decide +kernel
theorem upper6_62 : f5InUpper6 62 = f5PredUp6 62 := by
  have ok := setup67.down (by decide : 62 ≤ 67)
  have hp : WeightsCorrect 62 (bins 16 62) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 62 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 62 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 62 u0_62 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_62_m_63 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 62 ≤ 113) _ _ p u0_62 ud1_62 ut1_62 u1_62 colsGL hp hkGL uh1_62,
      mat_step (by decide : 62 ≤ 113) _ _ p u1_62 ud2_62 ut2_62 u2_62 colsGL hp hkGL uh2_62,
      mat_step (by decide : 62 ≤ 113) _ _ p u2_62 ud3_62 ut3_62 u3_62 colsGL hp hkGL uh3_62,
      mat_step (by decide : 62 ≤ 113) _ _ p u3_62 ud4_62 ut4_62 u4_62 colsGL hp hkGL uh4_62,
      mat_step (by decide : 62 ≤ 113) _ _ p u4_62 ud5_62 ut5_62 u5_62 cols0 hp hk0 uh5_62]
  exact ((root_correct p a u5_62 ok.weights ok.initial).trans uroot_62).trans (by decide +kernel)
end Q62

end ShrincsGolfCandidate.F5_2871.OccReplay8
