import ShrincsGolfCandidate.F5_2871.OccParams

set_option Elab.async false

namespace ShrincsGolfCandidate.F5_2871.OccReplay9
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

section Q63
private def s0_63 : Vec := f5Fixture 10 63 0
private theorem st_63_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_63.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_63_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_63.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_63_2 : rangeCheck 48 16 (fun z => fastStartOK z (s0_63.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_63_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_63.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_63_0 st_63_1
private theorem st_63_m_64 : rangeCheck 0 64 (fun z => fastStartOK z (s0_63.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 16 st_63_m_48 st_63_2
private def d1_63 : Vec := f5Fixture 11 63 1
private def t1_63 : Vec := f5Fixture 12 63 1
private def s1_63 : Vec := f5Fixture 10 63 1
private def f1_63 : Nat → Bool := streamI 63 p s0_63 d1_63 t1_63 s1_63 colsGL
private theorem c1_63_0 : rangeCheck 0 12 f1_63 = true := by decide +kernel
private theorem c1_63_1 : rangeCheck 12 12 f1_63 = true := by decide +kernel
private theorem c1_63_2 : rangeCheck 24 12 f1_63 = true := by decide +kernel
private theorem c1_63_3 : rangeCheck 36 12 f1_63 = true := by decide +kernel
private theorem c1_63_4 : rangeCheck 48 12 f1_63 = true := by decide +kernel
private theorem c1_63_5 : rangeCheck 60 4 f1_63 = true := by decide +kernel
private theorem c1_63_m_24 : rangeCheck 0 24 f1_63 = true := concatenate 0 12 12 c1_63_0 c1_63_1
private theorem c1_63_m_36 : rangeCheck 0 36 f1_63 = true := concatenate 0 24 12 c1_63_m_24 c1_63_2
private theorem c1_63_m_48 : rangeCheck 0 48 f1_63 = true := concatenate 0 36 12 c1_63_m_36 c1_63_3
private theorem c1_63_m_60 : rangeCheck 0 60 f1_63 = true := concatenate 0 48 12 c1_63_m_48 c1_63_4
private theorem c1_63_m_64 : rangeCheck 0 64 f1_63 = true := concatenate 0 60 4 c1_63_m_60 c1_63_5
private theorem h1_63 : StepInput 63 p s0_63 d1_63 t1_63 s1_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_63_m_64 (by omega) (by omega)
private def d2_63 : Vec := f5Fixture 11 63 2
private def t2_63 : Vec := f5Fixture 12 63 2
private def s2_63 : Vec := f5Fixture 10 63 2
private def f2_63 : Nat → Bool := streamI 63 p s1_63 d2_63 t2_63 s2_63 colsGL
private theorem c2_63_0 : rangeCheck 0 12 f2_63 = true := by decide +kernel
private theorem c2_63_1 : rangeCheck 12 12 f2_63 = true := by decide +kernel
private theorem c2_63_2 : rangeCheck 24 12 f2_63 = true := by decide +kernel
private theorem c2_63_3 : rangeCheck 36 12 f2_63 = true := by decide +kernel
private theorem c2_63_4 : rangeCheck 48 12 f2_63 = true := by decide +kernel
private theorem c2_63_5 : rangeCheck 60 4 f2_63 = true := by decide +kernel
private theorem c2_63_m_24 : rangeCheck 0 24 f2_63 = true := concatenate 0 12 12 c2_63_0 c2_63_1
private theorem c2_63_m_36 : rangeCheck 0 36 f2_63 = true := concatenate 0 24 12 c2_63_m_24 c2_63_2
private theorem c2_63_m_48 : rangeCheck 0 48 f2_63 = true := concatenate 0 36 12 c2_63_m_36 c2_63_3
private theorem c2_63_m_60 : rangeCheck 0 60 f2_63 = true := concatenate 0 48 12 c2_63_m_48 c2_63_4
private theorem c2_63_m_64 : rangeCheck 0 64 f2_63 = true := concatenate 0 60 4 c2_63_m_60 c2_63_5
private theorem h2_63 : StepInput 63 p s1_63 d2_63 t2_63 s2_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_63_m_64 (by omega) (by omega)
private def d3_63 : Vec := f5Fixture 11 63 3
private def t3_63 : Vec := f5Fixture 12 63 3
private def s3_63 : Vec := f5Fixture 10 63 3
private def f3_63 : Nat → Bool := streamI 63 p s2_63 d3_63 t3_63 s3_63 colsGL
private theorem c3_63_0 : rangeCheck 0 12 f3_63 = true := by decide +kernel
private theorem c3_63_1 : rangeCheck 12 12 f3_63 = true := by decide +kernel
private theorem c3_63_2 : rangeCheck 24 12 f3_63 = true := by decide +kernel
private theorem c3_63_3 : rangeCheck 36 12 f3_63 = true := by decide +kernel
private theorem c3_63_4 : rangeCheck 48 12 f3_63 = true := by decide +kernel
private theorem c3_63_5 : rangeCheck 60 4 f3_63 = true := by decide +kernel
private theorem c3_63_m_24 : rangeCheck 0 24 f3_63 = true := concatenate 0 12 12 c3_63_0 c3_63_1
private theorem c3_63_m_36 : rangeCheck 0 36 f3_63 = true := concatenate 0 24 12 c3_63_m_24 c3_63_2
private theorem c3_63_m_48 : rangeCheck 0 48 f3_63 = true := concatenate 0 36 12 c3_63_m_36 c3_63_3
private theorem c3_63_m_60 : rangeCheck 0 60 f3_63 = true := concatenate 0 48 12 c3_63_m_48 c3_63_4
private theorem c3_63_m_64 : rangeCheck 0 64 f3_63 = true := concatenate 0 60 4 c3_63_m_60 c3_63_5
private theorem h3_63 : StepInput 63 p s2_63 d3_63 t3_63 s3_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_63_m_64 (by omega) (by omega)
private def d4_63 : Vec := f5Fixture 11 63 4
private def t4_63 : Vec := f5Fixture 12 63 4
private def s4_63 : Vec := f5Fixture 10 63 4
private def f4_63 : Nat → Bool := streamI 63 p s3_63 d4_63 t4_63 s4_63 colsGL
private theorem c4_63_0 : rangeCheck 0 12 f4_63 = true := by decide +kernel
private theorem c4_63_1 : rangeCheck 12 12 f4_63 = true := by decide +kernel
private theorem c4_63_2 : rangeCheck 24 12 f4_63 = true := by decide +kernel
private theorem c4_63_3 : rangeCheck 36 12 f4_63 = true := by decide +kernel
private theorem c4_63_4 : rangeCheck 48 12 f4_63 = true := by decide +kernel
private theorem c4_63_5 : rangeCheck 60 4 f4_63 = true := by decide +kernel
private theorem c4_63_m_24 : rangeCheck 0 24 f4_63 = true := concatenate 0 12 12 c4_63_0 c4_63_1
private theorem c4_63_m_36 : rangeCheck 0 36 f4_63 = true := concatenate 0 24 12 c4_63_m_24 c4_63_2
private theorem c4_63_m_48 : rangeCheck 0 48 f4_63 = true := concatenate 0 36 12 c4_63_m_36 c4_63_3
private theorem c4_63_m_60 : rangeCheck 0 60 f4_63 = true := concatenate 0 48 12 c4_63_m_48 c4_63_4
private theorem c4_63_m_64 : rangeCheck 0 64 f4_63 = true := concatenate 0 60 4 c4_63_m_60 c4_63_5
private theorem h4_63 : StepInput 63 p s3_63 d4_63 t4_63 s4_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_63_m_64 (by omega) (by omega)
private def d5_63 : Vec := f5Fixture 11 63 5
private def t5_63 : Vec := f5Fixture 12 63 5
private def s5_63 : Vec := f5Fixture 10 63 5
private def f5_63 : Nat → Bool := streamI 63 p s4_63 d5_63 t5_63 s5_63 colsGL
private theorem c5_63_0 : rangeCheck 0 12 f5_63 = true := by decide +kernel
private theorem c5_63_1 : rangeCheck 12 12 f5_63 = true := by decide +kernel
private theorem c5_63_2 : rangeCheck 24 12 f5_63 = true := by decide +kernel
private theorem c5_63_3 : rangeCheck 36 12 f5_63 = true := by decide +kernel
private theorem c5_63_4 : rangeCheck 48 12 f5_63 = true := by decide +kernel
private theorem c5_63_5 : rangeCheck 60 4 f5_63 = true := by decide +kernel
private theorem c5_63_m_24 : rangeCheck 0 24 f5_63 = true := concatenate 0 12 12 c5_63_0 c5_63_1
private theorem c5_63_m_36 : rangeCheck 0 36 f5_63 = true := concatenate 0 24 12 c5_63_m_24 c5_63_2
private theorem c5_63_m_48 : rangeCheck 0 48 f5_63 = true := concatenate 0 36 12 c5_63_m_36 c5_63_3
private theorem c5_63_m_60 : rangeCheck 0 60 f5_63 = true := concatenate 0 48 12 c5_63_m_48 c5_63_4
private theorem c5_63_m_64 : rangeCheck 0 64 f5_63 = true := concatenate 0 60 4 c5_63_m_60 c5_63_5
private theorem h5_63 : StepInput 63 p s4_63 d5_63 t5_63 s5_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_63_m_64 (by omega) (by omega)
private def d6_63 : Vec := f5Fixture 11 63 6
private def t6_63 : Vec := f5Fixture 12 63 6
private def s6_63 : Vec := f5Fixture 10 63 6
private def f6_63 : Nat → Bool := streamI 63 p s5_63 d6_63 t6_63 s6_63 colsG
private theorem c6_63_0 : rangeCheck 0 12 f6_63 = true := by decide +kernel
private theorem c6_63_1 : rangeCheck 12 12 f6_63 = true := by decide +kernel
private theorem c6_63_2 : rangeCheck 24 12 f6_63 = true := by decide +kernel
private theorem c6_63_3 : rangeCheck 36 12 f6_63 = true := by decide +kernel
private theorem c6_63_4 : rangeCheck 48 12 f6_63 = true := by decide +kernel
private theorem c6_63_5 : rangeCheck 60 4 f6_63 = true := by decide +kernel
private theorem c6_63_m_24 : rangeCheck 0 24 f6_63 = true := concatenate 0 12 12 c6_63_0 c6_63_1
private theorem c6_63_m_36 : rangeCheck 0 36 f6_63 = true := concatenate 0 24 12 c6_63_m_24 c6_63_2
private theorem c6_63_m_48 : rangeCheck 0 48 f6_63 = true := concatenate 0 36 12 c6_63_m_36 c6_63_3
private theorem c6_63_m_60 : rangeCheck 0 60 f6_63 = true := concatenate 0 48 12 c6_63_m_48 c6_63_4
private theorem c6_63_m_64 : rangeCheck 0 64 f6_63 = true := concatenate 0 60 4 c6_63_m_60 c6_63_5
private theorem h6_63 : StepInput 63 p s5_63 d6_63 t6_63 s6_63 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_63_m_64 (by omega) (by omega)
private def d7_63 : Vec := f5Fixture 11 63 7
private def t7_63 : Vec := f5Fixture 12 63 7
private def s7_63 : Vec := f5Fixture 10 63 7
private def f7_63 : Nat → Bool := streamI 63 p s6_63 d7_63 t7_63 s7_63 colsGL
private theorem c7_63_0 : rangeCheck 0 12 f7_63 = true := by decide +kernel
private theorem c7_63_1 : rangeCheck 12 12 f7_63 = true := by decide +kernel
private theorem c7_63_2 : rangeCheck 24 12 f7_63 = true := by decide +kernel
private theorem c7_63_3 : rangeCheck 36 12 f7_63 = true := by decide +kernel
private theorem c7_63_4 : rangeCheck 48 12 f7_63 = true := by decide +kernel
private theorem c7_63_5 : rangeCheck 60 4 f7_63 = true := by decide +kernel
private theorem c7_63_m_24 : rangeCheck 0 24 f7_63 = true := concatenate 0 12 12 c7_63_0 c7_63_1
private theorem c7_63_m_36 : rangeCheck 0 36 f7_63 = true := concatenate 0 24 12 c7_63_m_24 c7_63_2
private theorem c7_63_m_48 : rangeCheck 0 48 f7_63 = true := concatenate 0 36 12 c7_63_m_36 c7_63_3
private theorem c7_63_m_60 : rangeCheck 0 60 f7_63 = true := concatenate 0 48 12 c7_63_m_48 c7_63_4
private theorem c7_63_m_64 : rangeCheck 0 64 f7_63 = true := concatenate 0 60 4 c7_63_m_60 c7_63_5
private theorem h7_63 : StepInput 63 p s6_63 d7_63 t7_63 s7_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_63_m_64 (by omega) (by omega)
private def d8_63 : Vec := f5Fixture 11 63 8
private def t8_63 : Vec := f5Fixture 12 63 8
private def s8_63 : Vec := f5Fixture 10 63 8
private def f8_63 : Nat → Bool := streamI 63 p s7_63 d8_63 t8_63 s8_63 colsGL
private theorem c8_63_0 : rangeCheck 0 12 f8_63 = true := by decide +kernel
private theorem c8_63_1 : rangeCheck 12 12 f8_63 = true := by decide +kernel
private theorem c8_63_2 : rangeCheck 24 12 f8_63 = true := by decide +kernel
private theorem c8_63_3 : rangeCheck 36 12 f8_63 = true := by decide +kernel
private theorem c8_63_4 : rangeCheck 48 12 f8_63 = true := by decide +kernel
private theorem c8_63_5 : rangeCheck 60 4 f8_63 = true := by decide +kernel
private theorem c8_63_m_24 : rangeCheck 0 24 f8_63 = true := concatenate 0 12 12 c8_63_0 c8_63_1
private theorem c8_63_m_36 : rangeCheck 0 36 f8_63 = true := concatenate 0 24 12 c8_63_m_24 c8_63_2
private theorem c8_63_m_48 : rangeCheck 0 48 f8_63 = true := concatenate 0 36 12 c8_63_m_36 c8_63_3
private theorem c8_63_m_60 : rangeCheck 0 60 f8_63 = true := concatenate 0 48 12 c8_63_m_48 c8_63_4
private theorem c8_63_m_64 : rangeCheck 0 64 f8_63 = true := concatenate 0 60 4 c8_63_m_60 c8_63_5
private theorem h8_63 : StepInput 63 p s7_63 d8_63 t8_63 s8_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_63_m_64 (by omega) (by omega)
private def d9_63 : Vec := f5Fixture 11 63 9
private def t9_63 : Vec := f5Fixture 12 63 9
private def s9_63 : Vec := f5Fixture 10 63 9
private def f9_63 : Nat → Bool := streamI 63 p s8_63 d9_63 t9_63 s9_63 colsGL
private theorem c9_63_0 : rangeCheck 0 12 f9_63 = true := by decide +kernel
private theorem c9_63_1 : rangeCheck 12 12 f9_63 = true := by decide +kernel
private theorem c9_63_2 : rangeCheck 24 12 f9_63 = true := by decide +kernel
private theorem c9_63_3 : rangeCheck 36 12 f9_63 = true := by decide +kernel
private theorem c9_63_4 : rangeCheck 48 12 f9_63 = true := by decide +kernel
private theorem c9_63_5 : rangeCheck 60 4 f9_63 = true := by decide +kernel
private theorem c9_63_m_24 : rangeCheck 0 24 f9_63 = true := concatenate 0 12 12 c9_63_0 c9_63_1
private theorem c9_63_m_36 : rangeCheck 0 36 f9_63 = true := concatenate 0 24 12 c9_63_m_24 c9_63_2
private theorem c9_63_m_48 : rangeCheck 0 48 f9_63 = true := concatenate 0 36 12 c9_63_m_36 c9_63_3
private theorem c9_63_m_60 : rangeCheck 0 60 f9_63 = true := concatenate 0 48 12 c9_63_m_48 c9_63_4
private theorem c9_63_m_64 : rangeCheck 0 64 f9_63 = true := concatenate 0 60 4 c9_63_m_60 c9_63_5
private theorem h9_63 : StepInput 63 p s8_63 d9_63 t9_63 s9_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_63_m_64 (by omega) (by omega)
private def d10_63 : Vec := f5Fixture 11 63 10
private def t10_63 : Vec := f5Fixture 12 63 10
private def s10_63 : Vec := f5Fixture 10 63 10
private def f10_63 : Nat → Bool := streamI 63 p s9_63 d10_63 t10_63 s10_63 colsGL
private theorem c10_63_0 : rangeCheck 0 12 f10_63 = true := by decide +kernel
private theorem c10_63_1 : rangeCheck 12 12 f10_63 = true := by decide +kernel
private theorem c10_63_2 : rangeCheck 24 12 f10_63 = true := by decide +kernel
private theorem c10_63_3 : rangeCheck 36 12 f10_63 = true := by decide +kernel
private theorem c10_63_4 : rangeCheck 48 12 f10_63 = true := by decide +kernel
private theorem c10_63_5 : rangeCheck 60 4 f10_63 = true := by decide +kernel
private theorem c10_63_m_24 : rangeCheck 0 24 f10_63 = true := concatenate 0 12 12 c10_63_0 c10_63_1
private theorem c10_63_m_36 : rangeCheck 0 36 f10_63 = true := concatenate 0 24 12 c10_63_m_24 c10_63_2
private theorem c10_63_m_48 : rangeCheck 0 48 f10_63 = true := concatenate 0 36 12 c10_63_m_36 c10_63_3
private theorem c10_63_m_60 : rangeCheck 0 60 f10_63 = true := concatenate 0 48 12 c10_63_m_48 c10_63_4
private theorem c10_63_m_64 : rangeCheck 0 64 f10_63 = true := concatenate 0 60 4 c10_63_m_60 c10_63_5
private theorem h10_63 : StepInput 63 p s9_63 d10_63 t10_63 s10_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_63_m_64 (by omega) (by omega)
private def d11_63 : Vec := f5Fixture 11 63 11
private def t11_63 : Vec := f5Fixture 12 63 11
private def s11_63 : Vec := f5Fixture 10 63 11
private def f11_63 : Nat → Bool := streamI 63 p s10_63 d11_63 t11_63 s11_63 cols0
private theorem c11_63_0 : rangeCheck 0 12 f11_63 = true := by decide +kernel
private theorem c11_63_1 : rangeCheck 12 12 f11_63 = true := by decide +kernel
private theorem c11_63_2 : rangeCheck 24 12 f11_63 = true := by decide +kernel
private theorem c11_63_3 : rangeCheck 36 12 f11_63 = true := by decide +kernel
private theorem c11_63_4 : rangeCheck 48 12 f11_63 = true := by decide +kernel
private theorem c11_63_5 : rangeCheck 60 4 f11_63 = true := by decide +kernel
private theorem c11_63_m_24 : rangeCheck 0 24 f11_63 = true := concatenate 0 12 12 c11_63_0 c11_63_1
private theorem c11_63_m_36 : rangeCheck 0 36 f11_63 = true := concatenate 0 24 12 c11_63_m_24 c11_63_2
private theorem c11_63_m_48 : rangeCheck 0 48 f11_63 = true := concatenate 0 36 12 c11_63_m_36 c11_63_3
private theorem c11_63_m_60 : rangeCheck 0 60 f11_63 = true := concatenate 0 48 12 c11_63_m_48 c11_63_4
private theorem c11_63_m_64 : rangeCheck 0 64 f11_63 = true := concatenate 0 60 4 c11_63_m_60 c11_63_5
private theorem h11_63 : StepInput 63 p s10_63 d11_63 t11_63 s11_63 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_63_m_64 (by omega) (by omega)
private def sums_63 : Vec := f5Fixture 13 63 0
private theorem rr_63_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_63 sums_63) = true := by decide +kernel
private theorem rr_63_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_63 sums_63) = true := by decide +kernel
private theorem rr_63_2 : rangeCheck 48 16 (fun z => rootRowOK z a s11_63 sums_63) = true := by decide +kernel
private theorem rr_63_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_63 sums_63) = true := concatenate 0 24 24 rr_63_0 rr_63_1
private theorem rr_63_m_64 : rangeCheck 0 64 (fun z => rootRowOK z a s11_63 sums_63) = true := concatenate 0 48 16 rr_63_m_48 rr_63_2
private theorem root_63 : rootRaw 63 p a s11_63 = 6446650258504435443411021338124191336413876 := by
  rw [root_rows 63 p a s11_63 sums_63 (fun z hz => checked_range rr_63_m_64 (by omega) (by omega))]; decide +kernel
private theorem rm_63_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_63.getD z 0)) = true := by decide +kernel
private theorem rm_63_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_63.getD z 0)) = true := by decide +kernel
private theorem rm_63_2 : rangeCheck 48 16 (fun z => rowMaxOK z (s5_63.getD z 0)) = true := by decide +kernel
private theorem rm_63_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_63.getD z 0)) = true := concatenate 0 24 24 rm_63_0 rm_63_1
private theorem rm_63_m_64 : rangeCheck 0 64 (fun z => rowMaxOK z (s5_63.getD z 0)) = true := concatenate 0 48 16 rm_63_m_48 rm_63_2
private theorem lo6val_63 : lower6Raw 63 p s5_63 = f5PredLo6 63 := by decide +kernel
private theorem state5_63 : f5State5 63 = matrix 63 s5_63 := by
  have ok := setup67.down (by decide : 63 ≤ 67)
  have hp : WeightsCorrect 63 (bins 16 63) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 63 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 63 s0_63 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_63_m_64 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 63 ≤ 113) _ _ p s0_63 d1_63 t1_63 s1_63 colsGL hp hkGL h1_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s1_63 d2_63 t2_63 s2_63 colsGL hp hkGL h2_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s2_63 d3_63 t3_63 s3_63 colsGL hp hkGL h3_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s3_63 d4_63 t4_63 s4_63 colsGL hp hkGL h4_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s4_63 d5_63 t5_63 s5_63 colsGL hp hkGL h5_63]
theorem lower6_63 (pick : Nat → Nat) (hpick : ∀ z ≤ 63, pick z ≤ z) :
    round (sum (63 + 1) fun z => read (bins 16 63) 63 z * read (f5State5 63) z (pick z)) ≤ f5PredLo6 63 := by
  have ok := setup67.down (by decide : 63 ≤ 67)
  rw [state5_63]
  exact (lower6_bound p s5_63 ok.weights (fun z hz => checked_range rm_63_m_64 (by omega) (by omega)) pick hpick).trans_eq lo6val_63
theorem replay_63 : f5Inside 63 = f5Predicted 63 := by
  have ok := setup67.down (by decide : 63 ≤ 67)
  have hp : WeightsCorrect 63 (bins 16 63) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 63 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 63 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 63 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_63]
  rw [mat_step (by decide : 63 ≤ 113) _ _ p s5_63 d6_63 t6_63 s6_63 colsG hp hkG h6_63]; simp only [iterate]
  rw [mat_step (by decide : 63 ≤ 113) _ _ p s6_63 d7_63 t7_63 s7_63 colsGL hp hkGL h7_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s7_63 d8_63 t8_63 s8_63 colsGL hp hkGL h8_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s8_63 d9_63 t9_63 s9_63 colsGL hp hkGL h9_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s9_63 d10_63 t10_63 s10_63 colsGL hp hkGL h10_63,
      mat_step (by decide : 63 ≤ 113) _ _ p s10_63 d11_63 t11_63 s11_63 cols0 hp hk0 h11_63]
  exact ((root_correct p a s11_63 ok.weights ok.initial).trans root_63).trans (by decide +kernel)
private def u0_63 : Vec := f5Fixture 14 63 0
private theorem ust_63_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_63.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_63_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_63.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_63_2 : rangeCheck 48 16 (fun z => fastStartOK z (u0_63.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_63_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_63.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_63_0 ust_63_1
private theorem ust_63_m_64 : rangeCheck 0 64 (fun z => fastStartOK z (u0_63.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 16 ust_63_m_48 ust_63_2
private def ud1_63 : Vec := f5Fixture 15 63 1
private def ut1_63 : Vec := f5Fixture 16 63 1
private def u1_63 : Vec := f5Fixture 14 63 1
private def uf1_63 : Nat → Bool := streamI 63 p u0_63 ud1_63 ut1_63 u1_63 colsGL
private theorem uc1_63_0 : rangeCheck 0 12 uf1_63 = true := by decide +kernel
private theorem uc1_63_1 : rangeCheck 12 12 uf1_63 = true := by decide +kernel
private theorem uc1_63_2 : rangeCheck 24 12 uf1_63 = true := by decide +kernel
private theorem uc1_63_3 : rangeCheck 36 12 uf1_63 = true := by decide +kernel
private theorem uc1_63_4 : rangeCheck 48 12 uf1_63 = true := by decide +kernel
private theorem uc1_63_5 : rangeCheck 60 4 uf1_63 = true := by decide +kernel
private theorem uc1_63_m_24 : rangeCheck 0 24 uf1_63 = true := concatenate 0 12 12 uc1_63_0 uc1_63_1
private theorem uc1_63_m_36 : rangeCheck 0 36 uf1_63 = true := concatenate 0 24 12 uc1_63_m_24 uc1_63_2
private theorem uc1_63_m_48 : rangeCheck 0 48 uf1_63 = true := concatenate 0 36 12 uc1_63_m_36 uc1_63_3
private theorem uc1_63_m_60 : rangeCheck 0 60 uf1_63 = true := concatenate 0 48 12 uc1_63_m_48 uc1_63_4
private theorem uc1_63_m_64 : rangeCheck 0 64 uf1_63 = true := concatenate 0 60 4 uc1_63_m_60 uc1_63_5
private theorem uh1_63 : StepInput 63 p u0_63 ud1_63 ut1_63 u1_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_63_m_64 (by omega) (by omega)
private def ud2_63 : Vec := f5Fixture 15 63 2
private def ut2_63 : Vec := f5Fixture 16 63 2
private def u2_63 : Vec := f5Fixture 14 63 2
private def uf2_63 : Nat → Bool := streamI 63 p u1_63 ud2_63 ut2_63 u2_63 colsGL
private theorem uc2_63_0 : rangeCheck 0 12 uf2_63 = true := by decide +kernel
private theorem uc2_63_1 : rangeCheck 12 12 uf2_63 = true := by decide +kernel
private theorem uc2_63_2 : rangeCheck 24 12 uf2_63 = true := by decide +kernel
private theorem uc2_63_3 : rangeCheck 36 12 uf2_63 = true := by decide +kernel
private theorem uc2_63_4 : rangeCheck 48 12 uf2_63 = true := by decide +kernel
private theorem uc2_63_5 : rangeCheck 60 4 uf2_63 = true := by decide +kernel
private theorem uc2_63_m_24 : rangeCheck 0 24 uf2_63 = true := concatenate 0 12 12 uc2_63_0 uc2_63_1
private theorem uc2_63_m_36 : rangeCheck 0 36 uf2_63 = true := concatenate 0 24 12 uc2_63_m_24 uc2_63_2
private theorem uc2_63_m_48 : rangeCheck 0 48 uf2_63 = true := concatenate 0 36 12 uc2_63_m_36 uc2_63_3
private theorem uc2_63_m_60 : rangeCheck 0 60 uf2_63 = true := concatenate 0 48 12 uc2_63_m_48 uc2_63_4
private theorem uc2_63_m_64 : rangeCheck 0 64 uf2_63 = true := concatenate 0 60 4 uc2_63_m_60 uc2_63_5
private theorem uh2_63 : StepInput 63 p u1_63 ud2_63 ut2_63 u2_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_63_m_64 (by omega) (by omega)
private def ud3_63 : Vec := f5Fixture 15 63 3
private def ut3_63 : Vec := f5Fixture 16 63 3
private def u3_63 : Vec := f5Fixture 14 63 3
private def uf3_63 : Nat → Bool := streamI 63 p u2_63 ud3_63 ut3_63 u3_63 colsGL
private theorem uc3_63_0 : rangeCheck 0 12 uf3_63 = true := by decide +kernel
private theorem uc3_63_1 : rangeCheck 12 12 uf3_63 = true := by decide +kernel
private theorem uc3_63_2 : rangeCheck 24 12 uf3_63 = true := by decide +kernel
private theorem uc3_63_3 : rangeCheck 36 12 uf3_63 = true := by decide +kernel
private theorem uc3_63_4 : rangeCheck 48 12 uf3_63 = true := by decide +kernel
private theorem uc3_63_5 : rangeCheck 60 4 uf3_63 = true := by decide +kernel
private theorem uc3_63_m_24 : rangeCheck 0 24 uf3_63 = true := concatenate 0 12 12 uc3_63_0 uc3_63_1
private theorem uc3_63_m_36 : rangeCheck 0 36 uf3_63 = true := concatenate 0 24 12 uc3_63_m_24 uc3_63_2
private theorem uc3_63_m_48 : rangeCheck 0 48 uf3_63 = true := concatenate 0 36 12 uc3_63_m_36 uc3_63_3
private theorem uc3_63_m_60 : rangeCheck 0 60 uf3_63 = true := concatenate 0 48 12 uc3_63_m_48 uc3_63_4
private theorem uc3_63_m_64 : rangeCheck 0 64 uf3_63 = true := concatenate 0 60 4 uc3_63_m_60 uc3_63_5
private theorem uh3_63 : StepInput 63 p u2_63 ud3_63 ut3_63 u3_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_63_m_64 (by omega) (by omega)
private def ud4_63 : Vec := f5Fixture 15 63 4
private def ut4_63 : Vec := f5Fixture 16 63 4
private def u4_63 : Vec := f5Fixture 14 63 4
private def uf4_63 : Nat → Bool := streamI 63 p u3_63 ud4_63 ut4_63 u4_63 colsGL
private theorem uc4_63_0 : rangeCheck 0 12 uf4_63 = true := by decide +kernel
private theorem uc4_63_1 : rangeCheck 12 12 uf4_63 = true := by decide +kernel
private theorem uc4_63_2 : rangeCheck 24 12 uf4_63 = true := by decide +kernel
private theorem uc4_63_3 : rangeCheck 36 12 uf4_63 = true := by decide +kernel
private theorem uc4_63_4 : rangeCheck 48 12 uf4_63 = true := by decide +kernel
private theorem uc4_63_5 : rangeCheck 60 4 uf4_63 = true := by decide +kernel
private theorem uc4_63_m_24 : rangeCheck 0 24 uf4_63 = true := concatenate 0 12 12 uc4_63_0 uc4_63_1
private theorem uc4_63_m_36 : rangeCheck 0 36 uf4_63 = true := concatenate 0 24 12 uc4_63_m_24 uc4_63_2
private theorem uc4_63_m_48 : rangeCheck 0 48 uf4_63 = true := concatenate 0 36 12 uc4_63_m_36 uc4_63_3
private theorem uc4_63_m_60 : rangeCheck 0 60 uf4_63 = true := concatenate 0 48 12 uc4_63_m_48 uc4_63_4
private theorem uc4_63_m_64 : rangeCheck 0 64 uf4_63 = true := concatenate 0 60 4 uc4_63_m_60 uc4_63_5
private theorem uh4_63 : StepInput 63 p u3_63 ud4_63 ut4_63 u4_63 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_63_m_64 (by omega) (by omega)
private def ud5_63 : Vec := f5Fixture 15 63 5
private def ut5_63 : Vec := f5Fixture 16 63 5
private def u5_63 : Vec := f5Fixture 14 63 5
private def uf5_63 : Nat → Bool := streamI 63 p u4_63 ud5_63 ut5_63 u5_63 cols0
private theorem uc5_63_0 : rangeCheck 0 12 uf5_63 = true := by decide +kernel
private theorem uc5_63_1 : rangeCheck 12 12 uf5_63 = true := by decide +kernel
private theorem uc5_63_2 : rangeCheck 24 12 uf5_63 = true := by decide +kernel
private theorem uc5_63_3 : rangeCheck 36 12 uf5_63 = true := by decide +kernel
private theorem uc5_63_4 : rangeCheck 48 12 uf5_63 = true := by decide +kernel
private theorem uc5_63_5 : rangeCheck 60 4 uf5_63 = true := by decide +kernel
private theorem uc5_63_m_24 : rangeCheck 0 24 uf5_63 = true := concatenate 0 12 12 uc5_63_0 uc5_63_1
private theorem uc5_63_m_36 : rangeCheck 0 36 uf5_63 = true := concatenate 0 24 12 uc5_63_m_24 uc5_63_2
private theorem uc5_63_m_48 : rangeCheck 0 48 uf5_63 = true := concatenate 0 36 12 uc5_63_m_36 uc5_63_3
private theorem uc5_63_m_60 : rangeCheck 0 60 uf5_63 = true := concatenate 0 48 12 uc5_63_m_48 uc5_63_4
private theorem uc5_63_m_64 : rangeCheck 0 64 uf5_63 = true := concatenate 0 60 4 uc5_63_m_60 uc5_63_5
private theorem uh5_63 : StepInput 63 p u4_63 ud5_63 ut5_63 u5_63 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_63_m_64 (by omega) (by omega)
private def usums_63 : Vec := f5Fixture 17 63 0
private theorem urr_63_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_63 usums_63) = true := by decide +kernel
private theorem urr_63_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_63 usums_63) = true := by decide +kernel
private theorem urr_63_2 : rangeCheck 48 16 (fun z => rootRowOK z a u5_63 usums_63) = true := by decide +kernel
private theorem urr_63_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_63 usums_63) = true := concatenate 0 24 24 urr_63_0 urr_63_1
private theorem urr_63_m_64 : rangeCheck 0 64 (fun z => rootRowOK z a u5_63 usums_63) = true := concatenate 0 48 16 urr_63_m_48 urr_63_2
private theorem uroot_63 : rootRaw 63 p a u5_63 = 11982449858516954754686739863475680292660746197138569583 := by
  rw [root_rows 63 p a u5_63 usums_63 (fun z hz => checked_range urr_63_m_64 (by omega) (by omega))]; decide +kernel
theorem upper6_63 : f5InUpper6 63 = f5PredUp6 63 := by
  have ok := setup67.down (by decide : 63 ≤ 67)
  have hp : WeightsCorrect 63 (bins 16 63) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 63 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 63 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 63 u0_63 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_63_m_64 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 63 ≤ 113) _ _ p u0_63 ud1_63 ut1_63 u1_63 colsGL hp hkGL uh1_63,
      mat_step (by decide : 63 ≤ 113) _ _ p u1_63 ud2_63 ut2_63 u2_63 colsGL hp hkGL uh2_63,
      mat_step (by decide : 63 ≤ 113) _ _ p u2_63 ud3_63 ut3_63 u3_63 colsGL hp hkGL uh3_63,
      mat_step (by decide : 63 ≤ 113) _ _ p u3_63 ud4_63 ut4_63 u4_63 colsGL hp hkGL uh4_63,
      mat_step (by decide : 63 ≤ 113) _ _ p u4_63 ud5_63 ut5_63 u5_63 cols0 hp hk0 uh5_63]
  exact ((root_correct p a u5_63 ok.weights ok.initial).trans uroot_63).trans (by decide +kernel)
end Q63

section Q64
private def s0_64 : Vec := f5Fixture 10 64 0
private theorem st_64_0 : rangeCheck 0 24 (fun z => fastStartOK z (s0_64.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_64_1 : rangeCheck 24 24 (fun z => fastStartOK z (s0_64.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_64_2 : rangeCheck 48 17 (fun z => fastStartOK z (s0_64.getD z 0) (endsL.getD 0 0)) = true := by decide +kernel
private theorem st_64_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (s0_64.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 24 24 st_64_0 st_64_1
private theorem st_64_m_65 : rangeCheck 0 65 (fun z => fastStartOK z (s0_64.getD z 0) (endsL.getD 0 0)) = true := concatenate 0 48 17 st_64_m_48 st_64_2
private def d1_64 : Vec := f5Fixture 11 64 1
private def t1_64 : Vec := f5Fixture 12 64 1
private def s1_64 : Vec := f5Fixture 10 64 1
private def f1_64 : Nat → Bool := streamI 64 p s0_64 d1_64 t1_64 s1_64 colsGL
private theorem c1_64_0 : rangeCheck 0 12 f1_64 = true := by decide +kernel
private theorem c1_64_1 : rangeCheck 12 12 f1_64 = true := by decide +kernel
private theorem c1_64_2 : rangeCheck 24 12 f1_64 = true := by decide +kernel
private theorem c1_64_3 : rangeCheck 36 12 f1_64 = true := by decide +kernel
private theorem c1_64_4 : rangeCheck 48 12 f1_64 = true := by decide +kernel
private theorem c1_64_5 : rangeCheck 60 5 f1_64 = true := by decide +kernel
private theorem c1_64_m_24 : rangeCheck 0 24 f1_64 = true := concatenate 0 12 12 c1_64_0 c1_64_1
private theorem c1_64_m_36 : rangeCheck 0 36 f1_64 = true := concatenate 0 24 12 c1_64_m_24 c1_64_2
private theorem c1_64_m_48 : rangeCheck 0 48 f1_64 = true := concatenate 0 36 12 c1_64_m_36 c1_64_3
private theorem c1_64_m_60 : rangeCheck 0 60 f1_64 = true := concatenate 0 48 12 c1_64_m_48 c1_64_4
private theorem c1_64_m_65 : rangeCheck 0 65 f1_64 = true := concatenate 0 60 5 c1_64_m_60 c1_64_5
private theorem h1_64 : StepInput 64 p s0_64 d1_64 t1_64 s1_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c1_64_m_65 (by omega) (by omega)
private def d2_64 : Vec := f5Fixture 11 64 2
private def t2_64 : Vec := f5Fixture 12 64 2
private def s2_64 : Vec := f5Fixture 10 64 2
private def f2_64 : Nat → Bool := streamI 64 p s1_64 d2_64 t2_64 s2_64 colsGL
private theorem c2_64_0 : rangeCheck 0 12 f2_64 = true := by decide +kernel
private theorem c2_64_1 : rangeCheck 12 12 f2_64 = true := by decide +kernel
private theorem c2_64_2 : rangeCheck 24 12 f2_64 = true := by decide +kernel
private theorem c2_64_3 : rangeCheck 36 12 f2_64 = true := by decide +kernel
private theorem c2_64_4 : rangeCheck 48 12 f2_64 = true := by decide +kernel
private theorem c2_64_5 : rangeCheck 60 5 f2_64 = true := by decide +kernel
private theorem c2_64_m_24 : rangeCheck 0 24 f2_64 = true := concatenate 0 12 12 c2_64_0 c2_64_1
private theorem c2_64_m_36 : rangeCheck 0 36 f2_64 = true := concatenate 0 24 12 c2_64_m_24 c2_64_2
private theorem c2_64_m_48 : rangeCheck 0 48 f2_64 = true := concatenate 0 36 12 c2_64_m_36 c2_64_3
private theorem c2_64_m_60 : rangeCheck 0 60 f2_64 = true := concatenate 0 48 12 c2_64_m_48 c2_64_4
private theorem c2_64_m_65 : rangeCheck 0 65 f2_64 = true := concatenate 0 60 5 c2_64_m_60 c2_64_5
private theorem h2_64 : StepInput 64 p s1_64 d2_64 t2_64 s2_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c2_64_m_65 (by omega) (by omega)
private def d3_64 : Vec := f5Fixture 11 64 3
private def t3_64 : Vec := f5Fixture 12 64 3
private def s3_64 : Vec := f5Fixture 10 64 3
private def f3_64 : Nat → Bool := streamI 64 p s2_64 d3_64 t3_64 s3_64 colsGL
private theorem c3_64_0 : rangeCheck 0 12 f3_64 = true := by decide +kernel
private theorem c3_64_1 : rangeCheck 12 12 f3_64 = true := by decide +kernel
private theorem c3_64_2 : rangeCheck 24 12 f3_64 = true := by decide +kernel
private theorem c3_64_3 : rangeCheck 36 12 f3_64 = true := by decide +kernel
private theorem c3_64_4 : rangeCheck 48 12 f3_64 = true := by decide +kernel
private theorem c3_64_5 : rangeCheck 60 5 f3_64 = true := by decide +kernel
private theorem c3_64_m_24 : rangeCheck 0 24 f3_64 = true := concatenate 0 12 12 c3_64_0 c3_64_1
private theorem c3_64_m_36 : rangeCheck 0 36 f3_64 = true := concatenate 0 24 12 c3_64_m_24 c3_64_2
private theorem c3_64_m_48 : rangeCheck 0 48 f3_64 = true := concatenate 0 36 12 c3_64_m_36 c3_64_3
private theorem c3_64_m_60 : rangeCheck 0 60 f3_64 = true := concatenate 0 48 12 c3_64_m_48 c3_64_4
private theorem c3_64_m_65 : rangeCheck 0 65 f3_64 = true := concatenate 0 60 5 c3_64_m_60 c3_64_5
private theorem h3_64 : StepInput 64 p s2_64 d3_64 t3_64 s3_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c3_64_m_65 (by omega) (by omega)
private def d4_64 : Vec := f5Fixture 11 64 4
private def t4_64 : Vec := f5Fixture 12 64 4
private def s4_64 : Vec := f5Fixture 10 64 4
private def f4_64 : Nat → Bool := streamI 64 p s3_64 d4_64 t4_64 s4_64 colsGL
private theorem c4_64_0 : rangeCheck 0 12 f4_64 = true := by decide +kernel
private theorem c4_64_1 : rangeCheck 12 12 f4_64 = true := by decide +kernel
private theorem c4_64_2 : rangeCheck 24 12 f4_64 = true := by decide +kernel
private theorem c4_64_3 : rangeCheck 36 12 f4_64 = true := by decide +kernel
private theorem c4_64_4 : rangeCheck 48 12 f4_64 = true := by decide +kernel
private theorem c4_64_5 : rangeCheck 60 5 f4_64 = true := by decide +kernel
private theorem c4_64_m_24 : rangeCheck 0 24 f4_64 = true := concatenate 0 12 12 c4_64_0 c4_64_1
private theorem c4_64_m_36 : rangeCheck 0 36 f4_64 = true := concatenate 0 24 12 c4_64_m_24 c4_64_2
private theorem c4_64_m_48 : rangeCheck 0 48 f4_64 = true := concatenate 0 36 12 c4_64_m_36 c4_64_3
private theorem c4_64_m_60 : rangeCheck 0 60 f4_64 = true := concatenate 0 48 12 c4_64_m_48 c4_64_4
private theorem c4_64_m_65 : rangeCheck 0 65 f4_64 = true := concatenate 0 60 5 c4_64_m_60 c4_64_5
private theorem h4_64 : StepInput 64 p s3_64 d4_64 t4_64 s4_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c4_64_m_65 (by omega) (by omega)
private def d5_64 : Vec := f5Fixture 11 64 5
private def t5_64 : Vec := f5Fixture 12 64 5
private def s5_64 : Vec := f5Fixture 10 64 5
private def f5_64 : Nat → Bool := streamI 64 p s4_64 d5_64 t5_64 s5_64 colsGL
private theorem c5_64_0 : rangeCheck 0 12 f5_64 = true := by decide +kernel
private theorem c5_64_1 : rangeCheck 12 12 f5_64 = true := by decide +kernel
private theorem c5_64_2 : rangeCheck 24 12 f5_64 = true := by decide +kernel
private theorem c5_64_3 : rangeCheck 36 12 f5_64 = true := by decide +kernel
private theorem c5_64_4 : rangeCheck 48 12 f5_64 = true := by decide +kernel
private theorem c5_64_5 : rangeCheck 60 5 f5_64 = true := by decide +kernel
private theorem c5_64_m_24 : rangeCheck 0 24 f5_64 = true := concatenate 0 12 12 c5_64_0 c5_64_1
private theorem c5_64_m_36 : rangeCheck 0 36 f5_64 = true := concatenate 0 24 12 c5_64_m_24 c5_64_2
private theorem c5_64_m_48 : rangeCheck 0 48 f5_64 = true := concatenate 0 36 12 c5_64_m_36 c5_64_3
private theorem c5_64_m_60 : rangeCheck 0 60 f5_64 = true := concatenate 0 48 12 c5_64_m_48 c5_64_4
private theorem c5_64_m_65 : rangeCheck 0 65 f5_64 = true := concatenate 0 60 5 c5_64_m_60 c5_64_5
private theorem h5_64 : StepInput 64 p s4_64 d5_64 t5_64 s5_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c5_64_m_65 (by omega) (by omega)
private def d6_64 : Vec := f5Fixture 11 64 6
private def t6_64 : Vec := f5Fixture 12 64 6
private def s6_64 : Vec := f5Fixture 10 64 6
private def f6_64 : Nat → Bool := streamI 64 p s5_64 d6_64 t6_64 s6_64 colsG
private theorem c6_64_0 : rangeCheck 0 12 f6_64 = true := by decide +kernel
private theorem c6_64_1 : rangeCheck 12 12 f6_64 = true := by decide +kernel
private theorem c6_64_2 : rangeCheck 24 12 f6_64 = true := by decide +kernel
private theorem c6_64_3 : rangeCheck 36 12 f6_64 = true := by decide +kernel
private theorem c6_64_4 : rangeCheck 48 12 f6_64 = true := by decide +kernel
private theorem c6_64_5 : rangeCheck 60 5 f6_64 = true := by decide +kernel
private theorem c6_64_m_24 : rangeCheck 0 24 f6_64 = true := concatenate 0 12 12 c6_64_0 c6_64_1
private theorem c6_64_m_36 : rangeCheck 0 36 f6_64 = true := concatenate 0 24 12 c6_64_m_24 c6_64_2
private theorem c6_64_m_48 : rangeCheck 0 48 f6_64 = true := concatenate 0 36 12 c6_64_m_36 c6_64_3
private theorem c6_64_m_60 : rangeCheck 0 60 f6_64 = true := concatenate 0 48 12 c6_64_m_48 c6_64_4
private theorem c6_64_m_65 : rangeCheck 0 65 f6_64 = true := concatenate 0 60 5 c6_64_m_60 c6_64_5
private theorem h6_64 : StepInput 64 p s5_64 d6_64 t6_64 s6_64 colsG := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c6_64_m_65 (by omega) (by omega)
private def d7_64 : Vec := f5Fixture 11 64 7
private def t7_64 : Vec := f5Fixture 12 64 7
private def s7_64 : Vec := f5Fixture 10 64 7
private def f7_64 : Nat → Bool := streamI 64 p s6_64 d7_64 t7_64 s7_64 colsGL
private theorem c7_64_0 : rangeCheck 0 12 f7_64 = true := by decide +kernel
private theorem c7_64_1 : rangeCheck 12 12 f7_64 = true := by decide +kernel
private theorem c7_64_2 : rangeCheck 24 12 f7_64 = true := by decide +kernel
private theorem c7_64_3 : rangeCheck 36 12 f7_64 = true := by decide +kernel
private theorem c7_64_4 : rangeCheck 48 12 f7_64 = true := by decide +kernel
private theorem c7_64_5 : rangeCheck 60 5 f7_64 = true := by decide +kernel
private theorem c7_64_m_24 : rangeCheck 0 24 f7_64 = true := concatenate 0 12 12 c7_64_0 c7_64_1
private theorem c7_64_m_36 : rangeCheck 0 36 f7_64 = true := concatenate 0 24 12 c7_64_m_24 c7_64_2
private theorem c7_64_m_48 : rangeCheck 0 48 f7_64 = true := concatenate 0 36 12 c7_64_m_36 c7_64_3
private theorem c7_64_m_60 : rangeCheck 0 60 f7_64 = true := concatenate 0 48 12 c7_64_m_48 c7_64_4
private theorem c7_64_m_65 : rangeCheck 0 65 f7_64 = true := concatenate 0 60 5 c7_64_m_60 c7_64_5
private theorem h7_64 : StepInput 64 p s6_64 d7_64 t7_64 s7_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c7_64_m_65 (by omega) (by omega)
private def d8_64 : Vec := f5Fixture 11 64 8
private def t8_64 : Vec := f5Fixture 12 64 8
private def s8_64 : Vec := f5Fixture 10 64 8
private def f8_64 : Nat → Bool := streamI 64 p s7_64 d8_64 t8_64 s8_64 colsGL
private theorem c8_64_0 : rangeCheck 0 12 f8_64 = true := by decide +kernel
private theorem c8_64_1 : rangeCheck 12 12 f8_64 = true := by decide +kernel
private theorem c8_64_2 : rangeCheck 24 12 f8_64 = true := by decide +kernel
private theorem c8_64_3 : rangeCheck 36 12 f8_64 = true := by decide +kernel
private theorem c8_64_4 : rangeCheck 48 12 f8_64 = true := by decide +kernel
private theorem c8_64_5 : rangeCheck 60 5 f8_64 = true := by decide +kernel
private theorem c8_64_m_24 : rangeCheck 0 24 f8_64 = true := concatenate 0 12 12 c8_64_0 c8_64_1
private theorem c8_64_m_36 : rangeCheck 0 36 f8_64 = true := concatenate 0 24 12 c8_64_m_24 c8_64_2
private theorem c8_64_m_48 : rangeCheck 0 48 f8_64 = true := concatenate 0 36 12 c8_64_m_36 c8_64_3
private theorem c8_64_m_60 : rangeCheck 0 60 f8_64 = true := concatenate 0 48 12 c8_64_m_48 c8_64_4
private theorem c8_64_m_65 : rangeCheck 0 65 f8_64 = true := concatenate 0 60 5 c8_64_m_60 c8_64_5
private theorem h8_64 : StepInput 64 p s7_64 d8_64 t8_64 s8_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c8_64_m_65 (by omega) (by omega)
private def d9_64 : Vec := f5Fixture 11 64 9
private def t9_64 : Vec := f5Fixture 12 64 9
private def s9_64 : Vec := f5Fixture 10 64 9
private def f9_64 : Nat → Bool := streamI 64 p s8_64 d9_64 t9_64 s9_64 colsGL
private theorem c9_64_0 : rangeCheck 0 12 f9_64 = true := by decide +kernel
private theorem c9_64_1 : rangeCheck 12 12 f9_64 = true := by decide +kernel
private theorem c9_64_2 : rangeCheck 24 12 f9_64 = true := by decide +kernel
private theorem c9_64_3 : rangeCheck 36 12 f9_64 = true := by decide +kernel
private theorem c9_64_4 : rangeCheck 48 12 f9_64 = true := by decide +kernel
private theorem c9_64_5 : rangeCheck 60 5 f9_64 = true := by decide +kernel
private theorem c9_64_m_24 : rangeCheck 0 24 f9_64 = true := concatenate 0 12 12 c9_64_0 c9_64_1
private theorem c9_64_m_36 : rangeCheck 0 36 f9_64 = true := concatenate 0 24 12 c9_64_m_24 c9_64_2
private theorem c9_64_m_48 : rangeCheck 0 48 f9_64 = true := concatenate 0 36 12 c9_64_m_36 c9_64_3
private theorem c9_64_m_60 : rangeCheck 0 60 f9_64 = true := concatenate 0 48 12 c9_64_m_48 c9_64_4
private theorem c9_64_m_65 : rangeCheck 0 65 f9_64 = true := concatenate 0 60 5 c9_64_m_60 c9_64_5
private theorem h9_64 : StepInput 64 p s8_64 d9_64 t9_64 s9_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c9_64_m_65 (by omega) (by omega)
private def d10_64 : Vec := f5Fixture 11 64 10
private def t10_64 : Vec := f5Fixture 12 64 10
private def s10_64 : Vec := f5Fixture 10 64 10
private def f10_64 : Nat → Bool := streamI 64 p s9_64 d10_64 t10_64 s10_64 colsGL
private theorem c10_64_0 : rangeCheck 0 12 f10_64 = true := by decide +kernel
private theorem c10_64_1 : rangeCheck 12 12 f10_64 = true := by decide +kernel
private theorem c10_64_2 : rangeCheck 24 12 f10_64 = true := by decide +kernel
private theorem c10_64_3 : rangeCheck 36 12 f10_64 = true := by decide +kernel
private theorem c10_64_4 : rangeCheck 48 12 f10_64 = true := by decide +kernel
private theorem c10_64_5 : rangeCheck 60 5 f10_64 = true := by decide +kernel
private theorem c10_64_m_24 : rangeCheck 0 24 f10_64 = true := concatenate 0 12 12 c10_64_0 c10_64_1
private theorem c10_64_m_36 : rangeCheck 0 36 f10_64 = true := concatenate 0 24 12 c10_64_m_24 c10_64_2
private theorem c10_64_m_48 : rangeCheck 0 48 f10_64 = true := concatenate 0 36 12 c10_64_m_36 c10_64_3
private theorem c10_64_m_60 : rangeCheck 0 60 f10_64 = true := concatenate 0 48 12 c10_64_m_48 c10_64_4
private theorem c10_64_m_65 : rangeCheck 0 65 f10_64 = true := concatenate 0 60 5 c10_64_m_60 c10_64_5
private theorem h10_64 : StepInput 64 p s9_64 d10_64 t10_64 s10_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c10_64_m_65 (by omega) (by omega)
private def d11_64 : Vec := f5Fixture 11 64 11
private def t11_64 : Vec := f5Fixture 12 64 11
private def s11_64 : Vec := f5Fixture 10 64 11
private def f11_64 : Nat → Bool := streamI 64 p s10_64 d11_64 t11_64 s11_64 cols0
private theorem c11_64_0 : rangeCheck 0 12 f11_64 = true := by decide +kernel
private theorem c11_64_1 : rangeCheck 12 12 f11_64 = true := by decide +kernel
private theorem c11_64_2 : rangeCheck 24 12 f11_64 = true := by decide +kernel
private theorem c11_64_3 : rangeCheck 36 12 f11_64 = true := by decide +kernel
private theorem c11_64_4 : rangeCheck 48 12 f11_64 = true := by decide +kernel
private theorem c11_64_5 : rangeCheck 60 5 f11_64 = true := by decide +kernel
private theorem c11_64_m_24 : rangeCheck 0 24 f11_64 = true := concatenate 0 12 12 c11_64_0 c11_64_1
private theorem c11_64_m_36 : rangeCheck 0 36 f11_64 = true := concatenate 0 24 12 c11_64_m_24 c11_64_2
private theorem c11_64_m_48 : rangeCheck 0 48 f11_64 = true := concatenate 0 36 12 c11_64_m_36 c11_64_3
private theorem c11_64_m_60 : rangeCheck 0 60 f11_64 = true := concatenate 0 48 12 c11_64_m_48 c11_64_4
private theorem c11_64_m_65 : rangeCheck 0 65 f11_64 = true := concatenate 0 60 5 c11_64_m_60 c11_64_5
private theorem h11_64 : StepInput 64 p s10_64 d11_64 t11_64 s11_64 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range c11_64_m_65 (by omega) (by omega)
private def sums_64 : Vec := f5Fixture 13 64 0
private theorem rr_64_0 : rangeCheck 0 24 (fun z => rootRowOK z a s11_64 sums_64) = true := by decide +kernel
private theorem rr_64_1 : rangeCheck 24 24 (fun z => rootRowOK z a s11_64 sums_64) = true := by decide +kernel
private theorem rr_64_2 : rangeCheck 48 17 (fun z => rootRowOK z a s11_64 sums_64) = true := by decide +kernel
private theorem rr_64_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a s11_64 sums_64) = true := concatenate 0 24 24 rr_64_0 rr_64_1
private theorem rr_64_m_65 : rangeCheck 0 65 (fun z => rootRowOK z a s11_64 sums_64) = true := concatenate 0 48 17 rr_64_m_48 rr_64_2
private theorem root_64 : rootRaw 64 p a s11_64 = 8402300737841017173681508459538293517683509 := by
  rw [root_rows 64 p a s11_64 sums_64 (fun z hz => checked_range rr_64_m_65 (by omega) (by omega))]; decide +kernel
private theorem rm_64_0 : rangeCheck 0 24 (fun z => rowMaxOK z (s5_64.getD z 0)) = true := by decide +kernel
private theorem rm_64_1 : rangeCheck 24 24 (fun z => rowMaxOK z (s5_64.getD z 0)) = true := by decide +kernel
private theorem rm_64_2 : rangeCheck 48 17 (fun z => rowMaxOK z (s5_64.getD z 0)) = true := by decide +kernel
private theorem rm_64_m_48 : rangeCheck 0 48 (fun z => rowMaxOK z (s5_64.getD z 0)) = true := concatenate 0 24 24 rm_64_0 rm_64_1
private theorem rm_64_m_65 : rangeCheck 0 65 (fun z => rowMaxOK z (s5_64.getD z 0)) = true := concatenate 0 48 17 rm_64_m_48 rm_64_2
private theorem lo6val_64 : lower6Raw 64 p s5_64 = f5PredLo6 64 := by decide +kernel
private theorem state5_64 : f5State5 64 = matrix 64 s5_64 := by
  have ok := setup67.down (by decide : 64 ≤ 67)
  have hp : WeightsCorrect 64 (bins 16 64) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 64 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have h0 := f5_startL_correct 64 s0_64 (endsL.getD 0 0) ok.termL (fun z hz => checked_range st_64_m_65 (by omega) (by omega))
  unfold f5State5; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 64 ≤ 113) _ _ p s0_64 d1_64 t1_64 s1_64 colsGL hp hkGL h1_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s1_64 d2_64 t2_64 s2_64 colsGL hp hkGL h2_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s2_64 d3_64 t3_64 s3_64 colsGL hp hkGL h3_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s3_64 d4_64 t4_64 s4_64 colsGL hp hkGL h4_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s4_64 d5_64 t5_64 s5_64 colsGL hp hkGL h5_64]
theorem lower6_64 (pick : Nat → Nat) (hpick : ∀ z ≤ 64, pick z ≤ z) :
    round (sum (64 + 1) fun z => read (bins 16 64) 64 z * read (f5State5 64) z (pick z)) ≤ f5PredLo6 64 := by
  have ok := setup67.down (by decide : 64 ≤ 67)
  rw [state5_64]
  exact (lower6_bound p s5_64 ok.weights (fun z hz => checked_range rm_64_m_65 (by omega) (by omega)) pick hpick).trans_eq lo6val_64
theorem replay_64 : f5Inside 64 = f5Predicted 64 := by
  have ok := setup67.down (by decide : 64 ≤ 67)
  have hp : WeightsCorrect 64 (bins 16 64) p := weights_correct_of_ok p ok.weights
  have hkG := f5_kernelG_correct (by decide : 64 ≤ 113) p rowsG colsG ok.weights ok.kernelG
  have hkGL := f5_kernelGL_correct false (by decide : 64 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 64 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  unfold f5Inside f5State0; rw [state5_64]
  rw [mat_step (by decide : 64 ≤ 113) _ _ p s5_64 d6_64 t6_64 s6_64 colsG hp hkG h6_64]; simp only [iterate]
  rw [mat_step (by decide : 64 ≤ 113) _ _ p s6_64 d7_64 t7_64 s7_64 colsGL hp hkGL h7_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s7_64 d8_64 t8_64 s8_64 colsGL hp hkGL h8_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s8_64 d9_64 t9_64 s9_64 colsGL hp hkGL h9_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s9_64 d10_64 t10_64 s10_64 colsGL hp hkGL h10_64,
      mat_step (by decide : 64 ≤ 113) _ _ p s10_64 d11_64 t11_64 s11_64 cols0 hp hk0 h11_64]
  exact ((root_correct p a s11_64 ok.weights ok.initial).trans root_64).trans (by decide +kernel)
private def u0_64 : Vec := f5Fixture 14 64 0
private theorem ust_64_0 : rangeCheck 0 24 (fun z => fastStartOK z (u0_64.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_64_1 : rangeCheck 24 24 (fun z => fastStartOK z (u0_64.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_64_2 : rangeCheck 48 17 (fun z => fastStartOK z (u0_64.getD z 0) (endsG.getD 0 0)) = true := by decide +kernel
private theorem ust_64_m_48 : rangeCheck 0 48 (fun z => fastStartOK z (u0_64.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 24 24 ust_64_0 ust_64_1
private theorem ust_64_m_65 : rangeCheck 0 65 (fun z => fastStartOK z (u0_64.getD z 0) (endsG.getD 0 0)) = true := concatenate 0 48 17 ust_64_m_48 ust_64_2
private def ud1_64 : Vec := f5Fixture 15 64 1
private def ut1_64 : Vec := f5Fixture 16 64 1
private def u1_64 : Vec := f5Fixture 14 64 1
private def uf1_64 : Nat → Bool := streamI 64 p u0_64 ud1_64 ut1_64 u1_64 colsGL
private theorem uc1_64_0 : rangeCheck 0 12 uf1_64 = true := by decide +kernel
private theorem uc1_64_1 : rangeCheck 12 12 uf1_64 = true := by decide +kernel
private theorem uc1_64_2 : rangeCheck 24 12 uf1_64 = true := by decide +kernel
private theorem uc1_64_3 : rangeCheck 36 12 uf1_64 = true := by decide +kernel
private theorem uc1_64_4 : rangeCheck 48 12 uf1_64 = true := by decide +kernel
private theorem uc1_64_5 : rangeCheck 60 5 uf1_64 = true := by decide +kernel
private theorem uc1_64_m_24 : rangeCheck 0 24 uf1_64 = true := concatenate 0 12 12 uc1_64_0 uc1_64_1
private theorem uc1_64_m_36 : rangeCheck 0 36 uf1_64 = true := concatenate 0 24 12 uc1_64_m_24 uc1_64_2
private theorem uc1_64_m_48 : rangeCheck 0 48 uf1_64 = true := concatenate 0 36 12 uc1_64_m_36 uc1_64_3
private theorem uc1_64_m_60 : rangeCheck 0 60 uf1_64 = true := concatenate 0 48 12 uc1_64_m_48 uc1_64_4
private theorem uc1_64_m_65 : rangeCheck 0 65 uf1_64 = true := concatenate 0 60 5 uc1_64_m_60 uc1_64_5
private theorem uh1_64 : StepInput 64 p u0_64 ud1_64 ut1_64 u1_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc1_64_m_65 (by omega) (by omega)
private def ud2_64 : Vec := f5Fixture 15 64 2
private def ut2_64 : Vec := f5Fixture 16 64 2
private def u2_64 : Vec := f5Fixture 14 64 2
private def uf2_64 : Nat → Bool := streamI 64 p u1_64 ud2_64 ut2_64 u2_64 colsGL
private theorem uc2_64_0 : rangeCheck 0 12 uf2_64 = true := by decide +kernel
private theorem uc2_64_1 : rangeCheck 12 12 uf2_64 = true := by decide +kernel
private theorem uc2_64_2 : rangeCheck 24 12 uf2_64 = true := by decide +kernel
private theorem uc2_64_3 : rangeCheck 36 12 uf2_64 = true := by decide +kernel
private theorem uc2_64_4 : rangeCheck 48 12 uf2_64 = true := by decide +kernel
private theorem uc2_64_5 : rangeCheck 60 5 uf2_64 = true := by decide +kernel
private theorem uc2_64_m_24 : rangeCheck 0 24 uf2_64 = true := concatenate 0 12 12 uc2_64_0 uc2_64_1
private theorem uc2_64_m_36 : rangeCheck 0 36 uf2_64 = true := concatenate 0 24 12 uc2_64_m_24 uc2_64_2
private theorem uc2_64_m_48 : rangeCheck 0 48 uf2_64 = true := concatenate 0 36 12 uc2_64_m_36 uc2_64_3
private theorem uc2_64_m_60 : rangeCheck 0 60 uf2_64 = true := concatenate 0 48 12 uc2_64_m_48 uc2_64_4
private theorem uc2_64_m_65 : rangeCheck 0 65 uf2_64 = true := concatenate 0 60 5 uc2_64_m_60 uc2_64_5
private theorem uh2_64 : StepInput 64 p u1_64 ud2_64 ut2_64 u2_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc2_64_m_65 (by omega) (by omega)
private def ud3_64 : Vec := f5Fixture 15 64 3
private def ut3_64 : Vec := f5Fixture 16 64 3
private def u3_64 : Vec := f5Fixture 14 64 3
private def uf3_64 : Nat → Bool := streamI 64 p u2_64 ud3_64 ut3_64 u3_64 colsGL
private theorem uc3_64_0 : rangeCheck 0 12 uf3_64 = true := by decide +kernel
private theorem uc3_64_1 : rangeCheck 12 12 uf3_64 = true := by decide +kernel
private theorem uc3_64_2 : rangeCheck 24 12 uf3_64 = true := by decide +kernel
private theorem uc3_64_3 : rangeCheck 36 12 uf3_64 = true := by decide +kernel
private theorem uc3_64_4 : rangeCheck 48 12 uf3_64 = true := by decide +kernel
private theorem uc3_64_5 : rangeCheck 60 5 uf3_64 = true := by decide +kernel
private theorem uc3_64_m_24 : rangeCheck 0 24 uf3_64 = true := concatenate 0 12 12 uc3_64_0 uc3_64_1
private theorem uc3_64_m_36 : rangeCheck 0 36 uf3_64 = true := concatenate 0 24 12 uc3_64_m_24 uc3_64_2
private theorem uc3_64_m_48 : rangeCheck 0 48 uf3_64 = true := concatenate 0 36 12 uc3_64_m_36 uc3_64_3
private theorem uc3_64_m_60 : rangeCheck 0 60 uf3_64 = true := concatenate 0 48 12 uc3_64_m_48 uc3_64_4
private theorem uc3_64_m_65 : rangeCheck 0 65 uf3_64 = true := concatenate 0 60 5 uc3_64_m_60 uc3_64_5
private theorem uh3_64 : StepInput 64 p u2_64 ud3_64 ut3_64 u3_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc3_64_m_65 (by omega) (by omega)
private def ud4_64 : Vec := f5Fixture 15 64 4
private def ut4_64 : Vec := f5Fixture 16 64 4
private def u4_64 : Vec := f5Fixture 14 64 4
private def uf4_64 : Nat → Bool := streamI 64 p u3_64 ud4_64 ut4_64 u4_64 colsGL
private theorem uc4_64_0 : rangeCheck 0 12 uf4_64 = true := by decide +kernel
private theorem uc4_64_1 : rangeCheck 12 12 uf4_64 = true := by decide +kernel
private theorem uc4_64_2 : rangeCheck 24 12 uf4_64 = true := by decide +kernel
private theorem uc4_64_3 : rangeCheck 36 12 uf4_64 = true := by decide +kernel
private theorem uc4_64_4 : rangeCheck 48 12 uf4_64 = true := by decide +kernel
private theorem uc4_64_5 : rangeCheck 60 5 uf4_64 = true := by decide +kernel
private theorem uc4_64_m_24 : rangeCheck 0 24 uf4_64 = true := concatenate 0 12 12 uc4_64_0 uc4_64_1
private theorem uc4_64_m_36 : rangeCheck 0 36 uf4_64 = true := concatenate 0 24 12 uc4_64_m_24 uc4_64_2
private theorem uc4_64_m_48 : rangeCheck 0 48 uf4_64 = true := concatenate 0 36 12 uc4_64_m_36 uc4_64_3
private theorem uc4_64_m_60 : rangeCheck 0 60 uf4_64 = true := concatenate 0 48 12 uc4_64_m_48 uc4_64_4
private theorem uc4_64_m_65 : rangeCheck 0 65 uf4_64 = true := concatenate 0 60 5 uc4_64_m_60 uc4_64_5
private theorem uh4_64 : StepInput 64 p u3_64 ud4_64 ut4_64 u4_64 colsGL := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc4_64_m_65 (by omega) (by omega)
private def ud5_64 : Vec := f5Fixture 15 64 5
private def ut5_64 : Vec := f5Fixture 16 64 5
private def u5_64 : Vec := f5Fixture 14 64 5
private def uf5_64 : Nat → Bool := streamI 64 p u4_64 ud5_64 ut5_64 u5_64 cols0
private theorem uc5_64_0 : rangeCheck 0 12 uf5_64 = true := by decide +kernel
private theorem uc5_64_1 : rangeCheck 12 12 uf5_64 = true := by decide +kernel
private theorem uc5_64_2 : rangeCheck 24 12 uf5_64 = true := by decide +kernel
private theorem uc5_64_3 : rangeCheck 36 12 uf5_64 = true := by decide +kernel
private theorem uc5_64_4 : rangeCheck 48 12 uf5_64 = true := by decide +kernel
private theorem uc5_64_5 : rangeCheck 60 5 uf5_64 = true := by decide +kernel
private theorem uc5_64_m_24 : rangeCheck 0 24 uf5_64 = true := concatenate 0 12 12 uc5_64_0 uc5_64_1
private theorem uc5_64_m_36 : rangeCheck 0 36 uf5_64 = true := concatenate 0 24 12 uc5_64_m_24 uc5_64_2
private theorem uc5_64_m_48 : rangeCheck 0 48 uf5_64 = true := concatenate 0 36 12 uc5_64_m_36 uc5_64_3
private theorem uc5_64_m_60 : rangeCheck 0 60 uf5_64 = true := concatenate 0 48 12 uc5_64_m_48 uc5_64_4
private theorem uc5_64_m_65 : rangeCheck 0 65 uf5_64 = true := concatenate 0 60 5 uc5_64_m_60 uc5_64_5
private theorem uh5_64 : StepInput 64 p u4_64 ud5_64 ut5_64 u5_64 cols0 := by
  apply checkI_correct; intro z hz; rw [stream_correct]; exact checked_range uc5_64_m_65 (by omega) (by omega)
private def usums_64 : Vec := f5Fixture 17 64 0
private theorem urr_64_0 : rangeCheck 0 24 (fun z => rootRowOK z a u5_64 usums_64) = true := by decide +kernel
private theorem urr_64_1 : rangeCheck 24 24 (fun z => rootRowOK z a u5_64 usums_64) = true := by decide +kernel
private theorem urr_64_2 : rangeCheck 48 17 (fun z => rootRowOK z a u5_64 usums_64) = true := by decide +kernel
private theorem urr_64_m_48 : rangeCheck 0 48 (fun z => rootRowOK z a u5_64 usums_64) = true := concatenate 0 24 24 urr_64_0 urr_64_1
private theorem urr_64_m_65 : rangeCheck 0 65 (fun z => rootRowOK z a u5_64 usums_64) = true := concatenate 0 48 17 urr_64_m_48 urr_64_2
private theorem uroot_64 : rootRaw 64 p a u5_64 = 13753243544995335897329031715732682492353699076214350323 := by
  rw [root_rows 64 p a u5_64 usums_64 (fun z hz => checked_range urr_64_m_65 (by omega) (by omega))]; decide +kernel
theorem upper6_64 : f5InUpper6 64 = f5PredUp6 64 := by
  have ok := setup67.down (by decide : 64 ≤ 67)
  have hp : WeightsCorrect 64 (bins 16 64) p := weights_correct_of_ok p ok.weights
  have hkGL := f5_kernelGL_correct false (by decide : 64 ≤ 113) p rowsGL colsGL ok.weights ok.kernelGL
  have hk0 := f5_kernelGL_correct true (by decide : 64 ≤ 113) p rows0 cols0 ok.weights ok.kernel0
  have h0 := f5_startG_correct 64 u0_64 (endsG.getD 0 0) ok.termG (fun z hz => checked_range ust_64_m_65 (by omega) (by omega))
  unfold f5InUpper6 f5UpState0; rw [h0]; simp only [iterate]
  rw [mat_step (by decide : 64 ≤ 113) _ _ p u0_64 ud1_64 ut1_64 u1_64 colsGL hp hkGL uh1_64,
      mat_step (by decide : 64 ≤ 113) _ _ p u1_64 ud2_64 ut2_64 u2_64 colsGL hp hkGL uh2_64,
      mat_step (by decide : 64 ≤ 113) _ _ p u2_64 ud3_64 ut3_64 u3_64 colsGL hp hkGL uh3_64,
      mat_step (by decide : 64 ≤ 113) _ _ p u3_64 ud4_64 ut4_64 u4_64 colsGL hp hkGL uh4_64,
      mat_step (by decide : 64 ≤ 113) _ _ p u4_64 ud5_64 ut5_64 u5_64 cols0 hp hk0 uh5_64]
  exact ((root_correct p a u5_64 ok.weights ok.initial).trans uroot_64).trans (by decide +kernel)
end Q64

end ShrincsGolfCandidate.F5_2871.OccReplay9
