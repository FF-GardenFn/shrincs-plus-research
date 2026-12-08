import Init.Omega

namespace ShrincsGolfCandidate.V3Window
/-- Each index selects a different aligned counter window. Keeping high quotients
in [0,3] embeds this whole rectangular box in the admissible simplex. -/
theorem box_windows (a b c d : Nat)
    (ha : a<4*46*1024) (hb : b<4*56*2048) (hc : c<4*65*2048) (hd : d<4*33*2048) :
    (8*a)/(8192*46)+(4*b)/(8192*56)+(4*c)/(8192*65)+(4*d)/(8192*33)≤15 ∧
    8*a+8≤2^23 ∧ 4*b+4≤2^23 ∧ 4*c+4≤2^23 ∧ 4*d+4≤2^22 := by omega

theorem box_identifiers (a b c d : Nat) :
    (8*a)/8=a ∧ (4*b)/4=b ∧ (4*c)/4=c ∧ (4*d)/4=d := by omega

/-- Even this sub-box exceeds the space left for counters in 29 bytes. -/
theorem box_exceeds_29_bytes :
    2^(29*8) < 2^140 * 2^22 * (4*46*1024) * (4*56*2048) * (4*65*2048) * (4*33*2048) := by decide

/-- Formula for the count computed independently from all 3,876 admissible high
tuples. Two extreme tuples have one truncated middle digit range. -/
def windowCount : Nat := 2^22 * 1024 * 2048^3 *
  (3876*46*56*65*33 - 16*46*56*(33+65))

theorem extreme_ranges :
    16*46≤1024 ∧ 16*56≤1024 ∧ 15*65≤1024 ∧ 16*65=1024+16 ∧
    15*33≤512 ∧ 16*33=512+16 := by decide

theorem floor_bits : windowCount=789995699894662805429539569664 ∧
    2^239 < 2^140*windowCount ∧ 2^140*windowCount ≤ 2^240 := by decide

theorem next_caps : (4121*2942)/5024=2413 ∧ (4121*2941)/5024=2412 ∧ 200*2941=588200 := by decide
end ShrincsGolfCandidate.V3Window
