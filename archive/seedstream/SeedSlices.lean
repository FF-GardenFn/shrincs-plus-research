import Init.Omega

namespace ShrincsGolfCandidate.SeedStream

/-- Bit ordering is the little-endian concatenation of 256-bit oracle answers. -/
def blocks (n : Nat) := (129*n+255)/256
def bitAt (stream : Nat → Bool) (j b : Nat) := stream (129*j+b)
def combine (n : Nat) (seeds : Nat → Nat → Bool) (spare : Nat → Bool) (i : Nat) :=
  if i < 129*n then seeds (i/129) (i%129) else spare (i-129*n)

theorem capacity (n : Nat) : 129*n ≤ 256*blocks n ∧ 256*blocks n < 129*n+256 := by
  unfold blocks; omega

theorem read_combined (n j b : Nat) (hj : j<n) (hb : b<129)
    (s : Nat → Nat → Bool) (t : Nat → Bool) : bitAt (combine n s t) j b = s j b := by
  have h : 129*j+b < 129*n := by omega
  simp only [bitAt,combine,if_pos h]
  rw [show (129*j+b)/129 = j by omega,show (129*j+b)%129 = b by omega]

theorem remainder_combined (n k : Nat) (s : Nat → Nat → Bool) (t : Nat → Bool) :
    combine n s t (129*n+k) = t k := by
  simp only [combine,if_neg (by omega : ¬129*n+k<129*n)]
  rw [show 129*n+k-129*n=k by omega]

theorem combine_reads (n : Nat) (s : Nat → Bool) (i : Nat) :
    combine n (bitAt s) (fun k => s (129*n+k)) i = s i := by
  unfold combine; split
  · exact congrArg s (by omega : 129*(i/129)+i%129=i)
  · exact congrArg s (by omega : 129*n+(i-129*n)=i)

theorem distinct_seed_positions {j k b d : Nat} (hb : b<129) (hd : d<129)
    (h : 129*j+b=129*k+d) : j=k ∧ b=d := by omega

theorem equal_fiber_count (n : Nat) :
    2^(256*blocks n) = 2^(129*n)*2^(256*blocks n-129*n) := by
  rw [←Nat.pow_add]; congr 1; have h := (capacity n).1; omega

end ShrincsGolfCandidate.SeedStream
