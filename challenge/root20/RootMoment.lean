import ShrincsGolfCandidate.Enum15.Full.Root20.RootDigits
namespace ShrincsGolfCandidate.Enum15.Full.Root20

/-- Small-integer upper enclosure for a positive rational power. Taking floor+1 at each
product lets the kernel check million-trial tails without expanding millionth powers. -/
def hiMul (s x y : Nat) := x*y/s+1
def bitExp : List Bool → Nat
  | [] => 0
  | b::bs => let n:=bitExp bs; (n+n)+(if b then 1 else 0)
def encPower (s a : Nat) : List Bool → Nat
  | [] => s
  | b::bs => let x:=encPower s a bs; let y:=hiMul s x x; if b then hiMul s y a else y
def bits20 : Nat → Nat → List Bool
  | 0,_ => []
  | f+1,n => decide (n%2=1)::bits20 f (n/2)

theorem hiMul_bound {s : Nat} (hs : 0<s) (x y : Nat) : x*y≤hiMul s x y*s := by
  have hm:=Nat.mod_lt (x*y) hs
  have h:=Nat.mod_add_div (x*y) s
  unfold hiMul;rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x*y/s)];omega

def Encl (s a n x : Nat) := a^n*s≤x*s^n

theorem encl_mul {s a i j x y : Nat} (hs : 0<s) (hx : Encl s a i x) (hy : Encl s a j y) :
    Encl s a (i+j) (hiMul s x y) := by
  unfold Encl at *
  refine Nat.le_of_mul_le_mul_right ?_ hs
  calc
      (a^(i+j)*s)*s = (a^i*s)*(a^j*s) := by rw [Nat.pow_add];ac_rfl
      _ ≤ (x*s^i)*(y*s^j) := Nat.mul_le_mul hx hy
      _ = (x*y)*s^(i+j) := by rw [Nat.pow_add];ac_rfl
      _ ≤ (hiMul s x y*s)*s^(i+j) := Nat.mul_le_mul_right _ (hiMul_bound hs x y)
      _ = (hiMul s x y*s^(i+j))*s := by ac_rfl

theorem enc_sound {s : Nat} (hs : 0<s) (a : Nat) (bs : List Bool) :
    Encl s a (bitExp bs) (encPower s a bs) := by
  induction bs with
  | nil => simp [Encl,encPower,bitExp]
  | cons b bs ih =>
    have sq:=encl_mul hs ih ih
    cases b
    · simpa only [bitExp,encPower,if_false,Bool.false_eq_true,Nat.add_zero] using sq
    · have one : Encl s a 1 a := by simp [Encl]
      simpa only [bitExp,encPower,if_true] using encl_mul hs sq one

theorem rat_upper {s a R num den : Nat} (hs : 0<s) (bs : List Bool) (e : bitExp bs=R)
    (ub : encPower s a bs*den≤num*s) : a^R*den≤num*s^R := by
  have h:=enc_sound hs a bs
  unfold Encl at h;rw [e] at h
  refine Nat.le_of_mul_le_mul_right ?_ hs
  calc
      a^R*den*s = a^R*s*den := by ac_rfl
      _ ≤ encPower s a bs*s^R*den := Nat.mul_le_mul_right _ h
      _ = (encPower s a bs*den)*s^R := by ac_rfl
      _ ≤ (num*s)*s^R := Nat.mul_le_mul_right _ ub
      _ = num*s^R*s := by ac_rfl

abbrev den20 : Nat := 2^136

theorem fresh_upper (n r : Nat)
    (e : bitExp (bits20 21 r)=r)
    (ub : encPower den20 (den20-489*n) (bits20 21 r)*2^30≤den20) :
    (den20-489*n)^r*2^30≤den20^r := by
  have h:=rat_upper (s:=den20) (a:=den20-489*n) (num:=1) (den:=2^30) (by decide)
    (bits20 21 r) e (by simpa only [Nat.one_mul] using ub)
  simpa only [Nat.one_mul] using h

/-- For the actual counters and exact target fibres, every fresh independent full-range
miss probability is at most 2^-30. These do not assume independent signing requests. -/
theorem direct_misses :
    (den20-489*NE)^1171091*2^30≤den20^1171091 ∧
    (den20-489*NL)^1140304*2^30≤den20^1140304 ∧
    (den20-489*NT)^1160539*2^30≤den20^1160539 := by
  constructor
  · exact fresh_upper NE 1171091 (by decide +kernel) (by decide +kernel)
  constructor
  · exact fresh_upper NL 1140304 (by decide +kernel) (by decide +kernel)
  · exact fresh_upper NT 1160539 (by decide +kernel) (by decide +kernel)

/-- Multiply the one-step moment inequality z*(p+(1-p)*S)≤S through by the
positive denominators. Here z is the published certified upper enclosure of zSign. -/
def searchEnvelope (n num den : Nat) :=
  80000237*(489*n*den+(den20-489*n)*num)≤80000000*den20*num
theorem envelopes : searchEnvelope NE 1200251 1000000 ∧
    searchEnvelope NL 238793 200000 ∧ searchEnvelope NT 1198089 1000000 := by unfold searchEnvelope;decide +kernel

theorem cached_ranges : 1171091≤1180000 ∧ 1140304≤1180000 ∧ 1160539≤1180000 := by decide +kernel

/-- One PRF request, one top-table charge, and the old outer-loop bound; a conditional
numerical certificate. The new signer's loop has not yet been proved to satisfy that bound. -/
theorem outer_witness : 80000237*(2*400448189)*322718062453 <
    65536*80000000*250000000*16777216 := by decide +kernel
end ShrincsGolfCandidate.Enum15.Full.Root20
