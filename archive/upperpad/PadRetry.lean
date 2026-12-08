import ShrincsGolfCandidate.Enum15.Full.Root20.RootMoment
import ShrincsGolfCandidate.Enum15.Full.UpperPad.PadWire
namespace ShrincsGolfCandidate.Enum15.Full.UpperPad
open ShrincsGolfCandidate.Enum15.Full.Root20

/-- A complete reduction fixes 120 low bits and one residue of a 64-bit word
modulo 132; the remaining 72 bits are unrestricted. The conservative one-atom
numerator is 2^129 / 2^256 = 2^-127. -/
theorem atom_envelope : ((2^64+131)/132)*2^72 ≤ 2^129 := by decide +kernel

/-- If each newly sampled reduced child has maximum atom 2^-127 and at most
three changing addresses each had at most t older inputs, a fresh final row has
probability ≥ 1-3t/2^127. Its seven-bit predicate costs a further factor 128.
Clearing denominators gives a per-attempt success lower bound of 1/129. -/
theorem conditional_hazard (t : Nat) (ht : t<16384) :
    128*2^127≤129*(2^127-3*t) := by omega

abbrev FScale : Nat := 2^220
theorem failure_bound :
    (128 : Nat)^16384*2^183≤129^16384 := by
  have h:=rat_upper (s:=129*FScale) (a:=128*FScale) (R:=16384) (num:=1) (den:=2^183)
    (by decide) (bits20 16 16384) (by decide +kernel) (by decide +kernel)
  simp only [Nat.one_mul,Nat.mul_pow] at h
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0<FScale) (n:=16384))
  calc
    128^16384*2^183*FScale^16384 = (128^16384*FScale^16384)*2^183 := Nat.mul_right_comm _ _ _
    _ ≤ 129^16384*FScale^16384 := h

/-- Count both per-key exhaustions once alongside #370's three old terms.
The old terms first need re-establishment for the changed actual keygen and signer. -/
theorem joint_failure_room :
    2*2^(364-183)+4+2^(364-150)+2^(364-129) < 2^(364-128) := by decide +kernel

/-- Lower enclosure (companion to the previous kernel-checked upper enclosure). -/
def loMul (s x y : Nat) := x*y/s
def loPower (s a : Nat) : List Bool → Nat
  | [] => s
  | b::bs => let x:=loPower s a bs;let y:=loMul s x x;if b then loMul s y a else y
def Below (s a n x : Nat) := x*s^n≤a^n*s

theorem loMul_bound (s x y : Nat) : loMul s x y*s≤x*y := by
  exact Nat.div_mul_le_self _ _
theorem below_mul {s a i j x y : Nat} (hs : 0<s) (hx : Below s a i x) (hy : Below s a j y) :
    Below s a (i+j) (loMul s x y) := by
  unfold Below at *
  refine Nat.le_of_mul_le_mul_right ?_ hs
  calc
    (loMul s x y*s^(i+j))*s = (loMul s x y*s)*s^(i+j) := by ac_rfl
    _ ≤ (x*y)*s^(i+j) := Nat.mul_le_mul_right _ (loMul_bound s x y)
    _ = (x*s^i)*(y*s^j) := by rw [Nat.pow_add];ac_rfl
    _ ≤ (a^i*s)*(a^j*s) := Nat.mul_le_mul hx hy
    _ = (a^(i+j)*s)*s := by rw [Nat.pow_add];ac_rfl

theorem lo_sound {s : Nat} (hs : 0<s) (a : Nat) (bs : List Bool) :
    Below s a (bitExp bs) (loPower s a bs) := by
  induction bs with
  | nil => simp [Below,loPower,bitExp]
  | cons b bs ih =>
    have sq:=below_mul hs ih ih
    cases b
    · simpa only [bitExp,loPower,if_false,Bool.false_eq_true,Nat.add_zero] using sq
    · have one : Below s a 1 a := by simp [Below]
      simpa only [bitExp,loPower,if_true] using below_mul hs sq one

abbrev Scl : Nat := 10^24
abbrev zUp : Nat := 100002806*10^16
abbrev budgetK : Nat := 395263
abbrev firstK : Nat := 391875
theorem z_above : 65536*Scl^budgetK≤zUp^budgetK := by
  let bs:=bits20 20 budgetK
  have e : bitExp bs=budgetK := by decide +kernel
  have h:=lo_sound (s:=Scl) (by decide) zUp bs
  unfold Below at h;rw [e] at h
  have h0 : 65536*Scl≤loPower Scl zUp bs := by decide +kernel
  refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0<Scl)
  calc
    65536*Scl^budgetK*Scl = (65536*Scl)*Scl^budgetK := Nat.mul_right_comm _ _ _
    _ ≤ loPower Scl zUp bs*Scl^budgetK := Nat.mul_le_mul_right _ h0
    _ ≤ zUp^budgetK*Scl := h

def upperZ (i : Nat) := encPower Scl zUp (bits20 20 i)
theorem mgf_enclosures : zUp^firstK*Scl ≤ upperZ firstK*Scl^firstK ∧
    zUp^4*Scl≤upperZ 4*Scl^4 ∧ zUp^3*Scl≤upperZ 3*Scl^3 := by
  have helper (n : Nat) (e:bitExp (bits20 20 n)=n) : zUp^n*Scl≤upperZ n*Scl^n := by
    have h:=enc_sound (s:=Scl) (by decide) zUp (bits20 20 n)
    unfold Encl at h;rw [e] at h;exact h
  exact ⟨helper firstK (by decide +kernel),helper 4 (by decide +kernel),helper 3 (by decide +kernel)⟩

/-- For p≥1/129, each one-side retry factor is at most 1/(129-128*z^c).
No independence between sides is required if the lower bound is conditional
on every reached history, including the entire completed left search. -/
theorem mgf_numeric :
    128*upperZ 4 < 129*Scl ∧ 128*upperZ 3 < 129*Scl ∧
    upperZ firstK*Scl < 65536*(129*Scl-128*upperZ 4)*(129*Scl-128*upperZ 3) := by decide +kernel

end ShrincsGolfCandidate.Enum15.Full.UpperPad
