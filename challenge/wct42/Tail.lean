import Init.Data.Nat.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.CounterRank

/-- An integer upper bound u/q on (n/d)^k. Denominators never enter a computation of the large power. -/
def Upper (n d q k u : Nat) : Prop := n^k*q ≤ d^k*u

theorem upper_add {n d q i j u v w : Nat} (hq : 0<q)
    (a : Upper n d q i u) (b : Upper n d q j v) (roundUp : u*v≤w*q) : Upper n d q (i+j) w := by
  apply Nat.le_of_mul_le_mul_right (c:=q) _ hq
  unfold Upper at a b
  calc
    (n^(i+j)*q)*q = (n^i*q)*(n^j*q) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ (d^i*u)*(d^j*v) := Nat.mul_le_mul a b
    _ = d^(i+j)*(u*v) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ d^(i+j)*(w*q) := Nat.mul_le_mul_left _ roundUp
    _ = (d^(i+j)*w)*q := by ac_rfl

theorem half_of_upper {n d q k u : Nat} (hq : 0<q)
    (h : Upper n d q k u) (half : 2*u≤q) : 2*n^k≤d^k := by
  apply Nat.le_of_mul_le_mul_right (c:=q) _ hq
  calc
    (2*n^k)*q = 2*(n^k*q) := Nat.mul_assoc _ _ _
    _ ≤ 2*(d^k*u) := Nat.mul_le_mul_left _ h
    _ = d^k*(2*u) := by ac_rfl
    _ ≤ d^k*q := Nat.mul_le_mul_left _ half

theorem repeat_halves {n d b : Nat} (h : 2*n^b≤d^b) (ordered : n≤d) (k r : Nat) :
    2^k*n^(b*k+r) ≤ d^(b*k+r) := by
  calc
    2^k*n^(b*k+r) = (2*n^b)^k*n^r := by rw [Nat.pow_add,Nat.pow_mul,Nat.mul_pow]; ac_rfl
    _ ≤ (d^b)^k*d^r := Nat.mul_le_mul (Nat.pow_le_pow_left h k) (Nat.pow_le_pow_left ordered r)
    _ = d^(b*k+r) := by rw [Nat.pow_add,Nat.pow_mul]

def PowerClaim (n d k m : Nat) : Prop := 2^k*n^m≤d^m
theorem power_claim {n d b : Nat} (h : 2*n^b≤d^b) (ordered : n≤d) (k r : Nat) :
    PowerClaim n d k (b*k+r) := repeat_halves h ordered k r

end ShrincsGolfCandidate.CounterRank
