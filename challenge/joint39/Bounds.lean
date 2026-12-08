import ShrincsGolfCandidate.Joint39.Wire
import ShrincsGolfCandidate.CounterRank.Tail

namespace ShrincsGolfCandidate.Joint39
open ShrincsGolfCandidate.CounterRank

theorem scaled_of_upper {n d q k u s : Nat} (hq : 0<q)
    (h : Upper n d q k u) (cap : s*u≤q) : s*n^k≤d^k := by
  apply Nat.le_of_mul_le_mul_right (c:=q) _ hq
  calc
    (s*n^k)*q = s*(n^k*q) := Nat.mul_assoc _ _ _
    _ ≤ s*(d^k*u) := Nat.mul_le_mul_left _ h
    _ = d^k*(s*u) := by ac_rfl
    _ ≤ d^k*q := Nat.mul_le_mul_left _ cap

/-- Deterministic rational inequality for the product of four per-key prefix
probabilities. Identifying that product with a joint oracle probability is a
separate measure theorem, not a consequence of marginal probability bounds. -/
theorem combined_prefix {L T D B a b c d : Nat}
    (lp : 2^20*L^B ≤ D^B) (tp : 2^12*T^B ≤ D^B)
    (hd : d<16) (excluded : word a b c d ∉ alphabet) :
    2^184*(L^(B*(a+b+c))*T^(B*d)) ≤ D^(B*(a+b+c+d)) := by
  let k := a+b+c
  have hw : 184 ≤ 20*k+12*d := excluded_exponent _ _ _ _ hd excluded
  have hp : 2^184 ≤ (2:Nat)^(20*k+12*d) := Nat.pow_le_pow_right (by decide) hw
  calc
    2^184*(L^(B*k)*T^(B*d)) ≤ 2^(20*k+12*d)*(L^(B*k)*T^(B*d)) := Nat.mul_le_mul_right _ hp
    _ = (2^20*L^B)^k*(2^12*T^B)^d := by simp only [Nat.mul_pow,Nat.pow_add,Nat.pow_mul]; ac_rfl
    _ ≤ (D^B)^k*(D^B)^d := Nat.mul_le_mul (Nat.pow_le_pow_left lp k) (Nat.pow_le_pow_left tp d)
    _ = D^(B*(k+d)) := (Nat.pow_add (D^B) k d).symm.trans (Nat.pow_mul D B (k+d)).symm

/-- q=2^250 clears the denominators. First parent term is 2^-250, next
four are 2^-190,-200,-210,-150. Added 2^39 * 16^4 / 2^184. -/
theorem global_union : 1+2^60+2^50+2^40+2^100+2^39*16^4*2^(250-184) < (2:Nat)^(250-128) := by decide

end ShrincsGolfCandidate.Joint39
