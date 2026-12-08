import Init.Omega
namespace ShrincsGolfCandidate.Enum15
def small : Nat := 1114882/2 * (1114882/2) * 1101883^2 * 141^12 * 67^168
theorem wire_size :
    2^1183<small ∧ small≤2^1184 ∧
    94+12*121+128*122+36*121+4*106+2+1184=2891*8 := by
  unfold small;decide +kernel

theorem resources : 4121*2891/5024=2371 ∧ 2371-2356=15 ∧ 2891*200-542518=35682 := by decide

def rebuild (hi carry lo : Nat) := (hi*32768+carry)*2^106+lo
theorem sibling_roundtrip (x : Nat) :
    rebuild (x/2^121) (x/2^106%32768) (x%2^106)=x := by
  unfold rebuild
  have he : x/2^121 = (x/2^106)/32768 := by rw [Nat.div_div_eq_div_mul]
  rw [he,Nat.mul_comm ((x/2^106)/32768) 32768,Nat.div_add_mod,
      Nat.mul_comm (x/2^106) (2^106),Nat.div_add_mod]

theorem sibling_fields {hi carry lo : Nat} (hh : hi<67) (hc : carry<32768) (hl : lo<2^106) :
    (rebuild hi carry lo)/2^121=hi ∧
    (rebuild hi carry lo)/2^106%32768=carry ∧ (rebuild hi carry lo)%2^106=lo ∧
    rebuild hi carry lo < 67*2^121 := by
  unfold rebuild
  omega

end ShrincsGolfCandidate.Enum15
