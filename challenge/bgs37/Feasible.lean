import Init.Omega

namespace ShrincsGolfCandidate.Bgs37Screen

/-- Applies only when the 3,280-byte A39 prefix is retained byte for byte. -/
theorem retained_prefix_cannot_win (tailBytes : Nat) : 2997 < 3280+tailBytes := by omega

def extra (b : Nat) := 2^b-1

private theorem marginal (b : Nat) (h : b<5) :
    2*b ≤ extra b+1 ∧ 4*b ≤ extra b+5 := by
  have v : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl <;> decide

/-- In five independent aligned power-of-two windows, a budget of only sixteen
extra one-block probes implies no single window drops five bits. -/
theorem small_width {b : Nat} (cost : extra b≤16) : b < 5 := by
  by_cases good : b<5
  · exact good
  · have ge : 5≤b := by omega
    have h : (2:Nat)^5 ≤ 2^b := Nat.pow_le_pow_right (by decide) ge
    change 32 ≤ 2^b at h
    unfold extra at cost
    omega

/-- Cost minimum for eight omitted bits and bit maximum for sixteen extra probes.
No statement about other signature families or encodings is implied. -/
theorem window_limits (a b c d e : Nat)
    (cost : extra a+extra b+extra c+extra d+extra e ≤ 16) :
    (8 ≤ a+b+c+d+e → 11 ≤ extra a+extra b+extra c+extra d+extra e) ∧
    a+b+c+d+e ≤ 10 := by
  have ha := marginal a (small_width (by omega))
  have hb := marginal b (small_width (by omega))
  have hc := marginal c (small_width (by omega))
  have hd := marginal d (small_width (by omega))
  have he := marginal e (small_width (by omega))
  omega

theorem screen : 112-(2+2+2+1+1)=104 ∧ 2983+104/8=2996 ∧
    extra 2+extra 2+extra 2+extra 1+extra 1=11 ∧
    2441+11=2452 ∧ 4121*2996/5024=2457 ∧ (2452:Nat)≤2457 ∧
    4121*2995/5024=2456 := by decide

end ShrincsGolfCandidate.Bgs37Screen
