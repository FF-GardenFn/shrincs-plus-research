import Init.Omega

namespace ShrincsGolfCandidate.SparseJoint

def prior (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prior w n + w n

theorem prior_mono (w : Nat → Nat) {i n : Nat} (h : i≤n) : prior w i ≤ prior w n := by
  induction n with
  | zero => have := Nat.eq_zero_of_le_zero h; subst i; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i=n+1
    · subst i; exact Nat.le_refl _
    · have b := ih (by omega)
      change _ ≤ prior w n+w n; omega

def pick (w : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | n+1, x => if x < prior w n then pick w n x
    else if x < prior w n+w n then some (n,x-prior w n) else none

theorem pick_enc (w : Nat → Nat) {i r n : Nat} (hi : i<n) (hr : r<w i) :
    pick w n (prior w i+r)=some (i,r) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i=n
    · subst i; simp only [pick,show ¬prior w n+r<prior w n by omega,if_false,
          show prior w n+r<prior w n+w n by omega,if_true,Nat.add_sub_cancel_left]
    · have h := prior_mono w (i:=i+1) (n:=n) (by omega)
      change prior w i+w i≤prior w n at h
      simp only [pick, show prior w i+r<prior w n by omega,if_true]
      exact ih (by omega)

theorem pick_sound (w : Nat → Nat) {n x i r : Nat} (h : pick w n x=some (i,r)) :
    i<n ∧ r<w i ∧ prior w i+r=x := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [pick] at h
    split at h
    next =>
      obtain ⟨h1,h2,h3⟩ := ih h
      exact ⟨by omega,h2,h3⟩
    next lo =>
      split at h
      next hi =>
        cases h
        exact ⟨by omega,by omega,by omega⟩
      next => contradiction

theorem pick_total (w : Nat → Nat) {n x : Nat} (hx : x<prior w n) :
    ∃ i r, pick w n x=some (i,r) := by
  induction n with
  | zero => change x<0 at hx; omega
  | succ n ih =>
    by_cases b : x<prior w n
    · obtain ⟨i,r,e⟩ := ih b
      exact ⟨i,r,by simp [pick,b,e]⟩
    · change x<prior w n+w n at hx
      exact ⟨n,x-prior w n,by simp [pick,b,hx]⟩

/-- Mixed-radix digit in the least significant position. -/
def push (rad m x : Nat) := x*rad+m
theorem pop_push {r m x : Nat} (h : m<r) :
    (push r m x)/r=x ∧ (push r m x)%r=m := by
  have hr : 0<r := by omega
  simp [push,Nat.mul_comm x r,Nat.mul_add_div hr,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
theorem push_pop (r x : Nat) : push r (x%r) (x/r)=x := by
  unfold push;rw [Nat.mul_comm, Nat.div_add_mod]

end ShrincsGolfCandidate.SparseJoint
