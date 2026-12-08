import ShrincsGolfCandidate.V3Window.Colex
import Init.Omega
namespace ShrincsGolfCandidate.SparseJoint
open ShrincsGolfCandidate.V3Window.Colex
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- The coordinatewise smaller witness used by a union bound has exactly the threshold sum. -/
def trim : List Nat → Nat → List Nat
  | [],_ => []
  | a::xs,k => min a k :: trim xs (k-min a k)
theorem trim_length (xs : List Nat) (k : Nat) : (trim xs k).length=xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih => simp only [trim,List.length_cons,ih]
theorem trim_weight (xs : List Nat) (k : Nat) : (trim xs k).sum=min k xs.sum := by
  induction xs generalizing k with
  | nil => simp [trim]
  | cons a xs ih => simp only [trim,List.sum_cons,ih];omega
theorem trim_smaller (xs : List Nat) (k i : Nat) : (trim xs k)[i]?.getD 0≤xs[i]?.getD 0 := by
  induction xs generalizing i k with
  | nil => simp [trim]
  | cons a xs ih =>
    cases i with
    | zero => simpa only [trim,List.getElem?_cons_zero,Option.getD_some] using Nat.min_le_left a k
    | succ i => simpa only [trim,List.getElem?_cons_succ] using ih (k-min a k) i

/-- A fixed sum determines the first coordinate from the remaining ones. This is the
injection into a set of at most bin (m+d) d labels for a witness of length d+1. -/
theorem witness_label_lt {a m d : Nat} {xs : List Nat} (hn : xs.length=d) (hm : a+xs.sum=m) :
    rank xs < bin (m+d) d := by
  have h:=rank_lt xs
  rw [hn] at h
  exact Nat.lt_of_lt_of_le h (mono d (by omega))
theorem witness_label_injective {a b m d : Nat} {xs ys : List Nat}
    (nx : xs.length=d) (ny : ys.length=d) (mx : a+xs.sum=m) (my' : b+ys.sum=m)
    (eq : rank xs=rank ys) : a::xs=b::ys := by
  have hx:=unrank_rank xs m (by omega)
  have hy:=unrank_rank ys m (by omega)
  rw [nx,eq] at hx;rw [ny] at hy
  have e:xs=ys:=hx.symm.trans hy
  subst ys
  rw [show a=b by omega]

/-- Efficient simultaneous Pascal evaluation, linked to the mathematical binomial. -/
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
def row : Nat → Row
  | 0 => ⟨1,0,0,0,0⟩
  | n+1 => let x:=row n; ⟨x.a,x.b+x.a,x.c+x.b,x.d+x.c,x.e+x.d⟩
theorem row_exact (n : Nat) :
    row n=⟨bin n 0,bin n 1,bin n 2,bin n 3,bin n 4⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : bin (n+1) 0=bin n 0 := by cases n <;> rfl
    simp only [row,ih,z];rfl
theorem label_counts :
    bin 64 3=41664 ∧ bin 59 2=1711 ∧ bin 53 1=53 ∧ bin 47 0=1 ∧
    bin 141 4=15777195 := by
  have d := congrArg Row.d (row_exact 64)
  have c := congrArg Row.c (row_exact 59)
  have b := congrArg Row.b (row_exact 53)
  have e := congrArg Row.e (row_exact 141)
  exact ⟨d.symm.trans (by decide),c.symm.trans (by decide),b.symm.trans (by decide),rfl,e.symm.trans (by decide)⟩

/-- Counting lemma for conditioning on the forest table. Each table can select a different
path. Only tables having the required forest-prefix event contribute; there is no path-count factor. -/
def selectedCount {A B : Type} (event : A → Bool) (path : A → B) (fiber : B → Nat) :
    List A → Nat
  | [] => 0
  | a::xs => (if event a then fiber (path a) else 0)+selectedCount event path fiber xs
theorem selected_path_bound {A B : Type} (xs : List A) (event : A → Bool) (path : A → B)
    (fiber : B → Nat) (maxFiber : Nat) (bound : ∀ p, fiber p≤maxFiber) :
    selectedCount event path fiber xs ≤ (xs.filter event).length*maxFiber := by
  induction xs with
  | nil => simp [selectedCount]
  | cons a xs ih =>
    cases h : event a with
    | false => simpa [selectedCount,h] using ih
    | true =>
      simp only [selectedCount,h,if_true,List.filter_cons_of_pos,List.length_cons,Nat.add_mul,Nat.one_mul]
      have := bound (path a);omega

end ShrincsGolfCandidate.SparseJoint
