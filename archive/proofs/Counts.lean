prelude
import Codec

namespace FixedSum29

/-- Finite polynomials, low degree first. Out-of-range coefficients are zero. -/
def plusRow : List Nat → List Nat → List Nat
  | .nil, y => y
  | .cons x xs, .nil => .cons x xs
  | .cons x xs, .cons y ys => .cons (x+y) (plusRow xs ys)

theorem plus_coeff (xs ys : List Nat) (i : Nat) :
    width (plusRow xs ys) i = width xs i + width ys i := by
  induction xs generalizing ys i with
  | nil => exact (Nat.zero_add (width ys i)).symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases i with
      | zero => rfl
      | succ i => rfl
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

def conv (xs : List Nat) : Nat → List Nat
  | 0 => .nil
  | w+1 => plusRow xs (.cons 0 (conv xs w))

theorem cap_succ (a b : Nat) : cap (a+1) (b+1) = cap a b + 1 := by
  cases Nat.decLe a b with
  | isTrue h => simp [cap,h,Nat.succ_le_succ h]
  | isFalse h =>
    have hn : ¬(a+1≤b+1) := fun ht => h (Nat.le_of_succ_le_succ ht)
    simp [cap,h,hn]

theorem conv_coeff (xs : List Nat) (w t : Nat) :
    width (conv xs w) t =
      weight (tabulate (cap (t+1) w) (fun d => width xs (t-d))) := by
  induction w generalizing t with
  | zero =>
    have hn : ¬t+1≤0 := Nat.not_succ_le_zero t
    simp [conv,cap,hn,tabulate,weight,width]
  | succ w ih =>
    rw [conv,plus_coeff]
    cases t with
    | zero =>
      have h : 1≤w+1 := Nat.succ_le_succ (Nat.zero_le w)
      simp [cap,h,tabulate,width,weight]
    | succ t =>
      rw [cap_succ]
      change width xs (t+1) + width (conv xs w) t =
        width xs (t+1) + weight (tabulate (cap (t+1) w) (fun i => width xs ((t+1)-(i+1))))
      simp only [Nat.succ_sub_succ_eq_sub]
      exact congrArg (Nat.add (width xs (t+1))) (ih t)

def polyRow (w : Nat) : Nat → List Nat
  | 0 => .cons 1 .nil
  | j+1 => conv (polyRow w j) w

theorem row_coeff (w j t : Nat) : width (polyRow w j) t = ways w j t := by
  induction j generalizing t with
  | zero =>
    cases t with
    | zero => rfl
    | succ t => simp [polyRow,width,ways]
  | succ j ih =>
    change width (conv (polyRow w j) w) t = weight (buckets w j t)
    rw [conv_coeff]
    have fn : (fun d => width (polyRow w j) (t-d)) = (fun d => ways w j (t-d)) :=
      funext (fun d => ih (t-d))
    rw [fn]
    rfl

/-- Decompose a nonnegative packed row into 136-bit limbs. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => .nil
  | n+1, p => .cons (p % radix) (unpack n (p / radix))

def fastRow (j : Nat) : List Nat := unpack (24*j+1) ((geom radix 25)^j)

end FixedSum29
#print axioms FixedSum29.row_coeff
