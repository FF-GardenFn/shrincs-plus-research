prelude
import Instance

namespace FixedSum29

/-- The data memory stores 338 little-endian 128-bit words per row, including
    zero coefficients outside the support. -/
def takePad : Nat → List Nat → List Nat
  | 0, _ => .nil
  | n+1, .nil => .cons 0 (takePad n .nil)
  | n+1, .cons x xs => .cons x (takePad n xs)

theorem takePad_width (n t : Nat) (xs : List Nat) (h : t < n) :
    width (takePad n xs) t = width xs t := by
  induction n generalizing t xs with
  | zero => exact False.elim (Nat.not_lt_zero t h)
  | succ n ih =>
    cases xs with
    | nil =>
      cases t with
      | zero => rfl
      | succ t => exact ih t .nil (Nat.lt_of_succ_lt_succ h)
    | cons x xs =>
      cases t with
      | zero => rfl
      | succ t => exact ih t xs (Nat.lt_of_succ_lt_succ h)

def cellBase : Nat := 2^128
def splitCells : Nat → Nat → List Nat
  | 0, _ => .nil
  | n+1, word => .cons (word % cellBase) (splitCells n (word / cellBase))

def shiftWords : Nat → Nat → Nat
  | 0, word => word
  | t+1, word => shiftWords t (word / cellBase)

theorem split_width (n t word : Nat) (h : t < n) :
    width (splitCells n word) t = shiftWords t word % cellBase := by
  induction n generalizing t word with
  | zero => exact False.elim (Nat.not_lt_zero t h)
  | succ n ih =>
    cases t with
    | zero => rfl
    | succ t =>
      change width (splitCells n (word / cellBase)) t = _
      exact ih t (word / cellBase) (Nat.lt_of_succ_lt_succ h)

theorem extend {P : Nat → Prop} (n : Nat) (past : ∀ j, j<n → P j) (here : P n) :
    ∀ j, j<n+1 → P j := by
  intro j hj
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
  | inl h => exact past j h
  | inr h => exact h.symm ▸ here

end FixedSum29
#print axioms FixedSum29.takePad_width
#print axioms FixedSum29.split_width
