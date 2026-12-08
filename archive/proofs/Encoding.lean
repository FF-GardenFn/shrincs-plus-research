prelude
import Init.Data.Nat.Basic

/- Leaf lemmas for the 29-chain experiment. No import from, or claim about,
   ShrincsGolf.Certificate. This file needs only Lean's own Init library. -/
set_option exponentiation.threshold 1024

namespace FixedSum29

def weight : List Nat → Nat
  | .nil => 0
  | List.cons d ds => d + weight ds

/-- The second vector can be reached by moving each disclosed chain only forward. -/
inductive Advances : List Nat → List Nat → Prop
  | nil : Advances List.nil List.nil
  | cons {a b : Nat} {xs ys : List Nat} : a ≤ b → Advances xs ys →
      Advances (List.cons a xs) (List.cons b ys)

theorem weight_mono {xs ys : List Nat} (h : Advances xs ys) : weight xs ≤ weight ys := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hab _ ih => exact Nat.add_le_add hab ih

/-- Every fixed-weight layer is an antichain, for any number or lengths of chains. -/
theorem antichain {xs ys : List Nat} (h : Advances xs ys) (hw : weight xs = weight ys) :
    xs = ys := by
  induction h with
  | nil => rfl
  | @cons a b xs ys hab htail ih =>
    change a + weight xs = b + weight ys at hw
    cases Nat.eq_or_lt_of_le hab with
    | inl eq =>
      cases eq
      exact congrArg (List.cons a) (ih (Nat.add_left_cancel hw))
    | inr lt =>
      have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt (weight xs))
        (Nat.add_le_add_left (weight_mono htail) b)
      exact False.elim (Nat.ne_of_lt hlt hw)

/-- A single step of cumulative interval decoding. Select the first bucket whose
    width exceeds the residual rank. An empty bucket never selects a digit. -/
def locate : List Nat → Nat → Option (Nat × Nat)
  | .nil, _ => none
  | List.cons n ns, r => if r < n then some (0,r) else
      match locate ns (r-n) with
      | none => none
      | some (j,k) => some (j+1,k)

def preceding : List Nat → Nat → Nat
  | .nil, _ => 0
  | List.cons _ _, 0 => 0
  | List.cons n ns, j+1 => n + preceding ns j

def width : List Nat → Nat → Nat
  | .nil, _ => 0
  | List.cons n _, 0 => n
  | List.cons _ ns, j+1 => width ns j

/-- Partition inversion: every in-range rank selects an in-range residual, and the
    preceding widths plus that residual recover exactly the original rank. -/
theorem partition (ns : List Nat) (r : Nat) (hr : r < weight ns) :
    Exists (fun j => Exists (fun k => locate ns r = some (j,k) ∧ k < width ns j ∧ preceding ns j + k = r)) := by
  induction ns generalizing r with
  | nil => exact False.elim (Nat.not_lt_zero r hr)
  | cons n ns ih =>
    change r < n + weight ns at hr
    cases Nat.decLt r n with
    | isTrue hn => exact ⟨0, r, by simp [locate,hn], hn, Nat.zero_add r⟩
    | isFalse hn =>
      have hnr : n ≤ r := Nat.le_of_not_gt hn
      have back : n + (r-n) = r := (Nat.add_comm _ _).trans (Nat.sub_add_cancel hnr)
      have reduced : r-n < weight ns := Nat.lt_of_not_ge (fun h =>
        Nat.not_le_of_lt hr (back ▸ Nat.add_le_add_left h n))
      cases ih (r-n) reduced with
      | intro j h1 =>
        cases h1 with
        | intro k h2 =>
          have hjk := h2.1
          have hk := h2.2.1
          have hrev := h2.2.2
          exact ⟨j+1, k, by simp [locate,hn,hjk], hk,
            (Nat.add_assoc _ _ _).trans ((congrArg (Nat.add n) hrev).trans back)⟩

/-- A base greater than the TOTAL number of tuples prevents carries between the
    polynomial coefficients. These are evaluations of the displayed integer expression. -/
def radix : Nat := 2^136
def geom (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + b * geom b n
def packedCoefficient (t : Nat) : Nat :=
  ((geom radix 25)^29 / radix^t) % radix

theorem no_carries_needed : 25^29 < radix := by decide
theorem capacity : packedCoefficient 337 = 340906752805945395722938629091414904750 := by decide
theorem prior_weight : packedCoefficient 336 = 338368611414089530479383964102707282300 := by decide
theorem capacity_bracket : packedCoefficient 336 < 2^128 ∧ 2^128 ≤ packedCoefficient 337 := by decide

/-- Numeric obligations. Linking these expressions to executable paths remains a
    separate refinement theorem, as does the adaptive strong-unforgeability game. -/
def sigBytes : Nat := 16 * (1 + 8*(16+1) + 5*(29+9))
def treeBlocks : Nat := 512 * (29*25+8) + 511
def signingBlocks : Nat := 5*treeBlocks + 8*(3*65536-1) + 3+4+511+29+(29*24-337)
def verifyBlocks : Nat := 2+8*(1+16)+3+5*(337+8+9)
theorem byte_saving : sigBytes = 5232 ∧ sigBytes+480=5712 := by decide
theorem resource_arithmetic : treeBlocks = 375807 ∧ signingBlocks = 3452797 ∧
    verifyBlocks = 1911 ∧ treeBlocks ≤ 395263 ∧ signingBlocks ≤ 3744996 ∧
    5024*verifyBlocks ≤ 4121*sigBytes := by decide

end FixedSum29
#print axioms FixedSum29.antichain
#print axioms FixedSum29.partition
#print axioms FixedSum29.no_carries_needed
#print axioms FixedSum29.capacity
#print axioms FixedSum29.prior_weight
#print axioms FixedSum29.capacity_bracket
#print axioms FixedSum29.byte_saving
#print axioms FixedSum29.resource_arithmetic
