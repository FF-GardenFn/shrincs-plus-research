import Init
import Init.Omega

namespace ShrincsGolfCandidate.Enum15.Full.Residue
abbrev Symbol := Option Nat

/-- Stops at the first public hit, whether or not it has the desired label. -/
def first : List Symbol → Symbol
  | [] => none
  | none :: xs => first xs
  | some v :: _ => some v

def extend (alphabet : List Symbol) (tails : List (List Symbol)) : List (List Symbol) :=
  alphabet.flatMap fun x => tails.map (x :: ·)

def tapes (alphabet : List Symbol) : Nat → List (List Symbol)
  | 0 => [[]]
  | k+1 => extend alphabet (tapes alphabet k)

def hits (t : Nat) (ts : List (List Symbol)) := ts.countP (fun xs => first xs == some t)
def good (t : Nat) (a : List Symbol) := a.countP (· == some t)
def rejected (a : List Symbol) := a.countP (· == none)

theorem extend_len (a : List Symbol) (ts : List (List Symbol)) :
    (extend a ts).length=a.length*ts.length := by
  induction a with
  | nil => simp [extend]
  | cons x a ih =>
    change ((ts.map (x :: ·))++extend a ts).length=(_+1)*_
    rw [List.length_append,List.length_map,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem tapes_len (a : List Symbol) (k : Nat) : (tapes a k).length=a.length^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tapes,extend_len,ih,Nat.pow_succ,Nat.mul_comm]

theorem extend_hits (t : Nat) (a : List Symbol) (ts : List (List Symbol)) :
    hits t (extend a ts)=good t a*ts.length+rejected a*hits t ts := by
  induction a with
  | nil => simp [extend,hits,good,rejected]
  | cons x a ih =>
    change (ts.map (x :: ·) ++ extend a ts).countP _ = _
    rw [List.countP_append,List.countP_map]
    change (ts.countP (fun xs => first (x::xs)==some t))+hits t (extend a ts)=_
    rw [ih]
    cases x with
    | none =>
      simp [good,rejected,first,Nat.add_mul,hits] <;> omega
    | some v =>
      by_cases h : v=t
      · subst v
        simp [good,rejected,first,Nat.add_mul,hits,List.countP_true] <;> omega
      · simp [good,rejected,first,hits,h]

/-- Multiplicities count whole answer tapes, including the unread suffix after a public hit. -/
def weight (A d b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => d*A^k+b*weight A d b k

theorem actual_count (a : List Symbol) (t k : Nat) :
    hits t (tapes a k)=weight a.length (good t a) (rejected a) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tapes,extend_hits,tapes_len,ih,weight]

/-- For C equal public labels and b rejects: C times a fixed-label count
plus the all-reject count equals the count of all ordered tapes. -/
theorem partition (A C d b : Nat) (shape : C*d+b=A) (k : Nat) :
    C*weight A d b k+b^k=A^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight,Nat.mul_add,Nat.pow_succ,Nat.pow_succ]
    calc
      C*(d*A^k)+C*(b*weight A d b k)+b^k*b =
          (C*d)*A^k + b*(C*weight A d b k+b^k) := by rw [Nat.mul_add]; ac_rfl
      _ = (C*d+b)*A^k := by rw [ih,Nat.add_mul]
      _ = A^k*A := by rw [shape,Nat.mul_comm]

theorem one_label_cap (A C d b k : Nat) (h : C*d+b=A) :
    C*weight A d b k≤A^k := by
  have := partition A C d b h k
  omega

/-- The first-public selector cannot accept more target tapes than the union
of the k single-probe target events. Multiplying by A avoids a k-1 special case. -/
theorem probe_cap (A d b : Nat) (hb : b≤A) (k : Nat) :
    A*weight A d b k≤k*d*A^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have h := Nat.mul_le_mul_right (weight A d b k) hb
    calc
      A*weight A d b (k+1)
          = A*(d*A^k)+A*(b*weight A d b k) := by rw [weight,Nat.mul_add]
      _ ≤ A*(d*A^k)+A*(k*d*A^k) := Nat.add_le_add_left (Nat.mul_le_mul_left A (Nat.le_trans h ih)) _
      _ = (k+1)*d*A^(k+1) := by rw [Nat.pow_succ,Nat.add_mul,Nat.one_mul,Nat.add_mul]; ac_rfl
end ShrincsGolfCandidate.Enum15.Full.Residue
