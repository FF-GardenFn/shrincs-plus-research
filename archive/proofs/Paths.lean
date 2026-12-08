prelude
import Init.Data.Nat.Basic

namespace FixedSumPaths

/-- A chain may use a different public hash address at each step. -/
def walk {X : Type} (step : Nat → X → X) (offset : Nat) (x : X) : Nat → X
  | 0 => x
  | t+1 => step (offset+t) (walk step offset x t)

theorem walk_append {X : Type} (step : Nat → X → X) (offset n m : Nat) (x : X) :
    walk step (offset+n) (walk step offset x n) m = walk step offset x (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change step ((offset+n)+m) (walk step (offset+n) (walk step offset x n) m) =
      step (offset+(n+m)) (walk step offset x (n+m))
    rw [Nat.add_assoc,ih]

theorem honest_chain {X : Type} (step : Nat → X → X) (start : X) (remaining : Nat)
    (h : remaining ≤ 24) :
    walk step (24-remaining) (walk step 0 start (24-remaining)) remaining =
      walk step 0 start 24 := by
  have q := walk_append step 0 (24-remaining) remaining start
  rw [Nat.zero_add,Nat.sub_add_cancel h] at q
  exact q

inductive Tree (K X : Type) where
  | leaf (value : X)
  | fork (addr : K) (left right : Tree K X)

def root {K X : Type} (H : K → X → X → X) : Tree K X → X
  | .leaf value => value
  | .fork addr left right => H addr (root H left) (root H right)

/-- Frames stored from the root toward the leaf in this abstract lemma; reversing
    them gives the bottom-up wire order. False turns left. -/
structure Frame (K X : Type) where
  addr : K
  rightTurn : Bool
  sibling : X

def openPath {K X : Type} (H : K → X → X → X) :
    Tree K X → List Bool → X × List (Frame K X)
  | .leaf value, _ => (value,.nil)
  | .fork addr l r, .nil => (H addr (root H l) (root H r),.nil)
  | .fork addr l r, .cons false ds =>
    let (v,fs) := openPath H l ds
    (v,.cons ⟨addr,false,root H r⟩ fs)
  | .fork addr l r, .cons true ds =>
    let (v,fs) := openPath H r ds
    (v,.cons ⟨addr,true,root H l⟩ fs)

def recover {K X : Type} (H : K → X → X → X) (v : X) : List (Frame K X) → X
  | .nil => v
  | .cons ⟨k,false,sib⟩ fs => H k (recover H v fs) sib
  | .cons ⟨k,true,sib⟩ fs => H k sib (recover H v fs)

theorem honest_path {K X : Type} (H : K → X → X → X) (t : Tree K X) (bits : List Bool) :
    recover H (openPath H t bits).1 (openPath H t bits).2 = root H t := by
  induction t generalizing bits with
  | leaf => rfl
  | fork k l r il ir =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      cases b with
      | false => exact congrArg (fun child => H k child (root H r)) (il bs)
      | true => exact congrArg (fun child => H k (root H l) child) (ir bs)

/-- A path-cost potential with explicitly charged edges. If a resource auditor
    establishes the edge and fee bounds on a machine trace, this telescopes even
    on an early rejection. It says nothing about which traces a program can take. -/
inductive Walk {A : Type} (edge : A → A → Prop) (fee : A → A → Nat) :
    A → A → Nat → Nat → Prop where
  | empty (x : A) : Walk edge fee x x 0 0
  | next {x y z : A} {n f : Nat} : edge x y → Walk edge fee y z n f →
      Walk edge fee x z (1+n) (fee x y+f)

theorem potential {A : Type} (edge : A → A → Prop) (fee : A → A → Nat) (P : A → Nat)
    (localBound : ∀ x y, edge x y → 1+P y ≤ P x+fee x y)
    {x z : A} {n f : Nat} (path : Walk edge fee x z n f) : n+P z ≤ P x+f := by
  induction path with
  | empty a => simp
  | @next x y z n f e path ih =>
    have first := Nat.add_le_add_left ih 1
    have second := Nat.add_le_add_right (localBound x y e) f
    rw [Nat.add_assoc 1 (P y) f,Nat.add_assoc (P x) (fee x y) f] at second
    rw [Nat.add_assoc 1 n (P z)]
    exact Nat.le_trans first second

end FixedSumPaths
#print axioms FixedSumPaths.honest_chain
#print axioms FixedSumPaths.honest_path
#print axioms FixedSumPaths.potential
