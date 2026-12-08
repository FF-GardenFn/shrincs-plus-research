prelude
import Init.Data.Nat.Basic

/- A little-endian (low bit first) answer and its exact fields. The 83 bits not
   consumed by verification remain observable in the real public oracle. -/
namespace FixedSumFields

inductive Bits : Nat → Type where
  | nil : Bits 0
  | bit {n : Nat} (low : Bool) (rest : Bits n) : Bits (n+1)

def join {n m : Nat} (front : Bits n) (back : Bits m) : Bits (m+n) :=
  match front with
  | .nil => back
  | .bit b xs => .bit b (join xs back)

def split : (n : Nat) → {m : Nat} → Bits (m+n) → Bits n × Bits m
  | 0, _, x => (.nil,x)
  | n+1, m, .bit b x =>
    let p := split n (m:=m) x
    (.bit b p.1,p.2)

theorem split_join {n m : Nat} (x : Bits n) (y : Bits m) :
    split n (join x y) = (x,y) := by
  induction x with
  | nil => rfl
  | bit b xs ih => simp [join,split,ih]

theorem join_split (n m : Nat) (x : Bits (m+n)) :
    join (split n x).1 (split n x).2 = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | bit b xs => exact congrArg (Bits.bit b) (ih xs)

def width : Nat → Nat
  | 0 => 0
  | k+1 => width k + 16

def Indices : Nat → Type
  | 0 => Unit
  | k+1 => Bits 16 × Indices k

def packIndices : (k : Nat) → Indices k → Bits (width k)
  | 0, _ => .nil
  | k+1, (a,as) => join a (packIndices k as)

def unpackIndices : (k : Nat) → Bits (width k) → Indices k
  | 0, _ => ()
  | k+1, w => let p := split 16 (m:=width k) w
              (p.1, unpackIndices k p.2)

theorem unpack_pack_indices (k : Nat) (xs : Indices k) :
    unpackIndices k (packIndices k xs) = xs := by
  induction k with
  | zero => cases xs; rfl
  | succ k ih =>
    cases xs with
    | mk x xs => simp only [unpackIndices,packIndices,split_join,ih] <;> rfl

theorem pack_unpack_indices (k : Nat) (x : Bits (width k)) :
    packIndices k (unpackIndices k x) = x := by
  induction k with
  | zero => cases x; rfl
  | succ k ih =>
    change join (split 16 (m:=width k) x).1
      (packIndices k (unpackIndices k (split 16 (m:=width k) x).2)) = x
    rw [ih]
    exact join_split 16 (width k) x

abbrev Answer := Bits ((83+45)+width 8)
abbrev Field := Indices 8 × Bits 45
def parse (a : Answer) : Field × Bits 83 :=
  let p := split (width 8) (m:=83+45) a
  let q := split 45 (m:=83) p.2
  ((unpackIndices 8 p.1,q.1),q.2)
def assemble (v : Field) (free : Bits 83) : Answer :=
  join (packIndices 8 v.1) (join v.2 free)

theorem parse_assemble (v : Field) (free : Bits 83) : parse (assemble v free)=(v,free) := by
  cases v with
  | mk xs pos => simp only [parse,assemble,split_join,unpack_pack_indices] <;> rfl

theorem assemble_parse (a : Answer) : assemble (parse a).1 (parse a).2=a := by
  simp only [assemble,parse,pack_unpack_indices]
  rw [join_split 45 83,join_split (width 8) (83+45)]

/-- The fiber over any desired bucket and eight indices is in bijection with its
    83 free bits. No distributional assumption beyond a uniform full reply is
    required to conclude all field tuples are equally likely. -/
theorem fixed_field_fiber (v : Field) (a : Answer) :
    (parse a).1 = v ↔ Exists (fun bits => assemble v bits = a) := by
  have forward (h : (parse a).1 = v) := Exists.intro (p:= fun bits => assemble v bits=a) (parse a).2 (h ▸ assemble_parse a)
  have backward (h : Exists (fun bits => assemble v bits=a)) : (parse a).1 = v := by
    cases h with
    | intro bits eq =>
      cases eq
      exact congrArg Prod.fst (parse_assemble v bits)
  exact Iff.intro forward backward

theorem fiber_parameter_unique (v : Field) (x y : Bits 83)
    (h : assemble v x=assemble v y) : x=y := by
  have p := congrArg parse h
  rw [parse_assemble,parse_assemble] at p
  exact congrArg Prod.snd p

end FixedSumFields
#print axioms FixedSumFields.parse_assemble
#print axioms FixedSumFields.assemble_parse
#print axioms FixedSumFields.fixed_field_fiber
#print axioms FixedSumFields.fiber_parameter_unique
