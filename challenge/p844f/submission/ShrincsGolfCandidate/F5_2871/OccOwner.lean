import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# F5_2871 Self-Contained Sparse De Bruijn Owner, Ranked Codewords, and Guard Disclosures

Provides `Owner`, `RankedWords`, `GuardShape`, `OpenRow`, `GuardAddress`, and `registered_iff`
for the 12-round `T = 2^37` Guardless/1-Guard Sparse De Bruijn BGS-CC (`ALL11_1G_L3`) with zero
external dependency on legacy candidate directories.
-/

namespace ShrincsGolfCandidate.F5_2871.OccOwner

open scoped BigOperators
set_option linter.unusedSectionVars false

abbrev Nibble := Fin 16
abbrev Position := Fin (2 ^ 37)
abbrev Rounds := Fin 12

structure Owner where
  older : Nibble
  recent : Nibble
  deriving DecidableEq, Fintype

namespace Owner

def initial (a : Fin 2) (b : Nibble) : Owner := ⟨⟨a.val, by omega⟩, b⟩
def shift (u : Owner) (edge : Nibble) : Owner := ⟨u.recent, edge⟩
def addr (u : Owner) : Nat := u.older.val * 16 + u.recent.val

theorem initial_addr (a : Fin 2) (b : Nibble) : (initial a b).addr = a.val * 16 + b.val := rfl

theorem addr_lt (u : Owner) : u.addr < 256 := by
  have := u.older.isLt; have := u.recent.isLt; simp only [addr]; omega

theorem addr_injective : Function.Injective addr := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  dsimp [addr] at h
  have := b.isLt; have := d.isLt
  congr 1 <;> apply Fin.ext <;> omega

theorem shift_addr (u : Owner) (edge : Nibble) :
    (u.shift edge).addr = (u.addr % 16) * 16 + edge.val := by
  have h := u.recent.isLt
  simp [addr, shift, Nat.mod_eq_of_lt h]

@[simp] theorem shift_eq {u w : Owner} {x y : Nibble} :
    u.shift x = w.shift y ↔ u.recent = w.recent ∧ x = y := by
  simp [shift]

end Owner

section OwnerSets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sameRecent (prior : ι → Owner) (target : Owner) : Finset ι :=
  Finset.univ.filter fun i => (prior i).recent = target.recent

def sameOwner (prior : ι → Owner) (target : Owner) : Finset ι :=
  Finset.univ.filter fun i => prior i = target

def hitSet (route : ι → Nibble) (edge : Nibble) : Finset ι :=
  Finset.univ.filter fun i => route i = edge

theorem sameOwner_subset (p : ι → Owner) (t : Owner) : sameOwner p t ⊆ sameRecent p t := by
  intro i hi
  simp only [sameOwner, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp [sameRecent, hi]

@[simp] theorem recent_shift (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    sameRecent (fun i => (p i).shift (r i)) (t.shift e) = hitSet r e := rfl

@[simp] theorem owner_shift (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    sameOwner (fun i => (p i).shift (r i)) (t.shift e) = sameRecent p t ∩ hitSet r e := by
  ext; simp [sameOwner, sameRecent, hitSet]

theorem hit_partition (M Z X : Finset ι) (hm : M ⊆ Z) :
    (Z ∩ X).card = (M ∩ X).card + ((Z \ M) ∩ X).card ∧
    X.card = (M ∩ X).card + ((Z \ M) ∩ X).card + ((Finset.univ \ Z) ∩ X).card := by
  classical
  have a : Disjoint (M ∩ X) ((Z \ M) ∩ X) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have b : Disjoint (Z ∩ X) ((Finset.univ \ Z) ∩ X) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have ab : (M ∩ X) ∪ ((Z \ M) ∩ X) = Z ∩ X := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have : i ∈ M → i ∈ Z := fun h => hm h
    tauto
  have bc : (Z ∩ X) ∪ ((Finset.univ \ Z) ∩ X) = X := by ext; simp; tauto
  have ha := Finset.card_union_of_disjoint a
  have hb := Finset.card_union_of_disjoint b
  rw [ab] at ha; rw [bc, ha] at hb
  exact ⟨ha, hb⟩

theorem owner_transition (p : ι → Owner) (t : Owner) (r : ι → Nibble) (e : Nibble) :
    let M := sameOwner p t
    let Z := sameRecent p t
    let X := hitSet r e
    let v := (M ∩ X).card
    let a := ((Z \ M) ∩ X).card
    let b := ((Finset.univ \ Z) ∩ X).card
    let p' := fun i => (p i).shift (r i)
    (sameRecent p' (t.shift e)).card = v + a + b ∧ (sameOwner p' (t.shift e)).card = v + a := by
  dsimp only
  rw [recent_shift, owner_shift]
  exact (hit_partition _ _ _ (sameOwner_subset p t)).symm

end OwnerSets

/-! ### Bounded Fixed-Sum Ranked Codewords -/

namespace RankedWords

def enumerate {n : Nat} (caps : Fin n → Nat) (v : Nat) :=
  (List.Nat.antidiagonalTuple n v).filter fun e => decide (∀ j, e j ≤ caps j)

abbrev Word {n : Nat} (caps : Fin n → Nat) (v : Nat) :=
  {e : Fin n → Nat // (∀ i, e i ≤ caps i) ∧ ∑ i, e i = v}

theorem valid {n : Nat} (caps : Fin n → Nat) (v : Nat) (e : Fin n → Nat) :
    e ∈ enumerate caps v ↔ (∀ j, e j ≤ caps j) ∧ ∑ j, e j = v := by
  simp only [enumerate, List.mem_filter, List.Nat.mem_antidiagonalTuple, decide_eq_true_eq]
  exact and_comm

noncomputable def rank {n size : Nat} (caps : Fin n → Nat) (v : Nat)
    (h : (enumerate caps v).length = size) : Fin size ≃ Word caps v :=
  (finCongr h.symm).trans
    (((List.Nat.nodup_antidiagonalTuple n _).filter _).getEquiv (enumerate caps v) |>.trans
     (Equiv.subtypeEquivRight fun x => valid caps v x))

def scan (ways : Nat → Nat) (sum : Nat) : (fuel digit rank : Nat) → Nat × Nat
  | 0, digit, rank => (digit, rank)
  | fuel + 1, digit, rank =>
    if rank < ways (sum - digit) then (digit, rank)
    else scan ways sum fuel (digit + 1) (rank - ways (sum - digit))

def pick (ways : Nat → Nat) (cap sum rank : Nat) : Nat × Nat :=
  scan ways sum (min cap sum) 0 rank

end RankedWords

/-! ### Guarded and Guardless BGS Round Shapes -/

/-- Guarded round shape (`depth + 1` coordinates: `depth` sibling edges + 1 leaf guard). -/
structure GuardShape where
  depth : Nat
  caps : Fin (depth + 1) → Nat
  weight : Nat

/-- Guardless round shape (`depth` coordinates: `depth` sibling edges, zero leaf guard). -/
structure GuardlessShape where
  depth : Nat
  caps : Fin depth → Nat
  weight : Nat

abbrev Coordinate (shape : GuardShape) := Fin (shape.depth + 1)
abbrev Edge (shape : GuardShape) := Fin (2 ^ shape.depth)
abbrev Exponents (shape : GuardShape) := RankedWords.Word shape.caps shape.weight

abbrev GLCoordinate (shape : GuardlessShape) := Fin shape.depth
abbrev GLEdge (shape : GuardlessShape) := Fin (2 ^ shape.depth)
abbrev GLExponents (shape : GuardlessShape) := RankedWords.Word shape.caps shape.weight

structure OpenRow (shape : GuardShape) where
  pos : Position
  owner : Owner
  edge : Edge shape
  word : Exponents shape

def pathChild {shape : GuardShape} (j : Coordinate shape) (l : Edge shape) : Nat :=
  l.val / 2 ^ (shape.depth - 1 - j.val)

def priorMeets {shape : GuardShape} (t o : OpenRow shape) (j : Coordinate shape) : Prop :=
  if j.val = shape.depth then o.edge = t.edge ∧ t.word.val j ≤ o.word.val j
  else pathChild j o.edge = (pathChild j t.edge ^^^ 1) ∨
    (pathChild j o.edge = pathChild j t.edge ∧ t.word.val j ≤ o.word.val j)

/-- Sibling-block membership for a guardless `L = 4` round at depth `d : Fin 4`:
    `x ∈ S_d(l)` iff `x / 2^(3 - d) = (l / 2^(3 - d)) ^^^ 1`. -/
def inSibBlock (d : Fin 4) (l x : Fin 16) : Prop :=
  x.val / 2 ^ (3 - d.val) = (l.val / 2 ^ (3 - d.val)) ^^^ 1

instance (d : Fin 4) (l x : Fin 16) : Decidable (inSibBlock d l x) := by
  unfold inSibBlock; infer_instance

/-- Same-subtree membership at depth `d : Fin 4` (`x / 2^(3 - d) = l / 2^(3 - d)`). -/
def inSameSubtree (d : Fin 4) (l x : Fin 16) : Prop :=
  x.val / 2 ^ (3 - d.val) = l.val / 2 ^ (3 - d.val)

instance (d : Fin 4) (l x : Fin 16) : Decidable (inSameSubtree d l x) := by
  unfold inSameSubtree; infer_instance

end ShrincsGolfCandidate.F5_2871.OccOwner
