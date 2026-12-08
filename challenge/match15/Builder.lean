import ShrincsGolfCandidate.Enum15.Full.Match15.ColdHistory

namespace ShrincsGolfCandidate.Enum15.Full.Match15

set_option maxRecDepth 4096

def phys (i : Nat) : Nat := i + (if 224 ≤ i then 32 else 0)

-- Output slot k consumes input slots 2*k and 2*k+1.
def pairs : List Bool → List Bool
  | a :: b :: rest => (a && b) :: pairs rest
  | _ => []

def row : Nat → List Bool
  | 0 => (List.range 512).map fun p =>
      decide (p < 224 ∨ (256 ≤ p ∧ p < 448))
  | h + 1 => pairs (row h)

def live (h k : Nat) : Bool := ((row h)[k]?).getD false
def called (h k : Nat) : Bool := live (h + 1) k

def indices (v : Bool) (xs : List Bool) : List Nat :=
  ((List.range xs.length).zip xs).filterMap fun q =>
    if q.2 == v then some q.1 else none

theorem seed_exact :
    indices true (row 0) = (List.range 416).map phys := by decide +kernel

def band (lo hi : Nat) : List Nat :=  -- [lo, hi)
  (List.range (hi - lo)).map fun j => lo + j

def callsByHeight : List (List Nat) :=
  (List.range 8).map fun h => indices true (row (h + 1))

theorem merge_table :
    callsByHeight =
      [band 0 112 ++ band 128 224,  -- child height 0
       band 0 56  ++ band 64 112,
       band 0 28  ++ band 32 56,
       band 0 14  ++ band 16 28,
       band 0 7   ++ band 8 14,
       [0, 1, 2, 4, 5, 6],
       [0, 2],
       []] := by decide +kernel

theorem parent_counts :
    (callsByHeight.map List.length,
     (callsByHeight.map List.length).foldl Nat.add 0) =
    ([208, 104, 52, 26, 13, 6, 2, 0], 411) := by
  rw [merge_table] <;> decide +kernel

def probes : List (Nat × Nat) := [(5,3), (6,1), (7,0), (6,3), (7,1)]

theorem skipped_with_live_sibling :
    (probes.all fun q =>
      let (h, k) := q
      live h (2*k) && !(live h (2*k+1)) && !(called h k)) = true := by
  decide +kernel

-- Distinguish 1 raw query from 6 compression blocks on each wide WOTS row.
theorem builder_charges :
    416*(11+22*42+1)+411=389787 ∧ 416*(11+22*42+6)+411=391867 := by decide +kernel

theorem all_changing_siblings (s : MergeSite) :
    live (addr s).1 (2*(addr s).2)=true ∧ live (addr s).1 (2*(addr s).2+1)=false ∧
    called (addr s).1 (addr s).2=false := by
  have hm : addr s ∈ probes := by cases s <;> decide
  have H:=List.all_eq_true.mp skipped_with_live_sibling (addr s) hm
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at H
  exact ⟨H.1.1,H.1.2,H.2⟩

end ShrincsGolfCandidate.Enum15.Full.Match15
