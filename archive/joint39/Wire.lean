import Init
import Init.Data.List.Nat.Pairwise
import Init.Omega

namespace ShrincsGolfCandidate.Joint39

/-- The outer digit is the top layer. The increasing integer names its four nibbles. -/
def word (a b c d : Nat) := a+16*b+256*c+4096*d

def alphabet : List Nat := (List.range 16).flatMap fun d =>
  let s := (45-3*d)/5
  (List.range (s+1)).flatMap fun c =>
    (List.range (s-c+1)).flatMap fun b =>
      (List.range (s-c-b+1)).map fun a => word a b c d

theorem eligible_mem (a b c d : Nat) (hd : d<16) (hw : 5*(a+b+c)+3*d≤45) :
    word a b c d ∈ alphabet := by
  have hs : a+b+c ≤ (45-3*d)/5 := by omega
  apply List.mem_flatMap_of_mem (List.mem_range.mpr hd)
  apply List.mem_flatMap_of_mem (List.mem_range.mpr (show c < (45-3*d)/5+1 by omega))
  apply List.mem_flatMap_of_mem (List.mem_range.mpr (show b < (45-3*d)/5-c+1 by omega))
  apply List.mem_map.mpr
  exact ⟨a, List.mem_range.mpr (by omega), rfl⟩

theorem mem_eligible {x : Nat} (h : x ∈ alphabet) :
    ∃ a b c d, d < 16 ∧ 5*(a+b+c)+3*d ≤ 45 ∧ x = word a b c d := by
  simp only [alphabet, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨d, hd, c, hc, b, hb, a, ha, rfl⟩ := h
  exact ⟨a,b,c,d,hd,by omega,rfl⟩

def rises (x : Nat) : List Nat → Bool
  | [] => true
  | y::ys => decide (x<y) && rises y ys

theorem rises_gt {x : Nat} {xs : List Nat} (h : rises x xs = true) :
    ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [rises, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 _ hm)

theorem rises_nodup {x : Nat} {xs : List Nat} (h : rises x xs = true) :
    (x::xs).Nodup := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have hr := h
    simp only [rises, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (rises_gt h x hx), ih hr.2⟩

def increasing : List Nat → Bool
  | [] => true
  | x::xs => rises x xs

theorem increasing_nodup {xs : List Nat} (h : increasing xs = true) : xs.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs => exact rises_nodup h

set_option maxRecDepth 8192 in
theorem alphabet_size : alphabet.length = 979 := by decide +kernel

set_option maxRecDepth 8192 in
theorem alphabet_nodup : alphabet.Nodup := increasing_nodup (by decide +kernel)

def rank (x : Nat) := alphabet.idxOf x
def unrank (i : Nat) := alphabet[i]?

theorem decode_rank {x : Nat} (hx : x ∈ alphabet) : unrank (rank x) = some x := by
  have hi := List.idxOf_lt_length_of_mem hx
  simp only [unrank, rank, List.getElem?_eq_getElem hi, List.getElem_idxOf]

theorem rank_decode {i x : Nat} (h : unrank i = some x) : rank x = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact alphabet_nodup.idxOf_getElem i hi

theorem rejected_rank (i : Nat) : unrank i = none ↔ 979 ≤ i := by
  simp only [unrank, List.getElem?_eq_none_iff, alphabet_size]

/-- The wire keeps 137 chain high bits, 25 message-counter bits and four 19-bit
layer residues. Only the four original 4-bit quotients are replaced by a rank. -/
theorem sizes : 979 ≤ 2^10 ∧ 3280*8+137+25+4*19+10 = 3311*8 ∧
    3280*8+137+25+4*23+2 = 3312*8 := by decide

theorem excluded_exponent (a b c d : Nat) (hd : d<16) (h : word a b c d ∉ alphabet) :
    184 ≤ 20*(a+b+c)+12*d := by
  have hw : ¬ 5*(a+b+c)+3*d ≤ 45 := fun hh => h (eligible_mem _ _ _ _ hd hh)
  omega

end ShrincsGolfCandidate.Joint39
