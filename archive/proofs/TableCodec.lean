prelude
import Table

namespace FixedSum29

def cell (j t : Nat) : Nat := shiftWords t (imageRowNat j) % cellBase

/-- A counted digit loop with the two branches of the implementation: take the
    first width larger than the rank or subtract the width and continue. -/
def scan (f : Nat → Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | n+1, i, r => if r < f i then some (i,r) else scan f n (i+1) (r-f i)

def bump (i : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => none
  | some (d,k) => some (i+d,k)

theorem scan_spec (n i r : Nat) (f : Nat → Nat) :
    scan f n i r = bump i (locate (tabulate n (fun d => f (i+d))) r) := by
  induction n generalizing i r with
  | zero => rfl
  | succ n ih =>
    cases Nat.decLt r (f i) with
    | isTrue h => simp [scan,tabulate,locate,bump,h]
    | isFalse h =>
      simp only [scan,tabulate,locate,Nat.add_zero,if_neg h]
      rw [ih (i+1) (r-f i)]
      have fn : (fun d => f (i+1+d)) = (fun d => f (i+(d+1))) := by
        apply funext
        intro d
        rw [Nat.add_assoc, Nat.add_comm 1 d]
      rw [fn]
      cases locate (tabulate n (fun d => f (i+(d+1)))) (r-f i) with
      | none => rfl
      | some x =>
        cases x with
        | mk d k =>
          change some (i+1+d,k) = some (i+(d+1),k)
          rw [Nat.add_assoc,Nat.add_comm 1 d]

theorem table_scan (j t r : Nat) (hj : j<29) (ht : t<338) :
    scan (fun d => cell j (t-d)) (cap (t+1) 25) 0 r = locate (buckets 25 j t) r := by
  have fn : (fun d => cell j (t-d)) = (fun d => ways 25 j (t-d)) :=
    funext (fun d => physical_cell_correct j (t-d) hj (Nat.lt_of_le_of_lt (Nat.sub_le t d) ht))
  rw [fn,scan_spec]
  simp only [Nat.zero_add,buckets]
  cases locate (tabulate (cap (t+1) 25) (fun d => ways 25 j (t-d))) r with
  | none => rfl
  | some pair =>
    cases pair with
    | mk d k => simp [bump]

def imageDecode : Nat → Nat → Nat → Option (List Nat)
  | 0, t, r => if t=0 ∧ r=0 then some .nil else none
  | j+1, t, r =>
    match scan (fun d => cell j (t-d)) (cap (t+1) 25) 0 r with
    | none => none
    | some (d,k) =>
      match imageDecode j (t-d) k with
      | none => none
      | some ds => some (.cons d ds)

theorem image_decode_refines (j t r : Nat) (hj : j≤29) (ht : t<338) :
    imageDecode j t r = decode 25 j t r := by
  induction j generalizing t r with
  | zero => rfl
  | succ j ih =>
    have hlt : j<29 := Nat.lt_of_succ_le hj
    simp only [imageDecode, decode, table_scan j t r hlt ht]
    cases locate (buckets 25 j t) r with
    | none => rfl
    | some pair =>
      cases pair with
      | mk d k =>
        simp only [ih (t-d) k (Nat.le_of_lt hlt) (Nat.lt_of_le_of_lt (Nat.sub_le t d) ht)]
        cases decode 25 j (t-d) k <;> rfl

/-- Every 16-byte input, with no rejected root or failed search. The two-limb RV
    compare/subtract and raw machine execution are distinct refinement steps. -/
theorem physical_codec (r : Nat) (hr : r<2^128) :
    Exists (fun ds => imageDecode 29 337 r = some ds ∧ Fits 25 29 337 ds ∧
      rerank 25 29 337 ds = r) := by
  rw [image_decode_refines 29 337 r (Nat.le_refl _) (by decide)]
  exact full_codec r hr

end FixedSum29
#print axioms FixedSum29.scan_spec
#print axioms FixedSum29.table_scan
#print axioms FixedSum29.image_decode_refines
#print axioms FixedSum29.physical_codec
