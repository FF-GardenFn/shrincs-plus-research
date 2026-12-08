import ShrincsGolfCandidate.V3Window.Search

namespace ShrincsGolfCandidate.V3Window.Wire
open Colex

def evidence (x : Short) (p : Predicates) : Option Residues :=
  let s := smallView.to x
  if Usable (code s) then scan p (s.group.toNat*8) (decoded (code s) zero) else none

def publicLift (x : Short) (p : Predicates) : Option Long :=
  (evidence x p).bind (restore x)

theorem public_lift_repacks {x : Short} {p : Predicates} {y : Long} (hit : publicLift x p=some y) :
    pack y=some x := by
  obtain ⟨r,_,w⟩ := @bind_witness Residues Long (evidence x p) (restore x) y hit
  exact @repacks x r y w

theorem no_alias {x x' : Short} {p p' : Predicates} {y : Long}
    (h : publicLift x p=some y) (h' : publicLift x' p'=some y) : x=x' :=
  Option.some.inj ((@public_lift_repacks x p y h).symm.trans (@public_lift_repacks x' p' y h'))

theorem evidence_honest {x : Long} {y : Short} {p : Predicates} (packed : pack x=some y)
    (first : Firsts p (bigView.to x).f.toNat (raw (bigView.to x))) : evidence y p=some (honestOffsets x) := by
  obtain ⟨v,rfl⟩ : ∃ v,x=bigView.inv v := ⟨_,(bigView.inv_to x).symm⟩
  simp only [pack,bigView.to_inv] at packed
  simp only [bigView.to_inv] at first
  split at packed
  next fit =>
    obtain rfl := Option.some.inj packed
    have ok := usable_enc (raw_range v) fit
    have offOk := (field_bounds (raw v)).2.2
    have disp := decoded_offset (enc (raw v)) (offsets (raw v))
    rw [decoded_enc fit] at disp
    obtain ⟨group,eq⟩ := msg_position v.f
    have found := @scan_honest p v.f.toNat ((msgWindow.to v.f).1.toNat*8) (raw v) (decoded (enc (raw v)) zero) (offsets (raw v)) first group offOk disp
    rw [eq] at found
    simp only [evidence,smallView.to_inv,from_small _ _ ok,if_pos ok,honestOffsets,bigView.to_inv]
    exact found
  next => contradiction

/-- Honest packed outputs recover the exact expanded bytes, for any adaptive predicate
family whose globally first successful counters are the ones in the expanded signature. -/
theorem signed_lift {x : Long} {y : Short} {p : Predicates} (packed : pack x=some y)
    (first : Firsts p (bigView.to x).f.toNat (raw (bigView.to x))) : publicLift y p=some x :=
  @bind_answers Residues Long (evidence y p) (restore y) (honestOffsets x) x
    (@evidence_honest x y p packed first) (@restores_signed x y packed)

end ShrincsGolfCandidate.V3Window.Wire
