import ShrincsGolfCandidate.Window42.Wire
import ShrincsGolfCandidate.Window42.First
open PackedFirst
namespace ShrincsGolfCandidate.Window42

/-- State includes the previous reconstructed public root, so later acceptance predicates
need not be independent of earlier revealed digits or hash replies. -/
structure Stage (S : Type) where
  cap : Nat
  hit : S → Nat → Bool
  advance : S → Nat → S

def fullRun {S : Type} : List (Stage S) → S → Option (List Nat × S)
  | [],s => some ([],s)
  | t::ts,s =>
    match scan (t.hit s) t.cap 0 with
    | none => none
    | some k =>
      match fullRun ts (t.advance s k) with
      | none => none
      | some (ks,last) => some (k::ks,last)

def shortRun {S : Type} : List (Stage S) → List Nat → S → Option (List Nat × S)
  | [],[],s => some ([],s)
  | t::ts,b::bs,s =>
    match scan (t.hit s) 8 b with
    | none => none
    | some k =>
      match shortRun ts bs (t.advance s k) with
      | none => none
      | some (ks,last) => some (k::ks,last)
  | _,_,_ => none

theorem first_in_window {g : Nat → Bool} {c k : Nat} (h : scan g c 0=some k) :
    scan g 8 (k/8*8)=some k := recover g c k _ _ h (by omega) (by omega)

theorem all_stages_recover {S : Type} (stages : List (Stage S)) {s last : S} {ks : List Nat}
    (h : fullRun stages s=some (ks,last)) :
    shortRun stages (ks.map (fun k => k/8*8)) s=some (ks,last) := by
  induction stages generalizing s ks last with
  | nil => cases Option.some.inj h; rfl
  | cons t ts ih =>
    rw [fullRun] at h
    cases hk : scan (t.hit s) t.cap 0 with
    | none => rw [hk] at h; contradiction
    | some k =>
      rw [hk] at h
      change (match fullRun ts (t.advance s k) with | none => none | some (ks,last) => some (k::ks,last)) = _ at h
      cases hh : fullRun ts (t.advance s k) with
      | none => rw [hh] at h; contradiction
      | some pair =>
        rcases pair with ⟨rest,u⟩; rw [hh] at h; cases Option.some.inj h
        simp only [List.map_cons,shortRun,first_in_window hk,ih hh]

end ShrincsGolfCandidate.Window42
