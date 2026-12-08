import ShrincsGolfCandidate.V3.Compact2943.Projection
import ShrincsGolfCandidate.V3Window.FirstHit

namespace ShrincsGolfCandidate.V3Window.Wire
open ShrincsGolf OracleSpec
open ShrincsGolfCandidate.V3.Compact2943.Projection
abbrev longSizes : Sizes := ⟨2944⟩
abbrev shortSizes : Sizes := ⟨2942⟩

def packedLog (l : SigningLog longSizes) : SigningLog shortSizes :=
  projectLog (L:=longSizes) (S:=shortSizes) pack l

theorem log_request (m : Message) (s : Option Long) : packedLog [⟨m,s⟩]=[⟨m,s.bind pack⟩] := rfl

theorem log_lifetime (l : SigningLog longSizes) : (packedLog l).WithinLifetime ↔ l.WithinLifetime := by
  unfold SigningLog.WithinLifetime packedLog
  rw [projectLog_length]

/-- Includes repeated requests, failed requests, and successful long outputs suppressed by pack. -/
theorem long_seen_short_seen {x : Short} {y : Long} {p : Predicates} (l : SigningLog longSizes) (m : Message)
    (lifted : publicLift x p=some y) (seen : l.Contains m y) : (packedLog l).Contains m x :=
  projectLog_contains (L:=longSizes) (S:=shortSizes) pack l m y x (@public_lift_repacks x p y lifted) seen

theorem fresh_lift {x : Short} {y : Long} {p : Predicates} (l : SigningLog longSizes) (m : Message)
    (lifted : publicLift x p=some y) (fresh : ¬(packedLog l).Contains m x) : ¬l.Contains m y :=
  fun seen => fresh (@long_seen_short_seen x y p l m lifted seen)

theorem suppressed_cannot_lift {x : Short} {y : Long} {p : Predicates} (dropped : pack y=none) :
    publicLift x p≠some y := by
  intro h
  have right := @public_lift_repacks x p y h
  rw [dropped] at right
  cases right

end ShrincsGolfCandidate.V3Window.Wire
