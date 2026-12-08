import ShrincsGolfCandidate.SparseJoint.Projection
import ShrincsGolfCandidate.SparseJoint.Wire
namespace ShrincsGolfCandidate.SparseJoint
open ShrincsGolf OracleSpec
set_option exponentiation.threshold 30000
set_option maxRecDepth 8000

abbrev oldSize : Sizes := ⟨2928⟩
abbrev newSize : Sizes := ⟨2927⟩
def projected (l : SigningLog oldSize) : SigningLog newSize :=
  @Projection.logMap oldSize newSize pack l
theorem projected_lifetime (l : SigningLog oldSize) :
    (projected l).WithinLifetime ↔ l.WithinLifetime := @Projection.lifetime oldSize newSize pack l
theorem projected_request (m : Message) (w : Option Full) :
    projected [⟨m,w⟩]=[⟨m,w.bind pack⟩] := rfl
theorem logged_short {w : Full} {z : Compact} (l : SigningLog oldSize) (m : Message)
    (lifted : expand z=some w) (seen : l.Contains m w) : (projected l).Contains m z :=
  @Projection.contains oldSize newSize pack l m w z (@repacks_expanded w z lifted) seen
theorem strong_freshness {w : Full} {z : Compact} (l : SigningLog oldSize) (m : Message)
    (lifted : expand z=some w) (fresh : ¬(projected l).Contains m z) : ¬l.Contains m w :=
  @Projection.fresh oldSize newSize pack l m w z (@repacks_expanded w z lifted) fresh

/-- The entire parent verifier computation is returned unchanged on successful expansion. -/
def publicRun {A : Type} (reject : A) (parent : Full → A) (z : Compact) : A :=
  Projection.pureLift expand reject parent z
theorem publicRun_parent {A : Type} (reject : A) (parent : Full → A) {z : Compact} {w : Full}
    (ok : expand z=some w) : publicRun reject parent z=parent w :=
  @Projection.lift_ok A Compact Full expand reject parent z w ok
theorem publicRun_reject {A : Type} (reject : A) (parent : Full → A) {z : Compact}
    (bad : expand z=none) : publicRun reject parent z=reject :=
  @Projection.lift_no A Compact Full expand reject parent z bad

end ShrincsGolfCandidate.SparseJoint
