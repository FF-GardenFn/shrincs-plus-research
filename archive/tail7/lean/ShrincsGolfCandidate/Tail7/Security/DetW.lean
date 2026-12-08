import ShrincsGolfCandidate.Tail7.Security.TailDef
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899C

/-!
# Tail7 security: the detached game with the tail (the lead's interface file)

The meeting point of the `Front` package (trimmed real game to detached game, with the weight) and the `Back`
package (detached game to the numeric bound, with the weight). Nobody else edits this file.

`detachedWinStW sgn Q adv c` is the parent's averaged detached game (`detachedWinSt`, `BlindSim2899C.lean`)
followed, on the same lazy oracle, by the tail `tailComp c ω.v`; it returns the final detached state and the
tail's result. The weight is the event that the second component is `true`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

/-- The averaged detached game with the tail appended on the same oracle. -/
noncomputable def detachedWinStW (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat) :
    ProbComp (DetState × Bool) :=
  sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal sgn ω Q adv >>= fun st =>
      tailComp c ω.v >>= fun w => pure (st, w))).run' ∅

end ShrincsGolfCandidate.Tail7.Security
