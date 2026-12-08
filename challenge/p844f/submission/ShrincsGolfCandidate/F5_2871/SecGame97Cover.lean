import ShrincsGolfCandidate.F5_2871.SecGame97Trace
import ShrincsGolfCandidate.F5_2871.SecCapCoverage97

/-!
# SALT97 observed game: the coverage term `hc` on the cap set

A covered fresh unflagged raw answer in the flagged observed game has probability at most `Q · rLo`, given the
one-step charge of the flagged step (`StepCharge97`, a property of the P1 handler) on every cap set.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

/-- **`hc` for the flagged game** (counterpart of `observedGame_coverage`). -/
theorem observedGame97_coverage (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    {r : ℝ≥0∞} (cov : CoverageBound97 (tableTgt g) r)
    (charge : ∀ d e, StepCharge97 (tableTgt g) (capHistory d e)) :
    Pr[fun z => z.hit = true | (sampleObservedGame97 (tableTgt g)) g hi a Q] ≤ (Q : ENNReal) * r := by
  have charged := adaptiveCapCoverage97 cov (Q - KEYGEN_CALLS) charge
    (fun _ _ => tapeBlindGame g hi a Q) (fun d e z ran =>
      observe97_blindGame_budget g hi (capHistory d e) a Q (init97 d e, d) z rfl ran)
  exact charged.trans (mul_le_mul' (by exact_mod_cast Nat.sub_le Q KEYGEN_CALLS) le_rfl)

end ShrincsGolfCandidate.F5_2871.SecFinish
