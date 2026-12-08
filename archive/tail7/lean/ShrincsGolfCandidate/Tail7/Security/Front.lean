import ShrincsGolfCandidate.Tail7.Security.FrontDetach
import ShrincsGolfCandidate.Tail7.Security.FrontCap

/-!
# Tail7 security, package `Front`: the first half of the parent's chain with the weight

`tail7/SECURITY-ROUTE.md`, sections 5 and 7: from the trimmed real game with the weight to the detached game with
the tail. The parts:

* `FrontBase.lean`: deliverable 0 (the domain) and the deterministic half of deliverable 2.
* `FrontDetach.lean`: deliverable 2 (the overlay law), 3 (the detach step) and 4 (the weight on the detached side).
* `FrontCap.lean`: deliverable 1 (the signer cap with the weight).

This file states deliverable 5, the combination for the scheme's `idealProgram` (the capped signer).
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Tail7
open scoped ENNReal

/-- **Deliverable 5.** The trimmed game of `idealProgram` with the weight is at most the detached game of the plain
    signer ending bad with the tail succeeding, plus `2^-145` times the weight's probability. -/
theorem trimmedW_ideal_le_detachedW (adv : Adversary bgs4Sizes) (Q : Nat) {c : Nat} (hc : c ≤ SEARCH_CAP) :
    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW signPlain Q adv c] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] :=
  (trimmedW_ideal_le_plain adv Q c).trans
    (add_le_add (trimmedW_le_detachedW signIface_plain adv Q hc) le_rfl)

#print axioms trimmedW_ideal_le_detachedW
#print axioms trimmedW_ideal_le_plain
#print axioms trimmedW_le_detachedW
#print axioms trimmedW_eq_realOnSecrets
#print axioms detachedWinStW_weight_eq
#print axioms eval_fparM_fullOverlay
#print axioms footprint_gameTrimmedW_subset_allDomain
#print axioms footprint_detachedTail_subset_allDomain

end ShrincsGolfCandidate.Tail7.Security
