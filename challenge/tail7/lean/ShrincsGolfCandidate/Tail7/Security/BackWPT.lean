import ShrincsGolfCandidate.Tail7.Security.BackFinal
import ShrincsGolfCandidate.Tail7.Security.Front

/-!
# Tail7 security, package `Back`: WPT with the `Front` package plugged in

`wpt_of_front` (`BackFinal.lean`) takes the `Front` package's two inequalities and the domain fact as explicit
hypotheses. This file discharges them from `Front.lean` (`trimmedW_ideal_le_detachedW`,
`detachedWinStW_weight_eq`) and `FrontBase.lean` (`footprint_tailComp_subset_tailDomain`) with the overlay's
`tailDomain_subset_allDomain`, so that WPT is left with the single hypothesis `WInner c` (the `WPot` package).
Kept apart from `Back.lean` and `BackFinal.lean` so that those two do not depend on the `Front` files.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Tail7
open scoped ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS

/-- The tail's queries lie in the patched `allDomain` for every `c ≤ SEARCH_CAP`. -/
theorem back_hDomT {c : Nat} (hc : c ≤ SEARCH_CAP) (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    DomT sgn Q adv c :=
  fun v _ hq => tailDomain_subset_allDomain sgn Q adv (footprint_tailComp_subset_tailDomain hc v hq)

/-- **WPT modulo the `WPot` package.** For every adversary, `1 ≤ Q ≤ 2^127` and `c ≤ SEARCH_CAP`, given the
    weighted inner bound `WInner c`. -/
theorem wpt_of_inner (Q : ℕ) (hQ1 : 1 ≤ Q) (hQ : Q ≤ 2 ^ 127) (adv : Adversary bgs4Sizes) {c : ℕ}
    (hc : c ≤ SEARCH_CAP) (hInner : WInner c) :
    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] :=
  wpt_of_front Q hQ1 hQ adv c (back_hDomT hc signPlain Q adv) hInner
    (trimmedW_ideal_le_detachedW adv Q hc) (detachedWinStW_weight_eq signPlain Q adv hc).le

#print axioms back_hDomT
#print axioms wpt_of_inner

end ShrincsGolfCandidate.Tail7.Security
