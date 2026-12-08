import ShrincsGolfCandidate.Tail7.Security.BackWPT
import ShrincsGolfCandidate.Tail7.Security.WPot

/-!
# Tail7 security: the weighted bound for one stopping counter, with nothing left open (the lead's file)

`wpt` is the meeting point stated in `WeightGame.lean` and `tail7/SECURITY-ROUTE.md`, section 7: for every
adversary of the parent's signature size, every `1 ≤ Q ≤ 2^127` and every `c ≤ SEARCH_CAP`, the trimmed game of
the parent's `idealProgram` with the weight `fparM c` multiplied in is at most `Q / 2^127` times the weight's own
probability.

It joins three packages:

* `Front` (`trimmedW_ideal_le_detachedW`, `detachedWinStW_weight_eq`): trimmed game to detached game;
* `Back` (`wpt_of_inner`): detached game to the numeric bound, given the weighted inner bound `WInner c`;
* `WPot` (`inner_finalBadO_weighted_le`): the weighted inner bound.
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

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS

/-- The weighted inner bound holds for every counter. -/
theorem wInner (c : Nat) : WInner c :=
  fun _ hSite hSeed sgn baseH prfMsg wotsRaw Q adv v0 =>
    inner_finalBadO_weighted_le hSite hSeed sgn baseH prfMsg wotsRaw Q adv v0 c

/-- **WPT.** No hypothesis beyond the ranges of `Q` and `c`. -/
theorem wpt (Q : ℕ) (hQ1 : 1 ≤ Q) (hQ : Q ≤ 2 ^ 127) (adv : Adversary bgs4Sizes) {c : ℕ}
    (hc : c ≤ SEARCH_CAP) :
    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] :=
  wpt_of_inner Q hQ1 hQ adv hc (wInner c)

#print axioms wInner
#print axioms wpt

end ShrincsGolfCandidate.Tail7.Security
