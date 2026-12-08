import ShrincsGolfCandidate.Tail7.Security.AbsTop
import ShrincsGolfCandidate.Tail7.Security.WPT
import ShrincsGolfCandidate.Tail7.Security.Static
import ShrincsGolfCandidate.Tail7.Security.Complete

/-!
# Tail7: ideal security, with nothing assumed (the lead's file)

`idealSecure : IdealSecure (sizes := sizes7) idealProgram7`. The game reduction (`Security/AbsTop.lean`,
`Abs.idealSecure7`: the reduction with its heavy lemmas stated for abstract programs) takes two inputs, and both
are discharged here:

* `ReduceFacts completeM`: the fixed-oracle facts, from the `Static` package (the query swap, the stopping
  counter, key generation and signing under the swapped oracle, the call counts) and the `Complete` package
  (the verifier on the completed signature, swap invariance, the completion's cost);
* `WPT`: the weighted bound for one stopping counter, `Security.wpt` (`Security/WPT.lean`).
-/

namespace ShrincsGolfCandidate.Tail7.Secure

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Tail7.Security

attribute [local irreducible] footprint
attribute [local irreducible] keygenIdeal7 signIdeal7 verifyIdeal7 keygenIdeal signIdeal verifyIdeal

/-- The fixed-oracle facts the reduction consumes. -/
theorem reduceFacts : Abs.ReduceFacts completeM where
  hInv := fun _ hc => swapQ_involutive hc
  hWin := fun _ _ _ hc => winner_eq_some_iff hc
  hFpar := fun c h s => evalWithAnswerFn_fparM h c s
  hKg := fun _ _ _ hw => evalWithAnswerFn_keygenIdeal7_of_winner hw
  hKgNone := fun _ _ hw => evalWithAnswerFn_keygenIdeal7_of_winner_none hw
  hSg := fun _ _ m _ hw => evalWithAnswerFn_signIdeal7_of_winner m hw
  hKgCalls := fun h sk => calls_keygenIdeal7_ge h sk
  hVf := fun h m pk s => evalWithAnswerFn_verifyIdeal7_complete h m pk s
  hVfSwap := fun c h x => evalWithAnswerFn_swapHash_verifyIdeal c h x
  hCmSwap := fun c h m s => evalWithAnswerFn_swapHash_completeM c h m s
  hDrop := fun h m s => dropByte_complete7 h m s
  hCmCalls := fun h m s => calls_completeM_le h m s

/-- The weighted bound in the reduction's form. -/
theorem wptForm : Abs.WPT :=
  fun adv Q _ hQ1 hQ hc => wpt Q hQ1 hQ adv (Nat.le_of_lt hc)

/-- **Tail7 is secure in the ideal model.** -/
theorem idealSecure : IdealSecure (sizes := sizes7) idealProgram7 :=
  Abs.idealSecure7 completeM reduceFacts wptForm

#print axioms reduceFacts
#print axioms wptForm
#print axioms idealSecure

end ShrincsGolfCandidate.Tail7.Secure
