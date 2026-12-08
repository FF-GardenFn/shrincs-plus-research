import ShrincsGolfCandidate.Tail7.Security.AbsTop
import ShrincsGolfCandidate.Tail7.Security.Static
import ShrincsGolfCandidate.Tail7.Security.Complete

/-!
Scratch (`s-abs`): the discharge of `Abs.ReduceFacts` exactly as `Tail7/Secure.lean` writes it for the
`Reduce` chain, against the `Abs` names; `WPT` stays a hypothesis here (no import of `WPT.lean`).
-/

namespace ShrincsGolfCandidate.Tail7.AbsSecureCheck

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Tail7.Security

attribute [local irreducible] footprint
attribute [local irreducible] keygenIdeal7 signIdeal7 verifyIdeal7 keygenIdeal signIdeal verifyIdeal

/-- The fixed-oracle facts the reduction consumes (the body of `Secure.reduceFacts`). -/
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

/-- Ideal security of `idealProgram7` from `Abs.WPT` alone. -/
theorem idealSecure_of_wpt (hWPT : Abs.WPT) : IdealSecure (sizes := sizes7) idealProgram7 :=
  Abs.idealSecure7 completeM reduceFacts hWPT

#print axioms reduceFacts
#print axioms idealSecure_of_wpt

end ShrincsGolfCandidate.Tail7.AbsSecureCheck
