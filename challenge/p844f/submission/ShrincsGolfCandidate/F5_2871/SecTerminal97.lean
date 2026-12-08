import ShrincsGolfCandidate.F5_2871.SecTerminal97Main

/-! SALT97 monitor part [terminal] (frozen statement; S5 / S6). On the flagged observed game a won forgery
with no key, flag-loss, binding, WOTS or coverage event is impossible (counterpart of `terminal_probability_of_audit`).
New against the SALT64 proof: a forgery whose `H_MSG` cell was answered by an early hit (a cap cell) is either covered
by the rest of the cap set (`coverF`) or uncovered (the usual exposure argument). -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

attribute [local irreducible] observedWithKey97 sampleObservedWorld97 sampleObservedGame97 in
theorem terminal97 (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat)
    (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127) :
    Pr[fun z => observedWin97 z ∨ observedKey97 z ∨ observedFlagLoss97 Salt97Laws.coverF z ∨ bindingFlag97 z |
        observedWithKey97 a Q] ≤
      Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 Salt97Laws.coverF z) ∨
          (bindingFlag97 z ∨ observedWots97 z)) ∨ observedCoverage97 z | observedWithKey97 a Q] :=
  terminal97_of_parts layout image a Q enough small

end ShrincsGolfCandidate.F5_2871.SecFinish
