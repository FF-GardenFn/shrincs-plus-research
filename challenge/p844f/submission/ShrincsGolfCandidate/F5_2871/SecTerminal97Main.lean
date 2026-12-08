import ShrincsGolfCandidate.F5_2871.SecTerminal97Replay

/-! SALT97 terminal analysis: `terminal97` (frozen statement of SecTerminal97 6ae55d12) from parts A + B
(`terminal_replay97`) and C (`observed_terminal_clear97`), as F5's `terminal_probability_of_audit`. Once both parts
are proved this proof replaces the `sorry` in SecTerminal97.lean (statement unchanged). -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

attribute [local irreducible] observedWithKey97 sampleObservedWorld97 sampleObservedGame97 in
theorem terminal97_of_parts (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat)
    (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127) :
    Pr[fun z => observedWin97 z ∨ observedKey97 z ∨ observedFlagLoss97 Salt97Laws.coverF z ∨ bindingFlag97 z |
        observedWithKey97 a Q] ≤
      Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 Salt97Laws.coverF z) ∨
          (bindingFlag97 z ∨ observedWots97 z)) ∨ observedCoverage97 z | observedWithKey97 a Q] := by
  apply probEvent_mono
  intro z run event
  by_contra absent
  have noKey : ¬ observedKey97 z := fun h => absent (Or.inl (Or.inl (Or.inl h)))
  have noFlag : ¬ observedFlagLoss97 Salt97Laws.coverF z := fun h => absent (Or.inl (Or.inl (Or.inr h)))
  have noBinding : ¬ bindingFlag97 z := fun h => absent (Or.inl (Or.inr (Or.inl h)))
  have noWots : ¬ observedWots97 z := fun h => absent (Or.inl (Or.inr (Or.inr h)))
  have noCoverage : ¬ observedCoverage97 z := fun h => absent (Or.inr h)
  have win : observedWin97 z :=
    event.resolve_right (fun h => h.elim noKey (fun h => h.elim noFlag noBinding))
  obtain ⟨x, returned, f, forgery, yes, fresh⟩ := win
  have same : x = (some f, true) := Prod.ext forgery yes
  rw [same] at returned
  have replay := terminal_replay97 layout image a Q enough small z run noKey noFlag noBinding noWots noCoverage f
    returned fresh
  obtain ⟨d, e, base, sk, s, hd, he, ran, htgt, rep, gc, read, attempt, checks⟩ := replay
  have noOverflow : z.1.1.state.1.count ≤ Salt97.EARLY_CAP := by
    by_contra h
    exact noFlag (Or.inl (Nat.lt_of_not_le h))
  have noCoverF : ¬ coverFState z.1.1.state := fun h => noFlag (Or.inr h)
  exact observed_terminal_clear97 d e _ (digestOnly_blindGame _ _ a Q) hd he z.1.1 ran
    (Bool.eq_false_iff.mpr noCoverage) noOverflow noCoverF base sk f.message f.signature htgt s rep _ gc read fresh
    attempt checks

#print axioms terminal97_of_parts

end ShrincsGolfCandidate.F5_2871.SecFinish
