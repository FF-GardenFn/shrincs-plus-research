import ShrincsGolfCandidate.F5_2871.SecTop97
import ShrincsGolfCandidate.F5_2871.SecFinishTransfer

/-!
# SALT97 transfer monitor: the parts of `monitor`

`security_of_observed_transfer97'` leaves the overflow / flagged-cover facts and the transfer `monitor`.
This file splits `monitor` the way `security_from_terminal_and_wots` splits the SALT64 monitor, now on the
flagged observed game `observedWithKey97`:
* `transfer`: the planted run reduces to a win, key, flag-loss or binding event of the flagged game
  (the first-touch seam S1'c under `DigestMemo97`, then `presample97`);
* `terminal`: a win with no key, flag-loss, binding, WOTS or coverage event is impossible (S5 / S6);
* `frame`, `wots`: the binding charges of the flagged game (counterparts of `bindingFlag_charge` and
  `observedWots_charge`).
The assembly (`monitor97_of_parts`, `security97_of_parts`) is proved.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

/-- A won forgery in the flagged observed game. -/
def observedWin97 (z : ObservedWorld97 × SecretKey) : Prop :=
  ∃ x, z.1.1.value.1.1 = some x ∧ Won x z.1.1.value.1.2.log

/-- The binding monitor's flag in the flagged observed game. -/
def bindingFlag97 (z : ObservedWorld97 × SecretKey) : Prop :=
  z.1.1.value.2.2 = true

/-- A WOTS threat among the traced queries of the flagged observed game. -/
def observedWots97 (z : ObservedWorld97 × SecretKey) : Prop :=
  ∃ q ∈ observedTrace97 z, CachedWotsThreat z.1.2.1 z.1.1.value.1.2.circuit q

/-- Counterpart of `combined_binding_charge`. -/
theorem combined_binding_charge97 (a : F5Adversary) (Q : Nat)
    (frame : Pr[bindingFlag97 | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map frameRate).sum))
    (wots : Pr[observedWots97 | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map wotsRate).sum)) :
    Pr[fun z => bindingFlag97 z ∨ observedWots97 z | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q)
        (fun z => ((observedTrace97 z).map Security.bindingRate).sum) := by
  refine (probEvent_or_le _ _ _).trans ((add_le_add frame wots).trans ?_)
  rw [← expectedValue_add]
  apply expectedValue_mono; intro z
  let qs := observedTrace97 z
  change (qs.map frameRate).sum + (qs.map wotsRate).sum ≤ (qs.map Security.bindingRate).sum
  induction qs with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero, le_rfl]
  | cons q qs ih =>
    simpa only [List.map_cons, List.sum_cons, add_add_add_comm] using
      add_le_add (wots_and_frameRate q) ih

/-- The SALT97 transfer monitor from its four parts (counterpart of `security_from_terminal_and_wots`). -/
theorem monitor97_of_parts (layout : Layout) (image : Program → Riscv.Image)
    (coverF : ObservedGame97 → Prop) (a : F5Adversary) (Q : Nat) (residual : Finset Query)
    (transfer : Pr[CutWin Won Q | plantedRun layout image a residual] ≤
      Pr[fun z => observedWin97 z ∨ observedKey97 z ∨ observedFlagLoss97 coverF z ∨ bindingFlag97 z |
        observedWithKey97 a Q])
    (terminal : Pr[fun z => observedWin97 z ∨ observedKey97 z ∨ observedFlagLoss97 coverF z ∨ bindingFlag97 z |
        observedWithKey97 a Q] ≤
      Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 coverF z) ∨ (bindingFlag97 z ∨ observedWots97 z)) ∨
        observedCoverage97 z | observedWithKey97 a Q])
    (frame : Pr[bindingFlag97 | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map frameRate).sum))
    (wots : Pr[observedWots97 | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map wotsRate).sum)) :
    ∃ (residual : Finset Query) (binding : ObservedWorld97 × SecretKey → Prop),
      Pr[CutWin Won Q | plantedRun layout image a residual] ≤
        Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 coverF z) ∨ binding z) ∨ observedCoverage97 z |
          observedWithKey97 a Q] ∧
      Pr[binding | observedWithKey97 a Q] ≤
        expectedValue (observedWithKey97 a Q)
          (fun z => ((observedTrace97 z).map Security.bindingRate).sum) :=
  ⟨residual, fun z => bindingFlag97 z ∨ observedWots97 z, transfer.trans terminal,
    combined_binding_charge97 a Q frame wots⟩

/-- **SALT97 security from its parts.** The residual hypotheses: the overflow and flagged-cover facts, the
transfer to the flagged game (S1'/S2'), the terminal analysis (S5/S6) and the two binding charges of the flagged
game. -/
theorem security97_of_parts (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image)
    (coverF : ObservedGame97 → Prop)
    (overflow : ∀ (a : F5Adversary) (Q : Nat), Q < 2 ^ 127 → ∀ g : BlindCore.Table Address,
      Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        ((2 : ℝ≥0∞) ^ 367)⁻¹)
    (flagged : ∀ (a : F5Adversary) (Q : Nat), Q < 2 ^ 127 → ∀ g : BlindCore.Table Address,
      Pr[coverF | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ * capDensityMean97 g)
    (residual : F5Adversary → Nat → Finset Query)
    (transfer : ∀ (a : F5Adversary) (Q : Nat), KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      Pr[CutWin Won Q | plantedRun layout image a (residual a Q)] ≤
        Pr[fun z => observedWin97 z ∨ observedKey97 z ∨ observedFlagLoss97 coverF z ∨ bindingFlag97 z |
          observedWithKey97 a Q])
    (terminal : ∀ (a : F5Adversary) (Q : Nat), KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      Pr[fun z => observedWin97 z ∨ observedKey97 z ∨ observedFlagLoss97 coverF z ∨ bindingFlag97 z |
          observedWithKey97 a Q] ≤
        Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 coverF z) ∨ (bindingFlag97 z ∨ observedWots97 z)) ∨
          observedCoverage97 z | observedWithKey97 a Q])
    (frame : ∀ (a : F5Adversary) (Q : Nat), KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      Pr[bindingFlag97 | observedWithKey97 a Q] ≤
        expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map frameRate).sum))
    (wots : ∀ (a : F5Adversary) (Q : Nat), KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      Pr[observedWots97 | observedWithKey97 a Q] ≤
        expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map wotsRate).sum)) :
    (f5Sub layout image).Security :=
  security_of_observed_transfer97' layout image href hcalls coverF overflow flagged
    (fun a Q enough small => monitor97_of_parts layout image coverF a Q (residual a Q) (transfer a Q enough small)
      (terminal a Q enough small) (frame a Q enough small) (wots a Q enough small))

end ShrincsGolfCandidate.F5_2871.SecFinish
