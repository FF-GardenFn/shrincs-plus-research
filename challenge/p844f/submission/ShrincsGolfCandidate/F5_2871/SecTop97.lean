import ShrincsGolfCandidate.F5_2871.SecGame97Cover
import ShrincsGolfCandidate.F5_2871.Salt97.Coupling

/-!
# SALT97 top bound on the flagged observed game: the interface between the transfer chain and the rates

`observedWorld97_ideal_bound` is the SALT97 counterpart of `observedWorld_ideal_bound` on `sampleObservedGame97`. It
takes every fact as a hypothesis, so it is proved now and fixes the shapes the remaining work must supply:
* `overflow`: more than `EARLY_CAP` early hits has probability at most `2^-367`;
* `flagged`: a covered flagged answer (`coverF`) is billed against the coverage term at `Q · 2^-50 · E[density]`
  ;
* `charge`: the one-step coverage charge of the flagged step on every cap set (`StepCharge97`, handler fact);
* `transfer`: the reduction of the planted run to the flagged observed game (seams S1'/S2'/S5/S6);
* `charged`: the binding charge (as today).
Coverage is the cap-set coverage at the margin rate plus the flagged cover (`hc_margin`); `ha` is the overflow alone.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

abbrev ObservedWorld97 :=
  ObservedGame97 × BlindCore.Table Address × SecBlindGame.HighTable Address

noncomputable def sampleObservedWorld97 (a : F5Adversary) (Q : Nat) : ProbComp ObservedWorld97 := do
  let g ← $ᵗ BlindCore.Table Address
  let hi : SecBlindGame.HighTable Address := fun _ => 0
  let out ← (sampleObservedGame97 (tableTgt g)) g hi a Q
  pure (out, g, hi)

noncomputable def observedWithKey97 (a : F5Adversary) (Q : Nat) : ProbComp (ObservedWorld97 × SecretKey) :=
  sampleObservedWorld97 a Q >>= fun out => (fun sk => (out, sk)) <$> ($ᵗ SecretKey)

def observedTrace97 (z : ObservedWorld97 × SecretKey) : List Query := z.1.1.value.1.2.trace

def observedKey97 (z : ObservedWorld97 × SecretKey) : Prop :=
  ∃ q ∈ observedTrace97 z, Security.SecretRequest z.2 q

/-- The flag loss of a run: more early hits than early cells, or a covered flagged answer. -/
def observedFlagLoss97 (coverF : ObservedGame97 → Prop) (z : ObservedWorld97 × SecretKey) : Prop :=
  Salt97.EARLY_CAP < flagCount z.1.1 ∨ coverF z.1.1

def observedCoverage97 (z : ObservedWorld97 × SecretKey) : Prop := z.1.1.hit = true

theorem observedWithKey97_budget (a : F5Adversary) (Q : Nat)
    (z : ObservedWorld97 × SecretKey) (run : z ∈ support (observedWithKey97 a Q)) :
    (observedTrace97 z).length ≤ Q - KEYGEN_CALLS := by
  rw [observedWithKey97, mem_support_bind_iff] at run
  obtain ⟨world, draw, paired⟩ := run
  rw [support_map] at paired
  obtain ⟨_, _, rfl⟩ := paired
  simp only [sampleObservedWorld97, mem_support_bind_iff, mem_support_pure_iff] at draw
  obtain ⟨g, _, out, ran, rfl⟩ := draw
  rw [sampleObservedGame97, mem_support_bind_iff] at ran
  obtain ⟨d, _, ran⟩ := ran
  rw [mem_support_bind_iff] at ran
  obtain ⟨e, _, ran⟩ := ran
  exact tapeBlindGame_budget g (fun _ => 0) a Q out.value
    (observe97_support_value (capHistory d e) _ (init97 d e, d) out ran)

theorem observedWithKey97_forget (a : F5Adversary) (Q : Nat) (f : ObservedGame97 → ENNReal) :
    expectedValue (observedWithKey97 a Q) (fun z => f z.1.1) =
      expectedValue ($ᵗ BlindCore.Table Address) (fun g =>
        expectedValue ((sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q) f) := by
  simp only [observedWithKey97, sampleObservedWorld97, map_eq_pure_bind, SecCoverage.mean_bind,
    SecCoverage.mean_pure, SecCoverage.mean_const]

/-- The cap-set density mean of `flaggedCover97`'s bound. -/
noncomputable def capDensityMean97 (g : BlindCore.Table Address) : ℝ≥0∞ :=
  expectedValue (sampleEarly (tableTgt g) LIFETIME >>= fun d =>
    sampleEarly (tableTgt g) Salt97.EARLY_CAP >>= fun e => pure (capHistory d e))
    (SecCoverage.density (tableTgt g))

theorem capDensityMean97_le (g : BlindCore.Table Address) : capDensityMean97 g ≤ Salt97.Cover97.rLoM := by
  have h := capCoverage97 (tgt := tableTgt g) f5_coverageBound97_margin
  unfold capDensityMean97
  simpa only [SecCoverage.mean_bind, SecCoverage.mean_pure] using h

/-- **SALT97 top bound** on the flagged observed game. -/
theorem observedWorld97_ideal_bound (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (residual : Finset Query) (Q : Nat)
    (enough : KEYGEN_CALLS ≤ Q) (small : Q < 2 ^ 127)
    (coverF : ObservedGame97 → Prop)
    (overflow : ∀ g : BlindCore.Table Address,
      Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        ((2 : ℝ≥0∞) ^ 367)⁻¹)
    (flagged : ∀ g : BlindCore.Table Address,
      Pr[coverF | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ * capDensityMean97 g)
    (charge : ∀ (g : BlindCore.Table Address) d e, StepCharge97 (tableTgt g) (capHistory d e))
    (binding : ObservedWorld97 × SecretKey → Prop)
    (transfer : Pr[CutWin Won Q | plantedRun layout image a residual] ≤
      Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 coverF z) ∨ binding z) ∨ observedCoverage97 z |
        observedWithKey97 a Q])
    (charged : Pr[binding | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map Security.bindingRate).sum)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment (f5Sub layout image) Security.entries a (addedQueries a residual)] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  classical
  refine Salt97Top.planted_bound_of_monitor97 layout image a residual Q enough small (observedWithKey97 a Q)
    observedTrace97 observedKey97 (fun z => Salt97.EARLY_CAP < flagCount z.1.1)
    (fun z => observedCoverage97 z ∨ coverF z.1.1) binding ?_ (observedWithKey97_budget a Q) ?_ ?_ charged ?_
  · refine transfer.trans (probEvent_mono fun z _ h => ?_)
    rcases h with ((hk | hf) | hb) | hc
    · exact Or.inl (Or.inl (Or.inl hk))
    · rcases hf with ho | hcf
      · exact Or.inl (Or.inl (Or.inr ho))
      · exact Or.inr (Or.inr hcf)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr (Or.inl hc)
  · let trace : ObservedWorld97 → List Query := fun z => z.1.value.1.2.trace
    refine (Security.key_trace_bound (sampleObservedWorld97 a Q) trace).trans_eq ?_
    simp only [observedWithKey97, observedTrace97, map_eq_pure_bind, SecCoverage.mean_bind,
      SecCoverage.mean_pure, SecCoverage.mean_const, trace]
  · refine le_trans ?_ le_add_self
    rw [← SecCoverage.mean_indicator,
      observedWithKey97_forget a Q (fun z => if Salt97.EARLY_CAP < flagCount z then 1 else 0),
      ← SecCoverage.mean_const ($ᵗ BlindCore.Table Address) ((2 : ℝ≥0∞) ^ 367)⁻¹]
    apply expectedValue_mono
    intro g
    rw [SecCoverage.mean_indicator]
    exact overflow g
  · unfold observedCoverage97
    rw [← SecCoverage.mean_indicator,
      observedWithKey97_forget a Q (fun z => if z.hit = true ∨ coverF z then 1 else 0)]
    refine (expectedValue_mono _ (fun g => ?_)).trans_eq (SecCoverage.mean_const _ _)
    rw [SecCoverage.mean_indicator]
    exact Salt97.Cover97.hc_margin _ (fun z => z.hit = true) coverF Q (capDensityMean97 g)
      (observedGame97_coverage g (fun _ => 0) a Q f5_coverageBound97_margin (charge g)) (flagged g)
      (capDensityMean97_le g)

/-- SALT97 counterpart of `security_of_observed_transfer`: strong unforgeability from the flagged-game monitor
(transfer + binding charge per adversary) and the overflow / flagged-cover facts. -/
theorem security_of_observed_transfer97 (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image)
    (coverF : ObservedGame97 → Prop)
    (overflow : ∀ (a : F5Adversary) (Q : Nat), Q < 2 ^ 127 → ∀ g : BlindCore.Table Address,
      Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        ((2 : ℝ≥0∞) ^ 367)⁻¹)
    (flagged : ∀ (a : F5Adversary) (Q : Nat), Q < 2 ^ 127 → ∀ g : BlindCore.Table Address,
      Pr[coverF | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ * capDensityMean97 g)
    (charge : ∀ (g : BlindCore.Table Address) d e, StepCharge97 (tableTgt g) (capHistory d e))
    (monitor : ∀ (a : F5Adversary) (Q : Nat), KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      ∃ (residual : Finset Query) (binding : ObservedWorld97 × SecretKey → Prop),
        Pr[CutWin Won Q | plantedRun layout image a residual] ≤
          Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 coverF z) ∨ binding z) ∨ observedCoverage97 z |
            observedWithKey97 a Q] ∧
        Pr[binding | observedWithKey97 a Q] ≤
          expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map Security.bindingRate).sum)) :
    (f5Sub layout image).Security := by
  apply f5_security_of_bounded_ideal layout image href hcalls
  intro a Q enough small
  obtain ⟨residual, binding, transfer, charged⟩ := monitor a Q enough small
  exact ⟨addedQueries a residual, observedWorld97_ideal_bound layout image a residual Q enough small
    coverF (overflow a Q small) (flagged a Q small) charge binding transfer charged⟩

/-- `security_of_observed_transfer97` with the handler fact discharged (`stepCharge97`): the residual is the
overflow / flagged-cover facts and the transfer monitor. -/
theorem security_of_observed_transfer97' (layout : Layout) (image : Program → Riscv.Image)
    (href : F5OutputRefines layout image) (hcalls : Security.F5CallsLowerBound layout image)
    (coverF : ObservedGame97 → Prop)
    (overflow : ∀ (a : F5Adversary) (Q : Nat), Q < 2 ^ 127 → ∀ g : BlindCore.Table Address,
      Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        ((2 : ℝ≥0∞) ^ 367)⁻¹)
    (flagged : ∀ (a : F5Adversary) (Q : Nat), Q < 2 ^ 127 → ∀ g : BlindCore.Table Address,
      Pr[coverF | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
        (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ * capDensityMean97 g)
    (monitor : ∀ (a : F5Adversary) (Q : Nat), KEYGEN_CALLS ≤ Q → Q < 2 ^ 127 →
      ∃ (residual : Finset Query) (binding : ObservedWorld97 × SecretKey → Prop),
        Pr[CutWin Won Q | plantedRun layout image a residual] ≤
          Pr[fun z => ((observedKey97 z ∨ observedFlagLoss97 coverF z) ∨ binding z) ∨ observedCoverage97 z |
            observedWithKey97 a Q] ∧
        Pr[binding | observedWithKey97 a Q] ≤
          expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map Security.bindingRate).sum)) :
    (f5Sub layout image).Security :=
  security_of_observed_transfer97 layout image href hcalls coverF overflow flagged
    (fun g d e => stepCharge97 (tgt := tableTgt g) (capHistory d e)) monitor

end ShrincsGolfCandidate.F5_2871.SecFinish
