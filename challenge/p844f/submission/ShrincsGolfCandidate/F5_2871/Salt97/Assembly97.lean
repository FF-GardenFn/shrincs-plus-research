import ShrincsGolfCandidate.F5_2871.Salt97.SplitBridge
import ShrincsGolfCandidate.F5_2871.Salt97.SplitC3
import ShrincsGolfCandidate.F5_2871.Salt97.SplitRawStep
import ShrincsGolfCandidate.F5_2871.Salt97.SplitSignStep
import ShrincsGolfCandidate.F5_2871.Salt97.SplitOneStep
import ShrincsGolfCandidate.F5_2871.Salt97.SplitCap
import ShrincsGolfCandidate.F5_2871.Salt97.Margin97
import ShrincsGolfCandidate.F5_2871.SecGame97Budget

/-!
# SALT97: the assembly

Under the C3-against-coverage route the old `Coupling.FlagCoupling` (with its per-trace `flaggedCover`
field) is retired. Lane P's top facts, on the observed game `sampleObservedGame97`, are:
* `salt97_overflow_obs`: the flag-cap overflow `≤ 2^-367` (`SplitBridge.salt97_overflow`, with P3 and
  `tapeBlindGame_tag3`);
* `flaggedCover97`: the C3 budget against the cap-set density, folded into coverage by `Cover97.hc_margin`.
The seams of the transfer are re-exported by import: `raw_step97` (SplitRawStep), `sign_step97` (SplitSignStep),
`digestMemo97_memo97` (Laws), `walkInv_*` / `sign97_tape` / `sign97_digest` / `raw97_flag` (SplitOneStep),
`walkInv_raw97` / `walkInv_sign97` / `accepted_on_cap` (SplitCap), `presample97` (SplitPresample).

P3 enters as the hypothesis `P3` in its frozen shape, so this file does not
wait on its proof; the integrator passes `@LawsP3.flags_FMHyp_E`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec SecCodec BgsCode BgsCover
open SecPlantedTransfer
open SecPlanting (Words structuredQueries)
open SecObserve97 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

/-- The frozen shape of P3. -/
def P3Statement : Prop :=
  ∀ {α : Type} (tgt : Nat → Nat) (p : OracleComp SecAdvance.TapeSpec α) (N : Nat), Tag3Bound p N →
    Salt97.EarlyTail.FMHyp ((simulateQ (programmed97 tgt) p).run (init97 [] [])) (fun z => z.2.count) N (qHit tgt)

/-- **Lane-P top fact 1: the flag-cap overflow on the observed game** (any keyed gate `tgt`). -/
theorem salt97_overflow_obs (P3 : P3Statement) (tgt : Nat → Nat) (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat) (small : Q ≤ 2 ^ 127) :
    Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 tgt) g hi a Q] ≤ ((2 : ℝ≥0∞) ^ 367)⁻¹ :=
  salt97_overflow g hi a Q small (P3 tgt (tapeBlindGame g hi a Q) (Q - KEYGEN_CALLS) (tapeBlindGame_tag3 g hi a Q))

/-- SecTop97's `overflow` hypothesis, verbatim. -/
theorem salt97_top_overflow (P3 : P3Statement) (a : F5Adversary) (Q : Nat) (small : Q < 2 ^ 127)
    (g : BlindCore.Table Address) :
    Pr[fun z => Salt97.EARLY_CAP < flagCount z | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
      ((2 : ℝ≥0∞) ^ 367)⁻¹ :=
  salt97_overflow_obs P3 (tableTgt g) g (fun _ => 0) a Q small.le

/-- SecTop97's `flagged` hypothesis, verbatim: `flaggedCover97`. -/
theorem salt97_top_flagged (a : F5Adversary) (Q : Nat) (small : Q < 2 ^ 127) (g : BlindCore.Table Address) :
    Pr[coverF | (sampleObservedGame97 (tableTgt g)) g (fun _ => 0) a Q] ≤
      (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 50)⁻¹ *
        expectedValue (sampleEarly (tableTgt g) LIFETIME >>= fun d =>
          sampleEarly (tableTgt g) Salt97.EARLY_CAP >>= fun e => pure (capHistory d e))
          (SecCoverage.density (tableTgt g)) :=
  flaggedCover97 (tgt := tableTgt g) g (fun _ => 0) a Q small.le

#print axioms salt97_overflow_obs
#print axioms salt97_top_overflow
#print axioms salt97_top_flagged

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
