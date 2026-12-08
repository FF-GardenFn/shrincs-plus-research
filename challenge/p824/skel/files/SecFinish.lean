import ShrincsGolfCandidate.M167_2832.Budgets
import ShrincsGolfCandidate.M167_2832.SecPadFailure
import ShrincsGolfCandidate.M167_2832.SecProjHBound
import ShrincsGolfCandidate.M167_2832.SecProjO2Main

/-!
# `M167_2832` Final Security Closure & Parameterized Certificate (`SecFinish.lean`)

Zero dependency on `Bgs4.Scheme` or `Machine/`. Assembles:
1. `O5_m167_full`: extends `MaxFormClosure.O5_m167` to absorb the full fixed-error slack
   `3 * epsPR + exp(-255) + 2^-145 + 2^-136 + 2^-157` in addition to the tail in `betaM167`.
2. `ideal_secure_m167`: full strong-unforgeability theorem
   `IdealSecure (sizes := M167Sizes) idealProgram`.
3. `m167_certificate_of_machine`: parameterized `ShrincsGolf.Certificate (m167Sub layout image) C`
   for any admitted RV64IM `(layout, image)` satisfying `OutputRefines`, `CompRefines`,
   `CallsDom`, `Termination`, and `VerificationCycles C` (`C ≤ 564,400`).
-/

namespace ShrincsGolfCandidate.M167_2832.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccSummary160 (MU_TOT_160 M2_B6_256)
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.PRTail (epsPR)
open ShrincsGolfCandidate.M167_2832.Budgets
  (M167Sizes m167Sub idealProgram OutputRefines CompRefines
   submission_completeness submission_compressionBudgets submission_verificationCompressionLimit)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecProjH
open ShrincsGolfCandidate.M167_2832.SecProjO2
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (detGame ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail (exp_neg255_le)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false
attribute [local irreducible] idealProgram keygenIdeal

/-! ### 1. Extended `O5` closure, including the pad loss for the whole key -/

theorem O5_m167_full {Q : Nat} (hQlo : Q_MIN_M167 ≤ Q) (hQhi : Q ≤ 2 ^ 127) :
    betaM167 Q +
      ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 157)) ≤
      (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := sorry

/-- The arithmetic handoff of SECURITY §7.10, under its row-specific name. -/
theorem O5_z2_full {Q : Nat} (hlo : Q_MIN_M167 ≤ Q) (hhi : Q ≤ 2^127) :
    betaM167 Q +
      (3 * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1/2 : ℝ)^145) + ENNReal.ofReal (((2 : ℝ)^136)⁻¹) +
       ENNReal.ofReal ((1/2 : ℝ)^157)) ≤ (Q : ℝ≥0∞) / 2^SECURITY_BITS := sorry

/-! ### 2. Full Strong-Unforgeability Theorem (`ideal_secure_m167`) -/

private theorem otherCountO_eq_otherCount (st : DetState) : otherCountO st = otherCount st := sorry

/-- Convert the masked transfer's dyadic fractions to the real powers used by O5. -/
private theorem fr_one_two_pow (n : Nat) :
    fr 1 (2 ^ n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := sorry

/-- The top scan can return no public key. Such a run cannot win the counted game. -/
theorem pilot_keygen_failure_le (sk : SecretKey) :
    Pr[fun pk => pk = none | withRandomOracle (keygenIdeal sk)] ≤ (1 / 2 : ℝ≥0∞) ^ 294 := sorry

/-- Strong unforgeability of the 2,822-byte row in the organizer's counted experiment. -/
theorem ideal_secure_m167 (hPair : PairLoHyp m2LoCapR) : IdealSecure (sizes := M167Sizes) idealProgram := sorry

/-! ### 3. Parameterized `ShrincsGolf.Certificate` Assembly -/

/-- Complete `M167_2832` certificate parameterized over any RV64IM `(layout, image)` satisfying
    machine refinement, termination, and verification-cycle bounds. -/
theorem m167_certificate_of_machine
    {layout : Layout} {image : Program → Riscv.Image} {C : Nat}
    (hPair : PairLoHyp m2LoCapR)
    (hadm : (m167Sub layout image).Admission)
    (href : OutputRefines layout image)
    (hcomp : CompRefines layout image)
    (hcalls : CallsDom layout image)
    (hcyc : (m167Sub layout image).VerificationCycles C)
    (hclim : C ≤ 564400)
    (hterm : (m167Sub layout image).Termination) :
    ShrincsGolf.Certificate (m167Sub layout image) C := sorry

end ShrincsGolfCandidate.M167_2832.SecFinish
