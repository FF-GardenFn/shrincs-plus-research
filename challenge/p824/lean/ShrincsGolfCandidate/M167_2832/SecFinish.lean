-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Budgets
import ShrincsGolfCandidate.M167_2832.SecTopFailure
import ShrincsGolfCandidate.M167_2832.SecProjHBound
import ShrincsGolfCandidate.M167_2832.SecProjO2Main

/-!
# `M167_2832` Final Security Closure & Parameterized Certificate (`SecFinish.lean`)

Zero dependency on `Bgs4.Scheme` or `Machine/`. Assembles:
1. `O5_m167_full`: extends `MaxFormClosure.O5_m167` to absorb the full fixed-error slack
   `3 * epsPR + exp(-255) + 2^-145 + 2^-136`.
2. `ideal_secure_m167`: full strong-unforgeability theorem
   `IdealSecure (sizes := M167Sizes) idealProgram`.
3. `m167_certificate_of_machine`: parameterized `ShrincsGolf.Certificate (m167Sub layout image) C`
   for any admitted RV64IM `(layout, image)` satisfying `OutputRefines`, `CompRefines`,
<<<<<<< ours
   `CallsDom`, `Termination`, and `VerificationCycles C` (`C ≤ 566,200`).
||||||| base
   `CallsDom`, `Termination`, and `VerificationCycles C` (`C ≤ 566,400`).
=======
   `CallsDom`, `Termination`, and `VerificationCycles C` (`C ≤ 565,000`).
>>>>>>> theirs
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
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (detGame ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail (exp_neg255_le)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false
attribute [local irreducible] M_WOTS sampleFullSecrets allDomain

/-! ### 1. Extended `O5` closure absorbing `BadHalfCasc` and 3× key-failure slack -/

theorem O5_m167_full {Q : Nat} (hQlo : Q_MIN_M167 ≤ Q) (hQhi : Q ≤ 2 ^ 127) :
    betaM167 Q +
      ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) ≤
      (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by unfold Q_MIN_M167 at hQlo; omega)
  have hexp : ENNReal.ofReal (Real.exp (-255)) ≤ ENNReal.ofReal (((2 : ℝ) ^ 367)⁻¹) :=
    ENNReal.ofReal_le_ofReal (by simpa [one_div] using exp_neg255_le)
  set slackR : ℝ := ((2 : ℝ) ^ 367)⁻¹ + (3 * epsPR + ((2 : ℝ) ^ 367)⁻¹ + (1 / 2 : ℝ) ^ 145 + ((2 : ℝ) ^ 136)⁻¹)
  have hslack_nn : 0 ≤ slackR := by dsimp only [slackR]; unfold epsPR; positivity
  have hfix : ENNReal.ofReal (Real.exp (-255)) +
      ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) ≤
      ENNReal.ofReal slackR := by
    have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal epsPR = ENNReal.ofReal (3 * epsPR) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hsum4 : (3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) ≤
        ENNReal.ofReal (3 * epsPR + ((2 : ℝ) ^ 367)⁻¹ + (1 / 2 : ℝ) ^ 145 + ((2 : ℝ) ^ 136)⁻¹) := by
      rw [h3]
      refine (add_le_add (add_le_add (add_le_add le_rfl hexp) le_rfl) le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by unfold epsPR; positivity) (by positivity),
          ← ENNReal.ofReal_add (by unfold epsPR; positivity) (by positivity),
          ← ENNReal.ofReal_add (by unfold epsPR; positivity) (by positivity)]
    refine (add_le_add hexp hsum4).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by unfold epsPR; positivity)]
  have htarget : (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS = ENNReal.ofReal ((Q : ℝ) / (2 : ℝ) ^ 127) := by
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 127),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [htarget]
  have hpowInv : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := fun n => by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hrearr : betaM167 Q +
      ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) =
      (Q : ℝ≥0∞) * ENNReal.ofReal B_m167R +
      (thetaM167 Q * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 95)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 95)⁻¹) ^ 2) +
        (thetaM167 Q)⁻¹ * ENNReal.ofReal m2R) +
      (ENNReal.ofReal (Real.exp (-255)) +
        ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
         ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹))) := by
    unfold betaM167; ring
  rw [hrearr]
  refine (add_le_add le_rfl hfix).trans ?_
  by_cases hQ95 : Q ≤ 2 ^ 95
  · have hth : thetaM167 Q = ENNReal.ofReal (((2 : ℝ) ^ 46)⁻¹) := by
      unfold thetaM167; rw [if_pos hQ95, hpowInv]
    have hthi : (thetaM167 Q)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ 46) := by
      unfold thetaM167; rw [if_pos hQ95, inv_inv, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hnnB : 0 ≤ (Q : ℝ) * B_m167R := mul_nonneg (Nat.cast_nonneg Q) B_m167R_nonneg
    have hnnM2 : 0 ≤ (2 : ℝ) ^ 46 * m2R := mul_nonneg (by positivity) m2R_nonneg
    have hnnTh : 0 ≤ ((2 : ℝ) ^ 46)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹) ^ 2) := by positivity
    rw [hthi, hth, hpowInv 95, ← ENNReal.ofReal_natCast Q,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hnnTh hnnM2,
      ← ENNReal.ofReal_add hnnB (add_nonneg hnnTh hnnM2),
      ← ENNReal.ofReal_add (add_nonneg hnnB (add_nonneg hnnTh hnnM2)) hslack_nn]
    apply ENNReal.ofReal_le_ofReal
    have hQloR : (65440 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQlo
    have hQ95R : (Q : ℝ) ≤ (2 : ℝ) ^ 95 := by exact_mod_cast hQ95
    have hsq : ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹) ^ 2 ≤ (Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹ := by
      have hle1 : (Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hQ95R
      nlinarith [mul_nonneg hQposR.le (inv_nonneg.mpr (show (0 : ℝ) ≤ (2 : ℝ) ^ 95 by positivity))]
    have hcoef : B_m167R + ((2 : ℝ) ^ 46)⁻¹ * (2 * ((2 : ℝ) ^ 95)⁻¹) +
        ((2 : ℝ) ^ 46 * m2R + slackR) / 65440 ≤ ((2 : ℝ) ^ 127)⁻¹ := by
      dsimp only [slackR]
      unfold B_m167R cMaxR cNumM167 cDenM167 aAccR muHiR m2LoCapR M2_LO_CAP_256 m2R epsPR
      unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
        HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG
        OccSummary160.MU_HI_160 OccSummary160.M2_B6_256 UNIT
      push_cast; norm_num
    have hdiv : ((2 : ℝ) ^ 46 * m2R + slackR) ≤ (Q : ℝ) * (((2 : ℝ) ^ 46 * m2R + slackR) / 65440) := by
      have hnn : 0 ≤ (2 : ℝ) ^ 46 * m2R + slackR := add_nonneg hnnM2 hslack_nn
      rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 65440)]
      nlinarith
    have hstep1 : ((2 : ℝ) ^ 46)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹) ^ 2) ≤
        (Q : ℝ) * (((2 : ℝ) ^ 46)⁻¹ * (2 * ((2 : ℝ) ^ 95)⁻¹)) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ((2 : ℝ) ^ 46)⁻¹ by positivity)
      linarith
    rw [div_eq_mul_inv]
    nlinarith
  · have hQ95gt : (2 : ℝ) ^ 95 ≤ (Q : ℝ) := by exact_mod_cast (show 2 ^ 95 ≤ Q by omega)
    have hQ127R : (Q : ℝ) ≤ (2 : ℝ) ^ 127 := by exact_mod_cast hQhi
    have hth : thetaM167 Q = ENNReal.ofReal (((2 : ℝ) ^ 78)⁻¹) := by
      unfold thetaM167; rw [if_neg hQ95, hpowInv]
    have hthi : (thetaM167 Q)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ 78) := by
      unfold thetaM167; rw [if_neg hQ95, inv_inv, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hnnB : 0 ≤ (Q : ℝ) * B_m167R := mul_nonneg (Nat.cast_nonneg Q) B_m167R_nonneg
    have hnnM2 : 0 ≤ (2 : ℝ) ^ 78 * m2R := mul_nonneg (by positivity) m2R_nonneg
    have hnnTh : 0 ≤ ((2 : ℝ) ^ 78)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹) ^ 2) := by positivity
    rw [hthi, hth, hpowInv 95, ← ENNReal.ofReal_natCast Q,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hnnTh hnnM2,
      ← ENNReal.ofReal_add hnnB (add_nonneg hnnTh hnnM2),
      ← ENNReal.ofReal_add (add_nonneg hnnB (add_nonneg hnnTh hnnM2)) hslack_nn]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹) ^ 2 ≤ (Q : ℝ) * ((2 : ℝ) ^ 127 * ((2 : ℝ) ^ 95)⁻¹ ^ 2) := by
      have h1 : (Q : ℝ) * (Q : ℝ) ≤ (Q : ℝ) * (2 : ℝ) ^ 127 := mul_le_mul_of_nonneg_left hQ127R hQposR.le
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ((2 : ℝ) ^ 95)⁻¹ ^ 2 by positivity)
      linarith
    have hcoef : B_m167R + ((2 : ℝ) ^ 78)⁻¹ * (((2 : ℝ) ^ 95)⁻¹ + (2 : ℝ) ^ 127 * ((2 : ℝ) ^ 95)⁻¹ ^ 2) +
        ((2 : ℝ) ^ 78 * m2R + slackR) / (2 : ℝ) ^ 95 ≤ ((2 : ℝ) ^ 127)⁻¹ := by
      dsimp only [slackR]
      unfold B_m167R cMaxR cNumM167 cDenM167 aAccR muHiR m2LoCapR M2_LO_CAP_256 m2R epsPR
      unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
        HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG
        OccSummary160.MU_HI_160 OccSummary160.M2_B6_256 UNIT
      push_cast; norm_num
    have hdiv : ((2 : ℝ) ^ 78 * m2R + slackR) ≤ (Q : ℝ) * (((2 : ℝ) ^ 78 * m2R + slackR) / (2 : ℝ) ^ 95) := by
      have hnn : 0 ≤ (2 : ℝ) ^ 78 * m2R + slackR := add_nonneg hnnM2 hslack_nn
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 95)]
      nlinarith
    have hstep1 : ((2 : ℝ) ^ 78)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 95)⁻¹) ^ 2) ≤
        (Q : ℝ) * (((2 : ℝ) ^ 78)⁻¹ * (((2 : ℝ) ^ 95)⁻¹ + (2 : ℝ) ^ 127 * ((2 : ℝ) ^ 95)⁻¹ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ((2 : ℝ) ^ 78)⁻¹ by positivity)
      linarith
    rw [div_eq_mul_inv]
    nlinarith

/-! ### 2. Full Strong-Unforgeability Theorem (`ideal_secure_m167`) -/

private theorem otherCountO_eq_otherCount (st : DetState) : otherCountO st = otherCount st := rfl

<<<<<<< ours
/-- The pilot can return no public key. This is a per-seed correctness loss;
the security experiment on this outcome has no adversary interaction. -/
theorem pilot_keygen_failure_le (sk : SecretKey) :
    Pr[fun pk => pk = none | withRandomOracle (keygenIdeal sk)] ≤ (1 / 2 : ℝ≥0∞) ^ 185 :=
  SecTopFailure.keygen_none_le sk

/-- Strong unforgeability of the 2,831-byte pilot. The detached game and the
message projection both stop on exhaustion, so the accepted additive budget
needs no conditioning factor and no per-request padding loss. -/
theorem ideal_secure_m167 : IdealSecure (sizes := M167Sizes) idealProgram := by
||||||| base
/-- **Main Ideal Security Theorem for `M167_2832` (`S = 2,832 B`, 100% Pure-Additive).** -/
theorem ideal_secure_m167 : IdealSecure (sizes := M167Sizes) idealProgram := by
=======
/-- **Main Ideal Security Theorem for `M167_2832` (`S = 2,825 B`, Truncated Quadratic Max-Form).** -/
theorem ideal_secure_m167 (hPair : PairLoHyp m2LoCapR) : IdealSecure (sizes := M167Sizes) idealProgram := by
>>>>>>> theirs
  intro adv Q hQ1
  by_cases hQlo : Q < Q_MIN_M167
  · rw [security_below_keygen adv Q hQlo]; exact bot_le
  · have hQge : Q_MIN_M167 ≤ Q := Nat.le_of_not_lt hQlo
    by_cases hQhi : Q ≤ 2 ^ 127
    · set D := allDomain Q adv
      obtain ⟨hprojH, hprojHC, hprojO⟩ := detached_projH_explicit adv Q
      have hO := detached_finalBadOSafe_le adv Q
      have hO' : Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] ≤
          cMax * expectedValue (sampleEnv D adv)
            (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) := by
        simpa only [otherCountO_eq_otherCount, hprojO] using hO
      have hdet : Pr[= true | sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
            (simulateQ shared (detachedGame ω Q adv)).run' ∅] ≤
          expectedValue (sampleEnv D adv) (fun E =>
            r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
              Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) := by
        calc Pr[= true | sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
                (simulateQ shared (detachedGame ω Q adv)).run' ∅]
            ≤ Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] +
              Pr[fun st => finalBadH st = true | detachedWinSt Q adv] +
              Pr[fun st => BadHalfCasc st.sd | detachedWinSt Q adv] := detachedWin_le_split3 Q adv
          _ ≤ (cMax * expectedValue (sampleEnv D adv)
                (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) +
              expectedValue (sampleEnv D adv)
                (fun E => Pr[detBadH covBgs | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)])) +
              expectedValue (sampleEnv D adv)
                (fun E => Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) :=
              add_le_add (add_le_add hO' hprojH) hprojHC
          _ = expectedValue (sampleEnv D adv) (fun E =>
                r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
                  Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) := by
              rw [← expectedValue_const_mul', ← expectedValue_add, ← expectedValue_add]
              congr 1; funext E; unfold r97Cost; ring
      have hpt : ∀ E : Env,
          r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
            Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤
          (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) +
            (3 : ℝ≥0∞) * ind ((survivingPos E.e).card < M_PR) := by
        intro E
        by_cases hgood : M_PR ≤ (survivingPos E.e).card
        · have h1 := r97Cost_Pfam_le_beta E adv hQhi hgood hPair
          have h2 := prob_badHalfCasc_detGame_le E adv hQhi hgood
          have hadd : r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
              Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤
              betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹) := by
            rw [add_assoc]; exact add_le_add h1 h2
          exact hadd.trans le_self_add
        · have hlt : (survivingPos E.e).card < M_PR := Nat.lt_of_not_le hgood
          rw [ind_of hlt, mul_one]
          have h1 : r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) ≤ 2 :=
            r97Cost_le_two_of_mul_le_one (Pfam E.e) covBgs (Aof E adv Q) (cMax_mul_le_one hQhi)
          have h2 : Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤ 1 :=
            probEvent_le_one
          have h3 : r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
              Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤ 3 :=
            (add_le_add h1 h2).trans (by norm_num)
          exact h3.trans le_add_self
      have havg : expectedValue (sampleEnv D adv) (fun E =>
            r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
              Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ≤
          (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) +
            (3 : ℝ≥0∞) * ENNReal.ofReal epsPR := by
        calc expectedValue (sampleEnv D adv) (fun E =>
              r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
                Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)])
            ≤ expectedValue (sampleEnv D adv) (fun E =>
                (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) +
                  (3 : ℝ≥0∞) * ind ((survivingPos E.e).card < M_PR)) := expectedValue_mono _ hpt
          _ = (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) +
                (3 : ℝ≥0∞) * Pr[fun E => (survivingPos E.e).card < M_PR | sampleEnv D adv] := by
              rw [expectedValue_add, ev_const, expectedValue_const_mul', probEvent_eq_ev_ind]
          _ ≤ (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) +
                (3 : ℝ≥0∞) * ENNReal.ofReal epsPR :=
              add_le_add le_rfl (mul_le_mul' le_rfl (prob_bad_key_sampleEnv_le Q adv))
      calc Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv]
          ≤ Pr[= true | sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
              (simulateQ shared (detachedGame ω Q adv)).run' ∅] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) :=
            real_le_detached_plus_cap adv Q
        _ ≤ ((betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) +
              (3 : ℝ≥0∞) * ENNReal.ofReal epsPR) + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) :=
            add_le_add (hdet.trans havg) le_rfl
        _ = betaM167 Q +
              ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
               ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 136)⁻¹)) := by ring
        _ ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := O5_m167_full hQge hQhi
    · have hge : (2 ^ 127 : ℕ) ≤ Q := Nat.le_of_not_le hQhi
      have hge' : (2 : ℝ≥0∞) ^ 127 ≤ (Q : ℝ≥0∞) := by exact_mod_cast hge
      have h1 : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
        rw [show SECURITY_BITS = 127 from rfl,
          ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
        exact hge'
      exact probEvent_le_one.trans h1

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
<<<<<<< ours
    (hclim : C ≤ 566200)
||||||| base
    (hclim : C ≤ 566400)
=======
    (hclim : C ≤ 565000)
>>>>>>> theirs
    (hterm : (m167Sub layout image).Termination) :
    ShrincsGolf.Certificate (m167Sub layout image) C where
  admission := hadm
  completeness := submission_completeness href
  compressionBudgets := submission_compressionBudgets href hcomp
  verificationCycles := hcyc
  verificationCycleLimit := by
    change C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE
    rw [verify_cycle_ceiling]
    exact hclim
  verificationCompressionLimit := submission_verificationCompressionLimit hcomp
  security := submission_security_of_ideal layout image (ideal_secure_m167 hPair) href hcalls
  termination := hterm

end ShrincsGolfCandidate.M167_2832.SecFinish
