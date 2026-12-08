import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Budgets
import ShrincsGolfCandidate.F5_2871.SecFinish
import ShrincsGolfCandidate.F5_2871.Machine.KeygenProof
import ShrincsGolfCandidate.F5_2871.Machine.SignProof
import ShrincsGolfCandidate.F5_2871.Machine.VerifyProof

/-!
# F5_2871 Top-Level Competition Certificate (`S = 2,870 B`, `A = 482,968 B`, `C = 574,000`)

Derived from the accepted leader's `F5_2871/Certificate.lean` (organizer master `de9b7034946b`; Apache 2.0) for the
dense layer labels (`f5/SPEC.md`). What changed: the verification cycle constant is `574000` (was `574200`;
`VERIFY_MAX_CYCLES = SIG_BYTES * 200` with `SIG_BYTES = 2870`) in `f5_verificationCycles` and `certificate`, and
the header's sizes. The proof text is the leader's.

Assembles all eight fields of `ShrincsGolf.Certificate Images.submission 574000` from:
- `Images.admission` (admission of all three RV64IM images and layout),
- `Budgets.f5_completeness` & `Budgets.f5_compressionBudgets`,
- `VerifyProof.verify_cycles` & `VerifyProof.verify_compressions`,
- `SecFinish.f5_security` (strong unforgeability with Pure-Additive Fermat-5 and 12-round BGS),
- `KeygenProof`, `SignProof`, `VerifyProof` termination bounds.
-/

namespace ShrincsGolfCandidate.F5_2871.Certificate

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F5_2871
open Spec Budgets SecFinish
open Machine.Images Machine.KeygenProof Machine.SignProof Machine.VerifyProof

theorem f5_outputRefines : F5OutputRefines f5Layout f5Images :=
  ⟨keygen_output, sign_output, verify_output⟩

theorem f5_queriesBounded : F5QueriesBounded f5Layout f5Images := by
  intro p inp
  cases p with
  | keygen => exact keygen_bounded inp
  | sign => exact sign_bounded inp.1 inp.2
  | verify => exact verify_bounded inp.1 inp.2.1 inp.2.2

theorem f5_compressionBounds : F5CompressionBounds f5Layout f5Images :=
  ⟨fun h sk => le_of_eq (keygen_compressions h sk), sign_compressions⟩

theorem f5_callsLowerBound : Security.F5CallsLowerBound f5Layout f5Images :=
  ⟨fun h sk => le_of_eq (keygen_calls h sk).symm,
   sign_calls,
   fun h msg pk sig => le_of_eq (verify_calls h msg pk sig).symm⟩

private theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem keygen_cycles (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  have h1 := eval_run_cycles submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((keygen_execSim sk).eval h).2.2.2.1

theorem f5_verificationCycles : submission.VerificationCycles 574000 :=
  fun h ⟨msg, pk, raw⟩ => verify_cycles h msg pk raw

theorem f5_termination : submission.Termination := by
  intro h p inp
  cases p with
  | keygen => exact keygen_cycles h inp
  | sign => exact sign_cycles h inp.1 inp.2
  | verify => exact verify_cycles_lt_limit le_rfl f5_verificationCycles h inp

theorem certificate : ShrincsGolf.Certificate submission 574000 where
  admission := Machine.Images.admission
  completeness := f5_completeness f5_outputRefines f5_queriesBounded
  compressionBudgets := f5_compressionBudgets f5_outputRefines f5_compressionBounds f5_queriesBounded
  verificationCycles := f5_verificationCycles
  verificationCycleLimit := verification_cycle_limit f5Layout f5Images le_rfl
  verificationCompressionLimit := verification_compression_limit_of_bound
    (fun h ⟨msg, pk, raw⟩ => (verify_compressions h msg pk raw).trans (by decide))
  security := f5_security f5Layout f5Images f5_outputRefines f5_callsLowerBound
  termination := f5_termination

end ShrincsGolfCandidate.F5_2871.Certificate
