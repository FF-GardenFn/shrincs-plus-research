-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecFinish
import ShrincsGolfCandidate.M167_2832.PairDPSummary
import ShrincsGolfCandidate.M167_2832.Machine.KeygenProof
import ShrincsGolfCandidate.M167_2832.Machine.SignProof
import ShrincsGolfCandidate.M167_2832.Machine.VerifyProof
import ShrincsGolfCandidate.M167_2831.Machine.PilotVerifyCounts

/-!
# Machine refinement and certificate for the 2,831-byte pilot

Connects `KeygenProof`, `SignProof`, and `VerifyProof` to `SecFinish.m167_certificate_of_machine`
<<<<<<< ours
for `ShrincsGolf.Certificate Images.submission 566200`. Keygen and signing preserve
the ideal program's optional outputs, including failure on search exhaustion.
||||||| base
to produce the unconditional `ShrincsGolf.Certificate Images.submission 566400`.
=======
to produce the unconditional `ShrincsGolf.Certificate Images.submission 565000`.
>>>>>>> theirs
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Refines

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (idealProgram OutputRefines CompRefines compBlocks_map)
open ShrincsGolfCandidate.M167_2832.SecTransfer (CallsDom)
open ShrincsGolfCandidate.M167_2832.SecFinish (m167_certificate_of_machine)
open ShrincsGolfCandidate.M167_2832.Machine.Base (hashCalls hashCalls_map)
open ShrincsGolfCandidate.M167_2832.Machine.Images (m167Layout m167Images submission admission)
open ShrincsGolfCandidate.M167_2832.Machine.KeygenProof
  (keygen_output keygen_compressions keygen_calls keygen_cycles)
open ShrincsGolfCandidate.M167_2832.Machine.SignProof
  (sign_execSim sign_output sign_compBlocks sign_cycles)
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers (hashCalls_run)
open ShrincsGolfCandidate.M167_2832.Machine.VerifyProof
  (verify_output verify_compressions_eq verify_cycles verify_hashCalls)
open ShrincsGolfCandidate.M167_2831.Machine

theorem output_refines : OutputRefines m167Layout m167Images := by
  intro h p input
  cases p with
  | keygen => exact keygen_output h input
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact sign_output h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    exact verify_output h msg pk raw

theorem comp_refines : CompRefines m167Layout m167Images := by
  intro h p input
  cases p with
  | keygen => exact keygen_compressions h input
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact sign_compBlocks h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    change (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions =
      compBlocks h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw)
    rw [verify_compressions_eq h msg pk raw, compBlocks_map]

theorem calls_dom : CallsDom m167Layout m167Images := by
  intro h p input
  -- SecTransfer.calls and Base.hashCalls count the same queries, including repeats.
  suffices heq : hashCalls h (submission.run p input) = hashCalls h (idealProgram p input) from
    le_of_eq heq.symm
  cases p with
  | keygen => exact keygen_calls h input
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact (hashCalls_run submission .sign (sk, msg) h).trans
      ((sign_execSim sk msg).hashCalls_eq h)
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    exact (verify_hashCalls h msg pk raw).trans
      (hashCalls_map h (fun ok : Bool => if ok then some () else none) (verifyIdeal pk msg raw)).symm

/-- The pilot's 2,322-block bound fits the organizer's per-byte allowance on every input. -/
theorem verification_compression_limit : submission.VerificationCompressionLimit := by
  intro h input
  rcases input with ⟨msg, pk, raw⟩
  have hblocks := (verify_compressions_eq h msg pk raw).trans_le
    (PilotVerifyCounts.pv_compBlocks_verifyIdeal_le h pk msg raw)
  calc
    _ ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_COMPS := Nat.mul_le_mul_left _ hblocks
    _ ≤ _ := by decide

<<<<<<< ours
theorem verification_cycles : submission.VerificationCycles 566200 := by
||||||| base
theorem verification_cycles : submission.VerificationCycles 566400 := by
=======
theorem verification_cycles : submission.VerificationCycles 565000 := by
>>>>>>> theirs
  intro h input
  rcases input with ⟨msg, pk, raw⟩
  exact verify_cycles h msg pk raw

theorem termination : submission.Termination := by
  intro h p input
  cases p with
  | keygen => exact keygen_cycles h input
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact sign_cycles h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    exact Nat.lt_of_le_of_lt (verify_cycles h msg pk raw) (by unfold CYCLE_LIMIT; decide)

<<<<<<< ours
/-- Pilot certificate: 2,831 signature bytes, 19,976 program bytes and 566,200 verifier cycles. -/
theorem certificate : ShrincsGolf.Certificate submission 566200 :=
||||||| base
/-- Full competition certificate for `M167_2832` (`S = 2,832 B`, `A = 19,568 B`, `C = 566,400`). -/
theorem certificate : ShrincsGolf.Certificate submission 566400 :=
=======
/-- Full competition certificate for `M167_2832` (`S = 2,825 B`, `A = 19,568 B`, `C = 565,000`). -/
theorem certificate : ShrincsGolf.Certificate submission 565000 :=
>>>>>>> theirs
  m167_certificate_of_machine
<<<<<<< ours
    (layout := m167Layout) (image := m167Images) (C := 566200)
||||||| base
    (layout := m167Layout) (image := m167Images) (C := 566400)
=======
    (layout := m167Layout) (image := m167Images) (C := 565000)
    PairDPSummary.pairLoHyp_m167
>>>>>>> theirs
    admission output_refines comp_refines calls_dom verification_cycles le_rfl termination

end ShrincsGolfCandidate.M167_2832.Machine.Refines
