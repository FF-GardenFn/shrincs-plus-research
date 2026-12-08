import ShrincsGolfCandidate.Tail7.Completeness
import ShrincsGolfCandidate.Tail7.BudgetsCap
import ShrincsGolfCandidate.Tail7.Security.Static
import ShrincsGolfCandidate.Tail7.Security.Complete
import ShrincsGolfCandidate.Tail7.Security.CompleteSpec
import ShrincsGolfCandidate.Tail7.Machine.Submission
import ShrincsGolfCandidate.Tail7.Machine.Search
import ShrincsGolfCandidate.Tail7.Machine.Keygen
import ShrincsGolfCandidate.Tail7.Machine.SignTop

/-!
# Tail7: the certificate's fields, assembled from the packages (the lead's file)

Each theorem here states one field of `ShrincsGolf.Certificate` for `submission7` and names exactly the
hypotheses that are still open. As packages land, hypotheses are discharged here and disappear.

* `compressionBudgets_of`: from the block refinement of the three images.
* `completeness_of`: from the output refinement of the three images.
* The key generator's and the signer's four statements, with the search routine's refinement discharged
  (`matchSearch_spec`); the `…_of_verify` forms leave only the verifier's statements open.
-/

namespace ShrincsGolfCandidate.Tail7.Final

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Tail7.Machine

/-- Compression budgets of the Tail7 submission, given the block refinement. -/
theorem compressionBudgets_of (hcomp : CompRefines7) : submission7.CompressionBudgets :=
  Budgets.compressionBudgets7 bgs4Layout submission7.image hcomp

/-- Completeness of the Tail7 submission, given the output refinement. -/
theorem completeness_of (hout : OutputRefines7) : submission7.Completeness :=
  Completeness.completeness7_of_spec bgs4Layout submission7.image hout
    (fun _ hc => Security.swapQ_involutive hc)
    (fun _ _ _ hc => Security.winner_eq_some_iff hc)
    (fun _ _ _ hw => Security.evalWithAnswerFn_keygenIdeal7_of_winner hw)
    (fun _ _ m _ hw => Security.evalWithAnswerFn_signIdeal7_of_winner m hw)
    Security.completeM
    (fun h m pk s => Security.evalWithAnswerFn_verifyIdeal7_complete h m pk s)
    (fun c h x => Security.evalWithAnswerFn_swapHash_verifyIdeal c h x)
    (fun c h m s => Security.evalWithAnswerFn_swapHash_completeM c h m s)
    Security.completionSpec_completeM Budgets.keygenIdeal7_none_le

/-! ### The machine statements: key generation and signing are closed -/

theorem keygen_output : OutputAt .keygen := keygen7_output matchSearch_spec
theorem keygen_comp : CompAt .keygen := keygen7_compressions matchSearch_spec
theorem keygen_calls : CallsAt .keygen := keygen7_calls matchSearch_spec
theorem keygen_term : TermAt .keygen := keygen7_termination matchSearch_spec

theorem sign_output : OutputAt .sign := sign7_output matchSearch_spec
theorem sign_comp : CompAt .sign := sign7_compressions matchSearch_spec
theorem sign_calls : CallsAt .sign := sign7_calls matchSearch_spec
theorem sign_term : TermAt .sign := sign7_termination matchSearch_spec

/-! ### What is left: the verifier's statements -/

theorem outputRefines_of_verify (hv : OutputAt .verify) : OutputRefines7 :=
  outputRefines7_of keygen_output sign_output hv

theorem compRefines_of_verify (hv : CompAt .verify) : CompRefines7 :=
  compRefines7_of keygen_comp sign_comp hv

theorem callsDom_of_verify (hv : CallsAt .verify) : CallsDom7 :=
  callsDom7_of keygen_calls sign_calls hv

theorem termination_of_verify (hv : TermAt .verify) : submission7.Termination :=
  termination7_of keygen_term sign_term hv

theorem compressionBudgets_of_verify (hv : CompAt .verify) : submission7.CompressionBudgets :=
  compressionBudgets_of (compRefines_of_verify hv)

theorem completeness_of_verify (hv : OutputAt .verify) : submission7.Completeness :=
  completeness_of (outputRefines_of_verify hv)

#print axioms compressionBudgets_of
#print axioms completeness_of
#print axioms keygen_output
#print axioms keygen_comp
#print axioms keygen_calls
#print axioms keygen_term
#print axioms sign_output
#print axioms sign_comp
#print axioms sign_calls
#print axioms sign_term
#print axioms compressionBudgets_of_verify
#print axioms completeness_of_verify
#print axioms termination_of_verify

end ShrincsGolfCandidate.Tail7.Final
