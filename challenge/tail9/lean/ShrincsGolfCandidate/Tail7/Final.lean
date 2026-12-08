import ShrincsGolfCandidate.Tail7.FinalParts
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

/-!
# Tail7: the certificate, given ideal security (the lead's file)

`certificate_of_secure` builds `ShrincsGolf.Certificate submission7 577400` from one hypothesis, the ideal
security of `idealProgram7`. Every other field is closed here:

* admission, the cycle limit: `Machine/Submission.lean`;
* completeness, compression budgets, termination: `FinalParts.lean` with the verifier's statements;
* verification cycles and the compression limit: the verifier package (`Bgs4/Machine/VerifyProof.lean`);
* security: the parent's generic transfer `security_of_ideal` with the output and call refinements.
-/

namespace ShrincsGolfCandidate.Tail7.Final

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Tail7.Machine
open ShrincsGolfCandidate.Bgs4.Machine.VerifyProof (verify7_output verify7_compressions verify7_calls
  verify7_termination verify7_cycles verify7_compressionLimit)

/-- The three images return the outputs of the ideal programs. -/
theorem outputRefines : OutputRefines7 := outputRefines_of_verify verify7_output

/-- The three images spend exactly the blocks of the ideal programs. -/
theorem compRefines : CompRefines7 := compRefines_of_verify verify7_compressions

/-- The three images make at least the hash calls of the ideal programs. -/
theorem callsDom : CallsDom7 := callsDom_of_verify verify7_calls

theorem completeness : submission7.Completeness := completeness_of outputRefines

theorem compressionBudgets : submission7.CompressionBudgets := compressionBudgets_of compRefines

theorem termination : submission7.Termination := termination_of_verify verify7_termination

/-- The certificate of the Tail7 submission, given the ideal security of `idealProgram7`. -/
theorem certificate_of_secure
    (hsec : ShrincsGolfCandidate.Bgs4.Security.FiniteTable.IdealSecure (sizes := sizes7) idealProgram7) :
    ShrincsGolf.Certificate submission7 VERIFY7_CYCLES where
  admission := submission7_admission
  completeness := completeness
  compressionBudgets := compressionBudgets
  verificationCycles := verify7_cycles
  verificationCycleLimit := verify7_cycleLimit
  verificationCompressionLimit := verify7_compressionLimit
  security := ShrincsGolfCandidate.Bgs4.Security.FiniteTable.security_of_ideal
    (sub := submission7) (ideal := idealProgram7) hsec outputRefines callsDom
  termination := termination

#print axioms outputRefines
#print axioms compRefines
#print axioms callsDom
#print axioms completeness
#print axioms compressionBudgets
#print axioms termination
#print axioms certificate_of_secure

end ShrincsGolfCandidate.Tail7.Final
