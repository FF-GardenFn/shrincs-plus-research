import ShrincsGolfCandidate.Tail7.Final
import ShrincsGolfCandidate.Tail7.Secure

/-!
# Tail7: the certificate (the lead's file)

`ShrincsGolf.Certificate submission7 577400`, with nothing assumed: `Final.certificate_of_secure` applied to the
ideal security of `idealProgram7` (`Secure.lean`).
-/

namespace ShrincsGolfCandidate.Tail7.Certificate

open ShrincsGolfCandidate.Tail7.Machine

theorem certificate : ShrincsGolf.Certificate submission7 VERIFY7_CYCLES :=
  ShrincsGolfCandidate.Tail7.Final.certificate_of_secure ShrincsGolfCandidate.Tail7.Secure.idealSecure

end ShrincsGolfCandidate.Tail7.Certificate
