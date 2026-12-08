import ShrincsGolfCandidate.Bgs4.Machine.SignProof

/-!
# Tail7 signer: the four statements of package M-sign

`submission7.run .sign` against `idealProgram7 .sign` (`Submission.lean`): the output, the compression count, the
hash calls and the cycle bound, each under `MatchSearchSpec` (the refinement of `match_search`, package M-search).
The proofs are `SignProof.sign7_*_of` with the pack-on-any-`NARR` fact discharged by `SignProof.finalGen`.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolfCandidate.Bgs4.Machine.SignProof (sign7_output_of sign7_compressions_of sign7_calls_of
  sign7_termination_of finalGen)

theorem sign7_output (hms : MatchSearchSpec) : OutputAt .sign :=
  fun h input => sign7_output_of hms finalGen h input

theorem sign7_compressions (hms : MatchSearchSpec) : CompAt .sign :=
  fun h input => sign7_compressions_of hms finalGen h input

theorem sign7_calls (hms : MatchSearchSpec) : CallsAt .sign :=
  fun h input => sign7_calls_of hms finalGen h input

theorem sign7_termination (hms : MatchSearchSpec) : TermAt .sign :=
  fun h input => sign7_termination_of hms finalGen h input

end ShrincsGolfCandidate.Tail7.Machine
