# First game reduction (superseded)

These six Lean files preserve the earlier reduction from `lean/ShrincsGolfCandidate/Tail7/Security/`. They are outside the compiled overlay.

Every statement in them is right and the argument is the one the certificate uses. They did not get through the
build: `fixed_sk_le` (`ReduceOne.lean`) ended in a kernel deterministic timeout and the file compiled at 16 to 21 GB,
because the lemmas name the concrete programs and the kernel evaluates them. `ReduceCore.lean` also states
`ReduceFacts.hKgCalls` with 392,639 (a block count; the call count is 390,079 + 3 per trial + 1).

The chain in use is `Security/Abs*.lean` (s-abs): the same proofs with the programs as variables in every
heavy lemma and the call-count field corrected.
