Working notes from the build of the scheme correctness dependencies; kept for their technical detail.

# Dependencies on scheme definitions

The correctness proofs use the compiled definitions in Params, WotsCode, Codec and Scheme without changes. No missing or false statement was identified. The proofs establish the capture/readback and frozen-parent equations from those definitions.

The round 3 compiler diagnostics concern the correctness proofs and do not require a change to the definitions.
