Working notes from the build of the pilot verifier image binding; kept for their technical detail.

# Verifier binding in Machine/Images.lean

1. `import ShrincsGolfCandidate.M167_2831.Machine.PilotImages` added.
2. `def verifyImage : Image := ShrincsGolfCandidate.M167_2831.Machine.PilotImages.verifyImage`
   (was `⟨verifyCode, rodataBytes⟩`). keygenImage and signImage untouched.
3. Consequential theorem edits in the same file: `signature_bytes` = 2831 (m167Sizes now carries S_BYTES = 2831),
   `verify_byteSize` = 7420, `algorithm_bytes` = 19576 (local only: accepted KG/SG + pilot VF; the three pilot images give 19976).

The verify proofs depend only on `verifyImage.code` being PilotImages' verify words and `verifyImage.data` being
`rodataBytes` (all witnesses are `decide +kernel` on `verifyImage.code`). Any image binding with that value works.
