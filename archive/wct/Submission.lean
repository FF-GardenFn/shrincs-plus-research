import ShrincsGolf.Statements
import ShrincsGolfCandidate.WctCompact.Keygen
import ShrincsGolfCandidate.WctCompact.Sign
import ShrincsGolfCandidate.WctCompact.Verify

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf

def compactSubmission : Submission where
  sizes := ⟨3598⟩
  layout := {message:=48,secretKey:=0,publicKey:=32,signature:=80}
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : compactSubmission.sizes.signature=3598 := rfl
theorem layout_offsets : compactSubmission.layout={message:=48,secretKey:=0,publicKey:=32,signature:=80} := rfl

set_option maxRecDepth 8192 in
theorem algorithm_bytes : (compactSubmission.image .keygen).byteSize +
    (compactSubmission.image .sign).byteSize + (compactSubmission.image .verify).byteSize=5472 := by
  change keygen.byteSize+sign.byteSize+verify.byteSize=5472
  rw [keygen_bytes,sign_bytes,verify_bytes]

set_option maxRecDepth 16384 in
theorem admission : compactSubmission.Admission := by
  constructor
  · decide
  · intro p; cases p <;> decide

theorem verificationCycleLimit : 460480 ≤ compactSubmission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by decide

end ShrincsGolfCandidate.WctCompact
