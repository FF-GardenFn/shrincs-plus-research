import ShrincsGolf.Statements
import ShrincsGolfCandidate.Window42.Images

namespace ShrincsGolfCandidate.Window42
open ShrincsGolf
def submission : Submission where
  sizes := ⟨3450⟩
  layout := {message:=48,secretKey:=0,publicKey:=32,signature:=80}
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : submission.sizes.signature=3450 := rfl
theorem layout_offsets : submission.layout={message:=48,secretKey:=0,publicKey:=32,signature:=80} := rfl
set_option maxRecDepth 8192 in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize+
    (submission.image .verify).byteSize=7040 := by
  change keygen.byteSize+sign.byteSize+verify.byteSize=7040
  rw [keygen_bytes,sign_bytes,verify_bytes]
set_option maxRecDepth 16384 in
theorem admission : submission.Admission := by
  constructor
  · decide
  · intro p; cases p <;> decide
theorem cycle_limit : 690000 ≤ submission.sizes.signature*VERIFICATION_CYCLES_PER_BYTE := by decide
end ShrincsGolfCandidate.Window42
