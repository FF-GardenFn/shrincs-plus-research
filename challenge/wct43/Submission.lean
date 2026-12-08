import ShrincsGolf.Statements
import ShrincsGolfCandidate.CounterRank.Images

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf

def submission43 : Submission where
  sizes := ⟨3549⟩
  layout := {message:=48,secretKey:=0,publicKey:=32,signature:=80}
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : submission43.sizes.signature=3549 := rfl
theorem layout_offsets : submission43.layout={message:=48,secretKey:=0,publicKey:=32,signature:=80} := rfl
set_option maxRecDepth 8192 in

theorem program_bytes : (submission43.image .keygen).byteSize + (submission43.image .sign).byteSize +
    (submission43.image .verify).byteSize=6648 := by
  change keygen.byteSize+sign.byteSize+verify.byteSize=6648
  rw [keygen_bytes,sign_bytes,verify_bytes]
set_option maxRecDepth 16384 in
theorem admission43 : submission43.Admission := by
  constructor
  · decide
  · intro p; cases p <;> decide

theorem cycle_limit43 : 458397 ≤ submission43.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by decide

end ShrincsGolfCandidate.CounterRank
