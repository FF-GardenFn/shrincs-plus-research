import ShrincsGolf.Statements
import ShrincsGolfCandidate.CounterRank.Images

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf

def submission42 : Submission where
  sizes := ⟨3452⟩
  layout := {message:=48,secretKey:=0,publicKey:=32,signature:=80}
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : submission42.sizes.signature=3452 := rfl
theorem layout_offsets : submission42.layout={message:=48,secretKey:=0,publicKey:=32,signature:=80} := rfl
set_option maxRecDepth 8192 in

theorem program_bytes : (submission42.image .keygen).byteSize + (submission42.image .sign).byteSize +
    (submission42.image .verify).byteSize=6832 := by
  change keygen.byteSize+sign.byteSize+verify.byteSize=6832
  rw [keygen_bytes,sign_bytes,verify_bytes]
set_option maxRecDepth 16384 in
theorem admission42 : submission42.Admission := by
  constructor
  · decide
  · intro p; cases p <;> decide

theorem cycle_limit42 : 510323 ≤ submission42.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by decide

end ShrincsGolfCandidate.CounterRank
