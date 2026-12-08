import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Certificate

/-! Derived from submission ecf9306b's file of the same name (Apache 2.0). Changed for the dense layer labels:
the claimed sizes (`S = 2848`, `A = 175492`) and cycle bound (`C = 569600`); the layout is unchanged. The image sizes use the structural length certificates. -/

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.F5_2871.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2848 := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 175492 := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 569600 := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Certificate.certificate

end ShrincsGolf.Challenge
