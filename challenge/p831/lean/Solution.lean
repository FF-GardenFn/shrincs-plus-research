import ShrincsGolf
import ShrincsGolfCandidate.M167_2832.Machine.Refines

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.M167_2832.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2831 := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19976 := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 566200 := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Refines.certificate

end ShrincsGolf.Challenge
