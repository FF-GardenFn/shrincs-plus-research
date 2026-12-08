import ShrincsGolf
import ShrincsGolfCandidate.M167_2832.Machine.Refines

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.M167_2832.Machine.Images.submission

<<<<<<< ours
theorem signature_bytes : submission.sizes.signature = 2831 := by
||||||| base
theorem signature_bytes : submission.sizes.signature = 2832 := by
=======
theorem signature_bytes : submission.sizes.signature = 2825 := by
>>>>>>> theirs
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
<<<<<<< ours
    (submission.image .verify).byteSize = 19976 := by
||||||| base
    (submission.image .verify).byteSize = 19516 := by
=======
    (submission.image .verify).byteSize = 19568 := by
>>>>>>> theirs
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.algorithm_bytes

<<<<<<< ours
theorem certificate : ShrincsGolf.Certificate submission 566200 := by
||||||| base
theorem certificate : ShrincsGolf.Certificate submission 566400 := by
=======
theorem certificate : ShrincsGolf.Certificate submission 565000 := by
>>>>>>> theirs
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Refines.certificate

end ShrincsGolf.Challenge
