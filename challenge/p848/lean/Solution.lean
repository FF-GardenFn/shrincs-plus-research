import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Certificate

/-! Derived from submission ecf9306b's file of the same name (Apache 2.0). Changed for the dense layer labels:
the claimed sizes (`S = 2848`, `A = 472180`) and cycle bound (`C = 569600`); the layout is unchanged; each proof
replaces `submission` by the candidate's with `rw` instead of `unfold` (with the decoder's tables in the images,
the kernel check of the `unfold` form evaluates the image sizes). -/

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.F5_2871.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2848 := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 472180 := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 569600 := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Certificate.certificate

end ShrincsGolf.Challenge
