import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Certificate

/-! Derived from the accepted leader's `submission/Solution.lean` (organizer master `de9b7034946b`; Apache 2.0).
What changed: the claimed sizes (`S = 2870`, `A = 482968`) and cycle bound (`C = 574000`) of the dense-label
images (the layout is the leader's); each proof replaces `submission` by the candidate's with `rw` instead of
`unfold` (with the 235,216 data bytes, the kernel check of the `unfold` form evaluated the image sizes: 114 s). -/

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.F5_2871.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2870 := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 482968 := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 574000 := by
  rw [show submission = ShrincsGolfCandidate.F5_2871.Machine.Images.submission from rfl]
  exact ShrincsGolfCandidate.F5_2871.Certificate.certificate

end ShrincsGolf.Challenge
