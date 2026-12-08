import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Certificate

/-! Derived from submission ecf9306b's file of the same name (Apache 2.0), with FF-GardenFn's dense-label change
(submissions 8e750bc8 and c25fe452).
The image sizes follow from structural length certificates.

Changed from submission ecd2db1d: claim 176,420 program bytes for the same signature size, cycle cap and buffer layout.
-/

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.F5_2871.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2844 := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 176420 := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 568800 := by
  simpa only [submission] using ShrincsGolfCandidate.F5_2871.Certificate.certificate

end ShrincsGolf.Challenge
