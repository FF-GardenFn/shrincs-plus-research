import ShrincsGolf
import ShrincsGolfCandidate.Tail7.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.Tail7.Machine.submission7

theorem signature_bytes : submission.sizes.signature = 2886 :=
  ShrincsGolfCandidate.Tail7.Machine.signature_bytes7

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } :=
  ShrincsGolfCandidate.Tail7.Machine.layout_offsets7

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 22560 := by
  have ⟨hk, hs, hv⟩ := ShrincsGolfCandidate.Bgs4.Machine.Images.image_sizes7
  have h1 : submission.image .keygen = ShrincsGolfCandidate.Bgs4.Machine.Images.keygenImage7 := rfl
  have h2 : submission.image .sign = ShrincsGolfCandidate.Bgs4.Machine.Images.signImage := rfl
  have h3 : submission.image .verify = ShrincsGolfCandidate.Bgs4.Machine.Images.verifyImage := rfl
  rw [h1, h2, h3, hk, hs, hv]

theorem certificate : ShrincsGolf.Certificate submission 577200 :=
  ShrincsGolfCandidate.Tail7.Certificate.certificate

end ShrincsGolf.Challenge
