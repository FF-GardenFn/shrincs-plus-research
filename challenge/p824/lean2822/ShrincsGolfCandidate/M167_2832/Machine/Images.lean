-- Derived from the file of the same name in submission c5cfe450 (Apache 2.0) for the 2,822-byte entry (lane IM).
import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign
import ShrincsGolfCandidate.M167_2832.Machine.Z1Link
import ShrincsGolfCandidate.M167_2832.Machine.Z1BuildWords
import ShrincsGolfCandidate.M167_2832.Machine.Z1VerifyWords
import ShrincsGolfCandidate.M167_2832.Machine.Z1RankWords
import ShrincsGolfCandidate.M167_2822.Machine.SVImages

/-!
# `M167_2832` RV64IM Program Images, 2,822-byte entry (`S = 2822 B`, `A = 20640 B`)

`ImagesData`/`ImagesSign` keep the live arrays (`keygenCode`, `signCode`, `verifyCode`, `rodataBytes`).
- `keygenImage`: `Z1Link.linkZ1 keygenCode Z1Words.kgPatch Z1Words.kgTail`: the live words, `0x1004` replaced,
  64 words of top search appended at `0x16e8`; 506 instructions (2024 B), `data = []`.
- `signImage`, `verifyImage`: `linkZ1` of the live words with the behaviour patch, the rank patch and the tail
  of `Machine.Z1Words`; proved word for word equal to the design lane's arrays
  `M167_2822.Machine.SVImages.signCode`/`verifyCode` (`signCodeZ1_eq`, `verifyCodeZ1_eq`); data `svRodata`
  (SHA-256 5c93740d...):
  sign 2501 instructions (10004 B) + 1040 B (11044 B); verify 1633 instructions
  (6532 B) + 1040 B (7572 B). `dataBase` for both: `0xfffbf0`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Z1Link

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

/-- Key generation code: the live words linked with the keygen patch and tail. -/
def keygenCodeZ1 : List (BitVec 32) := linkZ1 keygenCode Z1Words.kgPatch Z1Words.kgTail

/-- Applied patch lists (behaviour then rank) of the sign and verify images. -/
def sgPatchAll : List (Nat × BitVec 32) := Z1Words.sgPatch ++ Z1Words.sgRankPatch
def vfPatchAll : List (Nat × BitVec 32) := Z1Words.vfPatch ++ Z1Words.vfRankPatch

def signCodeZ1   : List (BitVec 32) := linkZ1 signCode sgPatchAll Z1Words.sgTail
def verifyCodeZ1 : List (BitVec 32) := linkZ1 verifyCode vfPatchAll Z1Words.vfTail

def keygenImage : Image := ⟨keygenCodeZ1, []⟩
def verifyImage : Image := ⟨verifyCodeZ1, ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata⟩
def signImage   : Image := ⟨signCodeZ1, ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata⟩

/-- The linked sign code is word for word the design lane's array. -/
theorem signCodeZ1_eq : signCodeZ1 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.signCode := by decide +kernel
/-- The linked verify code is word for word the design lane's array. -/
theorem verifyCodeZ1_eq : verifyCodeZ1 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.verifyCode := by decide +kernel
theorem signImage_eq : signImage = ShrincsGolfCandidate.M167_2822.Machine.SVImages.signImage := by
  unfold signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.signImage; rw [signCodeZ1_eq]
theorem verifyImage_eq : verifyImage = ShrincsGolfCandidate.M167_2822.Machine.SVImages.verifyImage := by
  unfold verifyImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.verifyImage; rw [verifyCodeZ1_eq]

def m167Images : Program → Image
  | .keygen => keygenImage
  | .sign   => signImage
  | .verify => verifyImage

def submission : Submission := ⟨m167Sizes, m167Layout, m167Images⟩

/-- No duplicate index within or between applied lists; every index is an old word. -/
theorem patches_ok :
    PatchOk keygenCode.length Z1Words.kgPatch = true ∧ PatchOk signCode.length sgPatchAll = true ∧
    PatchOk verifyCode.length vfPatchAll = true := by decide +kernel

/-- The rank patches sit at precisely the five SPEC z1 section 7 PCs of each image. -/
theorem rankPatch_indices :
    Z1Words.sgRankPatch.map Prod.fst = [25, 902, 904, 905, 966] ∧
    Z1Words.vfRankPatch.map Prod.fst = [62, 471, 473, 474, 535] := by decide +kernel

theorem signature_bytes : submission.sizes.signature = 2822 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 2024 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 7572 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 11044 := by decide +kernel

/-- Actual combined byte size of the three images (all words plus both rodata copies). -/
def A_Z1 : Nat := 20640

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 20640 := by
  have h1 : (submission.image .keygen).byteSize = 2024 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 11044 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7572 := verify_byteSize
  omega

theorem algorithm_bytes_eq_A_Z1 :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = A_Z1 := algorithm_bytes

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffbf0 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffbf0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
