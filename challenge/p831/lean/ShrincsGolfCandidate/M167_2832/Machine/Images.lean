-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign
import ShrincsGolfCandidate.M167_2831.Machine.PilotImages

/-!
# `M167_2832` RV64IM Program Images, rebound to the 2,831-byte pilot

The raw accepted tables (`keygenCode`, `signCode`, `verifyCode`, `rodataBytes`) stay in
`ImagesData`/`ImagesSign`; the entry images are the pilot images of
`M167_2831.Machine.PilotImages` (generated from the accepted words and the assembly of the appended routines):
- `keygenImage`: 480 instructions (1920 B), `data = []`.
- `signImage`:   2399 instructions (9596 B) + 1040 B RODATA (10636 B).
- `verifyImage`: 1595 instructions (6380 B) + 1040 B RODATA (7420 B).
- `dataBase` for `verifyImage` and `signImage`: `0xfffbf0`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨ShrincsGolfCandidate.M167_2831.Machine.PilotImages.keygenCode, []⟩
def verifyImage : Image := ⟨ShrincsGolfCandidate.M167_2831.Machine.PilotImages.verifyCode, rodataBytes⟩
def signImage   : Image := ⟨ShrincsGolfCandidate.M167_2831.Machine.PilotImages.signCode, rodataBytes⟩

def m167Images : Program → Image
  | .keygen => keygenImage
  | .sign   => signImage
  | .verify => verifyImage

def submission : Submission := ⟨m167Sizes, m167Layout, m167Images⟩

theorem signature_bytes : submission.sizes.signature = 2831 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 1920 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 7420 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 10636 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19976 := by
  have h1 : (submission.image .keygen).byteSize = 1920 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 10636 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7420 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffbf0 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffbf0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
