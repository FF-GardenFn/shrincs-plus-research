import ShrincsGolf.Statements
import ShrincsGolfCandidate.V3Window.Images

namespace ShrincsGolfCandidate.V3Window
open ShrincsGolf ShrincsGolf.Riscv

def sizes : Sizes := ⟨2942⟩
def layout : Layout := { message := 48, secretKey := 0, publicKey := 32, signature := 128 }

def submission : Submission where
  sizes := sizes
  layout := layout
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : submission.sizes.signature = 2942 := rfl
theorem layout_offsets : submission.layout = { message := 48, secretKey := 0, publicKey := 32, signature := 128 } := rfl

private theorem kdata : keygen.data.length=0 := rfl
private theorem sdata : sign.data.length=0 := rfl
private theorem vdata : verify.data.length=0 := rfl

-- Numeric arithmetic does not need to unfold any instruction or embedded byte.
attribute [local irreducible] keygen sign verify in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 13144 := by
  have sum {a b c : Nat} (ha : a=672) (hb : b=6112) (hc : c=6360) : a+b+c=13144 := by omega
  exact sum keygen_bytes sign_bytes verify_bytes

private theorem layout_of_data (im : Image) (hd : im.data.length=0) :
    LayoutValid layout sizes im := by
  have db : dataBase im=16777216 := by unfold dataBase; rw [hd]; rfl
  unfold LayoutValid
  rw [db]
  decide

attribute [local irreducible] keygen sign verify in
theorem admission : submission.Admission := by
  constructor
  · change sizes.Valid; decide
  · intro p
    constructor
    · cases p with
      | keygen => exact lt_of_eq_of_lt keygen_bytes (by decide)
      | sign => exact lt_of_eq_of_lt sign_bytes (by decide)
      | verify => exact lt_of_eq_of_lt verify_bytes (by decide)
    · apply layout_of_data
      cases p with
      | keygen => exact kdata
      | sign => exact sdata
      | verify => exact vdata

theorem cycle_limit : 588400 ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by decide

end ShrincsGolfCandidate.V3Window
