import ShrincsGolf.Statements
import ShrincsGolfCandidate.Group39.Images

namespace ShrincsGolfCandidate.Group39
open ShrincsGolf ShrincsGolf.Riscv

def sizes : Sizes := ⟨3307⟩
def layout : Layout := { message := 0, secretKey := 32, publicKey := 64, signature := 2048 }

def submission : Submission where
  sizes := sizes
  layout := layout
  image
    | .keygen => keygen
    | .sign => sign
    | .verify => verify

theorem signature_bytes : submission.sizes.signature = 3307 := rfl
theorem layout_offsets : submission.layout = { message := 0, secretKey := 32, publicKey := 64, signature := 2048 } := rfl

private theorem kdata : keygen.data.length=928 := common_length
private theorem sdata : sign.data.length=928 := common_length
private theorem vdata : verify.data.length=928 := common_length

-- Numeric arithmetic does not need to unfold any instruction or embedded byte.
attribute [local irreducible] keygen sign verify in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 9616 := by
  have sum {a b c : Nat} (ha : a=1716) (hb : b=4020) (hc : c=3880) : a+b+c=9616 := by omega
  exact sum keygen_bytes sign_bytes verify_bytes

private theorem layout_of_data (im : Image) (hd : im.data.length=928) :
    LayoutValid layout sizes im := by
  have db : dataBase im=16776288 := by unfold dataBase; rw [hd]; rfl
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

theorem cycle_limit : 661400 ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by decide

end ShrincsGolfCandidate.Group39
