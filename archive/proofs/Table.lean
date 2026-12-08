prelude
import FixedSumDataRow28

namespace FixedSum29
/-- For each physical limb encoded by the two published RV data images, the
    little-endian 128-bit value is exactly the combinatorial coefficient. The
    loader extracting the byte strings into Nat literals is separately hashed. -/
theorem physical_cell_correct (j t : Nat) (hj : j<29) (ht : t<338) :
    shiftWords t (imageRowNat j) % cellBase = ways 25 j t := by
  have all := rowsThrough29 j hj
  change splitCells 338 (imageRowNat j) = takePad 338 (polyRow 25 j) at all
  exact (split_width 338 t (imageRowNat j) ht).symm.trans
    ((congrArg (fun xs => width xs t) all).trans
      ((takePad_width 338 t (polyRow 25 j) ht).trans (row_coeff 25 j t)))
end FixedSum29
#print axioms FixedSum29.physical_cell_correct
