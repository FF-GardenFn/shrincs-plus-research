prelude
import FixedSumStage29

/- Concrete instance by 29 separate kernel reductions. Each step compares one
   bounded convolution with an independently packed row; the expensive recursive
   specification is never expanded across multiple layers at once. -/
namespace FixedSum29
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem concrete_count : ways 25 29 337 = 340906752805945395722938629091414904750 :=
  (row_coeff 25 29 337).symm.trans ((congrArg (fun xs => width xs 337) checkedRow29).trans (by rfl))

theorem all_roots_fit (r : Nat) (hr : r < 2^128) : r < ways 25 29 337 := by
  rw [concrete_count]
  exact Nat.lt_of_lt_of_le hr (by decide)

theorem full_codec (r : Nat) (hr : r < 2^128) :
    Exists (fun ds => decode 25 29 337 r = some ds ∧ Fits 25 29 337 ds ∧
      rerank 25 29 337 ds = r) :=
  decode_total 25 29 337 r (all_roots_fit r hr)

/-- For any two distinct 128-bit roots, an honest encoding of the second cannot
    be obtained from the first by advancing all coordinates. Address binding and
    preimage resistance are separate cryptographic obligations. -/
theorem root_antichain {r s : Nat} (hr : r < 2^128) (hs : s < 2^128) (ne : r ≠ s)
    {xs ys : List Nat} (hx : decode 25 29 337 r = some xs)
    (hy : decode 25 29 337 s = some ys) (move : Advances xs ys) : False := by
  cases full_codec r hr with
  | intro x h1 =>
    cases full_codec s hs with
    | intro y h2 =>
      have ex := Option.some.inj (hx.symm.trans h1.1)
      have ey := Option.some.inj (hy.symm.trans h2.1)
      cases ex
      cases ey
      have wx := fits_weight h1.2.1
      have wy := fits_weight h2.2.1
      have same := antichain move (wx.trans wy.symm)
      cases same
      exact ne (h1.2.2.symm.trans h2.2.2)

end FixedSum29
#print axioms FixedSum29.concrete_count
#print axioms FixedSum29.all_roots_fit
#print axioms FixedSum29.full_codec
#print axioms FixedSum29.root_antichain
