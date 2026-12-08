import ShrincsGolfCandidate.F5d.DenseGate
import ShrincsGolfCandidate.F5_2871.Requests

/-!
# F5d · dense layer labels: the decoder's arithmetic core and its fiber counts

Part of the dense layer labels on submission ecf9306b (F5_2871 tree). Apache 2.0. Nothing below depends on the
widths except through `denseP`, `denseT`, `denseK`, `layerCount` and the gates of `DenseGate`. It imports the
base's `Digits` (through `DenseGate`) and `Requests` and changes nothing in them. The layer digest is read through
the base's `merkleWords x = packNodeM (loNodeM x)`, whose second word is `hi = (w1 mod 2^58) + d * 2^58` with the
radix-35 symbol `d < 35`. The decoder's design is described in the submission note.

For a layer `l`, `T = denseT l`, `C = layerCount l`, a digest pair `p : Node` is read as one number
`flat p = p.1 + 2^64 * p.2`. It is valid when `1 ≤ flat p ≤ T * C`; then its label is `(flat p - 1) % T`
and its rank `(flat p - 1) / T < C`, and `flat p = 1 + label + T * rank`.

Counting:
* for a target `t < T` the accepted pairs are exactly the `C` words `1 + t + T * r`, `r < C`
  (`denseAccept_set_eq`, `denseFiberEquiv`, `card_denseAccept_eq_layerCount`);
* a Merkle word `X < 11 * 2^122` (symbol below 11) has `64 * QUINT_PAIR_0 = 64 * (QUINT_PAIR_NZ + 1)` preimages
  among the 256-bit answers and every other word below `35 * 2^122` has `64 * QUINT_PAIR_NZ`
  (`card_merkleWords_fiber_flat`, from the base's `card_bv64_pair_quint`, `2^128 = 35 * QUINT_PAIR_NZ + 11`);
* `T` divides `11 * 2^122` (`denseT_mul_K`), so of the accepted words of label `t` exactly the ranks
  `r < min C (K - [t = T-1])` are heavy, `K = 11 * 2^(122-P)` (`dense_heavy_count`); the raw count is
  `64 * (QUINT_PAIR_NZ * C + min C (K - [t = T-1]))` (`card_denseAcceptAns_eq`; on layer 0, where `T * C` lies
  below the boundary, the minimum is `C`); it lies between `C * (64 * QUINT_PAIR_NZ)` and `C * (64 * QUINT_PAIR_0)`
  (`card_denseAcceptAns_ge`, `_le`, `_le_pair0`). Only the upper gate `T * C < 35 * 2^122` is used.

The fiber count of `merkleWords` repeats the base's private `splitMerkle256` and its
`card_loNodeM_eq`, `unpackNodeM`, `packNodeM_unpackNodeM` (`F5_2871/DigitsCarry.lean`) under our own
names, because the patched `DigitsCarry` imports this file and this file cannot import it.
-/

namespace ShrincsGolfCandidate.F5d

open BigOperators ShrincsGolfCandidate.F5_2871.Digits ShrincsGolfCandidate.F5_2871.Requests

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-! ### Definitions -/

/-- A digest pair read as one number: `p.1 + 2^64 * p.2`. -/
def flat (p : Node) : Nat := p.1.toNat + 2 ^ 64 * p.2.toNat

/-- The pair whose flat value is `x` (for `x < 2^128`), split at bit 64. -/
def unflat (x : Nat) : Node := (BitVec.ofNat 64 x, BitVec.ofNat 64 (x / 2 ^ 64))

/-- Dense validity: `1 ≤ flat p ≤ T * C`. The value `0` is invalid on purpose. -/
def denseValid (l : Fin 4) (p : Node) : Bool :=
  decide (1 ≤ flat p ∧ flat p ≤ denseT l * layerCount l)

/-- The label (the payload spliced into the sibling leaf): `(flat p - 1) % T`. -/
def denseLabel (l : Fin 4) (p : Node) : Nat := (flat p - 1) % denseT l

/-- The rank of the digit tuple: `(flat p - 1) / T`. -/
def denseRank (l : Fin 4) (p : Node) : Nat := (flat p - 1) / denseT l

/-- Acceptance for a target `t`: valid with label `t`. -/
def denseAccept (l : Fin 4) (p : Node) (t : Nat) : Bool :=
  denseValid l p && decide (denseLabel l p = t)

/-- The accepted word of label `t` and rank `r`: `flat = 1 + t + T * r`. -/
def denseWord (l : Fin 4) (t r : Nat) : Node := unflat (1 + t + denseT l * r)

/-! ### Flattening is injective -/

theorem flat_lt (p : Node) : flat p < 2 ^ 128 := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold flat
  omega

theorem flat_mod (p : Node) : flat p % 2 ^ 64 = p.1.toNat := by
  have h1 := p.1.isLt
  unfold flat
  omega

theorem flat_div (p : Node) : flat p / 2 ^ 64 = p.2.toNat := by
  have h1 := p.1.isLt
  unfold flat
  omega

theorem flat_injective : Function.Injective flat := by
  intro p q h
  have h1 : p.1.toNat = q.1.toNat := by rw [← flat_mod p, ← flat_mod q, h]
  have h2 : p.2.toNat = q.2.toNat := by rw [← flat_div p, ← flat_div q, h]
  exact Prod.ext (BitVec.eq_of_toNat_eq h1) (BitVec.eq_of_toNat_eq h2)

theorem flat_unflat (x : Nat) (hx : x < 2 ^ 128) : flat (unflat x) = x := by
  show (BitVec.ofNat 64 x).toNat + 2 ^ 64 * (BitVec.ofNat 64 (x / 2 ^ 64)).toNat = x
  simp only [BitVec.toNat_ofNat]
  omega

theorem unflat_flat (p : Node) : unflat (flat p) = p :=
  flat_injective (flat_unflat (flat p) (flat_lt p))

/-! ### Validity, label and rank -/

theorem denseValid_iff (l : Fin 4) (p : Node) :
    denseValid l p = true ↔ 1 ≤ flat p ∧ flat p ≤ denseT l * layerCount l := by
  simp only [denseValid, decide_eq_true_eq]

theorem denseAccept_iff (l : Fin 4) (p : Node) (t : Nat) :
    denseAccept l p t = true ↔ denseValid l p = true ∧ denseLabel l p = t := by
  simp only [denseAccept, Bool.and_eq_true, decide_eq_true_eq]

theorem denseLabel_lt (l : Fin 4) (p : Node) : denseLabel l p < denseT l :=
  Nat.mod_lt _ (denseT_pos l)

theorem denseRank_lt (l : Fin 4) (p : Node) (h : denseValid l p = true) :
    denseRank l p < layerCount l := by
  rw [denseValid_iff] at h
  unfold denseRank
  rw [Nat.div_lt_iff_lt_mul (denseT_pos l)]
  have hc := Nat.mul_comm (layerCount l) (denseT l)
  omega

/-- A valid pair is the word `1 + label + T * rank`. -/
theorem flat_eq (l : Fin 4) (p : Node) (h : denseValid l p = true) :
    flat p = 1 + denseLabel l p + denseT l * denseRank l p := by
  rw [denseValid_iff] at h
  have hdm := Nat.mod_add_div (flat p - 1) (denseT l)
  unfold denseLabel denseRank
  omega

theorem flat_lt_of_valid (l : Fin 4) (p : Node) (h : denseValid l p = true) :
    flat p < 35 * 2 ^ 122 := by
  rw [denseValid_iff] at h
  have hg := dense_gate_hi l
  omega

/-- The all-zero pair is invalid. -/
theorem denseValid_zero (l : Fin 4) : denseValid l (0#64, 0#64) = false := by
  have h0 : flat (0#64, 0#64) = 0 := by simp [flat]
  simp [denseValid, h0]

/-- Injectivity: two valid pairs with the same label and the same rank are equal. -/
theorem dense_eq_of_label_rank {l : Fin 4} {p q : Node}
    (hp : denseValid l p = true) (hq : denseValid l q = true)
    (hl : denseLabel l p = denseLabel l q) (hr : denseRank l p = denseRank l q) : p = q := by
  apply flat_injective
  rw [flat_eq l p hp, flat_eq l q hq, hl, hr]

/-! ### The accepted words of one label -/

theorem dense_word_le (l : Fin 4) {t r : Nat} (ht : t < denseT l) (hr : r < layerCount l) :
    1 + t + denseT l * r ≤ denseT l * layerCount l := by
  have h1 : denseT l * (r + 1) ≤ denseT l * layerCount l := Nat.mul_le_mul_left _ (by omega)
  have h2 : denseT l * (r + 1) = denseT l * r + denseT l := by ring
  omega

theorem flat_denseWord (l : Fin 4) (t r : Nat) (ht : t < denseT l) (hr : r < layerCount l) :
    flat (denseWord l t r) = 1 + t + denseT l * r := by
  unfold denseWord
  apply flat_unflat
  have h1 := dense_word_le l ht hr
  have h2 := denseTC_lt_pow128 l
  omega

theorem denseValid_denseWord (l : Fin 4) (t r : Nat) (ht : t < denseT l) (hr : r < layerCount l) :
    denseValid l (denseWord l t r) = true := by
  rw [denseValid_iff, flat_denseWord l t r ht hr]
  exact ⟨by omega, dense_word_le l ht hr⟩

theorem denseLabel_denseWord (l : Fin 4) (t r : Nat) (ht : t < denseT l) (hr : r < layerCount l) :
    denseLabel l (denseWord l t r) = t := by
  unfold denseLabel
  rw [flat_denseWord l t r ht hr, show 1 + t + denseT l * r - 1 = t + denseT l * r by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem denseRank_denseWord (l : Fin 4) (t r : Nat) (ht : t < denseT l) (hr : r < layerCount l) :
    denseRank l (denseWord l t r) = r := by
  unfold denseRank
  rw [flat_denseWord l t r ht hr, show 1 + t + denseT l * r - 1 = t + denseT l * r by omega,
    Nat.add_mul_div_left _ _ (denseT_pos l), Nat.div_eq_of_lt ht, Nat.zero_add]

theorem denseAccept_denseWord (l : Fin 4) (t r : Nat) (ht : t < denseT l) (hr : r < layerCount l) :
    denseAccept l (denseWord l t r) t = true :=
  (denseAccept_iff _ _ _).2 ⟨denseValid_denseWord l t r ht hr, denseLabel_denseWord l t r ht hr⟩

theorem denseWord_denseRank (l : Fin 4) (p : Node) (t : Nat) (h : denseAccept l p t = true) :
    denseWord l t (denseRank l p) = p := by
  obtain ⟨hv, hl⟩ := (denseAccept_iff l p t).1 h
  unfold denseWord
  rw [← hl, ← flat_eq l p hv]
  exact unflat_flat p

theorem denseWord_injOn (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    Set.InjOn (denseWord l t) ↑(Finset.range (layerCount l)) := by
  intro a ha b hb hab
  have ha' : a < layerCount l := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb' : b < layerCount l := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  calc a = denseRank l (denseWord l t a) := (denseRank_denseWord l t a ht ha').symm
    _ = denseRank l (denseWord l t b) := by rw [hab]
    _ = b := denseRank_denseWord l t b ht hb'

/-- The accepted pairs of a target `t < T` are the `C` words `1 + t + T * r`, `r < C`. -/
theorem denseAccept_set_eq (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    Finset.univ.filter (fun p : Node => denseAccept l p t = true) =
      (Finset.range (layerCount l)).image (denseWord l t) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    exact ⟨denseRank l p, denseRank_lt l p ((denseAccept_iff l p t).1 h).1,
      denseWord_denseRank l p t h⟩
  · rintro ⟨r, hr, rfl⟩
    exact denseAccept_denseWord l t r ht hr

/-- The word-level fiber of a target `t < T`, in bijection with the ranks through `denseRank`. -/
def denseFiberEquiv (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    {p : Node // denseAccept l p t = true} ≃ Fin (layerCount l) where
  toFun p := ⟨denseRank l p.1, denseRank_lt l p.1 ((denseAccept_iff l p.1 t).1 p.2).1⟩
  invFun r := ⟨denseWord l t r.1, denseAccept_denseWord l t r.1 ht r.2⟩
  left_inv p := Subtype.ext (denseWord_denseRank l p.1 t p.2)
  right_inv r := Fin.ext (denseRank_denseWord l t r.1 ht r.2)

/-- Exact acceptance count among word pairs for any target `t < T`: `layerCount l`. -/
theorem card_denseAccept_eq_layerCount (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    (Finset.univ.filter (fun p : Node => denseAccept l p t = true)).card = layerCount l := by
  rw [← Fintype.card_subtype, Fintype.card_congr (denseFiberEquiv l t ht), Fintype.card_fin]

/-- The same count with the range condition of a Merkle word written out (it is implied). -/
theorem card_denseAccept_flat_lt_eq_layerCount (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    (Finset.univ.filter (fun p : Node =>
      denseAccept l p t = true ∧ flat p < 35 * 2 ^ 122)).card = layerCount l := by
  have hiff : ∀ p : Node,
      (denseAccept l p t = true ∧ flat p < 35 * 2 ^ 122) ↔ denseAccept l p t = true := fun p =>
    Iff.intro And.left (fun h => And.intro h (flat_lt_of_valid l p ((denseAccept_iff l p t).1 h).1))
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight hiff),
    Fintype.card_subtype]
  exact card_denseAccept_eq_layerCount l t ht

/-! ### Merkle words of an oracle answer -/

theorem flat_merkleWords (x : BitVec 256) :
    flat (merkleWords x) =
      (x.extractLsb' 0 64).toNat + 2 ^ 64 * (x.extractLsb' 64 58).toNat + 2 ^ 122 * (quintOf x).val := by
  have h := packNodeM_snd_toNat (loNodeM x)
  show (packNodeM (loNodeM x)).1.toNat + 2 ^ 64 * (packNodeM (loNodeM x)).2.toNat = _
  rw [h]
  show (x.extractLsb' 0 64).toNat + 2 ^ 64 * ((x.extractLsb' 64 58).toNat + (quintOf x).val * 2 ^ 58) = _
  ring

theorem flat_merkleWords_lt (x : BitVec 256) : flat (merkleWords x) < 35 * 2 ^ 122 := by
  rw [flat_merkleWords]
  have h1 := (x.extractLsb' 0 64).isLt
  have h2 := (x.extractLsb' 64 58).isLt
  have h3 := (quintOf x).isLt
  omega

/-- The all-zero answer is invalid. -/
theorem denseValid_merkleWords_zero (l : Fin 4) : denseValid l (merkleWords 0#256) = false := by
  have h0 : flat (merkleWords 0#256) = 0 := by
    rw [flat_merkleWords]
    simp [quintOf]
  simp [denseValid, h0]

/-- The base's private `splitMerkle256` (`F5_2871/DigitsCarry.lean`), repeated under our name. -/
def denseSplit256 :
    BitVec 256 ≃ ((BitVec 64 × BitVec 58) × BitVec 6) × (BitVec 64 × BitVec 64) where
  toFun y := (((y.extractLsb' 0 64, y.extractLsb' 64 58), y.extractLsb' 122 6),
    (y.extractLsb' 128 64, y.extractLsb' 192 64))
  invFun p := (p.2.2 ++ p.2.1) ++ ((p.1.2 ++ p.1.1.2) ++ p.1.1.1)
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h1 : i < 128
    · rw [if_pos h1, BitVec.getLsbD_append]
      by_cases h2 : i < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
      · rw [if_neg h2, BitVec.getLsbD_append]
        by_cases h3 : i - 64 < 58
        · rw [if_pos h3, BitVec.getLsbD_extractLsb']
          have h4 : 64 + (i - 64) = i := by omega
          simp [h3, h4]
        · rw [if_neg h3, BitVec.getLsbD_extractLsb']
          have h4 : i - 64 - 58 < 6 := by omega
          have h5 : 122 + (i - 64 - 58) = i := by omega
          simp [h4, h5]
    · rw [if_neg h1, BitVec.getLsbD_append]
      by_cases h2 : i - 128 < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']
        have h4 : 128 + (i - 128) = i := by omega
        simp [h2, h4]
      · rw [if_neg h2, BitVec.getLsbD_extractLsb']
        have h3 : i - 128 - 64 < 64 := by omega
        have h4 : 192 + (i - 128 - 64) = i := by omega
        simp [h3, h4]
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, pad⟩, ⟨c, d⟩⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (Prod.ext ?_ ?_)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
      rw [BitVec.getLsbD_append, if_pos (by omega : i < 128), BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left,
        BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 122 + i < 128),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (122 + i < 64)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (122 + i - 64 < 58))]
      have : 122 + i - 64 - 58 = i := by omega
      rw [this]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
        Nat.add_sub_cancel_left, BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)),
        BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i - 128 < 64))]
      have : 192 + i - 128 - 64 = i := by omega
      rw [this]

/-- Exact fiber size of `loNodeM` at a node (the base's `card_loNodeM_eq`, repeated). -/
theorem dense_card_loNodeM_eq (target : NodeM) :
    (Finset.univ.filter (fun x : BitVec 256 => loNodeM x = target)).card =
      64 * (if target.2.2.val < 11 then QUINT_PAIR_0 else QUINT_PAIR_NZ) := by
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => loNodeM y = target)).card =
      ((Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1))) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         (q.1.toNat % 35 + 16 * (q.2.toNat % 35)) % 35 = target.2.2.val))).card := by
    refine Finset.card_bij (fun y _ => denseSplit256 y)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          loNodeM, quintOf, denseSplit256, Prod.ext_iff, Fin.ext_iff] at hy ⊢
        exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
      (fun _ _ _ _ h => denseSplit256.injective h)
      (fun z hz => ⟨denseSplit256.symm z, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
        have hs := denseSplit256.apply_symm_apply z
        have h1 : (denseSplit256.symm z).extractLsb' 0 64 = z.1.1.1 := congrArg (fun u => u.1.1.1) hs
        have h2 : (denseSplit256.symm z).extractLsb' 64 58 = z.1.1.2 := congrArg (fun u => u.1.1.2) hs
        have h3 : (denseSplit256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        have h4 : (denseSplit256.symm z).extractLsb' 192 64 = z.2.2 := congrArg (fun u => u.2.2) hs
        simp only [loNodeM, quintOf, h1, h2, h3, h4, Prod.ext_iff, Fin.ext_iff] at hz ⊢
        exact ⟨hz.1.1, hz.1.2, hz.2⟩, denseSplit256.apply_symm_apply z⟩)
  rw [hbij, Finset.card_product, card_bv64_pair_quint target.2.2]
  have hlow : (Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1))).card = 64 := by
    rw [show Finset.univ.filter (fun p : (BitVec 64 × BitVec 58) × BitVec 6 => p.1 = (target.1, target.2.1)) =
        ({(target.1, target.2.1)} : Finset (BitVec 64 × BitVec 58)) ×ˢ (Finset.univ : Finset (BitVec 6)) by
      ext ⟨a, b⟩; simp [eq_comm]]
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    let e : BitVec 6 ≃ Fin (2 ^ 6) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
    decide
  rw [hlow]

/-- The node of a Merkle-form pair (the base's `unpackNodeM`, repeated). -/
def denseUnpackM (p : Node) (h : p.2.toNat < 35 * 2 ^ 58) : NodeM :=
  (p.1, p.2.extractLsb' 0 58, ⟨p.2.toNat / 2 ^ 58, by omega⟩)

theorem packNodeM_denseUnpackM (p : Node) (h : p.2.toNat < 35 * 2 ^ 58) :
    packNodeM (denseUnpackM p h) = p := by
  unfold packNodeM denseUnpackM
  refine Prod.ext rfl ?_
  apply BitVec.eq_of_toNat_eq
  have h1 := packNodeM_snd_toNat (p.1, p.2.extractLsb' 0 58, ⟨p.2.toNat / 2 ^ 58, by omega⟩)
  unfold packNodeM at h1
  dsimp only at h1 ⊢
  rw [h1, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mul_comm, add_comm]
  exact Nat.div_add_mod p.2.toNat (2 ^ 58)


/-- Preimages of one Merkle word among the 256-bit answers: `64 * (q + 1)` below `11 * 2^122`
    (the heavy words, symbol below 11), `64 * q` above, `q = QUINT_PAIR_NZ`. -/
theorem card_merkleWords_fiber_flat (p : Node) (hp : flat p < 35 * 2 ^ 122) :
    (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card =
      64 * (if flat p < 11 * 2 ^ 122 then QUINT_PAIR_NZ + 1 else QUINT_PAIR_NZ) := by
  have h1 := p.1.isLt
  have hlt35 : p.2.toNat < 35 * 2 ^ 58 := by unfold flat at hp; omega
  have heq : (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)) =
      Finset.univ.filter (fun x : BitVec 256 => loNodeM x = denseUnpackM p hlt35) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold merkleWords
    constructor
    · intro h; exact packNodeM_injective (h.trans (packNodeM_denseUnpackM p hlt35).symm)
    · intro h; rw [h]; exact packNodeM_denseUnpackM p hlt35
  rw [heq, dense_card_loNodeM_eq]
  have hq : (denseUnpackM p hlt35).2.2.val = p.2.toNat / 2 ^ 58 := rfl
  have hq0 : QUINT_PAIR_0 = QUINT_PAIR_NZ + 1 := rfl
  rw [hq]
  by_cases hlo : flat p < 11 * 2 ^ 122
  · have hz : p.2.toNat / 2 ^ 58 < 11 := by unfold flat at hlo; omega
    rw [if_pos hz, if_pos hlo, hq0]
  · have hz : ¬ (p.2.toNat / 2 ^ 58 < 11) := by unfold flat at hlo; omega
    rw [if_neg hz, if_neg hlo]

/-! ### The raw count on 256-bit answers -/

/-- Which accepted words are heavy (below `11 * 2^122`): the ranks below `K - [t = T-1]`. -/
theorem dense_heavy_iff (l : Fin 4) (t r : Nat) (ht : t < denseT l) :
    1 + t + denseT l * r < 11 * 2 ^ 122 ↔
      r < denseK l - (if t = denseT l - 1 then 1 else 0) := by
  have hTK := denseT_mul_K l
  have hT := denseT_pos l
  have hK := denseK_pos l
  rw [← hTK]
  by_cases htl : t = denseT l - 1
  · rw [if_pos htl]
    constructor
    · intro h
      by_contra hc
      have h1 : denseT l * denseK l ≤ denseT l * (r + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : denseT l * (r + 1) = denseT l * r + denseT l := by ring
      omega
    · intro h
      have h1 : denseT l * (r + 2) ≤ denseT l * denseK l := Nat.mul_le_mul_left _ (by omega)
      have h2 : denseT l * (r + 2) = denseT l * r + denseT l + denseT l := by ring
      omega
  · rw [if_neg htl]
    constructor
    · intro h
      by_contra hc
      have h1 : denseT l * denseK l ≤ denseT l * r := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro h
      have h1 : denseT l * (r + 1) ≤ denseT l * denseK l := Nat.mul_le_mul_left _ (by omega)
      have h2 : denseT l * (r + 1) = denseT l * r + denseT l := by ring
      omega

/-- The heavy accepted words of label `t`: the first `min C (K - [t = T-1])` ranks. -/
theorem dense_heavy_count (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    ((Finset.range (layerCount l)).filter (fun r => 1 + t + denseT l * r < 11 * 2 ^ 122)).card =
      min (layerCount l) (denseK l - (if t = denseT l - 1 then 1 else 0)) := by
  have hfilt : (Finset.range (layerCount l)).filter (fun r => 1 + t + denseT l * r < 11 * 2 ^ 122) =
      Finset.range (min (layerCount l) (denseK l - (if t = denseT l - 1 then 1 else 0))) := by
    ext r
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, Nat.lt_min]
    have hiff := dense_heavy_iff l t r ht
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hiff.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hiff.2 h2⟩
  rw [hfilt, Finset.card_range]

theorem card_denseAcceptAns_eq_sum (l : Fin 4) (t : Nat) :
    (Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)).card =
      ∑ p ∈ Finset.univ.filter (fun p : Node => denseAccept l p t = true),
        (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
  have hmaps : Set.MapsTo merkleWords
      (↑(Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)))
      (↑(Finset.univ.filter (fun p : Node => denseAccept l p t = true))) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hacc : denseAccept l p t = true := hp.2
  apply congrArg Finset.card
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · intro h; exact ⟨Finset.mem_univ _, h.2⟩
  · intro h
    refine ⟨⟨Finset.mem_univ _, ?_⟩, h.2⟩
    rw [h.2]; exact hacc

/-- Exact raw count: for `t < T`, the number of 256-bit answers whose Merkle words are valid with
    label `t` is `64 * (QUINT_PAIR_NZ * C + min C (K - [t = T-1]))`. Uses only the upper gate. -/
theorem card_denseAcceptAns_eq (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    (Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)).card =
      64 * (QUINT_PAIR_NZ * layerCount l +
        min (layerCount l) (denseK l - (if t = denseT l - 1 then 1 else 0))) := by
  rw [card_denseAcceptAns_eq_sum, denseAccept_set_eq l t ht,
    Finset.sum_image (denseWord_injOn l t ht)]
  have hterm : ∀ r ∈ Finset.range (layerCount l),
      (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = denseWord l t r)).card =
        64 * QUINT_PAIR_NZ + 64 * (if 1 + t + denseT l * r < 11 * 2 ^ 122 then 1 else 0) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hf := flat_denseWord l t r ht hr'
    have hle := dense_word_le l ht hr'
    have hg := dense_gate_hi l
    rw [card_merkleWords_fiber_flat (denseWord l t r) (by omega), hf]
    split_ifs <;> ring
  have hcnt : ∑ r ∈ Finset.range (layerCount l), (if 1 + t + denseT l * r < 11 * 2 ^ 122 then 1 else 0) =
      min (layerCount l) (denseK l - (if t = denseT l - 1 then 1 else 0)) := by
    rw [← dense_heavy_count l t ht, Finset.card_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum, hcnt]
  ring

/-- The exact count with the acceptance test written as validity and label. -/
theorem card_denseValidLabelAns_eq (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    (Finset.univ.filter (fun x : BitVec 256 =>
      denseValid l (merkleWords x) = true ∧ denseLabel l (merkleWords x) = t)).card =
      64 * (QUINT_PAIR_NZ * layerCount l +
        min (layerCount l) (denseK l - (if t = denseT l - 1 then 1 else 0))) := by
  have hset : Finset.univ.filter (fun x : BitVec 256 =>
      denseValid l (merkleWords x) = true ∧ denseLabel l (merkleWords x) = t) =
      Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, denseAccept_iff]
  rw [hset]
  exact card_denseAcceptAns_eq l t ht

/-- Per accepted word: its fibre has between `64 * q` and `64 * (q + 1)` answers, `q = QUINT_PAIR_NZ`. -/
private theorem fiber_bounds (l : Fin 4) (t : Nat) (p : Node) (hacc : denseAccept l p t = true) :
    64 * QUINT_PAIR_NZ ≤ (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card ∧
      (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card ≤ 64 * (QUINT_PAIR_NZ + 1) := by
  have hv := ((denseAccept_iff l p t).1 hacc).1
  rw [card_merkleWords_fiber_flat p (flat_lt_of_valid l p hv)]
  generalize QUINT_PAIR_NZ = q
  split_ifs <;> constructor <;> omega

/-- Lower bound (what completeness consumes): at least `C * (64 * QUINT_PAIR_NZ)` answers. Proved from the
    per-word fibre and the word count alone (the base's proof shape), not from the exact count. -/
theorem card_denseAcceptAns_ge (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    layerCount l * (64 * QUINT_PAIR_NZ) ≤
      (Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)).card := by
  rw [card_denseAcceptAns_eq_sum l t]
  have hS := card_denseAccept_eq_layerCount l t ht
  have hb : ∀ p ∈ Finset.univ.filter (fun p : Node => denseAccept l p t = true),
      64 * QUINT_PAIR_NZ ≤ (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (fiber_bounds l t p hp).1
  revert hb
  generalize QUINT_PAIR_NZ = q
  intro hb
  rw [← hS]
  have h := Finset.card_nsmul_le_sum _ _ _ hb
  rw [smul_eq_mul] at h
  exact h

/-- The upper bound written `C * (64 * (QUINT_PAIR_NZ + 1))`. Proved from the per-word fibre and the word count
    alone, not from the exact count. -/
theorem card_denseAcceptAns_le (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    (Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)).card ≤
      layerCount l * (64 * (QUINT_PAIR_NZ + 1)) := by
  rw [card_denseAcceptAns_eq_sum l t]
  have hS := card_denseAccept_eq_layerCount l t ht
  have hb : ∀ p ∈ Finset.univ.filter (fun p : Node => denseAccept l p t = true),
      (Finset.univ.filter (fun x : BitVec 256 => merkleWords x = p)).card ≤ 64 * (QUINT_PAIR_NZ + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (fiber_bounds l t p hp).2
  revert hb
  generalize QUINT_PAIR_NZ = q
  intro hb
  rw [← hS]
  have h := Finset.sum_le_card_nsmul _ _ _ hb
  rw [smul_eq_mul] at h
  exact h

/-- Upper bound in the base's form: at most `C * (64 * QUINT_PAIR_0)` answers. -/
theorem card_denseAcceptAns_le_pair0 (l : Fin 4) (t : Nat) (ht : t < denseT l) :
    (Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)).card ≤
      layerCount l * (64 * QUINT_PAIR_0) := by
  rw [show QUINT_PAIR_0 = QUINT_PAIR_NZ + 1 from rfl]
  exact card_denseAcceptAns_le l t ht

/-- No answer is accepted for a target `t ≥ T`. -/
theorem card_denseAcceptAns_of_ge (l : Fin 4) (t : Nat) (ht : denseT l ≤ t) :
    (Finset.univ.filter (fun x : BitVec 256 => denseAccept l (merkleWords x) t = true)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have h2 := ((denseAccept_iff _ _ _).1 h).2
  have h3 := denseLabel_lt l (merkleWords x)
  omega

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.flat_injective
#print axioms ShrincsGolfCandidate.F5d.denseLabel_lt
#print axioms ShrincsGolfCandidate.F5d.denseRank_lt
#print axioms ShrincsGolfCandidate.F5d.flat_eq
#print axioms ShrincsGolfCandidate.F5d.flat_lt_of_valid
#print axioms ShrincsGolfCandidate.F5d.flat_merkleWords_lt
#print axioms ShrincsGolfCandidate.F5d.denseAccept_set_eq
#print axioms ShrincsGolfCandidate.F5d.card_denseAccept_flat_lt_eq_layerCount
#print axioms ShrincsGolfCandidate.F5d.dense_heavy_count
#print axioms ShrincsGolfCandidate.F5d.card_denseAcceptAns_of_ge
#print axioms ShrincsGolfCandidate.F5d.denseValid_zero
#print axioms ShrincsGolfCandidate.F5d.denseValid_merkleWords_zero
#print axioms ShrincsGolfCandidate.F5d.dense_eq_of_label_rank
#print axioms ShrincsGolfCandidate.F5d.denseFiberEquiv
#print axioms ShrincsGolfCandidate.F5d.card_denseAccept_eq_layerCount
#print axioms ShrincsGolfCandidate.F5d.card_merkleWords_fiber_flat
#print axioms ShrincsGolfCandidate.F5d.card_denseAcceptAns_eq
#print axioms ShrincsGolfCandidate.F5d.card_denseValidLabelAns_eq
#print axioms ShrincsGolfCandidate.F5d.card_denseAcceptAns_ge
#print axioms ShrincsGolfCandidate.F5d.card_denseAcceptAns_le
#print axioms ShrincsGolfCandidate.F5d.card_denseAcceptAns_le_pair0
