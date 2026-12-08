import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Carry1 · the top node `auth[3][8]`: gate bits, raw bits, four layer digits, quotient digit

New file of the carry entry built on the accepted 2,881-byte leader (Apache License 2.0 repository); the
mixed-radix kernel is the leader's own `Security/WaveD/FracCodec.lean`.

The signer's slot-`40` node `x = auth[3][8]` (a Merkle-type node, `x < 69 · 2^121`) splits as

  `x = g + 2^16 · (r + 2^42 · q)`,  `g < 2^16` (the gate bits, carried by the message digest),
  `r < 2^42` (raw wire bits), `q < 69 · 2^63`,

and `q` is written in the mixed radix `[T_0, T_1, T_2, T_3, 64]` (`topRadices`, little-endian): the four
remainders of the successive divisions by `T_0, T_1, T_2, T_3` are the layer digits **in layer order
`0, 1, 2, 3`** (`nodeDigit l x`, `l < 4`), carried by the four layer digests, and the last quotient
`sq = nodeDigit 4 x < 64` is a wire digit. The wire view of the slot is `w = r + 2^42 · sq < 2^48`
(`topStrip`).

The verifier recomposes `q` from the four digits and `sq = w / 2^42` (`topQOf`), rejects `q ≥ 69 · 2^63`
(`topSpliceOk`; without the check the image is `[0, 64 · ∏ T)`, which exceeds the honest range), and
rebuilds the node (`topJoin`).

Main results:
* `topJoin_split`, `topSpliceOk_split`: join ∘ split is the identity on the honest range `InTop`;
* `topStrip_topJoin`, `topGate_topJoin`, `nodeDigit_topJoin`, `inTop_topJoin`: split ∘ join under
  digit-below-radix, `w < 2^48` (so `sq < 64`), `c < 2^16` and the range check;
* `topJoin_inj`: the join is injective on checked inputs.
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Security.WaveD

/-! ### Radices -/

/-- Digit radix of layer `l`: `T_l = ⌊2^136 / (474 · N_HTX l)⌋` (`58099, 58099, 54666, 54666`; the equation
    with the codeword counts is `htDigitRadix_eq` in `Carry1/DecodeC.lean`). -/
def htDigitRadix : Nat → Nat
  | 0 => 58099
  | 1 => 58099
  | 2 => 54666
  | _ => 54666

theorem htDigitRadix_of_three_le {l : Nat} (hl : 3 ≤ l) : htDigitRadix l = 54666 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  rfl

theorem htDigitRadix_pos (l : Nat) : 0 < htDigitRadix l := by
  match l with
  | 0 | 1 | 2 => decide
  | k + 3 => rw [htDigitRadix_of_three_le (by omega)]; decide

/-- Raw wire bits of the top node (node bits `16 .. 57`). -/
def TOP_RAW_BITS : Nat := 42
/-- Radix of the last quotient `sq` (a checked mixed-radix wire digit). -/
def TOP_SQ_RADIX : Nat := 64
/-- Honest range of the recomposed quotient: `q < 69 · 2^63` (node `< 69 · 2^121`). -/
def TOP_Q_LIMIT : Nat := 69 * 2 ^ 63

/-- The quotient's mixed radix, little-endian: the four layer digits (layers `0..3`), then `sq`. -/
def topRadices : List Nat := [htDigitRadix 0, htDigitRadix 1, htDigitRadix 2, htDigitRadix 3, TOP_SQ_RADIX]

theorem topRadices_length : topRadices.length = 5 := rfl

theorem topRadices_getD {l : Nat} (hl : l < 4) : topRadices.getD l 0 = htDigitRadix l := by
  interval_cases l <;> rfl

theorem topRadices_getD_four : topRadices.getD 4 0 = TOP_SQ_RADIX := rfl

theorem topRadices_prod : topRadices.prod = 58099 * 58099 * 54666 * 54666 * 64 := by decide

/-- The range check is needed: `69 · 2^63 < 64 · T_0 · T_1 · T_2 · T_3`. -/
theorem topQLimit_lt_prod : TOP_Q_LIMIT < topRadices.prod := by
  rw [topRadices_prod]; unfold TOP_Q_LIMIT; decide

/-! ### Views of a node -/

/-- Honest range of the top node: a Merkle-type node (`InMerkle`, `x < 138 · 2^120 = 69 · 2^121`). -/
def InTop (x : Node) : Prop := x.toNat < 69 * 2 ^ 121

/-- Range of the slot's wire view: `w < 64 · 2^42 = 2^48`. -/
def InTopWire (w : Node) : Prop := w.toNat < TOP_SQ_RADIX * 2 ^ TOP_RAW_BITS

/-- The gate bits: node bits `0 .. 15`. -/
def topGate (x : Node) : Nat := x.toNat % 2 ^ 16

/-- The raw wire bits: node bits `16 .. 57`. -/
def topRaw (x : Node) : Nat := x.toNat / 2 ^ 16 % 2 ^ 42

/-- The quotient `q = x >> 58`. -/
def topQ (x : Node) : Nat := x.toNat / 2 ^ 58

/-- Digit `l` of the quotient in the radix `topRadices`: the layer digits for `l < 4` (layer order), `sq` for
    `l = 4`. -/
def nodeDigit (l : Nat) (x : Node) : Nat := (FracCodec.decode topRadices (topQ x)).getD l 0

/-- The four layer digits, in layer order `0, 1, 2, 3`. -/
def topDigits (x : Node) : List Nat := [nodeDigit 0 x, nodeDigit 1 x, nodeDigit 2 x, nodeDigit 3 x]

/-- The stripped wire view of the slot: `r + 2^42 · sq`. -/
def topStrip (x : Node) : Node := BitVec.ofNat 129 (topRaw x + 2 ^ 42 * nodeDigit 4 x)

/-- The verifier's digit vector: the four collected layer digits (`ds`, layer order) and `sq = w / 2^42`. -/
def topDigitList (w : Node) (ds : List Nat) : List Nat :=
  [ds.getD 0 0, ds.getD 1 0, ds.getD 2 0, ds.getD 3 0, w.toNat / 2 ^ 42]

/-- The recomposed quotient. -/
def topQOf (w : Node) (ds : List Nat) : Nat := FracCodec.encode topRadices (topDigitList w ds)

/-- The verifier's range check: the recomposed quotient is below `69 · 2^63`. -/
def topSpliceOk (w : Node) (ds : List Nat) : Bool := decide (topQOf w ds < TOP_Q_LIMIT)

/-- The verifier's node: gate bits `c`, the raw bits of `w`, the recomposed quotient. -/
def topJoin (w : Node) (c : Nat) (ds : List Nat) : Node :=
  BitVec.ofNat 129 (c + 2 ^ 16 * (w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds))

/-! ### Arithmetic helpers -/

private theorem lo_hi_mod {a n : Nat} (b : Nat) (ha : a < 2 ^ n) : (a + 2 ^ n * b) % 2 ^ n = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem lo_hi_div {a n : Nat} (b : Nat) (ha : a < 2 ^ n) : (a + 2 ^ n * b) / 2 ^ n = b := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Every decoded digit is below its radix. -/
theorem decode_getD_lt : ∀ (rs : List Nat) (v i : Nat), 0 < rs.getD i 0 →
    (FracCodec.decode rs v).getD i 0 < rs.getD i 0
  | [], _, i, h => by simp at h
  | r :: rs, v, 0, h => by
    simp only [FracCodec.decode_cons, List.getD_cons_zero] at h ⊢
    exact Nat.mod_lt v h
  | r :: rs, v, i + 1, h => by
    simp only [FracCodec.decode_cons, List.getD_cons_succ] at h ⊢
    exact decode_getD_lt rs (v / r) i h

private theorem list5_eta : ∀ L : List Nat, L.length = 5 →
    [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0, L.getD 4 0] = L
  | [_, _, _, _, _], _ => rfl
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

/-! ### Digit bounds and the wire view -/

theorem nodeDigit_lt {l : Nat} (hl : l < 4) (x : Node) : nodeDigit l x < htDigitRadix l := by
  have h := decode_getD_lt topRadices (topQ x) l (by rw [topRadices_getD hl]; exact htDigitRadix_pos l)
  rw [topRadices_getD hl] at h
  exact h

theorem nodeDigit_four_lt (x : Node) : nodeDigit 4 x < TOP_SQ_RADIX := by
  have h := decode_getD_lt topRadices (topQ x) 4 (by rw [topRadices_getD_four]; decide)
  rw [topRadices_getD_four] at h
  exact h

theorem topRaw_lt (x : Node) : topRaw x < 2 ^ 42 := Nat.mod_lt _ (by positivity)

theorem topGate_lt (x : Node) : topGate x < 2 ^ 16 := Nat.mod_lt _ (by positivity)

private theorem strip_lt (x : Node) : topRaw x + 2 ^ 42 * nodeDigit 4 x < 2 ^ 48 := by
  have h1 := topRaw_lt x
  have h2 : nodeDigit 4 x + 1 ≤ 64 := nodeDigit_four_lt x
  calc topRaw x + 2 ^ 42 * nodeDigit 4 x < 2 ^ 42 + 2 ^ 42 * nodeDigit 4 x := by omega
    _ = 2 ^ 42 * (nodeDigit 4 x + 1) := by ring
    _ ≤ 2 ^ 42 * 64 := Nat.mul_le_mul_left _ h2
    _ = 2 ^ 48 := by norm_num

theorem topStrip_toNat (x : Node) : (topStrip x).toNat = topRaw x + 2 ^ 42 * nodeDigit 4 x := by
  unfold topStrip
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (strip_lt x) (by norm_num))]

theorem inTopWire_topStrip (x : Node) : InTopWire (topStrip x) := by
  unfold InTopWire TOP_SQ_RADIX TOP_RAW_BITS
  rw [topStrip_toNat]
  exact lt_of_lt_of_eq (strip_lt x) (by norm_num)

theorem topStrip_lo (x : Node) : (topStrip x).toNat % 2 ^ 42 = topRaw x := by
  rw [topStrip_toNat, lo_hi_mod _ (topRaw_lt x)]

theorem topStrip_hi (x : Node) : (topStrip x).toNat / 2 ^ 42 = nodeDigit 4 x := by
  rw [topStrip_toNat, lo_hi_div _ (topRaw_lt x)]

/-- `x = g + 2^16 · (r + 2^42 · q)`. -/
theorem topNode_decomp (x : Node) : x.toNat = topGate x + 2 ^ 16 * (topRaw x + 2 ^ 42 * topQ x) := by
  unfold topGate topRaw topQ
  have h3 : x.toNat / 2 ^ 16 / 2 ^ 42 = x.toNat / 2 ^ 58 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [← h3, Nat.mod_add_div (x.toNat / 2 ^ 16) (2 ^ 42), Nat.mod_add_div]

theorem topQ_lt {x : Node} (hx : InTop x) : topQ x < TOP_Q_LIMIT := by
  unfold topQ TOP_Q_LIMIT
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  unfold InTop at hx
  calc x.toNat < 69 * 2 ^ 121 := hx
    _ = 69 * 2 ^ 63 * 2 ^ 58 := by norm_num

/-! ### Join ∘ split on the honest range -/

/-- The verifier's digit vector of the stripped honest view is the decoded quotient. -/
theorem topDigitList_split (x : Node) :
    topDigitList (topStrip x) (topDigits x) = FracCodec.decode topRadices (topQ x) := by
  have hlen : (FracCodec.decode topRadices (topQ x)).length = 5 := by
    rw [FracCodec.length_decode]; rfl
  rw [← list5_eta _ hlen]
  unfold topDigitList
  rw [topStrip_hi]
  rfl

theorem topQOf_split {x : Node} (hx : InTop x) : topQOf (topStrip x) (topDigits x) = topQ x := by
  unfold topQOf
  rw [topDigitList_split]
  exact FracCodec.encode_decode (lt_trans (topQ_lt hx) topQLimit_lt_prod)

theorem topSpliceOk_split {x : Node} (hx : InTop x) : topSpliceOk (topStrip x) (topDigits x) = true := by
  unfold topSpliceOk
  rw [topQOf_split hx]
  exact decide_eq_true (topQ_lt hx)

/-- **Join ∘ split.** On the honest range the verifier rebuilds the node from its gate bits, its wire view and
    its four layer digits. -/
theorem topJoin_split {x : Node} (hx : InTop x) : topJoin (topStrip x) (topGate x) (topDigits x) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold topJoin
  rw [topQOf_split hx, topStrip_lo, ← topNode_decomp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

/-! ### Split ∘ join under the checks -/

theorem valid_topDigitList {w : Node} {ds : List Nat} (hw : InTopWire w)
    (hd : ∀ l < 4, ds.getD l 0 < htDigitRadix l) :
    FracCodec.valid topRadices (topDigitList w ds) = true := by
  have hsq : w.toNat / 2 ^ 42 < TOP_SQ_RADIX := by
    unfold InTopWire TOP_RAW_BITS at hw
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hw
  unfold topRadices topDigitList
  refine FracCodec.valid_cons.mpr ⟨hd 0 (by omega), FracCodec.valid_cons.mpr ⟨hd 1 (by omega),
    FracCodec.valid_cons.mpr ⟨hd 2 (by omega), FracCodec.valid_cons.mpr ⟨hd 3 (by omega),
    FracCodec.valid_cons.mpr ⟨hsq, rfl⟩⟩⟩⟩⟩

theorem topQOf_lt_of_ok {w : Node} {ds : List Nat} (hok : topSpliceOk w ds = true) :
    topQOf w ds < TOP_Q_LIMIT := of_decide_eq_true hok

/-- The joined node's value (no wrap-around). -/
theorem topJoin_toNat {w : Node} {c : Nat} {ds : List Nat} (hc : c < 2 ^ 16) (hok : topSpliceOk w ds = true) :
    (topJoin w c ds).toNat = c + 2 ^ 16 * (w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds) ∧
      c + 2 ^ 16 * (w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds) < 69 * 2 ^ 121 := by
  have hq : topQOf w ds + 1 ≤ 69 * 2 ^ 63 := topQOf_lt_of_ok hok
  have hr : w.toNat % 2 ^ 42 < 2 ^ 42 := Nat.mod_lt _ (by positivity)
  have h1 : w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds + 1 ≤ 69 * 2 ^ 105 := by
    calc w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds + 1 ≤ 2 ^ 42 + 2 ^ 42 * topQOf w ds := by omega
      _ = 2 ^ 42 * (topQOf w ds + 1) := by ring
      _ ≤ 2 ^ 42 * (69 * 2 ^ 63) := Nat.mul_le_mul_left _ hq
      _ = 69 * 2 ^ 105 := by norm_num
  have h2 : c + 2 ^ 16 * (w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds) < 69 * 2 ^ 121 := by
    calc c + 2 ^ 16 * (w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds)
        < 2 ^ 16 + 2 ^ 16 * (w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds) := by omega
      _ = 2 ^ 16 * (w.toNat % 2 ^ 42 + 2 ^ 42 * topQOf w ds + 1) := by ring
      _ ≤ 2 ^ 16 * (69 * 2 ^ 105) := Nat.mul_le_mul_left _ h1
      _ = 69 * 2 ^ 121 := by norm_num
  refine ⟨?_, h2⟩
  unfold topJoin
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le h2 (by norm_num))]

theorem inTop_topJoin {w : Node} {c : Nat} {ds : List Nat} (hc : c < 2 ^ 16) (hok : topSpliceOk w ds = true) :
    InTop (topJoin w c ds) := by
  unfold InTop
  obtain ⟨h1, h2⟩ := topJoin_toNat (w := w) (ds := ds) hc hok
  rw [h1]; exact h2

theorem topGate_topJoin {w : Node} {c : Nat} {ds : List Nat} (hc : c < 2 ^ 16) (hok : topSpliceOk w ds = true) :
    topGate (topJoin w c ds) = c := by
  unfold topGate
  rw [(topJoin_toNat hc hok).1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem topRaw_topJoin {w : Node} {c : Nat} {ds : List Nat} (hc : c < 2 ^ 16) (hok : topSpliceOk w ds = true) :
    topRaw (topJoin w c ds) = w.toNat % 2 ^ 42 := by
  unfold topRaw
  rw [(topJoin_toNat hc hok).1, lo_hi_div _ hc, lo_hi_mod _ (Nat.mod_lt _ (by positivity))]

theorem topQ_topJoin {w : Node} {c : Nat} {ds : List Nat} (hc : c < 2 ^ 16) (hok : topSpliceOk w ds = true) :
    topQ (topJoin w c ds) = topQOf w ds := by
  unfold topQ
  have h58 : (2 : Nat) ^ 58 = 2 ^ 16 * 2 ^ 42 := by rw [← pow_add]
  rw [(topJoin_toNat hc hok).1, h58, ← Nat.div_div_eq_div_mul, lo_hi_div _ hc,
    lo_hi_div _ (Nat.mod_lt _ (by positivity))]

/-- The decoded quotient of a checked join is the verifier's digit vector. -/
theorem decode_topQ_topJoin {w : Node} {c : Nat} {ds : List Nat} (hw : InTopWire w) (hc : c < 2 ^ 16)
    (hd : ∀ l < 4, ds.getD l 0 < htDigitRadix l) (hok : topSpliceOk w ds = true) :
    FracCodec.decode topRadices (topQ (topJoin w c ds)) = topDigitList w ds := by
  rw [topQ_topJoin hc hok]
  exact FracCodec.decode_encode (valid_topDigitList hw hd)

/-- **Split ∘ join, digits.** Layer digit `l < 4` of a checked join is the collected digit `l`. -/
theorem nodeDigit_topJoin {w : Node} {c : Nat} {ds : List Nat} (hw : InTopWire w) (hc : c < 2 ^ 16)
    (hd : ∀ l < 4, ds.getD l 0 < htDigitRadix l) (hok : topSpliceOk w ds = true) {l : Nat} (hl : l < 4) :
    nodeDigit l (topJoin w c ds) = ds.getD l 0 := by
  unfold nodeDigit
  rw [decode_topQ_topJoin hw hc hd hok]
  interval_cases l <;> rfl

theorem nodeDigit_four_topJoin {w : Node} {c : Nat} {ds : List Nat} (hw : InTopWire w) (hc : c < 2 ^ 16)
    (hd : ∀ l < 4, ds.getD l 0 < htDigitRadix l) (hok : topSpliceOk w ds = true) :
    nodeDigit 4 (topJoin w c ds) = w.toNat / 2 ^ 42 := by
  unfold nodeDigit
  rw [decode_topQ_topJoin hw hc hd hok]
  rfl

theorem topDigits_topJoin {w : Node} {c : Nat} {ds : List Nat} (hw : InTopWire w) (hc : c < 2 ^ 16)
    (hd : ∀ l < 4, ds.getD l 0 < htDigitRadix l) (hok : topSpliceOk w ds = true) :
    topDigits (topJoin w c ds) = [ds.getD 0 0, ds.getD 1 0, ds.getD 2 0, ds.getD 3 0] := by
  unfold topDigits
  rw [nodeDigit_topJoin hw hc hd hok (by decide), nodeDigit_topJoin hw hc hd hok (by decide),
    nodeDigit_topJoin hw hc hd hok (by decide), nodeDigit_topJoin hw hc hd hok (by decide)]

/-- A four-element digit list is its own `getD` vector. -/
theorem list4_getD_eta : ∀ {ds : List Nat}, ds.length = 4 →
    [ds.getD 0 0, ds.getD 1 0, ds.getD 2 0, ds.getD 3 0] = ds
  | [_, _, _, _], _ => rfl
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

/-- **Split ∘ join, wire view.** The stripped view of a checked join is the wire value. -/
theorem topStrip_topJoin {w : Node} {c : Nat} {ds : List Nat} (hw : InTopWire w) (hc : c < 2 ^ 16)
    (hd : ∀ l < 4, ds.getD l 0 < htDigitRadix l) (hok : topSpliceOk w ds = true) :
    topStrip (topJoin w c ds) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [topStrip_toNat, topRaw_topJoin hc hok, nodeDigit_four_topJoin hw hc hd hok]
  exact Nat.mod_add_div _ _

/-- **Injectivity of the join** on checked inputs: the node determines the gate bits, the wire view and the four
    layer digits. -/
theorem topJoin_inj {w w' : Node} {c c' : Nat} {ds ds' : List Nat}
    (hw : InTopWire w) (hw' : InTopWire w') (hc : c < 2 ^ 16) (hc' : c' < 2 ^ 16)
    (hd : ∀ l < 4, ds.getD l 0 < htDigitRadix l) (hd' : ∀ l < 4, ds'.getD l 0 < htDigitRadix l)
    (hok : topSpliceOk w ds = true) (hok' : topSpliceOk w' ds' = true)
    (h : topJoin w c ds = topJoin w' c' ds') :
    w = w' ∧ c = c' ∧ ∀ l < 4, ds.getD l 0 = ds'.getD l 0 := by
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · rw [← topStrip_topJoin hw hc hd hok, h, topStrip_topJoin hw' hc' hd' hok']
  · rw [← topGate_topJoin (w := w) (ds := ds) hc hok, h, topGate_topJoin hc' hok']
  · rw [← nodeDigit_topJoin hw hc hd hok hl, h, nodeDigit_topJoin hw' hc' hd' hok' hl]

/-- The layer digits of an honest node are below their radices (the collected digits of the honest
    verifier). -/
theorem topDigits_getD_lt (x : Node) : ∀ l < 4, (topDigits x).getD l 0 < htDigitRadix l := by
  intro l hl
  have h : (topDigits x).getD l 0 = nodeDigit l x := by interval_cases l <;> rfl
  rw [h]; exact nodeDigit_lt hl x

theorem topDigits_length (x : Node) : (topDigits x).length = 4 := rfl

/-! ### The pieces codec, in the form of the binding lemma's interface

`TopPieces` is field for field the binding lemma's `NodePieces` (`Carry1/BindTest.lean`): the gate bits (message
digest), the raw wire bits, the four layer digits (layer order `0..3`) and the quotient digit `sq`; `TopCarry` is its
`CarryIn`; `TopPiecesOK` has the body of its `PiecesOK`. `topRecomp` is the codec's recomposition (`none` iff the
recomposed quotient is `≥ 69 · 2^63`), `topSplit` its canonical split, and `topSplit_topRecomp` is `split_recomp` in
BindTest's form at the radices gate `2^16`, raw `2^42`, `sq` `64`, digits `htDigitRadix l`
(`58099, 58099, 54666, 54666`). -/

/-- The pieces the verifier recomposes the top node from (BindTest's `NodePieces`, field for field). -/
structure TopPieces where
  gate : Nat
  raw : Nat
  digits : List Nat
  sq : Nat

/-- The carried inputs other than the digits (BindTest's `CarryIn`, field for field): the gate bits (message digest)
    and the raw bits and quotient digit (wire). -/
structure TopCarry where
  gate : Nat
  raw : Nat
  sq : Nat

/-- Radix of the gate field. -/
def TOP_GATE_R : Nat := 2 ^ 16
/-- Radix of the raw field. -/
def TOP_RAW_R : Nat := 2 ^ TOP_RAW_BITS

/-- BindTest's `PiecesOK`, the same body. -/
def TopPiecesOK (gateR rawR sqR : Nat) (digRadix : Nat → Nat) (pc : TopPieces) : Prop :=
  pc.gate < gateR ∧ pc.raw < rawR ∧ pc.sq < sqR ∧ pc.digits.length = D_LAYERS ∧
    ∀ i, i < pc.digits.length → pc.digits.getD i 0 < digRadix i

/-- The recomposed quotient of a piece vector (digits in layer order, then `sq`). -/
def topPiecesQ (pc : TopPieces) : Nat :=
  FracCodec.encode topRadices [pc.digits.getD 0 0, pc.digits.getD 1 0, pc.digits.getD 2 0, pc.digits.getD 3 0, pc.sq]

/-- The recomposition with the range check: `gate + 2^16 · (raw + 2^42 · q)`, rejected iff `q ≥ 69 · 2^63`. -/
def topRecomp (pc : TopPieces) : Option Node :=
  if topPiecesQ pc < TOP_Q_LIMIT then
    some (BitVec.ofNat 129 (pc.gate + 2 ^ 16 * (pc.raw + 2 ^ 42 * topPiecesQ pc)))
  else none

/-- The canonical split of a node: gate bits, raw bits, the four layer digits, the quotient digit. -/
def topSplit (n : Node) : TopPieces := ⟨topGate n, topRaw n, topDigits n, nodeDigit 4 n⟩

theorem topRecomp_eq_none_iff (pc : TopPieces) : topRecomp pc = none ↔ TOP_Q_LIMIT ≤ topPiecesQ pc := by
  unfold topRecomp
  by_cases h : topPiecesQ pc < TOP_Q_LIMIT
  · rw [if_pos h]
    exact ⟨fun h' => (by cases h'), fun h' => absurd h (by omega)⟩
  · rw [if_neg h]
    exact ⟨fun _ => (by omega), fun _ => rfl⟩

/-- On a wire value `w`, the recomposition of (gate, `w mod 2^42`, digits, `w / 2^42`) is the checked join. -/
theorem topRecomp_wire (w : Node) (c : Nat) (ds : List Nat) :
    topRecomp ⟨c, w.toNat % 2 ^ 42, ds, w.toNat / 2 ^ 42⟩ =
      if topSpliceOk w ds = true then some (topJoin w c ds) else none := by
  have hq : topPiecesQ ⟨c, w.toNat % 2 ^ 42, ds, w.toNat / 2 ^ 42⟩ = topQOf w ds := rfl
  unfold topRecomp topSpliceOk topJoin
  rw [hq]
  by_cases h : topQOf w ds < TOP_Q_LIMIT
  · rw [if_pos h, if_pos (decide_eq_true h)]
  · rw [if_neg h, if_neg (by simpa using h)]

/-- Every split is in range. -/
theorem topSplit_ok (n : Node) : TopPiecesOK TOP_GATE_R TOP_RAW_R TOP_SQ_RADIX htDigitRadix (topSplit n) :=
  ⟨topGate_lt n, topRaw_lt n, nodeDigit_four_lt n, rfl, fun i hi => topDigits_getD_lt n i hi⟩

/-- **Join ∘ split** on the honest range: the recomposition of a node's split is the node. -/
theorem topRecomp_topSplit {n : Node} (hn : InTop n) : topRecomp (topSplit n) = some n := by
  have hw := topRecomp_wire (topStrip n) (topGate n) (topDigits n)
  rw [topStrip_lo, topStrip_hi, topSpliceOk_split hn, topJoin_split hn] at hw
  exact hw

/-- **Split ∘ join** in the binding lemma's form (`NodeCodec.split_recomp`): a recomposition from pieces below their
    radices splits back into the same pieces. -/
theorem topSplit_topRecomp (pc : TopPieces) (n : Node) (h : topRecomp pc = some n)
    (hok : TopPiecesOK TOP_GATE_R TOP_RAW_R TOP_SQ_RADIX htDigitRadix pc) : topSplit n = pc := by
  obtain ⟨hg, hr, hs, hlen, hd⟩ := hok
  have hg' : pc.gate < 2 ^ 16 := hg
  have hr' : pc.raw < 2 ^ 42 := hr
  have hs' : pc.sq + 1 ≤ 64 := hs
  have hlt : pc.raw + 2 ^ 42 * pc.sq < 2 ^ 48 := by
    calc pc.raw + 2 ^ 42 * pc.sq < 2 ^ 42 + 2 ^ 42 * pc.sq := by omega
      _ = 2 ^ 42 * (pc.sq + 1) := by ring
      _ ≤ 2 ^ 42 * 64 := Nat.mul_le_mul_left _ hs'
      _ = 2 ^ 48 := by norm_num
  set w : Node := BitVec.ofNat 129 (pc.raw + 2 ^ 42 * pc.sq) with hw_def
  have hwv : w.toNat = pc.raw + 2 ^ 42 * pc.sq := by
    rw [hw_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (by norm_num))]
  have hlo : w.toNat % 2 ^ 42 = pc.raw := by rw [hwv, lo_hi_mod _ hr']
  have hhi : w.toNat / 2 ^ 42 = pc.sq := by rw [hwv, lo_hi_div _ hr']
  have hwW : InTopWire w := by
    unfold InTopWire TOP_SQ_RADIX TOP_RAW_BITS
    rw [hwv]; exact lt_of_lt_of_eq hlt (by norm_num)
  have hd' : ∀ l < 4, pc.digits.getD l 0 < htDigitRadix l := fun l hl => hd l (by rw [hlen]; exact hl)
  have hlen4 : pc.digits.length = 4 := hlen.trans rfl
  have htr : topRecomp pc = topRecomp ⟨pc.gate, w.toNat % 2 ^ 42, pc.digits, w.toNat / 2 ^ 42⟩ := by
    simp only [hlo, hhi]
  rw [htr, topRecomp_wire] at h
  by_cases hok' : topSpliceOk w pc.digits = true
  · rw [if_pos hok'] at h
    have hn : topJoin w pc.gate pc.digits = n := Option.some.inj h
    subst hn
    unfold topSplit
    rw [topGate_topJoin hg' hok', topRaw_topJoin hg' hok', topDigits_topJoin hwW hg' hd' hok',
      nodeDigit_four_topJoin hwW hg' hd' hok', list4_getD_eta hlen4, hlo, hhi]
  · rw [if_neg hok'] at h
    cases h

/-- Injectivity of the recomposition on pieces in range. -/
theorem topRecomp_inj {pc pc' : TopPieces} {n : Node} (h : topRecomp pc = some n) (h' : topRecomp pc' = some n)
    (hok : TopPiecesOK TOP_GATE_R TOP_RAW_R TOP_SQ_RADIX htDigitRadix pc)
    (hok' : TopPiecesOK TOP_GATE_R TOP_RAW_R TOP_SQ_RADIX htDigitRadix pc') : pc = pc' := by
  rw [← topSplit_topRecomp pc n h hok, topSplit_topRecomp pc' n h' hok']

end ShrincsGolfCandidate.Carry1

#print axioms ShrincsGolfCandidate.Carry1.topJoin_split
#print axioms ShrincsGolfCandidate.Carry1.topSpliceOk_split
#print axioms ShrincsGolfCandidate.Carry1.topStrip_topJoin
#print axioms ShrincsGolfCandidate.Carry1.nodeDigit_topJoin
#print axioms ShrincsGolfCandidate.Carry1.topJoin_inj
#print axioms ShrincsGolfCandidate.Carry1.topSplit_topRecomp
#print axioms ShrincsGolfCandidate.Carry1.topRecomp_topSplit
