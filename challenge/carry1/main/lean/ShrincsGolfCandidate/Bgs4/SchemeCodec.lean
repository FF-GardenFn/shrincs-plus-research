import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.GateCarry
import ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec
import ShrincsGolfCandidate.Carry1.TopNode

/-!
# `S = 2,874 B` split FRAC + gate carry + layer carries: signature codec (carry1)

Derived from the accepted 2,881-byte leader's `Bgs4/SchemeCodec.lean` (organizer repository, Apache License 2.0).
Carry1 changes: full counters (radix `htMaxCtr l`), the top node `auth[3][8]` (Merkle slot `40`) on the wire as
`42` raw bits and the radix-`64` quotient digit `sq` (`Carry1/TopNode.lean`), one zero pad bit.

Canonical bit-exact layout (`22,992` bits = `8 · 2874`, little-endian bit order, NOT byte aligned):
- `[0, 1189)`: `SMALL`, mixed radix LSB-first (`183` digits): `ctr_ht0..3` (radices `htMaxCtr l`:
  `1208151, 1208151, 1136753, 1136753`), then `13` base-150 slot `hi` digits (`9` BGS leaf guards `s = 0..8`,
  `4` HT step-1 chains), then `165` base-69 `hi` digits (`45` BGS edges `s = 0..8, j = 0..4`, `80` HT other
  chains, `4` forest auth, `36` HT auth), then the base-`64` digit `sq` of Merkle slot `40`.
  The decoder rejects `SMALL ≥ ∏ radices` (`∏` has bit length exactly 1,189).
- `[1189, 2762)`: `13 × 121`-bit slot `lo`; `[2762, 2859)`: raw 97-bit `R`;
  `[2859, 18109)`: `125 × 122`-bit chain `lo`; `[18109, 22991)`: `41` Merkle `lo` (`121` bits each, except the
  top-node slot `40` = `auth[3][8]`, whose wire value `r + 2^42 · sq` has a `42`-bit `lo`; `merkleLoBits`);
  bit `22991`: the zero pad bit (the decoder rejects a `1`).

Every node `x` of a FRAC class splits losslessly as `x = lo + hi · 2^k` (`ofParts`; slot `k = 121, hi < 150`,
chain `k = 122, hi < 69`, Merkle `k = 121, hi < 69`, top-node wire value `k = 42, hi < 64`).
`Encodable` is the wire view (slot `40` is `InGC`: its value is `raw + 2^42 · sq`, never a free node),
`EncodableFull` the signer's full view; the signer strips (`topStripSig`), the verifier reads the wire pieces
(`decodeSigW`, `wireOf`) and rebuilds the node (`Carry1.topRecomp`), and `topFillSig` puts it back. Main results:
`decodeSig_encodeSig`, `encodeSig_of_decodeSig`, `decodeSig_inj`, `decodeSig_encodable`, `decodeSigW_inj`,
`decodeSigW_range`, `topSplit_gate`, `topRecomp_topStripSig`, `topFillSig_strip`, `htAuthOf_topFillSig_three`, plus
`step1Idx`, `reconstructWotsChains`.
-/

namespace ShrincsGolfCandidate.Bgs4.Scheme

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Security.WaveD
open ShrincsGolfCandidate.Carry1

/-! ### The parsed (wire-view) signature -/

structure ParsedSig where
  r : RVal
  ctrsHt : Fin D_LAYERS → Nat
  step1 : Fin STEP1_SLOTS → Node
  chains : Fin CHAIN_SLOTS → Node
  merkle : Fin MERKLE_SLOTS → Node
  deriving DecidableEq

theorem ParsedSig.ext' {p q : ParsedSig} (h1 : p.r = q.r) (h2 : p.ctrsHt = q.ctrsHt)
    (h3 : p.step1 = q.step1) (h4 : p.chains = q.chains) (h5 : p.merkle = q.merkle) : p = q := by
  cases p; cases q; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

/-- Wire-view range of the top-node slot `40` (`r + 2^42 · sq < 64 · 2^42`, `Carry1.InTopWire`). -/
def InGC (x : Node) : Prop := x.toNat < TOP_SQ_RADIX * 2 ^ MERKLE_GC_LO

theorem inGC_iff_inTopWire (x : Node) : InGC x ↔ InTopWire x := Iff.rfl

/-- Per-slot wire range for `p.merkle k`: `InGC` at the gate-carry slot `40`, `InMerkle` elsewhere. -/
def InMerkleSlot (k : Nat) (x : Node) : Prop := if k = GC_SLOT then InGC x else InMerkle x

/-- A `ParsedSig` is encodable (wire view) iff every counter is below its range and every wire slot is in range
    (the gate-carry slot `40` holds `auth[3][8] >> 16`). -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkleSlot k.val (p.merkle k))

/-- The signer's full view: as `Encodable`, with a full Merkle node at the gate-carry slot. -/
def EncodableFull (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkle (p.merkle k))

theorem inMerkle_of_inGC {x : Node} (h : InGC x) : InMerkle x := by
  unfold InGC TOP_SQ_RADIX MERKLE_GC_LO at h; unfold InMerkle MERKLE_RADIX
  exact lt_of_lt_of_le h (by norm_num)

theorem inMerkle_of_inMerkleSlot {k : Nat} {x : Node} (h : InMerkleSlot k x) : InMerkle x := by
  unfold InMerkleSlot at h; split_ifs at h
  · exact inMerkle_of_inGC h
  · exact h

theorem encodableFull_of_encodable {p : ParsedSig} (hp : Encodable p) : EncodableFull p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun k => inMerkle_of_inMerkleSlot (hp.2.2.2 k)⟩

/-! ### FRAC node parts -/

/-- `lo + hi · 2^k` as a 129-bit node. -/
def ofParts {k : Nat} (lo : BitVec k) (hi : Nat) : Node := BitVec.ofNat 129 (lo.toNat + hi * 2 ^ k)

/-- Slot (`150·2^121`), chain (`69·2^122`), Merkle (`69·2^121`) instances. -/
abbrev slotOfParts (lo : BitVec 121) (hi : Nat) : Node := ofParts lo hi
abbrev chainOfParts (lo : BitVec 122) (hi : Nat) : Node := ofParts lo hi
abbrev merkleOfParts (lo : BitVec 121) (hi : Nat) : Node := ofParts lo hi

theorem ofParts_toNat {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat = lo.toNat + hi * 2 ^ k := by
  unfold ofParts
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := lo.isLt
  have h2 : hi * 2 ^ k + 2 ^ k ≤ H * 2 ^ k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

theorem ofParts_lt {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat < H * 2 ^ k := by
  rw [ofParts_toNat hk lo h]
  have h1 := lo.isLt
  have h2 : hi * 2 ^ k + 2 ^ k ≤ H * 2 ^ k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

theorem ofParts_hi {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat / 2 ^ k = hi := by
  rw [ofParts_toNat hk lo h, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]

theorem ofParts_split {k : Nat} (x : Node) : ofParts (x.setWidth k) (x.toNat / 2 ^ k) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold ofParts
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_add_div', Nat.mod_eq_of_lt x.isLt]

private theorem testBit_lo_add (a b n j : Nat) (ha : a < 2 ^ n) (hj : j < n) :
    (a + b * 2 ^ n).testBit j = a.testBit j := by
  have h1 : (a + b * 2 ^ n) % 2 ^ n = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h2 := Nat.testBit_mod_two_pow (a + b * 2 ^ n) n j
  rw [h1] at h2
  rw [h2]; simp [hj]

theorem ofParts_getLsbD {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H)
    {j : Nat} (hj : j < k) : (ofParts lo hi).getLsbD j = lo.getLsbD j := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, ofParts_toNat hk lo h]
  exact testBit_lo_add _ _ _ _ lo.isLt hj

theorem slot_fits : 150 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num
theorem chain_fits : 69 * 2 ^ 122 ≤ 2 ^ 129 := by norm_num
theorem merkle_fits : 69 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num

theorem inStep1_slotOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 150) : InStep1 (slotOfParts lo hi) := by
  have := ofParts_lt slot_fits lo h
  unfold InStep1 STEP1_RADIX; exact this

theorem inChain_chainOfParts (lo : BitVec 122) {hi : Nat} (h : hi < 69) : InChain (chainOfParts lo hi) := by
  have := ofParts_lt chain_fits lo h
  unfold InChain CHAIN_RADIX; rw [show (138 : Nat) * 2 ^ 121 = 69 * 2 ^ 122 by norm_num]; exact this

theorem inMerkle_merkleOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 69) :
    InMerkle (merkleOfParts lo hi) := by
  have := ofParts_lt merkle_fits lo h
  unfold InMerkle MERKLE_RADIX; rw [show (138 : Nat) * 2 ^ 120 = 69 * 2 ^ 121 by norm_num]; exact this

theorem hi_lt_of_inStep1 {x : Node} (h : InStep1 x) : x.toNat / 2 ^ 121 < 150 := by
  unfold InStep1 STEP1_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem hi_lt_of_inChain {x : Node} (h : InChain x) : x.toNat / 2 ^ 122 < 69 := by
  unfold InChain CHAIN_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [show (69 : Nat) * 2 ^ 122 = 138 * 2 ^ 121 by norm_num]; exact h)

theorem hi_lt_of_inMerkle {x : Node} (h : InMerkle x) : x.toNat / 2 ^ 121 < 69 := by
  unfold InMerkle MERKLE_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [show (69 : Nat) * 2 ^ 121 = 138 * 2 ^ 120 by norm_num]; exact h)

/-! ### Merkle slot widths (top-node slot) -/

/-- Raw (`lo`) width of Merkle slot `k`: `42` at the top-node slot `40`, `121` elsewhere. -/
def merkleLoBits (k : Nat) : Nat := if k = GC_SLOT then 42 else 121

/-- `hi` radix of Merkle slot `k`: `64` (the quotient digit `sq`) at the top-node slot `40`, `69` elsewhere. -/
def merkleHiRadix (k : Nat) : Nat := if k = GC_SLOT then TOP_SQ_RADIX else WIRE_HI

theorem merkleLoBits_le (k : Nat) : merkleLoBits k ≤ 121 := by
  unfold merkleLoBits; split <;> omega

theorem merkleLoBits_gc : merkleLoBits GC_SLOT = 42 := by
  unfold merkleLoBits; rw [if_pos rfl]

theorem merkleLoBits_of_ne {k : Nat} (hk : k ≠ GC_SLOT) : merkleLoBits k = 121 := by
  unfold merkleLoBits; rw [if_neg hk]

theorem merkleHiRadix_gc : merkleHiRadix GC_SLOT = 64 := by
  unfold merkleHiRadix; rw [if_pos rfl]; rfl

theorem merkleHiRadix_of_ne {k : Nat} (hk : k ≠ GC_SLOT) : merkleHiRadix k = 69 := by
  unfold merkleHiRadix; rw [if_neg hk]; rfl

theorem merkleHiRadix_le (k : Nat) : merkleHiRadix k ≤ 69 := by
  unfold merkleHiRadix TOP_SQ_RADIX WIRE_HI; split <;> omega

/-- Slot `k` ends inside the `4,882`-bit Merkle region `[18109, 22991)`. -/
theorem merkleLoBits_end {k : Nat} (hk : k < MERKLE_SLOTS) : 121 * k + merkleLoBits k ≤ 4882 := by
  unfold merkleLoBits GC_SLOT; unfold MERKLE_SLOTS at hk; split_ifs <;> omega

theorem merkleLo_fits (k : Nat) : merkleHiRadix k * 2 ^ merkleLoBits k ≤ 2 ^ 129 :=
  le_trans (Nat.mul_le_mul (merkleHiRadix_le k) (Nat.pow_le_pow_right (by decide) (merkleLoBits_le k)))
    merkle_fits

theorem inMerkleSlot_ofParts {k : Nat} (lo : BitVec (merkleLoBits k)) {hi : Nat} (h : hi < merkleHiRadix k) :
    InMerkleSlot k (ofParts lo hi) := by
  have hlt := ofParts_lt (merkleLo_fits k) lo h
  unfold InMerkleSlot
  by_cases hk : k = GC_SLOT
  · rw [if_pos hk]; unfold InGC MERKLE_GC_LO
    have h' : merkleHiRadix k * 2 ^ merkleLoBits k = TOP_SQ_RADIX * 2 ^ 42 := by
      rw [hk, merkleLoBits_gc, merkleHiRadix_gc]; rfl
    exact lt_of_lt_of_eq hlt h'
  · rw [if_neg hk]; unfold InMerkle MERKLE_RADIX
    have h' : merkleHiRadix k * 2 ^ merkleLoBits k = 138 * 2 ^ 120 := by
      rw [merkleLoBits_of_ne hk, merkleHiRadix_of_ne hk]; norm_num
    exact lt_of_lt_of_eq hlt h'

theorem hi_lt_of_inMerkleSlot {k : Nat} {x : Node} (h : InMerkleSlot k x) :
    x.toNat / 2 ^ merkleLoBits k < merkleHiRadix k := by
  unfold InMerkleSlot at h; unfold merkleLoBits merkleHiRadix
  split_ifs at h ⊢
  · unfold InGC MERKLE_GC_LO at h; exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h
  · exact hi_lt_of_inMerkle h

/-- Slot-indexed form of `hi_lt_of_inMerkleSlot` (keeps `merkleLoBits j` syntactic in `j`). -/
theorem hi_lt_of_merkle {p : ParsedSig} (hp : ∀ k, InMerkleSlot k.val (p.merkle k)) (j : Nat)
    (hj : j < MERKLE_SLOTS) : (p.merkle ⟨j, hj⟩).toNat / 2 ^ merkleLoBits j < merkleHiRadix j :=
  hi_lt_of_inMerkleSlot (hp ⟨j, hj⟩)

/-! ### `SMALL` mixed-radix digits -/

/-- Radix of `SMALL` digit `i` (`183` digits: `4` full counters, `13` base-150 slot, `165` base-69, the base-64
    top-node quotient digit). -/
def smallRadixAt (i : Nat) : Nat :=
  if i < D_LAYERS then htWireRadix i else if i < 17 then STEP1_HI else if i < 182 then WIRE_HI else TOP_SQ_RADIX

def smallRadices : List Nat := List.ofFn fun i : Fin 183 => smallRadixAt i.val

/-- `SMALL` digit `i` of `p`: counters, `13` slot `hi`, `125` chain `hi`, `41` Merkle `hi` (the wire value of
    slot `k` divided by `2 ^ merkleLoBits k`; at the top-node slot this is the quotient digit `sq`). -/
def smallDigitAt (p : ParsedSig) (i : Nat) : Nat :=
  if h : i < D_LAYERS then p.ctrsHt ⟨i, h⟩
  else if h1 : i < 17 then (p.step1 ⟨i - 4, by unfold STEP1_SLOTS; unfold D_LAYERS at h; omega⟩).toNat / 2 ^ 121
  else if h2 : i < 142 then (p.chains ⟨i - 17, by unfold CHAIN_SLOTS; omega⟩).toNat / 2 ^ 122
  else if h3 : i < 183 then
    (p.merkle ⟨i - 142, by unfold MERKLE_SLOTS; omega⟩).toNat / 2 ^ merkleLoBits (i - 142)
  else 0

def smallDigits (p : ParsedSig) : List Nat := List.ofFn fun i : Fin 183 => smallDigitAt p i.val

def smallOf (p : ParsedSig) : Nat := FracCodec.encode smallRadices (smallDigits p)

private theorem getD_ofFn' {n : Nat} (f : Fin n → Nat) {i : Nat} (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem valid_iff_getD : ∀ (rs xs : List Nat), FracCodec.valid rs xs = true ↔
    xs.length = rs.length ∧ ∀ i < xs.length, xs.getD i 0 < rs.getD i 0
  | [], [] => by simp [FracCodec.valid]
  | [], _ :: _ => by simp [FracCodec.valid]
  | _ :: _, [] => by simp [FracCodec.valid]
  | r :: rs, x :: xs => by
    rw [FracCodec.valid_cons, valid_iff_getD rs xs]
    constructor
    · rintro ⟨hx, hl, hi⟩
      refine ⟨by simp [hl], fun i hi' => ?_⟩
      cases i with
      | zero => simpa using hx
      | succ i => simpa using hi i (by simpa using hi')
    · rintro ⟨hl, hi⟩
      refine ⟨by simpa using hi 0 (by simp), by simpa using hl, fun i hi' => ?_⟩
      simpa using hi (i + 1) (by simpa using hi')

theorem smallRadices_prod_lt : smallRadices.prod < 2 ^ 1189 := by decide +kernel

/-- Same multiset as `FracCodec.Inst2899.smallRadices 69 150` (the contract order). -/
theorem smallRadices_eq_inst : smallRadices = FracCodec.Inst2899.smallRadices 69 150 := by decide +kernel

theorem smallRadices_pos : ∀ r ∈ smallRadices, 0 < r := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [smallRadices, List.getElem_ofFn]
  unfold smallRadixAt; split_ifs
  · exact htWireRadix_pos _
  · decide
  · decide
  · decide

theorem valid_smallDigits {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid smallRadices (smallDigits p) = true := by
  rw [valid_iff_getD]
  refine ⟨by simp only [smallDigits, smallRadices, List.length_ofFn], fun i hi => ?_⟩
  have hi' : i < 183 := by simpa only [smallDigits, List.length_ofFn] using hi
  rw [smallDigits, smallRadices, getD_ofFn' _ hi', getD_ofFn' _ hi']
  dsimp only
  unfold smallDigitAt smallRadixAt
  obtain ⟨hc, hs, hch, hmk⟩ := hp
  by_cases h4 : i < D_LAYERS
  · rw [dif_pos h4, if_pos h4]; exact hc ⟨i, h4⟩
  · rw [dif_neg h4, if_neg h4]
    by_cases h17 : i < 17
    · rw [dif_pos h17, if_pos h17]; exact hi_lt_of_inStep1 (hs _)
    · rw [dif_neg h17, if_neg h17]
      by_cases h142 : i < 142
      · rw [dif_pos h142, if_pos (by omega)]; exact hi_lt_of_inChain (hch _)
      · rw [dif_neg h142, dif_pos hi']
        have hm := hi_lt_of_merkle hmk (i - 142) (by unfold MERKLE_SLOTS; omega)
        by_cases h182 : i < 182
        · rw [if_pos h182]; rwa [merkleHiRadix_of_ne (by unfold GC_SLOT; omega)] at hm
        · rw [if_neg h182]
          have hgc : merkleHiRadix (i - 142) = TOP_SQ_RADIX := by
            unfold merkleHiRadix; rw [if_pos (by unfold GC_SLOT; omega)]
          rwa [hgc] at hm

theorem smallOf_lt {p : ParsedSig} (hp : Encodable p) : smallOf p < 2 ^ 1189 :=
  lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRadices_prod_lt.le

/-! ### Bit layout, `encodeSig`, `decodeSig` -/

/-- Bit `i` of the canonical 2,874-byte signature (see the module header; bit `22991` is the zero pad bit). -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 1189 then (smallOf p).testBit i
  else if i < 2762 then
    let k := (i - 1189) / 121
    if hk : k < STEP1_SLOTS then (p.step1 ⟨k, hk⟩).getLsbD ((i - 1189) % 121) else false
  else if i < 2859 then p.r.getLsbD (i - 2762)
  else if i < 18109 then
    let k := (i - 2859) / 122
    if hk : k < CHAIN_SLOTS then (p.chains ⟨k, hk⟩).getLsbD ((i - 2859) % 122) else false
  else if i < 22991 then
    let k := (i - 18109) / 121
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).getLsbD ((i - 18109) % 121) else false
  else false

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

/-- Decode a 2,874-byte signature; rejects a `1` in the pad bit `22991` and `SMALL ≥ ∏ radices`. Merkle slot `k`
    is `ofParts (sig[18109 + 121 k ..][merkleLoBits k bits]) hi_k`: `42` raw bits at the top-node slot `40`. -/
def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  if sig.getLsbD 22991 then none
  else match FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1189).toNat with
  | none => none
  | some ds => some {
      r := sig.extractLsb' 2762 97
      ctrsHt := fun l => ds.getD l.val 0
      step1 := fun k => slotOfParts (sig.extractLsb' (1189 + 121 * k.val) 121) (ds.getD (4 + k.val) 0)
      chains := fun k => chainOfParts (sig.extractLsb' (2859 + 122 * k.val) 122) (ds.getD (17 + k.val) 0)
      merkle := fun k =>
        ofParts (sig.extractLsb' (18109 + 121 * k.val) (merkleLoBits k.val)) (ds.getD (142 + k.val) 0) }

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i :=
  getLsbD_bitVecOfFn (8 * S_BYTES) (sigBit p) i hi

/-- The pad bit of an encoding is `0`. -/
theorem encodeSig_pad (p : ParsedSig) : (encodeSig p).getLsbD 22991 = false := by
  rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
  simp [sigBit]

private theorem extract_small {p : ParsedSig} (hp : Encodable p) :
    ((encodeSig p).extractLsb' 0 1189).toNat = smallOf p := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hj : j < 1189
  · rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (smallOf_lt hp)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem getD_smallDigits {p : ParsedSig} {i : Nat} (hi : i < 183) :
    (smallDigits p).getD i 0 = smallDigitAt p i := by
  rw [smallDigits, getD_ofFn' _ hi]

theorem decodeSig_encodeSig (p : ParsedSig) (hp : Encodable p) :
    decodeSig (encodeSig p) = some p := by
  unfold decodeSig
  simp only [encodeSig_pad, Bool.false_eq_true, ↓reduceIte]
  rw [extract_small hp, smallOf, FracCodec.decodeChecked_encode (valid_smallDigits hp)]
  dsimp only
  congr 1
  apply ParsedSig.ext'
  · -- `R`
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit, show ¬ (2762 + j < 1189) by omega, show ¬ (2762 + j < 2762) by omega,
      show 2762 + j < 2859 by omega]
  · -- counters
    funext l
    show (smallDigits p).getD l.val 0 = p.ctrsHt l
    rw [getD_smallDigits (by have := l.isLt; unfold D_LAYERS at this; omega)]
    simp [smallDigitAt, l.isLt]
  · -- step-1 slots
    funext k
    have hk := k.isLt
    unfold STEP1_SLOTS at hk
    show slotOfParts _ _ = p.step1 k
    have he : (encodeSig p).extractLsb' (1189 + 121 * k.val) 121 = (p.step1 k).setWidth 121 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (1189 + 121 * k.val + j - 1189) / 121 = k.val := by omega
      have hmod : (1189 + 121 * k.val + j - 1189) % 121 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, D_LAYERS, show ¬ (4 + k.val < 4) by omega, show 4 + k.val < 17 by omega,
      ↓reduceDIte, show 4 + k.val - 4 = k.val by omega]
    exact ofParts_split _
  · -- chain slots
    funext k
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    show chainOfParts _ _ = p.chains k
    have he : (encodeSig p).extractLsb' (2859 + 122 * k.val) 122 = (p.chains k).setWidth 122 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (2859 + 122 * k.val + j - 2859) / 122 = k.val := by omega
      have hmod : (2859 + 122 * k.val + j - 2859) % 122 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, D_LAYERS, show ¬ (17 + k.val < 4) by omega, show ¬ (17 + k.val < 17) by omega,
      show 17 + k.val < 142 by omega, ↓reduceDIte, show 17 + k.val - 17 = k.val by omega]
    exact ofParts_split _
  · -- Merkle slots (`merkleLoBits k` raw bits each)
    funext k
    have hk := k.isLt
    have hend := merkleLoBits_end hk
    have hlo := merkleLoBits_le k.val
    unfold MERKLE_SLOTS at hk
    show ofParts _ _ = p.merkle k
    have he : (encodeSig p).extractLsb' (18109 + 121 * k.val) (merkleLoBits k.val) =
        (p.merkle k).setWidth (merkleLoBits k.val) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (18109 + 121 * k.val + j - 18109) / 121 = k.val := by omega
      have hmod : (18109 + 121 * k.val + j - 18109) % 121 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, D_LAYERS, show ¬ (142 + k.val < 4) by omega, show ¬ (142 + k.val < 17) by omega,
      show ¬ (142 + k.val < 142) by omega, show 142 + k.val < 183 by omega, ↓reduceDIte,
      show 142 + k.val - 142 = k.val by omega]
    exact ofParts_split _

private theorem list_ext_getD {l1 l2 : List Nat} (hl : l1.length = l2.length)
    (h : ∀ i < l1.length, l1.getD i 0 = l2.getD i 0) : l1 = l2 := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

private theorem smallRadices_getD {i : Nat} (hi : i < 183) : smallRadices.getD i 0 = smallRadixAt i := by
  rw [smallRadices, getD_ofFn' _ hi]

/-- A decoded signature has a zero pad bit. -/
theorem decodeSig_pad {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.getLsbD 22991 = false := by
  unfold decodeSig at h
  cases hpad : sig.getLsbD 22991 with
  | true => rw [hpad] at h; simp at h
  | false => rfl

/-- Field characterization of a successful decode. -/
theorem decodeSig_fields {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1189).toNat = some ds ∧
      p.r = sig.extractLsb' 2762 97 ∧
      (∀ l, p.ctrsHt l = ds.getD l.val 0) ∧
      (∀ k, p.step1 k = slotOfParts (sig.extractLsb' (1189 + 121 * k.val) 121) (ds.getD (4 + k.val) 0)) ∧
      (∀ k, p.chains k = chainOfParts (sig.extractLsb' (2859 + 122 * k.val) 122) (ds.getD (17 + k.val) 0)) ∧
      (∀ k, p.merkle k =
        ofParts (sig.extractLsb' (18109 + 121 * k.val) (merkleLoBits k.val)) (ds.getD (142 + k.val) 0)) := by
  have hpad := decodeSig_pad h
  unfold decodeSig at h
  rw [hpad] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  generalize hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1189).toNat = dso at h
  cases dso with
  | none => simp at h
  | some ds =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨ds, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The decoded top-node slot: `42` raw bits at `22949 = 18109 + 121 · 40`, the quotient digit `sq` is `SMALL`
    digit `182`. -/
theorem decodeSig_merkle_gc {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1189).toNat = some ds ∧
      p.merkle ⟨GC_SLOT, by decide⟩ = ofParts (sig.extractLsb' (18109 + 121 * 40) 42) (ds.getD 182 0) := by
  obtain ⟨ds, hds, _, _, _, _, hmk⟩ := decodeSig_fields h
  exact ⟨ds, hds, hmk ⟨GC_SLOT, by decide⟩⟩

private theorem smallRadixAt_merkle {k : Nat} (hk : k < 41) : smallRadixAt (142 + k) = merkleHiRadix k := by
  unfold smallRadixAt merkleHiRadix D_LAYERS GC_SLOT
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h : k = 40
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]

private theorem decoded_digits_lt {sig : Bytes S_BYTES} {ds : List Nat}
    (hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1189).toNat = some ds) :
    FracCodec.encode smallRadices ds = (sig.extractLsb' 0 1189).toNat ∧ ds.length = 183 ∧
      (∀ i < 183, ds.getD i 0 < smallRadixAt i) ∧ (∀ i, 4 ≤ i → i < 17 → ds.getD i 0 < 150) ∧
      (∀ i, 17 ≤ i → i < 142 → ds.getD i 0 < 69) ∧
      (∀ k, k < 41 → ds.getD (142 + k) 0 < merkleHiRadix k) := by
  obtain ⟨henc, hval⟩ := FracCodec.encode_of_decodeChecked hds
  obtain ⟨hlen, hlt⟩ := (valid_iff_getD _ _).mp hval
  have hlen183 : ds.length = 183 := by rw [hlen]; simp only [smallRadices, List.length_ofFn]
  have hdlt : ∀ i < 183, ds.getD i 0 < smallRadixAt i := by
    intro i hi; rw [← smallRadices_getD hi]; exact hlt i (by omega)
  refine ⟨henc, hlen183, hdlt, fun i h4 hi => ?_, fun i h4 hi => ?_, fun k hk => ?_⟩
  · have := hdlt i (by omega)
    unfold smallRadixAt D_LAYERS STEP1_HI at this
    rw [if_neg (by omega), if_pos hi] at this; exact this
  · have := hdlt i (by omega)
    unfold smallRadixAt D_LAYERS WIRE_HI at this
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at this; exact this
  · have := hdlt (142 + k) (by omega)
    rwa [smallRadixAt_merkle hk] at this

/-- Decoded signatures are canonical: re-encoding a decoded `ParsedSig` gives back the input bytes. -/
theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : encodeSig p = sig := by
  have hpad := decodeSig_pad h
  obtain ⟨ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨henc, hlen183, _, hslo, hhi, hmhi⟩ := decoded_digits_lt hds
  have hdig : smallDigits p = ds := by
    apply list_ext_getD (by simp only [smallDigits, List.length_ofFn, hlen183])
    intro i hi
    have hi' : i < 183 := by simpa only [smallDigits, List.length_ofFn] using hi
    rw [getD_smallDigits hi']
    unfold smallDigitAt
    by_cases h4 : i < D_LAYERS
    · rw [dif_pos h4, hc]
    · rw [dif_neg h4]
      unfold D_LAYERS at h4
      by_cases h17 : i < 17
      · rw [dif_pos h17, hs1]
        dsimp only
        rw [show 4 + (i - 4) = i by omega]
        exact ofParts_hi slot_fits _ (hslo i (by omega) h17)
      · rw [dif_neg h17]
        by_cases h142 : i < 142
        · rw [dif_pos h142, hch]
          dsimp only
          rw [show 17 + (i - 17) = i by omega]
          exact ofParts_hi chain_fits _ (hhi i (by omega) h142)
        · rw [dif_neg h142, dif_pos hi', hmk]
          dsimp only
          have hm := hmhi (i - 142) (by omega)
          rw [show 142 + (i - 142) = i by omega] at hm ⊢
          exact ofParts_hi (merkleLo_fits _) _ hm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold S_BYTES at hi
  unfold sigBit
  by_cases h1 : i < 1189
  · rw [if_pos h1, smallOf, hdig, henc, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp [h1]
  · rw [if_neg h1]
    by_cases h2 : i < 2762
    · rw [if_pos h2]
      have hk : (i - 1189) / 121 < STEP1_SLOTS := by unfold STEP1_SLOTS; omega
      simp only [dif_pos hk, hs1]
      rw [ofParts_getLsbD slot_fits _ (hslo _ (by omega) (by unfold STEP1_SLOTS at hk; omega))
        (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
      simp only [show (i - 1189) % 121 < 121 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
      exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
    · rw [if_neg h2]
      by_cases h3 : i < 2859
      · rw [if_pos h3, hr, BitVec.getLsbD_extractLsb']
        simp only [show i - 2762 < 97 by omega, decide_true, Bool.true_and]
        exact congrArg sig.getLsbD (by omega)
      · rw [if_neg h3]
        by_cases h4 : i < 18109
        · rw [if_pos h4]
          have hk : (i - 2859) / 122 < CHAIN_SLOTS := by unfold CHAIN_SLOTS; omega
          simp only [dif_pos hk, hch]
          rw [ofParts_getLsbD chain_fits _ (hhi _ (by omega) (by unfold CHAIN_SLOTS at hk; omega))
            (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
          simp only [show (i - 2859) % 122 < 122 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
          exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
        · rw [if_neg h4]
          by_cases h5 : i < 22991
          · rw [if_pos h5]
            have hk : (i - 18109) / 121 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
            have hjlt : (i - 18109) % 121 < merkleLoBits ((i - 18109) / 121) := by
              unfold merkleLoBits GC_SLOT; split_ifs <;> omega
            simp only [dif_pos hk, hmk]
            rw [ofParts_getLsbD (merkleLo_fits _) _ (hmhi _ (by unfold MERKLE_SLOTS at hk; omega))
              hjlt, BitVec.getLsbD_extractLsb']
            simp only [hjlt, decide_true, Bool.true_and]
            exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
          · rw [if_neg h5]
            have hi5 : i = 22991 := by omega
            rw [hi5, hpad]

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

theorem decodeSig_encodable {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : Encodable p := by
  obtain ⟨ds, hds, _, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨_, _, hdlt, hslo, hhi, hmhi⟩ := decoded_digits_lt hds
  refine ⟨fun l => ?_,
    fun k => (hs1 k) ▸ inStep1_slotOfParts _ (hslo _ (by omega) (by have := k.isLt; unfold STEP1_SLOTS at this; omega)),
    fun k => (hch k) ▸ inChain_chainOfParts _ (hhi _ (by omega) (by have := k.isLt; unfold CHAIN_SLOTS at this; omega)),
    fun k => (hmk k) ▸ inMerkleSlot_ofParts _ (hmhi _ (by have := k.isLt; unfold MERKLE_SLOTS at this; omega))⟩
  have hl := l.isLt
  unfold D_LAYERS at hl
  have := hdlt l.val (by omega)
  unfold smallRadixAt at this
  rw [if_pos (by unfold D_LAYERS; omega), ← hc] at this
  exact this

/-! ### Top node: the signer's strip, the wire pieces, the verifier's view (slot `40` = `auth[3][8]`)

The wire view of slot `40` is `r + 2^42 · sq` (`42` raw bits, the radix-`64` quotient digit), never a free node: the
verifier reads only its two pieces (`wireOf`), rebuilds the node from the gate bits, the pieces and the four decoded
digits (`Carry1.topRecomp`) and climbs `topSpliceAuth`: the first `GC_LEVEL = 8` wire nodes of layer `3`, then the
rebuilt node. -/

/-- The `16` low bits of a node (the signer's gate target). -/
def gcLow (x : Node) : Nat := x.toNat % 2 ^ GC_BITS

theorem gcLow_lt (x : Node) : gcLow x < 2 ^ 16 := Nat.mod_lt _ (by decide)

theorem gcLow_eq_topGate (x : Node) : gcLow x = topGate x := rfl

/-- The split's gate field is the node's low `16` bits (the leader's `gcLow`). -/
theorem topSplit_gate (n : Node) : (topSplit n).gate = gcLow n := rfl

theorem inTop_iff_inMerkle (x : Node) : InTop x ↔ InMerkle x := by
  unfold InTop InMerkle MERKLE_RADIX
  rw [show (138 : Nat) * 2 ^ 120 = 69 * 2 ^ 121 by norm_num]

theorem inGC_topStrip (x : Node) : InGC (topStrip x) := inTopWire_topStrip x

/-- Strip the top-node slot of the signer's full view to its wire value `r + 2^42 · sq` (`Carry1.topStrip`). -/
def topStripSig (p : ParsedSig) : ParsedSig :=
  { p with merkle := fun k => if k.val = GC_SLOT then topStrip (p.merkle k) else p.merkle k }

/-- A view with the node `n` at slot `40` (the verifier's rebuilt node, or the signer's full view). -/
def topFillSig (p : ParsedSig) (n : Node) : ParsedSig :=
  { p with merkle := fun k => if k.val = GC_SLOT then n else p.merkle k }

/-- A view with slot `40` zeroed (the binding lemma's `dropTop`, the same body). -/
def topDropSig (p : ParsedSig) : ParsedSig :=
  { p with merkle := fun k => if k.val = GC_SLOT then 0 else p.merkle k }

/-- The layer-`3` auth path the verifier climbs: the first `GC_LEVEL = 8` wire nodes, then the rebuilt node
    (the binding lemma's `spliceTop`, the same body; the splice point is explicit). -/
def topSpliceAuth (auth : List Node) (node : Node) : List Node := auth.take GC_LEVEL ++ [node]

/-- The signer's gate target: the low `16` bits of its slot-`40` node. -/
def gcTargetOf (p : ParsedSig) : Nat := gcLow (p.merkle ⟨GC_SLOT, by decide⟩)

/-- The signer's layer targets: the four layer digits of its slot-`40` node (layer order `0..3`). -/
def topDigitsOf (p : ParsedSig) : List Nat := topDigits (p.merkle ⟨GC_SLOT, by decide⟩)

theorem inGC_of_encodable {p : ParsedSig} (hp : Encodable p) : InGC (p.merkle ⟨GC_SLOT, by decide⟩) := by
  have := hp.2.2.2 ⟨GC_SLOT, by decide⟩
  unfold InMerkleSlot at this
  simpa using this

/-! #### The wire signature and its injectivity -/

/-- What the verifier reads off the wire (the binding lemma's `WireSig`, field for field): the parsed signature, the
    top slot's `42` raw bits and its quotient digit `sq`. -/
structure WireSigC where
  p : ParsedSig
  raw : Nat
  sq : Nat

/-- The wire pieces of a parsed signature: slot `40` holds `raw + 2^42 · sq`. -/
def wireOf (p : ParsedSig) : WireSigC :=
  ⟨p, (p.merkle ⟨GC_SLOT, by decide⟩).toNat % 2 ^ 42, (p.merkle ⟨GC_SLOT, by decide⟩).toNat / 2 ^ 42⟩

/-- The signature decoder producing a wire signature. -/
def decodeSigW (sig : Bytes S_BYTES) : Option WireSigC :=
  match decodeSig sig with
  | none => none
  | some p => some (wireOf p)

/-- The carried inputs of the verifier: the gate bits read from the message digest answer (`gateC16`, as the
    leader's verifier), the raw bits and quotient digit from the wire (the binding lemma's `carryOf`). -/
def carryOfW (hAns : BitVec 256) (ws : WireSigC) : TopCarry := ⟨gateC16 hAns, ws.raw, ws.sq⟩

theorem decodeSigW_eq_some {sig : Bytes S_BYTES} {ws : WireSigC} (h : decodeSigW sig = some ws) :
    ∃ p, decodeSig sig = some p ∧ ws = wireOf p := by
  unfold decodeSigW at h
  cases hd : decodeSig sig with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.some.injEq] at h
    exact ⟨p, rfl, h.symm⟩

theorem decodeSigW_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    decodeSigW sig = some (wireOf p) := by
  simp only [decodeSigW, h]

theorem decodeSigW_eq_none {sig : Bytes S_BYTES} (h : decodeSig sig = none) : decodeSigW sig = none := by
  simp only [decodeSigW, h]

/-- The wire pieces are in range (`raw < 2^42`, `sq < 64`). -/
theorem decodeSigW_range {sig : Bytes S_BYTES} {ws : WireSigC} (h : decodeSigW sig = some ws) :
    ws.raw < TOP_RAW_R ∧ ws.sq < TOP_SQ_RADIX := by
  obtain ⟨p, hd, rfl⟩ := decodeSigW_eq_some h
  have hw := inGC_of_encodable (decodeSig_encodable hd)
  unfold InGC MERKLE_GC_LO at hw
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hw

/-- Slot `40` of a parsed signature is its two wire pieces. -/
theorem merkle_gc_of_wire (p : ParsedSig) :
    (p.merkle ⟨GC_SLOT, by decide⟩).toNat = (wireOf p).raw + 2 ^ 42 * (wireOf p).sq := by
  unfold wireOf
  exact (Nat.mod_add_div _ _).symm

theorem topDropSig_eq_iff {p q : ParsedSig} :
    topDropSig p = topDropSig q ↔ p.r = q.r ∧ p.ctrsHt = q.ctrsHt ∧ p.step1 = q.step1 ∧ p.chains = q.chains ∧
      ∀ k : Fin MERKLE_SLOTS, k.val ≠ GC_SLOT → p.merkle k = q.merkle k := by
  constructor
  · intro h
    have hr := congrArg ParsedSig.r h
    have hc := congrArg ParsedSig.ctrsHt h
    have hs := congrArg ParsedSig.step1 h
    have hch := congrArg ParsedSig.chains h
    have hm := congrArg ParsedSig.merkle h
    refine ⟨hr, hc, hs, hch, fun k hk => ?_⟩
    have := congrFun hm k
    simpa [topDropSig, hk] using this
  · rintro ⟨hr, hc, hs, hch, hm⟩
    refine ParsedSig.ext' hr hc hs hch ?_
    funext k
    simp only [topDropSig]
    by_cases hk : k.val = GC_SLOT
    · rw [if_pos hk, if_pos hk]
    · rw [if_neg hk, if_neg hk]; exact hm k hk

/-- **Injectivity of the wire decode** (the binding lemma's `WireInjective`): two signatures whose wire signatures
    agree outside slot `40`, on the raw bits and on the quotient digit are the same bytes. -/
theorem decodeSigW_inj {sig1 sig2 : Bytes S_BYTES} {ws1 ws2 : WireSigC}
    (h1 : decodeSigW sig1 = some ws1) (h2 : decodeSigW sig2 = some ws2)
    (hp : topDropSig ws1.p = topDropSig ws2.p) (hraw : ws1.raw = ws2.raw) (hsq : ws1.sq = ws2.sq) :
    sig1 = sig2 := by
  obtain ⟨p1, hd1, rfl⟩ := decodeSigW_eq_some h1
  obtain ⟨p2, hd2, rfl⟩ := decodeSigW_eq_some h2
  obtain ⟨hr, hc, hs, hch, hm⟩ := topDropSig_eq_iff.mp hp
  have h40 : p1.merkle ⟨GC_SLOT, by decide⟩ = p2.merkle ⟨GC_SLOT, by decide⟩ := by
    apply BitVec.eq_of_toNat_eq
    rw [merkle_gc_of_wire p1, merkle_gc_of_wire p2]
    exact congrArg₂ (fun a b => a + 2 ^ 42 * b) hraw hsq
  have hpe : p1 = p2 := by
    refine ParsedSig.ext' hr hc hs hch ?_
    funext k
    by_cases hk : k.val = GC_SLOT
    · have hk' : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hk
      subst hk'; exact h40
    · exact hm k hk
  subst hpe
  exact decodeSig_inj hd1 hd2

/-! #### The four codec obligations of the localization file (`Carry1/BindLocalize.lean`), in its form

`localize_forgeryK` takes `hgate : ∀ n, (cc.split n).gate = gcLow n` (here `topSplit_gate`),
`hgateR : 2 ^ 16 ≤ cc.gateR` (`topGateR_ge`), `hwire : ∀ sig ws, decodeW sig = some ws → ws.raw < cc.rawR ∧
ws.sq < cc.sqR` (`decodeSigW_wire`) and `sig_eq_signer_K` takes `WireInjective decodeW` (`wireInjective_decodeSigW`,
with `WireInjectiveC` the same body over `WireSigC` and `topDropSig`); `hctrMax : ∀ l, ctrMax l ≤ 2 ^ 24` is
`htMaxCtr_le_24`. -/

theorem topGateR_ge : 2 ^ 16 ≤ TOP_GATE_R := le_refl _

theorem decodeSigW_wire : ∀ (sig : Bytes S_BYTES) (ws : WireSigC), decodeSigW sig = some ws →
    ws.raw < TOP_RAW_R ∧ ws.sq < TOP_SQ_RADIX :=
  fun _ _ h => decodeSigW_range h

/-- The localization file's `WireInjective`, the same body over `WireSigC` and `topDropSig` (= `dropTop`). -/
def WireInjectiveC (decodeW : Bytes S_BYTES → Option WireSigC) : Prop :=
  ∀ (sig1 sig2 : Bytes S_BYTES) (ws1 ws2 : WireSigC), decodeW sig1 = some ws1 → decodeW sig2 = some ws2 →
    topDropSig ws1.p = topDropSig ws2.p → ws1.raw = ws2.raw → ws1.sq = ws2.sq → sig1 = sig2

theorem wireInjective_decodeSigW : WireInjectiveC decodeSigW :=
  fun _ _ _ _ h1 h2 hp hr hs => decodeSigW_inj h1 h2 hp hr hs

theorem htMaxCtr_le_24 : ∀ l, htMaxCtr l ≤ 2 ^ 24 :=
  fun l => le_trans (htMaxCtr_le l) (by norm_num)

/-! #### The signer's strip and the verifier's fill -/

@[simp] theorem topStripSig_r (p : ParsedSig) : (topStripSig p).r = p.r := rfl
@[simp] theorem topStripSig_ctrsHt (p : ParsedSig) : (topStripSig p).ctrsHt = p.ctrsHt := rfl
@[simp] theorem topStripSig_step1 (p : ParsedSig) : (topStripSig p).step1 = p.step1 := rfl
@[simp] theorem topStripSig_chains (p : ParsedSig) : (topStripSig p).chains = p.chains := rfl

theorem topStripSig_merkle_gc (p : ParsedSig) :
    (topStripSig p).merkle ⟨GC_SLOT, by decide⟩ = topStrip (p.merkle ⟨GC_SLOT, by decide⟩) := by
  simp [topStripSig]

theorem topStripSig_merkle_ne (p : ParsedSig) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (topStripSig p).merkle k = p.merkle k := by
  simp [topStripSig, hk]

@[simp] theorem topFillSig_r (p : ParsedSig) (n : Node) : (topFillSig p n).r = p.r := rfl
@[simp] theorem topFillSig_ctrsHt (p : ParsedSig) (n : Node) : (topFillSig p n).ctrsHt = p.ctrsHt := rfl
@[simp] theorem topFillSig_step1 (p : ParsedSig) (n : Node) : (topFillSig p n).step1 = p.step1 := rfl
@[simp] theorem topFillSig_chains (p : ParsedSig) (n : Node) : (topFillSig p n).chains = p.chains := rfl

theorem topFillSig_merkle_gc (p : ParsedSig) (n : Node) :
    (topFillSig p n).merkle ⟨GC_SLOT, by decide⟩ = n := by
  simp [topFillSig]

theorem topFillSig_merkle_ne (p : ParsedSig) (n : Node) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (topFillSig p n).merkle k = p.merkle k := by
  simp [topFillSig, hk]

/-- Filling the stripped view with the signer's node gives the signer's full view back. -/
theorem topFillSig_strip (p : ParsedSig) : topFillSig (topStripSig p) (p.merkle ⟨GC_SLOT, by decide⟩) = p := by
  refine ParsedSig.ext' rfl rfl rfl rfl ?_
  funext k
  by_cases hk : k.val = GC_SLOT
  · have hk' : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hk
    subst hk'
    exact topFillSig_merkle_gc _ _
  · rw [topFillSig_merkle_ne _ _ hk, topStripSig_merkle_ne _ hk]

theorem topDropSig_topStripSig (p : ParsedSig) : topDropSig (topStripSig p) = topDropSig p :=
  topDropSig_eq_iff.mpr ⟨rfl, rfl, rfl, rfl, fun _ hk => topStripSig_merkle_ne p hk⟩

theorem topDropSig_topFillSig (p : ParsedSig) (n : Node) : topDropSig (topFillSig p n) = topDropSig p :=
  topDropSig_eq_iff.mpr ⟨rfl, rfl, rfl, rfl, fun _ hk => topFillSig_merkle_ne p n hk⟩

theorem encodable_topStripSig {p : ParsedSig} (hp : EncodableFull p) : Encodable (topStripSig p) := by
  obtain ⟨hc, hs, hch, hm⟩ := hp
  refine ⟨hc, hs, hch, fun k => ?_⟩
  have hmk := hm k
  simp only [topStripSig]
  unfold InMerkleSlot
  by_cases hk : k.val = GC_SLOT
  · simp only [hk, ↓reduceIte]; exact inGC_topStrip _
  · simp only [hk, ↓reduceIte]; exact hmk

/-- The filled view of an encodable wire view with an in-range node is a full signer view. -/
theorem encodableFull_topFillSig {p : ParsedSig} {n : Node} (hp : Encodable p) (hn : InMerkle n) :
    EncodableFull (topFillSig p n) := by
  obtain ⟨hctr, hs1, hch, hmk⟩ := hp
  refine ⟨hctr, hs1, hch, fun k => ?_⟩
  have hmkk := hmk k
  unfold InMerkleSlot at hmkk
  simp only [topFillSig]
  by_cases hk : k.val = GC_SLOT
  · rw [if_pos hk]; exact hn
  · rw [if_neg hk] at hmkk ⊢; exact hmkk

/-- The wire pieces of the signer's stripped view are the split's raw bits and quotient digit. -/
theorem wireOf_topStripSig (p : ParsedSig) :
    (wireOf (topStripSig p)).raw = (topSplit (p.merkle ⟨GC_SLOT, by decide⟩)).raw ∧
      (wireOf (topStripSig p)).sq = (topSplit (p.merkle ⟨GC_SLOT, by decide⟩)).sq := by
  unfold wireOf
  rw [topStripSig_merkle_gc, topStrip_lo, topStrip_hi]
  exact ⟨rfl, rfl⟩

/-- The verifier's pieces on the signer's stripped view, with the signer's gate target and layer targets, are the
    split of the signer's node. -/
theorem pieces_topStripSig (p : ParsedSig) :
    (⟨gcTargetOf p, (wireOf (topStripSig p)).raw, topDigitsOf p, (wireOf (topStripSig p)).sq⟩ : TopPieces) =
      topSplit (p.merkle ⟨GC_SLOT, by decide⟩) := by
  obtain ⟨h1, h2⟩ := wireOf_topStripSig p
  calc (⟨gcTargetOf p, (wireOf (topStripSig p)).raw, topDigitsOf p, (wireOf (topStripSig p)).sq⟩ : TopPieces)
      = ⟨gcTargetOf p, (topSplit (p.merkle ⟨GC_SLOT, by decide⟩)).raw, topDigitsOf p,
          (topSplit (p.merkle ⟨GC_SLOT, by decide⟩)).sq⟩ := by rw [h1, h2]
    _ = topSplit (p.merkle ⟨GC_SLOT, by decide⟩) := rfl

/-- Join ∘ split at the signature level: the honest pieces recompose to the signer's node. -/
theorem topRecomp_topStripSig {p : ParsedSig} (hp : InMerkle (p.merkle ⟨GC_SLOT, by decide⟩)) :
    topRecomp ⟨gcTargetOf p, (wireOf (topStripSig p)).raw, topDigitsOf p, (wireOf (topStripSig p)).sq⟩ =
      some (p.merkle ⟨GC_SLOT, by decide⟩) := by
  rw [pieces_topStripSig]; exact topRecomp_topSplit ((inTop_iff_inMerkle _).mpr hp)

/-! ### Logical views: BGS `58`-node array and per-layer HT pieces -/

/-- Logical BGS node array: layers `s = 8..0`, each `[edge_0, …, edge_4, leafGuard]`, then the
    `4` forest auth nodes. Edge `j` of layer `s` is chain slot `5s + j`; the leaf guard is step-1 slot `s`. -/
def bgsNodesOf (p : ParsedSig) : Fin TOTAL_NODES → Node := fun k =>
  if h1 : k.val < 54 then
    if h2 : k.val % 6 < 5 then p.chains ⟨5 * (8 - k.val / 6) + k.val % 6, by unfold CHAIN_SLOTS; omega⟩
    else p.step1 ⟨8 - k.val / 6, by unfold STEP1_SLOTS; omega⟩
  else if h3 : k.val < 58 then p.merkle ⟨k.val - 54, by unfold MERKLE_SLOTS; omega⟩
  else 0

/-- HT layer `l` step-1 node (step-1 slot `9 + l`). -/
def htStep1Of (p : ParsedSig) (l : Nat) : Node :=
  if h : 9 + l < STEP1_SLOTS then p.step1 ⟨9 + l, h⟩ else 0

/-- HT layer `l` non-step-1 chains (`htL l - 1` chain slots from `htOthBase l`). -/
def htOthersOf (p : ParsedSig) (l : Nat) : List Node :=
  (List.range (htL l - 1)).map fun i =>
    if h : htOthBase l + i < CHAIN_SLOTS then p.chains ⟨htOthBase l + i, h⟩ else 0

/-- HT layer `l` auth path (`htHeight l` Merkle slots from `htAuthBase l`). -/
def htAuthOf (p : ParsedSig) (l : Nat) : List Node :=
  (List.range (htHeight l)).map fun i =>
    if h : htAuthBase l + i < MERKLE_SLOTS then p.merkle ⟨htAuthBase l + i, h⟩ else 0

/-- Assemble the wire view from the signer's lists: `fts` (`58` logical BGS nodes), `s1s` (`4` HT step-1
    nodes), `oths` (`80` HT other chains), `auths` (`37` HT auth nodes), `ctrs` (`4` HT counters). -/
def mkParsedSig (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) : ParsedSig where
  r := r
  ctrsHt := fun l => ctrs.getD l.val 0 % htWireRadix l.val
  step1 := fun k => if k.val < 9 then fts.getD (bgsLayerSigBase k.val + 5) 0 else s1s.getD (k.val - 9) 0
  chains := fun k =>
    if k.val < 45 then fts.getD (bgsLayerSigBase (k.val / 5) + k.val % 5) 0 else oths.getD (k.val - 45) 0
  merkle := fun k => if k.val < 4 then fts.getD (54 + k.val) 0 else auths.getD (k.val - 4) 0

theorem bgsNodesOf_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat)
    (k : Fin TOTAL_NODES) (hk : k.val < 58) :
    bgsNodesOf (mkParsedSig r fts s1s oths auths ctrs) k = fts.getD k.val 0 := by
  unfold bgsNodesOf mkParsedSig
  by_cases h1 : k.val < 54
  · rw [dif_pos h1]
    by_cases h2 : k.val % 6 < 5
    · rw [dif_pos h2]
      dsimp only
      rw [if_pos (by omega)]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · rw [dif_neg h2]
      dsimp only
      rw [if_pos (by omega)]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
  · rw [dif_neg h1, dif_pos hk]
    dsimp only
    rw [if_pos (by omega)]
    exact congrArg (fun n => List.getD fts n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

private theorem getD_slice {xs : List Node} {base len : Nat} {ys : List Node} (hlen : ys.length = len)
    (h : ∀ i < len, xs.getD (base + i) 0 = ys.getD i 0) :
    (List.range len).map (fun i => xs.getD (base + i) 0) = ys := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < len := by simpa using h1
  rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

theorem htStep1Of_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) {l : Nat}
    (hl : l < D_LAYERS) :
    htStep1Of (mkParsedSig r fts s1s oths auths ctrs) l = s1s.getD l 0 := by
  unfold htStep1Of mkParsedSig D_LAYERS at *
  rw [dif_pos (by unfold STEP1_SLOTS; omega)]
  dsimp only
  rw [if_neg (by omega)]
  exact congrArg (fun n => List.getD s1s n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

theorem htOthersOf_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) {l : Nat}
    (hl : l < D_LAYERS) {ys : List Node} (hlen : ys.length = htL l - 1)
    (h : ∀ i < htL l - 1, oths.getD (htOthBase l - 45 + i) 0 = ys.getD i 0) :
    htOthersOf (mkParsedSig r fts s1s oths auths ctrs) l = ys := by
  have hb : htOthBase l + (htL l - 1) ≤ CHAIN_SLOTS := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have h45 : 45 ≤ htOthBase l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  unfold htOthersOf
  rw [← getD_slice hlen h]
  apply List.map_congr_left
  intro i hi
  have hi' : i < htL l - 1 := List.mem_range.mp hi
  rw [dif_pos (by omega)]
  simp only [mkParsedSig]
  rw [if_neg (by omega)]
  exact congrArg (fun n => List.getD oths n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

theorem htAuthOf_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) {l : Nat}
    (hl : l < D_LAYERS) {ys : List Node} (hlen : ys.length = htHeight l)
    (h : ∀ i < htHeight l, auths.getD (htAuthBase l - 4 + i) 0 = ys.getD i 0) :
    htAuthOf (mkParsedSig r fts s1s oths auths ctrs) l = ys := by
  have hb : htAuthBase l + htHeight l ≤ MERKLE_SLOTS := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have h4 : 4 ≤ htAuthBase l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  unfold htAuthOf
  rw [← getD_slice hlen h]
  apply List.map_congr_left
  intro i hi
  have hi' : i < htHeight l := List.mem_range.mp hi
  rw [dif_pos (by omega)]
  simp only [mkParsedSig]
  rw [if_neg (by omega)]
  exact congrArg (fun n => List.getD auths n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

/-! #### Logical views of the filled and stripped signatures

Only the top-node slot `40` differs between the stripped wire view, the verifier's filled view and the signer's full
view: the forest (Merkle slots `0..3`), the step-1 and chain slots and the auth paths of layers `0..2` (Merkle slots
`4..31`) are shared, and layer `3`'s auth path differs only in its last node. -/

/-- Layers `0..2` never read the top-node slot `40`. -/
theorem htAuthOf_congr_lt3 {p q : ParsedSig}
    (h : ∀ k : Fin MERKLE_SLOTS, k.val ≠ GC_SLOT → p.merkle k = q.merkle k) {l : Nat} (hl : l < 3) :
    htAuthOf p l = htAuthOf q l := by
  unfold htAuthOf
  apply List.map_congr_left
  intro i hi
  have hi' : i < htHeight l := List.mem_range.mp hi
  have hb : htAuthBase l + htHeight l ≤ 32 := by interval_cases l <;> decide
  by_cases hlt : htAuthBase l + i < MERKLE_SLOTS
  · rw [dif_pos hlt, dif_pos hlt]
    exact h _ (by show htAuthBase l + i ≠ GC_SLOT; unfold GC_SLOT; omega)
  · rw [dif_neg hlt, dif_neg hlt]

/-- The forest never reads the top-node slot `40`. -/
theorem bgsNodesOf_congr {p q : ParsedSig}
    (h : ∀ k : Fin MERKLE_SLOTS, k.val ≠ GC_SLOT → p.merkle k = q.merkle k)
    (hs : p.step1 = q.step1) (hc : p.chains = q.chains) : bgsNodesOf p = bgsNodesOf q := by
  funext k
  unfold bgsNodesOf
  rw [hs, hc]
  by_cases h1 : k.val < 54
  · rw [dif_pos h1, dif_pos h1]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h3 : k.val < 58
    · rw [dif_pos h3, dif_pos h3]
      exact h _ (by show k.val - 54 ≠ GC_SLOT; unfold GC_SLOT; omega)
    · rw [dif_neg h3, dif_neg h3]

theorem bgsNodesOf_topFillSig (p : ParsedSig) (n : Node) : bgsNodesOf (topFillSig p n) = bgsNodesOf p :=
  bgsNodesOf_congr (fun _ hk => topFillSig_merkle_ne p n hk) rfl rfl

theorem bgsNodesOf_topStripSig (p : ParsedSig) : bgsNodesOf (topStripSig p) = bgsNodesOf p :=
  bgsNodesOf_congr (fun _ hk => topStripSig_merkle_ne p hk) rfl rfl

theorem htStep1Of_topFillSig (p : ParsedSig) (n : Node) (l : Nat) :
    htStep1Of (topFillSig p n) l = htStep1Of p l := rfl

theorem htOthersOf_topFillSig (p : ParsedSig) (n : Node) (l : Nat) :
    htOthersOf (topFillSig p n) l = htOthersOf p l := rfl

theorem htStep1Of_topStripSig (p : ParsedSig) (l : Nat) : htStep1Of (topStripSig p) l = htStep1Of p l := rfl

theorem htOthersOf_topStripSig (p : ParsedSig) (l : Nat) : htOthersOf (topStripSig p) l = htOthersOf p l := rfl

theorem htAuthOf_topFillSig_of_lt3 {l : Nat} (hl : l < 3) (p : ParsedSig) (n : Node) :
    htAuthOf (topFillSig p n) l = htAuthOf p l :=
  htAuthOf_congr_lt3 (fun _ hk => topFillSig_merkle_ne p n hk) hl

theorem htAuthOf_topStripSig_of_lt3 {l : Nat} (hl : l < 3) (p : ParsedSig) :
    htAuthOf (topStripSig p) l = htAuthOf p l :=
  htAuthOf_congr_lt3 (fun _ hk => topStripSig_merkle_ne p hk) hl

/-- Layer `3`'s filled auth path is the verifier's spliced path: the first eight wire nodes, then the node. -/
theorem htAuthOf_topFillSig_three (p : ParsedSig) (n : Node) :
    htAuthOf (topFillSig p n) 3 = topSpliceAuth (htAuthOf p 3) n := by
  have hr : List.range (htHeight 3) = List.range 8 ++ [8] := List.range_succ (n := 8)
  have hb : htAuthBase 3 = 32 := rfl
  unfold htAuthOf topSpliceAuth
  rw [hr, List.map_append, List.map_append, List.take_left' (by simp [GC_LEVEL]), hb]
  -- both sides are the same nine concrete slots (`congr 1` closes both halves by `rfl`)
  congr 1

theorem length_take_htAuthOf_three (p : ParsedSig) : ((htAuthOf p 3).take 8).length = 8 := by
  simp [htAuthOf, htHeight]

/-! ### WOTS step-1 slot (`step1Idx`) and chain reconstruction -/

/-- HT chain-step vector of a WOTS+C codeword (digits beyond `htL l` are zero on valid codewords). -/
def htVf (v : WotsDigits) : Nat → Nat :=
  fun ci => if h : ci < 24 then (v ⟨ci, h⟩).val else 0

/-- The (unique, by `wotsStep1Count ≤ 1`) chain with digit `htW l - 2`, else `0`. -/
def step1Idx (l : Nat) (v : WotsDigits) : Nat :=
  ((List.range (htL l)).find? (fun ci => htVf v ci == htW l - 2)).getD 0

def removeAt (i : Nat) (xs : List Node) : List Node := xs.take i ++ xs.drop (i + 1)
def insertAt (i : Nat) (x : Node) (xs : List Node) : List Node := xs.take i ++ x :: xs.drop i

/-- Verify: insert the step-1 node at `step1Idx l v` into the `htL l - 1` other chains. -/
def reconstructWotsChains (l : Nat) (v : WotsDigits) (s1 : Node) (others : List Node) : List Node :=
  insertAt (step1Idx l v) s1 others

theorem htL_pos (l : Nat) : 0 < htL l := by unfold htL; split <;> omega

theorem step1Idx_lt (l : Nat) (v : WotsDigits) : step1Idx l v < htL l := by
  unfold step1Idx
  cases hf : (List.range (htL l)).find? (fun ci => htVf v ci == htW l - 2) with
  | none => exact htL_pos l
  | some c => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

theorem length_removeAt {i : Nat} {xs : List Node} (hi : i < xs.length) :
    (removeAt i xs).length = xs.length - 1 := by
  unfold removeAt; simp [List.length_take, List.length_drop]; omega

theorem getD_removeAt {i : Nat} {xs : List Node} (hi : i < xs.length) (j : Nat) :
    (removeAt i xs).getD j 0 = if j < i then xs.getD j 0 else xs.getD (j + 1) 0 := by
  unfold removeAt
  have hlen : (xs.take i).length = i := by simp [List.length_take]; omega
  by_cases hj : j < i
  · rw [if_pos hj, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take,
      if_pos hj, ← List.getD_eq_getElem?_getD]
  · rw [if_neg hj, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop,
      hlen, ← List.getD_eq_getElem?_getD]
    exact congrArg (fun n => List.getD xs n 0) (by omega)

theorem insertAt_removeAt {i : Nat} {xs : List Node} (hi : i < xs.length) :
    insertAt i (xs.getD i 0) (removeAt i xs) = xs := by
  unfold insertAt removeAt
  have hlen : (xs.take i).length = i := by simp [List.length_take]; omega
  rw [List.take_left' hlen, List.drop_left' hlen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    ← List.drop_eq_getElem_cons hi, List.take_append_drop]

theorem insertAt_inj {i : Nat} {x y : Node} {xs ys : List Node} (hl : xs.length = ys.length)
    (hi : i ≤ xs.length) (h : insertAt i x xs = insertAt i y ys) : x = y ∧ xs = ys := by
  unfold insertAt at h
  have hlx : (xs.take i).length = i := by simp [List.length_take]; omega
  have hly : (ys.take i).length = i := by simp [List.length_take]; omega
  obtain ⟨ht, hc⟩ := List.append_inj h (by rw [hlx, hly])
  simp only [List.cons.injEq] at hc
  refine ⟨hc.1, ?_⟩
  rw [← List.take_append_drop i xs, ← List.take_append_drop i ys, ht, hc.2]

/-- Verify-side reconstruction recovers the signer's chain list from (step-1 node, other chains). -/
theorem reconstructWotsChains_split {l : Nat} {v : WotsDigits} {chains : List Node}
    (hlen : chains.length = htL l) :
    reconstructWotsChains l v (chains.getD (step1Idx l v) 0) (removeAt (step1Idx l v) chains) = chains :=
  insertAt_removeAt (by rw [hlen]; exact step1Idx_lt l v)

/-- Reconstruction is injective in (step-1 node, other chains) for `htL l - 1` other chains. -/
theorem reconstructWotsChains_inj {l : Nat} {v : WotsDigits} {s1 s1' : Node} {o o' : List Node}
    (ho : o.length = htL l - 1) (ho' : o'.length = htL l - 1)
    (h : reconstructWotsChains l v s1 o = reconstructWotsChains l v s1' o') : s1 = s1' ∧ o = o' :=
  insertAt_inj (ho.trans ho'.symm) (by have := step1Idx_lt l v; omega) h

/-- With at most one step-1 digit, every other chain has digit `≠ htW l - 2`. -/
theorem htVf_ne_of_ne_step1Idx {l : Nat} {v : WotsDigits} (hv : wotsStep1Count l v ≤ 1)
    {ci : Nat} (hci : ci < htL l) (hne : ci ≠ step1Idx l v) : htVf v ci ≠ htW l - 2 := by
  intro hbad
  have hci24 : ci < 24 := lt_of_lt_of_le hci (htL_le_24 l)
  cases hf : (List.range (htL l)).find? (fun ci => htVf v ci == htW l - 2) with
  | none =>
    have := List.find?_eq_none.mp hf ci (List.mem_range.mpr hci)
    simp [hbad] at this
  | some c0 =>
    have hc0 := List.find?_some hf
    have hc0L : c0 < htL l := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hidx : step1Idx l v = c0 := by unfold step1Idx; rw [hf]; rfl
    have hc024 : c0 < 24 := lt_of_lt_of_le hc0L (htL_le_24 l)
    have hne' : ci ≠ c0 := hidx ▸ hne
    have hc0v : htVf v c0 = htW l - 2 := by simpa using hc0
    have hsub : ({⟨ci, hci24⟩, ⟨c0, hc024⟩} : Finset (Fin 24)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset (f := fun i : Fin 24 =>
      if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0) hsub
    rw [Finset.sum_pair (by intro h; exact hne' (Fin.mk.inj_iff.mp h))] at hsum
    have e1 : (v ⟨ci, hci24⟩).val = htW l - 2 := by simpa [htVf, hci24] using hbad
    have e2 : (v ⟨c0, hc024⟩).val = htW l - 2 := by simpa [htVf, hc024] using hc0v
    simp only [hci, e1, hc0L, e2, and_self, ↓reduceIte] at hsum
    unfold wotsStep1Count at hv
    omega

end ShrincsGolfCandidate.Bgs4.Scheme
