import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `pack_sig2` Phase 1: Prologue, Chain Loop, and Merkle Loop (`Pack2Nodes.lean`)

Proves `SG_CODE_pack_sig2[0..99]` at `SG_P2_BASE = 0x29d8#64` (`sp = DATA_BASE`), the 2,851-byte wire encoder:
- Prologue + `p2_mid_zero` (`[0..18]`): saves `ra, s0..s5`, zeros `ADDR_MIDBUF[0..112)`,
  initializes the chain loop registers.
- `p2_chain_loop` (`[19..36]`): packs `135` chain nodes from `ADDR_NARR[0..134]` into
  `LAYOUT_SIG + [0..2024]` (`chainLo`) and `ADDR_MIDBUF` bits `[0..134]` (`cMid`, 1 bit per node).
- `p2_merkle_loop` (`[39..99]`): packs `42` Merkle nodes from `ADDR_NARR[135..176]` into
  `LAYOUT_SIG + [2025..2602]` (`merkleLo`) and `ADDR_MIDBUF` bits `[135..474]` (`mMid`).

Exports `SG_P2_BASE`, `P2_SP_FRAME`, `p2Sub`, `p2AllMid`, `p2_phase1_nodes` for `Pack2Proof.lean`.

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels: the
carried `auth[l][0]` slots `5, 15, 25, 34` omit their low `15` bits (were `13, 13, 12, 11`), so their middle
fields are `24 - 15 = 9` bits each (were `11, 11, 12, 13`); slot `41` (`P = 16`) is unchanged. `allMid` is `475`
bits (was `486`); `p2CarryP`, `p2BitOff`, `p2BitOff_le`, `p2CarryP_cases` and the region lemmas carry the new
offsets (`encodeMerkleMid`: 40, 9, 72, 9, 72, 9, 64, 9, 48, 8). `maskLow1536_486_zeroExtend` keeps its name at
width `475`. `p2_phase1_nodes` keeps its statement.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.Pack2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.SigCodec

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

def SG_P2_BASE : Word := 0x29d8#64
def P2_SP_FRAME : Word := 0xfffc70#64

theorem p2Sub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (SG_CODE_pack_sig2.drop off).take len) (hlen : off + len ≤ SG_CODE_pack_sig2.length) :
    CodeAt signImage (SG_P2_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_SG_pack_sig2 off len hlen

/-! ### 2851 pack schedule (carried nodes `5, 15, 25, 34, 41`; mids `1` chain / `8` Merkle / `24 - P` carried) -/

/-- Carry shift `P` of Merkle node `j` (`0` for uncarried nodes). -/
def p2CarryP (j : Nat) : Nat :=
  if j = 5 then 15
  else if j = 15 then 15
  else if j = 25 then 15
  else if j = 34 then 15
  else if j = 41 then 16
  else 0

/-- Byte offset of Merkle node `j` in the signature (`merkleLo` ends at byte 2603). -/
def p2ByteOff (j : Nat) : Nat :=
  if j ≤ 5 then 2025 + 14 * j
  else if j ≤ 15 then 2107 + 14 * (j - 6)
  else if j ≤ 25 then 2245 + 14 * (j - 16)
  else if j ≤ 34 then 2383 + 14 * (j - 26)
  else if j ≤ 41 then 2507 + 14 * (j - 35)
  else 2603

/-- Bit offset of Merkle node `j`'s transmitted mid bits in `allMid` (`mMid` starts at bit 135). -/
def p2BitOff (j : Nat) : Nat :=
  if j ≤ 5 then 135 + 8 * j
  else if j ≤ 15 then 184 + 8 * (j - 6)
  else if j ≤ 25 then 265 + 8 * (j - 16)
  else if j ≤ 34 then 346 + 8 * (j - 26)
  else if j ≤ 41 then 419 + 8 * (j - 35)
  else 475

theorem p2ByteOff_succ (j : Nat) (hj : j < 42) :
    p2ByteOff (j + 1) = p2ByteOff j + (if p2CarryP j = 0 then 14 else 12) := by
  interval_cases j <;> decide

theorem p2BitOff_succ (j : Nat) (hj : j < 42) :
    p2BitOff (j + 1) = p2BitOff j + (if p2CarryP j = 0 then 8 else 24 - p2CarryP j) := by
  interval_cases j <;> decide

theorem p2ByteOff_le (j : Nat) (hj : j < 42) :
    p2ByteOff j + (if p2CarryP j = 0 then 14 else 12) ≤ 2603 := by
  interval_cases j <;> decide

theorem p2BitOff_le (j : Nat) (hj : j < 42) :
    p2BitOff j + (if p2CarryP j = 0 then 8 else 24 - p2CarryP j) ≤ 475 := by
  interval_cases j <;> decide

theorem p2ByteOff_lo (j : Nat) (hj : j < 42) : 2025 ≤ p2ByteOff j := by
  interval_cases j <;> decide

theorem p2BitOff_lo (j : Nat) (hj : j < 42) : 135 ≤ p2BitOff j := by
  interval_cases j <;> decide

theorem p2CarryP_cases (j : Nat) (hj : j < 42) (h : p2CarryP j ≠ 0) :
    (j = 5 ∧ p2CarryP j = 15) ∨ (j = 15 ∧ p2CarryP j = 15) ∨ (j = 25 ∧ p2CarryP j = 15) ∨
    (j = 34 ∧ p2CarryP j = 15) ∨ (j = 41 ∧ p2CarryP j = 16) := by
  interval_cases j <;> simp_all [p2CarryP]

theorem p2CarryP_zero_iff (j : Nat) (hj : j < 42) :
    p2CarryP j = 0 ↔ (j ≠ 5 ∧ j ≠ 15 ∧ j ≠ 25 ∧ j ≠ 34 ∧ j ≠ 41) := by
  interval_cases j <;> simp [p2CarryP]

/-- The 475-bit `allMid` of `encodeSig` (`cMid` in bits `0..134`, `mMid` in bits `135..474`; the wire carries bits `0..471`). -/
def p2AllMid (sig : Sig) : BitVec 475 :=
  encodeMerkleMid (sigMerkleNode sig) ++ packChunks 1 N_CHAIN (fun i => chainMid1 (sigChainNode sig i))

def maskLow1536 (n : Nat) : BitVec 1536 :=
  BitVec.ofNat 1536 (2 ^ n - 1)

/-! ### Bit-Level Packing Helpers -/

theorem maskLow1536_getLsbD (n b : Nat) (hn : n ≤ 1536) (hb : b < 1536) :
    (maskLow1536 n).getLsbD b = decide (b < n) := by
  unfold maskLow1536
  rw [BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and]
  by_cases hlt : b < n
  · simp only [hlt, decide_true]
    have hpow : 2 ^ n = 2 ^ b * 2 ^ (n - b) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hpos : 0 < 2 ^ (n - b) := by positivity
    have hdiv : (2 ^ n - 1) / 2 ^ b = 2 ^ (n - b) - 1 := by
      rw [hpow]
      have h1 : 2 ^ b * 2 ^ (n - b) - 1 = 2 ^ b * (2 ^ (n - b) - 1) + (2 ^ b - 1) := by
        have : 2 ^ (n - b) = (2 ^ (n - b) - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
        have : 0 < 2 ^ b := by positivity
        omega
      rw [h1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.sub_lt (by positivity) (by decide)), Nat.add_zero]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm, Nat.and_one_is_mod]
    have heven : 2 ∣ 2 ^ (n - b) := by
      have : n - b = (n - b - 1) + 1 := by omega
      rw [this, pow_succ']; exact Nat.dvd_mul_right 2 _
    obtain ⟨q, hq⟩ := heven
    have hqpos : 0 < q := by omega
    have hsub : 2 ^ (n - b) - 1 = 2 * (q - 1) + 1 := by omega
    rw [hsub, Nat.mul_add_mod]; rfl
  · simp only [hlt, decide_false]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

theorem maskLow1536_or_extract (M : BitVec 1536) (pos w : Nat) (hpw : pos + w ≤ 1536) :
    (M &&& maskLow1536 pos) ||| (BitVec.ofNat 1536 (M.extractLsb' pos w).toNat <<< pos) =
      M &&& maskLow1536 (pos + w) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
    maskLow1536_getLsbD pos b (by omega) hb, maskLow1536_getLsbD (pos + w) b hpw hb,
    BitVec.getLsbD_shiftLeft]
  by_cases h1 : b < pos
  · simp [h1, show b < pos + w by omega]
  · by_cases h2 : b < pos + w
    · have hlt1536 : (M.extractLsb' pos w).toNat < 2 ^ 1536 :=
        lt_of_lt_of_le (M.extractLsb' pos w).isLt (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [h1, h2, decide_false, decide_true, Bool.and_false, Bool.false_or, Bool.not_false,
        Bool.true_and, Bool.and_true, hb, BitVec.getLsbD_ofNat, show b - pos < 1536 by omega]
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp [show b - pos < w by omega, show pos + (b - pos) = b by omega]
    · have hf : (M.extractLsb' pos w).toNat.testBit (b - pos) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (M.extractLsb' pos w).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      simp only [h1, h2, decide_false, Bool.and_false, Bool.false_or, Bool.not_false, Bool.true_and,
        hb, decide_true, BitVec.getLsbD_ofNat, show b - pos < 1536 by omega, hf]

theorem maskLow1536_486_zeroExtend (x : BitVec 475) :
    x.zeroExtend 1536 &&& maskLow1536 475 = x.zeroExtend 1536 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_and, maskLow1536_getLsbD 475 b (by decide) hb]
  by_cases h : b < 475
  · simp [h]
  · simp only [h, decide_false, Bool.and_false, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

theorem bv_getLsbD_ge' {W : Nat} (x : BitVec W) (i : Nat) (hi : W ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))]
  rfl

/-- Bits `[s, s + w)` of a 64-bit word `x`, extracted by `(x <<< (64 - s - w)) >>> (64 - w)`. -/
theorem bv_shl_shr_getLsbD (x : Word) (l r b : Nat) (hl : l < 64) (hr : r < 64) (hlr : l ≤ r) (hb : b < 64) :
    ((x <<< l) >>> r).getLsbD b = (decide (r + b < 64) && x.getLsbD (r + b - l)) := by
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : r + b < 64
  · simp only [h, decide_true, Bool.true_and, show ¬ (r + b < l) by omega, decide_false, Bool.not_false]
  · simp only [h, decide_false, Bool.false_and]

/-! ### `encodeSig` slices of chain / Merkle nodes -/

private theorem encodeSig_chain_lo (sig : Sig) (i : Fin N_CHAIN) :
    (∀ b < 8, (sigChainNode sig i).1.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (15 * i.val + b)) 8) ∧
    (∀ b < 7, ((sigChainNode sig i).2.1.zeroExtend 64).extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (15 * i.val + 8 + b)) 8) ∧
    (((sigChainNode sig i).2.1.zeroExtend 64 <<< 7) >>> 63 =
      BitVec.ofNat 64 (((p2AllMid sig).zeroExtend 1536).extractLsb' (1 * i.val) 1).toNat) := by
  have hi := i.isLt; unfold N_CHAIN at hi
  have hchk := extractChunk_packChunks (w := 120) (k := N_CHAIN) (fun k => chainLo120 (sigChainNode sig k)) i
  have hmid := extractChunk_packChunks (w := 1) (k := N_CHAIN) (fun k => chainMid1 (sigChainNode sig k)) i
  refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 120 => v.getLsbD (8 * b + bit)) hchk
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
      show 8 * b + bit < 120 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show 8 * (15 * i.val + b) + bit < 16200 by omega, ↓reduceIte]
    rw [show 8 * (15 * i.val + b) + bit = 120 * i.val + (8 * b + bit) by omega, h1]
    simp only [chainLo120, BitVec.getLsbD_append, show 8 * b + bit < 64 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 120 => v.getLsbD (64 + 8 * b + bit)) hchk
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
      show 64 + 8 * b + bit < 120 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show 8 * (15 * i.val + 8 + b) + bit < 16200 by omega, ↓reduceIte]
    rw [show 8 * (15 * i.val + 8 + b) + bit = 120 * i.val + (64 + 8 * b + bit) by omega, h1]
    simp only [chainLo120, BitVec.getLsbD_append, show ¬ (64 + 8 * b + bit < 64) by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', show 64 + 8 * b + bit - 64 < 56 by omega, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.zeroExtend, BitVec.getLsbD_setWidth, show 8 * b + bit < 64 by omega,
      show 8 * b + bit < 62 by omega]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [bv_shl_shr_getLsbD _ 7 63 bit (by decide) (by decide) (by decide) hbit, BitVec.getLsbD_ofNat]
    simp only [hbit, decide_true, Bool.true_and]
    by_cases h3 : bit < 1
    · have h1 := congrArg (fun v : BitVec 1 => v.getLsbD bit) hmid
      simp only [BitVec.getLsbD_extractLsb', h3, decide_true, Bool.true_and] at h1
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp only [h3, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, BitVec.zeroExtend,
        show 1 * i.val + bit < 1536 by omega, show 63 + bit < 64 by omega,
        show 63 + bit - 7 < 64 by omega, show 63 + bit - 7 < 62 by omega]
      unfold p2AllMid
      simp only [BitVec.getLsbD_append, show 1 * N_CHAIN = 135 from rfl,
        show 1 * i.val + bit < 135 by omega, show 1 * i.val + bit < 475 by omega, ↓reduceIte]
      rw [h1]; simp only [chainMid1, hiMid, chainMid6, BitVec.getLsbD_extractLsb', h3, decide_true,
        Bool.true_and, show bit < 6 by omega]
      rw [show 63 + bit - 7 = 56 + (0 + bit) by omega]; simp [show 0 + bit < 1 + 3 by omega]; intro; omega
    · have hf : (((p2AllMid sig).zeroExtend 1536).extractLsb' (1 * i.val) 1).toNat.testBit bit = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      rw [hf]
      simp only [show ¬ (63 + bit < 64) by omega, decide_false, Bool.false_and]

private theorem encodeMerkle_region_uncarried (sig : Sig) (j : Fin N_MERKLE) (hcp : p2CarryP j.val = 0) :
    (encodeMerkleLo (sigMerkleNode sig)).extractLsb' (8 * (p2ByteOff j.val - 2025)) 112 =
      merkleLo112 (sigMerkleNode sig j) ∧
    (encodeMerkleMid (sigMerkleNode sig)).extractLsb' (p2BitOff j.val - 135) 8 =
      merkleMid8 (sigMerkleNode sig j) := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hneq := (p2CarryP_zero_iff j.val hj).mp hcp
  unfold encodeMerkleLo encodeMerkleMid p2ByteOff p2BitOff
  have hbit_eq : ∀ {W : Nat} (a b : BitVec W), (∀ idx < W, a.getLsbD idx = b.getLsbD idx) → a = b :=
    fun _ _ h => BitVec.eq_of_getLsbD_eq h
  by_cases h0 : j.val < 5
  · have hm1 : 8 * (2025 + 14 * j.val - 2025) = 112 * j.val := by omega
    have hm2 : 135 + 8 * j.val - 135 = 8 * j.val := by omega
    simp only [show j.val ≤ 5 by omega, ↓reduceIte, hm1, hm2]
    constructor
    · refine hbit_eq _ _ fun idx hidx => ?_
      have hc := congrArg (fun v : BitVec 112 => v.getLsbD idx)
        (extractChunk_packChunks (w := 112) (k := 5) (fun k => merkleLo112 (sigMerkleNode sig ⟨k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val, h0⟩)
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
      simp only [BitVec.getLsbD_append, show 112 * j.val + idx < 560 by omega, ↓reduceIte, hc]
    · refine hbit_eq _ _ fun idx hidx => ?_
      have hc := congrArg (fun v : BitVec 8 => v.getLsbD idx)
        (extractChunk_packChunks (w := 8) (k := 5) (fun k => merkleMid8 (sigMerkleNode sig ⟨k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val, h0⟩)
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
      simp only [BitVec.getLsbD_append, show 8 * j.val + idx < 40 by omega, ↓reduceIte, hc]
  · by_cases h1 : j.val < 15
    · have hm1 : 8 * (2107 + 14 * (j.val - 6) - 2025) = 656 + 112 * (j.val - 6) := by omega
      have hm2 : 184 + 8 * (j.val - 6) - 135 = 49 + 8 * (j.val - 6) := by omega
      simp only [show ¬ (j.val ≤ 5) by omega, show j.val ≤ 15 by omega, ↓reduceIte, hm1, hm2]
      have hjEq : (⟨6 + (j.val - 6), by unfold N_MERKLE; omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
      constructor
      · refine hbit_eq _ _ fun idx hidx => ?_
        have hc := congrArg (fun v : BitVec 112 => v.getLsbD idx)
          (extractChunk_packChunks (w := 112) (k := 9) (fun k => merkleLo112 (sigMerkleNode sig ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 6, by omega⟩)
        simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
        simp only [BitVec.getLsbD_append, show ¬ (656 + 112 * (j.val - 6) + idx < 560) by omega,
          show ¬ (656 + 112 * (j.val - 6) + idx - 560 < 96) by omega,
          show 656 + 112 * (j.val - 6) + idx - 560 - 96 < 1008 by omega, ↓reduceIte]
        rw [show 656 + 112 * (j.val - 6) + idx - 560 - 96 = 112 * (j.val - 6) + idx by omega, hc, hjEq]
      · refine hbit_eq _ _ fun idx hidx => ?_
        have hc := congrArg (fun v : BitVec 8 => v.getLsbD idx)
          (extractChunk_packChunks (w := 8) (k := 9) (fun k => merkleMid8 (sigMerkleNode sig ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 6, by omega⟩)
        simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
        simp only [BitVec.getLsbD_append, show ¬ (49 + 8 * (j.val - 6) + idx < 40) by omega,
          show ¬ (49 + 8 * (j.val - 6) + idx - 40 < 9) by omega,
          show 49 + 8 * (j.val - 6) + idx - 40 - 9 < 72 by omega, ↓reduceIte]
        rw [show 49 + 8 * (j.val - 6) + idx - 40 - 9 = 8 * (j.val - 6) + idx by omega, hc, hjEq]
    · by_cases h2 : j.val < 25
      · have hm1 : 8 * (2245 + 14 * (j.val - 16) - 2025) = 1760 + 112 * (j.val - 16) := by omega
        have hm2 : 265 + 8 * (j.val - 16) - 135 = 130 + 8 * (j.val - 16) := by omega
        simp only [show ¬ (j.val ≤ 5) by omega, show ¬ (j.val ≤ 15) by omega, show j.val ≤ 25 by omega, ↓reduceIte, hm1, hm2]
        have hjEq : (⟨16 + (j.val - 16), by unfold N_MERKLE; omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
        constructor
        · refine hbit_eq _ _ fun idx hidx => ?_
          have hc := congrArg (fun v : BitVec 112 => v.getLsbD idx)
            (extractChunk_packChunks (w := 112) (k := 9) (fun k => merkleLo112 (sigMerkleNode sig ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 16, by omega⟩)
          simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
          simp only [BitVec.getLsbD_append, show ¬ (1760 + 112 * (j.val - 16) + idx < 560) by omega,
            show ¬ (1760 + 112 * (j.val - 16) + idx - 560 < 96) by omega,
            show ¬ (1760 + 112 * (j.val - 16) + idx - 560 - 96 < 1008) by omega,
            show ¬ (1760 + 112 * (j.val - 16) + idx - 560 - 96 - 1008 < 96) by omega,
            show 1760 + 112 * (j.val - 16) + idx - 560 - 96 - 1008 - 96 < 1008 by omega, ↓reduceIte]
          rw [show 1760 + 112 * (j.val - 16) + idx - 560 - 96 - 1008 - 96 = 112 * (j.val - 16) + idx by omega, hc, hjEq]
        · refine hbit_eq _ _ fun idx hidx => ?_
          have hc := congrArg (fun v : BitVec 8 => v.getLsbD idx)
            (extractChunk_packChunks (w := 8) (k := 9) (fun k => merkleMid8 (sigMerkleNode sig ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 16, by omega⟩)
          simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
          simp only [BitVec.getLsbD_append, show ¬ (130 + 8 * (j.val - 16) + idx < 40) by omega,
            show ¬ (130 + 8 * (j.val - 16) + idx - 40 < 9) by omega,
            show ¬ (130 + 8 * (j.val - 16) + idx - 40 - 9 < 72) by omega,
            show ¬ (130 + 8 * (j.val - 16) + idx - 40 - 9 - 72 < 9) by omega,
            show 130 + 8 * (j.val - 16) + idx - 40 - 9 - 72 - 9 < 72 by omega, ↓reduceIte]
          rw [show 130 + 8 * (j.val - 16) + idx - 40 - 9 - 72 - 9 = 8 * (j.val - 16) + idx by omega, hc, hjEq]
      · by_cases h3 : j.val < 34
        · have hm1 : 8 * (2383 + 14 * (j.val - 26) - 2025) = 2864 + 112 * (j.val - 26) := by omega
          have hm2 : 346 + 8 * (j.val - 26) - 135 = 211 + 8 * (j.val - 26) := by omega
          simp only [show ¬ (j.val ≤ 5) by omega, show ¬ (j.val ≤ 15) by omega, show ¬ (j.val ≤ 25) by omega,
            show j.val ≤ 34 by omega, ↓reduceIte, hm1, hm2]
          have hjEq : (⟨26 + (j.val - 26), by unfold N_MERKLE; omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
          constructor
          · refine hbit_eq _ _ fun idx hidx => ?_
            have hc := congrArg (fun v : BitVec 112 => v.getLsbD idx)
              (extractChunk_packChunks (w := 112) (k := 8) (fun k => merkleLo112 (sigMerkleNode sig ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 26, by omega⟩)
            simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
            simp only [BitVec.getLsbD_append, show ¬ (2864 + 112 * (j.val - 26) + idx < 560) by omega,
              show ¬ (2864 + 112 * (j.val - 26) + idx - 560 < 96) by omega,
              show ¬ (2864 + 112 * (j.val - 26) + idx - 560 - 96 < 1008) by omega,
              show ¬ (2864 + 112 * (j.val - 26) + idx - 560 - 96 - 1008 < 96) by omega,
              show ¬ (2864 + 112 * (j.val - 26) + idx - 560 - 96 - 1008 - 96 < 1008) by omega,
              show ¬ (2864 + 112 * (j.val - 26) + idx - 560 - 96 - 1008 - 96 - 1008 < 96) by omega,
              show 2864 + 112 * (j.val - 26) + idx - 560 - 96 - 1008 - 96 - 1008 - 96 < 896 by omega, ↓reduceIte]
            rw [show 2864 + 112 * (j.val - 26) + idx - 560 - 96 - 1008 - 96 - 1008 - 96 = 112 * (j.val - 26) + idx by omega, hc, hjEq]
          · refine hbit_eq _ _ fun idx hidx => ?_
            have hc := congrArg (fun v : BitVec 8 => v.getLsbD idx)
              (extractChunk_packChunks (w := 8) (k := 8) (fun k => merkleMid8 (sigMerkleNode sig ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 26, by omega⟩)
            simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
            simp only [BitVec.getLsbD_append, show ¬ (211 + 8 * (j.val - 26) + idx < 40) by omega,
              show ¬ (211 + 8 * (j.val - 26) + idx - 40 < 9) by omega,
              show ¬ (211 + 8 * (j.val - 26) + idx - 40 - 9 < 72) by omega,
              show ¬ (211 + 8 * (j.val - 26) + idx - 40 - 9 - 72 < 9) by omega,
              show ¬ (211 + 8 * (j.val - 26) + idx - 40 - 9 - 72 - 9 < 72) by omega,
              show ¬ (211 + 8 * (j.val - 26) + idx - 40 - 9 - 72 - 9 - 72 < 9) by omega,
              show 211 + 8 * (j.val - 26) + idx - 40 - 9 - 72 - 9 - 72 - 9 < 64 by omega, ↓reduceIte]
            rw [show 211 + 8 * (j.val - 26) + idx - 40 - 9 - 72 - 9 - 72 - 9 = 8 * (j.val - 26) + idx by omega, hc, hjEq]
        · have hm1 : 8 * (2507 + 14 * (j.val - 35) - 2025) = 3856 + 112 * (j.val - 35) := by omega
          have hm2 : 419 + 8 * (j.val - 35) - 135 = 284 + 8 * (j.val - 35) := by omega
          simp only [show ¬ (j.val ≤ 5) by omega, show ¬ (j.val ≤ 15) by omega, show ¬ (j.val ≤ 25) by omega,
            show ¬ (j.val ≤ 34) by omega, show j.val ≤ 41 by omega, ↓reduceIte, hm1, hm2]
          have hjEq : (⟨35 + (j.val - 35), by unfold N_MERKLE; omega⟩ : Fin N_MERKLE) = j := Fin.ext (by dsimp; omega)
          constructor
          · refine hbit_eq _ _ fun idx hidx => ?_
            have hc := congrArg (fun v : BitVec 112 => v.getLsbD idx)
              (extractChunk_packChunks (w := 112) (k := 6) (fun k => merkleLo112 (sigMerkleNode sig ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 35, by omega⟩)
            simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
            simp only [BitVec.getLsbD_append, show ¬ (3856 + 112 * (j.val - 35) + idx < 560) by omega,
              show ¬ (3856 + 112 * (j.val - 35) + idx - 560 < 96) by omega,
              show ¬ (3856 + 112 * (j.val - 35) + idx - 560 - 96 < 1008) by omega,
              show ¬ (3856 + 112 * (j.val - 35) + idx - 560 - 96 - 1008 < 96) by omega,
              show ¬ (3856 + 112 * (j.val - 35) + idx - 560 - 96 - 1008 - 96 < 1008) by omega,
              show ¬ (3856 + 112 * (j.val - 35) + idx - 560 - 96 - 1008 - 96 - 1008 < 96) by omega,
              show ¬ (3856 + 112 * (j.val - 35) + idx - 560 - 96 - 1008 - 96 - 1008 - 96 < 896) by omega,
              show ¬ (3856 + 112 * (j.val - 35) + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 < 96) by omega,
              show 3856 + 112 * (j.val - 35) + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 - 96 < 672 by omega, ↓reduceIte]
            rw [show 3856 + 112 * (j.val - 35) + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 - 96 = 112 * (j.val - 35) + idx by omega, hc, hjEq]
          · refine hbit_eq _ _ fun idx hidx => ?_
            have hc := congrArg (fun v : BitVec 8 => v.getLsbD idx)
              (extractChunk_packChunks (w := 8) (k := 6) (fun k => merkleMid8 (sigMerkleNode sig ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 35, by omega⟩)
            simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
            simp only [BitVec.getLsbD_append, show ¬ (284 + 8 * (j.val - 35) + idx < 40) by omega,
              show ¬ (284 + 8 * (j.val - 35) + idx - 40 < 9) by omega,
              show ¬ (284 + 8 * (j.val - 35) + idx - 40 - 9 < 72) by omega,
              show ¬ (284 + 8 * (j.val - 35) + idx - 40 - 9 - 72 < 9) by omega,
              show ¬ (284 + 8 * (j.val - 35) + idx - 40 - 9 - 72 - 9 < 72) by omega,
              show ¬ (284 + 8 * (j.val - 35) + idx - 40 - 9 - 72 - 9 - 72 < 9) by omega,
              show ¬ (284 + 8 * (j.val - 35) + idx - 40 - 9 - 72 - 9 - 72 - 9 < 64) by omega,
              show ¬ (284 + 8 * (j.val - 35) + idx - 40 - 9 - 72 - 9 - 72 - 9 - 64 < 9) by omega,
              show 284 + 8 * (j.val - 35) + idx - 40 - 9 - 72 - 9 - 72 - 9 - 64 - 9 < 48 by omega, ↓reduceIte]
            rw [show 284 + 8 * (j.val - 35) + idx - 40 - 9 - 72 - 9 - 72 - 9 - 64 - 9 = 8 * (j.val - 35) + idx by omega, hc, hjEq]

private theorem encodeSig_merkle_uncarried (sig : Sig) (j : Fin N_MERKLE) (hcp : p2CarryP j.val = 0) :
    (∀ b < 8, (sigMerkleNode sig j).1.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (p2ByteOff j.val + b)) 8) ∧
    (∀ b < 6, ((sigMerkleNode sig j).2.1.zeroExtend 64).extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (p2ByteOff j.val + 8 + b)) 8) ∧
    (((sigMerkleNode sig j).2.1.zeroExtend 64 <<< 8) >>> 56 =
      BitVec.ofNat 64 (((p2AllMid sig).zeroExtend 1536).extractLsb' (p2BitOff j.val) 8).toNat) := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hbo1 : 2025 ≤ p2ByteOff j.val := p2ByteOff_lo j.val hj
  have hbo2 : p2ByteOff j.val + 14 ≤ 2603 := by have := p2ByteOff_le j.val hj; rwa [if_pos hcp] at this
  have hmo1 : 135 ≤ p2BitOff j.val := p2BitOff_lo j.val hj
  have hmo2 : p2BitOff j.val + 8 ≤ 475 := by have := p2BitOff_le j.val hj; rwa [if_pos hcp] at this
  obtain ⟨hlo, hmid⟩ := encodeMerkle_region_uncarried sig j hcp
  refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 112 => v.getLsbD (8 * b + bit)) hlo
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, show 8 * b + bit < 112 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show ¬ (8 * (p2ByteOff j.val + b) + bit < 16200) by omega,
      show 8 * (p2ByteOff j.val + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (p2ByteOff j.val + b) + bit - 16200 = 8 * (p2ByteOff j.val - 2025) + (8 * b + bit) by omega, h1]
    simp only [merkleLo112, BitVec.getLsbD_append, show 8 * b + bit < 64 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 112 => v.getLsbD (64 + 8 * b + bit)) hlo
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, show 64 + 8 * b + bit < 112 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show ¬ (8 * (p2ByteOff j.val + 8 + b) + bit < 16200) by omega,
      show 8 * (p2ByteOff j.val + 8 + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (p2ByteOff j.val + 8 + b) + bit - 16200 = 8 * (p2ByteOff j.val - 2025) + (64 + 8 * b + bit) by omega, h1]
    simp only [merkleLo112, BitVec.getLsbD_append, show ¬ (64 + 8 * b + bit < 64) by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', show 64 + 8 * b + bit - 64 < 48 by omega, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.zeroExtend, BitVec.getLsbD_setWidth, show 8 * b + bit < 64 by omega,
      show 8 * b + bit < 61 by omega]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [bv_shl_shr_getLsbD _ 8 56 bit (by decide) (by decide) (by decide) hbit, BitVec.getLsbD_ofNat]
    simp only [hbit, decide_true, Bool.true_and]
    by_cases h10 : bit < 8
    · have h1 := congrArg (fun v : BitVec 8 => v.getLsbD bit) hmid
      simp only [BitVec.getLsbD_extractLsb', h10, decide_true, Bool.true_and] at h1
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp only [h10, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, BitVec.zeroExtend,
        show p2BitOff j.val + bit < 1536 by omega, show 56 + bit < 64 by omega,
        show 56 + bit - 8 < 64 by omega, show 56 + bit - 8 < 61 by omega]
      unfold p2AllMid
      simp only [BitVec.getLsbD_append, show 1 * N_CHAIN = 135 from rfl,
        show ¬ (p2BitOff j.val + bit < 135) by omega, show p2BitOff j.val + bit < 475 by omega, ↓reduceIte]
      rw [show p2BitOff j.val + bit - 135 = p2BitOff j.val - 135 + bit by omega, h1]
      simp only [merkleMid8, hiMid, merkleMid13, BitVec.getLsbD_extractLsb', h10, decide_true, Bool.true_and,
        show bit < 13 by omega]
      rw [show 56 + bit - 8 = 48 + (0 + bit) by omega]; simp [show 0 + bit < 5 + 8 by omega]; intro; omega
    · have hf : (((p2AllMid sig).zeroExtend 1536).extractLsb' (p2BitOff j.val) 8).toNat.testBit bit = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      rw [hf]
      simp only [show ¬ (56 + bit < 64) by omega, decide_false, Bool.false_and]


private theorem encodeMerkle_region_carried (sig : Sig) (j : Fin N_MERKLE) (hcp : p2CarryP j.val ≠ 0) :
    (encodeMerkleLo (sigMerkleNode sig)).extractLsb' (8 * (p2ByteOff j.val - 2025)) 96 =
      carriedLo96 (p2CarryP j.val) (sigMerkleNode sig j) ∧
    (encodeMerkleMid (sigMerkleNode sig)).extractLsb' (p2BitOff j.val - 135) (24 - p2CarryP j.val) =
      carriedMid' (p2CarryP j.val) (sigMerkleNode sig j) := by
  have hcases := p2CarryP_cases j.val (by have := j.isLt; unfold N_MERKLE at this; omega) hcp
  rcases hcases with ⟨h5, -⟩ | ⟨h15, -⟩ | ⟨h25, -⟩ | ⟨h34, -⟩ | ⟨h41, -⟩
  · have hj : j = ⟨5, by decide⟩ := Fin.ext h5; subst hj
    rw [show p2ByteOff 5 = 2095 from rfl, show p2BitOff 5 = 175 from rfl, show p2CarryP 5 = 15 from rfl]
    unfold encodeMerkleLo encodeMerkleMid; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 112 * 5 = 560 from rfl, show ¬ (560 + idx < 560) by omega, show 560 + idx - 560 < 96 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 8 * 5 = 40 from rfl, show ¬ (40 + idx < 40) by omega, show 40 + idx - 40 < 9 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · have hj : j = ⟨15, by decide⟩ := Fin.ext h15; subst hj
    rw [show p2ByteOff 15 = 2233 from rfl, show p2BitOff 15 = 256 from rfl, show p2CarryP 15 = 15 from rfl]
    unfold encodeMerkleLo encodeMerkleMid; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 112 * 5 = 560 from rfl, show 112 * 9 = 1008 from rfl,
        show ¬ (1664 + idx < 560) by omega, show ¬ (1664 + idx - 560 < 96) by omega,
        show ¬ (1664 + idx - 560 - 96 < 1008) by omega, show 1664 + idx - 560 - 96 - 1008 < 96 by omega, ↓reduceIte]
      congr 1; omega
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 8 * 5 = 40 from rfl, show 8 * 9 = 72 from rfl,
        show ¬ (121 + idx < 40) by omega, show ¬ (121 + idx - 40 < 9) by omega,
        show ¬ (121 + idx - 40 - 9 < 72) by omega, show 121 + idx - 40 - 9 - 72 < 9 by omega, ↓reduceIte]
      congr 1; omega
  · have hj : j = ⟨25, by decide⟩ := Fin.ext h25; subst hj
    rw [show p2ByteOff 25 = 2371 from rfl, show p2BitOff 25 = 337 from rfl, show p2CarryP 25 = 15 from rfl]
    unfold encodeMerkleLo encodeMerkleMid; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 112 * 5 = 560 from rfl, show 112 * 9 = 1008 from rfl,
        show ¬ (2768 + idx < 560) by omega, show ¬ (2768 + idx - 560 < 96) by omega,
        show ¬ (2768 + idx - 560 - 96 < 1008) by omega, show ¬ (2768 + idx - 560 - 96 - 1008 < 96) by omega,
        show ¬ (2768 + idx - 560 - 96 - 1008 - 96 < 1008) by omega,
        show 2768 + idx - 560 - 96 - 1008 - 96 - 1008 < 96 by omega, ↓reduceIte]
      rw [show 2768 + idx - 560 - 96 - 1008 - 96 - 1008 = idx by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 8 * 5 = 40 from rfl, show 8 * 9 = 72 from rfl,
        show ¬ (202 + idx < 40) by omega, show ¬ (202 + idx - 40 < 9) by omega,
        show ¬ (202 + idx - 40 - 9 < 72) by omega, show ¬ (202 + idx - 40 - 9 - 72 < 9) by omega,
        show ¬ (202 + idx - 40 - 9 - 72 - 9 < 72) by omega,
        show 202 + idx - 40 - 9 - 72 - 9 - 72 < 9 by omega, ↓reduceIte]
      congr 1; omega
  · have hj : j = ⟨34, by decide⟩ := Fin.ext h34; subst hj
    rw [show p2ByteOff 34 = 2495 from rfl, show p2BitOff 34 = 410 from rfl, show p2CarryP 34 = 15 from rfl]
    unfold encodeMerkleLo encodeMerkleMid; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 112 * 5 = 560 from rfl, show 112 * 9 = 1008 from rfl, show 112 * 8 = 896 from rfl,
        show ¬ (3760 + idx < 560) by omega, show ¬ (3760 + idx - 560 < 96) by omega,
        show ¬ (3760 + idx - 560 - 96 < 1008) by omega, show ¬ (3760 + idx - 560 - 96 - 1008 < 96) by omega,
        show ¬ (3760 + idx - 560 - 96 - 1008 - 96 < 1008) by omega,
        show ¬ (3760 + idx - 560 - 96 - 1008 - 96 - 1008 < 96) by omega,
        show ¬ (3760 + idx - 560 - 96 - 1008 - 96 - 1008 - 96 < 896) by omega,
        show 3760 + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 < 96 by omega, ↓reduceIte]
      rw [show 3760 + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 = idx by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 8 * 5 = 40 from rfl, show 8 * 9 = 72 from rfl, show 8 * 8 = 64 from rfl,
        show ¬ (275 + idx < 40) by omega, show ¬ (275 + idx - 40 < 9) by omega,
        show ¬ (275 + idx - 40 - 9 < 72) by omega, show ¬ (275 + idx - 40 - 9 - 72 < 9) by omega,
        show ¬ (275 + idx - 40 - 9 - 72 - 9 < 72) by omega,
        show ¬ (275 + idx - 40 - 9 - 72 - 9 - 72 < 9) by omega,
        show ¬ (275 + idx - 40 - 9 - 72 - 9 - 72 - 9 < 64) by omega,
        show 275 + idx - 40 - 9 - 72 - 9 - 72 - 9 - 64 < 9 by omega, ↓reduceIte]
      congr 1; omega
  · have hj : j = ⟨41, by decide⟩ := Fin.ext h41; subst hj
    rw [show p2ByteOff 41 = 2591 from rfl, show p2BitOff 41 = 467 from rfl, show p2CarryP 41 = 16 from rfl]
    unfold encodeMerkleLo encodeMerkleMid; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 112 * 5 = 560 from rfl, show 112 * 9 = 1008 from rfl, show 112 * 8 = 896 from rfl, show 112 * 6 = 672 from rfl,
        show ¬ (4528 + idx < 560) by omega, show ¬ (4528 + idx - 560 < 96) by omega,
        show ¬ (4528 + idx - 560 - 96 < 1008) by omega, show ¬ (4528 + idx - 560 - 96 - 1008 < 96) by omega,
        show ¬ (4528 + idx - 560 - 96 - 1008 - 96 < 1008) by omega,
        show ¬ (4528 + idx - 560 - 96 - 1008 - 96 - 1008 < 96) by omega,
        show ¬ (4528 + idx - 560 - 96 - 1008 - 96 - 1008 - 96 < 896) by omega,
        show ¬ (4528 + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 < 96) by omega,
        show ¬ (4528 + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 - 96 < 672) by omega, ↓reduceIte]
      rw [show 4528 + idx - 560 - 96 - 1008 - 96 - 1008 - 96 - 896 - 96 - 672 = idx by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 8 * 5 = 40 from rfl, show 8 * 9 = 72 from rfl, show 8 * 8 = 64 from rfl, show 8 * 6 = 48 from rfl,
        show ¬ (332 + idx < 40) by omega, show ¬ (332 + idx - 40 < 9) by omega,
        show ¬ (332 + idx - 40 - 9 < 72) by omega, show ¬ (332 + idx - 40 - 9 - 72 < 9) by omega,
        show ¬ (332 + idx - 40 - 9 - 72 - 9 < 72) by omega,
        show ¬ (332 + idx - 40 - 9 - 72 - 9 - 72 < 9) by omega,
        show ¬ (332 + idx - 40 - 9 - 72 - 9 - 72 - 9 < 64) by omega,
        show ¬ (332 + idx - 40 - 9 - 72 - 9 - 72 - 9 - 64 < 9) by omega,
        show ¬ (332 + idx - 40 - 9 - 72 - 9 - 72 - 9 - 64 - 9 < 48) by omega, ↓reduceIte]
      rw [show 332 + idx - 40 - 9 - 72 - 9 - 72 - 9 - 64 - 9 - 48 = idx by omega]

private theorem encodeSig_merkle_carried (sig : Sig) (j : Fin N_MERKLE) (hcp : p2CarryP j.val ≠ 0) :
    let P := p2CarryP j.val
    let lo64 := (sigMerkleNode sig j).1
    let hi61 := (sigMerkleNode sig j).2.1.zeroExtend 64
    let v0 := (lo64 >>> P) ||| (hi61 <<< (64 - P))
    let v1 := hi61 >>> P
    (∀ b < 8, v0.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (p2ByteOff j.val + b)) 8) ∧
    (∀ b < 4, v1.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (p2ByteOff j.val + 8 + b)) 8) ∧
    ((hi61 <<< 8) >>> (P + 40) =
      BitVec.ofNat 64 (((p2AllMid sig).zeroExtend 1536).extractLsb' (p2BitOff j.val) (24 - P)).toNat) ∧
    ((hi61 <<< 8) >>> (P + 40)).toNat < 2 ^ 24 := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hP_rng : 11 ≤ p2CarryP j.val ∧ p2CarryP j.val ≤ 16 := by
    rcases p2CarryP_cases j.val hj hcp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hbo1 : 2025 ≤ p2ByteOff j.val := p2ByteOff_lo j.val hj
  have hbo2 : p2ByteOff j.val + 12 ≤ 2603 := by have := p2ByteOff_le j.val hj; rwa [if_neg hcp] at this
  have hmo1 : 135 ≤ p2BitOff j.val := p2BitOff_lo j.val hj
  have hmo2 : p2BitOff j.val + (24 - p2CarryP j.val) ≤ 475 := by
    have := p2BitOff_le j.val hj; rwa [if_neg hcp] at this
  obtain ⟨hlo, hmid⟩ := encodeMerkle_region_carried sig j hcp
  set P := p2CarryP j.val
  set lo64 := (sigMerkleNode sig j).1
  set hi61 := (sigMerkleNode sig j).2.1.zeroExtend 64
  set v0 := (lo64 >>> P) ||| (hi61 <<< (64 - P))
  set v1 := hi61 >>> P
  have hv_mid : (hi61 <<< 8) >>> (P + 40) =
      BitVec.ofNat 64 (((p2AllMid sig).zeroExtend 1536).extractLsb' (p2BitOff j.val) (24 - P)).toNat := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [bv_shl_shr_getLsbD _ 8 (P + 40) bit (by decide) (by omega) (by omega) hbit, BitVec.getLsbD_ofNat]
    simp only [hbit, decide_true, Bool.true_and]
    by_cases hlt : bit < 24 - P
    · have h1 := congrArg (fun v : BitVec (24 - P) => v.getLsbD bit) hmid
      simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and] at h1
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp only [hlt, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, BitVec.zeroExtend,
        show p2BitOff j.val + bit < 1536 by omega, show P + 40 + bit < 64 by omega,
        show P + 40 + bit - 8 < 64 by omega, show P + 40 + bit - 8 < 61 by omega, hi61]
      unfold p2AllMid
      simp only [BitVec.getLsbD_append, show 1 * N_CHAIN = 135 from rfl,
        show ¬ (p2BitOff j.val + bit < 135) by omega, show p2BitOff j.val + bit < 475 by omega, ↓reduceIte]
      rw [show p2BitOff j.val + bit - 135 = p2BitOff j.val - 135 + bit by omega, h1]
      simp only [carriedMid', hiMid, carriedMid, nodeM125, BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and,
        show bit < 3 + (24 - P) by omega, BitVec.getLsbD_append, show ¬ (P + 96 + (0 + bit) < 64) by omega, ↓reduceIte]
      rw [show P + 40 + bit - 8 = P + 96 + (0 + bit) - 64 by omega]; simp [show 0 + bit < 5 + (24 - P) by omega]; intro; omega
    · have hf : (((p2AllMid sig).zeroExtend 1536).extractLsb' (p2BitOff j.val) (24 - P)).toNat.testBit bit = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      rw [hf]
      simp only [show ¬ (P + 40 + bit < 64) by omega, decide_false, Bool.false_and]
  refine ⟨fun b hb => ?_, fun b hb => ?_, hv_mid, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 96 => v.getLsbD (8 * b + bit)) hlo
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, show 8 * b + bit < 96 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show ¬ (8 * (p2ByteOff j.val + b) + bit < 16200) by omega,
      show 8 * (p2ByteOff j.val + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (p2ByteOff j.val + b) + bit - 16200 = 8 * (p2ByteOff j.val - 2025) + (8 * b + bit) by omega, h1]
    simp only [v0, lo64, hi61, carriedLo96, nodeM125, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append, show 8 * b + bit < 96 by omega, show 8 * b + bit < 64 by omega, decide_true, Bool.true_and]
    by_cases hlt : 8 * b + bit < 64 - P
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        show P + (8 * b + bit) < 64 by omega, ↓reduceIte]
    · have hge : ¬ (P + (8 * b + bit) < 64) := by omega
      have hloF : (sigMerkleNode sig j).1.getLsbD (P + (8 * b + bit)) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (sigMerkleNode sig j).1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      simp only [hlt, hge, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte,
        show 8 * b + bit - (64 - P) < 64 by omega, decide_true]
      rw [hloF, Bool.false_or]
      congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 96 => v.getLsbD (64 + 8 * b + bit)) hlo
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, show 64 + 8 * b + bit < 96 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show ¬ (8 * (p2ByteOff j.val + 8 + b) + bit < 16200) by omega,
      show 8 * (p2ByteOff j.val + 8 + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (p2ByteOff j.val + 8 + b) + bit - 16200 = 8 * (p2ByteOff j.val - 2025) + (64 + 8 * b + bit) by omega, h1]
    simp only [v1, hi61, carriedLo96, nodeM125, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show 64 + 8 * b + bit < 96 by omega, show ¬ (P + (64 + 8 * b + bit) < 64) by omega,
      show P + (8 * b + bit) < 64 by omega, show P + (8 * b + bit) < 61 by omega, decide_true, Bool.true_and, ↓reduceIte]
    congr 1; omega
  · rw [hv_mid, bv_ofNat_toNat_of_lt (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))


/-! ### Symbolic Blocks for `SG_CODE_pack_sig2[0..99]` -/

private def p2BlkProl : List (BitVec 32) := SG_CODE_pack_sig2.take 11
private def p2BlkMZ : List (BitVec 32) := (SG_CODE_pack_sig2.drop 11).take 3
private def p2BlkCInit : List (BitVec 32) := (SG_CODE_pack_sig2.drop 14).take 5
private def p2BlkC1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 19).take 3
private def p2BlkC2 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 23).take 4
private def p2BlkC3 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 28).take 3
private def p2BlkC4 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 32).take 5
private def p2BlkMInit : List (BitVec 32) := (SG_CODE_pack_sig2.drop 37).take 2
private def p2BlkChk5 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 39).take 3
private def p2BlkChk15 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 42).take 3
private def p2BlkChk25 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 45).take 3
private def p2BlkChk34 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 48).take 3
private def p2BlkChk41 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 51).take 3
private def p2BlkMU1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 54).take 3
private def p2BlkMU2 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 58).take 4
private def p2BlkMU3 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 63).take 3
private def p2BlkMU4 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 67).take 3
private def p2BlkMC1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 70).take 12
private def p2BlkMC2 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 83).take 3
private def p2BlkMC3 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 87).take 5
private def p2BlkMC4 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 93).take 4
private def p2BlkMNext : List (BitVec 32) := (SG_CODE_pack_sig2.drop 97).take 3

shrincs_block p2SymProl := symRun {} p2BlkProl 0x1000#64 16
shrincs_block p2SymMZ := symRun {} p2BlkMZ 0x1000#64 6
shrincs_block p2SymCInit := symRun {} p2BlkCInit 0x1000#64 8
shrincs_block p2SymC1 := symRun {} p2BlkC1 0x1000#64 6
shrincs_block p2SymC2 := symRun {} p2BlkC2 0x1000#64 8
shrincs_block p2SymC3 := symRun {} p2BlkC3 0x1000#64 6
shrincs_block p2SymC4 := symRun {} p2BlkC4 0x1000#64 8
shrincs_block p2SymMInit := symRun {} p2BlkMInit 0x1000#64 5
shrincs_block p2SymChk5 := symRun {} p2BlkChk5 0x1000#64 6
shrincs_block p2SymChk15 := symRun {} p2BlkChk15 0x1000#64 6
shrincs_block p2SymChk25 := symRun {} p2BlkChk25 0x1000#64 6
shrincs_block p2SymChk34 := symRun {} p2BlkChk34 0x1000#64 6
shrincs_block p2SymChk41 := symRun {} p2BlkChk41 0x1000#64 6
shrincs_block p2SymMU1 := symRun {} p2BlkMU1 0x1000#64 6
shrincs_block p2SymMU2 := symRun {} p2BlkMU2 0x1000#64 8
shrincs_block p2SymMU3 := symRun {} p2BlkMU3 0x1000#64 6
shrincs_block p2SymMU4 := symRun {} p2BlkMU4 0x1000#64 6
shrincs_block p2SymMC1 := symRun {} p2BlkMC1 0x1000#64 16
shrincs_block p2SymMC2 := symRun {} p2BlkMC2 0x1000#64 6
shrincs_block p2SymMC3 := symRun {} p2BlkMC3 0x1000#64 8
shrincs_block p2SymMC4 := symRun {} p2BlkMC4 0x1000#64 8
shrincs_block p2SymMNext := symRun {} p2BlkMNext 0x1000#64 6

private theorem p2IndepProl : allPcIndep p2BlkProl = true := by decide
private theorem p2IndepMZ : allPcIndep p2BlkMZ = true := by decide
private theorem p2IndepCInit : allPcIndep p2BlkCInit = true := by decide
private theorem p2IndepC1 : allPcIndep p2BlkC1 = true := by decide
private theorem p2IndepC2 : allPcIndep p2BlkC2 = true := by decide
private theorem p2IndepC3 : allPcIndep p2BlkC3 = true := by decide
private theorem p2IndepC4 : allPcIndep p2BlkC4 = true := by decide
private theorem p2IndepMInit : allPcIndep p2BlkMInit = true := by decide
private theorem p2IndepChk5 : allPcIndep p2BlkChk5 = true := by decide
private theorem p2IndepChk15 : allPcIndep p2BlkChk15 = true := by decide
private theorem p2IndepChk25 : allPcIndep p2BlkChk25 = true := by decide
private theorem p2IndepChk34 : allPcIndep p2BlkChk34 = true := by decide
private theorem p2IndepChk41 : allPcIndep p2BlkChk41 = true := by decide
private theorem p2IndepMU1 : allPcIndep p2BlkMU1 = true := by decide
private theorem p2IndepMU2 : allPcIndep p2BlkMU2 = true := by decide
private theorem p2IndepMU3 : allPcIndep p2BlkMU3 = true := by decide
private theorem p2IndepMU4 : allPcIndep p2BlkMU4 = true := by decide
private theorem p2IndepMC1 : allPcIndep p2BlkMC1 = true := by decide
private theorem p2IndepMC2 : allPcIndep p2BlkMC2 = true := by decide
private theorem p2IndepMC3 : allPcIndep p2BlkMC3 = true := by decide
private theorem p2IndepMC4 : allPcIndep p2BlkMC4 = true := by decide
private theorem p2IndepMNext : allPcIndep p2BlkMNext = true := by decide

private theorem p2MemNilCInit : p2SymCInit.res.st.mem = [] := rfl
private theorem p2MemNilC1 : p2SymC1.res.st.mem = [] := rfl
private theorem p2MemNilC2 : p2SymC2.res.st.mem = [] := rfl
private theorem p2MemNilC3 : p2SymC3.res.st.mem = [] := rfl
private theorem p2MemNilC4 : p2SymC4.res.st.mem = [] := rfl
private theorem p2MemNilMInit : p2SymMInit.res.st.mem = [] := rfl
private theorem p2MemNilChk5 : p2SymChk5.res.st.mem = [] := rfl
private theorem p2MemNilChk15 : p2SymChk15.res.st.mem = [] := rfl
private theorem p2MemNilChk25 : p2SymChk25.res.st.mem = [] := rfl
private theorem p2MemNilChk34 : p2SymChk34.res.st.mem = [] := rfl
private theorem p2MemNilChk41 : p2SymChk41.res.st.mem = [] := rfl
private theorem p2MemNilMU1 : p2SymMU1.res.st.mem = [] := rfl
private theorem p2MemNilMU2 : p2SymMU2.res.st.mem = [] := rfl
private theorem p2MemNilMU3 : p2SymMU3.res.st.mem = [] := rfl
private theorem p2MemNilMU4 : p2SymMU4.res.st.mem = [] := rfl
private theorem p2MemNilMC2 : p2SymMC2.res.st.mem = [] := rfl
private theorem p2MemNilMC3 : p2SymMC3.res.st.mem = [] := rfl
private theorem p2MemNilMC4 : p2SymMC4.res.st.mem = [] := rfl
private theorem p2MemNilMNext : p2SymMNext.res.st.mem = [] := rfl

/-! ### `p2_mid_zero` (`[11..13]`) -/

private theorem p2_mid_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 14) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x5 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_MIDBUF + 112#64 →
      ∃ t,
        Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 14) ∧
        (∀ k : Nat, i ≤ k → k < 14 → t.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 112)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6
    have hi_lt : i < 14 := by omega
    have hobl : p2SymMZ.res.obligs s := by
      simp only [Result.obligs, p2SymMZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc p2SymMZ p2IndepMZ (p2Sub 11 3 p2BlkMZ rfl (by decide)) s hpc hobl
    set s1 := p2SymMZ.res.st.toState s (p2SymMZ.res.pc.eval s + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1)) (by simp)
      simp only [p2SymMZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_z : s1.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i)) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp only [p2SymMZ.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero, ↓reduceIte]
    have hnext : ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
    have hcmp : (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_MIDBUF + 112#64) = decide (i + 1 < 14) := by
      rw [hnext, bv_ult_eq]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 14 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 14) := by
        rw [hs1, SymState.toState_pc]; simp only [p2SymMZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 14) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s1, Steps.of_eq hst (by simp [p2SymMZ.res]) (by simp [p2SymMZ.res]), hs1_pc, ?_, hreg1, ?_⟩
      · intro k hk1 hk2; have hkEq : k = i := by omega
        subst hkEq; exact hs1_z
      · exact hmem1.mono (fun a ha rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 112) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 11) := by
        rw [hs1, SymState.toState_pc]; simp only [p2SymMZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 14 by omega, decide_true, ↓reduceIte]; decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [p2SymMZ.res, RegFile.get, E.eval, BinOp.eval, h5, hnext])
          (by rw [hreg1 .x6 (by decide), h6])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [p2SymMZ.res]; omega) (by simp [p2SymMZ.res]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : i + 1 ≤ k
        · exact htz k hgt hk2
        · have hkEq : k = i := by omega
          subst hkEq
          rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hs1_z
      · refine (hmem1.mono ?_).trans (hmemT.mono ?_) <;>
          (intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 112) (by simp); omega)

/-! ### `p2_chain_loop` (`[19..36]`) -/

private theorem p2_chain_loop (sig : Sig) (M0 : BitVec 1536) :
    ∀ (rem i : Nat) (_hi : i + rem = N_CHAIN) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 19) →
      SigInMem s sig →
      MidBufHolds s (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (1 * i))) →
      (∀ k < 15 * i, s.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = BitVec.ofNat 64 N_CHAIN →
      s.getReg .x20 = BitVec.ofNat 64 (1 * i) →
      ∃ t,
        Steps signImage s (119 * rem) (119 * rem) t ∧
        t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 37) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2025) ∧
        t.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * N_CHAIN) ∧
        t.getReg .x20 = BitVec.ofNat 64 135 ∧
        MidBufHolds t (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 135)) ∧
        (∀ k < 2025, t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x20, .x21, .x28, .x29] s t ∧
        MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hsig hmid hbytes h8 h9 h18 h19 h20
    have hi_lt : i < N_CHAIN := by omega
    have hi136 : i < 135 := hi_lt
    have hcn := hsig.1 ⟨i, hi_lt⟩
    obtain ⟨hec_lo, hec_hi, hec_mid⟩ := encodeSig_chain_lo sig ⟨i, hi_lt⟩
    -- `[19..21]` + JAL `store_le_bytes` (8 B)
    have hobl1 : p2SymC1.res.obligs s := by
      simp only [Result.obligs, p2SymC1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst1 := symRun_reloc p2SymC1 p2IndepC1 (p2Sub 19 3 p2BlkC1 rfl (by decide)) s hpc hobl1
    set s1 := p2SymC1.res.st.toState s (p2SymC1.res.pc.eval s + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 22) := by
      rw [hs1, SymState.toState_pc]; simp only [p2SymC1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil p2MemNilC1 s _
    have hfj1 : fetch signImage s1 = some (.base (.JAL .x1 (-4932#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig2 22 0xcbdfe0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ1 := Steps.of_jal_ra hfj1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-4932#21)) with hs2
    obtain ⟨s3, hstS1, hs3_pc, hs3_b, hs3_bout, hs3_mout, hregS1⟩ :=
      storeLeBytes_spec codeAt_SG_store_le_bytes s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide)
        (BitVec.ofNat 64 (80 + 15 * i)) (sigChainNode sig ⟨i, hi_lt⟩).1 8 (by decide) (by decide)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymC1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymC1.res, RegFile.get, E.eval, Addr.eval, h9, hcn.1])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymC1.res, RegFile.get, E.eval])
    have hs3_pc' : s3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 23) := by
      rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; decide
    have hmem03 : MemEqOutside [(80, 2952)] s s3 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      rw [hs3_mout a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hs2, jal_getMem, hmem1]
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) := by
      rw [hregS1 .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := by
      rw [hregS1 .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x9 (by decide), h9]
    -- `[23..26]` + JAL `store_le_bytes` (7 B)
    have hobl2 : p2SymC2.res.obligs s3 := by
      simp only [Result.obligs, p2SymC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst2 := symRun_reloc p2SymC2 p2IndepC2 (p2Sub 23 4 p2BlkC2 rfl (by decide)) s3 hs3_pc' hobl2
    set s4 := p2SymC2.res.st.toState s3 (p2SymC2.res.pc.eval s3 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 27) := by
      rw [hs4, SymState.toState_pc]; simp only [p2SymC2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x10, .x11, .x12, .x21] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil p2MemNilC2 s3 _
    have hs3_hi : s3.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64) = (sigChainNode sig ⟨i, hi_lt⟩).2.1.zeroExtend 64 := by
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
      rw [ha, hmem03 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
      exact hcn.2.1
    have hfj2 : fetch signImage s4 = some (.base (.JAL .x1 (-4952#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig2 27 0xca9fe0ef#32 rfl s4 hs4_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfj2
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (-4952#21)) with hs5
    obtain ⟨s6, hstS2, hs6_pc, hs6_b, hs6_bout, hs6_mout, hregS2⟩ :=
      storeLeBytes_spec codeAt_SG_store_le_bytes s5 (by change s4.pc + _ = _; rw [hs4_pc]; decide)
        (BitVec.ofNat 64 (80 + 15 * i + 8)) ((sigChainNode sig ⟨i, hi_lt⟩).2.1.zeroExtend 64) 7 (by decide) (by decide)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [p2SymC2.res, RegFile.get, E.eval, BinOp.eval, hs3_8]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp [p2SymC2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_9, hs3_hi])
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp [p2SymC2.res, RegFile.get, E.eval])
    have hs6_pc' : s6.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 28) := by
      rw [hs6_pc, hs5, jal_getReg_x1, hs4_pc]; decide
    have hmem06 : MemEqOutside [(80, 2952)] s s6 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      rw [hs6_mout a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hs5, jal_getMem, hmem2, hmem03 a ha]
    have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (1 * i) := by
      rw [hregS2 .x20 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x20 (by decide),
        hregS1 .x20 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x20 (by decide), h20]
    have hs6_21 : s6.getReg .x21 = (sigChainNode sig ⟨i, hi_lt⟩).2.1.zeroExtend 64 := by
      rw [hregS2 .x21 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
      simp [p2SymC2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_9, hs3_hi]
    -- `[28..30]` + JAL `bit_put`
    have hst3 := symRun_reloc p2SymC3 p2IndepC3 (p2Sub 28 3 p2BlkC3 rfl (by decide)) s6 hs6_pc'
      (by simp [Result.obligs, p2SymC3.res, Oblig.all])
    set s7 := p2SymC3.res.st.toState s6 (p2SymC3.res.pc.eval s6 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs7
    have hs7_pc : s7.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 31) := by
      rw [hs7, SymState.toState_pc]; simp only [p2SymC3.res, E.eval]; decide
    have hreg3 : RegsPreserved [.x10, .x11] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmem3 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil p2MemNilC3 s6 _
    have hfj3 : fetch signImage s7 = some (.base (.JAL .x1 (-5056#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig2 31 0xc41fe0ef#32 rfl s7 hs7_pc]; rfl
    have hstJ3 := Steps.of_jal_ra hfj3
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-5056#21)) with hs8
    have hmid8 : MidBufHolds s8 (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (1 * i))) := fun k hk => by
      have h1 : s8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hs8, jal_getMem, hmem3]
      rw [h1, hmem06.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; right
          simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
      exact hmid k hk
    set midVal : Word := BitVec.ofNat 64 (((p2AllMid sig).zeroExtend 1536).extractLsb' (1 * i) 1).toNat
    have hmidVal_lt : midVal.toNat < 2 ^ 24 := by
      rw [bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))]
      exact lt_trans (BitVec.isLt _) (by decide)
    obtain ⟨s9, hstBP, hs9_pc, hs9_mid, hregBP, hs9_bout, hs9_mout⟩ :=
      bitPut_spec codeAt_SG_bit_put s8 (by change s7.pc + _ = _; rw [hs7_pc]; decide)
        (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (1 * i))) hmid8
        (1 * i) (by omega) midVal hmidVal_lt
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]; simp [p2SymC3.res, RegFile.get, E.eval, hs6_20])
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [p2SymC3.res, RegFile.get, E.eval, BinOp.eval, hs6_21, show (7#64 : Word).toNat % 64 = 7 from rfl,
              show (63#64 : Word).toNat % 64 = 63 from rfl]
            exact hec_mid)
    have hs9_pc' : s9.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 32) := by
      rw [hs9_pc, hs8, jal_getReg_x1, hs7_pc]; decide
    -- `[32..36]` loop advance
    have hst4 := symRun_reloc p2SymC4 p2IndepC4 (p2Sub 32 5 p2BlkC4 rfl (by decide)) s9 hs9_pc'
      (by simp [Result.obligs, p2SymC4.res, Oblig.all])
    set s10 := p2SymC4.res.st.toState s9 (p2SymC4.res.pc.eval s9 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs10
    have hreg4 : RegsPreserved [.x8, .x9, .x18, .x20] s9 s10 := SymState.regsPreserved (by decide) s9 _
    have hmem4 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil p2MemNilC4 s9 _
    have hreg09 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x21, .x28, .x29] s s9 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregBP r (fun hm => hr (reg_mem_of_subset rfl hm)), hs8, jal_getReg_ne _ _ _ hr1,
        hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregS2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs5, jal_getReg_ne _ _ _ hr1,
        hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregS1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, jal_getReg_ne _ _ _ hr1,
        hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hreg010 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x20, .x21, .x28, .x29] s s10 :=
      hreg09.trans hreg4 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem010 : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s s10 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
      rw [hmem4, hs9_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
        hs8, jal_getMem, hmem3, hmem06 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0)]
    have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 (80 + 15 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [p2SymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x8 (by decide), h8]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hs10_9 : s10.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [p2SymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x9 (by decide), h9]
      apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
    have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 (1 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [p2SymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x20 (by decide), h20]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
    have hs10_mid : MidBufHolds s10 (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (1 * (i + 1)))) := fun k hk => by
      have h1 : s10.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s9.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmem4]
      rw [h1, hs9_mid k hk]
      have hvalTo : midVal.toNat = (((p2AllMid sig).zeroExtend 1536).extractLsb' (1 * i) 1).toNat :=
        bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))
      rw [hvalTo, BitVec.or_assoc, maskLow1536_or_extract _ (1 * i) 1 (by omega), show 1 * i + 1 = 1 * (i + 1) by omega]
    have hs10_bytes : ∀ k < 15 * (i + 1), s10.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := fun k hk => by
      have h1 : s10.getByte (BitVec.ofNat 64 (80 + k)) = s6.getByte (BitVec.ofNat 64 (80 + k)) := by
        have ha : s10.getByte (BitVec.ofNat 64 (80 + k)) = s9.getByte (BitVec.ofNat 64 (80 + k)) := by
          unfold MachineState.getByte; rw [hmem4]
        rw [ha, hs9_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_MIDBUF]; omega)]
        unfold MachineState.getByte; rw [hs8, jal_getMem, hmem3]
      rw [h1]
      by_cases hprev : k < 15 * i
      · rw [hs6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have h2 : s5.getByte (BitVec.ofNat 64 (80 + k)) = s3.getByte (BitVec.ofNat 64 (80 + k)) := by
          unfold MachineState.getByte; rw [hs5, jal_getMem, hmem2]
        rw [h2, hs3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have h3 : s2.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) := by
          unfold MachineState.getByte; rw [hs2, jal_getMem, hmem1]
        rw [h3, hbytes k hprev]
      · by_cases hlo8 : k < 15 * i + 8
        · set b := k - 15 * i
          have hb : b < 8 := by omega
          have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + 15 * i) + BitVec.ofNat 64 b := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          rw [hs6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have h2 : s5.getByte (BitVec.ofNat 64 (80 + k)) = s3.getByte (BitVec.ofNat 64 (80 + k)) := by
            unfold MachineState.getByte; rw [hs5, jal_getMem, hmem2]
          rw [h2, haddr, hs3_b b hb, hec_lo b hb, show 15 * i + b = k by omega]
        · set b := k - (15 * i + 8)
          have hb : b < 7 := by omega
          have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + 15 * i + 8) + BitVec.ofNat 64 b := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          rw [haddr, hs6_b b hb, hec_hi b hb, show 15 * i + 8 + b = k by omega]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 N_CHAIN) = decide (i + 1 < N_CHAIN) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst010 : Steps signImage s 119 119 s10 :=
      Steps.of_eq (((((((((hst1.trans hstJ1).trans hstS1).trans hst2).trans hstJ2).trans hstS2).trans hst3).trans hstJ3).trans hstBP).trans hst4)
        (by simp [p2SymC1.res, p2SymC2.res, p2SymC3.res, p2SymC4.res])
        (by simp [p2SymC1.res, p2SymC2.res, p2SymC3.res, p2SymC4.res])
    cases m with
    | zero =>
      have hs10_pc : s10.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 37) := by
        rw [hs10, SymState.toState_pc]; simp only [p2SymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg09 .x18 (by decide), hreg09 .x19 (by decide), h18, h19, hcmp,
          show ¬ (i + 1 < N_CHAIN) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hiEq : i + 1 = N_CHAIN := by omega
      refine ⟨s10, by simpa using hst010, hs10_pc,
        by rw [hs10_8, hiEq]; rfl, by rw [hs10_9, hiEq], by rw [hs10_20, hiEq]; rfl,
        by rw [show 135 = 1 * (i + 1) by unfold N_CHAIN at hiEq; omega]; exact hs10_mid,
        by intro k hk; exact hs10_bytes k (by unfold N_CHAIN at hiEq; omega), hreg010, hmem010⟩
    | succ m' =>
      have hs10_pc : s10.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 19) := by
        rw [hs10, SymState.toState_pc]; simp only [p2SymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg09 .x18 (by decide), hreg09 .x19 (by decide), h18, h19, hcmp,
          show i + 1 < N_CHAIN by omega, decide_true, ↓reduceIte]; decide
      have hsig10 : SigInMem s10 sig := SigInMem.of_memEqOutside hsig hmem010 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> decide)
      obtain ⟨t, hstT, htpc, ht8, ht9, ht20, htmid, htbytes, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s10 hs10_pc hsig10 hs10_mid hs10_bytes hs10_8 hs10_9
          (by rw [hs10, SymState.toState_getReg]; simp only [p2SymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x18 (by decide), h18, bv_ofNat_add])
          (by rw [hreg010 .x19 (by decide), h19]) hs10_20
      refine ⟨t, Steps.of_eq (hst010.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ht20, htmid, htbytes,
        hreg010.trans hregT (fun _ h => h) (fun _ h => h), hmem010.trans hmemT⟩


/-! ### `p2_merkle_dispatch` (`[39..53]`) -/

private theorem bv_beq_ofNat_small (j c : Nat) (hj : j < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 j == BitVec.ofNat 64 c) = decide (j = c) := by
  by_cases h : j = c
  · subst h; simp
  · have hb : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 c := fun heq => h (by
      have := congrArg BitVec.toNat heq; rwa [bv_ofNat_toNat_of_lt hj, bv_ofNat_toNat_of_lt hc] at this)
    simp [h, hb]

private theorem p2_merkle_dispatch (j : Nat) (hj : j < N_MERKLE) (s : MachineState)
    (hpc : s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 39))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ st t,
      st ≤ 15 ∧
      Steps signImage s st st t ∧
      t.pc = (if p2CarryP j = 0 then SG_P2_BASE + BitVec.ofNat 64 (4 * 54)
              else SG_P2_BASE + BitVec.ofNat 64 (4 * 70)) ∧
      (p2CarryP j ≠ 0 → t.getReg .x21 = BitVec.ofNat 64 (p2CarryP j)) ∧
      RegsPreserved [.x5, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj42 : j < 42 := hj
  have hbeq : ∀ c : Nat, c < 42 → (BitVec.ofNat 64 j == BitVec.ofNat 64 c) = decide (j = c) :=
    fun c hc => bv_beq_ofNat_small j c (by omega) (by omega)
  -- `[39..41]` (`j = 5`, `P = 15`)
  have hst1 := symRun_reloc p2SymChk5 p2IndepChk5 (p2Sub 39 3 p2BlkChk5 rfl (by decide)) s hpc
    (by simp [Result.obligs, p2SymChk5.res, Oblig.all])
  set s1 := p2SymChk5.res.st.toState s (p2SymChk5.res.pc.eval s + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x5, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil p2MemNilChk5 s _
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg1 .x18 (by decide), h18]
  by_cases h5 : j = 5
  · subst h5
    refine ⟨3, s1, by decide, Steps.of_eq hst1 (by simp [p2SymChk5.res]) (by simp [p2SymChk5.res]),
      by rw [hs1, SymState.toState_pc]; simp only [p2SymChk5.res, E.eval, CmpOp.eval, h18]; decide,
      fun _ => by rw [hs1, SymState.toState_getReg]; simp only [p2SymChk5.res, RegFile.get, E.eval]; decide,
      hreg1, hmem1⟩
  have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 42) := by
    rw [hs1, SymState.toState_pc]
    simp only [p2SymChk5.res, E.eval, CmpOp.eval, h18, hbeq 5 (by decide), decide_eq_false h5,
      Bool.false_eq_true, ↓reduceIte]; decide
  -- `[42..44]` (`j = 15`, `P = 15`)
  have hst2 := symRun_reloc p2SymChk15 p2IndepChk15 (p2Sub 42 3 p2BlkChk15 rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, p2SymChk15.res, Oblig.all])
  set s2 := p2SymChk15.res.st.toState s1 (p2SymChk15.res.pc.eval s1 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x5, .x21] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil p2MemNilChk15 s1 _
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg2 .x18 (by decide), hs1_18]
  have hreg02 : RegsPreserved [.x5, .x21] s s2 := hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)
  by_cases h15 : j = 15
  · subst h15
    refine ⟨6, s2, by decide, Steps.of_eq (hst1.trans hst2) (by simp [p2SymChk5.res, p2SymChk15.res]) (by simp [p2SymChk5.res, p2SymChk15.res]),
      by rw [hs2, SymState.toState_pc]; simp only [p2SymChk15.res, E.eval, CmpOp.eval, hs1_18]; decide,
      fun _ => by rw [hs2, SymState.toState_getReg]; simp only [p2SymChk15.res, RegFile.get, E.eval]; decide,
      hreg02, fun a => (hmem2 a).trans (hmem1 a)⟩
  have hs2_pc : s2.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 45) := by
    rw [hs2, SymState.toState_pc]
    simp only [p2SymChk15.res, E.eval, CmpOp.eval, hs1_18, hbeq 15 (by decide), decide_eq_false h15,
      Bool.false_eq_true, ↓reduceIte]; decide
  -- `[45..47]` (`j = 25`, `P = 15`)
  have hst3 := symRun_reloc p2SymChk25 p2IndepChk25 (p2Sub 45 3 p2BlkChk25 rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, p2SymChk25.res, Oblig.all])
  set s3 := p2SymChk25.res.st.toState s2 (p2SymChk25.res.pc.eval s2 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hs3
  have hreg3 : RegsPreserved [.x5, .x21] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil p2MemNilChk25 s2 _
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg3 .x18 (by decide), hs2_18]
  have hreg03 : RegsPreserved [.x5, .x21] s s3 := hreg02.trans hreg3 (fun _ h => h) (fun _ h => h)
  by_cases h25 : j = 25
  · subst h25
    refine ⟨9, s3, by decide, Steps.of_eq ((hst1.trans hst2).trans hst3) (by simp [p2SymChk5.res, p2SymChk15.res, p2SymChk25.res]) (by simp [p2SymChk5.res, p2SymChk15.res, p2SymChk25.res]),
      by rw [hs3, SymState.toState_pc]; simp only [p2SymChk25.res, E.eval, CmpOp.eval, hs2_18]; decide,
      fun _ => by rw [hs3, SymState.toState_getReg]; simp only [p2SymChk25.res, RegFile.get, E.eval]; decide,
      hreg03, fun a => ((hmem3 a).trans (hmem2 a)).trans (hmem1 a)⟩
  have hs3_pc : s3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 48) := by
    rw [hs3, SymState.toState_pc]
    simp only [p2SymChk25.res, E.eval, CmpOp.eval, hs2_18, hbeq 25 (by decide), decide_eq_false h25,
      Bool.false_eq_true, ↓reduceIte]; decide
  -- `[48..50]` (`j = 34`, `P = 15`)
  have hst4 := symRun_reloc p2SymChk34 p2IndepChk34 (p2Sub 48 3 p2BlkChk34 rfl (by decide)) s3 hs3_pc
    (by simp [Result.obligs, p2SymChk34.res, Oblig.all])
  set s4 := p2SymChk34.res.st.toState s3 (p2SymChk34.res.pc.eval s3 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with hs4
  have hreg4 : RegsPreserved [.x5, .x21] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil p2MemNilChk34 s3 _
  have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg4 .x18 (by decide), hs3_18]
  have hreg04 : RegsPreserved [.x5, .x21] s s4 := hreg03.trans hreg4 (fun _ h => h) (fun _ h => h)
  by_cases h34 : j = 34
  · subst h34
    refine ⟨12, s4, by decide, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4)
        (by simp [p2SymChk5.res, p2SymChk15.res, p2SymChk25.res, p2SymChk34.res])
        (by simp [p2SymChk5.res, p2SymChk15.res, p2SymChk25.res, p2SymChk34.res]),
      by rw [hs4, SymState.toState_pc]; simp only [p2SymChk34.res, E.eval, CmpOp.eval, hs3_18]; decide,
      fun _ => by rw [hs4, SymState.toState_getReg]; simp only [p2SymChk34.res, RegFile.get, E.eval]; decide,
      hreg04, fun a => (((hmem4 a).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
  have hs4_pc : s4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 51) := by
    rw [hs4, SymState.toState_pc]
    simp only [p2SymChk34.res, E.eval, CmpOp.eval, hs3_18, hbeq 34 (by decide), decide_eq_false h34,
      Bool.false_eq_true, ↓reduceIte]; decide
  -- `[51..53]` (`j = 41`, `P = 16`)
  have hst5 := symRun_reloc p2SymChk41 p2IndepChk41 (p2Sub 51 3 p2BlkChk41 rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, p2SymChk41.res, Oblig.all])
  set s5 := p2SymChk41.res.st.toState s4 (p2SymChk41.res.pc.eval s4 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hs5
  have hreg5 : RegsPreserved [.x5, .x21] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil p2MemNilChk41 s4 _
  have hreg05 : RegsPreserved [.x5, .x21] s s5 := hreg04.trans hreg5 (fun _ h => h) (fun _ h => h)
  have hst05 : Steps signImage s 15 15 s5 := Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5)
    (by simp [p2SymChk5.res, p2SymChk15.res, p2SymChk25.res, p2SymChk34.res, p2SymChk41.res])
    (by simp [p2SymChk5.res, p2SymChk15.res, p2SymChk25.res, p2SymChk34.res, p2SymChk41.res])
  have hmem05 : ∀ a, s5.getMem a = s.getMem a := fun a => ((((hmem5 a).trans (hmem4 a)).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)
  by_cases h41 : j = 41
  · subst h41
    refine ⟨15, s5, le_rfl, hst05,
      by rw [hs5, SymState.toState_pc]; simp only [p2SymChk41.res, E.eval, CmpOp.eval, hs4_18]; decide,
      fun _ => by rw [hs5, SymState.toState_getReg]; simp only [p2SymChk41.res, RegFile.get, E.eval]; decide,
      hreg05, hmem05⟩
  · have hcp0 : p2CarryP j = 0 := by unfold p2CarryP; simp [h5, h15, h25, h34, h41]
    refine ⟨15, s5, le_rfl, hst05, ?_, fun h => absurd hcp0 h, hreg05, hmem05⟩
    rw [hs5, SymState.toState_pc, if_pos hcp0]
    simp only [p2SymChk41.res, E.eval, CmpOp.eval, hs4_18, hbeq 41 (by decide), decide_eq_false h41,
      Bool.false_eq_true, ↓reduceIte]; decide


/-! ### `p2_merkle_loop` (`[39..99]`) -/

private theorem p2_merkle_loop (sig : Sig) (M0 : BitVec 1536) :
    ∀ (rem j : Nat) (_hj : j + rem = N_MERKLE) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 39) →
      s.getReg .x2 = P2_SP_FRAME →
      SigInMem s sig →
      MidBufHolds s (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff j))) →
      (∀ k < p2ByteOff j, s.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + p2ByteOff j) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 N_MERKLE →
      s.getReg .x20 = BitVec.ofNat 64 (p2BitOff j) →
      ∃ st t,
        st ≤ 150 * rem ∧
        Steps signImage s st st t ∧
        t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 100) ∧
        MidBufHolds t (M0 ||| (p2AllMid sig).zeroExtend 1536) ∧
        (∀ k < 2603, t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro j hj _ s hpc h2 hsig hmid hbytes h8 h9 h18 h19 h20
    have hj_lt : j < N_MERKLE := by omega
    have hj42 : j < 42 := hj_lt
    have hmn := hsig.2.1 ⟨j, hj_lt⟩
    obtain ⟨stD, sD, hstD_le, hstD, hsD_pc, hsD_21, hregD, hmemD⟩ :=
      p2_merkle_dispatch j hj_lt s hpc h18
    have hsD_2 : sD.getReg .x2 = P2_SP_FRAME := by rw [hregD .x2 (by decide), h2]
    have hsD_8 : sD.getReg .x8 = BitVec.ofNat 64 (80 + p2ByteOff j) := by rw [hregD .x8 (by decide), h8]
    have hsD_9 : sD.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregD .x9 (by decide), h9]
    have hsD_20 : sD.getReg .x20 = BitVec.ofNat 64 (p2BitOff j) := by rw [hregD .x20 (by decide), h20]
    have hmidD : MidBufHolds sD (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff j))) := fun k hk => by
      have h1 : sD.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmemD]
      rw [h1, hmid k hk]
    have hbytesD : ∀ k < p2ByteOff j, sD.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := fun k hk => by
      have h1 : sD.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [hmemD]
      rw [h1, hbytes k hk]
    have hbody : ∃ stB sB,
        stB ≤ 130 ∧
        Steps signImage sD stB stB sB ∧
        sB.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 97) ∧
        sB.getReg .x8 = BitVec.ofNat 64 (80 + p2ByteOff (j + 1)) ∧
        sB.getReg .x20 = BitVec.ofNat 64 (p2BitOff (j + 1)) ∧
        MidBufHolds sB (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff (j + 1)))) ∧
        (∀ k < p2ByteOff (j + 1), sB.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x20, .x21, .x28, .x29, .x30, .x31] sD sB ∧
        MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD sB := by
      by_cases hcp : p2CarryP j = 0
      · -- Uncarried `[54..69]`
        have hsD_pc' : sD.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hsD_pc, if_pos hcp]
        have hbo_le : p2ByteOff j + 14 ≤ 2603 := by have := p2ByteOff_le j hj42; rwa [if_pos hcp] at this
        have hmo_le : p2BitOff j + 8 ≤ 475 := by have := p2BitOff_le j hj42; rwa [if_pos hcp] at this
        obtain ⟨hem_lo, hem_hi, hem_mid⟩ := encodeSig_merkle_uncarried sig ⟨j, hj_lt⟩ hcp
        -- `[54..56]` + JAL `store_le_bytes` (8 B)
        have hoblU1 : p2SymMU1.res.obligs sD := by
          simp only [Result.obligs, p2SymMU1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsD_9, BitVec.add_zero]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU1 := symRun_reloc p2SymMU1 p2IndepMU1 (p2Sub 54 3 p2BlkMU1 rfl (by decide)) sD hsD_pc' hoblU1
        set u1 := p2SymMU1.res.st.toState sD (p2SymMU1.res.pc.eval sD + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hu1
        have hu1_pc : u1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 57) := by rw [hu1, SymState.toState_pc]; simp only [p2SymMU1.res, E.eval]; decide
        have hregU1 : RegsPreserved [.x10, .x11, .x12] sD u1 := SymState.regsPreserved (by decide) sD _
        have hmemU1 : ∀ a, u1.getMem a = sD.getMem a := SymState.memEq_of_nil p2MemNilMU1 sD _
        have hfjU1 : fetch signImage u1 = some (.base (.JAL .x1 (-5072#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig2 57 0xc31fe0ef#32 rfl u1 hu1_pc]; rfl
        have hstJU1 := Steps.of_jal_ra hfjU1
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-5072#21)) with hu2
        obtain ⟨u3, hstSU1, hu3_pc, hu3_b, hu3_bout, hu3_mout, hregSU1⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes u2 (by change u1.pc + _ = _; rw [hu1_pc]; decide)
            (BitVec.ofNat 64 (80 + p2ByteOff j)) (sigMerkleNode sig ⟨j, hj_lt⟩).1 8 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [p2SymMU1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [p2SymMU1.res, RegFile.get, E.eval, Addr.eval, hsD_9, hmemD, hmn.1])
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [p2SymMU1.res, RegFile.get, E.eval])
        have hu3_pc' : u3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 58) := by rw [hu3_pc, hu2, jal_getReg_x1, hu1_pc]; decide
        have hmem03 : MemEqOutside [(80, 2952)] sD u3 := fun a ha => by
          have h0 := ha (80, 2952) (by simp)
          rw [hu3_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hu2, jal_getMem, hmemU1]
        have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (80 + p2ByteOff j) := by
          rw [hregSU1 .x8 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x8 (by decide), hsD_8]
        have hu3_9 : u3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregSU1 .x9 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x9 (by decide), hsD_9]
        -- `[58..61]` + JAL `store_le_bytes` (6 B)
        have hoblU2 : p2SymMU2.res.obligs u3 := by
          simp only [Result.obligs, p2SymMU2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU2 := symRun_reloc p2SymMU2 p2IndepMU2 (p2Sub 58 4 p2BlkMU2 rfl (by decide)) u3 hu3_pc' hoblU2
        set u4 := p2SymMU2.res.st.toState u3 (p2SymMU2.res.pc.eval u3 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 58)) - 0x1000#64)) with hu4
        have hu4_pc : u4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 62) := by rw [hu4, SymState.toState_pc]; simp only [p2SymMU2.res, E.eval]; decide
        have hregU2 : RegsPreserved [.x10, .x11, .x12, .x21] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemU2 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil p2MemNilMU2 u3 _
        have hu3_hi : u3.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64) = (sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64 := by
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, hmem03 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemD, hmn.2.1]
        have hfjU2 : fetch signImage u4 = some (.base (.JAL .x1 (-5092#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig2 62 0xc1dfe0ef#32 rfl u4 hu4_pc]; rfl
        have hstJU2 := Steps.of_jal_ra hfjU2
        set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (-5092#21)) with hu5
        obtain ⟨u6, hstSU2, hu6_pc, hu6_b, hu6_bout, hu6_mout, hregSU2⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes u5 (by change u4.pc + _ = _; rw [hu4_pc]; decide)
            (BitVec.ofNat 64 (80 + p2ByteOff j + 8)) ((sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64) 6 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [p2SymMU2.res, RegFile.get, E.eval, BinOp.eval, hu3_8]
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp [p2SymMU2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3_9, hu3_hi])
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]; simp [p2SymMU2.res, RegFile.get, E.eval])
        have hu6_pc' : u6.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 63) := by rw [hu6_pc, hu5, jal_getReg_x1, hu4_pc]; decide
        have hmem06 : MemEqOutside [(80, 2952)] sD u6 := fun a ha => by
          have h0 := ha (80, 2952) (by simp)
          rw [hu6_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hu5, jal_getMem, hmemU2, hmem03 a ha]
        have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 (p2BitOff j) := by
          rw [hregSU2 .x20 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x20 (by decide),
            hregSU1 .x20 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x20 (by decide), hsD_20]
        have hu6_21 : u6.getReg .x21 = (sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64 := by
          rw [hregSU2 .x21 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
          simp [p2SymMU2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3_9, hu3_hi]
        -- `[63..65]` + JAL `bit_put`
        have hstU3 := symRun_reloc p2SymMU3 p2IndepMU3 (p2Sub 63 3 p2BlkMU3 rfl (by decide)) u6 hu6_pc'
          (by simp [Result.obligs, p2SymMU3.res, Oblig.all])
        set u7 := p2SymMU3.res.st.toState u6 (p2SymMU3.res.pc.eval u6 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 63)) - 0x1000#64)) with hu7
        have hu7_pc : u7.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 66) := by rw [hu7, SymState.toState_pc]; simp only [p2SymMU3.res, E.eval]; decide
        have hregU3 : RegsPreserved [.x10, .x11] u6 u7 := SymState.regsPreserved (by decide) u6 _
        have hmemU3 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil p2MemNilMU3 u6 _
        have hfjU3 : fetch signImage u7 = some (.base (.JAL .x1 (-5196#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig2 66 0xbb5fe0ef#32 rfl u7 hu7_pc]; rfl
        have hstJU3 := Steps.of_jal_ra hfjU3
        set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 (-5196#21)) with hu8
        have hmidU8 : MidBufHolds u8 (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff j))) := fun k hk => by
          have h1 : u8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = u6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hu8, jal_getMem, hmemU3]
          rw [h1, hmem06.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hmidD k hk
        set midVal : Word := BitVec.ofNat 64 (((p2AllMid sig).zeroExtend 1536).extractLsb' (p2BitOff j) 8).toNat
        have hmidVal_lt : midVal.toNat < 2 ^ 24 := by
          rw [bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))]; exact lt_trans (BitVec.isLt _) (by decide)
        obtain ⟨u9, hstBP, hu9_pc, hu9_mid, hregBP, hu9_bout, hu9_mout⟩ :=
          bitPut_spec codeAt_SG_bit_put u8 (by change u7.pc + _ = _; rw [hu7_pc]; decide)
            (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff j))) hmidU8
            (p2BitOff j) (by omega) midVal hmidVal_lt
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]; simp [p2SymMU3.res, RegFile.get, E.eval, hu6_20])
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [p2SymMU3.res, RegFile.get, E.eval, BinOp.eval, hu6_21, show (8#64 : Word).toNat % 64 = 8 from rfl,
                  show (56#64 : Word).toNat % 64 = 56 from rfl]
                exact hem_mid)
        have hu9_pc' : u9.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 67) := by rw [hu9_pc, hu8, jal_getReg_x1, hu7_pc]; decide
        -- `[67..69]` advance + jump to `[97]`
        have hstU4 := symRun_reloc p2SymMU4 p2IndepMU4 (p2Sub 67 3 p2BlkMU4 rfl (by decide)) u9 hu9_pc'
          (by simp [Result.obligs, p2SymMU4.res, Oblig.all])
        set u10 := p2SymMU4.res.st.toState u9 (p2SymMU4.res.pc.eval u9 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hu10
        have hregU4 : RegsPreserved [.x8, .x20] u9 u10 := SymState.regsPreserved (by decide) u9 _
        have hmemU4 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil p2MemNilMU4 u9 _
        have hreg09 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x21, .x28, .x29] sD u9 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregBP r (fun hm => hr (reg_mem_of_subset rfl hm)), hu8, jal_getReg_ne _ _ _ hr1,
            hregU3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSU2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu5, jal_getReg_ne _ _ _ hr1,
            hregU2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSU1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu2, jal_getReg_ne _ _ _ hr1,
            hregU1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        refine ⟨112, u10, by decide,
          Steps.of_eq (((((((((hstU1.trans hstJU1).trans hstSU1).trans hstU2).trans hstJU2).trans hstSU2).trans hstU3).trans hstJU3).trans hstBP).trans hstU4)
            (by simp [p2SymMU1.res, p2SymMU2.res, p2SymMU3.res, p2SymMU4.res])
            (by simp [p2SymMU1.res, p2SymMU2.res, p2SymMU3.res, p2SymMU4.res]),
          by rw [hu10, SymState.toState_pc]; simp only [p2SymMU4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_,
          hreg09.trans hregU4 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm), ?_⟩
        · rw [hu10, SymState.toState_getReg]; simp only [p2SymMU4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x8 (by decide), hsD_8]
          rw [p2ByteOff_succ j hj42, if_pos hcp]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        · rw [hu10, SymState.toState_getReg]; simp only [p2SymMU4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x20 (by decide), hsD_20]
          rw [p2BitOff_succ j hj42, if_pos hcp]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        · intro k hk
          have h1 : u10.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = u9.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hmemU4]
          rw [h1, hu9_mid k hk, p2BitOff_succ j hj42, if_pos hcp]
          have hvalTo : midVal.toNat = (((p2AllMid sig).zeroExtend 1536).extractLsb' (p2BitOff j) 8).toNat :=
            bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))
          rw [hvalTo, BitVec.or_assoc, maskLow1536_or_extract _ (p2BitOff j) 8 (by omega)]
        · intro k hk
          rw [p2ByteOff_succ j hj42, if_pos hcp] at hk
          have h1 : u10.getByte (BitVec.ofNat 64 (80 + k)) = u6.getByte (BitVec.ofNat 64 (80 + k)) := by
            have ha : u10.getByte (BitVec.ofNat 64 (80 + k)) = u9.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hmemU4]
            rw [ha, hu9_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_MIDBUF]; omega)]
            unfold MachineState.getByte; rw [hu8, jal_getMem, hmemU3]
          rw [h1]
          by_cases hprev : k < p2ByteOff j
          · rw [hu6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h2 : u5.getByte (BitVec.ofNat 64 (80 + k)) = u3.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hu5, jal_getMem, hmemU2]
            rw [h2, hu3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h3 : u2.getByte (BitVec.ofNat 64 (80 + k)) = sD.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hu2, jal_getMem, hmemU1]
            rw [h3, hbytesD k hprev]
          · by_cases hlo8 : k < p2ByteOff j + 8
            · set b := k - p2ByteOff j
              have hb : b < 8 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + p2ByteOff j) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [hu6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
              have h2 : u5.getByte (BitVec.ofNat 64 (80 + k)) = u3.getByte (BitVec.ofNat 64 (80 + k)) := by
                unfold MachineState.getByte; rw [hu5, jal_getMem, hmemU2]
              rw [h2, haddr, hu3_b b hb, hem_lo b hb, show p2ByteOff j + b = k by omega]
            · set b := k - (p2ByteOff j + 8)
              have hb : b < 6 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + p2ByteOff j + 8) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [haddr, hu6_b b hb, hem_hi b hb, show p2ByteOff j + 8 + b = k by omega]
        · intro a ha
          have h0 := ha (80, 2952) (by simp)
          have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
          rw [hmemU4, hu9_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hu8, jal_getMem, hmemU3, hmem06 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0)]
      · -- Carried `[70..96]`
        have hsD_pc' : sD.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 70) := by rw [hsD_pc, if_neg hcp]
        have hsD_21' := hsD_21 hcp
        have hP_rng : 11 ≤ p2CarryP j ∧ p2CarryP j ≤ 16 := by
          rcases p2CarryP_cases j hj42 hcp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        have hbo_le : p2ByteOff j + 12 ≤ 2603 := by have := p2ByteOff_le j hj42; rwa [if_neg hcp] at this
        have hmo_le : p2BitOff j + (24 - p2CarryP j) ≤ 475 := by
          have := p2BitOff_le j hj42; rwa [if_neg hcp] at this
        set P := p2CarryP j
        set lo64 := (sigMerkleNode sig ⟨j, hj_lt⟩).1
        set hi61 := (sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64
        set v0 := (lo64 >>> P) ||| (hi61 <<< (64 - P))
        set v1 := hi61 >>> P
        obtain ⟨hem_lo, hem_hi, hem_mid, hem_lt⟩ := encodeSig_merkle_carried sig ⟨j, hj_lt⟩ hcp
        have hPmod : (BitVec.ofNat 64 P).toNat % 64 = P := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        have h64Pmod : (64#64 - BitVec.ofNat 64 P).toNat % 64 = 64 - P := by
          rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
        have hP38mod : (BitVec.ofNat 64 P + 40#64).toNat % 64 = P + 40 := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
        -- `[70..81]` + JAL `store_le_bytes` (8 B)
        have hoblC1 : p2SymMC1.res.obligs sD := by
          simp only [Result.obligs, p2SymMC1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsD_9, hsD_2, BitVec.add_zero]
          refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, P2_SP_FRAME, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; try omega))
        have hstC1 := symRun_reloc p2SymMC1 p2IndepMC1 (p2Sub 70 12 p2BlkMC1 rfl (by decide)) sD hsD_pc' hoblC1
        set c1 := p2SymMC1.res.st.toState sD (p2SymMC1.res.pc.eval sD + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with hc1
        have hc1_pc : c1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hc1, SymState.toState_pc]; simp only [p2SymMC1.res, E.eval]; decide
        have hregC1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] sD c1 := SymState.regsPreserved (by decide) sD _
        have hmemC1 : MemEqOutside [(P2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c1 := by
          rw [hc1]; apply SymState.memEqOutside sD _
          intro kv hkv a ha
          have h0 := ha (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [p2SymMC1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hsD_2] at heq
          have := congrArg BitVec.toNat heq; simp only [P2_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hsD_hi : sD.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64) = hi61 := by
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, hmemD, hmn.2.1]
        have hc1_v1 : c1.getMem (P2_SP_FRAME + 56#64) = v1 := by
          rw [hc1, SymState.toState_getMem]
          simp only [p2SymMC1.res, memEval, Addr.eval, E.eval, BinOp.eval, hsD_2, hsD_9, hsD_21', ↓reduceIte, hsD_hi, hPmod]; rfl
        have hfjC1 : fetch signImage c1 = some (.base (.JAL .x1 (-5172#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig2 82 0xbcdfe0ef#32 rfl c1 hc1_pc]; rfl
        have hstJC1 := Steps.of_jal_ra hfjC1
        set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 (-5172#21)) with hc2
        obtain ⟨c3, hstSC1, hc3_pc, hc3_b, hc3_bout, hc3_mout, hregSC1⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes c2 (by change c1.pc + _ = _; rw [hc1_pc]; decide)
            (BitVec.ofNat 64 (80 + p2ByteOff j)) v0 8 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]; simp [p2SymMC1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp only [p2SymMC1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsD_9, hsD_21', BitVec.add_zero, hsD_hi, hmemD, hmn.1, hPmod, h64Pmod]; rfl)
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]; simp [p2SymMC1.res, RegFile.get, E.eval])
        have hc3_pc' : c3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 83) := by rw [hc3_pc, hc2, jal_getReg_x1, hc1_pc]; decide
        have hmem03 : MemEqOutside [(80, 2952), (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c3 := fun a ha => by
          have h0 := ha (80, 2952) (by simp); have h1 := ha (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          rw [hc3_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hc2, jal_getMem, hmemC1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1)]
        have hc3_2 : c3.getReg .x2 = P2_SP_FRAME := by
          rw [hregSC1 .x2 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x2 (by decide), hsD_2]
        have hc3_8 : c3.getReg .x8 = BitVec.ofNat 64 (80 + p2ByteOff j) := by
          rw [hregSC1 .x8 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x8 (by decide), hsD_8]
        have hc3_v1 : c3.getMem (P2_SP_FRAME + 56#64) = v1 := by
          rw [hc3_mout _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [P2_SP_FRAME]; omega),
            hc2, jal_getMem, hc1_v1]
        -- `[83..85]` + JAL `store_le_bytes` (4 B)
        have hoblC2 : p2SymMC2.res.obligs c3 := by
          simp only [Result.obligs, p2SymMC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc3_2]; decide
        have hstC2 := symRun_reloc p2SymMC2 p2IndepMC2 (p2Sub 83 3 p2BlkMC2 rfl (by decide)) c3 hc3_pc' hoblC2
        set c4 := p2SymMC2.res.st.toState c3 (p2SymMC2.res.pc.eval c3 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 83)) - 0x1000#64)) with hc4
        have hc4_pc : c4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 86) := by rw [hc4, SymState.toState_pc]; simp only [p2SymMC2.res, E.eval]; decide
        have hregC2 : RegsPreserved [.x10, .x11, .x12] c3 c4 := SymState.regsPreserved (by decide) c3 _
        have hmemC2 : ∀ a, c4.getMem a = c3.getMem a := SymState.memEq_of_nil p2MemNilMC2 c3 _
        have hfjC2 : fetch signImage c4 = some (.base (.JAL .x1 (-5188#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig2 86 0xbbdfe0ef#32 rfl c4 hc4_pc]; rfl
        have hstJC2 := Steps.of_jal_ra hfjC2
        set c5 := (c4.setReg .x1 (c4.pc + 4#64)).setPC (c4.pc + signExtend21 (-5188#21)) with hc5
        obtain ⟨c6, hstSC2, hc6_pc, hc6_b, hc6_bout, hc6_mout, hregSC2⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes c5 (by change c4.pc + _ = _; rw [hc4_pc]; decide)
            (BitVec.ofNat 64 (80 + p2ByteOff j + 8)) v1 4 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp only [p2SymMC2.res, RegFile.get, E.eval, BinOp.eval, hc3_8]
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp [p2SymMC2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hc3_2, hc3_v1])
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]; simp [p2SymMC2.res, RegFile.get, E.eval])
        have hc6_pc' : c6.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 87) := by rw [hc6_pc, hc5, jal_getReg_x1, hc4_pc]; decide
        have hmem06 : MemEqOutside [(80, 2952), (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c6 := fun a ha => by
          have h0 := ha (80, 2952) (by simp)
          rw [hc6_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hc5, jal_getMem, hmemC2, hmem03 a ha]
        have hc6_9 : c6.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregSC2 .x9 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x9 (by decide),
            hregSC1 .x9 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x9 (by decide), hsD_9]
        have hc6_20 : c6.getReg .x20 = BitVec.ofNat 64 (p2BitOff j) := by
          rw [hregSC2 .x20 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x20 (by decide),
            hregSC1 .x20 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x20 (by decide), hsD_20]
        have hc6_21 : c6.getReg .x21 = BitVec.ofNat 64 P := by
          rw [hregSC2 .x21 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x21 (by decide),
            hregSC1 .x21 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x21 (by decide), hsD_21']
        have hc6_hi : c6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64) = hi61 := by
          rw [hmem06 _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · right; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
            · left; simp [ADDR_NARR, N_CHAIN, P2_SP_FRAME, BitVec.toNat_add]; omega)]
          exact hsD_hi
        -- `[87..91]` + JAL `bit_put`
        have hoblC3 : p2SymMC3.res.obligs c6 := by
          simp only [Result.obligs, p2SymMC3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc6_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstC3 := symRun_reloc p2SymMC3 p2IndepMC3 (p2Sub 87 5 p2BlkMC3 rfl (by decide)) c6 hc6_pc' hoblC3
        set c7 := p2SymMC3.res.st.toState c6 (p2SymMC3.res.pc.eval c6 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 87)) - 0x1000#64)) with hc7
        have hc7_pc : c7.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hc7, SymState.toState_pc]; simp only [p2SymMC3.res, E.eval]; decide
        have hregC3 : RegsPreserved [.x6, .x7, .x10, .x11] c6 c7 := SymState.regsPreserved (by decide) c6 _
        have hmemC3 : ∀ a, c7.getMem a = c6.getMem a := SymState.memEq_of_nil p2MemNilMC3 c6 _
        have hfjC3 : fetch signImage c7 = some (.base (.JAL .x1 (-5300#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig2 92 0xb4dfe0ef#32 rfl c7 hc7_pc]; rfl
        have hstJC3 := Steps.of_jal_ra hfjC3
        set c8 := (c7.setReg .x1 (c7.pc + 4#64)).setPC (c7.pc + signExtend21 (-5300#21)) with hc8
        have hmidC8 : MidBufHolds c8 (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff j))) := fun k hk => by
          have h1 : c8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hc8, jal_getMem, hmemC3]
          rw [h1, hmem06.getByte (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl
              · right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
              · left; simp [ADDR_MIDBUF, P2_SP_FRAME, BitVec.toNat_add]; omega)]
          exact hmidD k hk
        obtain ⟨c9, hstBP, hc9_pc, hc9_mid, hregBP, hc9_bout, hc9_mout⟩ :=
          bitPut_spec codeAt_SG_bit_put c8 (by change c7.pc + _ = _; rw [hc7_pc]; decide)
            (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff j))) hmidC8
            (p2BitOff j) (by omega) ((hi61 <<< 8) >>> (P + 40)) hem_lt
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]; simp [p2SymMC3.res, RegFile.get, E.eval, hc6_20])
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp only [p2SymMC3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hc6_9, hc6_21, hc6_hi, hP38mod,
                  show (8#64 : Word).toNat % 64 = 8 from rfl])
        have hc9_pc' : c9.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 93) := by rw [hc9_pc, hc8, jal_getReg_x1, hc7_pc]; decide
        -- `[93..96]` advance
        have hstC4 := symRun_reloc p2SymMC4 p2IndepMC4 (p2Sub 93 4 p2BlkMC4 rfl (by decide)) c9 hc9_pc'
          (by simp [Result.obligs, p2SymMC4.res, Oblig.all])
        set c10 := p2SymMC4.res.st.toState c9 (p2SymMC4.res.pc.eval c9 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 93)) - 0x1000#64)) with hc10
        have hregC4 : RegsPreserved [.x5, .x8, .x20] c9 c10 := SymState.regsPreserved (by decide) c9 _
        have hmemC4 : ∀ a, c10.getMem a = c9.getMem a := SymState.memEq_of_nil p2MemNilMC4 c9 _
        have hreg09 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] sD c9 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregBP r (fun hm => hr (reg_mem_of_subset rfl hm)), hc8, jal_getReg_ne _ _ _ hr1,
            hregC3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSC2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc5, jal_getReg_ne _ _ _ hr1,
            hregC2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSC1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc2, jal_getReg_ne _ _ _ hr1,
            hregC1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        refine ⟨113, c10, by decide,
          Steps.of_eq (((((((((hstC1.trans hstJC1).trans hstSC1).trans hstC2).trans hstJC2).trans hstSC2).trans hstC3).trans hstJC3).trans hstBP).trans hstC4)
            (by simp [p2SymMC1.res, p2SymMC2.res, p2SymMC3.res, p2SymMC4.res])
            (by simp [p2SymMC1.res, p2SymMC2.res, p2SymMC3.res, p2SymMC4.res]),
          by rw [hc10, SymState.toState_pc]; simp only [p2SymMC4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_,
          hreg09.trans hregC4 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm), ?_⟩
        · rw [hc10, SymState.toState_getReg]; simp only [p2SymMC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x8 (by decide), hsD_8]
          rw [p2ByteOff_succ j hj42, if_neg hcp]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        · rw [hc10, SymState.toState_getReg]; simp only [p2SymMC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x20 (by decide), hreg09 .x21 (by decide), hsD_20, hsD_21']
          rw [p2BitOff_succ j hj42, if_neg hcp]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
        · intro k hk
          have h1 : c10.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c9.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hmemC4]
          rw [h1, hc9_mid k hk, p2BitOff_succ j hj42, if_neg hcp, hem_mid]
          rw [bv_ofNat_toNat_of_lt (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
          rw [BitVec.or_assoc, maskLow1536_or_extract _ (p2BitOff j) (24 - P) (by omega)]
        · intro k hk
          rw [p2ByteOff_succ j hj42, if_neg hcp] at hk
          have h1 : c10.getByte (BitVec.ofNat 64 (80 + k)) = c6.getByte (BitVec.ofNat 64 (80 + k)) := by
            have ha : c10.getByte (BitVec.ofNat 64 (80 + k)) = c9.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hmemC4]
            rw [ha, hc9_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_MIDBUF]; omega)]
            unfold MachineState.getByte; rw [hc8, jal_getMem, hmemC3]
          rw [h1]
          by_cases hprev : k < p2ByteOff j
          · rw [hc6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h2 : c5.getByte (BitVec.ofNat 64 (80 + k)) = c3.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hc5, jal_getMem, hmemC2]
            rw [h2, hc3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h3 : c2.getByte (BitVec.ofNat 64 (80 + k)) = c1.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hc2, jal_getMem]
            rw [h3, hmemC1.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
              (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [P2_SP_FRAME]; omega)]
            exact hbytesD k hprev
          · by_cases hlo8 : k < p2ByteOff j + 8
            · set b := k - p2ByteOff j
              have hb : b < 8 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + p2ByteOff j) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [hc6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
              have h2 : c5.getByte (BitVec.ofNat 64 (80 + k)) = c3.getByte (BitVec.ofNat 64 (80 + k)) := by
                unfold MachineState.getByte; rw [hc5, jal_getMem, hmemC2]
              rw [h2, haddr, hc3_b b hb, hem_lo b hb, show p2ByteOff j + b = k by omega]
            · set b := k - (p2ByteOff j + 8)
              have hb : b < 4 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + p2ByteOff j + 8) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [haddr, hc6_b b hb, hem_hi b hb, show p2ByteOff j + 8 + b = k by omega]
        · intro a ha
          have h0 := ha (80, 2952) (by simp)
          have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
          have h2 := ha (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          rw [hmemC4, hc9_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hc8, jal_getMem, hmemC3, hmem06 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact h0; exact h2])]
    -- `p2_m_next` `[97..99]`
    obtain ⟨stB, sB, hstB_le, hstB, hsB_pc, hsB_8, hsB_20, hsB_mid, hsB_bytes, hregB, hmemB⟩ := hbody
    have hstN := symRun_reloc p2SymMNext p2IndepMNext (p2Sub 97 3 p2BlkMNext rfl (by decide)) sB hsB_pc
      (by simp [Result.obligs, p2SymMNext.res, Oblig.all])
    set sN := p2SymMNext.res.st.toState sB (p2SymMNext.res.pc.eval sB + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 97)) - 0x1000#64)) with hsN
    have hregN : RegsPreserved [.x9, .x18] sB sN := SymState.regsPreserved (by decide) sB _
    have hmemN : ∀ a, sN.getMem a = sB.getMem a := SymState.memEq_of_nil p2MemNilMNext sB _
    have hsB_9 : sB.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregB .x9 (by decide), hsD_9]
    have hsB_18 : sB.getReg .x18 = BitVec.ofNat 64 j := by rw [hregB .x18 (by decide), hregD .x18 (by decide), h18]
    have hsB_19 : sB.getReg .x19 = BitVec.ofNat 64 N_MERKLE := by rw [hregB .x19 (by decide), hregD .x19 (by decide), h19]
    have hreg0N : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s sN :=
      (hregD.trans hregB (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregN
        (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem0N : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (P2_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s sN := fun a ha => by
      rw [hmemN, hmemB a ha, hmemD]
    have hsN_mid : MidBufHolds sN (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (p2BitOff (j + 1)))) := fun k hk => by
      have h1 : sN.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = sB.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmemN]
      rw [h1, hsB_mid k hk]
    have hsN_bytes : ∀ k < p2ByteOff (j + 1), sN.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := fun k hk => by
      have h1 : sN.getByte (BitVec.ofNat 64 (80 + k)) = sB.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [hmemN]
      rw [h1, hsB_bytes k hk]
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 N_MERKLE) = decide (j + 1 < N_MERKLE) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst0N : Steps signImage s (stD + stB + 3) (stD + stB + 3) sN :=
      Steps.of_eq ((hstD.trans hstB).trans hstN) (by simp [p2SymMNext.res]) (by simp [p2SymMNext.res])
    cases m with
    | zero =>
      have hsN_pc : sN.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 100) := by
        rw [hsN, SymState.toState_pc]; simp only [p2SymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show ¬ (j + 1 < N_MERKLE) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hjEq : j + 1 = 42 := by unfold N_MERKLE at hj; omega
      have hmb : p2BitOff (j + 1) = 475 := by rw [hjEq]; rfl
      have hmo : p2ByteOff (j + 1) = 2603 := by rw [hjEq]; rfl
      rw [hmb, maskLow1536_486_zeroExtend] at hsN_mid
      rw [hmo] at hsN_bytes
      refine ⟨stD + stB + 3, sN, by omega, hst0N, hsN_pc, hsN_mid, hsN_bytes, hreg0N, hmem0N⟩
    | succ m' =>
      have hsN_pc : sN.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 39) := by
        rw [hsN, SymState.toState_pc]; simp only [p2SymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show j + 1 < N_MERKLE by omega, decide_true, ↓reduceIte]; decide
      have hsigN : SigInMem sN sig := SigInMem.of_memEqOutside hsig hmem0N (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;> decide)
      obtain ⟨stT, t, hstT_le, hstT, htpc, htmid, htbytes, hregT, hmemT⟩ :=
        ih (j + 1) (by omega) (by omega) sN hsN_pc (by rw [hreg0N .x2 (by decide), h2]) hsigN hsN_mid hsN_bytes
          (by rw [hregN .x8 (by decide), hsB_8])
          (by rw [hsN, SymState.toState_getReg]; simp only [p2SymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by rw [hsN, SymState.toState_getReg]; simp only [p2SymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_18, bv_ofNat_add])
          (by rw [hreg0N .x19 (by decide), h19])
          (by rw [hregN .x20 (by decide), hsB_20])
      refine ⟨stD + stB + 3 + stT, t, by omega, hst0N.trans hstT, htpc, htmid, htbytes,
        hreg0N.trans hregT (fun _ h => h) (fun _ h => h), hmem0N.trans hmemT⟩


/-! ### Phase 1 Combined Specification (`SG_CODE_pack_sig2[0..99]`) -/

def p2Phase1Clob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31]

/-- Combined specification for `SG_CODE_pack_sig2[0..99]` (prologue, zero `MIDBUF[0..112)`, chain & Merkle loops).
`M0` is the (unchanged) content of `MIDBUF[112..192)`; its low 112 bytes are zero. -/
theorem p2_phase1_nodes (sig : Sig) (s : MachineState) (hpc : s.pc = SG_P2_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (hsig : SigInMem s sig) :
    ∃ st t, ∃ M0 : BitVec 1536,
      st ≤ 23000 ∧
      Steps signImage s st st t ∧
      t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 100) ∧
      t.getReg .x2 = P2_SP_FRAME ∧
      t.getMem P2_SP_FRAME = s.getReg .x1 ∧
      t.getMem (P2_SP_FRAME + 8#64) = s.getReg .x8 ∧
      t.getMem (P2_SP_FRAME + 16#64) = s.getReg .x9 ∧
      t.getMem (P2_SP_FRAME + 24#64) = s.getReg .x18 ∧
      t.getMem (P2_SP_FRAME + 32#64) = s.getReg .x19 ∧
      t.getMem (P2_SP_FRAME + 40#64) = s.getReg .x20 ∧
      t.getMem (P2_SP_FRAME + 48#64) = s.getReg .x21 ∧
      SigInMem t sig ∧
      (∀ k < 112, M0.extractLsb' (8 * k) 8 = 0#8) ∧
      MidBufHolds t (M0 ||| (p2AllMid sig).zeroExtend 1536) ∧
      (∀ k < 2603, t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
      RegsPreserved p2Phase1Clob s t ∧
      MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (P2_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  -- Prologue `[0..10]`
  have hoblP : p2SymProl.res.obligs s := by
    simp only [Result.obligs, p2SymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]; decide
  have hstP := symRun_reloc p2SymProl p2IndepProl (p2Sub 0 11 p2BlkProl rfl (by decide)) s hpc hoblP
  set s1 := p2SymProl.res.st.toState s (p2SymProl.res.pc.eval s + (SG_P2_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 11) := by
    rw [hs1, SymState.toState_pc]; simp only [p2SymProl.res, E.eval]; decide
  have hregP : RegsPreserved [.x2, .x5, .x6] s s1 := SymState.regsPreserved (by decide) s _
  have hmemP : MemEqOutside [(P2_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (P2_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [p2SymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE] at heq; subst heq; revert h0; decide)
  have hs1_2 : s1.getReg .x2 = P2_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp [p2SymProl.res, RegFile.get, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  have hs1_sp0 : s1.getMem P2_SP_FRAME = s.getReg .x1 := by
    rw [hs1, SymState.toState_getMem]; simp [p2SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  have hs1_sp8 : s1.getMem (P2_SP_FRAME + 8#64) = s.getReg .x8 := by
    rw [hs1, SymState.toState_getMem]; simp [p2SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  have hs1_sp16 : s1.getMem (P2_SP_FRAME + 16#64) = s.getReg .x9 := by
    rw [hs1, SymState.toState_getMem]; simp [p2SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  have hs1_sp24 : s1.getMem (P2_SP_FRAME + 24#64) = s.getReg .x18 := by
    rw [hs1, SymState.toState_getMem]; simp [p2SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  have hs1_sp32 : s1.getMem (P2_SP_FRAME + 32#64) = s.getReg .x19 := by
    rw [hs1, SymState.toState_getMem]; simp [p2SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  have hs1_sp40 : s1.getMem (P2_SP_FRAME + 40#64) = s.getReg .x20 := by
    rw [hs1, SymState.toState_getMem]; simp [p2SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  have hs1_sp48 : s1.getMem (P2_SP_FRAME + 48#64) = s.getReg .x21 := by
    rw [hs1, SymState.toState_getMem]; simp [p2SymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, P2_SP_FRAME]
  -- `p2_mid_zero` `[11..13]`
  obtain ⟨s2, hstMZ, hs2_pc, hs2_mz, hregMZ, hmemMZ⟩ :=
    p2_mid_zero_loop 14 0 (by decide) (by decide) s1 hs1_pc
      (by rw [hs1, SymState.toState_getReg]; simp [p2SymProl.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs1, SymState.toState_getReg]; simp [p2SymProl.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
  -- Chain init `[14..18]`
  have hstCI := symRun_reloc p2SymCInit p2IndepCInit (p2Sub 14 5 p2BlkCInit rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, p2SymCInit.res, Oblig.all])
  set s3 := p2SymCInit.res.st.toState s2 (p2SymCInit.res.pc.eval s2 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 19) := by rw [hs3, SymState.toState_pc]; simp only [p2SymCInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemCI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil p2MemNilCInit s2 _
  have hsig3 : SigInMem s3 sig :=
    SigInMem.of_memEqOutside
      (SigInMem.of_memEqOutside hsig hmemP (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide))
      (fun a ha => by rw [hmemCI, hmemMZ a ha])
      (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  set M0 : BitVec 1536 := packChunks 8 192 (fun k : Fin 192 => s3.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k.val)) with hM0
  have hM0_byte : ∀ k < 192, M0.extractLsb' (8 * k) 8 = s3.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := fun k hk =>
    extractChunk_packChunks (w := 8) (k := 192) (fun k : Fin 192 => s3.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k.val)) ⟨k, hk⟩
  have hM0_zero : ∀ k < 112, M0.extractLsb' (8 * k) 8 = 0#8 := fun k hk => by
    rw [hM0_byte k (by omega)]
    have hgt := getByte_aligned_eq s3 ADDR_MIDBUF (by decide) (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by simp [ADDR_MIDBUF]; omega)
    have haddr : BitVec.ofNat 64 (ADDR_MIDBUF.toNat + (8 * (k / 8) + k % 8)) = ADDR_MIDBUF + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [← haddr, hgt, hmemCI, hs2_mz (k / 8) (Nat.zero_le _) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro b hb; rw [extractByte_getLsbD]; simp
  have hmid3 : MidBufHolds s3 (M0 ||| ((p2AllMid sig).zeroExtend 1536 &&& maskLow1536 (1 * 0))) := fun k hk => by
    have h0 : maskLow1536 (1 * 0) = 0#1536 := rfl
    rw [h0, BitVec.and_zero, BitVec.or_zero, hM0_byte k hk]
  -- Chain loop `[19..36]`
  obtain ⟨s4, hstCL, hs4_pc, hs4_8, hs4_9, hs4_20, hs4_mid, hs4_bytes, hregCL, hmemCL⟩ :=
    p2_chain_loop sig M0 N_CHAIN 0 (by decide) (by decide) s3 hs3_pc hsig3 hmid3 (fun k hk => absurd hk (by omega))
      (by rw [hs3, SymState.toState_getReg]; simp [p2SymCInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [p2SymCInit.res, RegFile.get, E.eval, ADDR_NARR])
      (by rw [hs3, SymState.toState_getReg]; simp [p2SymCInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [p2SymCInit.res, RegFile.get, E.eval, N_CHAIN])
      (by rw [hs3, SymState.toState_getReg]; simp [p2SymCInit.res, RegFile.get, E.eval])
  -- Merkle init `[37..38]`
  have hstMI := symRun_reloc p2SymMInit p2IndepMInit (p2Sub 37 2 p2BlkMInit rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, p2SymMInit.res, Oblig.all])
  set s5 := p2SymMInit.res.st.toState s4 (p2SymMInit.res.pc.eval s4 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs5
  have hs5_pc : s5.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 39) := by rw [hs5, SymState.toState_pc]; simp only [p2SymMInit.res, E.eval]; decide
  have hregMI : RegsPreserved [.x18, .x19] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmemMI : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil p2MemNilMInit s4 _
  have hs5_2 : s5.getReg .x2 = P2_SP_FRAME := by
    rw [hregMI .x2 (by decide), hregCL .x2 (by decide), hregCI .x2 (by decide), hregMZ .x2 (by decide), hs1_2]
  have hsig5 : SigInMem s5 sig :=
    SigInMem.of_memEqOutside (ranges := [])
      (SigInMem.of_memEqOutside hsig3 hmemCL (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide))
      (fun a _ => hmemMI a) (fun _ h => by cases h)
  -- Merkle loop `[39..99]`
  obtain ⟨stML, t, hstML_le, hstML, htpc, htmid, htbytes, hregML, hmemML⟩ :=
    p2_merkle_loop sig M0 N_MERKLE 0 (by decide) (by decide) s5 hs5_pc hs5_2 hsig5
      (fun k hk => by have h1 : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by unfold MachineState.getByte; rw [hmemMI]
                      rw [h1, hs4_mid k hk]; rfl)
      (fun k hk => by have h1 : s5.getByte (BitVec.ofNat 64 (80 + k)) = s4.getByte (BitVec.ofNat 64 (80 + k)) := by unfold MachineState.getByte; rw [hmemMI]
                      rw [h1, hs4_bytes k hk])
      (by rw [hregMI .x8 (by decide), hs4_8]; rfl)
      (by rw [hregMI .x9 (by decide), hs4_9])
      (by rw [hs5, SymState.toState_getReg]; simp [p2SymMInit.res, RegFile.get, E.eval])
      (by rw [hs5, SymState.toState_getReg]; simp [p2SymMInit.res, RegFile.get, E.eval, N_MERKLE])
      (by rw [hregMI .x20 (by decide), hs4_20]; rfl)
  have hmem1t_sp : ∀ off : Nat, off ≤ 48 → t.getMem (P2_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (P2_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hmemML _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · right; simp [P2_SP_FRAME, BitVec.toNat_add]; omega
          · right; simp [P2_SP_FRAME, ADDR_MIDBUF, BitVec.toNat_add]; omega
          · left; simp [P2_SP_FRAME, BitVec.toNat_add]; omega),
      hmemMI,
      hmemCL _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (right; simp [P2_SP_FRAME, ADDR_MIDBUF, BitVec.toNat_add]; omega)),
      hmemCI,
      hmemMZ _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [P2_SP_FRAME, ADDR_MIDBUF, BitVec.toNat_add]; omega)]
  have hmemAll : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (P2_SP_FRAME.toNat, DATA_BASE.toNat)] s t := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    have h2 := ha (P2_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [hmemML a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) (fun h => h)),
      hmemMI,
      hmemCL a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact h0; exact h1]),
      hmemCI,
      hmemMZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_MIDBUF, BitVec.toNat_ofNat] at h1 ⊢; omega),
      hmemP a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h2)]
  refine ⟨_, t, M0,
    by simp only [p2SymProl.res, p2SymCInit.res, p2SymMInit.res, N_CHAIN, N_MERKLE] at hstML_le ⊢; omega,
    ((((hstP.trans hstMZ).trans hstCI).trans hstCL).trans hstMI).trans hstML,
    htpc, by rw [hregML .x2 (by decide), hs5_2],
    by have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0, hs1_sp0],
    by rw [hmem1t_sp 8 (by decide), hs1_sp8],
    by rw [hmem1t_sp 16 (by decide), hs1_sp16],
    by rw [hmem1t_sp 24 (by decide), hs1_sp24],
    by rw [hmem1t_sp 32 (by decide), hs1_sp32],
    by rw [hmem1t_sp 40 (by decide), hs1_sp40],
    by rw [hmem1t_sp 48 (by decide), hs1_sp48],
    SigInMem.of_memEqOutside hsig hmemAll (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide),
    hM0_zero, htmid, htbytes, ?_, hmemAll⟩
  intro r hr
  rw [hregML r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregMI r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregCL r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregMZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregP r (fun hm => hr (reg_mem_of_subset rfl hm))]

end ShrincsGolfCandidate.F5_2871.Machine.Pack2
