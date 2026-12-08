import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `pack_sig` Phase 1: Prologue, Chain Loop, and Merkle Loop (`PackSigNodes.lean`)

Proves `SG_CODE_pack_sig[0..98]` at `SG_PS_BASE = 0x1708#64` (`sp = DATA_BASE`):
- Prologue + `ps_mid_zero` (`[0..19]`): saves `ra, s0..s5`, zeros `ADDR_MIDBUF[0..192)`,
  initializes chain loop registers.
- `ps_chain_loop` (`[20..36]`): packs `135` chain nodes from `ADDR_NARR[0..134]` into
  `LAYOUT_SIG + [0..2024]` (`chainLo`) and `ADDR_MIDBUF` bits `[0..809]` (`cMid`).
- `ps_merkle_loop` (`[39..98]`): packs `42` Merkle nodes from `ADDR_NARR[135..176]` into
  `LAYOUT_SIG + [2025..2617]` (`merkleLo`) and `ADDR_MIDBUF` bits `[810..1359]` (`mMid`).
  gc-F5: slot `41` (`auth[3][7]`) is a 5th carried node (`P = 16`, `carriedLo96 16` / `carriedMid 16`); the
  dispatch `[39..55]` is five triples `li t0, j; li s5, P; beq s2, t0, ps_m_carried` then `li s5, 0; nop`.

Exports `SG_PS_BASE`, `PS_SP_FRAME`, `psSub`, `sigAllMid`, `ps_phase1_nodes` for
`PackSigProof.lean`.

Derived from submission 23aece34's file of the same name (Apache 2.0). Changed for the dense layer labels
(2,852-byte signature): the carried `auth[l][0]` slots `5, 15, 25,
34` omit their low `15` bits (were `13, 13, 12, 11`; sign words 490, 493, 496, 499), so their middle
widths are `14` each (were `16, 16, 17, 18`); slot `41` (gate carry, `P = 16`) is unchanged. The Merkle middle is
`550` bits and `sigAllMid` is `1,360` bits (was `1,371`); `psCarryP`, `psBitOff` and `psBitOff_le` carry the new
values; the region lemmas follow the new middle offsets (Wire's `encodeMerkleMid`). `maskLow1536_1375_zeroExtend`
keeps its name at width `1,360`. `ps_phase1_nodes` keeps its statement.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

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

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

def SG_PS_BASE : Word := 0x1708#64
def PS_SP_FRAME : Word := 0xfffc70#64

theorem psSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (SG_CODE_pack_sig.drop off).take len) (hlen : off + len ≤ SG_CODE_pack_sig.length) :
    CodeAt signImage (SG_PS_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_SG_pack_sig off len hlen

def sigAllMid (sig : Sig) : BitVec 1360 :=
  encodeMerkleMid (sigMerkleNode sig) ++ packChunks 6 N_CHAIN (fun i => chainMid6 (sigChainNode sig i))

def maskLow1536 (n : Nat) : BitVec 1536 :=
  BitVec.ofNat 1536 (2 ^ n - 1)

/-! ### gc-F5 Merkle offsets (PACK-local; slot `41` = `auth[3][7]` is a 5th carried node with `P = 16`)

Same values as `UnpackSigProof.merkleCarryP / merkleByteOff / merkleBitOff` except `psCarryP 41 = 16` and
`psByteOff 42 = 2603` (the Merkle-lo region is `578` bytes). Distinct names: no clash with the verify side. -/

def psCarryP (j : Nat) : Nat :=
  if j = 5 then 15
  else if j = 15 then 15
  else if j = 25 then 15
  else if j = 34 then 15
  else if j = 41 then 16
  else 0

def psByteOff (j : Nat) : Nat :=
  if j ≤ 5 then 2025 + 14 * j
  else if j ≤ 15 then 2107 + 14 * (j - 6)
  else if j ≤ 25 then 2245 + 14 * (j - 16)
  else if j ≤ 34 then 2383 + 14 * (j - 26)
  else if j ≤ 41 then 2507 + 14 * (j - 35)
  else 2603

def psBitOff (j : Nat) : Nat :=
  if j ≤ 5 then 810 + 13 * j
  else if j ≤ 15 then 889 + 13 * (j - 6)
  else if j ≤ 25 then 1020 + 13 * (j - 16)
  else if j ≤ 34 then 1151 + 13 * (j - 26)
  else 1269 + 13 * (j - 35)

theorem psByteOff_succ (j : Nat) (hj : j < 42) :
    psByteOff (j + 1) = psByteOff j + (if psCarryP j = 0 then 14 else 12) := by
  interval_cases j <;> decide

theorem psBitOff_succ (j : Nat) (hj : j < 42) :
    psBitOff (j + 1) = psBitOff j + (if psCarryP j = 0 then 13 else 29 - psCarryP j) := by
  interval_cases j <;> decide

theorem psByteOff_le (j : Nat) (hj : j < 42) :
    psByteOff j + (if psCarryP j = 0 then 14 else 12) ≤ 2603 := by
  interval_cases j <;> decide

theorem psBitOff_le (j : Nat) (hj : j < 42) :
    psBitOff j + (if psCarryP j = 0 then 13 else 29 - psCarryP j) ≤ 1360 := by
  interval_cases j <;> decide

theorem psCarryP_rng (j : Nat) (h : psCarryP j ≠ 0) : 11 ≤ psCarryP j ∧ psCarryP j ≤ 16 := by
  unfold psCarryP at h ⊢; split_ifs at h ⊢ <;> omega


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

theorem maskLow1536_1375_zeroExtend (x : BitVec 1360) :
    x.zeroExtend 1536 &&& maskLow1536 1360 = x.zeroExtend 1536 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_and, maskLow1536_getLsbD 1360 b (by decide) hb]
  by_cases h : b < 1360
  · simp [h]
  · simp only [h, decide_false, Bool.and_false, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

private theorem encodeSig_chain_lo (sig : Sig) (i : Fin N_CHAIN) :
    (∀ b < 8, (sigChainNode sig i).1.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (15 * i.val + b)) 8) ∧
    (∀ b < 7, ((sigChainNode sig i).2.1.zeroExtend 64).extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (15 * i.val + 8 + b)) 8) ∧
    ((sigChainNode sig i).2.1.zeroExtend 64 >>> 56 =
      BitVec.ofNat 64 (((sigAllMid sig).zeroExtend 1536).extractLsb' (6 * i.val) 6).toNat) := by
  have hi := i.isLt; unfold N_CHAIN at hi
  have hchk := extractChunk_packChunks (w := 120) (k := N_CHAIN) (fun k => chainLo120 (sigChainNode sig k)) i
  have hmid := extractChunk_packChunks (w := 6) (k := N_CHAIN) (fun k => chainMid6 (sigChainNode sig k)) i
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
    simp only [BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat, hbit, decide_true, Bool.true_and]
    by_cases h6 : bit < 6
    · have h1 := congrArg (fun v : BitVec 6 => v.getLsbD bit) hmid
      simp only [BitVec.getLsbD_extractLsb', h6, decide_true, Bool.true_and] at h1
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp only [h6, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, show 6 * i.val + bit < 1536 by omega,
        show 6 * i.val + bit < 1360 by omega, show 56 + bit < 64 by omega]
      unfold sigAllMid
      simp only [BitVec.getLsbD_append, show 6 * N_CHAIN = 810 from rfl,
        show 6 * i.val + bit < 810 by omega, ↓reduceIte]
      rw [h1]; simp only [chainMid6, BitVec.getLsbD_extractLsb', h6, decide_true, Bool.true_and]
    · have hf : (((sigAllMid sig).zeroExtend 1536).extractLsb' (6 * i.val) 6).toNat.testBit bit = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      have hge62 : (sigChainNode sig i).2.1.getLsbD (56 + bit) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (sigChainNode sig i).2.1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      rw [hf, hge62, Bool.and_false]

private theorem encodeMerkle_region_uncarried (sig : Sig) (j : Fin N_MERKLE) (hcp : psCarryP j.val = 0) :
    (encodeMerkleLo (sigMerkleNode sig)).extractLsb' (8 * (psByteOff j.val - 2025)) 112 =
      merkleLo112 (sigMerkleNode sig j) ∧
    (encodeMerkleMid (sigMerkleNode sig)).extractLsb' (psBitOff j.val - 810) 13 =
      merkleMid13 (sigMerkleNode sig j) := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hneq : j.val ≠ 5 ∧ j.val ≠ 15 ∧ j.val ≠ 25 ∧ j.val ≠ 34 ∧ j.val ≠ 41 := by
    unfold psCarryP at hcp; split_ifs at hcp <;> omega
  obtain ⟨hn5, hn15, hn25, hn34, hn41⟩ := hneq
  unfold encodeMerkleLo encodeMerkleMid psByteOff psBitOff
  have hbit_eq : ∀ {W : Nat} (a b : BitVec W), (∀ idx < W, a.getLsbD idx = b.getLsbD idx) → a = b :=
    fun _ _ h => BitVec.eq_of_getLsbD_eq h
  by_cases h0 : j.val < 5
  · have hm1 : 8 * (2025 + 14 * j.val - 2025) = 112 * j.val := by omega
    have hm2 : 810 + 13 * j.val - 810 = 13 * j.val := by omega
    simp only [show j.val ≤ 5 by omega, ↓reduceIte, hm1, hm2]
    constructor
    · refine hbit_eq _ _ fun idx hidx => ?_
      have hc := congrArg (fun v : BitVec 112 => v.getLsbD idx)
        (extractChunk_packChunks (w := 112) (k := 5) (fun k => merkleLo112 (sigMerkleNode sig ⟨k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val, h0⟩)
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
      simp only [BitVec.getLsbD_append, show 112 * j.val + idx < 560 by omega, ↓reduceIte, hc]
    · refine hbit_eq _ _ fun idx hidx => ?_
      have hc := congrArg (fun v : BitVec 13 => v.getLsbD idx)
        (extractChunk_packChunks (w := 13) (k := 5) (fun k => merkleMid13 (sigMerkleNode sig ⟨k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val, h0⟩)
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
      simp only [BitVec.getLsbD_append, show 13 * j.val + idx < 65 by omega, ↓reduceIte, hc]
  · by_cases h1 : j.val < 15
    · have hm1 : 8 * (2107 + 14 * (j.val - 6) - 2025) = 656 + 112 * (j.val - 6) := by omega
      have hm2 : 889 + 13 * (j.val - 6) - 810 = 79 + 13 * (j.val - 6) := by omega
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
        have hc := congrArg (fun v : BitVec 13 => v.getLsbD idx)
          (extractChunk_packChunks (w := 13) (k := 9) (fun k => merkleMid13 (sigMerkleNode sig ⟨6 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 6, by omega⟩)
        simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
        simp only [BitVec.getLsbD_append, show ¬ (79 + 13 * (j.val - 6) + idx < 65) by omega,
          show ¬ (79 + 13 * (j.val - 6) + idx - 65 < 14) by omega,
          show 79 + 13 * (j.val - 6) + idx - 65 - 14 < 117 by omega, ↓reduceIte]
        rw [show 79 + 13 * (j.val - 6) + idx - 65 - 14 = 13 * (j.val - 6) + idx by omega, hc, hjEq]
    · by_cases h2 : j.val < 25
      · have hm1 : 8 * (2245 + 14 * (j.val - 16) - 2025) = 1760 + 112 * (j.val - 16) := by omega
        have hm2 : 1020 + 13 * (j.val - 16) - 810 = 210 + 13 * (j.val - 16) := by omega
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
          have hc := congrArg (fun v : BitVec 13 => v.getLsbD idx)
            (extractChunk_packChunks (w := 13) (k := 9) (fun k => merkleMid13 (sigMerkleNode sig ⟨16 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 16, by omega⟩)
          simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
          simp only [BitVec.getLsbD_append, show ¬ (210 + 13 * (j.val - 16) + idx < 65) by omega,
            show ¬ (210 + 13 * (j.val - 16) + idx - 65 < 14) by omega,
            show ¬ (210 + 13 * (j.val - 16) + idx - 65 - 14 < 117) by omega,
            show ¬ (210 + 13 * (j.val - 16) + idx - 65 - 14 - 117 < 14) by omega,
            show 210 + 13 * (j.val - 16) + idx - 65 - 14 - 117 - 14 < 117 by omega, ↓reduceIte]
          rw [show 210 + 13 * (j.val - 16) + idx - 65 - 14 - 117 - 14 = 13 * (j.val - 16) + idx by omega, hc, hjEq]
      · by_cases h3 : j.val < 34
        · have hm1 : 8 * (2383 + 14 * (j.val - 26) - 2025) = 2864 + 112 * (j.val - 26) := by omega
          have hm2 : 1151 + 13 * (j.val - 26) - 810 = 341 + 13 * (j.val - 26) := by omega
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
            have hc := congrArg (fun v : BitVec 13 => v.getLsbD idx)
              (extractChunk_packChunks (w := 13) (k := 8) (fun k => merkleMid13 (sigMerkleNode sig ⟨26 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 26, by omega⟩)
            simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
            simp only [BitVec.getLsbD_append, show ¬ (341 + 13 * (j.val - 26) + idx < 65) by omega,
              show ¬ (341 + 13 * (j.val - 26) + idx - 65 < 14) by omega,
              show ¬ (341 + 13 * (j.val - 26) + idx - 65 - 14 < 117) by omega,
              show ¬ (341 + 13 * (j.val - 26) + idx - 65 - 14 - 117 < 14) by omega,
              show ¬ (341 + 13 * (j.val - 26) + idx - 65 - 14 - 117 - 14 < 117) by omega,
              show ¬ (341 + 13 * (j.val - 26) + idx - 65 - 14 - 117 - 14 - 117 < 14) by omega,
              show 341 + 13 * (j.val - 26) + idx - 65 - 14 - 117 - 14 - 117 - 14 < 104 by omega, ↓reduceIte]
            rw [show 341 + 13 * (j.val - 26) + idx - 65 - 14 - 117 - 14 - 117 - 14 = 13 * (j.val - 26) + idx by omega, hc, hjEq]
        · have hm1 : 8 * (2507 + 14 * (j.val - 35) - 2025) = 3856 + 112 * (j.val - 35) := by omega
          have hm2 : 1269 + 13 * (j.val - 35) - 810 = 459 + 13 * (j.val - 35) := by omega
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
            have hc := congrArg (fun v : BitVec 13 => v.getLsbD idx)
              (extractChunk_packChunks (w := 13) (k := 6) (fun k => merkleMid13 (sigMerkleNode sig ⟨35 + k.val, by unfold N_MERKLE; omega⟩)) ⟨j.val - 35, by omega⟩)
            simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and] at hc ⊢
            simp only [BitVec.getLsbD_append, show ¬ (459 + 13 * (j.val - 35) + idx < 65) by omega,
              show ¬ (459 + 13 * (j.val - 35) + idx - 65 < 14) by omega,
              show ¬ (459 + 13 * (j.val - 35) + idx - 65 - 14 < 117) by omega,
              show ¬ (459 + 13 * (j.val - 35) + idx - 65 - 14 - 117 < 14) by omega,
              show ¬ (459 + 13 * (j.val - 35) + idx - 65 - 14 - 117 - 14 < 117) by omega,
              show ¬ (459 + 13 * (j.val - 35) + idx - 65 - 14 - 117 - 14 - 117 < 14) by omega,
              show ¬ (459 + 13 * (j.val - 35) + idx - 65 - 14 - 117 - 14 - 117 - 14 < 104) by omega,
              show ¬ (459 + 13 * (j.val - 35) + idx - 65 - 14 - 117 - 14 - 117 - 14 - 104 < 14) by omega,
              show 459 + 13 * (j.val - 35) + idx - 65 - 14 - 117 - 14 - 117 - 14 - 104 - 14 < 78 by omega, ↓reduceIte]
            rw [show 459 + 13 * (j.val - 35) + idx - 65 - 14 - 117 - 14 - 117 - 14 - 104 - 14 = 13 * (j.val - 35) + idx by omega, hc, hjEq]

private theorem encodeSig_merkle_uncarried (sig : Sig) (j : Fin N_MERKLE) (hcp : psCarryP j.val = 0) :
    (∀ b < 8, (sigMerkleNode sig j).1.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (psByteOff j.val + b)) 8) ∧
    (∀ b < 6, ((sigMerkleNode sig j).2.1.zeroExtend 64).extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (psByteOff j.val + 8 + b)) 8) ∧
    ((sigMerkleNode sig j).2.1.zeroExtend 64 >>> 48 =
      BitVec.ofNat 64 (((sigAllMid sig).zeroExtend 1536).extractLsb' (psBitOff j.val) 13).toNat) := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hbo1 : 2025 ≤ psByteOff j.val := by unfold psByteOff; split_ifs <;> omega
  have hbo2 : psByteOff j.val + 14 ≤ 2603 := by have := psByteOff_le j.val hj; rwa [if_pos hcp] at this
  have hmo1 : 810 ≤ psBitOff j.val := by unfold psBitOff; split_ifs <;> omega
  have hmo2 : psBitOff j.val + 13 ≤ 1360 := by have := psBitOff_le j.val hj; rwa [if_pos hcp] at this
  obtain ⟨hlo, hmid⟩ := encodeMerkle_region_uncarried sig j hcp
  refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 112 => v.getLsbD (8 * b + bit)) hlo
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, show 8 * b + bit < 112 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show ¬ (8 * (psByteOff j.val + b) + bit < 16200) by omega,
      show 8 * (psByteOff j.val + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (psByteOff j.val + b) + bit - 16200 = 8 * (psByteOff j.val - 2025) + (8 * b + bit) by omega, h1]
    simp only [merkleLo112, BitVec.getLsbD_append, show 8 * b + bit < 64 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 112 => v.getLsbD (64 + 8 * b + bit)) hlo
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, show 64 + 8 * b + bit < 112 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show ¬ (8 * (psByteOff j.val + 8 + b) + bit < 16200) by omega,
      show 8 * (psByteOff j.val + 8 + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (psByteOff j.val + 8 + b) + bit - 16200 = 8 * (psByteOff j.val - 2025) + (64 + 8 * b + bit) by omega, h1]
    simp only [merkleLo112, BitVec.getLsbD_append, show ¬ (64 + 8 * b + bit < 64) by omega, ↓reduceIte,
      BitVec.getLsbD_extractLsb', show 64 + 8 * b + bit - 64 < 48 by omega, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.zeroExtend, BitVec.getLsbD_setWidth, show 8 * b + bit < 64 by omega,
      show 8 * b + bit < 61 by omega]
    congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat, hbit, decide_true, Bool.true_and]
    by_cases h13 : bit < 13
    · have h1 := congrArg (fun v : BitVec 13 => v.getLsbD bit) hmid
      simp only [BitVec.getLsbD_extractLsb', h13, decide_true, Bool.true_and] at h1
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp only [h13, decide_true, Bool.true_and, BitVec.getLsbD_setWidth,
        show psBitOff j.val + bit < 1536 by omega, show psBitOff j.val + bit < 1360 by omega,
        show 48 + bit < 64 by omega]
      unfold sigAllMid
      simp only [BitVec.getLsbD_append, show 6 * N_CHAIN = 810 from rfl,
        show ¬ (psBitOff j.val + bit < 810) by omega, ↓reduceIte]
      rw [show psBitOff j.val + bit - 810 = psBitOff j.val - 810 + bit by omega, h1]
      simp only [merkleMid13, BitVec.getLsbD_extractLsb', h13, decide_true, Bool.true_and]
    · have hf : (((sigAllMid sig).zeroExtend 1536).extractLsb' (psBitOff j.val) 13).toNat.testBit bit = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      have hge61 : (sigMerkleNode sig j).2.1.getLsbD (48 + bit) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (sigMerkleNode sig j).2.1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      rw [hf, hge61, Bool.and_false]

private theorem encodeMerkle_region_carried (sig : Sig) (j : Fin N_MERKLE) (hcp : psCarryP j.val ≠ 0) :
    (encodeMerkleLo (sigMerkleNode sig)).extractLsb' (8 * (psByteOff j.val - 2025)) 96 =
      carriedLo96 (psCarryP j.val) (sigMerkleNode sig j) ∧
    (encodeMerkleMid (sigMerkleNode sig)).extractLsb' (psBitOff j.val - 810) (29 - psCarryP j.val) =
      carriedMid (psCarryP j.val) (sigMerkleNode sig j) := by
  have hcases : j.val = 5 ∨ j.val = 15 ∨ j.val = 25 ∨ j.val = 34 ∨ j.val = 41 := by
    unfold psCarryP at hcp; split_ifs at hcp <;> omega
  rcases hcases with h5 | h15 | h25 | h34 | h41
  · have hj : j = ⟨5, by decide⟩ := Fin.ext h5; subst hj
    rw [show psByteOff 5 = 2095 from rfl, show psBitOff 5 = 875 from rfl, show psCarryP 5 = 15 from rfl]
    unfold encodeMerkleLo encodeMerkleMid; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 112 * 5 = 560 from rfl, show ¬ (560 + idx < 560) by omega, show 560 + idx - 560 < 96 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_extractLsb', hidx, decide_true, Bool.true_and, BitVec.getLsbD_append,
        show 13 * 5 = 65 from rfl, show ¬ (65 + idx < 65) by omega, show 65 + idx - 65 < 14 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · have hj : j = ⟨15, by decide⟩ := Fin.ext h15; subst hj
    rw [show psByteOff 15 = 2233 from rfl, show psBitOff 15 = 1006 from rfl, show psCarryP 15 = 15 from rfl]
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
        show 13 * 5 = 65 from rfl, show 13 * 9 = 117 from rfl,
        show ¬ (196 + idx < 65) by omega, show ¬ (196 + idx - 65 < 14) by omega,
        show ¬ (196 + idx - 65 - 14 < 117) by omega, show 196 + idx - 65 - 14 - 117 < 14 by omega, ↓reduceIte]
      congr 1; omega
  · have hj : j = ⟨25, by decide⟩ := Fin.ext h25; subst hj
    rw [show psByteOff 25 = 2371 from rfl, show psBitOff 25 = 1137 from rfl, show psCarryP 25 = 15 from rfl]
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
        show 13 * 5 = 65 from rfl, show 13 * 9 = 117 from rfl,
        show ¬ (327 + idx < 65) by omega, show ¬ (327 + idx - 65 < 14) by omega,
        show ¬ (327 + idx - 65 - 14 < 117) by omega, show ¬ (327 + idx - 65 - 14 - 117 < 14) by omega,
        show ¬ (327 + idx - 65 - 14 - 117 - 14 < 117) by omega,
        show 327 + idx - 65 - 14 - 117 - 14 - 117 < 14 by omega, ↓reduceIte]
      congr 1; omega
  · have hj : j = ⟨34, by decide⟩ := Fin.ext h34; subst hj
    rw [show psByteOff 34 = 2495 from rfl, show psBitOff 34 = 1255 from rfl, show psCarryP 34 = 15 from rfl]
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
        show 13 * 5 = 65 from rfl, show 13 * 9 = 117 from rfl, show 13 * 8 = 104 from rfl,
        show ¬ (445 + idx < 65) by omega, show ¬ (445 + idx - 65 < 14) by omega,
        show ¬ (445 + idx - 65 - 14 < 117) by omega, show ¬ (445 + idx - 65 - 14 - 117 < 14) by omega,
        show ¬ (445 + idx - 65 - 14 - 117 - 14 < 117) by omega,
        show ¬ (445 + idx - 65 - 14 - 117 - 14 - 117 < 14) by omega,
        show ¬ (445 + idx - 65 - 14 - 117 - 14 - 117 - 14 < 104) by omega,
        show 445 + idx - 65 - 14 - 117 - 14 - 117 - 14 - 104 < 14 by omega, ↓reduceIte]
      congr 1; omega
  · have hj : j = ⟨41, by decide⟩ := Fin.ext h41; subst hj
    rw [show psByteOff 41 = 2591 from rfl, show psBitOff 41 = 1347 from rfl, show psCarryP 41 = 16 from rfl]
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
        show 13 * 5 = 65 from rfl, show 13 * 9 = 117 from rfl, show 13 * 8 = 104 from rfl, show 13 * 6 = 78 from rfl,
        show ¬ (537 + idx < 65) by omega, show ¬ (537 + idx - 65 < 14) by omega,
        show ¬ (537 + idx - 65 - 14 < 117) by omega, show ¬ (537 + idx - 65 - 14 - 117 < 14) by omega,
        show ¬ (537 + idx - 65 - 14 - 117 - 14 < 117) by omega,
        show ¬ (537 + idx - 65 - 14 - 117 - 14 - 117 < 14) by omega,
        show ¬ (537 + idx - 65 - 14 - 117 - 14 - 117 - 14 < 104) by omega,
        show ¬ (537 + idx - 65 - 14 - 117 - 14 - 117 - 14 - 104 < 14) by omega,
        show ¬ (537 + idx - 65 - 14 - 117 - 14 - 117 - 14 - 104 - 14 < 78) by omega, ↓reduceIte]
      rw [show 537 + idx - 65 - 14 - 117 - 14 - 117 - 14 - 104 - 14 - 78 = idx by omega]

private theorem encodeSig_merkle_carried (sig : Sig) (j : Fin N_MERKLE) (hcp : psCarryP j.val ≠ 0) :
    let P := psCarryP j.val
    let lo64 := (sigMerkleNode sig j).1
    let hi61 := (sigMerkleNode sig j).2.1.zeroExtend 64
    let v0 := (lo64 >>> P) ||| (hi61 <<< (64 - P))
    let v1 := hi61 >>> P
    (∀ b < 8, v0.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (psByteOff j.val + b)) 8) ∧
    (∀ b < 4, v1.extractLsb' (8 * b) 8 =
      (encodeSig sig).extractLsb' (8 * (psByteOff j.val + 8 + b)) 8) ∧
    (v1 >>> 32 =
      BitVec.ofNat 64 (((sigAllMid sig).zeroExtend 1536).extractLsb' (psBitOff j.val) (29 - P)).toNat) ∧
    (v1 >>> 32).toNat < 2 ^ 24 := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hP_rng : 11 ≤ psCarryP j.val ∧ psCarryP j.val ≤ 16 := psCarryP_rng j.val hcp
  have hbo1 : 2025 ≤ psByteOff j.val := by unfold psByteOff; split_ifs <;> omega
  have hbo2 : psByteOff j.val + 12 ≤ 2603 := by have := psByteOff_le j.val hj; rwa [if_neg hcp] at this
  have hmo1 : 810 ≤ psBitOff j.val := by unfold psBitOff; split_ifs <;> omega
  have hmo2 : psBitOff j.val + (29 - psCarryP j.val) ≤ 1360 := by
    have := psBitOff_le j.val hj; rwa [if_neg hcp] at this
  obtain ⟨hlo, hmid⟩ := encodeMerkle_region_carried sig j hcp
  set P := psCarryP j.val
  set lo64 := (sigMerkleNode sig j).1
  set hi61 := (sigMerkleNode sig j).2.1.zeroExtend 64
  set v0 := (lo64 >>> P) ||| (hi61 <<< (64 - P))
  set v1 := hi61 >>> P
  have hv1_mid : v1 >>> 32 = BitVec.ofNat 64 (((sigAllMid sig).zeroExtend 1536).extractLsb' (psBitOff j.val) (29 - P)).toNat := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    simp only [v1, hi61, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat, hbit, decide_true, Bool.true_and]
    by_cases hlt : bit < 29 - P
    · have h1 := congrArg (fun v : BitVec (29 - P) => v.getLsbD bit) hmid
      simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and] at h1
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp only [hlt, decide_true, Bool.true_and, BitVec.getLsbD_setWidth,
        show psBitOff j.val + bit < 1536 by omega, show psBitOff j.val + bit < 1360 by omega,
        show P + (32 + bit) < 64 by omega, show P + (32 + bit) < 61 by omega]
      unfold sigAllMid
      simp only [BitVec.getLsbD_append, show 6 * N_CHAIN = 810 from rfl,
        show ¬ (psBitOff j.val + bit < 810) by omega, ↓reduceIte]
      rw [show psBitOff j.val + bit - 810 = psBitOff j.val - 810 + bit by omega, h1]
      simp only [carriedMid, nodeM125, BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and,
        BitVec.getLsbD_append, show ¬ (P + 96 + bit < 64) by omega, ↓reduceIte]
      congr 1; omega
    · have hf : (((sigAllMid sig).zeroExtend 1536).extractLsb' (psBitOff j.val) (29 - P)).toNat.testBit bit = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      have hge61 : (sigMerkleNode sig j).2.1.getLsbD (P + (32 + bit)) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (lt_of_lt_of_le (sigMerkleNode sig j).2.1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      rw [hf, hge61, Bool.and_false]
  refine ⟨fun b hb => ?_, fun b hb => ?_, hv1_mid, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun v : BitVec 96 => v.getLsbD (8 * b + bit)) hlo
    simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, show 8 * b + bit < 96 by omega] at h1 ⊢
    unfold encodeSig
    simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
      show ¬ (8 * (psByteOff j.val + b) + bit < 16200) by omega,
      show 8 * (psByteOff j.val + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (psByteOff j.val + b) + bit - 16200 = 8 * (psByteOff j.val - 2025) + (8 * b + bit) by omega, h1]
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
      show ¬ (8 * (psByteOff j.val + 8 + b) + bit < 16200) by omega,
      show 8 * (psByteOff j.val + 8 + b) + bit - 16200 < 4624 by omega, ↓reduceIte]
    rw [show 8 * (psByteOff j.val + 8 + b) + bit - 16200 = 8 * (psByteOff j.val - 2025) + (64 + 8 * b + bit) by omega, h1]
    simp only [v1, hi61, carriedLo96, nodeM125, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show 64 + 8 * b + bit < 96 by omega, show ¬ (P + (64 + 8 * b + bit) < 64) by omega,
      show P + (8 * b + bit) < 64 by omega, show P + (8 * b + bit) < 61 by omega, decide_true, Bool.true_and, ↓reduceIte]
    congr 1; omega
  · rw [hv1_mid, bv_ofNat_toNat_of_lt (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))

/-! ### Symbolic Blocks for `SG_CODE_pack_sig[0..98]` -/

private def psBlkProl : List (BitVec 32) := SG_CODE_pack_sig.take 12
private def psBlkMZ : List (BitVec 32) := (SG_CODE_pack_sig.drop 12).take 3
private def psBlkCInit : List (BitVec 32) := (SG_CODE_pack_sig.drop 15).take 5
private def psBlkC1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 20).take 3
private def psBlkC2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 24).take 4
private def psBlkC3 : List (BitVec 32) := (SG_CODE_pack_sig.drop 29).take 2
private def psBlkC4 : List (BitVec 32) := (SG_CODE_pack_sig.drop 32).take 5
private def psBlkMInit : List (BitVec 32) := (SG_CODE_pack_sig.drop 37).take 2
private def psBlkMU1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 56).take 3
private def psBlkMU2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 60).take 4
private def psBlkMU3 : List (BitVec 32) := (SG_CODE_pack_sig.drop 65).take 2
private def psBlkMU4 : List (BitVec 32) := (SG_CODE_pack_sig.drop 68).take 3
private def psBlkMC1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 71).take 12
private def psBlkMC2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 84).take 3
private def psBlkMC3 : List (BitVec 32) := (SG_CODE_pack_sig.drop 88).take 3
private def psBlkMC4 : List (BitVec 32) := (SG_CODE_pack_sig.drop 92).take 4
private def psBlkMNext : List (BitVec 32) := (SG_CODE_pack_sig.drop 96).take 3

shrincs_block psSymProl := symRun {} psBlkProl 0x1000#64 16
shrincs_block psSymMZ := symRun {} psBlkMZ 0x1000#64 6
shrincs_block psSymCInit := symRun {} psBlkCInit 0x1000#64 8
shrincs_block psSymC1 := symRun {} psBlkC1 0x1000#64 6
shrincs_block psSymC2 := symRun {} psBlkC2 0x1000#64 8
shrincs_block psSymC3 := symRun {} psBlkC3 0x1000#64 5
shrincs_block psSymC4 := symRun {} psBlkC4 0x1000#64 8
shrincs_block psSymMInit := symRun {} psBlkMInit 0x1000#64 5
shrincs_block psSymMU1 := symRun {} psBlkMU1 0x1000#64 6
shrincs_block psSymMU2 := symRun {} psBlkMU2 0x1000#64 8
shrincs_block psSymMU3 := symRun {} psBlkMU3 0x1000#64 5
shrincs_block psSymMU4 := symRun {} psBlkMU4 0x1000#64 6
shrincs_block psSymMC1 := symRun {} psBlkMC1 0x1000#64 16
shrincs_block psSymMC2 := symRun {} psBlkMC2 0x1000#64 6
shrincs_block psSymMC3 := symRun {} psBlkMC3 0x1000#64 6
shrincs_block psSymMC4 := symRun {} psBlkMC4 0x1000#64 8
shrincs_block psSymMNext := symRun {} psBlkMNext 0x1000#64 6

private theorem psIndepProl : allPcIndep psBlkProl = true := by decide
private theorem psIndepMZ : allPcIndep psBlkMZ = true := by decide
private theorem psIndepCInit : allPcIndep psBlkCInit = true := by decide
private theorem psIndepC1 : allPcIndep psBlkC1 = true := by decide
private theorem psIndepC2 : allPcIndep psBlkC2 = true := by decide
private theorem psIndepC3 : allPcIndep psBlkC3 = true := by decide
private theorem psIndepC4 : allPcIndep psBlkC4 = true := by decide
private theorem psIndepMInit : allPcIndep psBlkMInit = true := by decide
private theorem psIndepMU1 : allPcIndep psBlkMU1 = true := by decide
private theorem psIndepMU2 : allPcIndep psBlkMU2 = true := by decide
private theorem psIndepMU3 : allPcIndep psBlkMU3 = true := by decide
private theorem psIndepMU4 : allPcIndep psBlkMU4 = true := by decide
private theorem psIndepMC1 : allPcIndep psBlkMC1 = true := by decide
private theorem psIndepMC2 : allPcIndep psBlkMC2 = true := by decide
private theorem psIndepMC3 : allPcIndep psBlkMC3 = true := by decide
private theorem psIndepMC4 : allPcIndep psBlkMC4 = true := by decide
private theorem psIndepMNext : allPcIndep psBlkMNext = true := by decide

private theorem psMemNilCInit : psSymCInit.res.st.mem = [] := rfl
private theorem psMemNilC1 : psSymC1.res.st.mem = [] := rfl
private theorem psMemNilC2 : psSymC2.res.st.mem = [] := rfl
private theorem psMemNilC3 : psSymC3.res.st.mem = [] := rfl
private theorem psMemNilC4 : psSymC4.res.st.mem = [] := rfl
private theorem psMemNilMInit : psSymMInit.res.st.mem = [] := rfl
private theorem psMemNilMU1 : psSymMU1.res.st.mem = [] := rfl
private theorem psMemNilMU2 : psSymMU2.res.st.mem = [] := rfl
private theorem psMemNilMU3 : psSymMU3.res.st.mem = [] := rfl
private theorem psMemNilMU4 : psSymMU4.res.st.mem = [] := rfl
private theorem psMemNilMC2 : psSymMC2.res.st.mem = [] := rfl
private theorem psMemNilMC3 : psSymMC3.res.st.mem = [] := rfl
private theorem psMemNilMC4 : psSymMC4.res.st.mem = [] := rfl
private theorem psMemNilMNext : psSymMNext.res.st.mem = [] := rfl

private def psBlkT39 : List (BitVec 32) := (SG_CODE_pack_sig.drop 39).take 3
shrincs_block psSymT39 := symRun {} psBlkT39 0x1000#64 7
private theorem psIndepT39 : allPcIndep psBlkT39 = true := by decide
private theorem psMemNilT39 : psSymT39.res.st.mem = [] := rfl
private def psBlkT42 : List (BitVec 32) := (SG_CODE_pack_sig.drop 42).take 3
shrincs_block psSymT42 := symRun {} psBlkT42 0x1000#64 7
private theorem psIndepT42 : allPcIndep psBlkT42 = true := by decide
private theorem psMemNilT42 : psSymT42.res.st.mem = [] := rfl
private def psBlkT45 : List (BitVec 32) := (SG_CODE_pack_sig.drop 45).take 3
shrincs_block psSymT45 := symRun {} psBlkT45 0x1000#64 7
private theorem psIndepT45 : allPcIndep psBlkT45 = true := by decide
private theorem psMemNilT45 : psSymT45.res.st.mem = [] := rfl
private def psBlkT48 : List (BitVec 32) := (SG_CODE_pack_sig.drop 48).take 3
shrincs_block psSymT48 := symRun {} psBlkT48 0x1000#64 7
private theorem psIndepT48 : allPcIndep psBlkT48 = true := by decide
private theorem psMemNilT48 : psSymT48.res.st.mem = [] := rfl
private def psBlkT51 : List (BitVec 32) := (SG_CODE_pack_sig.drop 51).take 3
shrincs_block psSymT51 := symRun {} psBlkT51 0x1000#64 7
private theorem psIndepT51 : allPcIndep psBlkT51 = true := by decide
private theorem psMemNilT51 : psSymT51.res.st.mem = [] := rfl
private def psBlkT54 : List (BitVec 32) := (SG_CODE_pack_sig.drop 54).take 2
shrincs_block psSymT54 := symRun {} psBlkT54 0x1000#64 6
private theorem psIndepT54 : allPcIndep psBlkT54 = true := by decide
private theorem psMemNilT54 : psSymT54.res.st.mem = [] := rfl

/-- Dispatch triple at word `39`: `li t0, 5; li s5, 15; beq s2, t0, ps_m_carried`. -/
private theorem ps_triple39 (j : Nat) (hj : j < 42) (s : MachineState)
    (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 39)) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 3 3 t ∧
      t.pc = (if j = 5 then SG_PS_BASE + BitVec.ofNat 64 (4 * 71) else SG_PS_BASE + BitVec.ofNat 64 (4 * 42)) ∧
      t.getReg .x21 = BitVec.ofNat 64 15 ∧ t.getReg .x18 = BitVec.ofNat 64 j ∧
      RegsPreserved [.x5, .x21] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc psSymT39 psIndepT39 (psSub 39 3 psBlkT39 rfl (by decide)) s hpc
    (by simp [Result.obligs, psSymT39.res, Oblig.all])
  set t := psSymT39.res.st.toState s (psSymT39.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x5, .x21] s t := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilT39 s _
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_,
    by rw [hreg .x18 (by decide), h18], hreg, hmem⟩
  · rw [ht, SymState.toState_pc]
    simp only [psSymT39.res, E.eval, CmpOp.eval, h18]
    by_cases h : j = 5
    · subst h; decide
    · have hb : BitVec.ofNat 64 j ≠ 5#64 := fun heq => h (by
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [ht, SymState.toState_getReg]; simp only [psSymT39.res, RegFile.get, E.eval] <;> decide

/-- Dispatch triple at word `42`: `li t0, 15; li s5, 15; beq s2, t0, ps_m_carried`. -/
private theorem ps_triple42 (j : Nat) (hj : j < 42) (s : MachineState)
    (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 42)) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 3 3 t ∧
      t.pc = (if j = 15 then SG_PS_BASE + BitVec.ofNat 64 (4 * 71) else SG_PS_BASE + BitVec.ofNat 64 (4 * 45)) ∧
      t.getReg .x21 = BitVec.ofNat 64 15 ∧ t.getReg .x18 = BitVec.ofNat 64 j ∧
      RegsPreserved [.x5, .x21] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc psSymT42 psIndepT42 (psSub 42 3 psBlkT42 rfl (by decide)) s hpc
    (by simp [Result.obligs, psSymT42.res, Oblig.all])
  set t := psSymT42.res.st.toState s (psSymT42.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x5, .x21] s t := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilT42 s _
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_,
    by rw [hreg .x18 (by decide), h18], hreg, hmem⟩
  · rw [ht, SymState.toState_pc]
    simp only [psSymT42.res, E.eval, CmpOp.eval, h18]
    by_cases h : j = 15
    · subst h; decide
    · have hb : BitVec.ofNat 64 j ≠ 15#64 := fun heq => h (by
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [ht, SymState.toState_getReg]; simp only [psSymT42.res, RegFile.get, E.eval] <;> decide

/-- Dispatch triple at word `45`: `li t0, 25; li s5, 15; beq s2, t0, ps_m_carried`. -/
private theorem ps_triple45 (j : Nat) (hj : j < 42) (s : MachineState)
    (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 45)) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 3 3 t ∧
      t.pc = (if j = 25 then SG_PS_BASE + BitVec.ofNat 64 (4 * 71) else SG_PS_BASE + BitVec.ofNat 64 (4 * 48)) ∧
      t.getReg .x21 = BitVec.ofNat 64 15 ∧ t.getReg .x18 = BitVec.ofNat 64 j ∧
      RegsPreserved [.x5, .x21] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc psSymT45 psIndepT45 (psSub 45 3 psBlkT45 rfl (by decide)) s hpc
    (by simp [Result.obligs, psSymT45.res, Oblig.all])
  set t := psSymT45.res.st.toState s (psSymT45.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x5, .x21] s t := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilT45 s _
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_,
    by rw [hreg .x18 (by decide), h18], hreg, hmem⟩
  · rw [ht, SymState.toState_pc]
    simp only [psSymT45.res, E.eval, CmpOp.eval, h18]
    by_cases h : j = 25
    · subst h; decide
    · have hb : BitVec.ofNat 64 j ≠ 25#64 := fun heq => h (by
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [ht, SymState.toState_getReg]; simp only [psSymT45.res, RegFile.get, E.eval] <;> decide

/-- Dispatch triple at word `48`: `li t0, 34; li s5, 15; beq s2, t0, ps_m_carried`. -/
private theorem ps_triple48 (j : Nat) (hj : j < 42) (s : MachineState)
    (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 48)) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 3 3 t ∧
      t.pc = (if j = 34 then SG_PS_BASE + BitVec.ofNat 64 (4 * 71) else SG_PS_BASE + BitVec.ofNat 64 (4 * 51)) ∧
      t.getReg .x21 = BitVec.ofNat 64 15 ∧ t.getReg .x18 = BitVec.ofNat 64 j ∧
      RegsPreserved [.x5, .x21] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc psSymT48 psIndepT48 (psSub 48 3 psBlkT48 rfl (by decide)) s hpc
    (by simp [Result.obligs, psSymT48.res, Oblig.all])
  set t := psSymT48.res.st.toState s (psSymT48.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x5, .x21] s t := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilT48 s _
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_,
    by rw [hreg .x18 (by decide), h18], hreg, hmem⟩
  · rw [ht, SymState.toState_pc]
    simp only [psSymT48.res, E.eval, CmpOp.eval, h18]
    by_cases h : j = 34
    · subst h; decide
    · have hb : BitVec.ofNat 64 j ≠ 34#64 := fun heq => h (by
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [ht, SymState.toState_getReg]; simp only [psSymT48.res, RegFile.get, E.eval] <;> decide

/-- Dispatch triple at word `51`: `li t0, 41; li s5, 16; beq s2, t0, ps_m_carried`. -/
private theorem ps_triple51 (j : Nat) (hj : j < 42) (s : MachineState)
    (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 51)) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 3 3 t ∧
      t.pc = (if j = 41 then SG_PS_BASE + BitVec.ofNat 64 (4 * 71) else SG_PS_BASE + BitVec.ofNat 64 (4 * 54)) ∧
      t.getReg .x21 = BitVec.ofNat 64 16 ∧ t.getReg .x18 = BitVec.ofNat 64 j ∧
      RegsPreserved [.x5, .x21] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc psSymT51 psIndepT51 (psSub 51 3 psBlkT51 rfl (by decide)) s hpc
    (by simp [Result.obligs, psSymT51.res, Oblig.all])
  set t := psSymT51.res.st.toState s (psSymT51.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x5, .x21] s t := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilT51 s _
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_,
    by rw [hreg .x18 (by decide), h18], hreg, hmem⟩
  · rw [ht, SymState.toState_pc]
    simp only [psSymT51.res, E.eval, CmpOp.eval, h18]
    by_cases h : j = 41
    · subst h; decide
    · have hb : BitVec.ofNat 64 j ≠ 41#64 := fun heq => h (by
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [ht, SymState.toState_getReg]; simp only [psSymT51.res, RegFile.get, E.eval] <;> decide


/-! ### `ps_mid_zero` (`[12..14]`) -/

private theorem ps_mid_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 24) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_MIDBUF + 192#64 →
      ∃ t,
        Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 15) ∧
        (∀ k : Nat, i ≤ k → k < 24 → t.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6
    have hi_lt : i < 24 := by omega
    have hobl : psSymMZ.res.obligs s := by
      simp only [Result.obligs, psSymMZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc psSymMZ psIndepMZ (psSub 12 3 psBlkMZ rfl (by decide)) s hpc hobl
    set s1 := psSymMZ.res.st.toState s (psSymMZ.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1)) (by simp)
      simp only [psSymMZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_z : s1.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i)) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp only [psSymMZ.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero, ↓reduceIte]
    have hnext : ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
    have hcmp : (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_MIDBUF + 192#64) = decide (i + 1 < 24) := by
      rw [hnext, bv_ult_eq]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 24 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 15) := by
        rw [hs1, SymState.toState_pc]; simp only [psSymMZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 24) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s1, Steps.of_eq hst (by simp [psSymMZ.res]) (by simp [psSymMZ.res]), hs1_pc, ?_, hreg1, ?_⟩
      · intro k hk1 hk2; have hkEq : k = i := by omega
        subst hkEq; exact hs1_z
      · exact hmem1.mono (fun a ha rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 12) := by
        rw [hs1, SymState.toState_pc]; simp only [psSymMZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 24 by omega, decide_true, ↓reduceIte]; decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [psSymMZ.res, RegFile.get, E.eval, BinOp.eval, h5, hnext])
          (by rw [hreg1 .x6 (by decide), h6])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [psSymMZ.res]; omega) (by simp [psSymMZ.res]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : i + 1 ≤ k
        · exact htz k hgt hk2
        · have hkEq : k = i := by omega
          subst hkEq
          rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hs1_z
      · refine (hmem1.mono ?_).trans (hmemT.mono ?_) <;>
          (intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192) (by simp); omega)

/-! ### `ps_chain_loop` (`[20..36]`) -/

private theorem ps_chain_loop (sig : Sig) :
    ∀ (rem i : Nat) (_hi : i + rem = N_CHAIN) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 20) →
      SigInMem s sig →
      MidBufHolds s ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (6 * i)) →
      (∀ k < 15 * i, s.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = BitVec.ofNat 64 N_CHAIN →
      s.getReg .x20 = BitVec.ofNat 64 (6 * i) →
      ∃ t,
        Steps signImage s (118 * rem) (118 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 37) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2025) ∧
        t.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * N_CHAIN) ∧
        t.getReg .x20 = BitVec.ofNat 64 810 ∧
        MidBufHolds t ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 810) ∧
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
    -- `[20..22]` + JAL `store_le_bytes` (8 B)
    have hobl1 : psSymC1.res.obligs s := by
      simp only [Result.obligs, psSymC1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst1 := symRun_reloc psSymC1 psIndepC1 (psSub 20 3 psBlkC1 rfl (by decide)) s hpc hobl1
    set s1 := psSymC1.res.st.toState s (psSymC1.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 23) := by
      rw [hs1, SymState.toState_pc]; simp only [psSymC1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilC1 s _
    have hfj1 : fetch signImage s1 = some (.base (.JAL .x1 (-120#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 23 0xf89ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ1 := Steps.of_jal_ra hfj1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-120#21)) with hs2
    obtain ⟨s3, hstS1, hs3_pc, hs3_b, hs3_bout, hs3_mout, hregS1⟩ :=
      storeLeBytes_spec codeAt_SG_store_le_bytes s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide)
        (BitVec.ofNat 64 (80 + 15 * i)) (sigChainNode sig ⟨i, hi_lt⟩).1 8 (by decide) (by decide)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymC1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymC1.res, RegFile.get, E.eval, Addr.eval, h9, hcn.1])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymC1.res, RegFile.get, E.eval])
    have hs3_pc' : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 24) := by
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
    -- `[24..27]` + JAL `store_le_bytes` (7 B)
    have hobl2 : psSymC2.res.obligs s3 := by
      simp only [Result.obligs, psSymC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst2 := symRun_reloc psSymC2 psIndepC2 (psSub 24 4 psBlkC2 rfl (by decide)) s3 hs3_pc' hobl2
    set s4 := psSymC2.res.st.toState s3 (psSymC2.res.pc.eval s3 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 28) := by
      rw [hs4, SymState.toState_pc]; simp only [psSymC2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x10, .x11, .x12, .x21] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil psMemNilC2 s3 _
    have hs3_hi : s3.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64) = (sigChainNode sig ⟨i, hi_lt⟩).2.1.zeroExtend 64 := by
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
      rw [ha, hmem03 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
      exact hcn.2.1
    have hfj2 : fetch signImage s4 = some (.base (.JAL .x1 (-140#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 28 0xf75ff0ef#32 rfl s4 hs4_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfj2
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (-140#21)) with hs5
    obtain ⟨s6, hstS2, hs6_pc, hs6_b, hs6_bout, hs6_mout, hregS2⟩ :=
      storeLeBytes_spec codeAt_SG_store_le_bytes s5 (by change s4.pc + _ = _; rw [hs4_pc]; decide)
        (BitVec.ofNat 64 (80 + 15 * i + 8)) ((sigChainNode sig ⟨i, hi_lt⟩).2.1.zeroExtend 64) 7 (by decide) (by decide)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [psSymC2.res, RegFile.get, E.eval, BinOp.eval, hs3_8]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp [psSymC2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_9, hs3_hi])
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]; simp [psSymC2.res, RegFile.get, E.eval])
    have hs6_pc' : s6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 29) := by
      rw [hs6_pc, hs5, jal_getReg_x1, hs4_pc]; decide
    have hmem06 : MemEqOutside [(80, 2952)] s s6 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      rw [hs6_mout a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hs5, jal_getMem, hmem2, hmem03 a ha]
    have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (6 * i) := by
      rw [hregS2 .x20 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x20 (by decide),
        hregS1 .x20 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x20 (by decide), h20]
    have hs6_21 : s6.getReg .x21 = (sigChainNode sig ⟨i, hi_lt⟩).2.1.zeroExtend 64 := by
      rw [hregS2 .x21 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
      simp [psSymC2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3_9, hs3_hi]
    -- `[29..30]` + JAL `bit_put`
    have hst3 := symRun_reloc psSymC3 psIndepC3 (psSub 29 2 psBlkC3 rfl (by decide)) s6 hs6_pc'
      (by simp [Result.obligs, psSymC3.res, Oblig.all])
    set s7 := psSymC3.res.st.toState s6 (psSymC3.res.pc.eval s6 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hs7
    have hs7_pc : s7.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 31) := by
      rw [hs7, SymState.toState_pc]; simp only [psSymC3.res, E.eval]; decide
    have hreg3 : RegsPreserved [.x10, .x11] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmem3 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil psMemNilC3 s6 _
    have hfj3 : fetch signImage s7 = some (.base (.JAL .x1 (-240#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 31 0xf11ff0ef#32 rfl s7 hs7_pc]; rfl
    have hstJ3 := Steps.of_jal_ra hfj3
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-240#21)) with hs8
    have hmid8 : MidBufHolds s8 ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (6 * i)) := fun k hk => by
      have h1 : s8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hs8, jal_getMem, hmem3]
      rw [h1, hmem06.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; right
          simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
      exact hmid k hk
    set midVal : Word := BitVec.ofNat 64 (((sigAllMid sig).zeroExtend 1536).extractLsb' (6 * i) 6).toNat
    have hmidVal_lt : midVal.toNat < 2 ^ 24 := by
      rw [bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))]
      exact lt_trans (BitVec.isLt _) (by decide)
    obtain ⟨s9, hstBP, hs9_pc, hs9_mid, hregBP, hs9_bout, hs9_mout⟩ :=
      bitPut_spec codeAt_SG_bit_put s8 (by change s7.pc + _ = _; rw [hs7_pc]; decide)
        ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (6 * i)) hmid8
        (6 * i) (by omega) midVal hmidVal_lt
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]; simp [psSymC3.res, RegFile.get, E.eval, hs6_20])
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [psSymC3.res, RegFile.get, E.eval, BinOp.eval, hs6_21, show (56#64 : Word).toNat % 64 = 56 from rfl]
            exact hec_mid)
    have hs9_pc' : s9.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 32) := by
      rw [hs9_pc, hs8, jal_getReg_x1, hs7_pc]; decide
    -- `[32..36]` loop advance
    have hst4 := symRun_reloc psSymC4 psIndepC4 (psSub 32 5 psBlkC4 rfl (by decide)) s9 hs9_pc'
      (by simp [Result.obligs, psSymC4.res, Oblig.all])
    set s10 := psSymC4.res.st.toState s9 (psSymC4.res.pc.eval s9 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs10
    have hreg4 : RegsPreserved [.x8, .x9, .x18, .x20] s9 s10 := SymState.regsPreserved (by decide) s9 _
    have hmem4 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil psMemNilC4 s9 _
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
      rw [hs10, SymState.toState_getReg]; simp only [psSymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x8 (by decide), h8]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hs10_9 : s10.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [psSymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x9 (by decide), h9]
      apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
    have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 (6 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [psSymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x20 (by decide), h20]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hs10_mid : MidBufHolds s10 ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (6 * (i + 1))) := fun k hk => by
      have h1 : s10.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s9.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmem4]
      rw [h1, hs9_mid k hk]
      have hvalTo : midVal.toNat = (((sigAllMid sig).zeroExtend 1536).extractLsb' (6 * i) 6).toNat :=
        bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))
      rw [hvalTo, maskLow1536_or_extract _ (6 * i) 6 (by omega), show 6 * i + 6 = 6 * (i + 1) by omega]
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
    have hst010 : Steps signImage s 118 118 s10 :=
      Steps.of_eq (((((((((hst1.trans hstJ1).trans hstS1).trans hst2).trans hstJ2).trans hstS2).trans hst3).trans hstJ3).trans hstBP).trans hst4)
        (by simp [psSymC1.res, psSymC2.res, psSymC3.res, psSymC4.res])
        (by simp [psSymC1.res, psSymC2.res, psSymC3.res, psSymC4.res])
    cases m with
    | zero =>
      have hs10_pc : s10.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 37) := by
        rw [hs10, SymState.toState_pc]; simp only [psSymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg09 .x18 (by decide), hreg09 .x19 (by decide), h18, h19, hcmp,
          show ¬ (i + 1 < N_CHAIN) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hiEq : i + 1 = N_CHAIN := by omega
      refine ⟨s10, by simpa using hst010, hs10_pc,
        by rw [hs10_8, hiEq]; rfl, by rw [hs10_9, hiEq], by rw [hs10_20, hiEq]; rfl,
        by rw [show 810 = 6 * (i + 1) by unfold N_CHAIN at hiEq; omega]; exact hs10_mid,
        by intro k hk; exact hs10_bytes k (by unfold N_CHAIN at hiEq; omega), hreg010, hmem010⟩
    | succ m' =>
      have hs10_pc : s10.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 20) := by
        rw [hs10, SymState.toState_pc]; simp only [psSymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg09 .x18 (by decide), hreg09 .x19 (by decide), h18, h19, hcmp,
          show i + 1 < N_CHAIN by omega, decide_true, ↓reduceIte]; decide
      have hsig10 : SigInMem s10 sig := SigInMem.of_memEqOutside hsig hmem010 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> decide)
      obtain ⟨t, hstT, htpc, ht8, ht9, ht20, htmid, htbytes, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s10 hs10_pc hsig10 hs10_mid hs10_bytes hs10_8 hs10_9
          (by rw [hs10, SymState.toState_getReg]; simp only [psSymC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x18 (by decide), h18, bv_ofNat_add])
          (by rw [hreg010 .x19 (by decide), h19]) hs10_20
      refine ⟨t, Steps.of_eq (hst010.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ht20, htmid, htbytes,
        hreg010.trans hregT (fun _ h => h) (fun _ h => h), hmem010.trans hmemT⟩

/-! ### `ps_merkle_dispatch` (`[39..55]`) and `ps_merkle_loop` (`[39..98]`) -/

/-- `ps_merkle_dispatch` (`[39..55]`, gc-F5): five triples `li t0, j; li s5, P; beq s2, t0, ps_m_carried`, then
    `li s5, 0; nop` into `ps_m_uncarried`. -/
private theorem ps_merkle_dispatch (j : Nat) (hj : j < N_MERKLE) (s : MachineState)
    (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 39))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ st t,
      st ≤ 17 ∧
      Steps signImage s st st t ∧
      t.pc = (if psCarryP j = 0 then SG_PS_BASE + BitVec.ofNat 64 (4 * 56)
              else SG_PS_BASE + BitVec.ofNat 64 (4 * 71)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (psCarryP j) ∧
      RegsPreserved [.x5, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj42 : j < 42 := hj
  obtain ⟨t1, hs1, hpc1, h21a, h18a, hr1, hm1⟩ := ps_triple39 j hj42 s hpc h18
  by_cases h5 : j = 5
  · subst h5
    exact ⟨3, t1, by decide, hs1, by rw [hpc1]; rfl, by rw [h21a]; rfl, hr1, hm1⟩
  rw [if_neg h5] at hpc1
  obtain ⟨t2, hs2, hpc2, h21b, h18b, hr2, hm2⟩ := ps_triple42 j hj42 t1 hpc1 h18a
  have hr12 : RegsPreserved [.x5, .x21] s t2 := hr1.trans hr2 (fun _ h => h) (fun _ h => h)
  have hm12 : ∀ a, t2.getMem a = s.getMem a := fun a => (hm2 a).trans (hm1 a)
  by_cases h15 : j = 15
  · subst h15
    exact ⟨6, t2, by decide, hs1.trans hs2, by rw [hpc2]; rfl, by rw [h21b]; rfl, hr12, hm12⟩
  rw [if_neg h15] at hpc2
  obtain ⟨t3, hs3, hpc3, h21c, h18c, hr3, hm3⟩ := ps_triple45 j hj42 t2 hpc2 h18b
  have hr13 : RegsPreserved [.x5, .x21] s t3 := hr12.trans hr3 (fun _ h => h) (fun _ h => h)
  have hm13 : ∀ a, t3.getMem a = s.getMem a := fun a => (hm3 a).trans (hm12 a)
  by_cases h25 : j = 25
  · subst h25
    exact ⟨9, t3, by decide, (hs1.trans hs2).trans hs3, by rw [hpc3]; rfl, by rw [h21c]; rfl, hr13, hm13⟩
  rw [if_neg h25] at hpc3
  obtain ⟨t4, hs4, hpc4, h21d, h18d, hr4, hm4⟩ := ps_triple48 j hj42 t3 hpc3 h18c
  have hr14 : RegsPreserved [.x5, .x21] s t4 := hr13.trans hr4 (fun _ h => h) (fun _ h => h)
  have hm14 : ∀ a, t4.getMem a = s.getMem a := fun a => (hm4 a).trans (hm13 a)
  by_cases h34 : j = 34
  · subst h34
    exact ⟨12, t4, by decide, ((hs1.trans hs2).trans hs3).trans hs4, by rw [hpc4]; rfl, by rw [h21d]; rfl, hr14, hm14⟩
  rw [if_neg h34] at hpc4
  obtain ⟨t5, hs5, hpc5, h21e, h18e, hr5, hm5⟩ := ps_triple51 j hj42 t4 hpc4 h18d
  have hr15 : RegsPreserved [.x5, .x21] s t5 := hr14.trans hr5 (fun _ h => h) (fun _ h => h)
  have hm15 : ∀ a, t5.getMem a = s.getMem a := fun a => (hm5 a).trans (hm14 a)
  by_cases h41 : j = 41
  · subst h41
    exact ⟨15, t5, by decide, (((hs1.trans hs2).trans hs3).trans hs4).trans hs5, by rw [hpc5]; rfl,
      by rw [h21e]; rfl, hr15, hm15⟩
  rw [if_neg h41] at hpc5
  have hcp0 : psCarryP j = 0 := by unfold psCarryP; simp [h5, h15, h25, h34, h41]
  have hst6 := symRun_reloc psSymT54 psIndepT54 (psSub 54 2 psBlkT54 rfl (by decide)) t5 hpc5
    (by simp [Result.obligs, psSymT54.res, Oblig.all])
  set t6 := psSymT54.res.st.toState t5 (psSymT54.res.pc.eval t5 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with ht6
  have hr6 : RegsPreserved [.x21] t5 t6 := SymState.regsPreserved (by decide) t5 _
  have hm6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil psMemNilT54 t5 _
  refine ⟨17, t6, le_rfl, Steps.of_eq (((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hst6)
      rfl rfl, ?_, ?_,
    hr15.trans hr6 (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm), fun a => (hm6 a).trans (hm15 a)⟩
  · rw [ht6, SymState.toState_pc, hcp0, if_pos rfl]; simp only [psSymT54.res, E.eval]; decide
  · rw [ht6, SymState.toState_getReg, hcp0]; simp only [psSymT54.res, RegFile.get, E.eval] <;> decide

private theorem ps_merkle_loop (sig : Sig) :
    ∀ (rem j : Nat) (_hj : j + rem = N_MERKLE) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 39) →
      s.getReg .x2 = PS_SP_FRAME →
      SigInMem s sig →
      MidBufHolds s ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff j)) →
      (∀ k < psByteOff j, s.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + psByteOff j) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 N_MERKLE →
      s.getReg .x20 = BitVec.ofNat 64 (psBitOff j) →
      ∃ st t,
        st ≤ 150 * rem ∧
        Steps signImage s st st t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 99) ∧
        MidBufHolds t ((sigAllMid sig).zeroExtend 1536) ∧
        (∀ k < 2603, t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro j hj _ s hpc h2 hsig hmid hbytes h8 h9 h18 h19 h20
    have hj_lt : j < N_MERKLE := by omega
    have hj42 : j < 42 := hj_lt
    have hmn := hsig.2.1 ⟨j, hj_lt⟩
    obtain ⟨stD, sD, hstD_le, hstD, hsD_pc, hsD_21, hregD, hmemD⟩ :=
      ps_merkle_dispatch j hj_lt s hpc h18
    have hsD_2 : sD.getReg .x2 = PS_SP_FRAME := by rw [hregD .x2 (by decide), h2]
    have hsD_8 : sD.getReg .x8 = BitVec.ofNat 64 (80 + psByteOff j) := by rw [hregD .x8 (by decide), h8]
    have hsD_9 : sD.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregD .x9 (by decide), h9]
    have hsD_20 : sD.getReg .x20 = BitVec.ofNat 64 (psBitOff j) := by rw [hregD .x20 (by decide), h20]
    have hmidD : MidBufHolds sD ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff j)) := fun k hk => by
      have h1 : sD.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmemD]
      rw [h1, hmid k hk]
    have hbytesD : ∀ k < psByteOff j, sD.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := fun k hk => by
      have h1 : sD.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [hmemD]
      rw [h1, hbytes k hk]
    have hbody : ∃ stB sB,
        stB ≤ 130 ∧
        Steps signImage sD stB stB sB ∧
        sB.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 96) ∧
        sB.getReg .x8 = BitVec.ofNat 64 (80 + psByteOff (j + 1)) ∧
        sB.getReg .x20 = BitVec.ofNat 64 (psBitOff (j + 1)) ∧
        MidBufHolds sB ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff (j + 1))) ∧
        (∀ k < psByteOff (j + 1), sB.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x20, .x21, .x28, .x29, .x30, .x31] sD sB ∧
        MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD sB := by
      by_cases hcp : psCarryP j = 0
      · -- Uncarried `[56..70]`
        have hsD_pc' : sD.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 56) := by rw [hsD_pc, if_pos hcp]
        have hbo_le : psByteOff j + 14 ≤ 2603 := by have := psByteOff_le j hj42; rwa [if_pos hcp] at this
        have hmo_le : psBitOff j + 13 ≤ 1360 := by have := psBitOff_le j hj42; rwa [if_pos hcp] at this
        obtain ⟨hem_lo, hem_hi, hem_mid⟩ := encodeSig_merkle_uncarried sig ⟨j, hj_lt⟩ hcp
        -- `[56..58]` + JAL `store_le_bytes` (8 B)
        have hoblU1 : psSymMU1.res.obligs sD := by
          simp only [Result.obligs, psSymMU1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsD_9, BitVec.add_zero]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU1 := symRun_reloc psSymMU1 psIndepMU1 (psSub 56 3 psBlkMU1 rfl (by decide)) sD hsD_pc' hoblU1
        set u1 := psSymMU1.res.st.toState sD (psSymMU1.res.pc.eval sD + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 56)) - 0x1000#64)) with hu1
        have hu1_pc : u1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 59) := by rw [hu1, SymState.toState_pc]; simp only [psSymMU1.res, E.eval]; decide
        have hregU1 : RegsPreserved [.x10, .x11, .x12] sD u1 := SymState.regsPreserved (by decide) sD _
        have hmemU1 : ∀ a, u1.getMem a = sD.getMem a := SymState.memEq_of_nil psMemNilMU1 sD _
        have hfjU1 : fetch signImage u1 = some (.base (.JAL .x1 (-264#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig 59 0xef9ff0ef#32 rfl u1 hu1_pc]; rfl
        have hstJU1 := Steps.of_jal_ra hfjU1
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-264#21)) with hu2
        obtain ⟨u3, hstSU1, hu3_pc, hu3_b, hu3_bout, hu3_mout, hregSU1⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes u2 (by change u1.pc + _ = _; rw [hu1_pc]; decide)
            (BitVec.ofNat 64 (80 + psByteOff j)) (sigMerkleNode sig ⟨j, hj_lt⟩).1 8 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [psSymMU1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [psSymMU1.res, RegFile.get, E.eval, Addr.eval, hsD_9, hmemD, hmn.1])
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [psSymMU1.res, RegFile.get, E.eval])
        have hu3_pc' : u3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 60) := by rw [hu3_pc, hu2, jal_getReg_x1, hu1_pc]; decide
        have hmem03 : MemEqOutside [(80, 2952)] sD u3 := fun a ha => by
          have h0 := ha (80, 2952) (by simp)
          rw [hu3_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hu2, jal_getMem, hmemU1]
        have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (80 + psByteOff j) := by
          rw [hregSU1 .x8 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x8 (by decide), hsD_8]
        have hu3_9 : u3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregSU1 .x9 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x9 (by decide), hsD_9]
        -- `[60..63]` + JAL `store_le_bytes` (6 B)
        have hoblU2 : psSymMU2.res.obligs u3 := by
          simp only [Result.obligs, psSymMU2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU2 := symRun_reloc psSymMU2 psIndepMU2 (psSub 60 4 psBlkMU2 rfl (by decide)) u3 hu3_pc' hoblU2
        set u4 := psSymMU2.res.st.toState u3 (psSymMU2.res.pc.eval u3 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hu4
        have hu4_pc : u4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 64) := by rw [hu4, SymState.toState_pc]; simp only [psSymMU2.res, E.eval]; decide
        have hregU2 : RegsPreserved [.x10, .x11, .x12, .x21] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemU2 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil psMemNilMU2 u3 _
        have hu3_hi : u3.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64) = (sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64 := by
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, hmem03 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemD, hmn.2.1]
        have hfjU2 : fetch signImage u4 = some (.base (.JAL .x1 (-284#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig 64 0xee5ff0ef#32 rfl u4 hu4_pc]; rfl
        have hstJU2 := Steps.of_jal_ra hfjU2
        set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (-284#21)) with hu5
        obtain ⟨u6, hstSU2, hu6_pc, hu6_b, hu6_bout, hu6_mout, hregSU2⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes u5 (by change u4.pc + _ = _; rw [hu4_pc]; decide)
            (BitVec.ofNat 64 (80 + psByteOff j + 8)) ((sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64) 6 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [psSymMU2.res, RegFile.get, E.eval, BinOp.eval, hu3_8]
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp [psSymMU2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3_9, hu3_hi])
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]; simp [psSymMU2.res, RegFile.get, E.eval])
        have hu6_pc' : u6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hu6_pc, hu5, jal_getReg_x1, hu4_pc]; decide
        have hmem06 : MemEqOutside [(80, 2952)] sD u6 := fun a ha => by
          have h0 := ha (80, 2952) (by simp)
          rw [hu6_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hu5, jal_getMem, hmemU2, hmem03 a ha]
        have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 (psBitOff j) := by
          rw [hregSU2 .x20 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x20 (by decide),
            hregSU1 .x20 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x20 (by decide), hsD_20]
        have hu6_21 : u6.getReg .x21 = (sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64 := by
          rw [hregSU2 .x21 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
          simp [psSymMU2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu3_9, hu3_hi]
        -- `[65..66]` + JAL `bit_put`
        have hstU3 := symRun_reloc psSymMU3 psIndepMU3 (psSub 65 2 psBlkMU3 rfl (by decide)) u6 hu6_pc'
          (by simp [Result.obligs, psSymMU3.res, Oblig.all])
        set u7 := psSymMU3.res.st.toState u6 (psSymMU3.res.pc.eval u6 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 65)) - 0x1000#64)) with hu7
        have hu7_pc : u7.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 67) := by rw [hu7, SymState.toState_pc]; simp only [psSymMU3.res, E.eval]; decide
        have hregU3 : RegsPreserved [.x10, .x11] u6 u7 := SymState.regsPreserved (by decide) u6 _
        have hmemU3 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil psMemNilMU3 u6 _
        have hfjU3 : fetch signImage u7 = some (.base (.JAL .x1 (-384#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig 67 0xe81ff0ef#32 rfl u7 hu7_pc]; rfl
        have hstJU3 := Steps.of_jal_ra hfjU3
        set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 (-384#21)) with hu8
        have hmidU8 : MidBufHolds u8 ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff j)) := fun k hk => by
          have h1 : u8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = u6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hu8, jal_getMem, hmemU3]
          rw [h1, hmem06.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hmidD k hk
        set midVal : Word := BitVec.ofNat 64 (((sigAllMid sig).zeroExtend 1536).extractLsb' (psBitOff j) 13).toNat
        have hmidVal_lt : midVal.toNat < 2 ^ 24 := by
          rw [bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))]; exact lt_trans (BitVec.isLt _) (by decide)
        obtain ⟨u9, hstBP, hu9_pc, hu9_mid, hregBP, hu9_bout, hu9_mout⟩ :=
          bitPut_spec codeAt_SG_bit_put u8 (by change u7.pc + _ = _; rw [hu7_pc]; decide)
            ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff j)) hmidU8
            (psBitOff j) (by omega) midVal hmidVal_lt
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]; simp [psSymMU3.res, RegFile.get, E.eval, hu6_20])
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [psSymMU3.res, RegFile.get, E.eval, BinOp.eval, hu6_21, show (48#64 : Word).toNat % 64 = 48 from rfl]
                exact hem_mid)
        have hu9_pc' : u9.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 68) := by rw [hu9_pc, hu8, jal_getReg_x1, hu7_pc]; decide
        -- `[68..70]` advance + jump to `[96]`
        have hstU4 := symRun_reloc psSymMU4 psIndepMU4 (psSub 68 3 psBlkMU4 rfl (by decide)) u9 hu9_pc'
          (by simp [Result.obligs, psSymMU4.res, Oblig.all])
        set u10 := psSymMU4.res.st.toState u9 (psSymMU4.res.pc.eval u9 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 68)) - 0x1000#64)) with hu10
        have hregU4 : RegsPreserved [.x8, .x20] u9 u10 := SymState.regsPreserved (by decide) u9 _
        have hmemU4 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil psMemNilMU4 u9 _
        have hreg09 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x21, .x28, .x29] sD u9 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregBP r (fun hm => hr (reg_mem_of_subset rfl hm)), hu8, jal_getReg_ne _ _ _ hr1,
            hregU3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSU2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu5, jal_getReg_ne _ _ _ hr1,
            hregU2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSU1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu2, jal_getReg_ne _ _ _ hr1,
            hregU1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        refine ⟨111, u10, by decide,
          Steps.of_eq (((((((((hstU1.trans hstJU1).trans hstSU1).trans hstU2).trans hstJU2).trans hstSU2).trans hstU3).trans hstJU3).trans hstBP).trans hstU4)
            (by simp [psSymMU1.res, psSymMU2.res, psSymMU3.res, psSymMU4.res])
            (by simp [psSymMU1.res, psSymMU2.res, psSymMU3.res, psSymMU4.res]),
          by rw [hu10, SymState.toState_pc]; simp only [psSymMU4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_,
          hreg09.trans hregU4 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm), ?_⟩
        · rw [hu10, SymState.toState_getReg]; simp only [psSymMU4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x8 (by decide), hsD_8]
          rw [psByteOff_succ j hj42, if_pos hcp]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        · rw [hu10, SymState.toState_getReg]; simp only [psSymMU4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x20 (by decide), hsD_20]
          rw [psBitOff_succ j hj42, if_pos hcp]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        · intro k hk
          have h1 : u10.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = u9.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hmemU4]
          rw [h1, hu9_mid k hk, psBitOff_succ j hj42, if_pos hcp]
          have hvalTo : midVal.toNat = (((sigAllMid sig).zeroExtend 1536).extractLsb' (psBitOff j) 13).toNat :=
            bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))
          rw [hvalTo, maskLow1536_or_extract _ (psBitOff j) 13 (by omega)]
        · intro k hk
          rw [psByteOff_succ j hj42, if_pos hcp] at hk
          have h1 : u10.getByte (BitVec.ofNat 64 (80 + k)) = u6.getByte (BitVec.ofNat 64 (80 + k)) := by
            have ha : u10.getByte (BitVec.ofNat 64 (80 + k)) = u9.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hmemU4]
            rw [ha, hu9_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_MIDBUF]; omega)]
            unfold MachineState.getByte; rw [hu8, jal_getMem, hmemU3]
          rw [h1]
          by_cases hprev : k < psByteOff j
          · rw [hu6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h2 : u5.getByte (BitVec.ofNat 64 (80 + k)) = u3.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hu5, jal_getMem, hmemU2]
            rw [h2, hu3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h3 : u2.getByte (BitVec.ofNat 64 (80 + k)) = sD.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hu2, jal_getMem, hmemU1]
            rw [h3, hbytesD k hprev]
          · by_cases hlo8 : k < psByteOff j + 8
            · set b := k - psByteOff j
              have hb : b < 8 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + psByteOff j) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [hu6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
              have h2 : u5.getByte (BitVec.ofNat 64 (80 + k)) = u3.getByte (BitVec.ofNat 64 (80 + k)) := by
                unfold MachineState.getByte; rw [hu5, jal_getMem, hmemU2]
              rw [h2, haddr, hu3_b b hb, hem_lo b hb, show psByteOff j + b = k by omega]
            · set b := k - (psByteOff j + 8)
              have hb : b < 6 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + psByteOff j + 8) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [haddr, hu6_b b hb, hem_hi b hb, show psByteOff j + 8 + b = k by omega]
        · intro a ha
          have h0 := ha (80, 2952) (by simp)
          have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
          rw [hmemU4, hu9_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hu8, jal_getMem, hmemU3, hmem06 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0)]
      · -- Carried `[71..95]`
        have hsD_pc' : sD.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 71) := by rw [hsD_pc, if_neg hcp]
        have hP_rng : 11 ≤ psCarryP j ∧ psCarryP j ≤ 16 := psCarryP_rng j hcp
        have hbo_le : psByteOff j + 12 ≤ 2603 := by have := psByteOff_le j hj42; rwa [if_neg hcp] at this
        have hmo_le : psBitOff j + (29 - psCarryP j) ≤ 1360 := by
          have := psBitOff_le j hj42; rwa [if_neg hcp] at this
        set P := psCarryP j
        set lo64 := (sigMerkleNode sig ⟨j, hj_lt⟩).1
        set hi61 := (sigMerkleNode sig ⟨j, hj_lt⟩).2.1.zeroExtend 64
        set v0 := (lo64 >>> P) ||| (hi61 <<< (64 - P))
        set v1 := hi61 >>> P
        obtain ⟨hem_lo, hem_hi, hem_mid, hem_lt⟩ := encodeSig_merkle_carried sig ⟨j, hj_lt⟩ hcp
        have hPmod : (BitVec.ofNat 64 P).toNat % 64 = P := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        have h64Pmod : (64#64 - BitVec.ofNat 64 P).toNat % 64 = 64 - P := by
          rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
        -- `[71..82]` + JAL `store_le_bytes` (8 B)
        have hoblC1 : psSymMC1.res.obligs sD := by
          simp only [Result.obligs, psSymMC1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsD_9, hsD_2, BitVec.add_zero]
          refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, PS_SP_FRAME, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; try omega))
        have hstC1 := symRun_reloc psSymMC1 psIndepMC1 (psSub 71 12 psBlkMC1 rfl (by decide)) sD hsD_pc' hoblC1
        set c1 := psSymMC1.res.st.toState sD (psSymMC1.res.pc.eval sD + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 71)) - 0x1000#64)) with hc1
        have hc1_pc : c1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 83) := by rw [hc1, SymState.toState_pc]; simp only [psSymMC1.res, E.eval]; decide
        have hregC1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] sD c1 := SymState.regsPreserved (by decide) sD _
        have hmemC1 : MemEqOutside [(PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c1 := by
          rw [hc1]; apply SymState.memEqOutside sD _
          intro kv hkv a ha
          have h0 := ha (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [psSymMC1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hsD_2] at heq
          have := congrArg BitVec.toNat heq; simp only [PS_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hsD_hi : sD.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64) = hi61 := by
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, hmemD, hmn.2.1]
        have hc1_v1 : c1.getMem (PS_SP_FRAME + 56#64) = v1 := by
          rw [hc1, SymState.toState_getMem]
          simp only [psSymMC1.res, memEval, Addr.eval, E.eval, BinOp.eval, hsD_2, hsD_9, hsD_21, ↓reduceIte, hsD_hi, hPmod]; rfl
        have hfjC1 : fetch signImage c1 = some (.base (.JAL .x1 (-360#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig 83 0xe99ff0ef#32 rfl c1 hc1_pc]; rfl
        have hstJC1 := Steps.of_jal_ra hfjC1
        set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 (-360#21)) with hc2
        obtain ⟨c3, hstSC1, hc3_pc, hc3_b, hc3_bout, hc3_mout, hregSC1⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes c2 (by change c1.pc + _ = _; rw [hc1_pc]; decide)
            (BitVec.ofNat 64 (80 + psByteOff j)) v0 8 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]; simp [psSymMC1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp only [psSymMC1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsD_9, hsD_21, BitVec.add_zero, hsD_hi, hmemD, hmn.1, hPmod, h64Pmod]; rfl)
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]; simp [psSymMC1.res, RegFile.get, E.eval])
        have hc3_pc' : c3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 84) := by rw [hc3_pc, hc2, jal_getReg_x1, hc1_pc]; decide
        have hmem03 : MemEqOutside [(80, 2952), (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c3 := fun a ha => by
          have h0 := ha (80, 2952) (by simp); have h1 := ha (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          rw [hc3_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hc2, jal_getMem, hmemC1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1)]
        have hc3_2 : c3.getReg .x2 = PS_SP_FRAME := by
          rw [hregSC1 .x2 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x2 (by decide), hsD_2]
        have hc3_8 : c3.getReg .x8 = BitVec.ofNat 64 (80 + psByteOff j) := by
          rw [hregSC1 .x8 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x8 (by decide), hsD_8]
        have hc3_v1 : c3.getMem (PS_SP_FRAME + 56#64) = v1 := by
          rw [hc3_mout _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [PS_SP_FRAME]; omega),
            hc2, jal_getMem, hc1_v1]
        -- `[84..86]` + JAL `store_le_bytes` (4 B)
        have hoblC2 : psSymMC2.res.obligs c3 := by
          simp only [Result.obligs, psSymMC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc3_2]; decide
        have hstC2 := symRun_reloc psSymMC2 psIndepMC2 (psSub 84 3 psBlkMC2 rfl (by decide)) c3 hc3_pc' hoblC2
        set c4 := psSymMC2.res.st.toState c3 (psSymMC2.res.pc.eval c3 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 84)) - 0x1000#64)) with hc4
        have hc4_pc : c4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 87) := by rw [hc4, SymState.toState_pc]; simp only [psSymMC2.res, E.eval]; decide
        have hregC2 : RegsPreserved [.x10, .x11, .x12] c3 c4 := SymState.regsPreserved (by decide) c3 _
        have hmemC2 : ∀ a, c4.getMem a = c3.getMem a := SymState.memEq_of_nil psMemNilMC2 c3 _
        have hfjC2 : fetch signImage c4 = some (.base (.JAL .x1 (-376#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig 87 0xe89ff0ef#32 rfl c4 hc4_pc]; rfl
        have hstJC2 := Steps.of_jal_ra hfjC2
        set c5 := (c4.setReg .x1 (c4.pc + 4#64)).setPC (c4.pc + signExtend21 (-376#21)) with hc5
        obtain ⟨c6, hstSC2, hc6_pc, hc6_b, hc6_bout, hc6_mout, hregSC2⟩ :=
          storeLeBytes_spec codeAt_SG_store_le_bytes c5 (by change c4.pc + _ = _; rw [hc4_pc]; decide)
            (BitVec.ofNat 64 (80 + psByteOff j + 8)) v1 4 (by decide) (by decide)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp only [psSymMC2.res, RegFile.get, E.eval, BinOp.eval, hc3_8]
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp [psSymMC2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hc3_2, hc3_v1])
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]; simp [psSymMC2.res, RegFile.get, E.eval])
        have hc6_pc' : c6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 88) := by rw [hc6_pc, hc5, jal_getReg_x1, hc4_pc]; decide
        have hmem06 : MemEqOutside [(80, 2952), (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c6 := fun a ha => by
          have h0 := ha (80, 2952) (by simp)
          rw [hc6_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            hc5, jal_getMem, hmemC2, hmem03 a ha]
        have hc6_2 : c6.getReg .x2 = PS_SP_FRAME := by
          rw [hregSC2 .x2 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x2 (by decide), hc3_2]
        have hc6_20 : c6.getReg .x20 = BitVec.ofNat 64 (psBitOff j) := by
          rw [hregSC2 .x20 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x20 (by decide),
            hregSC1 .x20 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x20 (by decide), hsD_20]
        have hc6_v1 : c6.getMem (PS_SP_FRAME + 56#64) = v1 := by
          rw [hc6_mout _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [PS_SP_FRAME]; omega),
            hc5, jal_getMem, hmemC2, hc3_v1]
        -- `[88..90]` + JAL `bit_put`
        have hoblC3 : psSymMC3.res.obligs c6 := by
          simp only [Result.obligs, psSymMC3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc6_2]; decide
        have hstC3 := symRun_reloc psSymMC3 psIndepMC3 (psSub 88 3 psBlkMC3 rfl (by decide)) c6 hc6_pc' hoblC3
        set c7 := psSymMC3.res.st.toState c6 (psSymMC3.res.pc.eval c6 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 88)) - 0x1000#64)) with hc7
        have hc7_pc : c7.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 91) := by rw [hc7, SymState.toState_pc]; simp only [psSymMC3.res, E.eval]; decide
        have hregC3 : RegsPreserved [.x10, .x11] c6 c7 := SymState.regsPreserved (by decide) c6 _
        have hmemC3 : ∀ a, c7.getMem a = c6.getMem a := SymState.memEq_of_nil psMemNilMC3 c6 _
        have hfjC3 : fetch signImage c7 = some (.base (.JAL .x1 (-480#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_pack_sig 91 0xe21ff0ef#32 rfl c7 hc7_pc]; rfl
        have hstJC3 := Steps.of_jal_ra hfjC3
        set c8 := (c7.setReg .x1 (c7.pc + 4#64)).setPC (c7.pc + signExtend21 (-480#21)) with hc8
        have hmidC8 : MidBufHolds c8 ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff j)) := fun k hk => by
          have h1 : c8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hc8, jal_getMem, hmemC3]
          rw [h1, hmem06.getByte (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl
              · right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
              · left; simp [ADDR_MIDBUF, PS_SP_FRAME, BitVec.toNat_add]; omega)]
          exact hmidD k hk
        obtain ⟨c9, hstBP, hc9_pc, hc9_mid, hregBP, hc9_bout, hc9_mout⟩ :=
          bitPut_spec codeAt_SG_bit_put c8 (by change c7.pc + _ = _; rw [hc7_pc]; decide)
            ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff j)) hmidC8
            (psBitOff j) (by omega) (v1 >>> 32) hem_lt
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]; simp [psSymMC3.res, RegFile.get, E.eval, hc6_20])
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp [psSymMC3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hc6_2, hc6_v1, show (32#64 : Word).toNat % 64 = 32 from rfl])
        have hc9_pc' : c9.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hc9_pc, hc8, jal_getReg_x1, hc7_pc]; decide
        -- `[92..95]` advance
        have hstC4 := symRun_reloc psSymMC4 psIndepMC4 (psSub 92 4 psBlkMC4 rfl (by decide)) c9 hc9_pc'
          (by simp [Result.obligs, psSymMC4.res, Oblig.all])
        set c10 := psSymMC4.res.st.toState c9 (psSymMC4.res.pc.eval c9 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 92)) - 0x1000#64)) with hc10
        have hregC4 : RegsPreserved [.x5, .x8, .x20] c9 c10 := SymState.regsPreserved (by decide) c9 _
        have hmemC4 : ∀ a, c10.getMem a = c9.getMem a := SymState.memEq_of_nil psMemNilMC4 c9 _
        have hreg09 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] sD c9 := fun r hr => by
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregBP r (fun hm => hr (reg_mem_of_subset rfl hm)), hc8, jal_getReg_ne _ _ _ hr1,
            hregC3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSC2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc5, jal_getReg_ne _ _ _ hr1,
            hregC2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregSC1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc2, jal_getReg_ne _ _ _ hr1,
            hregC1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        refine ⟨111, c10, by decide,
          Steps.of_eq (((((((((hstC1.trans hstJC1).trans hstSC1).trans hstC2).trans hstJC2).trans hstSC2).trans hstC3).trans hstJC3).trans hstBP).trans hstC4)
            (by simp [psSymMC1.res, psSymMC2.res, psSymMC3.res, psSymMC4.res])
            (by simp [psSymMC1.res, psSymMC2.res, psSymMC3.res, psSymMC4.res]),
          by rw [hc10, SymState.toState_pc]; simp only [psSymMC4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_,
          hreg09.trans hregC4 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm), ?_⟩
        · rw [hc10, SymState.toState_getReg]; simp only [psSymMC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x8 (by decide), hsD_8]
          rw [psByteOff_succ j hj42, if_neg hcp]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        · rw [hc10, SymState.toState_getReg]; simp only [psSymMC4.res, RegFile.get, E.eval, BinOp.eval, hreg09 .x20 (by decide), hreg09 .x21 (by decide), hsD_20, hsD_21]
          rw [psBitOff_succ j hj42, if_neg hcp]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
        · intro k hk
          have h1 : c10.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c9.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hmemC4]
          rw [h1, hc9_mid k hk, psBitOff_succ j hj42, if_neg hcp, hem_mid]
          rw [bv_ofNat_toNat_of_lt (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))]
          rw [maskLow1536_or_extract _ (psBitOff j) (29 - P) (by omega)]
        · intro k hk
          rw [psByteOff_succ j hj42, if_neg hcp] at hk
          have h1 : c10.getByte (BitVec.ofNat 64 (80 + k)) = c6.getByte (BitVec.ofNat 64 (80 + k)) := by
            have ha : c10.getByte (BitVec.ofNat 64 (80 + k)) = c9.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hmemC4]
            rw [ha, hc9_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_MIDBUF]; omega)]
            unfold MachineState.getByte; rw [hc8, jal_getMem, hmemC3]
          rw [h1]
          by_cases hprev : k < psByteOff j
          · rw [hc6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h2 : c5.getByte (BitVec.ofNat 64 (80 + k)) = c3.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hc5, jal_getMem, hmemC2]
            rw [h2, hc3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h3 : c2.getByte (BitVec.ofNat 64 (80 + k)) = c1.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hc2, jal_getMem]
            rw [h3, hmemC1.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
              (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [PS_SP_FRAME]; omega)]
            exact hbytesD k hprev
          · by_cases hlo8 : k < psByteOff j + 8
            · set b := k - psByteOff j
              have hb : b < 8 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + psByteOff j) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [hc6_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
              have h2 : c5.getByte (BitVec.ofNat 64 (80 + k)) = c3.getByte (BitVec.ofNat 64 (80 + k)) := by
                unfold MachineState.getByte; rw [hc5, jal_getMem, hmemC2]
              rw [h2, haddr, hc3_b b hb, hem_lo b hb, show psByteOff j + b = k by omega]
            · set b := k - (psByteOff j + 8)
              have hb : b < 4 := by omega
              have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + psByteOff j + 8) + BitVec.ofNat 64 b := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rw [haddr, hc6_b b hb, hem_hi b hb, show psByteOff j + 8 + b = k by omega]
        · intro a ha
          have h0 := ha (80, 2952) (by simp)
          have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
          have h2 := ha (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          rw [hmemC4, hc9_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hc8, jal_getMem, hmemC3, hmem06 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact h0; exact h2])]
    -- `ps_m_next` `[96..98]`
    obtain ⟨stB, sB, hstB_le, hstB, hsB_pc, hsB_8, hsB_20, hsB_mid, hsB_bytes, hregB, hmemB⟩ := hbody
    have hstN := symRun_reloc psSymMNext psIndepMNext (psSub 96 3 psBlkMNext rfl (by decide)) sB hsB_pc
      (by simp [Result.obligs, psSymMNext.res, Oblig.all])
    set sN := psSymMNext.res.st.toState sB (psSymMNext.res.pc.eval sB + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 96)) - 0x1000#64)) with hsN
    have hregN : RegsPreserved [.x9, .x18] sB sN := SymState.regsPreserved (by decide) sB _
    have hmemN : ∀ a, sN.getMem a = sB.getMem a := SymState.memEq_of_nil psMemNilMNext sB _
    have hsB_9 : sB.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregB .x9 (by decide), hsD_9]
    have hsB_18 : sB.getReg .x18 = BitVec.ofNat 64 j := by rw [hregB .x18 (by decide), hregD .x18 (by decide), h18]
    have hsB_19 : sB.getReg .x19 = BitVec.ofNat 64 N_MERKLE := by rw [hregB .x19 (by decide), hregD .x19 (by decide), h19]
    have hreg0N : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s sN :=
      (hregD.trans hregB (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregN
        (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem0N : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s sN := fun a ha => by
      rw [hmemN, hmemB a ha, hmemD]
    have hsN_mid : MidBufHolds sN ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 (psBitOff (j + 1))) := fun k hk => by
      have h1 : sN.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = sB.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmemN]
      rw [h1, hsB_mid k hk]
    have hsN_bytes : ∀ k < psByteOff (j + 1), sN.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := fun k hk => by
      have h1 : sN.getByte (BitVec.ofNat 64 (80 + k)) = sB.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [hmemN]
      rw [h1, hsB_bytes k hk]
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 N_MERKLE) = decide (j + 1 < N_MERKLE) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst0N : Steps signImage s (stD + stB + 3) (stD + stB + 3) sN :=
      Steps.of_eq ((hstD.trans hstB).trans hstN) (by simp [psSymMNext.res]) (by simp [psSymMNext.res])
    cases m with
    | zero =>
      have hsN_pc : sN.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 99) := by
        rw [hsN, SymState.toState_pc]; simp only [psSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show ¬ (j + 1 < N_MERKLE) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hjEq : j + 1 = 42 := by unfold N_MERKLE at hj; omega
      have hmb : psBitOff (j + 1) = 1360 := by rw [hjEq]; rfl
      have hmo : psByteOff (j + 1) = 2603 := by rw [hjEq]; rfl
      rw [hmb, maskLow1536_1375_zeroExtend] at hsN_mid
      rw [hmo] at hsN_bytes
      refine ⟨stD + stB + 3, sN, by omega, hst0N, hsN_pc, hsN_mid, hsN_bytes, hreg0N, hmem0N⟩
    | succ m' =>
      have hsN_pc : sN.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 39) := by
        rw [hsN, SymState.toState_pc]; simp only [psSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show j + 1 < N_MERKLE by omega, decide_true, ↓reduceIte]; decide
      have hsigN : SigInMem sN sig := SigInMem.of_memEqOutside hsig hmem0N (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;> decide)
      obtain ⟨stT, t, hstT_le, hstT, htpc, htmid, htbytes, hregT, hmemT⟩ :=
        ih (j + 1) (by omega) (by omega) sN hsN_pc (by rw [hreg0N .x2 (by decide), h2]) hsigN hsN_mid hsN_bytes
          (by rw [hregN .x8 (by decide), hsB_8])
          (by rw [hsN, SymState.toState_getReg]; simp only [psSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by rw [hsN, SymState.toState_getReg]; simp only [psSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_18, bv_ofNat_add])
          (by rw [hreg0N .x19 (by decide), h19])
          (by rw [hregN .x20 (by decide), hsB_20])
      refine ⟨stD + stB + 3 + stT, t, by omega, hst0N.trans hstT, htpc, htmid, htbytes,
        hreg0N.trans hregT (fun _ h => h) (fun _ h => h), hmem0N.trans hmemT⟩

/-! ### Phase 1 Combined Specification (`SG_CODE_pack_sig[0..98]`) -/

def psPhase1Clob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31]

/-- Combined specification for `SG_CODE_pack_sig[0..98]` (prologue, zero `MIDBUF`, chain & Merkle loops). -/
theorem ps_phase1_nodes (sig : Sig) (s : MachineState) (hpc : s.pc = SG_PS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (hsig : SigInMem s sig) :
    ∃ st t,
      st ≤ 23000 ∧
      Steps signImage s st st t ∧
      t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 99) ∧
      t.getReg .x2 = PS_SP_FRAME ∧
      t.getMem PS_SP_FRAME = s.getReg .x1 ∧
      t.getMem (PS_SP_FRAME + 8#64) = s.getReg .x8 ∧
      t.getMem (PS_SP_FRAME + 16#64) = s.getReg .x9 ∧
      t.getMem (PS_SP_FRAME + 24#64) = s.getReg .x18 ∧
      t.getMem (PS_SP_FRAME + 32#64) = s.getReg .x19 ∧
      t.getMem (PS_SP_FRAME + 40#64) = s.getReg .x20 ∧
      t.getMem (PS_SP_FRAME + 48#64) = s.getReg .x21 ∧
      SigInMem t sig ∧
      MidBufHolds t ((sigAllMid sig).zeroExtend 1536) ∧
      (∀ k < 2603, t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
      RegsPreserved psPhase1Clob s t ∧
      MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (PS_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  -- Prologue `[0..11]`
  have hoblP : psSymProl.res.obligs s := by
    simp only [Result.obligs, psSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]; decide
  have hstP := symRun_reloc psSymProl psIndepProl (psSub 0 12 psBlkProl rfl (by decide)) s hpc hoblP
  set s1 := psSymProl.res.st.toState s (psSymProl.res.pc.eval s + (SG_PS_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 12) := by
    rw [hs1, SymState.toState_pc]; simp only [psSymProl.res, E.eval]; decide
  have hregP : RegsPreserved [.x2, .x5, .x6] s s1 := SymState.regsPreserved (by decide) s _
  have hmemP : MemEqOutside [(PS_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (PS_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [psSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE] at heq; subst heq; revert h0; decide)
  have hs1_2 : s1.getReg .x2 = PS_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp [psSymProl.res, RegFile.get, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  have hs1_sp0 : s1.getMem PS_SP_FRAME = s.getReg .x1 := by
    rw [hs1, SymState.toState_getMem]; simp [psSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  have hs1_sp8 : s1.getMem (PS_SP_FRAME + 8#64) = s.getReg .x8 := by
    rw [hs1, SymState.toState_getMem]; simp [psSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  have hs1_sp16 : s1.getMem (PS_SP_FRAME + 16#64) = s.getReg .x9 := by
    rw [hs1, SymState.toState_getMem]; simp [psSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  have hs1_sp24 : s1.getMem (PS_SP_FRAME + 24#64) = s.getReg .x18 := by
    rw [hs1, SymState.toState_getMem]; simp [psSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  have hs1_sp32 : s1.getMem (PS_SP_FRAME + 32#64) = s.getReg .x19 := by
    rw [hs1, SymState.toState_getMem]; simp [psSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  have hs1_sp40 : s1.getMem (PS_SP_FRAME + 40#64) = s.getReg .x20 := by
    rw [hs1, SymState.toState_getMem]; simp [psSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  have hs1_sp48 : s1.getMem (PS_SP_FRAME + 48#64) = s.getReg .x21 := by
    rw [hs1, SymState.toState_getMem]; simp [psSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, PS_SP_FRAME]
  -- `ps_mid_zero` `[12..14]`
  obtain ⟨s2, hstMZ, hs2_pc, hs2_mz, hregMZ, hmemMZ⟩ :=
    ps_mid_zero_loop 24 0 (by decide) (by decide) s1 hs1_pc
      (by rw [hs1, SymState.toState_getReg]; simp [psSymProl.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs1, SymState.toState_getReg]; simp [psSymProl.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
  -- Chain init `[15..19]`
  have hstCI := symRun_reloc psSymCInit psIndepCInit (psSub 15 5 psBlkCInit rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, psSymCInit.res, Oblig.all])
  set s3 := psSymCInit.res.st.toState s2 (psSymCInit.res.pc.eval s2 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 20) := by rw [hs3, SymState.toState_pc]; simp only [psSymCInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemCI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemNilCInit s2 _
  have hsig3 : SigInMem s3 sig :=
    SigInMem.of_memEqOutside
      (SigInMem.of_memEqOutside hsig hmemP (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide))
      (fun a ha => by rw [hmemCI, hmemMZ a ha])
      (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hmid3 : MidBufHolds s3 ((sigAllMid sig).zeroExtend 1536 &&& maskLow1536 0) := fun k hk => by
    have h0 : maskLow1536 0 = 0#1536 := rfl
    rw [h0, BitVec.and_zero]
    have hgt := getByte_aligned_eq s3 ADDR_MIDBUF (by decide) (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by simp [ADDR_MIDBUF]; omega)
    have haddr : BitVec.ofNat 64 (ADDR_MIDBUF.toNat + (8 * (k / 8) + k % 8)) = ADDR_MIDBUF + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [← haddr, hgt, hmemCI, hs2_mz (k / 8) (Nat.zero_le _) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro b hb; rw [extractByte_getLsbD]; simp
  -- Chain loop `[20..36]`
  obtain ⟨s4, hstCL, hs4_pc, hs4_8, hs4_9, hs4_20, hs4_mid, hs4_bytes, hregCL, hmemCL⟩ :=
    ps_chain_loop sig N_CHAIN 0 (by decide) (by decide) s3 hs3_pc hsig3 hmid3 (fun k hk => absurd hk (by omega))
      (by rw [hs3, SymState.toState_getReg]; simp [psSymCInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [psSymCInit.res, RegFile.get, E.eval, ADDR_NARR])
      (by rw [hs3, SymState.toState_getReg]; simp [psSymCInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [psSymCInit.res, RegFile.get, E.eval, N_CHAIN])
      (by rw [hs3, SymState.toState_getReg]; simp [psSymCInit.res, RegFile.get, E.eval])
  -- Merkle init `[37..38]`
  have hstMI := symRun_reloc psSymMInit psIndepMInit (psSub 37 2 psBlkMInit rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, psSymMInit.res, Oblig.all])
  set s5 := psSymMInit.res.st.toState s4 (psSymMInit.res.pc.eval s4 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs5
  have hs5_pc : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 39) := by rw [hs5, SymState.toState_pc]; simp only [psSymMInit.res, E.eval]; decide
  have hregMI : RegsPreserved [.x18, .x19] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmemMI : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemNilMInit s4 _
  have hs5_2 : s5.getReg .x2 = PS_SP_FRAME := by
    rw [hregMI .x2 (by decide), hregCL .x2 (by decide), hregCI .x2 (by decide), hregMZ .x2 (by decide), hs1_2]
  have hsig5 : SigInMem s5 sig :=
    SigInMem.of_memEqOutside (ranges := [])
      (SigInMem.of_memEqOutside hsig3 hmemCL (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide))
      (fun a _ => hmemMI a) (fun _ h => by cases h)
  -- Merkle loop `[39..98]`
  obtain ⟨stML, t, hstML_le, hstML, htpc, htmid, htbytes, hregML, hmemML⟩ :=
    ps_merkle_loop sig N_MERKLE 0 (by decide) (by decide) s5 hs5_pc hs5_2 hsig5
      (fun k hk => by have h1 : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by unfold MachineState.getByte; rw [hmemMI]
                      rw [h1, hs4_mid k hk]; rfl)
      (fun k hk => by have h1 : s5.getByte (BitVec.ofNat 64 (80 + k)) = s4.getByte (BitVec.ofNat 64 (80 + k)) := by unfold MachineState.getByte; rw [hmemMI]
                      rw [h1, hs4_bytes k hk])
      (by rw [hregMI .x8 (by decide), hs4_8]; rfl)
      (by rw [hregMI .x9 (by decide), hs4_9])
      (by rw [hs5, SymState.toState_getReg]; simp [psSymMInit.res, RegFile.get, E.eval])
      (by rw [hs5, SymState.toState_getReg]; simp [psSymMInit.res, RegFile.get, E.eval, N_MERKLE])
      (by rw [hregMI .x20 (by decide), hs4_20]; rfl)
  have hmem1t_sp : ∀ off : Nat, off ≤ 48 → t.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hmemML _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · right; simp [PS_SP_FRAME, BitVec.toNat_add]; omega
          · right; simp [PS_SP_FRAME, ADDR_MIDBUF, BitVec.toNat_add]; omega
          · left; simp [PS_SP_FRAME, BitVec.toNat_add]; omega),
      hmemMI,
      hmemCL _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (right; simp [PS_SP_FRAME, ADDR_MIDBUF, BitVec.toNat_add]; omega)),
      hmemCI,
      hmemMZ _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [PS_SP_FRAME, ADDR_MIDBUF, BitVec.toNat_add]; omega)]
  have hmemAll : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192), (PS_SP_FRAME.toNat, DATA_BASE.toNat)] s t := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    have h2 := ha (PS_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [hmemML a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) (fun h => h)),
      hmemMI,
      hmemCL a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact h0; exact h1]),
      hmemCI,
      hmemMZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using h1),
      hmemP a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h2)]
  refine ⟨_, t,
    by simp only [psSymProl.res, psSymCInit.res, psSymMInit.res, N_CHAIN, N_MERKLE] at hstML_le ⊢; omega,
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
    htmid, htbytes, ?_, hmemAll⟩
  intro r hr
  rw [hregML r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregMI r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregCL r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregMZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
    hregP r (fun hm => hr (reg_mem_of_subset rfl hm))]

#print axioms ps_phase1_nodes

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
