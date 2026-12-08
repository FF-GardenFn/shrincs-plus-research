import ShrincsGolfCandidate.F5_2871.Machine.Pack2Horner

/-!
# F5_2871 `pack_sig2` Phase 2 & Full Specification (`Pack2Proof.lean`)

Proves `SG_CODE_pack_sig2[100..223]` and the full `packSig2_spec` refinement theorem:
- `p2_mid_copy` (`[100..111]`): copies the 59-byte `allMid[0..472)` from `ADDR_MIDBUF` to `LAYOUT_SIG + 2603`.
- `[112]`: loads `mid6` (here the 3 bits `allMid[472..474]`, `MIDBUF` byte 59).
- `[113..176]`: packs `topBits` (`salt (129b) ++ ctr0Lo ++ ctr1Lo ++ ctr2Lo ++ ctr3Lo` (18 bits each) `++ mid6`)
  into `ADDR_LIMBS[0..47]` and sets `s4 = ctrHi`.
- `[177..196]`: `sym_horner(ctrHi, 176, 176)`, `muladd_u32(155 * 106964)`, then 44 rounds of
  `sym_horner(0, hi, hi-3)` + `muladd_u32(155^4)` (`Limbs37Hold t (p2TailNat sig)`, 48 limbs).
- `[197..214]`: writes the 189-byte tail to `LAYOUT_SIG + 2662`; `[215..223]` epilogue.

Exports `p2TailNat`, `packSig2Clob`, `packSig2_spec`.

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels:
`allMid` is `475` bits, of which the wire's middle region carries `472` in `59` bytes (was `480` in `60`); the
leftover middle field at the top of `topBits` (from bit `201`) is `3` bits (was `6`; `TOP_BITS` `204`, was `207`),
still read from `MIDBUF` byte `59` (`mid6_word` keeps its name); the tail starts at wire byte `2662` (was `2663`;
sign words 1759, 1766, 1852). `packSig2_spec` keeps its statement and bounds.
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

/-! ### Tail value (`Σ sym_i 155^i + 155^177 (ctrHi + 106964 topBits)`) -/

def p2TopBits (s : Sig) : BitVec TOP_BITS :=
  (((((p2AllMid s).extractLsb' 472 3 ++ (s.ht ⟨3, by decide⟩).ctr.extractLsb' 0 18) ++
    (s.ht ⟨2, by decide⟩).ctr.extractLsb' 0 18) ++ (s.ht ⟨1, by decide⟩).ctr.extractLsb' 0 18) ++
    (s.ht ⟨0, by decide⟩).ctr.extractLsb' 0 18) ++ s.salt

def p2CtrHi (s : Sig) : Nat :=
  ctrHiOf (s.ht ⟨0, by decide⟩).ctr (s.ht ⟨1, by decide⟩).ctr (s.ht ⟨2, by decide⟩).ctr (s.ht ⟨3, by decide⟩).ctr

/-- Suffix value of the tail from symbol `k` up, for a symbol function `f` (`p2Sym` for the spec,
`p2SymRaw` for the machine). -/
def p2TailPrefix (s : Sig) (f : Nat → Nat) (k : Nat) : Nat :=
  (p2CtrHi s + 106964 * (p2TopBits s).toNat) * 155 ^ (N_NODES - k) +
    ∑ m : Fin (N_NODES - k), f (k + m.val) * 155 ^ m.val

def p2TailNat (s : Sig) : Nat := p2TailPrefix s (p2Sym s) 0

theorem p2TailPrefix_raw (s : Sig) (hnv : NodesValid s) : p2TailPrefix s (p2SymRaw s) 0 = p2TailNat s := by
  unfold p2TailNat p2TailPrefix
  have h : (∑ m : Fin (N_NODES - 0), p2SymRaw s (0 + m.val) * 155 ^ m.val) =
      ∑ m : Fin (N_NODES - 0), p2Sym s (0 + m.val) * 155 ^ m.val :=
    Finset.sum_congr rfl fun m _ => by
      rw [p2SymRaw_eq s hnv _ (by have := m.isLt; simp only [Nat.sub_zero] at this; omega)]
  rw [h]

theorem p2TailNat_eq (s : Sig) :
    p2TailNat s = packNat 155 N_NODES (sigSym s) +
      155 ^ N_NODES * (p2CtrHi s + 106964 * (p2TopBits s).toNat) := by
  unfold p2TailNat p2TailPrefix packNat
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [add_comm, mul_comm (p2CtrHi s + _)]
  congr 1

theorem encodeSig_eq_p2 (s : Sig) :
    encodeSig s = ((BitVec.ofNat 1512 (p2TailNat s) ++ (p2AllMid s).extractLsb' 0 472) ++
      encodeMerkleLo (sigMerkleNode s)) ++ packChunks 120 N_CHAIN (fun i => chainLo120 (sigChainNode s i)) := by
  rw [p2TailNat_eq]; rfl

theorem p2TailPrefix_step (s : Sig) (f : Nat → Nat) (k len : Nat) (hkl : k + len ≤ N_NODES) :
    p2TailPrefix s f (k + len) * 155 ^ len + ∑ m : Fin len, f (k + m.val) * 155 ^ m.val =
      p2TailPrefix s f k := by
  unfold p2TailPrefix
  rw [Nat.add_mul, mul_assoc, ← pow_add, show N_NODES - (k + len) + len = N_NODES - k by omega,
    Finset.sum_mul, add_assoc]
  congr 1
  have hfn : ∀ (a n : Nat),
      (∑ m : Fin n, f (a + m.val) * 155 ^ m.val) = ∑ x ∈ Finset.range n, f (a + x) * 155 ^ x := fun a n =>
    Fin.sum_univ_eq_sum_range (fun x => f (a + x) * 155 ^ x) n
  rw [hfn k (N_NODES - k), hfn k len]
  have h2 : (∑ m : Fin (N_NODES - (k + len)), f (k + len + m.val) * 155 ^ m.val * 155 ^ len) =
      ∑ x ∈ Finset.range (N_NODES - (k + len)), f (k + (len + x)) * 155 ^ (len + x) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => f (k + (len + x)) * 155 ^ (len + x))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show k + (len + m.val) = k + len + m.val by omega, mul_assoc, ← pow_add, Nat.add_comm m.val len]
  rw [h2, show N_NODES - k = len + (N_NODES - (k + len)) by omega, Finset.sum_range_add, add_comm]

theorem p2TailPrefix_176 (s : Sig) (f : Nat → Nat) (a1 : Nat)
    (ha1 : a1 = p2CtrHi s * 155 ^ (176 - 176 + 1) + ∑ m : Fin (176 - 176 + 1), f (176 + m.val) * 155 ^ m.val) :
    (p2TopBits s).toNat * 16579420 + a1 = p2TailPrefix s f 176 := by
  subst ha1
  unfold p2TailPrefix
  rw [show N_NODES - 176 = 1 from rfl, show 176 - 176 + 1 = 1 from rfl]
  ring
theorem p2CtrHi_lt (s : Sig) (hctr : Spec.CtrInBounds s) : p2CtrHi s < 106964 := by
  have h0 : (s.ht 0).ctr.toNat < 22 * 2 ^ 18 := hctr 0
  have h1 : (s.ht 1).ctr.toNat < 22 * 2 ^ 18 := hctr 1
  have h2 : (s.ht 2).ctr.toNat < 17 * 2 ^ 18 := hctr 2
  have h3 : (s.ht 3).ctr.toNat < 13 * 2 ^ 18 := hctr 3
  change (s.ht 0).ctr.toNat / 2 ^ 18 + 22 * ((s.ht 1).ctr.toNat / 2 ^ 18 +
    22 * ((s.ht 2).ctr.toNat / 2 ^ 18 + 17 * ((s.ht 3).ctr.toNat / 2 ^ 18))) < 106964
  omega


/-! ### `encodeSig` mid / tail bytes -/

theorem encodeSig_mid_byte (s : Sig) (k : Nat) (hk : k < 59) :
    ((p2AllMid s).zeroExtend 1536).extractLsb' (8 * k) 8 = (encodeSig s).extractLsb' (8 * (2603 + k)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, show 8 * k + b < 1536 by omega]
  rw [encodeSig_eq_p2]
  simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
    show ¬ (8 * (2603 + k) + b < 16200) by omega,
    show ¬ (8 * (2603 + k) + b - 16200 < 4624) by omega,
    show 8 * (2603 + k) + b - 16200 - 4624 < 472 by omega, ↓reduceIte,
    BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  rw [show 8 * (2603 + k) + b - 16200 - 4624 = 8 * k + b by omega]

theorem encodeSig_tail_byte (s : Sig) (i b : Nat) (hib : 4 * i + b < 189) (hb : b < 4) :
    (BitVec.ofNat 64 ((p2TailNat s / 2 ^ (32 * i)) % 2 ^ 32)).extractLsb' (8 * b) 8 =
      (encodeSig s).extractLsb' (8 * (2662 + 4 * i + b)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
    show 8 * b + bit < 64 by omega]
  rw [encodeSig_eq_p2]
  simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
    show ¬ (8 * (2662 + 4 * i + b) + bit < 16200) by omega,
    show ¬ (8 * (2662 + 4 * i + b) + bit - 16200 < 4624) by omega,
    show ¬ (8 * (2662 + 4 * i + b) + bit - 16200 - 4624 < 472) by omega, ↓reduceIte,
    BitVec.getLsbD_ofNat, show 8 * (2662 + 4 * i + b) + bit - 16200 - 4624 - 472 < 1512 by omega,
    decide_true, Bool.true_and]
  have hbitEq : 8 * (2662 + 4 * i + b) + bit - 16200 - 4624 - 472 = 32 * i + (8 * b + bit) := by omega
  rw [hbitEq]
  change ((p2TailNat s / 2 ^ (32 * i)) % 2 ^ 32).testBit (8 * b + bit) = (p2TailNat s).testBit (32 * i + (8 * b + bit))
  rw [Nat.testBit_mod_two_pow, decide_eq_true (show 8 * b + bit < 32 by omega), Bool.true_and,
    Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

/-! ### `topBits` words -/

theorem p2TopBits_getLsbD (s : Sig) (k : Nat) :
    (p2TopBits s).getLsbD k =
      if k < 129 then s.salt.getLsbD k
      else if k < 147 then (s.ht ⟨0, by decide⟩).ctr.getLsbD (k - 129)
      else if k < 165 then (s.ht ⟨1, by decide⟩).ctr.getLsbD (k - 147)
      else if k < 183 then (s.ht ⟨2, by decide⟩).ctr.getLsbD (k - 165)
      else if k < 201 then (s.ht ⟨3, by decide⟩).ctr.getLsbD (k - 183)
      else if k < 204 then (p2AllMid s).getLsbD (472 + (k - 201))
      else false := by
  unfold p2TopBits
  rw [BitVec.getLsbD_append]
  by_cases h1 : k < 129
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    by_cases h3 : k < 147
    · simp only [show k - 129 < 18 by omega, h3, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      congr 1; omega
    · simp only [show ¬ (k - 129 < 18) by omega, h3, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      by_cases h4 : k < 165
      · simp only [show k - 129 - 18 < 18 by omega, h4, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · simp only [show ¬ (k - 129 - 18 < 18) by omega, h4, ↓reduceIte]
        rw [BitVec.getLsbD_append]
        by_cases h5 : k < 183
        · simp only [show k - 129 - 18 - 18 < 18 by omega, h5, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
          congr 1; omega
        · simp only [show ¬ (k - 129 - 18 - 18 < 18) by omega, h5, ↓reduceIte]
          rw [BitVec.getLsbD_append]
          by_cases h6 : k < 201
          · simp only [show k - 129 - 18 - 18 - 18 < 18 by omega, h6, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
            congr 1; omega
          · simp only [show ¬ (k - 129 - 18 - 18 - 18 < 18) by omega, h6, ↓reduceIte, BitVec.getLsbD_extractLsb']
            by_cases h7 : k < 204
            · simp only [h7, show k - 129 - 18 - 18 - 18 - 18 < 3 by omega, decide_true, Bool.true_and, ↓reduceIte]
              rw [show k - 129 - 18 - 18 - 18 - 18 = k - 201 by omega]
            · simp only [h7, show ¬ (k - 129 - 18 - 18 - 18 - 18 < 3) by omega, decide_false, Bool.false_and, ↓reduceIte]

theorem p2_topW0 (s : Sig) : s.salt.extractLsb' 0 64 = (p2TopBits s).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', p2TopBits_getLsbD, hb, decide_true, Bool.true_and, Nat.zero_add,
    show b < 129 by omega, ↓reduceIte]

theorem p2_topW1 (s : Sig) : s.salt.extractLsb' 64 64 = (p2TopBits s).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', p2TopBits_getLsbD, hb, decide_true, Bool.true_and,
    show 64 + b < 129 by omega, ↓reduceIte]

theorem p2_topW2 (s : Sig) :
    (((((s.salt.extractLsb' 128 1).zeroExtend 64 |||
        (((s.ht ⟨0, by decide⟩).ctr.zeroExtend 64 <<< 46) >>> 46) <<< 1) |||
        (((s.ht ⟨1, by decide⟩).ctr.zeroExtend 64 <<< 46) >>> 46) <<< 19) |||
        (((s.ht ⟨2, by decide⟩).ctr.zeroExtend 64 <<< 46) >>> 46) <<< 37) |||
        (((s.ht ⟨3, by decide⟩).ctr.zeroExtend 64 <<< 46) >>> 46) <<< 55 : Word) =
      (p2TopBits s).extractLsb' 128 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_extractLsb', p2TopBits_getLsbD]
  interval_cases b <;>
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb']

theorem p2_topW3 (s : Sig) :
    (((((s.ht ⟨3, by decide⟩).ctr.zeroExtend 64 <<< 46) >>> 46) >>> 9) |||
        (((p2AllMid s).extractLsb' 472 3).zeroExtend 64 <<< 9) : Word) =
      ((p2TopBits s).extractLsb' 192 15).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', p2TopBits_getLsbD]
  interval_cases b <;>
    simp [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb']

theorem topBits_limb_lo (x : BitVec TOP_BITS) (k : Nat) (_hk : k < 3) :
    ((x.extractLsb' (64 * k) 64) <<< 32) >>> 32 =
      BitVec.ofNat 64 ((x.toNat / 2 ^ (32 * (2 * k))) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ 32 (by decide), show 64 - 32 = 32 from rfl,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide)),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  congr 3; omega

theorem topBits_limb_hi (x : BitVec TOP_BITS) (k : Nat) (_hk : k < 3) :
    (x.extractLsb' (64 * k) 64) >>> 32 =
      BitVec.ofNat 64 ((x.toNat / 2 ^ (32 * (2 * k + 1))) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have h1 : (x.toNat / 2 ^ (64 * k)) % 2 ^ 64 / 2 ^ 32 = (x.toNat / 2 ^ (64 * k) / 2 ^ 32) % 2 ^ 32 := by
    have hpow : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [h1, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

theorem topBits_limb_6 (x : BitVec TOP_BITS) :
    (x.extractLsb' 192 15).zeroExtend 64 =
      BitVec.ofNat 64 ((x.toNat / 2 ^ (32 * 6)) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hlt : x.toNat / 2 ^ 192 < 2 ^ 15 := Nat.div_lt_of_lt_mul (by have := x.isLt; unfold TOP_BITS at this; omega)
  rw [show 32 * 6 = 192 from rfl, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_trans hlt (by decide))]

theorem midbuf_or_byte (M0 A : BitVec 1536) (hM0 : ∀ k < 112, M0.extractLsb' (8 * k) 8 = 0#8)
    (k : Nat) (hk : k < 112) :
    (M0 ||| A).extractLsb' (8 * k) 8 = A.extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have h0 := congrArg (fun v : BitVec 8 => v.getLsbD b) (hM0 k hk)
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.getLsbD_zero] at h0
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.getLsbD_or, h0, Bool.false_or]

/-- `MIDBUF` byte 59 is `mid6 = allMid[472..474]` (bits 475..479 of the zero-extended buffer are zero). -/
theorem mid6_word (s : Sig) :
    (((p2AllMid s).zeroExtend 1536).extractLsb' (8 * 59) 8).zeroExtend 64 =
      ((p2AllMid s).extractLsb' 472 3).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  by_cases h6 : b < 3
  · simp only [h6, decide_true, Bool.true_and, show b < 8 by omega, show 8 * 59 + b < 1536 by omega]
  · simp only [h6, decide_false, Bool.false_and]
    by_cases h8 : b < 8
    · simp only [h8, decide_true, Bool.true_and, show 8 * 59 + b < 1536 by omega]
      exact bv_getLsbD_ge' _ _ (by omega)
    · simp only [h8, decide_false, Bool.false_and]

theorem saltTop1_word (salt : Salt) :
    BitVec.ofNat 64 (saltTop1 salt) = (salt.extractLsb' 128 1).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq; unfold saltTop1
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide)),
    Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide))]

/-! ### Symbolic Blocks for `SG_CODE_pack_sig2[100..223]` -/

private def p2BlkMCopyInit : List (BitVec 32) := (SG_CODE_pack_sig2.drop 100).take 6
private def p2BlkMCp1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 106).take 1
private def p2BlkMCp2 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 108).take 1
private def p2BlkMCp3 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 110).take 2
private def p2BlkTopLoad : List (BitVec 32) := (SG_CODE_pack_sig2.drop 113).take 8
private def p2BlkTopCalc : List (BitVec 32) := (SG_CODE_pack_sig2.drop 121).take 33
private def p2BlkTopStore : List (BitVec 32) := (SG_CODE_pack_sig2.drop 154).take 20
private def p2BlkTZ : List (BitVec 32) := (SG_CODE_pack_sig2.drop 174).take 3
private def p2BlkH1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 177).take 3
private def p2BlkM1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 181).take 3
private def p2BlkS3 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 185).take 4
private def p2BlkG1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 189).take 3
private def p2BlkG2 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 193).take 2
private def p2BlkG3 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 196).take 1
private def p2BlkTSInit : List (BitVec 32) := (SG_CODE_pack_sig2.drop 197).take 6
private def p2BlkTS1 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 203).take 3
private def p2BlkTS2 : List (BitVec 32) := (SG_CODE_pack_sig2.drop 207).take 4
private def p2BlkTL : List (BitVec 32) := (SG_CODE_pack_sig2.drop 211).take 3
private def p2BlkEp : List (BitVec 32) := (SG_CODE_pack_sig2.drop 215).take 8

shrincs_block p2SymMCopyInit := symRun {} p2BlkMCopyInit 0x1000#64 8
shrincs_block p2SymMCp1 := symRun {} p2BlkMCp1 0x1000#64 3
shrincs_block p2SymMCp2 := symRun {} p2BlkMCp2 0x1000#64 3
shrincs_block p2SymMCp3 := symRun {} p2BlkMCp3 0x1000#64 5
shrincs_block p2SymTopLoad := symRun {} p2BlkTopLoad 0x1000#64 12
shrincs_block p2SymTopCalc := symRun {} p2BlkTopCalc 0x1000#64 37
shrincs_block p2SymTopStore := symRun {} p2BlkTopStore 0x1000#64 24
shrincs_block p2SymTZ := symRun {} p2BlkTZ 0x1000#64 6
shrincs_block p2SymH1 := symRun {} p2BlkH1 0x1000#64 6
shrincs_block p2SymM1 := symRun {} p2BlkM1 0x1000#64 6
shrincs_block p2SymS3 := symRun {} p2BlkS3 0x1000#64 8
shrincs_block p2SymG1 := symRun {} p2BlkG1 0x1000#64 6
shrincs_block p2SymG2 := symRun {} p2BlkG2 0x1000#64 5
shrincs_block p2SymG3 := symRun {} p2BlkG3 0x1000#64 3
shrincs_block p2SymTSInit := symRun {} p2BlkTSInit 0x1000#64 8
shrincs_block p2SymTS1 := symRun {} p2BlkTS1 0x1000#64 6
shrincs_block p2SymTS2 := symRun {} p2BlkTS2 0x1000#64 6
shrincs_block p2SymTL := symRun {} p2BlkTL 0x1000#64 6
shrincs_block p2SymEp := symRun {} p2BlkEp 0x1000#64 12

private theorem p2IndepMCopyInit : allPcIndep p2BlkMCopyInit = true := by decide
private theorem p2IndepMCp1 : allPcIndep p2BlkMCp1 = true := by decide
private theorem p2IndepMCp2 : allPcIndep p2BlkMCp2 = true := by decide
private theorem p2IndepMCp3 : allPcIndep p2BlkMCp3 = true := by decide
private theorem p2IndepTopLoad : allPcIndep p2BlkTopLoad = true := by decide
private theorem p2IndepTopCalc : allPcIndep p2BlkTopCalc = true := by decide
private theorem p2IndepTopStore : allPcIndep p2BlkTopStore = true := by decide
private theorem p2IndepTZ : allPcIndep p2BlkTZ = true := by decide
private theorem p2IndepH1 : allPcIndep p2BlkH1 = true := by decide
private theorem p2IndepM1 : allPcIndep p2BlkM1 = true := by decide
private theorem p2IndepS3 : allPcIndep p2BlkS3 = true := by decide
private theorem p2IndepG1 : allPcIndep p2BlkG1 = true := by decide
private theorem p2IndepG2 : allPcIndep p2BlkG2 = true := by decide
private theorem p2IndepG3 : allPcIndep p2BlkG3 = true := by decide
private theorem p2IndepTSInit : allPcIndep p2BlkTSInit = true := by decide
private theorem p2IndepTS1 : allPcIndep p2BlkTS1 = true := by decide
private theorem p2IndepTS2 : allPcIndep p2BlkTS2 = true := by decide
private theorem p2IndepTL : allPcIndep p2BlkTL = true := by decide
private theorem p2IndepEp : allPcIndep p2BlkEp = true := by decide

private theorem p2MemNilMCopyInit : p2SymMCopyInit.res.st.mem = [] := rfl
private theorem p2MemNilMCp1 : p2SymMCp1.res.st.mem = [] := rfl
private theorem p2MemNilMCp2 : p2SymMCp2.res.st.mem = [] := rfl
private theorem p2MemNilMCp3 : p2SymMCp3.res.st.mem = [] := rfl
private theorem p2MemNilTopLoad : p2SymTopLoad.res.st.mem = [] := rfl
private theorem p2MemNilTopCalc : p2SymTopCalc.res.st.mem = [] := rfl
private theorem p2MemNilH1 : p2SymH1.res.st.mem = [] := rfl
private theorem p2MemNilM1 : p2SymM1.res.st.mem = [] := rfl
private theorem p2MemNilS3 : p2SymS3.res.st.mem = [] := rfl
private theorem p2MemNilG1 : p2SymG1.res.st.mem = [] := rfl
private theorem p2MemNilG2 : p2SymG2.res.st.mem = [] := rfl
private theorem p2MemNilG3 : p2SymG3.res.st.mem = [] := rfl
private theorem p2MemNilTSInit : p2SymTSInit.res.st.mem = [] := rfl
private theorem p2MemNilTS1 : p2SymTS1.res.st.mem = [] := rfl
private theorem p2MemNilTS2 : p2SymTS2.res.st.mem = [] := rfl
private theorem p2MemNilTL : p2SymTL.res.st.mem = [] := rfl
private theorem p2MemNilEp : p2SymEp.res.st.mem = [] := rfl


private theorem getReg_setByte_eq (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

private theorem getByte_setPC_eq (s : MachineState) (p a : Word) :
    (s.setPC p).getByte a = s.getByte a := rfl

private theorem getByte_of_getMem {s t : MachineState} (h : ∀ a, s.getMem a = t.getMem a) (a : Word) :
    s.getByte a = t.getByte a := by unfold MachineState.getByte; rw [h]

/-! ### `p2_mid_copy` (`[106..111]`) -/

private theorem p2_mid_copy_loop (sig : Sig) (M0 : BitVec 1536) (hM0 : ∀ k < 112, M0.extractLsb' (8 * k) 8 = 0#8) :
    ∀ (rem i : Nat) (_hi : i + rem = 59) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 106) →
      MidBufHolds s (M0 ||| (p2AllMid sig).zeroExtend 1536) →
      s.getReg .x5 = ADDR_MIDBUF →
      s.getReg .x6 = BitVec.ofNat 64 (80 + 2603) →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = BitVec.ofNat 64 59 →
      ∃ t,
        Steps signImage s (6 * rem) (6 * rem) t ∧
        t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 112) ∧
        (∀ k, i ≤ k → k < 59 → t.getByte (BitVec.ofNat 64 (80 + 2603 + k)) = (encodeSig sig).extractLsb' (8 * (2603 + k)) 8) ∧
        (∀ a : Word, (a.toNat < 2683 + i ∨ 2742 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(80, 2952)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hmid h5 h6 h7 h28
    have hi_lt : i < 59 := by omega
    have hst1 := symRun_reloc p2SymMCp1 p2IndepMCp1 (p2Sub 106 1 p2BlkMCp1 rfl (by decide)) s hpc
      (by simp [Result.obligs, p2SymMCp1.res, Oblig.all])
    set s1 := p2SymMCp1.res.st.toState s (p2SymMCp1.res.pc.eval s + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 106)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 107) := by rw [hs1, SymState.toState_pc]; simp only [p2SymMCp1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil p2MemNilMCp1 s _
    have hs1_29 : s1.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs1, SymState.toState_getReg]; simp [p2SymMCp1.res, RegFile.get, E.eval, BinOp.eval, h5, h7]
    have hfL : fetch signImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig2 107 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hvL : accessValid (s1.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstL := Steps.of_lbu hfL hvL
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 108) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    have hst2 := symRun_reloc p2SymMCp2 p2IndepMCp2 (p2Sub 108 1 p2BlkMCp2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, p2SymMCp2.res, Oblig.all])
    set s3 := p2SymMCp2.res.st.toState s2 (p2SymMCp2.res.pc.eval s2 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 108)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 109) := by rw [hs3, SymState.toState_pc]; simp only [p2SymMCp2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil p2MemNilMCp2 s2 _
    have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (80 + 2603) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x6 (by decide), h6]
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (80 + 2603 + i) := by
      rw [hs3, SymState.toState_getReg]; simp only [p2SymMCp2.res, RegFile.get, E.eval, BinOp.eval, hs2_6, hs2_7]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hs3_30 : s3.getReg .x30 = (((p2AllMid sig).zeroExtend 1536).extractLsb' (8 * i) 8).zeroExtend 64 := by
      rw [hreg2 .x30 (by decide), hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      have hb : s1.getByte (s1.getReg .x29 + signExtend12 0#12) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hmem1, hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      rw [hb, hmid i (by omega), midbuf_or_byte M0 _ hM0 i (by omega)]
    have hfS : fetch signImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig2 109 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hvS : accessValid (s3.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
    have hstS := Steps.of_sb hfS hvS
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) (BitVec.truncate 8 (s3.getReg .x30))).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 110) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    have hst3 := symRun_reloc p2SymMCp3 p2IndepMCp3 (p2Sub 110 2 p2BlkMCp3 rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, p2SymMCp3.res, Oblig.all])
    set s5 := p2SymMCp3.res.st.toState s4 (p2SymMCp3.res.pc.eval s4 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 110)) - 0x1000#64)) with hs5
    have hreg3 : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmem3 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil p2MemNilMCp3 s4 _
    have hreg05 : RegsPreserved [.x7, .x29, .x30] s s5 := fun r hr => by
      have hr30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, MachineState.getReg_setPC,
        getReg_setByte_eq, hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr30.symm, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte_eq, hreg2 .x7 (by decide), hs2_7]
    have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 59 := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte_eq, hreg2 .x28 (by decide), hs2,
        MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x28 (by decide), h28]
    have hs5_b : s5.getByte (BitVec.ofNat 64 (80 + 2603 + i)) = (encodeSig sig).extractLsb' (8 * (2603 + i)) 8 := by
      rw [getByte_of_getMem hmem3, hs4, getByte_setPC_eq,
        hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_eq, hs3_30]
      rw [← encodeSig_mid_byte sig i hi_lt]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, show b < 64 by omega]
    have hs5_bne : ∀ a : Word, a ≠ BitVec.ofNat 64 (80 + 2603 + i) → s5.getByte a = s.getByte a := fun a hne => by
      rw [getByte_of_getMem hmem3, hs4, getByte_setPC_eq,
        hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_ne _ _ _ _ hne]
      unfold MachineState.getByte; rw [hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hmem05 : MemEqOutside [(80, 2952)] s s5 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      rw [hmem3, hs4, MachineState.getMem_setPC]
      have hne : a ≠ alignToDword (s3.getReg .x29 + signExtend12 0#12) := fun heq => by
        rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] at heq
        have := congrArg BitVec.toNat heq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at this; omega
      rw [getMem_setByte_ne _ _ _ _ hne, hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 59) = decide (i + 1 < 59) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst05 : Steps signImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hst3)
        (by simp [p2SymMCp1.res, p2SymMCp2.res, p2SymMCp3.res]) (by simp [p2SymMCp1.res, p2SymMCp2.res, p2SymMCp3.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 112) := by
        rw [hs5, SymState.toState_pc]; simp only [p2SymMCp3.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 59) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro k hk1 hk2; have hkeq : k = i := by omega
        subst hkeq; exact hs5_b
      · intro a ha; apply hs5_bne; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    | succ m' =>
      have hs5_pc : s5.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 106) := by
        rw [hs5, SymState.toState_pc]; simp only [p2SymMCp3.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 59 by omega, decide_true, ↓reduceIte]; decide
      have hmid5 : MidBufHolds s5 (M0 ||| (p2AllMid sig).zeroExtend 1536) := fun k hk => by
        rw [hs5_bne _ (fun heq => by have := congrArg BitVec.toNat heq; simp [ADDR_MIDBUF, BitVec.toNat_add] at this; omega)]
        exact hmid k hk
      obtain ⟨t, hstT, htpc, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s5 hs5_pc hmid5
          (by rw [hreg05 .x5 (by decide), h5]) (by rw [hreg05 .x6 (by decide), h6])
          (by rw [hs5, SymState.toState_getReg]; simp only [p2SymMCp3.res, RegFile.get, E.eval, BinOp.eval, hs4_7, bv_ofNat_add])
          (by rw [hreg05 .x28 (by decide), h28])
      refine ⟨t, Steps.of_eq (hst05.trans hstT) (by omega) (by omega), htpc, ?_, ?_,
        hreg05.trans hregT (fun _ h => h) (fun _ h => h), hmem05.trans hmemT⟩
      · intro k hk1 hk2
        by_cases hgt : i + 1 ≤ k
        · exact htb k hgt hk2
        · have hkeq : k = i := by omega
          subst hkeq; rw [htbout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hs5_b
      · intro a ha; rw [htbout a (by omega)]
        exact hs5_bne a (fun heq => by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)

/-! ### `p2_tail_zero` (`[174..176]`) -/

private theorem p2_tail_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 41) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 174) →
      s.getReg .x6 = ADDR_LIMBS + BitVec.ofNat 64 (8 * (7 + i)) →
      s.getReg .x7 = ADDR_LIMBS + 384#64 →
      ∃ t,
        Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 177) ∧
        (∀ k : Nat, 7 + i ≤ k → k < 48 → t.getMem (ADDR_LIMBS + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x6] s t ∧
        MemEqOutside [(ADDR_LIMBS.toNat + 8 * (7 + i), ADDR_LIMBS.toNat + 384)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h6 h7
    have hi_lt : i < 41 := by omega
    have hobl : p2SymTZ.res.obligs s := by
      simp only [Result.obligs, p2SymTZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_LIMBS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc p2SymTZ p2IndepTZ (p2Sub 174 3 p2BlkTZ rfl (by decide)) s hpc hobl
    set s1 := p2SymTZ.res.st.toState s (p2SymTZ.res.pc.eval s + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 174)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x6] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(ADDR_LIMBS.toNat + 8 * (7 + i), ADDR_LIMBS.toNat + 8 * (7 + i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_LIMBS.toNat + 8 * (7 + i), ADDR_LIMBS.toNat + 8 * (7 + i + 1)) (by simp)
      simp only [p2SymTZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h6, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_LIMBS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_z : s1.getMem (ADDR_LIMBS + BitVec.ofNat 64 (8 * (7 + i))) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp only [p2SymTZ.res, memEval, Addr.eval, E.eval, h6, BitVec.add_zero, ↓reduceIte]
    have hnext : ADDR_LIMBS + BitVec.ofNat 64 (8 * (7 + i)) + 8#64 = ADDR_LIMBS + BitVec.ofNat 64 (8 * (7 + (i + 1))) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_LIMBS, BitVec.toNat_add]; omega
    have hcmp : (ADDR_LIMBS + BitVec.ofNat 64 (8 * (7 + i)) + 8#64).ult (ADDR_LIMBS + 384#64) = decide (i + 1 < 41) := by
      rw [hnext, bv_ult_eq]; simp only [ADDR_LIMBS, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 41 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 177) := by
        rw [hs1, SymState.toState_pc]; simp only [p2SymTZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show ¬ (i + 1 < 41) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s1, Steps.of_eq hst (by simp [p2SymTZ.res]) (by simp [p2SymTZ.res]), hs1_pc, ?_, hreg1, ?_⟩
      · intro k hk1 hk2; have hkEq : k = 7 + i := by omega
        subst hkEq; exact hs1_z
      · exact hmem1.mono (fun a ha rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_LIMBS.toNat + 8 * (7 + i), ADDR_LIMBS.toNat + 384) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 174) := by
        rw [hs1, SymState.toState_pc]; simp only [p2SymTZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show i + 1 < 41 by omega, decide_true, ↓reduceIte]; decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [p2SymTZ.res, RegFile.get, E.eval, BinOp.eval, h6, hnext])
          (by rw [hreg1 .x7 (by decide), h7])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [p2SymTZ.res]; omega) (by simp [p2SymTZ.res]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : 7 + (i + 1) ≤ k
        · exact htz k hgt hk2
        · have hkEq : k = 7 + i := by omega
          subst hkEq
          rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_LIMBS, BitVec.toNat_add]; omega)]
          exact hs1_z
      · refine (hmem1.mono ?_).trans (hmemT.mono ?_) <;>
          (intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_LIMBS.toNat + 8 * (7 + i), ADDR_LIMBS.toNat + 384) (by simp); omega)

/-! ### `p2_grp` (`[189..196]`): 44 rounds of `sym_horner` + `muladd_u32(155^4)` -/

private theorem bv_add_neg3 (n : Nat) (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 (n + 3) + 0xfffffffffffffffd#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 3) = BitVec.ofNat 64 n + 3#64 from (bv_ofNat_add n 3).symm,
    BitVec.add_assoc, show (3#64 : Word) + 0xfffffffffffffffd#64 = 0#64 from rfl, BitVec.add_zero]

private theorem p2_grp_body (sig : Sig) (g : Nat) (hg : g ≤ 43) (s : MachineState)
    (hpc : s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 189))
    (hsig : SigInMem s sig)
    (hlimbs : Limbs37Hold s (p2TailPrefix sig (p2SymRaw sig) (4 * g + 4)))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (4 * g + 3))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (155 ^ 4)) :
    ∃ t,
      Steps signImage s 508 664 t ∧
      t.pc = (if g = 0 then SG_P2_BASE + BitVec.ofNat 64 (4 * 197) else SG_P2_BASE + BitVec.ofNat 64 (4 * 189)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (4 * g) + 0xffffffffffffffff#64 ∧
      Limbs37Hold t (p2TailPrefix sig (p2SymRaw sig) (4 * g)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s t := by
  -- `[182..184]` `li a1, 0; mv a2, s2; addi a3, s2, -5`
  have hst1 := symRun_reloc p2SymG1 p2IndepG1 (p2Sub 189 3 p2BlkG1 rfl (by decide)) s hpc
    (by simp [Result.obligs, p2SymG1.res, Oblig.all])
  set s1 := p2SymG1.res.st.toState s (p2SymG1.res.pc.eval s + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 189)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 192) := by rw [hs1, SymState.toState_pc]; simp only [p2SymG1.res, E.eval]; decide
  have hreg1 : RegsPreserved [.x11, .x12, .x13] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil p2MemNilG1 s _
  have hfj1 : fetch signImage s1 = some (.base (.JAL .x1 128#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig2 192 0x080000ef#32 rfl s1 hs1_pc]; rfl
  have hstJ1 := Steps.of_jal_ra hfj1
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 128#21) with hs2
  have hsig2 : SigInMem s2 sig :=
    SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => by rw [hs2, jal_getMem, hmem1]) (fun _ h => by cases h)
  obtain ⟨s3, hstH, hs3_pc, hs3_11, hs3_12, hregH, hmemH⟩ :=
    symHorner_spec sig s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide) hsig2 0 (4 * g + 3) (4 * g)
      (by omega) (by omega) (by rw [show 4 * g + 3 - 4 * g + 1 = 4 by omega]; decide)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymG1.res, RegFile.get, E.eval])
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymG1.res, RegFile.get, E.eval, h18])
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
          simp only [p2SymG1.res, RegFile.get, E.eval, BinOp.eval, h18]
          exact bv_add_neg3 _ (by omega))
  rw [show 4 * g + 3 - 4 * g + 1 = 4 by omega] at hstH hs3_11
  have hs3_pc' : s3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 193) := by rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; decide
  -- `[186..187]` `mv s2, a2; mv a0, s3`
  have hst2 := symRun_reloc p2SymG2 p2IndepG2 (p2Sub 193 2 p2BlkG2 rfl (by decide)) s3 hs3_pc'
    (by simp [Result.obligs, p2SymG2.res, Oblig.all])
  set s4 := p2SymG2.res.st.toState s3 (p2SymG2.res.pc.eval s3 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 193)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 195) := by rw [hs4, SymState.toState_pc]; simp only [p2SymG2.res, E.eval]; decide
  have hreg2 : RegsPreserved [.x10, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmem2 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil p2MemNilG2 s3 _
  have hfj2 : fetch signImage s4 = some (.base (.JAL .x1 (-5772#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig2 195 0x975fe0ef#32 rfl s4 hs4_pc]; rfl
  have hstJ2 := Steps.of_jal_ra hfj2
  set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (-5772#21)) with hs5
  set grpSum : Nat := ∑ m : Fin 4, p2SymRaw sig (4 * g + m.val) * 155 ^ m.val with hgrpSum
  have hgrp_lt : grpSum < 2 ^ 32 := by
    have h1 : grpSum ≤ ∑ m : Fin 4, 159 * 155 ^ m.val :=
      Finset.sum_le_sum (fun m _ => Nat.mul_le_mul_right _ (p2SymRaw_le sig _))
    have h2 : (∑ m : Fin 4, 159 * 155 ^ m.val) = 595940904 := by simp [Fin.sum_univ_succ]
    omega
  have hs5_19 : s5.getReg .x19 = BitVec.ofNat 64 (155 ^ 4) := by
    rw [hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x19 (by decide), hregH .x19 (by decide), hs2,
      jal_getReg_ne _ _ _ (by decide), hreg1 .x19 (by decide), h19]
  obtain ⟨s6, hstMA, hs6_pc, hs6_limbs, hregMA, hmemMA⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 s5 (by change s4.pc + _ = _; rw [hs4_pc]; decide)
      (p2TailPrefix sig (p2SymRaw sig) (4 * g + 4)) (155 ^ 4) grpSum (by decide) (by decide) hgrp_lt
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
          simp only [p2SymG2.res, RegFile.get, E.eval]
          rw [hregH .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x19 (by decide), h19])
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x11 (by decide), hs3_11]; simp [grpSum])
      (fun k => by rw [hs5, jal_getMem, hmem2, hmemH, hs2, jal_getMem, hmem1]; exact hlimbs k)
  have hs6_pc' : s6.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 196) := by rw [hs6_pc, hs5, jal_getReg_x1, hs4_pc]; decide
  have hstep := p2TailPrefix_step sig (p2SymRaw sig) (4 * g) 4 (by unfold N_NODES; omega)
  rw [show 4 * g + 4 = 4 * g + 4 from rfl] at hs6_limbs
  have hs6_limbs' : Limbs37Hold s6 (p2TailPrefix sig (p2SymRaw sig) (4 * g)) := by rw [← hstep]; exact hs6_limbs
  have hs6_18 : s6.getReg .x18 = BitVec.ofNat 64 (4 * g) + 0xffffffffffffffff#64 := by
    rw [hregMA .x18 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
    simp only [p2SymG2.res, RegFile.get, E.eval, hs3_12]
  -- `[189]` `bge s2, zero`
  have hst3 := symRun_reloc p2SymG3 p2IndepG3 (p2Sub 196 1 p2BlkG3 rfl (by decide)) s6 hs6_pc'
    (by simp [Result.obligs, p2SymG3.res, Oblig.all])
  set s7 := p2SymG3.res.st.toState s6 (p2SymG3.res.pc.eval s6 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 196)) - 0x1000#64)) with hs7
  have hreg3 : RegsPreserved [] s6 s7 := SymState.regsPreserved (by decide) s6 _
  have hmem3 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil p2MemNilG3 s6 _
  have hreg07 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x28, .x29, .x30] s s7 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hreg3 r (fun hm => by cases hm), hregMA r (fun hm => hr (reg_mem_of_subset rfl hm)), hs5, jal_getReg_ne _ _ _ hr1,
      hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregH r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs2, jal_getReg_ne _ _ _ hr1, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmem07 : MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s s7 := fun a ha => by
    rw [hmem3, hmemMA a ha, hs5, jal_getMem, hmem2, hmemH, hs2, jal_getMem, hmem1]
  refine ⟨s7, Steps.of_eq (((((((hst1.trans hstJ1).trans hstH).trans hst2).trans hstJ2).trans hstMA).trans hst3))
      (by simp [p2SymG1.res, p2SymG2.res, p2SymG3.res]) (by simp [p2SymG1.res, p2SymG2.res, p2SymG3.res]),
    ?_, by rw [hreg3 .x18 (by decide), hs6_18], fun k => by rw [hmem3]; exact hs6_limbs' k, hreg07, hmem07⟩
  rw [hs7, SymState.toState_pc]
  simp only [p2SymG3.res, E.eval, CmpOp.eval, hs6_18]
  by_cases hg0 : g = 0
  · subst hg0; simp only [if_pos rfl]; decide
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [if_neg hg0, show 4 * (g' + 1) = (4 * g' + 3) + 1 by omega, bv_succ_add_neg1',
      bv_ofNat_slt_ofNat (4 * g' + 3) 0 (by omega) (by decide)]
    simp only [show ¬ (4 * g' + 3 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide

private theorem p2_grp_loop (sig : Sig) :
    ∀ (g : Nat) (_hg : g ≤ 43) (s : MachineState),
      s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 189) →
      SigInMem s sig →
      Limbs37Hold s (p2TailPrefix sig (p2SymRaw sig) (4 * g + 4)) →
      s.getReg .x18 = BitVec.ofNat 64 (4 * g + 3) →
      s.getReg .x19 = BitVec.ofNat 64 (155 ^ 4) →
      ∃ t,
        Steps signImage s (508 * (g + 1)) (664 * (g + 1)) t ∧
        t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 197) ∧
        Limbs37Hold t (p2TailPrefix sig (p2SymRaw sig) 0) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s t := by
  intro g
  induction g with
  | zero =>
    intro _ s hpc hsig hlimbs h18 h19
    obtain ⟨t, hst, htpc, _, htl, hreg, hmem⟩ := p2_grp_body sig 0 (by decide) s hpc hsig hlimbs h18 h19
    exact ⟨t, by simpa using hst, by rw [htpc, if_pos rfl], htl, hreg, hmem⟩
  | succ g ih =>
    intro hg s hpc hsig hlimbs h18 h19
    obtain ⟨t1, hst1, ht1pc, ht1_18, ht1l, hreg1, hmem1⟩ := p2_grp_body sig (g + 1) hg s hpc hsig hlimbs h18 h19
    have hsig1 : SigInMem t1 sig := SigInMem.of_memEqOutside hsig hmem1 (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; decide)
    obtain ⟨t, hst, htpc, htl, hreg, hmem⟩ :=
      ih (by omega) t1 (by rw [ht1pc, if_neg (by omega)]) hsig1 (by rw [show 4 * g + 4 = 4 * (g + 1) by omega]; exact ht1l)
        (by rw [ht1_18, show 4 * (g + 1) = (4 * g + 3) + 1 by omega, bv_succ_add_neg1'])
        (by rw [hreg1 .x19 (by decide), h19])
    exact ⟨t, Steps.of_eq (hst1.trans hst) (by ring) (by ring), htpc, htl,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), hmem1.trans hmem⟩

/-! ### `p2_tail_store` (`[203..210]`) -/

private theorem p2_tail_store_loop (X : Nat) :
    ∀ (rem i : Nat) (_hi : i + rem = 47) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 203) →
      Limbs37Hold s X →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2662 + 4 * i) →
      s.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 47#64 →
      ∃ t,
        Steps signImage s (30 * rem) (30 * rem) t ∧
        t.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 211) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2662 + 4 * 47) ∧
        t.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * 47) ∧
        (∀ k, 4 * i ≤ k → k < 188 → t.getByte (BitVec.ofNat 64 (80 + 2662 + k)) =
          (BitVec.ofNat 64 ((X / 2 ^ (32 * (k / 4))) % 2 ^ 32)).extractLsb' (8 * (k % 4)) 8) ∧
        (∀ a : Word, (a.toNat < 2742 + 4 * i ∨ 2930 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x18] s t ∧
        MemEqOutside [(80, 2952)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hlimbs h8 h9 h18 h19
    have hi_lt : i < 47 := by omega
    have hobl1 : p2SymTS1.res.obligs s := by
      simp only [Result.obligs, p2SymTS1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_LIMBS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst1 := symRun_reloc p2SymTS1 p2IndepTS1 (p2Sub 203 3 p2BlkTS1 rfl (by decide)) s hpc hobl1
    set s1 := p2SymTS1.res.st.toState s (p2SymTS1.res.pc.eval s + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 203)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 206) := by rw [hs1, SymState.toState_pc]; simp only [p2SymTS1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil p2MemNilTS1 s _
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-5668#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig2 206 0x9ddfe0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-5668#21)) with hs2
    obtain ⟨s3, hstS, hs3_pc, hs3_b, hs3_bout, hs3_mout, hregS⟩ :=
      storeLeBytes_spec codeAt_SG_store_le_bytes s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide)
        (BitVec.ofNat 64 (80 + 2662 + 4 * i)) (BitVec.ofNat 64 ((X / 2 ^ (32 * i)) % 2 ^ 32))
        4 (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymTS1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymTS1.res, RegFile.get, E.eval, Addr.eval, h9, hlimbs ⟨i, by omega⟩])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [p2SymTS1.res, RegFile.get, E.eval])
    have hs3_pc' : s3.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 207) := by rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; decide
    have hst2 := symRun_reloc p2SymTS2 p2IndepTS2 (p2Sub 207 4 p2BlkTS2 rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, p2SymTS2.res, Oblig.all])
    set s4 := p2SymTS2.res.st.toState s3 (p2SymTS2.res.pc.eval s3 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 207)) - 0x1000#64)) with hs4
    have hreg2 : RegsPreserved [.x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil p2MemNilTS2 s3 _
    have hreg03 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s3 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregS r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, jal_getReg_ne _ _ _ hr1,
        hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hreg04 : RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x18] s s4 :=
      hreg03.trans hreg2 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem04 : MemEqOutside [(80, 2952)] s s4 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      rw [hmem2, hs3_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        hs2, jal_getMem, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 47#64 = decide (i + 1 < 47) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]
    have hst04 : Steps signImage s 30 30 s4 :=
      Steps.of_eq (((hst1.trans hstJ).trans hstS).trans hst2)
        (by simp [p2SymTS1.res, p2SymTS2.res]) (by simp [p2SymTS1.res, p2SymTS2.res])
    have hs4_b : ∀ b < 4, s4.getByte (BitVec.ofNat 64 (80 + 2662 + (4 * i + b))) =
        (BitVec.ofNat 64 ((X / 2 ^ (32 * i)) % 2 ^ 32)).extractLsb' (8 * b) 8 := fun b hb => by
      have h1 : s4.getByte (BitVec.ofNat 64 (80 + 2662 + (4 * i + b))) = s3.getByte (BitVec.ofNat 64 (80 + 2662 + (4 * i + b))) := by
        unfold MachineState.getByte; rw [hmem2]
      have haddr : BitVec.ofNat 64 (80 + 2662 + (4 * i + b)) = BitVec.ofNat 64 (80 + 2662 + 4 * i) + BitVec.ofNat 64 b := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [h1, haddr, hs3_b b hb]
    have hs4_bout : ∀ a : Word, (a.toNat < 2742 + 4 * i ∨ 2742 + 4 * (i + 1) ≤ a.toNat) → s4.getByte a = s.getByte a := fun a ha => by
      have h1 : s4.getByte a = s3.getByte a := by unfold MachineState.getByte; rw [hmem2]
      rw [h1, hs3_bout a (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      unfold MachineState.getByte; rw [hs2, jal_getMem, hmem1]
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (80 + 2662 + 4 * (i + 1)) := by
      rw [hs4, SymState.toState_getReg]; simp only [p2SymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x8 (by decide), h8]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hs4_9 : s4.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hs4, SymState.toState_getReg]; simp only [p2SymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x9 (by decide), h9]
      apply BitVec.eq_of_toNat_eq; simp [ADDR_LIMBS, BitVec.toNat_add]; omega
    have hbyte_k : ∀ k, 4 * i ≤ k → k < 4 * (i + 1) → s4.getByte (BitVec.ofNat 64 (80 + 2662 + k)) =
        (BitVec.ofNat 64 ((X / 2 ^ (32 * (k / 4))) % 2 ^ 32)).extractLsb' (8 * (k % 4)) 8 := fun k hk1 hk2 => by
      have hkd : k / 4 = i := by omega
      have hkm : 4 * i + k % 4 = k := by omega
      rw [hkd, ← hs4_b (k % 4) (by omega), hkm]
    cases m with
    | zero =>
      have hs4_pc : s4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 211) := by
        rw [hs4, SymState.toState_pc]; simp only [p2SymTS2.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg03 .x18 (by decide), hreg03 .x19 (by decide), h18, h19, hcmp,
          show ¬ (i + 1 < 47) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hi46 : i + 1 = 47 := by omega
      refine ⟨s4, Steps.of_eq hst04 (by omega) (by omega), hs4_pc, by rw [hs4_8, hi46],
        by rw [hs4_9, hi46], fun k hk1 hk2 => hbyte_k k hk1 (by omega), fun a ha => hs4_bout a (by omega), hreg04, hmem04⟩
    | succ m' =>
      have hs4_pc : s4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 203) := by
        rw [hs4, SymState.toState_pc]; simp only [p2SymTS2.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg03 .x18 (by decide), hreg03 .x19 (by decide), h18, h19, hcmp,
          show i + 1 < 47 by omega, decide_true, ↓reduceIte]; decide
      have hlimbs4 : Limbs37Hold s4 X := fun k => by
        rw [hmem04 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_LIMBS, BitVec.toNat_add]; omega)]
        exact hlimbs k
      obtain ⟨t, hstT, htpc, ht8, ht9, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc hlimbs4 hs4_8 hs4_9
          (by rw [hs4, SymState.toState_getReg]; simp only [p2SymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x18 (by decide), h18, bv_ofNat_add])
          (by rw [hreg04 .x19 (by decide), h19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ?_, ?_,
        hreg04.trans hregT (fun _ h => h) (fun _ h => h), hmem04.trans hmemT⟩
      · intro k hk1 hk2
        by_cases hgt : 4 * (i + 1) ≤ k
        · exact htb k hgt hk2
        · rw [htbout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hbyte_k k hk1 (by omega)
      · intro a ha; rw [htbout a (by omega)]; exact hs4_bout a (by omega)

theorem ctrHi_word4 {w0 w1 w2 w3 : Nat} (c0 : BitVec w0) (c1 : BitVec w1) (c2 : BitVec w2) (c3 : BitVec w3)
    (h0 : w0 ≤ 24) (h1 : w1 ≤ 24) (h2 : w2 ≤ 24) (h3 : w3 ≤ 24) :
    ((((c3.zeroExtend 64 >>> 18) * 17#64 + c2.zeroExtend 64 >>> 18) * 22#64 + c1.zeroExtend 64 >>> 18) * 22#64 +
        c0.zeroExtend 64 >>> 18 : Word) =
      BitVec.ofNat 64 (c0.toNat / 2 ^ 18 + 22 * (c1.toNat / 2 ^ 18 + 22 * (c2.toNat / 2 ^ 18 + 17 * (c3.toNat / 2 ^ 18)))) := by
  have e0 : (c0.zeroExtend 64).toNat = c0.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le c0.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have e1 : (c1.zeroExtend 64).toNat = c1.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le c1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have e2 : (c2.zeroExtend 64).toNat = c2.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le c2.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have e3 : (c3.zeroExtend 64).toNat = c3.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le c3.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have b0 : c0.toNat < 2 ^ 24 := lt_of_lt_of_le c0.isLt (Nat.pow_le_pow_right (by decide) h0)
  have b1 : c1.toNat < 2 ^ 24 := lt_of_lt_of_le c1.isLt (Nat.pow_le_pow_right (by decide) h1)
  have b2 : c2.toNat < 2 ^ 24 := lt_of_lt_of_le c2.isLt (Nat.pow_le_pow_right (by decide) h2)
  have b3 : c3.toNat < 2 ^ 24 := lt_of_lt_of_le c3.isLt (Nat.pow_le_pow_right (by decide) h3)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e0, e1, e2, e3,
    BitVec.toNat_ofNat]
  omega


/-! ### Full `pack_sig2` Specification (`packSig2_spec`) -/

def packSig2Clob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31]

/-- Full RV64IM refinement of `pack_sig2` (`SG_CODE_pack_sig2` at `0x29d8#64`, `sp = DATA_BASE`): the
2,852-byte wire image of `sig` (canonical radix-155 symbols, i.e. under `NodesValid`). -/
theorem packSig2_spec (sig : Sig) (s : MachineState) (hpc : s.pc = SG_P2_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (hsig : SigInMem s sig) (hctr : Spec.CtrInBounds sig) :
    ∃ st cyc t,
      st ≤ 60000 ∧ cyc ≤ 70000 ∧
      Steps signImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (NodesValid sig → readBuffer t 80 SIG_BYTES = encodeSig sig) ∧
      RegsPreserved packSig2Clob s t ∧
      MemEqOutside [(80, 2952),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192),
                    (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384),
                    (P2_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  -- Phase 1 `[0..99]`
  obtain ⟨st1, s1, M0, hst1_le, hst1, hs1_pc, hs1_2, hs1_sp0, hs1_sp8, hs1_sp16, hs1_sp24, hs1_sp32, hs1_sp40, hs1_sp48,
    hsig1, hM0, hmid1, hbytes1, hreg1, hmem1⟩ := p2_phase1_nodes sig s hpc hsp hsig
  -- `p2_mid_copy` `[100..111]`
  have hstMCI := symRun_reloc p2SymMCopyInit p2IndepMCopyInit (p2Sub 100 6 p2BlkMCopyInit rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, p2SymMCopyInit.res, Oblig.all])
  set s2 := p2SymMCopyInit.res.st.toState s1 (p2SymMCopyInit.res.pc.eval s1 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 100)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 106) := by rw [hs2, SymState.toState_pc]; simp only [p2SymMCopyInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemMCI : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil p2MemNilMCopyInit s1 _
  obtain ⟨s3, hstMC, hs3_pc, hs3_midb, hs3_bout, hregMC, hmemMC⟩ :=
    p2_mid_copy_loop sig M0 hM0 59 0 (by decide) (by decide) s2 hs2_pc
      (fun k hk => by unfold MachineState.getByte; rw [hmemMCI]; exact hmid1 k hk)
      (by rw [hs2, SymState.toState_getReg]; simp [p2SymMCopyInit.res, RegFile.get, E.eval, ADDR_MIDBUF])
      (by rw [hs2, SymState.toState_getReg]; simp [p2SymMCopyInit.res, RegFile.get, E.eval])
      (by rw [hs2, SymState.toState_getReg]; simp [p2SymMCopyInit.res, RegFile.get, E.eval])
      (by rw [hs2, SymState.toState_getReg]; simp [p2SymMCopyInit.res, RegFile.get, E.eval])
  have hs3_5 : s3.getReg .x5 = ADDR_MIDBUF := by
    rw [hregMC .x5 (by decide), hs2, SymState.toState_getReg]; simp [p2SymMCopyInit.res, RegFile.get, E.eval, ADDR_MIDBUF]
  have hmid3 : MidBufHolds s3 (M0 ||| (p2AllMid sig).zeroExtend 1536) := fun k hk => by
    rw [hs3_bout _ (by right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
    unfold MachineState.getByte; rw [hmemMCI]; exact hmid1 k hk
  have hsig3 : SigInMem s3 sig :=
    SigInMem.of_memEqOutside
      (SigInMem.of_memEqOutside (ranges := []) hsig1 (fun a _ => hmemMCI a) (fun _ h => by cases h)) hmemMC
      (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  -- `[112]` `LBU x21, 59(x5)` (`mid6`)
  have hfRem : fetch signImage s3 = some (.base (.LBU .x21 .x5 59#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig2 112 0x03b2ca83#32 rfl s3 hs3_pc]; rfl
  have hvRem : accessValid (s3.getReg .x5 + signExtend12 59#12) 1 = true := by
    rw [hs3_5, show signExtend12 59#12 = 59#64 from rfl]; decide
  have hstRem := Steps.of_lbu hfRem hvRem
  set s4 := (s3.setReg .x21 ((s3.getByte (s3.getReg .x5 + signExtend12 59#12)).zeroExtend 64)).setPC (s3.pc + 4#64) with hs4
  have hs4_pc : s4.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 113) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
  have hs4_21 : s4.getReg .x21 = ((p2AllMid sig).extractLsb' 472 3).zeroExtend 64 := by
    rw [hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3_5,
      show signExtend12 59#12 = BitVec.ofNat 64 59 from rfl, hmid3 59 (by decide),
      midbuf_or_byte M0 _ hM0 59 (by decide), mid6_word]
  have hsig4 : SigInMem s4 sig := SigInMem.of_memEqOutside (ranges := []) hsig3 (fun a _ => by rw [hs4, MachineState.getMem_setPC, MachineState.getMem_setReg]) (fun _ h => by cases h)
  -- `[113..120]` loads
  have hoblTL : p2SymTopLoad.res.obligs s4 := by
    simp only [Result.obligs, p2SymTopLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hstTL := symRun_reloc p2SymTopLoad p2IndepTopLoad (p2Sub 113 8 p2BlkTopLoad rfl (by decide)) s4 hs4_pc hoblTL
  set s5 := p2SymTopLoad.res.st.toState s4 (p2SymTopLoad.res.pc.eval s4 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 113)) - 0x1000#64)) with hs5
  have hs5_pc : s5.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 121) := by rw [hs5, SymState.toState_pc]; simp only [p2SymTopLoad.res, E.eval]; decide
  have hregTL : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmemTL : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil p2MemNilTopLoad s4 _
  have hs5_21 : s5.getReg .x21 = ((p2AllMid sig).extractLsb' 472 3).zeroExtend 64 := by
    rw [hregTL .x21 (by decide), hs4_21]
  have hs5_7 : s5.getReg .x7 = sig.salt.extractLsb' 0 64 := by
    rw [hs5, SymState.toState_getReg]; simp only [p2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4256#64 : Word) = ADDR_SALT from rfl, hsig4.2.2.1]; rfl
  have hs5_28 : s5.getReg .x28 = sig.salt.extractLsb' 64 64 := by
    rw [hs5, SymState.toState_getReg]; simp only [p2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4264#64 : Word) = ADDR_SALT + 8#64 from rfl, hsig4.2.2.2.1]; rfl
  have hs5_29 : s5.getReg .x29 = (sig.salt.extractLsb' 128 1).zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]; simp only [p2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4272#64 : Word) = ADDR_SALT + 16#64 from rfl, hsig4.2.2.2.2.1, saltTop1_word]
  have hs5_10 : s5.getReg .x10 = (sig.ht ⟨0, by decide⟩).ctr.zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]; simp only [p2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4288#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 0) from rfl, hsig4.2.2.2.2.2 ⟨0, by decide⟩]
  have hs5_11 : s5.getReg .x11 = (sig.ht ⟨1, by decide⟩).ctr.zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]; simp only [p2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4296#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 1) from rfl, hsig4.2.2.2.2.2 ⟨1, by decide⟩]
  have hs5_12 : s5.getReg .x12 = (sig.ht ⟨2, by decide⟩).ctr.zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]; simp only [p2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4304#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 2) from rfl, hsig4.2.2.2.2.2 ⟨2, by decide⟩]
  have hs5_13 : s5.getReg .x13 = (sig.ht ⟨3, by decide⟩).ctr.zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]; simp only [p2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4312#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 3) from rfl, hsig4.2.2.2.2.2 ⟨3, by decide⟩]
  -- `[121..153]` top words and `ctrHi`
  have hstTC := symRun_reloc p2SymTopCalc p2IndepTopCalc (p2Sub 121 33 p2BlkTopCalc rfl (by decide)) s5 hs5_pc
    (by simp [Result.obligs, p2SymTopCalc.res, Oblig.all])
  set s6 := p2SymTopCalc.res.st.toState s5 (p2SymTopCalc.res.pc.eval s5 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 121)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 154) := by rw [hs6, SymState.toState_pc]; simp only [p2SymTopCalc.res, E.eval]; decide
  have hregTC : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x20] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmemTC : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil p2MemNilTopCalc s5 _
  have hs6_14 : s6.getReg .x14 = (p2TopBits sig).extractLsb' 128 64 := by
    rw [hs6, SymState.toState_getReg]
    simp only [p2SymTopCalc.res, RegFile.get, E.eval, BinOp.eval, hs5_29, hs5_10, hs5_11, hs5_12, hs5_13,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (19#64 : Word).toNat % 64 = 19 from rfl,
      show (37#64 : Word).toNat % 64 = 37 from rfl, show (46#64 : Word).toNat % 64 = 46 from rfl,
      show (55#64 : Word).toNat % 64 = 55 from rfl]
    exact p2_topW2 sig
  have hs6_15 : s6.getReg .x15 = ((p2TopBits sig).extractLsb' 192 15).zeroExtend 64 := by
    rw [hs6, SymState.toState_getReg]
    simp only [p2SymTopCalc.res, RegFile.get, E.eval, BinOp.eval, hs5_13, hs5_21,
      show (9#64 : Word).toNat % 64 = 9 from rfl, show (46#64 : Word).toNat % 64 = 46 from rfl]
    exact p2_topW3 sig
  have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (p2CtrHi sig) := by
    rw [hs6, SymState.toState_getReg]
    simp only [p2SymTopCalc.res, RegFile.get, E.eval, BinOp.eval, hs5_10, hs5_11, hs5_12, hs5_13,
      show (18#64 : Word).toNat % 64 = 18 from rfl]
    exact ctrHi_word4 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have hs6_7 : s6.getReg .x7 = (p2TopBits sig).extractLsb' 0 64 := by
    rw [hregTC .x7 (by decide), hs5_7, p2_topW0]
  have hs6_28 : s6.getReg .x28 = (p2TopBits sig).extractLsb' 64 64 := by
    rw [hregTC .x28 (by decide), hs5_28, p2_topW1]
  -- `[154..173]` limb stores
  have hoblTS : p2SymTopStore.res.obligs s6 := by
    simp only [Result.obligs, p2SymTopStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hstTS := symRun_reloc p2SymTopStore p2IndepTopStore (p2Sub 154 20 p2BlkTopStore rfl (by decide)) s6 hs6_pc hoblTS
  set s7 := p2SymTopStore.res.st.toState s6 (p2SymTopStore.res.pc.eval s6 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 154)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 174) := by rw [hs7, SymState.toState_pc]; simp only [p2SymTopStore.res, E.eval]; decide
  have hregTS : RegsPreserved [.x5, .x6, .x7] s6 s7 := SymState.regsPreserved (by decide) s6 _
  have hmemTS : MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 56)] s6 s7 := by
    rw [hs7]; apply SymState.memEqOutside s6 _
    intro kv hkv a ha
    have h0 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 56) (by simp)
    simp only [p2SymTopStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp only [ADDR_LIMBS, BitVec.toNat_ofNat] at h0 this; omega)
  -- `p2_tail_zero` `[174..176]`
  obtain ⟨s8, hstTZ, hs8_pc, hs8_tz, hregTZ, hmemTZ⟩ :=
    p2_tail_zero_loop 41 0 (by decide) (by decide) s7 hs7_pc
      (by rw [hs7, SymState.toState_getReg]; simp [p2SymTopStore.res, RegFile.get, E.eval, ADDR_LIMBS])
      (by rw [hs7, SymState.toState_getReg]; simp [p2SymTopStore.res, RegFile.get, E.eval, ADDR_LIMBS])
  have hlimbs8 : Limbs37Hold s8 (p2TopBits sig).toNat := fun k => by
    have hk := k.isLt
    by_cases h7 : k.val < 7
    · rw [hmemTZ _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_LIMBS, BitVec.toNat_add]; omega)]
      have h7cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by omega
      rcases h7cases with h | h | h | h | h | h | h <;>
        (rw [h, hs7, SymState.toState_getMem];
         simp only [p2SymTopStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hs6_7, hs6_28, hs6_14, hs6_15,
           ADDR_LIMBS, BitVec.add_zero, show (32#64 : Word).toNat % 64 = 32 from rfl])
      · exact topBits_limb_lo (p2TopBits sig) 0 (by decide)
      · exact topBits_limb_hi (p2TopBits sig) 0 (by decide)
      · exact topBits_limb_lo (p2TopBits sig) 1 (by decide)
      · exact topBits_limb_hi (p2TopBits sig) 1 (by decide)
      · exact topBits_limb_lo (p2TopBits sig) 2 (by decide)
      · exact topBits_limb_hi (p2TopBits sig) 2 (by decide)
      · exact topBits_limb_6 (p2TopBits sig)
    · rw [hs8_tz k.val (by omega) hk]
      have hdiv0 : (p2TopBits sig).toNat / 2 ^ (32 * k.val) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le (p2TopBits sig).isLt (Nat.pow_le_pow_right (by decide) (by unfold TOP_BITS; omega)))
      rw [hdiv0]; rfl
  have hmem38 : MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s3 s8 := fun a ha => by
    have h0 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
    rw [hmemTZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemTS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemTC, hmemTL, hs4, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsig8 : SigInMem s8 sig := SigInMem.of_memEqOutside hsig3 hmem38 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs8_20 : s8.getReg .x20 = BitVec.ofNat 64 (p2CtrHi sig) := by
    rw [hregTZ .x20 (by decide), hregTS .x20 (by decide), hs6_20]
  have hctrHi := p2CtrHi_lt sig hctr
  -- `[177..179]` + JAL `sym_horner(ctrHi, 176, 176)`
  have hstH1 := symRun_reloc p2SymH1 p2IndepH1 (p2Sub 177 3 p2BlkH1 rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, p2SymH1.res, Oblig.all])
  set s9 := p2SymH1.res.st.toState s8 (p2SymH1.res.pc.eval s8 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 177)) - 0x1000#64)) with hs9
  have hs9_pc : s9.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 180) := by rw [hs9, SymState.toState_pc]; simp only [p2SymH1.res, E.eval]; decide
  have hregH1 : RegsPreserved [.x11, .x12, .x13] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemH1 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil p2MemNilH1 s8 _
  have hfjH : fetch signImage s9 = some (.base (.JAL .x1 176#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig2 180 0x0b0000ef#32 rfl s9 hs9_pc]; rfl
  have hstJH := Steps.of_jal_ra hfjH
  set s10 := (s9.setReg .x1 (s9.pc + 4#64)).setPC (s9.pc + signExtend21 176#21) with hs10
  have hsig10 : SigInMem s10 sig :=
    SigInMem.of_memEqOutside (ranges := []) hsig8 (fun a _ => by rw [hs10, jal_getMem, hmemH1]) (fun _ h => by cases h)
  obtain ⟨s11, hstSH, hs11_pc, hs11_11, hs11_12, hregSH, hmemSH⟩ :=
    symHorner_spec sig s10 (by change s9.pc + _ = _; rw [hs9_pc]; decide) hsig10 (p2CtrHi sig) 176 176
      (by decide) (by decide)
      (by rw [show 176 - 176 + 1 = 1 from rfl]
          calc (p2CtrHi sig + 2) * 155 ^ 1 ≤ 106966 * 155 ^ 1 := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 2 ^ 64 := by norm_num)
      (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [p2SymH1.res, RegFile.get, E.eval, hs8_20])
      (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [p2SymH1.res, RegFile.get, E.eval])
      (by rw [hs10, jal_getReg_ne _ _ _ (by decide), hs9, SymState.toState_getReg]; simp [p2SymH1.res, RegFile.get, E.eval])
  have hs11_pc' : s11.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 181) := by rw [hs11_pc, hs10, jal_getReg_x1, hs9_pc]; decide
  set a1v : Nat := p2CtrHi sig * 155 ^ (176 - 176 + 1) + ∑ m : Fin (176 - 176 + 1), p2SymRaw sig (176 + m.val) * 155 ^ m.val with ha1v
  have ha1v_lt : a1v < 2 ^ 32 := by
    have h1 : (∑ m : Fin (176 - 176 + 1), p2SymRaw sig (176 + m.val) * 155 ^ m.val) ≤ ∑ m : Fin 1, 159 * 155 ^ m.val :=
      Finset.sum_le_sum (fun m _ => Nat.mul_le_mul_right _ (p2SymRaw_le sig _))
    have h2 : (∑ m : Fin 1, 159 * 155 ^ m.val) = 159 := by simp
    have h3 : p2CtrHi sig * 155 ^ (176 - 176 + 1) ≤ 106963 * 155 := by
      rw [show 176 - 176 + 1 = 1 from rfl, pow_one]; omega
    omega
  -- `[181..183]` + JAL `muladd_u32(155 * 106964, a1)`
  have hstM1 := symRun_reloc p2SymM1 p2IndepM1 (p2Sub 181 3 p2BlkM1 rfl (by decide)) s11 hs11_pc'
    (by simp [Result.obligs, p2SymM1.res, Oblig.all])
  set s12 := p2SymM1.res.st.toState s11 (p2SymM1.res.pc.eval s11 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 181)) - 0x1000#64)) with hs12
  have hs12_pc : s12.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 184) := by rw [hs12, SymState.toState_pc]; simp only [p2SymM1.res, E.eval]; decide
  have hregM1 : RegsPreserved [.x10, .x18] s11 s12 := SymState.regsPreserved (by decide) s11 _
  have hmemM1 : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil p2MemNilM1 s11 _
  have hfjM : fetch signImage s12 = some (.base (.JAL .x1 (-5728#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig2 184 0x9a1fe0ef#32 rfl s12 hs12_pc]; rfl
  have hstJM := Steps.of_jal_ra hfjM
  set s13 := (s12.setReg .x1 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 (-5728#21)) with hs13
  obtain ⟨s14, hstMA, hs14_pc, hs14_limbs, hregMA, hmemMA⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 s13 (by change s12.pc + _ = _; rw [hs12_pc]; decide)
      (p2TopBits sig).toNat 16579420 a1v (by decide) (by decide) ha1v_lt
      (by rw [hs13, jal_getReg_ne _ _ _ (by decide), hs12, SymState.toState_getReg]; simp [p2SymM1.res, RegFile.get, E.eval])
      (by rw [hs13, jal_getReg_ne _ _ _ (by decide), hregM1 .x11 (by decide), hs11_11])
      (fun k => by rw [hs13, jal_getMem, hmemM1, hmemSH, hs10, jal_getMem, hmemH1]; exact hlimbs8 k)
  have hs14_pc' : s14.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 185) := by rw [hs14_pc, hs13, jal_getReg_x1, hs12_pc]; decide
  rw [p2TailPrefix_176 sig (p2SymRaw sig) a1v ha1v] at hs14_limbs
  -- `[185..188]` `s3 = 155^4`
  have hstS3 := symRun_reloc p2SymS3 p2IndepS3 (p2Sub 185 4 p2BlkS3 rfl (by decide)) s14 hs14_pc'
    (by simp [Result.obligs, p2SymS3.res, Oblig.all])
  set s15 := p2SymS3.res.st.toState s14 (p2SymS3.res.pc.eval s14 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 185)) - 0x1000#64)) with hs15
  have hs15_pc : s15.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 189) := by rw [hs15, SymState.toState_pc]; simp only [p2SymS3.res, E.eval]; decide
  have hregS3 : RegsPreserved [.x19] s14 s15 := SymState.regsPreserved (by decide) s14 _
  have hmemS3 : ∀ a, s15.getMem a = s14.getMem a := SymState.memEq_of_nil p2MemNilS3 s14 _
  have hmem815 : MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s8 s15 := fun a ha => by
    rw [hmemS3, hmemMA a ha, hs13, jal_getMem, hmemM1, hmemSH, hs10, jal_getMem, hmemH1]
  have hsig15 : SigInMem s15 sig := SigInMem.of_memEqOutside hsig8 hmem815 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  -- `p2_grp` `[189..196]`
  obtain ⟨s16, hstG, hs16_pc, hs16_limbs, hregG, hmemG⟩ :=
    p2_grp_loop sig 43 (by decide) s15 hs15_pc hsig15 (fun k => by rw [hmemS3]; exact hs14_limbs k)
      (by rw [hregS3 .x18 (by decide), hregMA .x18 (by decide), hs13, jal_getReg_ne _ _ _ (by decide), hs12,
            SymState.toState_getReg]
          simp only [p2SymM1.res, RegFile.get, E.eval, hs11_12]
          exact bv_succ_add_neg1' 175)
      (by rw [hs15, SymState.toState_getReg]; simp [p2SymS3.res, RegFile.get, E.eval, BinOp.eval])
  -- `[197..202]` + `p2_tail_store` `[203..210]`
  have hstTSI := symRun_reloc p2SymTSInit p2IndepTSInit (p2Sub 197 6 p2BlkTSInit rfl (by decide)) s16 hs16_pc
    (by simp [Result.obligs, p2SymTSInit.res, Oblig.all])
  set s17 := p2SymTSInit.res.st.toState s16 (p2SymTSInit.res.pc.eval s16 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 197)) - 0x1000#64)) with hs17
  have hs17_pc : s17.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 203) := by rw [hs17, SymState.toState_pc]; simp only [p2SymTSInit.res, E.eval]; decide
  have hregTSI : RegsPreserved [.x8, .x9, .x18, .x19] s16 s17 := SymState.regsPreserved (by decide) s16 _
  have hmemTSI : ∀ a, s17.getMem a = s16.getMem a := SymState.memEq_of_nil p2MemNilTSInit s16 _
  obtain ⟨s18, hstTSt, hs18_pc, hs18_8, hs18_9, hs18_tb, hs18_bout, hregTSt, hmemTSt⟩ :=
    p2_tail_store_loop (p2TailPrefix sig (p2SymRaw sig) 0) 47 0 (by decide) (by decide) s17 hs17_pc
      (fun k => by rw [hmemTSI]; exact hs16_limbs k)
      (by rw [hs17, SymState.toState_getReg]; simp [p2SymTSInit.res, RegFile.get, E.eval])
      (by rw [hs17, SymState.toState_getReg]; simp [p2SymTSInit.res, RegFile.get, E.eval, ADDR_LIMBS])
      (by rw [hs17, SymState.toState_getReg]; simp [p2SymTSInit.res, RegFile.get, E.eval])
      (by rw [hs17, SymState.toState_getReg]; simp [p2SymTSInit.res, RegFile.get, E.eval])
  -- `[211..213]` + JAL `store_le_bytes(limb47, 1)`
  have hoblTL : p2SymTL.res.obligs s18 := by
    simp only [Result.obligs, p2SymTL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs18_9, BitVec.add_zero]
    apply accessValid_of_nat <;> (simp only [ADDR_LIMBS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; try omega)
  have hstTL2 := symRun_reloc p2SymTL p2IndepTL (p2Sub 211 3 p2BlkTL rfl (by decide)) s18 hs18_pc hoblTL
  set s19 := p2SymTL.res.st.toState s18 (p2SymTL.res.pc.eval s18 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 211)) - 0x1000#64)) with hs19
  have hs19_pc : s19.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 214) := by rw [hs19, SymState.toState_pc]; simp only [p2SymTL.res, E.eval]; decide
  have hregTL2 : RegsPreserved [.x10, .x11, .x12] s18 s19 := SymState.regsPreserved (by decide) s18 _
  have hmemTL2 : ∀ a, s19.getMem a = s18.getMem a := SymState.memEq_of_nil p2MemNilTL s18 _
  have hfjT : fetch signImage s19 = some (.base (.JAL .x1 (-5700#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig2 214 0x9bdfe0ef#32 rfl s19 hs19_pc]; rfl
  have hstJT := Steps.of_jal_ra hfjT
  set s20 := (s19.setReg .x1 (s19.pc + 4#64)).setPC (s19.pc + signExtend21 (-5700#21)) with hs20
  have hlimbs18 : Limbs37Hold s18 (p2TailPrefix sig (p2SymRaw sig) 0) := fun k => by
    rw [hmemTSt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_LIMBS, BitVec.toNat_add]; omega),
      hmemTSI]
    exact hs16_limbs k
  obtain ⟨s21, hstSt, hs21_pc, hs21_b, hs21_bout, hs21_mout, hregSt⟩ :=
    storeLeBytes_spec codeAt_SG_store_le_bytes s20 (by change s19.pc + _ = _; rw [hs19_pc]; decide)
      (BitVec.ofNat 64 (80 + 2662 + 4 * 47))
      (BitVec.ofNat 64 ((p2TailPrefix sig (p2SymRaw sig) 0 / 2 ^ (32 * 47)) % 2 ^ 32))
      1 (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [hs20, jal_getReg_ne _ _ _ (by decide), hs19, SymState.toState_getReg]; simp [p2SymTL.res, RegFile.get, E.eval, hs18_8])
      (by rw [hs20, jal_getReg_ne _ _ _ (by decide), hs19, SymState.toState_getReg]
          simp only [p2SymTL.res, RegFile.get, E.eval, Addr.eval, hs18_9, BitVec.add_zero]
          exact hlimbs18 ⟨47, by decide⟩)
      (by rw [hs20, jal_getReg_ne _ _ _ (by decide), hs19, SymState.toState_getReg]; simp [p2SymTL.res, RegFile.get, E.eval])
  have hs21_pc' : s21.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 215) := by rw [hs21_pc, hs20, jal_getReg_x1, hs19_pc]; decide
  -- Epilogue `[215..223]`
  have hreg1_21 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x18, .x19, .x20,
      .x21, .x28, .x29, .x30, .x31] s1 s21 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have hr21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    rw [hregSt r (fun hm => hr (reg_mem_of_subset rfl hm)), hs20, jal_getReg_ne _ _ _ hr1,
      hregTL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTSt r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTSI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregG r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregS3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMA r (fun hm => hr (reg_mem_of_subset rfl hm)), hs13, jal_getReg_ne _ _ _ hr1,
      hregM1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregSH r (fun hm => hr (reg_mem_of_subset rfl hm)), hs10, jal_getReg_ne _ _ _ hr1,
      hregH1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr21.symm,
      hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hs21_2 : s21.getReg .x2 = P2_SP_FRAME := by rw [hreg1_21 .x2 (by decide), hs1_2]
  have hmem3_21 : MemEqOutside [(80, 2952), (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s3 s21 := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    have h1 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
    rw [hs21_mout a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      hs20, jal_getMem, hmemTL2,
      hmemTSt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hmemTSI, hmemG a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmem815 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmem38 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1)]
  have hmem1_21 : MemEqOutside [(80, 2952), (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s1 s21 := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    rw [hmem3_21 a ha, hmemMC a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0), hmemMCI]
  have hoblEp : p2SymEp.res.obligs s21 := by
    simp only [Result.obligs, p2SymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs21_2, BitVec.add_zero]; decide
  have hstEp := symRun_reloc p2SymEp p2IndepEp (p2Sub 215 8 p2BlkEp rfl (by decide)) s21 hs21_pc' hoblEp
  set s22 := p2SymEp.res.st.toState s21 (p2SymEp.res.pc.eval s21 + ((SG_P2_BASE + BitVec.ofNat 64 (4 * 215)) - 0x1000#64)) with hs22
  have hs22_pc : s22.pc = SG_P2_BASE + BitVec.ofNat 64 (4 * 223) := by rw [hs22, SymState.toState_pc]; simp only [p2SymEp.res, E.eval]; decide
  have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s21 s22 := SymState.regsPreserved (by decide) s21 _
  have hmemEp : ∀ a, s22.getMem a = s21.getMem a := SymState.memEq_of_nil p2MemNilEp s21 _
  have hret := Steps.of_ret codeAt_SG_pack_sig2 223 rfl s22 hs22_pc
  set t := s22.setPC (s22.getReg .x1 &&& ~~~1#64) with ht
  have hmemAll : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192),
      (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384), (P2_SP_FRAME.toNat, DATA_BASE.toNat)] s t := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    have h2 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
    have h3 := ha (P2_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [ht, MachineState.getMem_setPC, hmemEp,
      hmem1_21 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact h0; exact h2]),
      hmem1 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> [exact h0; exact h1; exact h3])]
  have hsp_pres : ∀ off : Nat, off ≤ 48 → s21.getMem (P2_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (P2_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
    hmem1_21 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; simp [P2_SP_FRAME, ADDR_LIMBS, BitVec.toNat_add]; omega))
  have hsp0 : s21.getMem P2_SP_FRAME = s.getReg .x1 := by
    have h0 := hsp_pres 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0, hs1_sp0]
  have hs22_1 : s22.getReg .x1 = s.getReg .x1 := by
    rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, Addr.eval, hs21_2, hsp0]
  refine ⟨_, _, t,
    by simp only [p2SymMCopyInit.res, p2SymTopLoad.res, p2SymTopCalc.res, p2SymTopStore.res, p2SymH1.res, p2SymM1.res,
      p2SymS3.res, p2SymTSInit.res, p2SymTL.res, p2SymEp.res] at hst1_le ⊢; omega,
    by simp only [p2SymMCopyInit.res, p2SymTopLoad.res, p2SymTopCalc.res, p2SymTopStore.res, p2SymH1.res, p2SymM1.res,
      p2SymS3.res, p2SymTSInit.res, p2SymTL.res, p2SymEp.res] at hst1_le ⊢; omega,
    ((((((((((((((((((((((hst1).trans hstMCI).trans hstMC).trans hstRem).trans hstTL).trans hstTC).trans hstTS).trans hstTZ).trans hstH1).trans hstJH).trans hstSH).trans hstM1).trans hstJM).trans hstMA).trans hstS3).trans hstG).trans hstTSI).trans hstTSt).trans hstTL2).trans hstJT).trans hstSt).trans hstEp).trans hret,
    by change s22.getReg .x1 &&& ~~~1#64 = _; rw [hs22_1],
    ?_, ?_, hmemAll⟩
  · -- `NodesValid sig → readBuffer t 80 SIG_BYTES = encodeSig sig`
    intro hnv
    have hX : p2TailPrefix sig (p2SymRaw sig) 0 = p2TailNat sig := p2TailPrefix_raw sig hnv
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD t 80 SIG_BYTES bit hbit]
    set k := bit / 8
    set r := bit % 8
    have hk : k < 2851 := by unfold SIG_BYTES at hbit; omega
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    have hbyte_eq : t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := by
      have ht21 : t.getByte (BitVec.ofNat 64 (80 + k)) = s21.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [ht, MachineState.getMem_setPC, hmemEp]
      rw [ht21]
      by_cases h2850 : k = 2850
      · have haddr : BitVec.ofNat 64 (80 + k) = BitVec.ofNat 64 (80 + 2662 + 4 * 47) + BitVec.ofNat 64 0 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        rw [haddr, hs21_b 0 (by decide), hX, encodeSig_tail_byte sig 47 0 (by decide) (by decide), h2850]
      · rw [hs21_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have h20_18 : s20.getByte (BitVec.ofNat 64 (80 + k)) = s18.getByte (BitVec.ofNat 64 (80 + k)) := by
          unfold MachineState.getByte; rw [hs20, jal_getMem, hmemTL2]
        rw [h20_18]
        by_cases h2662 : 2662 ≤ k
        · have hkeq : 80 + k = 80 + 2662 + (k - 2662) := by omega
          rw [hkeq, hs18_tb (k - 2662) (Nat.zero_le _) (by omega), hX,
            encodeSig_tail_byte sig ((k - 2662) / 4) ((k - 2662) % 4) (by clear * - hk h2662; omega) (by clear * -; omega)]
          rw [show 2662 + 4 * ((k - 2662) / 4) + (k - 2662) % 4 = k by clear * - h2662; omega]
        · rw [hs18_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have h17_3 : s17.getByte (BitVec.ofNat 64 (80 + k)) = s3.getByte (BitVec.ofNat 64 (80 + k)) := by
            unfold MachineState.getByte
            have hmem317 : MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384)] s3 s17 := fun a ha => by
              rw [hmemTSI, hmemG a ha, hmem815 a ha, hmem38 a ha]
            rw [hmem317 _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_LIMBS]; omega)]
          rw [h17_3]
          by_cases h2603 : k < 2603
          · rw [hs3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h2_1 : s2.getByte (BitVec.ofNat 64 (80 + k)) = s1.getByte (BitVec.ofNat 64 (80 + k)) := by
              unfold MachineState.getByte; rw [hmemMCI]
            rw [h2_1, hbytes1 k h2603]
          · have hkeq : 80 + k = 80 + 2603 + (k - 2603) := by omega
            rw [hkeq, hs3_midb (k - 2603) (Nat.zero_le _) (by omega), show 2603 + (k - 2603) = k by omega]
    rw [hbyte_eq, BitVec.getLsbD_extractLsb']
    have hkr : 8 * k + r = bit := by clear * -; omega
    simp only [hr, decide_true, Bool.true_and, hkr]
  · -- `RegsPreserved packSig2Clob s t`
    intro reg hreg
    rw [ht, MachineState.getReg_setPC]
    by_cases h1 : reg = .x1
    · subst h1; exact hs22_1
    have hsp21 : s21.getReg .x2 = P2_SP_FRAME := hs21_2
    by_cases h2 : reg = .x2
    · subst h2; rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, BinOp.eval, hs21_2, P2_SP_FRAME, hsp]
    by_cases h8 : reg = .x8
    · subst h8; rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs21_2, hsp_pres 8 (by decide), hs1_sp8]
    by_cases h9 : reg = .x9
    · subst h9; rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs21_2, hsp_pres 16 (by decide), hs1_sp16]
    by_cases h18 : reg = .x18
    · subst h18; rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs21_2, hsp_pres 24 (by decide), hs1_sp24]
    by_cases h19 : reg = .x19
    · subst h19; rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs21_2, hsp_pres 32 (by decide), hs1_sp32]
    by_cases h20 : reg = .x20
    · subst h20; rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs21_2, hsp_pres 40 (by decide), hs1_sp40]
    by_cases h21 : reg = .x21
    · subst h21; rw [hs22, SymState.toState_getReg]; simp [p2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs21_2, hsp_pres 48 (by decide), hs1_sp48]
    have hreg' : reg ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl | exact h20 rfl | exact h21 rfl | exact hreg (by decide)
    rw [hregEp reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
      hreg1_21 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
      hreg1 reg (fun hm => hreg' (reg_mem_of_subset rfl hm))]

end ShrincsGolfCandidate.F5_2871.Machine.Pack2

#print axioms ShrincsGolfCandidate.F5_2871.Machine.Pack2.packSig2_spec
