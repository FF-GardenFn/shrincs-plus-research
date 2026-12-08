import ShrincsGolfCandidate.F5_2871.Machine.PackSigNodes

/-!
# F5_2871 `pack_sig` Phase 2 & Full Specification (`PackSigProof.lean`; gc-F5: `2,869 B`, Merkle-lo `578 B`)

Proves `SG_CODE_pack_sig[99..223]` and the full `packSig_spec` refinement theorem:
- `ps_mid_copy` (`[99..110]`): copies 169 bytes (`midLo`) from `ADDR_MIDBUF` to `LAYOUT_SIG + 2603`.
- `ps_top_init` (`[111..167]`): packs `remMid (8b) ++ salt (129b) ++ ctr0..ctr3` into `ADDR_TAIL[0..19]`
  (`TailLimbsHold t (sigTopBits sig).toNat`) and sets `s4 = ctr2 >>> 20` (quint 177).
- `ps_q10_pack` + `ps_q13_grp` (`[168..200]`): folds all 178 base-5 quints into `ADDR_TAIL` via
  `muladd_u32(5^10)` and 13 rounds of `muladd_u32(5^13)` (`TailLimbsHold t tailNat`).
- `ps_tail_store` (`[201..214]`) + epilogue (`[215..223]`): writes 80 bytes (`tail640`) to
  `LAYOUT_SIG + 2772`, restores callee-saved registers, and returns.

Exports `packSigClob` and `packSig_spec`.

Derived from submission 23aece34's file of the same name (Apache 2.0). Changed for the dense layer labels
(2,852-byte signature; sign words 554, 561, 576 to 591, 610, 612,
652, and the shim `ps_top_shim` in sign words 344 to 349): the middle region is `169` bytes (was `171`;
`1,352` of the `1,360` middle bits); `remMid` is all `8` bits of `MIDBUF` byte `169` (was `3` bits of byte `171`);
the top field is `225` bits (was `220`): salt at top bit `8`, `ctr0` at `137`, `ctr1` at `160`, `ctr2Lo` at `183`,
`ctr3` at `203`, so its last 64-bit word holds `33` bits and is stored by `ps_top_shim` as limbs 6 and 7, the tail-
zero loop starting at limb 8; the tail is written at wire byte `2772` (was `2774`). Restated: `sigTopBits`,
`topBits_limbs_eq` (the fourth word as `extractLsb' 192 64`), `topBits_limb_lo/hi` (`k < 4`), `encodeSig_mid_byte`,
`encodeSig_tail_byte`, `ps_mid_copy_loop`, `ps_tail_zero_loop` (limbs 8..19), `ps_tail_store_loop`.
`packSig_spec` keeps its statement and bounds (`st ≤ 30000`, `cyc ≤ 32000`).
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

/-! ### Top-Bits and Base-5 Tail Definitions & Arithmetic Helpers -/

def sigTopBits (s : Sig) : BitVec TOP_BITS :=
  ((((s.ht ⟨3, by decide⟩).ctr ++ (s.ht ⟨2, by decide⟩).ctr.extractLsb' 0 20) ++
    (s.ht ⟨1, by decide⟩).ctr) ++ (s.ht ⟨0, by decide⟩).ctr) ++ s.salt ++ (sigAllMid s).extractLsb' 1352 8

def sigTailNat (s : Sig) : Nat :=
  pack5Nat N_QUINTS (sigQuint s) + 5 ^ N_QUINTS * (sigTopBits s).toNat

def sigTailPrefix (s : Sig) (k : Nat) : Nat :=
  (sigTopBits s).toNat * 5 ^ (N_QUINTS - k) +
    ∑ m : Fin (N_QUINTS - k), (sigQuint s ⟨k + m.val, by omega⟩).val * 5 ^ m.val

theorem sigTailNat_lt (s : Sig) : sigTailNat s < 2 ^ 640 := by
  unfold sigTailNat
  have hq : pack5Nat N_QUINTS (sigQuint s) < 5 ^ N_QUINTS := pack5Nat_lt N_QUINTS _
  have ht : (sigTopBits s).toNat < 2 ^ TOP_BITS := (sigTopBits s).isLt
  have h1 : (sigTopBits s).toNat + 1 ≤ 2 ^ TOP_BITS := ht
  have h2 : 5 ^ N_QUINTS * ((sigTopBits s).toNat + 1) ≤ 5 ^ N_QUINTS * 2 ^ TOP_BITS := Nat.mul_le_mul_left _ h1
  have h3 : 5 ^ N_QUINTS * 2 ^ TOP_BITS < 2 ^ 640 := by decide
  rw [Nat.mul_add, Nat.mul_one] at h2; omega

theorem sigTailPrefix_zero (s : Sig) : sigTailPrefix s 0 = sigTailNat s := by
  unfold sigTailPrefix sigTailNat pack5Nat
  simp only [Nat.sub_zero, Nat.zero_add, Fin.eta]
  ring

private def sigQuintNat (s : Sig) (k : Nat) : Nat :=
  if h : k < N_QUINTS then (sigQuint s ⟨k, h⟩).val else 0

private theorem sigTailPrefix_step (s : Sig) (k len : Nat) (hkl : k + len ≤ N_QUINTS) :
    sigTailPrefix s (k + len) * 5 ^ len +
      (∑ m : Fin len, (sigQuint s ⟨k + m.val, by omega⟩).val * 5 ^ m.val) =
      sigTailPrefix s k := by
  unfold sigTailPrefix
  rw [Nat.add_mul, mul_assoc, ← pow_add, show N_QUINTS - (k + len) + len = N_QUINTS - k by omega,
    Finset.sum_mul, add_assoc]
  congr 1
  have hfn : ∀ (a n : Nat) (han : a + n ≤ N_QUINTS),
      (∑ m : Fin n, (sigQuint s ⟨a + m.val, by omega⟩).val * 5 ^ m.val) =
      ∑ x ∈ Finset.range n, sigQuintNat s (a + x) * 5 ^ x := fun a n han => by
    rw [← Fin.sum_univ_eq_sum_range (fun x => sigQuintNat s (a + x) * 5 ^ x)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sigQuintNat, show a + m.val < N_QUINTS by omega, ↓reduceDIte]
  rw [hfn k (N_QUINTS - k) (by omega), hfn k len hkl]
  have h2 : (∑ m : Fin (N_QUINTS - (k + len)), (sigQuint s ⟨k + len + m.val, by omega⟩).val * 5 ^ m.val * 5 ^ len) =
      ∑ x ∈ Finset.range (N_QUINTS - (k + len)), sigQuintNat s (k + (len + x)) * 5 ^ (len + x) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => sigQuintNat s (k + (len + x)) * 5 ^ (len + x))]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sigQuintNat, show k + len + m.val < N_QUINTS by omega, ↓reduceDIte,
      show k + (len + m.val) = k + len + m.val by omega, mul_assoc, ← pow_add, Nat.add_comm m.val len]
  rw [h2, show N_QUINTS - k = len + (N_QUINTS - (k + len)) by omega, Finset.sum_range_add, add_comm]

private theorem sigTailPrefix_169 (s : Sig) :
    (sigTopBits s).toNat * 5 ^ 9 +
      ((sigQuint s ⟨177, by decide⟩).val * 5 ^ 8 +
        ∑ m : Fin 8, (sigQuint s ⟨169 + m.val, by unfold N_QUINTS; omega⟩).val * 5 ^ m.val) =
      sigTailPrefix s 169 := by
  unfold sigTailPrefix
  change (sigTopBits s).toNat * 5 ^ 9 + _ = (sigTopBits s).toNat * 5 ^ 9 + ∑ m : Fin 9, (sigQuint s ⟨169 + m.val, by unfold N_QUINTS; omega⟩).val * 5 ^ m.val
  congr 1
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, add_comm]

private theorem encodeSig_mid_byte (s : Sig) (k : Nat) (hk : k < 169) :
    ((sigAllMid s).zeroExtend 1536).extractLsb' (8 * k) 8 =
      (encodeSig s).extractLsb' (8 * (2603 + k)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, show 8 * k + b < 1536 by omega]
  unfold encodeSig
  simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
    show ¬ (8 * (2603 + k) + b < 16200) by omega,
    show ¬ (8 * (2603 + k) + b - 16200 < 4624) by omega,
    show 8 * (2603 + k) + b - 16200 - 4624 < 1352 by omega, ↓reduceIte,
    BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  rw [show 8 * (2603 + k) + b - 16200 - 4624 = 8 * k + b by omega]
  unfold sigAllMid; rw [BitVec.getLsbD_append]

private theorem encodeSig_tail_byte (s : Sig) (i : Nat) (hi : i < 20) (b : Nat) (hb : b < 4) :
    (BitVec.ofNat 64 ((sigTailNat s / 2 ^ (32 * i)) % 2 ^ 32)).extractLsb' (8 * b) 8 =
      (encodeSig s).extractLsb' (8 * (2772 + 4 * i + b)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
    show 8 * b + bit < 64 by omega]
  unfold encodeSig
  simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16200 from rfl,
    show ¬ (8 * (2772 + 4 * i + b) + bit < 16200) by omega,
    show ¬ (8 * (2772 + 4 * i + b) + bit - 16200 < 4624) by omega,
    show ¬ (8 * (2772 + 4 * i + b) + bit - 16200 - 4624 < 1352) by omega, ↓reduceIte,
    BitVec.getLsbD_ofNat, show 8 * (2772 + 4 * i + b) + bit - 16200 - 4624 - 1352 < 640 by omega,
    decide_true, Bool.true_and]
  have hbitEq : 8 * (2772 + 4 * i + b) + bit - 16200 - 4624 - 1352 = 32 * i + (8 * b + bit) := by omega
  rw [hbitEq]
  change ((sigTailNat s / 2 ^ (32 * i)) % 2 ^ 32).testBit (8 * b + bit) = (sigTailNat s).testBit (32 * i + (8 * b + bit))
  rw [Nat.testBit_mod_two_pow, decide_eq_true (show 8 * b + bit < 32 by omega), Bool.true_and,
    Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

private theorem bv_getLsbD_ge {W : Nat} (x : BitVec W) (i : Nat) (hi : W ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))]
  rfl

private theorem topBits_limbs_eq (s : Sig) :
    let remMid : Word := (((sigAllMid s).zeroExtend 1536).extractLsb' (8 * 169) 8).zeroExtend 64
    let saltLo : Word := s.salt.extractLsb' 0 64
    let saltHi : Word := s.salt.extractLsb' 64 64
    let saltTop1 : Word := (s.salt.extractLsb' 128 1).zeroExtend 64
    let c0 : Word := (s.ht ⟨0, by decide⟩).ctr.zeroExtend 64
    let c1 : Word := (s.ht ⟨1, by decide⟩).ctr.zeroExtend 64
    let c2Lo : Word := (((s.ht ⟨2, by decide⟩).ctr.zeroExtend 64) <<< 44) >>> 44
    let c3 : Word := (s.ht ⟨3, by decide⟩).ctr.zeroExtend 64
    let T0 : Word := (saltLo <<< 8) ||| remMid
    let T1 : Word := (saltLo >>> 56) ||| (saltHi <<< 8)
    let T2 : Word := ((((saltHi >>> 56) ||| (saltTop1 <<< 8)) ||| (c0 <<< 9)) ||| (c1 <<< 32)) ||| (c2Lo <<< 55)
    let T3 : Word := (c2Lo >>> 9) ||| (c3 <<< 11)
    T0 = (sigTopBits s).extractLsb' 0 64 ∧
    T1 = (sigTopBits s).extractLsb' 64 64 ∧
    T2 = (sigTopBits s).extractLsb' 128 64 ∧
    T3 = (sigTopBits s).extractLsb' 192 64 := by
  dsimp only
  have hc2lo : ∀ b : Nat, ((((s.ht ⟨2, by decide⟩).ctr.zeroExtend 64) <<< 44) >>> 44).getLsbD b =
      if b < 20 then (s.ht ⟨2, by decide⟩).ctr.getLsbD b else false := fun b => by
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h20 : b < 20
    · simp only [h20, ↓reduceIte, show 44 + b < 64 by omega, decide_true, show ¬ (44 + b < 44) by omega,
        decide_false, Bool.not_false, Bool.true_and, show 44 + b - 44 = b by omega, show b < 64 by omega]
    · simp only [h20, ↓reduceIte, show ¬ (44 + b < 64) by omega, decide_false, Bool.false_and]
  have hrem : ∀ b < 64, ((((sigAllMid s).zeroExtend 1536).extractLsb' (8 * 169) 8).zeroExtend 64).getLsbD b =
      if b < 8 then (sigAllMid s).getLsbD (1352 + b) else false := fun b hb => by
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
    by_cases h8 : b < 8
    · simp only [h8, ↓reduceIte, decide_true, Bool.true_and,
        show 8 * 169 + b < 1536 by omega, show 8 * 169 + b = 1352 + b by omega]
    · simp only [h8, ↓reduceIte, decide_false, Bool.false_and]
  have htop_get : ∀ k, (sigTopBits s).getLsbD k =
      if k < 8 then (sigAllMid s).getLsbD (1352 + k)
      else if k < 137 then s.salt.getLsbD (k - 8)
      else if k < 160 then (s.ht ⟨0, by decide⟩).ctr.getLsbD (k - 137)
      else if k < 183 then (s.ht ⟨1, by decide⟩).ctr.getLsbD (k - 160)
      else if k < 203 then (s.ht ⟨2, by decide⟩).ctr.getLsbD (k - 183)
      else (s.ht ⟨3, by decide⟩).ctr.getLsbD (k - 203) := fun k => by
    change (((((s.ht ⟨3, by decide⟩).ctr ++ (s.ht ⟨2, by decide⟩).ctr.extractLsb' 0 20) ++
      (s.ht ⟨1, by decide⟩).ctr) ++ (s.ht ⟨0, by decide⟩).ctr) ++ s.salt ++
      (sigAllMid s).extractLsb' 1352 8).getLsbD k = _
    have hc0_w : htCtrBits ⟨0, by decide⟩ = 23 := rfl
    have hc1_w : htCtrBits ⟨1, by decide⟩ = 23 := rfl
    have hc3_w : htCtrBits ⟨3, by decide⟩ = 22 := rfl
    rw [BitVec.getLsbD_append]
    by_cases h8 : k < 8
    · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
    · simp only [h8, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      by_cases h137 : k < 137
      · simp only [h137, show k - 8 < 129 by omega, ↓reduceIte]
      · simp only [h137, show ¬ (k - 8 < 129) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]
        by_cases h160 : k < 160
        · have hlt : k - 8 - 129 < htCtrBits ⟨0, by decide⟩ := by rw [hc0_w]; omega
          rw [if_pos hlt, if_pos h160]; exact congrArg _ (by omega)
        · have hnlt : ¬ (k - 8 - 129 < htCtrBits ⟨0, by decide⟩) := by rw [hc0_w]; omega
          rw [if_neg hnlt, if_neg h160, BitVec.getLsbD_append]
          by_cases h183 : k < 183
          · have hlt : k - 8 - 129 - htCtrBits ⟨0, by decide⟩ < htCtrBits ⟨1, by decide⟩ := by rw [hc0_w, hc1_w]; omega
            rw [if_pos hlt, if_pos h183]; exact congrArg _ (by rw [hc0_w]; omega)
          · have hnlt : ¬ (k - 8 - 129 - htCtrBits ⟨0, by decide⟩ < htCtrBits ⟨1, by decide⟩) := by rw [hc0_w, hc1_w]; omega
            rw [if_neg hnlt, if_neg h183, BitVec.getLsbD_append]
            by_cases h203 : k < 203
            · have hlt : k - 8 - 129 - htCtrBits ⟨0, by decide⟩ - htCtrBits ⟨1, by decide⟩ < 20 := by rw [hc0_w, hc1_w]; omega
              rw [if_pos hlt, if_pos h203, BitVec.getLsbD_extractLsb']
              simp only [hlt, decide_true, Bool.true_and, Nat.zero_add]; exact congrArg _ (by rw [hc0_w, hc1_w]; omega)
            · have hnlt : ¬ (k - 8 - 129 - htCtrBits ⟨0, by decide⟩ - htCtrBits ⟨1, by decide⟩ < 20) := by rw [hc0_w, hc1_w]; omega
              rw [if_neg hnlt, if_neg h203]; exact congrArg _ (by rw [hc0_w, hc1_w]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      hrem b hb, htop_get, Nat.zero_add]
    by_cases h8 : b < 8
    · simp only [h8, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, ↓reduceIte]
    · simp only [h8, decide_false, Bool.not_false, Bool.true_and, Bool.or_false, ↓reduceIte,
        show b - 8 < 64 by omega, show b < 137 by omega, decide_true, Nat.zero_add]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      hb, decide_true, Bool.true_and, htop_get, Nat.zero_add]
    by_cases h8 : b < 8
    · simp only [h8, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, ↓reduceIte,
        show 56 + b < 64 by omega, show ¬ (64 + b < 8) by omega, show 64 + b < 137 by omega,
        show 64 + b - 8 = 56 + b by omega, decide_false, Bool.true_and]
    · simp only [h8, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte,
        show ¬ (56 + b < 64) by omega, Bool.false_and, Bool.false_or, show b - 8 < 64 by omega,
        show ¬ (64 + b < 8) by omega, show 64 + b < 137 by omega, decide_true,
        show 64 + (b - 8) = 64 + b - 8 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, htop_get, hc2lo]
    by_cases h8 : b < 8
    · simp only [h8, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, ↓reduceIte,
        show 56 + b < 64 by omega, show ¬ (128 + b < 8) by omega, show 128 + b < 137 by omega,
        show 64 + (56 + b) = 128 + b - 8 by omega, show b < 9 by omega, show b < 32 by omega, show b < 55 by omega,
        decide_false, Bool.true_and]
    · by_cases h9 : b < 9
      · simp only [h8, h9, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
          Bool.false_or, Bool.or_false, ↓reduceIte, show ¬ (56 + b < 64) by omega, show b - 8 < 64 by omega,
          show b - 8 < 1 by omega, show ¬ (128 + b < 8) by omega, show 128 + b < 137 by omega,
          show 128 + (b - 8) = 128 + b - 8 by omega, show b < 32 by omega, show b < 55 by omega]
      · by_cases h32 : b < 32
        · simp only [h8, h9, h32, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.true_and,
            Bool.false_or, Bool.or_false, ↓reduceIte, show ¬ (56 + b < 64) by omega, show ¬ (b - 8 < 1) by omega,
            show b - 9 < 64 by omega, show b < 55 by omega, show ¬ (128 + b < 8) by omega,
            show ¬ (128 + b < 137) by omega, show 128 + b < 160 by omega,
            show 128 + b - 137 = b - 9 by omega]
        · by_cases h55 : b < 55
          · simp only [h8, h9, h32, h55, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and,
              Bool.true_and, Bool.false_or, Bool.or_false, ↓reduceIte, show ¬ (56 + b < 64) by omega,
              show ¬ (b - 8 < 1) by omega, show b - 32 < 64 by omega, show ¬ (128 + b < 8) by omega,
              show ¬ (128 + b < 137) by omega, show ¬ (128 + b < 160) by omega,
              show 128 + b < 183 by omega, show 128 + b - 160 = b - 32 by omega,
              bv_getLsbD_ge (s.ht ⟨0, by decide⟩).ctr (b - 9) (by change 23 ≤ b - 9; omega), Bool.and_false]
          · simp only [h8, h9, h32, h55, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and,
              Bool.true_and, Bool.false_or, Bool.or_false, ↓reduceIte, show ¬ (56 + b < 64) by omega,
              show ¬ (b - 8 < 1) by omega, show ¬ (128 + b < 8) by omega, show ¬ (128 + b < 137) by omega,
              show ¬ (128 + b < 160) by omega, show ¬ (128 + b < 183) by omega, show 128 + b < 203 by omega,
              show 128 + b - 183 = b - 55 by omega, show b - 55 < 20 by omega,
              bv_getLsbD_ge (s.ht ⟨0, by decide⟩).ctr (b - 9) (by change 23 ≤ b - 9; omega),
              bv_getLsbD_ge (s.ht ⟨1, by decide⟩).ctr (b - 32) (by change 23 ≤ b - 32; omega), Bool.and_false]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb']
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, htop_get, hc2lo]
    by_cases h11 : b < 11
    · simp only [h11, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.or_false, ↓reduceIte, show ¬ (192 + b < 8) by omega,
        show ¬ (192 + b < 137) by omega, show ¬ (192 + b < 160) by omega, show ¬ (192 + b < 183) by omega,
        show 192 + b < 203 by omega, show 192 + b - 183 = 9 + b by omega, show 9 + b < 20 by omega]
    · simp only [h11, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.false_or, ↓reduceIte, show ¬ (9 + b < 20) by omega, show b - 11 < 64 by omega,
        show ¬ (192 + b < 8) by omega, show ¬ (192 + b < 137) by omega, show ¬ (192 + b < 160) by omega,
        show ¬ (192 + b < 183) by omega, show ¬ (192 + b < 203) by omega, show 192 + b - 203 = b - 11 by omega]

private theorem topBits_limb_lo (x : BitVec TOP_BITS) (k : Nat) (_hk : k < 4) :
    ((x.extractLsb' (64 * k) 64) <<< 32) >>> 32 =
      BitVec.ofNat 64 ((x.toNat / 2 ^ (32 * (2 * k))) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ 32 (by decide), show 64 - 32 = 32 from rfl,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide)),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  congr 3; omega

private theorem topBits_limb_hi (x : BitVec TOP_BITS) (k : Nat) (_hk : k < 4) :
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

private theorem topBits_limb_6 (x : BitVec TOP_BITS) :
    (x.extractLsb' 192 32).zeroExtend 64 =
      BitVec.ofNat 64 ((x.toNat / 2 ^ (32 * 6)) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

/-! ### Symbolic Blocks for `SG_CODE_pack_sig[99..223]` -/

private def psBlkMCopyInit : List (BitVec 32) := (SG_CODE_pack_sig.drop 99).take 6
private def psBlkMCp1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 105).take 1
private def psBlkMCp2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 107).take 1
private def psBlkMCp3 : List (BitVec 32) := (SG_CODE_pack_sig.drop 109).take 2
private def psBlkTopLoad : List (BitVec 32) := (SG_CODE_pack_sig.drop 112).take 14
private def psBlkTopCalc : List (BitVec 32) := (SG_CODE_pack_sig.drop 126).take 17
private def psBlkTopStoreA : List (BitVec 32) := (SG_CODE_pack_sig.drop 143).take 18
private def psBlkTopStoreC : List (BitVec 32) := (SG_CODE_pack_sig.drop 161).take 4
private def psBlkTZ : List (BitVec 32) := (SG_CODE_pack_sig.drop 165).take 3
private def psBlkQ10Init : List (BitVec 32) := (SG_CODE_pack_sig.drop 168).take 6
private def psBlkQPack : List (BitVec 32) := (SG_CODE_pack_sig.drop 174).take 5
private def psBlkQ10Call : List (BitVec 32) := (SG_CODE_pack_sig.drop 179).take 2
private def psBlkQ13Outer : List (BitVec 32) := (SG_CODE_pack_sig.drop 182).take 1
private def psBlkQ13Setup : List (BitVec 32) := (SG_CODE_pack_sig.drop 183).take 8
private def psBlkQ13Call : List (BitVec 32) := (SG_CODE_pack_sig.drop 196).take 2
private def psBlkQ13Step : List (BitVec 32) := (SG_CODE_pack_sig.drop 199).take 2
private def psBlkTSInit : List (BitVec 32) := (SG_CODE_pack_sig.drop 201).take 6
private def psBlkTS1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 207).take 3
private def psBlkTS2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 211).take 4
private def psBlkEp : List (BitVec 32) := (SG_CODE_pack_sig.drop 215).take 8

shrincs_block psSymMCopyInit := symRun {} psBlkMCopyInit 0x1000#64 8
shrincs_block psSymMCp1 := symRun {} psBlkMCp1 0x1000#64 3
shrincs_block psSymMCp2 := symRun {} psBlkMCp2 0x1000#64 3
shrincs_block psSymMCp3 := symRun {} psBlkMCp3 0x1000#64 5
shrincs_block psSymTopLoad := symRun {} psBlkTopLoad 0x1000#64 18
shrincs_block psSymTopCalc := symRun {} psBlkTopCalc 0x1000#64 20
shrincs_block psSymTopStoreA := symRun {} psBlkTopStoreA 0x1000#64 22
shrincs_block psSymTopShim := symRun {} SG_CODE_ps_top_shim 0x1000#64 10
shrincs_block psSymTopStoreC := symRun {} psBlkTopStoreC 0x1000#64 8
shrincs_block psSymTZ := symRun {} psBlkTZ 0x1000#64 6
shrincs_block psSymQ10Init := symRun {} psBlkQ10Init 0x1000#64 8
shrincs_block psSymQPack := symRun {} psBlkQPack 0x1000#64 8
shrincs_block psSymQ10Call := symRun {} psBlkQ10Call 0x1000#64 5
shrincs_block psSymQ13Outer := symRun {} psBlkQ13Outer 0x1000#64 3
shrincs_block psSymQ13Setup := symRun {} psBlkQ13Setup 0x1000#64 12
shrincs_block psSymQ13Call := symRun {} psBlkQ13Call 0x1000#64 5
shrincs_block psSymQ13Step := symRun {} psBlkQ13Step 0x1000#64 5
shrincs_block psSymTSInit := symRun {} psBlkTSInit 0x1000#64 8
shrincs_block psSymTS1 := symRun {} psBlkTS1 0x1000#64 6
shrincs_block psSymTS2 := symRun {} psBlkTS2 0x1000#64 6
shrincs_block psSymEp := symRun {} psBlkEp 0x1000#64 12

private theorem psIndepMCopyInit : allPcIndep psBlkMCopyInit = true := by decide
private theorem psIndepMCp1 : allPcIndep psBlkMCp1 = true := by decide
private theorem psIndepMCp2 : allPcIndep psBlkMCp2 = true := by decide
private theorem psIndepMCp3 : allPcIndep psBlkMCp3 = true := by decide
private theorem psIndepTopLoad : allPcIndep psBlkTopLoad = true := by decide
private theorem psIndepTopCalc : allPcIndep psBlkTopCalc = true := by decide
private theorem psIndepTopStoreA : allPcIndep psBlkTopStoreA = true := by decide
private theorem psIndepTopShim : allPcIndep SG_CODE_ps_top_shim = true := by decide
private theorem psIndepTopStoreC : allPcIndep psBlkTopStoreC = true := by decide
private theorem psIndepTZ : allPcIndep psBlkTZ = true := by decide
private theorem psIndepQ10Init : allPcIndep psBlkQ10Init = true := by decide
private theorem psIndepQPack : allPcIndep psBlkQPack = true := by decide
private theorem psIndepQ10Call : allPcIndep psBlkQ10Call = true := by decide
private theorem psIndepQ13Outer : allPcIndep psBlkQ13Outer = true := by decide
private theorem psIndepQ13Setup : allPcIndep psBlkQ13Setup = true := by decide
private theorem psIndepQ13Call : allPcIndep psBlkQ13Call = true := by decide
private theorem psIndepQ13Step : allPcIndep psBlkQ13Step = true := by decide
private theorem psIndepTSInit : allPcIndep psBlkTSInit = true := by decide
private theorem psIndepTS1 : allPcIndep psBlkTS1 = true := by decide
private theorem psIndepTS2 : allPcIndep psBlkTS2 = true := by decide
private theorem psIndepEp : allPcIndep psBlkEp = true := by decide

private theorem psMemNilMCopyInit : psSymMCopyInit.res.st.mem = [] := rfl
private theorem psMemNilMCp1 : psSymMCp1.res.st.mem = [] := rfl
private theorem psMemNilMCp2 : psSymMCp2.res.st.mem = [] := rfl
private theorem psMemNilMCp3 : psSymMCp3.res.st.mem = [] := rfl
private theorem psMemNilTopLoad : psSymTopLoad.res.st.mem = [] := rfl
private theorem psMemNilTopCalc : psSymTopCalc.res.st.mem = [] := rfl
private theorem psMemNilTopStoreC : psSymTopStoreC.res.st.mem = [] := rfl
private theorem psMemNilQ10Init : psSymQ10Init.res.st.mem = [] := rfl
private theorem psMemNilQPack : psSymQPack.res.st.mem = [] := rfl
private theorem psMemNilQ10Call : psSymQ10Call.res.st.mem = [] := rfl
private theorem psMemNilQ13Outer : psSymQ13Outer.res.st.mem = [] := rfl
private theorem psMemNilQ13Setup : psSymQ13Setup.res.st.mem = [] := rfl
private theorem psMemNilQ13Call : psSymQ13Call.res.st.mem = [] := rfl
private theorem psMemNilQ13Step : psSymQ13Step.res.st.mem = [] := rfl
private theorem psMemNilTSInit : psSymTSInit.res.st.mem = [] := rfl
private theorem psMemNilTS1 : psSymTS1.res.st.mem = [] := rfl
private theorem psMemNilTS2 : psSymTS2.res.st.mem = [] := rfl
private theorem psMemNilEp : psSymEp.res.st.mem = [] := rfl

private theorem getReg_setByte_eq (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

private theorem getByte_setPC_eq (s : MachineState) (p a : Word) :
    (s.setPC p).getByte a = s.getByte a := rfl

private theorem getByte_of_getMem {s t : MachineState} (h : ∀ a, s.getMem a = t.getMem a) (a : Word) :
    s.getByte a = t.getByte a := by unfold MachineState.getByte; rw [h]

/-! ### `ps_mid_copy` (`[105..110]`) -/

private theorem ps_mid_copy_loop (sig : Sig) :
    ∀ (rem i : Nat) (_hi : i + rem = 169) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 105) →
      MidBufHolds s ((sigAllMid sig).zeroExtend 1536) →
      s.getReg .x5 = ADDR_MIDBUF →
      s.getReg .x6 = BitVec.ofNat 64 (80 + 2603) →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = BitVec.ofNat 64 169 →
      ∃ t,
        Steps signImage s (6 * rem) (6 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 111) ∧
        (∀ k, i ≤ k → k < 169 → t.getByte (BitVec.ofNat 64 (80 + 2603 + k)) = (encodeSig sig).extractLsb' (8 * (2603 + k)) 8) ∧
        (∀ a : Word, (a.toNat < 2683 + i ∨ 2852 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(80, 2952)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hmid h5 h6 h7 h28
    have hi_lt : i < 169 := by omega
    have hst1 := symRun_reloc psSymMCp1 psIndepMCp1 (psSub 105 1 psBlkMCp1 rfl (by decide)) s hpc
      (by simp [Result.obligs, psSymMCp1.res, Oblig.all])
    set s1 := psSymMCp1.res.st.toState s (psSymMCp1.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 105)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 106) := by rw [hs1, SymState.toState_pc]; simp only [psSymMCp1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilMCp1 s _
    have hs1_29 : s1.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs1, SymState.toState_getReg]; simp [psSymMCp1.res, RegFile.get, E.eval, BinOp.eval, h5, h7]
    have hfL : fetch signImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 106 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hvL : accessValid (s1.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstL := Steps.of_lbu hfL hvL
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 107) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    have hst2 := symRun_reloc psSymMCp2 psIndepMCp2 (psSub 107 1 psBlkMCp2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, psSymMCp2.res, Oblig.all])
    set s3 := psSymMCp2.res.st.toState s2 (psSymMCp2.res.pc.eval s2 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 107)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 108) := by rw [hs3, SymState.toState_pc]; simp only [psSymMCp2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemNilMCp2 s2 _
    have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (80 + 2603) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x6 (by decide), h6]
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (80 + 2603 + i) := by
      rw [hs3, SymState.toState_getReg]; simp only [psSymMCp2.res, RegFile.get, E.eval, BinOp.eval, hs2_6, hs2_7]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hs3_30 : s3.getReg .x30 = (((sigAllMid sig).zeroExtend 1536).extractLsb' (8 * i) 8).zeroExtend 64 := by
      rw [hreg2 .x30 (by decide), hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      have hb : s1.getByte (s1.getReg .x29 + signExtend12 0#12) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hmem1, hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      rw [hb, hmid i (by omega)]
    have hfS : fetch signImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 108 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hvS : accessValid (s3.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
    have hstS := Steps.of_sb hfS hvS
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) (BitVec.truncate 8 (s3.getReg .x30))).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 109) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    have hst3 := symRun_reloc psSymMCp3 psIndepMCp3 (psSub 109 2 psBlkMCp3 rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, psSymMCp3.res, Oblig.all])
    set s5 := psSymMCp3.res.st.toState s4 (psSymMCp3.res.pc.eval s4 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 109)) - 0x1000#64)) with hs5
    have hreg3 : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmem3 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemNilMCp3 s4 _
    have hreg05 : RegsPreserved [.x7, .x29, .x30] s s5 := fun r hr => by
      have hr30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, MachineState.getReg_setPC,
        getReg_setByte_eq, hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr30.symm, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte_eq, hreg2 .x7 (by decide), hs2_7]
    have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 169 := by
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
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 169) = decide (i + 1 < 169) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst05 : Steps signImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hst3)
        (by simp [psSymMCp1.res, psSymMCp2.res, psSymMCp3.res]) (by simp [psSymMCp1.res, psSymMCp2.res, psSymMCp3.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 111) := by
        rw [hs5, SymState.toState_pc]; simp only [psSymMCp3.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 169) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro k hk1 hk2; have hkeq : k = i := by omega
        subst hkeq; exact hs5_b
      · intro a ha; apply hs5_bne; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    | succ m' =>
      have hs5_pc : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 105) := by
        rw [hs5, SymState.toState_pc]; simp only [psSymMCp3.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 169 by omega, decide_true, ↓reduceIte]; decide
      have hmid5 : MidBufHolds s5 ((sigAllMid sig).zeroExtend 1536) := fun k hk => by
        rw [hs5_bne _ (fun heq => by have := congrArg BitVec.toNat heq; simp [ADDR_MIDBUF, BitVec.toNat_add] at this; omega)]
        exact hmid k hk
      obtain ⟨t, hstT, htpc, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s5 hs5_pc hmid5
          (by rw [hreg05 .x5 (by decide), h5]) (by rw [hreg05 .x6 (by decide), h6])
          (by rw [hs5, SymState.toState_getReg]; simp only [psSymMCp3.res, RegFile.get, E.eval, BinOp.eval, hs4_7, bv_ofNat_add])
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

/-! ### `ps_tail_zero` (`[165..167]`, limbs 8..19) -/

private theorem ps_tail_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 12) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 165) →
      s.getReg .x6 = ADDR_TAIL + BitVec.ofNat 64 (8 * (8 + i)) →
      s.getReg .x7 = ADDR_TAIL + 160#64 →
      ∃ t,
        Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 168) ∧
        (∀ k : Nat, 8 + i ≤ k → k < 20 → t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x6] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * (8 + i), ADDR_TAIL.toNat + 160)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h6 h7
    have hi_lt : i < 12 := by omega
    have hobl : psSymTZ.res.obligs s := by
      simp only [Result.obligs, psSymTZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc psSymTZ psIndepTZ (psSub 165 3 psBlkTZ rfl (by decide)) s hpc hobl
    set s1 := psSymTZ.res.st.toState s (psSymTZ.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 165)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x6] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(ADDR_TAIL.toNat + 8 * (8 + i), ADDR_TAIL.toNat + 8 * (8 + i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * (8 + i), ADDR_TAIL.toNat + 8 * (8 + i + 1)) (by simp)
      simp only [psSymTZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h6, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_z : s1.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * (8 + i))) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp only [psSymTZ.res, memEval, Addr.eval, E.eval, h6, BitVec.add_zero, ↓reduceIte]
    have hnext : ADDR_TAIL + BitVec.ofNat 64 (8 * (8 + i)) + 8#64 = ADDR_TAIL + BitVec.ofNat 64 (8 * (8 + (i + 1))) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_TAIL, BitVec.toNat_add]; omega
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * (8 + i)) + 8#64).ult (ADDR_TAIL + 160#64) = decide (i + 1 < 12) := by
      rw [hnext, bv_ult_eq]; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 12 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 168) := by
        rw [hs1, SymState.toState_pc]; simp only [psSymTZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show ¬ (i + 1 < 12) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s1, Steps.of_eq hst (by simp [psSymTZ.res]) (by simp [psSymTZ.res]), hs1_pc, ?_, hreg1, ?_⟩
      · intro k hk1 hk2; have hkEq : k = 8 + i := by omega
        subst hkEq; exact hs1_z
      · exact hmem1.mono (fun a ha rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_TAIL.toNat + 8 * (8 + i), ADDR_TAIL.toNat + 160) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 165) := by
        rw [hs1, SymState.toState_pc]; simp only [psSymTZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show i + 1 < 12 by omega, decide_true, ↓reduceIte]; decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [psSymTZ.res, RegFile.get, E.eval, BinOp.eval, h6, hnext])
          (by rw [hreg1 .x7 (by decide), h7])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [psSymTZ.res]; omega) (by simp [psSymTZ.res]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : 8 + (i + 1) ≤ k
        · exact htz k hgt hk2
        · have hkEq : k = 8 + i := by omega
          subst hkEq
          rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          exact hs1_z
      · refine (hmem1.mono ?_).trans (hmemT.mono ?_) <;>
          (intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; have h0 := ha (ADDR_TAIL.toNat + 8 * (8 + i), ADDR_TAIL.toNat + 160) (by simp); omega)

/-! ### Shared Base-5 Quint Packing Loop (`ps_q10_pack` & `ps_q13_pack`) -/

private theorem ps_qpack_loop {base : Word} (hcode : CodeAt signImage base psBlkQPack)
    (sig : Sig) (loIdx : Nat) :
    ∀ (cnt : Nat) (_hpos : 0 < cnt) (hhi : loIdx + cnt ≤ N_NODES) (acc : Nat)
      (hacc : acc * 5 ^ cnt + 5 ^ cnt < 2 ^ 64) (s : MachineState),
      s.pc = base →
      SigInMem s sig →
      s.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + cnt - 1)) →
      s.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * loIdx) →
      s.getReg .x7 = 5#64 →
      s.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ t,
        Steps signImage s (5 * cnt) (8 * cnt) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 5) ∧
        t.getReg .x11 = BitVec.ofNat 64 (acc * 5 ^ cnt + ∑ m : Fin cnt, (sigQuint sig ⟨loIdx + m.val, by unfold N_NODES N_QUINTS at *; omega⟩).val * 5 ^ m.val) ∧
        RegsPreserved [.x5, .x11, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro cnt
  induction cnt with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hhi acc hacc s hpc hsig h5 h6 h7 h11
    have hidx_lt : loIdx + m < N_NODES := by omega
    have hidx178 : loIdx + m < 177 := hidx_lt
    have hq_mem : s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 16#64) =
        BitVec.ofNat 64 (sigQuint sig ⟨loIdx + m, by unfold N_NODES N_QUINTS at *; omega⟩).val := by
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m) + 16) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
      rw [ha]; unfold sigQuint
      by_cases hc : loIdx + m < N_CHAIN
      · rw [dif_pos hc]; exact (hsig.1 ⟨loIdx + m, hc⟩).2.2
      · rw [dif_neg hc, dif_pos hidx_lt]
        have hm := (hsig.2.1 ⟨loIdx + m - N_CHAIN, by unfold N_NODES N_CHAIN N_MERKLE at *; omega⟩).2.2
        unfold quint64 at hm
        have hadd : N_CHAIN + (loIdx + m - N_CHAIN) = loIdx + m := by omega
        simpa [hadd] using hm
    have hobl : psSymQPack.res.obligs s := by
      simp only [Result.obligs, psSymQPack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, show loIdx + (m + 1) - 1 = loIdx + m by omega]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc psSymQPack psIndepQPack hcode s hpc hobl
    set s1 := psSymQPack.res.st.toState s (psSymQPack.res.pc.eval s + (base - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x11, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilQPack s _
    set qv := (sigQuint sig ⟨loIdx + m, by unfold N_NODES N_QUINTS at *; omega⟩).val
    have hqv_lt : qv < 5 := (sigQuint sig _).isLt
    have hacc1_lt : (acc * 5 + qv) * 5 ^ m + 5 ^ m < 2 ^ 64 := by
      have h1 : (acc * 5 + qv) * 5 ^ m + 5 ^ m ≤ (acc * 5 + 5) * 5 ^ m := by
        have : acc * 5 + qv + 1 ≤ acc * 5 + 5 := by omega
        have := Nat.mul_le_mul_right (5 ^ m) this
        linarith
      have h2 : (acc * 5 + 5) * 5 ^ m = acc * 5 ^ (m + 1) + 5 ^ (m + 1) := by rw [pow_succ']; ring
      omega
    have h5m_pos : 0 < 5 ^ m := by positivity
    have hacc_lt : acc < 2 ^ 64 := by
      have : acc ≤ acc * 5 ^ (m + 1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have ha5_lt : acc * 5 + qv < 2 ^ 64 := by
      have : acc * 5 + qv ≤ (acc * 5 + qv) * 5 ^ m := Nat.le_mul_of_pos_right _ h5m_pos
      omega
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (acc * 5 + qv) := by
      rw [hs1, SymState.toState_getReg]
      simp only [psSymQPack.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h5, h7, h11,
        show loIdx + (m + 1) - 1 = loIdx + m by omega, hq_mem]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have h5lt : (5 : Nat) < 2 ^ 64 := by norm_num
      have hacc5_lt : acc * 5 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt h5lt, Nat.mod_eq_of_lt (by omega : qv < 2 ^ 64),
        Nat.mod_eq_of_lt hacc5_lt, Nat.mod_eq_of_lt ha5_lt]
    have hnext_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 0xffffffffffffffe0#64).toNat =
        ADDR_NARR.toNat + 32 * (loIdx + m) - 32 := by
      have hsub : ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 0xffffffffffffffe0#64 =
          ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) - 32#64 := by
        rw [show (0xffffffffffffffe0#64 : Word) = -32#64 from rfl, BitVec.sub_eq_add_neg]
      rw [hsub]
      have h1 : ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) = BitVec.ofNat 64 (ADDR_NARR.toNat + 32 * (loIdx + m)) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]
      rw [h1, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
        bv_ofNat_sub (by simp [ADDR_NARR]; omega) (by simp [ADDR_NARR]; omega),
        bv_ofNat_toNat_of_lt (by simp [ADDR_NARR]; omega)]
    have hcmp : (!((ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 0xffffffffffffffe0#64).ult
        (ADDR_NARR + BitVec.ofNat 64 (32 * loIdx)))) = decide (0 < m) := by
      rw [bv_uge_eq, hnext_toNat]
      have hlo : (ADDR_NARR + BitVec.ofNat 64 (32 * loIdx)).toNat = ADDR_NARR.toNat + 32 * loIdx := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hlo]; by_cases hm0 : 0 < m <;> (simp [hm0]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs1, SymState.toState_pc]; simp only [psSymQPack.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, show loIdx + (0 + 1) - 1 = loIdx + 0 by omega, hcmp, show ¬ (0 < 0) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq base _ _ rfl
      refine ⟨s1, Steps.of_eq hst (by simp [psSymQPack.res]) (by simp [psSymQPack.res]), hs1_pc, ?_, hreg1, hmem1⟩
      rw [hs1_11]; apply congrArg (BitVec.ofNat 64); simp [qv]
    | succ m' =>
      have hs1_pc : s1.pc = base := by
        rw [hs1, SymState.toState_pc]; simp only [psSymQPack.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, show loIdx + (m' + 1 + 1) - 1 = loIdx + (m' + 1) by omega, hcmp,
          show 0 < m' + 1 by omega, decide_true, ↓reduceIte]
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hs1_5 : s1.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + (m' + 1) - 1)) := by
        rw [hs1, SymState.toState_getReg]; simp only [psSymQPack.res, RegFile.get, E.eval, BinOp.eval,
          h5, show loIdx + (m' + 1 + 1) - 1 = loIdx + (m' + 1) by omega]
        apply BitVec.eq_of_toNat_eq; rw [hnext_toNat]; simp [ADDR_NARR, BitVec.toNat_add]; omega
      have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => hmem1 a) (fun _ h => by cases h)
      obtain ⟨t, hstT, htpc, ht11, hregT, hmemT⟩ :=
        ih (by omega) (by omega) (acc * 5 + qv) hacc1_lt s1 hs1_pc hsig1 hs1_5
          (by rw [hreg1 .x6 (by decide), h6]) (by rw [hreg1 .x7 (by decide), h7]) hs1_11
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [psSymQPack.res]; omega) (by simp [psSymQPack.res]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem1 a)⟩
      rw [ht11]; apply congrArg (BitVec.ofNat 64)
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, qv]
      rw [show 5 ^ (m' + 1 + 1) = 5 * 5 ^ (m' + 1) by rw [pow_succ']]
      ring

/-! ### `ps_q13_grp` (`[183..200]`) -/

private theorem bv_succ_add_neg1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from (bv_ofNat_add n 1).symm,
    BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

private theorem bv_ofNat_not_slt_zero (n : Nat) (hn : n < 2 ^ 63) :
    (!((BitVec.ofNat 64 n).slt 0#64)) = true := by
  have hslt : (BitVec.ofNat 64 n).slt 0#64 = false := by
    rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond,
      bv_ofNat_toNat_of_lt (by omega), if_pos (by omega), show (0#64 : Word).toInt = 0 from rfl]
    omega
  rw [hslt]; rfl

private theorem ps_q13_grp_loop (sig : Sig) :
    ∀ (rem : Nat) (_hpos : 0 < rem) (_hle : rem ≤ 13) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 183) →
      SigInMem s sig →
      TailLimbsHold s (sigTailPrefix sig (13 * rem)) →
      s.getReg .x8 = BitVec.ofNat 64 (rem - 1) →
      ∃ t,
        Steps signImage s (264 * rem) (366 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 201) ∧
        TailLimbsHold t (sigTailNat sig) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160)] s t := by
  intro rem
  induction rem with
  | zero => intro h0; omega
  | succ g ih =>
    intro _ hle s hpc hsig htail h8
    have hg12 : g ≤ 12 := by omega
    -- `[183..190]` setup
    have hstS := symRun_reloc psSymQ13Setup psIndepQ13Setup (psSub 183 8 psBlkQ13Setup rfl (by decide)) s hpc
      (by simp [Result.obligs, psSymQ13Setup.res, Oblig.all])
    set s1 := psSymQ13Setup.res.st.toState s (psSymQ13Setup.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 183)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 191) := by rw [hs1, SymState.toState_pc]; simp only [psSymQ13Setup.res, E.eval]; decide
    have hregS : RegsPreserved [.x5, .x6, .x7, .x11, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmemS : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilQ13Setup s _
    have h13g_eq : (BitVec.ofNat 64 g * 13#64) <<< 5 = BitVec.ofNat 64 (32 * (13 * g)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hs1_6 : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (13 * g)) := by
      rw [hs1, SymState.toState_getReg]
      simp only [psSymQ13Setup.res, RegFile.get, E.eval, BinOp.eval, h8, show g + 1 - 1 = g by omega,
        show (5#64 : Word).toNat % 64 = 5 from rfl, h13g_eq]
      rw [BitVec.add_comm]
    have hs1_5 : s1.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (13 * g + 13 - 1)) := by
      rw [hs1, SymState.toState_getReg]
      simp only [psSymQ13Setup.res, RegFile.get, E.eval, BinOp.eval, h8, show g + 1 - 1 = g by omega,
        show (5#64 : Word).toNat % 64 = 5 from rfl, h13g_eq]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- `[191..195]` `ps_q13_pack`
    have h5_13 : (5 ^ 13 : Nat) = 1220703125 := by norm_num
    have hcodeP : CodeAt signImage (SG_PS_BASE + BitVec.ofNat 64 (4 * 191)) psBlkQPack :=
      psSub 191 5 psBlkQPack rfl (by decide)
    have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => hmemS a) (fun _ h => by cases h)
    obtain ⟨s2, hstP, hs2_pc, hs2_11, hregP, hmemP⟩ :=
      ps_qpack_loop hcodeP sig (13 * g) 13 (by decide) (by unfold N_NODES; omega) 0 (by rw [h5_13]; norm_num) s1 hs1_pc hsig1 hs1_5 hs1_6
        (by rw [hs1, SymState.toState_getReg]; simp [psSymQ13Setup.res, RegFile.get, E.eval])
        (by rw [hs1, SymState.toState_getReg]; simp [psSymQ13Setup.res, RegFile.get, E.eval])
    have hs2_pc' : s2.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 196) := by
      rw [hs2_pc, BitVec.add_assoc]; decide
    -- `[196..197]` + JAL `muladd_u32(5^13)`
    have hstC := symRun_reloc psSymQ13Call psIndepQ13Call (psSub 196 2 psBlkQ13Call rfl (by decide)) s2 hs2_pc'
      (by simp [Result.obligs, psSymQ13Call.res, Oblig.all])
    set s3 := psSymQ13Call.res.st.toState s2 (psSymQ13Call.res.pc.eval s2 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 196)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 198) := by rw [hs3, SymState.toState_pc]; simp only [psSymQ13Call.res, E.eval]; decide
    have hregC : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemC : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemNilQ13Call s2 _
    have hfj : fetch signImage s3 = some (.base (.JAL .x1 (-968#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 198 0xc39ff0ef#32 rfl s3 hs3_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-968#21)) with hs4
    set grpSum : Nat := ∑ m : Fin 13, (sigQuint sig ⟨13 * g + m.val, by unfold N_QUINTS; omega⟩).val * 5 ^ m.val
    have hgrp_lt : grpSum < 5 ^ 13 := pack5Nat_lt 13 (fun m => sigQuint sig ⟨13 * g + m.val, by unfold N_QUINTS; omega⟩)
    have htail4 : TailLimbsHold s4 (sigTailPrefix sig (13 * (g + 1))) := fun k => by
      rw [hs4, jal_getMem, hmemC, hmemP, hmemS]; exact htail k
    obtain ⟨s5, hstMA, hs5_pc, hs5_tail, hregMA, hmemMA⟩ :=
      muladdU32_spec codeAt_SG_muladd_u32 s4 (by change s3.pc + _ = _; rw [hs3_pc]; decide)
        (sigTailPrefix sig (13 * (g + 1))) (5 ^ 13) grpSum (by rw [h5_13]; norm_num) (by rw [h5_13]; norm_num) hgrp_lt
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg, h5_13]; simp [psSymQ13Call.res, RegFile.get, E.eval])
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hregC .x11 (by decide), hs2_11]; simp [grpSum])
        htail4
    have hs5_pc' : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 199) := by rw [hs5_pc, hs4, jal_getReg_x1, hs3_pc]; decide
    have hs5_tail' : TailLimbsHold s5 (sigTailPrefix sig (13 * g)) := by
      have heq := sigTailPrefix_step sig (13 * g) 13 (by unfold N_QUINTS; omega)
      have h13eq : 13 * (g + 1) = 13 * g + 13 := by omega
      rw [h13eq] at hs5_tail
      rw [← heq]
      exact hs5_tail
    -- `[199..200]` decrement `s0` + `bge s0, zero`
    have hstD := symRun_reloc psSymQ13Step psIndepQ13Step (psSub 199 2 psBlkQ13Step rfl (by decide)) s5 hs5_pc'
      (by simp [Result.obligs, psSymQ13Step.res, Oblig.all])
    set s6 := psSymQ13Step.res.st.toState s5 (psSymQ13Step.res.pc.eval s5 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 199)) - 0x1000#64)) with hs6
    have hregD : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemD : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil psMemNilQ13Step s5 _
    have hreg05 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s s5 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregMA r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, jal_getReg_ne _ _ _ hr1,
        hregC r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregP r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregS r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hreg06 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29, .x30] s s6 :=
      hreg05.trans hregD (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem06 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160)] s s6 := fun a ha => by
      rw [hmemD, hmemMA a ha, hs4, jal_getMem, hmemC, hmemP, hmemS]
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 g := by rw [hreg05 .x8 (by decide), h8]; simp
    have hst06 : Steps signImage s 264 366 s6 :=
      Steps.of_eq (((((hstS.trans hstP).trans hstC).trans hstJ).trans hstMA).trans hstD)
        (by simp [psSymQ13Setup.res, psSymQ13Call.res, psSymQ13Step.res])
        (by simp [psSymQ13Setup.res, psSymQ13Call.res, psSymQ13Step.res])
    have hs6_tail : TailLimbsHold s6 (sigTailPrefix sig (13 * g)) := fun k => by rw [hmemD]; exact hs5_tail' k
    cases g with
    | zero =>
      have hs6_pc : s6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 201) := by
        rw [hs6, SymState.toState_pc]; simp only [psSymQ13Step.res, E.eval, BinOp.eval, CmpOp.eval, hs5_8]; decide
      refine ⟨s6, Steps.of_eq hst06 (by omega) (by omega), hs6_pc, by rw [Nat.mul_zero, sigTailPrefix_zero] at hs6_tail; exact hs6_tail, hreg06, hmem06⟩
    | succ g' =>
      have hge : (!((BitVec.ofNat 64 (g' + 1) + 0xffffffffffffffff#64).slt 0#64)) = true := by
        rw [bv_succ_add_neg1]
        exact bv_ofNat_not_slt_zero g' (Nat.lt_trans (by omega : g' < 13) (by decide))
      have hs6_pc : s6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 183) := by
        rw [hs6, SymState.toState_pc]; simp only [psSymQ13Step.res, E.eval, BinOp.eval, CmpOp.eval, hs5_8, hge, ↓reduceIte]; decide
      have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 g' := by
        rw [hs6, SymState.toState_getReg]; simp only [psSymQ13Step.res, RegFile.get, E.eval, BinOp.eval, hs5_8]
        exact bv_succ_add_neg1 g'
      have hsig6 : SigInMem s6 sig := SigInMem.of_memEqOutside hsig hmem06 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
      obtain ⟨t, hstT, htpc, httail, hregT, hmemT⟩ :=
        ih (by omega) (by omega) s6 hs6_pc hsig6 hs6_tail (by rw [show g' + 1 - 1 = g' by omega]; exact hs6_8)
      refine ⟨t, Steps.of_eq (hst06.trans hstT) (by omega) (by omega), htpc, httail,
        hreg06.trans hregT (fun _ h => h) (fun _ h => h), hmem06.trans hmemT⟩

/-! ### `ps_tail_store` (`[207..214]`) -/

private theorem ps_tail_store_loop (sig : Sig) :
    ∀ (rem i : Nat) (_hi : i + rem = 20) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 207) →
      TailLimbsHold s (sigTailNat sig) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2772 + 4 * i) →
      s.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 20#64 →
      ∃ t,
        Steps signImage s (30 * rem) (30 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 215) ∧
        (∀ k, 4 * i ≤ k → k < 80 → t.getByte (BitVec.ofNat 64 (80 + 2772 + k)) = (encodeSig sig).extractLsb' (8 * (2772 + k)) 8) ∧
        (∀ a : Word, (a.toNat < 2852 + 4 * i ∨ 2932 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x18] s t ∧
        MemEqOutside [(80, 2952)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc htail h8 h9 h18 h19
    have hi_lt : i < 20 := by omega
    have hobl1 : psSymTS1.res.obligs s := by
      simp only [Result.obligs, psSymTS1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst1 := symRun_reloc psSymTS1 psIndepTS1 (psSub 207 3 psBlkTS1 rfl (by decide)) s hpc hobl1
    set s1 := psSymTS1.res.st.toState s (psSymTS1.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 207)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 210) := by rw [hs1, SymState.toState_pc]; simp only [psSymTS1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilTS1 s _
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-868#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 210 0xc9dff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-868#21)) with hs2
    obtain ⟨s3, hstS, hs3_pc, hs3_b, hs3_bout, hs3_mout, hregS⟩ :=
      storeLeBytes_spec codeAt_SG_store_le_bytes s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide)
        (BitVec.ofNat 64 (80 + 2772 + 4 * i)) (BitVec.ofNat 64 ((sigTailNat sig / 2 ^ (32 * i)) % 2 ^ 32))
        4 (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymTS1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymTS1.res, RegFile.get, E.eval, Addr.eval, h9, htail ⟨i, hi_lt⟩])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymTS1.res, RegFile.get, E.eval])
    have hs3_pc' : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 211) := by rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; decide
    have hst2 := symRun_reloc psSymTS2 psIndepTS2 (psSub 211 4 psBlkTS2 rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, psSymTS2.res, Oblig.all])
    set s4 := psSymTS2.res.st.toState s3 (psSymTS2.res.pc.eval s3 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 211)) - 0x1000#64)) with hs4
    have hreg2 : RegsPreserved [.x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil psMemNilTS2 s3 _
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
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 20#64 = decide (i + 1 < 20) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]
    have hst04 : Steps signImage s 30 30 s4 :=
      Steps.of_eq (((hst1.trans hstJ).trans hstS).trans hst2)
        (by simp [psSymTS1.res, psSymTS2.res]) (by simp [psSymTS1.res, psSymTS2.res])
    have hs4_b : ∀ b < 4, s4.getByte (BitVec.ofNat 64 (80 + 2772 + (4 * i + b))) = (encodeSig sig).extractLsb' (8 * (2772 + (4 * i + b))) 8 := fun b hb => by
      have h1 : s4.getByte (BitVec.ofNat 64 (80 + 2772 + (4 * i + b))) = s3.getByte (BitVec.ofNat 64 (80 + 2772 + (4 * i + b))) := by
        unfold MachineState.getByte; rw [hmem2]
      have haddr : BitVec.ofNat 64 (80 + 2772 + (4 * i + b)) = BitVec.ofNat 64 (80 + 2772 + 4 * i) + BitVec.ofNat 64 b := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [h1, haddr, hs3_b b hb, encodeSig_tail_byte sig i hi_lt b hb, show 2772 + 4 * i + b = 2772 + (4 * i + b) by omega]
    have hs4_bout : ∀ a : Word, (a.toNat < 2852 + 4 * i ∨ 2852 + 4 * (i + 1) ≤ a.toNat) → s4.getByte a = s.getByte a := fun a ha => by
      have h1 : s4.getByte a = s3.getByte a := by unfold MachineState.getByte; rw [hmem2]
      rw [h1, hs3_bout a (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      unfold MachineState.getByte; rw [hs2, jal_getMem, hmem1]
    cases m with
    | zero =>
      have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 215) := by
        rw [hs4, SymState.toState_pc]; simp only [psSymTS2.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg03 .x18 (by decide), hreg03 .x19 (by decide), h18, h19, hcmp,
          show ¬ (i + 1 < 20) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s4, Steps.of_eq hst04 (by omega) (by omega), hs4_pc, ?_, ?_, hreg04, hmem04⟩
      · intro k hk1 hk2; set b := k - 4 * i
        have hb : b < 4 := by omega
        have hkeq : 4 * i + b = k := by omega
        rw [← hkeq]; exact hs4_b b hb
      · intro a ha; exact hs4_bout a (by omega)
    | succ m' =>
      have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 207) := by
        rw [hs4, SymState.toState_pc]; simp only [psSymTS2.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg03 .x18 (by decide), hreg03 .x19 (by decide), h18, h19, hcmp,
          show i + 1 < 20 by omega, decide_true, ↓reduceIte]; decide
      have htail4 : TailLimbsHold s4 (sigTailNat sig) := fun k => by
        rw [hmem04 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
        exact htail k
      obtain ⟨t, hstT, htpc, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc htail4
          (by rw [hs4, SymState.toState_getReg]; simp only [psSymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x8 (by decide), h8]
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
          (by rw [hs4, SymState.toState_getReg]; simp only [psSymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x9 (by decide), h9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_TAIL, BitVec.toNat_add]; omega)
          (by rw [hs4, SymState.toState_getReg]; simp only [psSymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x18 (by decide), h18, bv_ofNat_add])
          (by rw [hreg04 .x19 (by decide), h19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ?_, ?_,
        hreg04.trans hregT (fun _ h => h) (fun _ h => h), hmem04.trans hmemT⟩
      · intro k hk1 hk2
        by_cases hgt : 4 * (i + 1) ≤ k
        · exact htb k hgt hk2
        · set b := k - 4 * i
          have hb : b < 4 := by omega
          have hkeq : 4 * i + b = k := by omega
          rw [htbout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), ← hkeq]
          exact hs4_b b hb
      · intro a ha; rw [htbout a (by omega)]; exact hs4_bout a (by omega)

/-! ### Full `pack_sig` Specification (`packSig_spec`) -/

def packSigClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

/-- Full RV64IM refinement of `pack_sig` (`SG_CODE_pack_sig` at `0x1708#64`, `sp = DATA_BASE`). -/
theorem packSig_spec (sig : Sig) (s : MachineState) (hpc : s.pc = SG_PS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (hsig : SigInMem s sig) (hctr : CtrInBounds sig) :
    ∃ st cyc t,
      st ≤ 30000 ∧ cyc ≤ 32000 ∧
      Steps signImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 SIG_BYTES = encodeSig sig ∧
      RegsPreserved packSigClob s t ∧
      MemEqOutside [(80, 2952),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192),
                    (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160),
                    (PS_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  -- Phase 1 `[0..98]`
  obtain ⟨st1, s1, hst1_le, hst1, hs1_pc, hs1_2, hs1_sp0, hs1_sp8, hs1_sp16, hs1_sp24, hs1_sp32, hs1_sp40, hs1_sp48,
    hsig1, hmid1, hbytes1, hreg1, hmem1⟩ := ps_phase1_nodes sig s hpc hsp hsig
  -- `ps_mid_copy` `[99..110]`
  have hstMCI := symRun_reloc psSymMCopyInit psIndepMCopyInit (psSub 99 6 psBlkMCopyInit rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, psSymMCopyInit.res, Oblig.all])
  set s2 := psSymMCopyInit.res.st.toState s1 (psSymMCopyInit.res.pc.eval s1 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 105) := by rw [hs2, SymState.toState_pc]; simp only [psSymMCopyInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemMCI : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil psMemNilMCopyInit s1 _
  obtain ⟨s3, hstMC, hs3_pc, hs3_midb, hs3_bout, hregMC, hmemMC⟩ :=
    ps_mid_copy_loop sig 169 0 (by decide) (by decide) s2 hs2_pc
      (fun k hk => by unfold MachineState.getByte; rw [hmemMCI]; exact hmid1 k hk)
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval, ADDR_MIDBUF])
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval])
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval])
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval])
  have hs3_5 : s3.getReg .x5 = ADDR_MIDBUF := by
    rw [hregMC .x5 (by decide), hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval, ADDR_MIDBUF]
  have hmid3 : MidBufHolds s3 ((sigAllMid sig).zeroExtend 1536) := fun k hk => by
    rw [hs3_bout _ (by right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
    unfold MachineState.getByte; rw [hmemMCI]; exact hmid1 k hk
  have hsig3 : SigInMem s3 sig :=
    SigInMem.of_memEqOutside
      (SigInMem.of_memEqOutside (ranges := []) hsig1 (fun a _ => hmemMCI a) (fun _ h => by cases h)) hmemMC
      (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  -- `[111]` `LBU x5, 169(x5)` (remMid)
  have hfRem : fetch signImage s3 = some (.base (.LBU .x5 .x5 169#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig 111 0x0a92c283#32 rfl s3 hs3_pc]; rfl
  have hvRem : accessValid (s3.getReg .x5 + signExtend12 169#12) 1 = true := by
    rw [hs3_5, show signExtend12 169#12 = 169#64 from rfl]; decide
  have hstRem := Steps.of_lbu hfRem hvRem
  set s4 := (s3.setReg .x5 ((s3.getByte (s3.getReg .x5 + signExtend12 169#12)).zeroExtend 64)).setPC (s3.pc + 4#64) with hs4
  have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 112) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
  have hs4_5 : s4.getReg .x5 = (((sigAllMid sig).zeroExtend 1536).extractLsb' (8 * 169) 8).zeroExtend 64 := by
    rw [hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3_5,
      show signExtend12 169#12 = BitVec.ofNat 64 169 from rfl, hmid3 169 (by decide)]
  -- `[112..125]` `psBlkTopLoad` + `[126..142]` `psBlkTopCalc` + `[143..164]` the top store (with `ps_top_shim`)
  have hoblTL : psSymTopLoad.res.obligs s4 := by
    simp only [Result.obligs, psSymTopLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hstTL := symRun_reloc psSymTopLoad psIndepTopLoad (psSub 112 14 psBlkTopLoad rfl (by decide)) s4 hs4_pc hoblTL
  set s5 := psSymTopLoad.res.st.toState s4 (psSymTopLoad.res.pc.eval s4 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 112)) - 0x1000#64)) with hs5
  have hs5_pc : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 126) := by rw [hs5, SymState.toState_pc]; simp only [psSymTopLoad.res, E.eval]; decide
  have hregTL : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x20, .x28, .x29] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmemTL : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemNilTopLoad s4 _
  have hsig4 : SigInMem s4 sig := SigInMem.of_memEqOutside (ranges := []) hsig3 (fun a _ => by rw [hs4, MachineState.getMem_setPC, MachineState.getMem_setReg]) (fun _ h => by cases h)
  have hs5_5 : s5.getReg .x5 = (((sigAllMid sig).zeroExtend 1536).extractLsb' (8 * 169) 8).zeroExtend 64 := by
    rw [hregTL .x5 (by decide), hs4_5]
  have hs5_7 : s5.getReg .x7 = sig.salt.extractLsb' 0 64 := by
    rw [hs5, SymState.toState_getReg]; simp [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (0x10a0#64 : Word) = ADDR_SALT from rfl, hsig4.2.2.1, saltLo]
  have hs5_28 : s5.getReg .x28 = sig.salt.extractLsb' 64 64 := by
    rw [hs5, SymState.toState_getReg]
    simp only [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4264#64 : Word) = ADDR_SALT + 8#64 from rfl, hsig4.2.2.2.1]; rfl
  have hs5_29 : s5.getReg .x29 = (sig.salt.extractLsb' 128 1).zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]
    simp only [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4272#64 : Word) = ADDR_SALT + 16#64 from rfl, hsig4.2.2.2.2.1]
    apply BitVec.eq_of_toNat_eq; unfold saltTop1
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide)), Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide))]
  have hs5_10 : s5.getReg .x10 = (sig.ht ⟨0, by decide⟩).ctr.zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]
    simp only [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4288#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 0) from rfl, hsig4.2.2.2.2.2 ⟨0, by decide⟩]
  have hs5_11 : s5.getReg .x11 = (sig.ht ⟨1, by decide⟩).ctr.zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]
    simp only [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4296#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 1) from rfl, hsig4.2.2.2.2.2 ⟨1, by decide⟩]
  have hs5_12 : s5.getReg .x12 = (((sig.ht ⟨2, by decide⟩).ctr.zeroExtend 64) <<< 44) >>> 44 := by
    rw [hs5, SymState.toState_getReg]
    simp only [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (44#64 : Word).toNat % 64 = 44 from rfl]
    rw [show (4304#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 2) from rfl, hsig4.2.2.2.2.2 ⟨2, by decide⟩]
  have hs5_13 : s5.getReg .x13 = (sig.ht ⟨3, by decide⟩).ctr.zeroExtend 64 := by
    rw [hs5, SymState.toState_getReg]
    simp only [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [show (4312#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 3) from rfl, hsig4.2.2.2.2.2 ⟨3, by decide⟩]
  have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 (sigQuint sig ⟨177, by decide⟩).val := by
    rw [hs5, SymState.toState_getReg]
    simp only [psSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (20#64 : Word).toNat % 64 = 20 from rfl]
    rw [show (4304#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * 2) from rfl, hsig4.2.2.2.2.2 ⟨2, by decide⟩]
    apply BitVec.eq_of_toNat_eq
    have hq178 : (sigQuint sig ⟨177, by decide⟩).val = ((sig.ht ⟨2, by decide⟩).ctr.toNat / 2 ^ 20) % 5 := rfl
    rw [hq178, BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans (sig.ht ⟨2, by decide⟩).ctr.isLt (by decide)), Nat.shiftRight_eq_div_pow]
    have hdiv5 : (sig.ht ⟨2, by decide⟩).ctr.toNat / 2 ^ 20 < 5 := Nat.div_lt_of_lt_mul (by unfold CtrInBounds at hctr; omega)
    rw [Nat.mod_eq_of_lt hdiv5, bv_ofNat_toNat_of_lt (by omega)]
  have hstTC := symRun_reloc psSymTopCalc psIndepTopCalc (psSub 126 17 psBlkTopCalc rfl (by decide)) s5 hs5_pc
    (by simp [Result.obligs, psSymTopCalc.res, Oblig.all])
  set s6 := psSymTopCalc.res.st.toState s5 (psSymTopCalc.res.pc.eval s5 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 126)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 143) := by rw [hs6, SymState.toState_pc]; simp only [psSymTopCalc.res, E.eval]; decide
  have hregTC : RegsPreserved [.x14, .x15, .x16, .x30, .x31] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmemTC : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil psMemNilTopCalc s5 _
  obtain ⟨hT0, hT1, hT2, hT3⟩ := topBits_limbs_eq sig
  have hs6_30 : s6.getReg .x30 = (sigTopBits sig).extractLsb' 0 64 := by
    rw [hs6, SymState.toState_getReg]
    simp only [psSymTopCalc.res, RegFile.get, E.eval, BinOp.eval, hs5_5, hs5_7, show (8#64 : Word).toNat % 64 = 8 from rfl]; exact hT0
  have hs6_31 : s6.getReg .x31 = (sigTopBits sig).extractLsb' 64 64 := by
    rw [hs6, SymState.toState_getReg]
    simp only [psSymTopCalc.res, RegFile.get, E.eval, BinOp.eval, hs5_7, hs5_28,
      show (56#64 : Word).toNat % 64 = 56 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl]; exact hT1
  have hs6_14 : s6.getReg .x14 = (sigTopBits sig).extractLsb' 128 64 := by
    rw [hs6, SymState.toState_getReg]
    simp only [psSymTopCalc.res, RegFile.get, E.eval, BinOp.eval, hs5_28, hs5_29, hs5_10, hs5_11, hs5_12,
      show (56#64 : Word).toNat % 64 = 56 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (9#64 : Word).toNat % 64 = 9 from rfl, show (32#64 : Word).toNat % 64 = 32 from rfl,
      show (55#64 : Word).toNat % 64 = 55 from rfl]; exact hT2
  have hs6_15 : s6.getReg .x15 = (sigTopBits sig).extractLsb' 192 64 := by
    rw [hs6, SymState.toState_getReg]
    simp only [psSymTopCalc.res, RegFile.get, E.eval, BinOp.eval, hs5_12, hs5_13,
      show (9#64 : Word).toNat % 64 = 9 from rfl, show (11#64 : Word).toNat % 64 = 11 from rfl]; exact hT3
  -- `[143..160]`: limbs 0..5, then `jal zero, ps_top_shim` (sign word 610); the shim (sign words 344..349) stores
  -- limbs 6 and 7 (the top's last word has 33 bits) and returns to `[161..164]`, which set the tail-zero bounds
  have hoblTS : psSymTopStoreA.res.obligs s6 := by
    simp only [Result.obligs, psSymTopStoreA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hstTSa := symRun_reloc psSymTopStoreA psIndepTopStoreA (psSub 143 18 psBlkTopStoreA rfl (by decide)) s6 hs6_pc hoblTS
  set s7a := psSymTopStoreA.res.st.toState s6 (psSymTopStoreA.res.pc.eval s6 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 143)) - 0x1000#64)) with hs7a
  have hs7a_pc : s7a.pc = 0x1560#64 := by rw [hs7a, SymState.toState_pc]; simp only [psSymTopStoreA.res, E.eval]; decide
  have hregTSa : RegsPreserved [.x5, .x6] s6 s7a := SymState.regsPreserved (by decide) s6 _
  have hmemTSa : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 48)] s6 s7a := by
    rw [hs7a]; apply SymState.memEqOutside s6 _
    intro kv hkv a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 48) (by simp)
    simp only [psSymTopStoreA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_ofNat] at h0 this; omega)
  have hs7a_5 : s7a.getReg .x5 = ADDR_TAIL := by
    rw [hs7a, SymState.toState_getReg]; simp [psSymTopStoreA.res, RegFile.get, E.eval, ADDR_TAIL]
  have hs7a_15 : s7a.getReg .x15 = (sigTopBits sig).extractLsb' 192 64 := by
    rw [hregTSa .x15 (by decide), hs6_15]
  have hoblTSh : psSymTopShim.res.obligs s7a := by
    simp only [Result.obligs, psSymTopShim.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs7a_5]
    try decide
  have hstTSh := symRun_reloc psSymTopShim psIndepTopShim codeAt_SG_ps_top_shim s7a hs7a_pc hoblTSh
  set s7s := psSymTopShim.res.st.toState s7a (psSymTopShim.res.pc.eval s7a + (0x1560#64 - 0x1000#64)) with hs7s
  have hs7s_pc : s7s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 161) := by
    rw [hs7s, SymState.toState_pc]; simp only [psSymTopShim.res, E.eval]; decide
  have hregTSh : RegsPreserved [.x6] s7a s7s := SymState.regsPreserved (by decide) s7a _
  have hmemTSh : MemEqOutside [(ADDR_TAIL.toNat + 48, ADDR_TAIL.toNat + 64)] s7a s7s := by
    rw [hs7s]; apply SymState.memEqOutside s7a _
    intro kv hkv a ha
    have h0 := ha (ADDR_TAIL.toNat + 48, ADDR_TAIL.toNat + 64) (by simp)
    simp only [psSymTopShim.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs7a_5] at heq; have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
  have hstTSc := symRun_reloc psSymTopStoreC psIndepTopStoreC (psSub 161 4 psBlkTopStoreC rfl (by decide)) s7s hs7s_pc
    (by simp [Result.obligs, psSymTopStoreC.res, Oblig.all])
  set s7 := psSymTopStoreC.res.st.toState s7s (psSymTopStoreC.res.pc.eval s7s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 161)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 165) := by rw [hs7, SymState.toState_pc]; simp only [psSymTopStoreC.res, E.eval]; decide
  have hregTSc : RegsPreserved [.x6, .x7] s7s s7 := SymState.regsPreserved (by decide) s7s _
  have hmemTSc : ∀ a, s7.getMem a = s7s.getMem a := SymState.memEq_of_nil psMemNilTopStoreC s7s _
  have hregTS : RegsPreserved [.x5, .x6, .x7] s6 s7 := fun r hr => by
    rw [hregTSc r (fun hm => hr (reg_mem_of_subset rfl hm)), hregTSh r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTSa r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmemTS : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 64)] s6 s7 := fun a ha => by
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 64) (by simp)
    rw [hmemTSc, hmemTSh a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemTSa a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]
  have hstTS := (hstTSa.trans hstTSh).trans hstTSc
  -- `ps_tail_zero` `[165..167]` (limbs 8..19)
  obtain ⟨s8, hstTZ, hs8_pc, hs8_tz, hregTZ, hmemTZ⟩ :=
    ps_tail_zero_loop 12 0 (by decide) (by decide) s7 hs7_pc
      (by rw [hs7, SymState.toState_getReg]; simp [psSymTopStoreC.res, RegFile.get, E.eval, ADDR_TAIL])
      (by rw [hs7, SymState.toState_getReg]; simp [psSymTopStoreC.res, RegFile.get, E.eval, ADDR_TAIL])
  have htail8 : TailLimbsHold s8 (sigTopBits sig).toNat := fun k => by
    have hk := k.isLt
    by_cases h8 : k.val < 8
    · rw [hmemTZ _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega),
        hmemTSc]
      by_cases h6 : k.val < 6
      · rw [hmemTSh _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
        have h6cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
        rcases h6cases with h | h | h | h | h | h <;>
          (rw [h, hs7a, SymState.toState_getMem];
           simp only [psSymTopStoreA.res, memEval, Addr.eval, E.eval, BinOp.eval, hs6_30, hs6_31, hs6_14,
             ADDR_TAIL, BitVec.add_zero, show (32#64 : Word).toNat % 64 = 32 from rfl])
        · exact topBits_limb_lo (sigTopBits sig) 0 (by decide)
        · exact topBits_limb_hi (sigTopBits sig) 0 (by decide)
        · exact topBits_limb_lo (sigTopBits sig) 1 (by decide)
        · exact topBits_limb_hi (sigTopBits sig) 1 (by decide)
        · exact topBits_limb_lo (sigTopBits sig) 2 (by decide)
        · exact topBits_limb_hi (sigTopBits sig) 2 (by decide)
      · have h67 : k.val = 6 ∨ k.val = 7 := by omega
        rcases h67 with h | h <;>
          (rw [h, hs7s, SymState.toState_getMem];
           simp only [psSymTopShim.res, memEval, Addr.eval, E.eval, BinOp.eval, hs7a_5, hs7a_15,
             ADDR_TAIL, BitVec.add_zero, show (32#64 : Word).toNat % 64 = 32 from rfl])
        · exact topBits_limb_lo (sigTopBits sig) 3 (by decide)
        · exact topBits_limb_hi (sigTopBits sig) 3 (by decide)
    · rw [hs8_tz k.val (by omega) hk]
      have hdiv0 : (sigTopBits sig).toNat / 2 ^ (32 * k.val) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le (sigTopBits sig).isLt (Nat.pow_le_pow_right (by decide) (by unfold TOP_BITS; omega)))
      rw [hdiv0]; rfl
  have hmem38 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160)] s3 s8 := fun a ha => by
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
    rw [hmemTZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemTS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemTC, hmemTL, hs4, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsig8 : SigInMem s8 sig := SigInMem.of_memEqOutside hsig3 hmem38 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs8_20 : s8.getReg .x20 = BitVec.ofNat 64 (sigQuint sig ⟨177, by decide⟩).val := by
    rw [hregTZ .x20 (by decide), hregTS .x20 (by decide), hregTC .x20 (by decide), hs5_20]
  -- `[168..181]` `ps_q10_pack` + `muladd_u32(5^10)`
  have hstQ10I := symRun_reloc psSymQ10Init psIndepQ10Init (psSub 168 6 psBlkQ10Init rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, psSymQ10Init.res, Oblig.all])
  set s9 := psSymQ10Init.res.st.toState s8 (psSymQ10Init.res.pc.eval s8 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 168)) - 0x1000#64)) with hs9
  have hs9_pc : s9.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 174) := by rw [hs9, SymState.toState_pc]; simp only [psSymQ10Init.res, E.eval]; decide
  have hregQ10I : RegsPreserved [.x5, .x6, .x7, .x11] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemQ10I : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemNilQ10Init s8 _
  have hsig9 : SigInMem s9 sig := SigInMem.of_memEqOutside (ranges := []) hsig8 (fun a _ => hmemQ10I a) (fun _ h => by cases h)
  obtain ⟨s10, hstQ10P, hs10_pc, hs10_11, hregQ10P, hmemQ10P⟩ :=
    ps_qpack_loop (psSub 174 5 psBlkQPack rfl (by decide)) sig 169 8 (by decide) (by decide)
      (sigQuint sig ⟨177, by decide⟩).val
      (by have := (sigQuint sig ⟨177, by decide⟩).isLt; omega)
      s9 hs9_pc hsig9
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ10Init.res, RegFile.get, E.eval, ADDR_NARR])
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ10Init.res, RegFile.get, E.eval, ADDR_NARR])
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ10Init.res, RegFile.get, E.eval])
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ10Init.res, RegFile.get, E.eval, hs8_20])
  have hs10_pc' : s10.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 179) := by rw [hs10_pc, BitVec.add_assoc]; decide
  have hstQ10C := symRun_reloc psSymQ10Call psIndepQ10Call (psSub 179 2 psBlkQ10Call rfl (by decide)) s10 hs10_pc'
    (by simp [Result.obligs, psSymQ10Call.res, Oblig.all])
  set s11 := psSymQ10Call.res.st.toState s10 (psSymQ10Call.res.pc.eval s10 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 179)) - 0x1000#64)) with hs11
  have hs11_pc : s11.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 181) := by rw [hs11, SymState.toState_pc]; simp only [psSymQ10Call.res, E.eval]; decide
  have hregQ10C : RegsPreserved [.x10] s10 s11 := SymState.regsPreserved (by decide) s10 _
  have hmemQ10C : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil psMemNilQ10Call s10 _
  have hfj10 : fetch signImage s11 = some (.base (.JAL .x1 (-900#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig 181 0xc7dff0ef#32 rfl s11 hs11_pc]; rfl
  have hstJ10 := Steps.of_jal_ra hfj10
  set s12 := (s11.setReg .x1 (s11.pc + 4#64)).setPC (s11.pc + signExtend21 (-900#21)) with hs12
  set q10Sum : Nat := (sigQuint sig ⟨177, by decide⟩).val * 5 ^ 8 +
    ∑ m : Fin 8, (sigQuint sig ⟨169 + m.val, by unfold N_QUINTS; omega⟩).val * 5 ^ m.val
  have hq10_lt : q10Sum < 5 ^ 9 := by
    have h1 := pack5Nat_lt 8 (fun m => sigQuint sig ⟨169 + m.val, by unfold N_QUINTS; omega⟩)
    have h2 := (sigQuint sig ⟨177, by decide⟩).isLt
    unfold pack5Nat at h1; dsimp only at h1; dsimp only [q10Sum]
    have h3 : ((sigQuint sig ⟨177, by decide⟩).val + 1) * 5 ^ 8 ≤ 5 * 5 ^ 8 := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3; rw [pow_succ']; omega
  have h5_10 : (5 ^ 9 : Nat) = 1953125 := by norm_num
  obtain ⟨s13, hstMA10, hs13_pc, hs13_tail, hregMA10, hmemMA10⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 s12 (by change s11.pc + _ = _; rw [hs11_pc]; decide)
      (sigTopBits sig).toNat (5 ^ 9) q10Sum (by rw [h5_10]; norm_num) (by rw [h5_10]; norm_num) hq10_lt
      (by rw [hs12, jal_getReg_ne _ _ _ (by decide), hs11, SymState.toState_getReg, h5_10]; simp [psSymQ10Call.res, RegFile.get, E.eval])
      (by rw [hs12, jal_getReg_ne _ _ _ (by decide), hregQ10C .x11 (by decide), hs10_11])
      (fun k => by rw [hs12, jal_getMem, hmemQ10C, hmemQ10P, hmemQ10I]; exact htail8 k)
  have hs13_pc' : s13.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 182) := by rw [hs13_pc, hs12, jal_getReg_x1, hs11_pc]; decide
  -- `[182]` + `[183..200]` `ps_q13_grp_loop`
  have hstQ13O := symRun_reloc psSymQ13Outer psIndepQ13Outer (psSub 182 1 psBlkQ13Outer rfl (by decide)) s13 hs13_pc'
    (by simp [Result.obligs, psSymQ13Outer.res, Oblig.all])
  set s14 := psSymQ13Outer.res.st.toState s13 (psSymQ13Outer.res.pc.eval s13 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 182)) - 0x1000#64)) with hs14
  have hs14_pc : s14.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 183) := by rw [hs14, SymState.toState_pc]; simp only [psSymQ13Outer.res, E.eval]; decide
  have hregQ13O : RegsPreserved [.x8] s13 s14 := SymState.regsPreserved (by decide) s13 _
  have hmemQ13O : ∀ a, s14.getMem a = s13.getMem a := SymState.memEq_of_nil psMemNilQ13Outer s13 _
  have hmem814 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160)] s8 s14 := fun a ha => by
    rw [hmemQ13O, hmemMA10 a ha, hs12, jal_getMem, hmemQ10C, hmemQ10P, hmemQ10I]
  have hsig14 : SigInMem s14 sig := SigInMem.of_memEqOutside hsig8 hmem814 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have htail14 : TailLimbsHold s14 (sigTailPrefix sig (13 * 13)) := fun k => by
    rw [hmemQ13O, show 13 * 13 = 169 by decide, ← sigTailPrefix_169 sig]; exact hs13_tail k
  obtain ⟨s15, hstQ13, hs15_pc, hs15_tail, hregQ13, hmemQ13⟩ :=
    ps_q13_grp_loop sig 13 (by decide) (by decide) s14 hs14_pc hsig14 htail14
      (by rw [hs14, SymState.toState_getReg]; simp [psSymQ13Outer.res, RegFile.get, E.eval])
  -- `[201..214]` `ps_tail_store`
  have hstTSI := symRun_reloc psSymTSInit psIndepTSInit (psSub 201 6 psBlkTSInit rfl (by decide)) s15 hs15_pc
    (by simp [Result.obligs, psSymTSInit.res, Oblig.all])
  set s16 := psSymTSInit.res.st.toState s15 (psSymTSInit.res.pc.eval s15 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 201)) - 0x1000#64)) with hs16
  have hs16_pc : s16.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 207) := by rw [hs16, SymState.toState_pc]; simp only [psSymTSInit.res, E.eval]; decide
  have hregTSI : RegsPreserved [.x8, .x9, .x18, .x19] s15 s16 := SymState.regsPreserved (by decide) s15 _
  have hmemTSI : ∀ a, s16.getMem a = s15.getMem a := SymState.memEq_of_nil psMemNilTSInit s15 _
  obtain ⟨s17, hstTSt, hs17_pc, hs17_tb, hs17_bout, hregTSt, hmemTSt⟩ :=
    ps_tail_store_loop sig 20 0 (by decide) (by decide) s16 hs16_pc
      (fun k => by rw [hmemTSI]; exact hs15_tail k)
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval])
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval, ADDR_TAIL])
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval])
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval])
  -- Epilogue `[215..223]`
  have hreg1_17 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x20, .x28, .x29, .x30, .x31] s1 s17 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have hr5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    rw [hregTSt r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTSI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ13 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ13O r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMA10 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs12, jal_getReg_ne _ _ _ hr1,
      hregQ10C r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ10P r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ10I r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr5.symm,
      hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hs17_2 : s17.getReg .x2 = PS_SP_FRAME := by rw [hreg1_17 .x2 (by decide), hs1_2]
  have hoblEp : psSymEp.res.obligs s17 := by
    simp only [Result.obligs, psSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs17_2, BitVec.add_zero]; decide
  have hstEp := symRun_reloc psSymEp psIndepEp (psSub 215 8 psBlkEp rfl (by decide)) s17 hs17_pc hoblEp
  set s18 := psSymEp.res.st.toState s17 (psSymEp.res.pc.eval s17 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 215)) - 0x1000#64)) with hs18
  have hs18_pc : s18.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 223) := by rw [hs18, SymState.toState_pc]; simp only [psSymEp.res, E.eval]; decide
  have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s17 s18 := SymState.regsPreserved (by decide) s17 _
  have hmemEp : ∀ a, s18.getMem a = s17.getMem a := SymState.memEq_of_nil psMemNilEp s17 _
  have hret := Steps.of_ret codeAt_SG_pack_sig 223 rfl s18 hs18_pc
  set t := s18.setPC (s18.getReg .x1 &&& ~~~1#64) with ht
  -- Combine memory frame
  have hmem1_17 : MemEqOutside [(80, 2952), (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160)] s1 s17 := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    have h1 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
    rw [hmemTSt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hmemTSI,
      hmemQ13 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmem814 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmem38 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmemMC a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0), hmemMCI]
  have hmemAll : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192),
      (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160), (PS_SP_FRAME.toNat, DATA_BASE.toNat)] s t := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    have h2 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
    have h3 := ha (PS_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [ht, MachineState.getMem_setPC, hmemEp,
      hmem1_17 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact h0; exact h2]),
      hmem1 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> [exact h0; exact h1; exact h3])]
  have hsp_pres : ∀ off : Nat, off ≤ 48 → s17.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
    hmem1_17 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; simp [PS_SP_FRAME, ADDR_TAIL, BitVec.toNat_add]; omega))
  have hsp0 : s17.getMem PS_SP_FRAME = s.getReg .x1 := by
    have h0 := hsp_pres 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0, hs1_sp0]
  have hs18_1 : s18.getReg .x1 = s.getReg .x1 := by
    rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, Addr.eval, hs17_2, hsp0]
  refine ⟨_, _, t,
    by simp only [psSymMCopyInit.res, psSymTopLoad.res, psSymTopCalc.res, psSymTopStoreA.res, psSymTopShim.res, psSymTopStoreC.res,
      psSymQ10Init.res, psSymQ10Call.res, psSymQ13Outer.res, psSymTSInit.res, psSymEp.res] at hst1_le ⊢; omega,
    by simp only [psSymMCopyInit.res, psSymTopLoad.res, psSymTopCalc.res, psSymTopStoreA.res, psSymTopShim.res, psSymTopStoreC.res,
      psSymQ10Init.res, psSymQ10Call.res, psSymQ13Outer.res, psSymTSInit.res, psSymEp.res] at hst1_le ⊢; omega,
    ((((((((((((((((hst1.trans hstMCI).trans hstMC).trans hstRem).trans hstTL).trans hstTC).trans hstTS).trans hstTZ).trans
      hstQ10I).trans hstQ10P).trans hstQ10C).trans hstJ10).trans hstMA10).trans hstQ13O).trans hstQ13).trans hstTSI).trans hstTSt).trans hstEp |>.trans hret,
    by change s18.getReg .x1 &&& ~~~1#64 = _; rw [hs18_1],
    ?_, ?_, hmemAll⟩
  · -- `readBuffer t 80 SIG_BYTES = encodeSig sig`
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD t 80 SIG_BYTES bit hbit]
    set k := bit / 8
    set r := bit % 8
    have hk : k < 2852 := by unfold SIG_BYTES at hbit; omega
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    have hbyte_eq : t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := by
      have ht17 : t.getByte (BitVec.ofNat 64 (80 + k)) = s17.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [ht, MachineState.getMem_setPC, hmemEp]
      rw [ht17]
      by_cases h2772 : k < 2772
      · rw [hs17_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have h16_3 : s16.getByte (BitVec.ofNat 64 (80 + k)) = s3.getByte (BitVec.ofNat 64 (80 + k)) := by
          unfold MachineState.getByte
          have hmem316 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160)] s3 s16 := fun a ha => by
            rw [hmemTSI, hmemQ13 a ha, hmem814 a ha, hmem38 a ha]
          rw [hmem316 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_TAIL]; omega)]
        rw [h16_3]
        by_cases h2618 : k < 2603
        · rw [hs3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have h2_1 : s2.getByte (BitVec.ofNat 64 (80 + k)) = s1.getByte (BitVec.ofNat 64 (80 + k)) := by
            unfold MachineState.getByte; rw [hmemMCI]
          rw [h2_1, hbytes1 k h2618]
        · have hkeq : 80 + k = 80 + 2603 + (k - 2603) := by omega
          rw [hkeq, hs3_midb (k - 2603) (Nat.zero_le _) (by omega), show 2603 + (k - 2603) = k by omega]
      · have hkeq : 80 + k = 80 + 2772 + (k - 2772) := by omega
        rw [hkeq, hs17_tb (k - 2772) (Nat.zero_le _) (by omega), show 2772 + (k - 2772) = k by omega]
    rw [hbyte_eq, BitVec.getLsbD_extractLsb']
    simp only [hr, decide_true, Bool.true_and, show 8 * k + r = bit by omega]
  · -- `RegsPreserved packSigClob s t`
    intro reg hreg
    rw [ht, MachineState.getReg_setPC]
    by_cases h1 : reg = .x1
    · subst h1; exact hs18_1
    by_cases h2 : reg = .x2
    · subst h2; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, hs17_2, PS_SP_FRAME, hsp]
    by_cases h8 : reg = .x8
    · subst h8; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 8 (by decide), hs1_sp8]
    by_cases h9 : reg = .x9
    · subst h9; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 16 (by decide), hs1_sp16]
    by_cases h18 : reg = .x18
    · subst h18; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 24 (by decide), hs1_sp24]
    by_cases h19 : reg = .x19
    · subst h19; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 32 (by decide), hs1_sp32]
    by_cases h20 : reg = .x20
    · subst h20; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 40 (by decide), hs1_sp40]
    by_cases h21 : reg = .x21
    · subst h21; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 48 (by decide), hs1_sp48]
    have hreg' : reg ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl | exact h20 rfl | exact h21 rfl | exact hreg (by decide)
    rw [hregEp reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
      hreg1_17 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
      hreg1 reg (fun hm => hreg' (reg_mem_of_subset rfl hm))]

#print axioms packSig_spec

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
