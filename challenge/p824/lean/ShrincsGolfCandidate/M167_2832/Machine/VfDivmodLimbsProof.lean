-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-!
# `M167_2832` `CODE_divmod_limbs32` & `SMALL171` Arithmetic Helpers (`VfDivmodLimbsProof.lean`)

Provides:
1. PC-unmasking helpers (`bv_and_not_one_of_even`, `jal_ret_pc_eq`).
2. `LimbsInMem` and `SmallDigsInMem` memory predicates plus `SMALL171` radix-chunking and
   limb-shrinkage bounds.
3. Exact specification `divmodLimbs32_spec` of `CODE_divmod_limbs32` (`0x1c8c`, 16 insns,
   `8 + 8 * n` steps, `8 + 14 * n` cycles).
4. Sub-buffer extraction helpers (`readBuffer_sub_raw`, `small_limb4_of_readBuffer`,
   `small_limb3_of_readBuffer`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

/-! ### Common PC unmasking, memory predicates, and radix-chunking helpers -/

theorem bv_and_not_one_of_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (~~~1#64 : Word).toNat = 2 ^ 64 - 2 from rfl]
  have hlt := w.isLt
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 64
  · by_cases hi0 : i = 0
    · subst hi0; simp [Nat.testBit_zero, h]
    · have hmask : (2 ^ 64 - 2 : Nat).testBit i = true := by
        have h64 : (2 ^ 64 - 2 : Nat) = ((2 ^ 63 - 1) <<< 1) := by decide
        rw [h64, Nat.testBit_shiftLeft]
        simp only [show 1 ≤ i by omega, decide_true, Bool.true_and]
        have : (2 ^ 63 - 1 : Nat) = 2 ^ 63 - 1 := rfl
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      rw [hmask, Bool.and_true]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_and]

theorem jal_ret_pc_eq {base : Word} (hbase4 : base.toNat % 4 = 0) (idx : Nat) (hidx : 4 * (idx + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * idx) + 4#64) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
  have hadd : base + BitVec.ofNat 64 (4 * idx) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + BitVec.ofNat 64 ·) (by omega)
  rw [hadd]
  apply bv_and_not_one_of_even
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hidx]; omega

/-- `n` 32-bit limbs representing `N < 2^(32*n)` stored at `ADDR_SMALL_LIMBS + 8*i`. -/
def LimbsInMem (s : MachineState) (n N : Nat) : Prop :=
  N < 2 ^ (32 * n) ∧
  ∀ i < n, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
    BitVec.ofNat 64 ((N / 2 ^ (32 * i)) % 2 ^ 32)

theorem LimbsInMem.shrink {s : MachineState} {n n' N : Nat}
    (h : LimbsInMem s n N) (hle : n' ≤ n) (hlt : N < 2 ^ (32 * n')) : LimbsInMem s n' N :=
  ⟨hlt, fun i hi => h.2 i (by omega)⟩

theorem LimbsInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {n N : Nat}
    (hl : LimbsInMem s n N) (hn : n ≤ 44) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x1800 ∨ 0x1960 ≤ rng.1) : LimbsInMem t n N := by
  refine ⟨hl.1, fun i hi => ?_⟩
  have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
    rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  exact (hm _ fun rng hrng => by rcases hr rng hrng with h | h <;> omega).trans (hl.2 i hi)

/-- First `k` decoded `SMALL171` digits stored at `ADDR_SMALL_DIGS + 8*i`. -/
def SmallDigsInMem (s : MachineState) (digs : List Nat) (k : Nat) : Prop :=
  ∀ i < k, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (digs.getD i 0)

theorem SmallDigsInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {digs : List Nat} {k : Nat} (hd : SmallDigsInMem s digs k) (hk : k ≤ 181)
    (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x1a00 ∨ 0x1fa8 ≤ rng.1) :
    SmallDigsInMem t digs k := by
  intro i hi
  have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
    rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  exact (hm _ fun rng hrng => by rcases hr rng hrng with h | h <;> omega).trans (hd i hi)

/-- Splitting `FracCodec.decode` across list append. -/
theorem decode_append (rs1 rs2 : List Nat) (v : Nat) :
    FracCodec.decode (rs1 ++ rs2) v =
      FracCodec.decode rs1 v ++ FracCodec.decode rs2 (v / rs1.prod) := by
  induction rs1 generalizing v with
  | nil => simp [FracCodec.decode]
  | cons r rs ih =>
    simp only [List.cons_append, FracCodec.decode_cons, List.prod_cons, ih (v / r),
      Nat.div_div_eq_div_mul]

theorem decode_getD_append_right (xs ys : List Nat) (j : Nat) :
    (xs ++ ys).getD (xs.length + j) 0 = ys.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right xs.length j),
    Nat.add_sub_cancel_left]

theorem div_mod_pow2 (v r : Nat) (_hr : 0 < r) :
    (v % r ^ 2) % r = v % r ∧
    (v % r ^ 2) / r = (v / r) % r ∧
    v / r ^ 2 = (v / r) / r := by
  have h2 : r ^ 2 = r * r := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, Nat.mod_mul_right_mod]
  · rw [h2, Nat.mod_mul_right_div_self]
  · rw [h2, Nat.div_div_eq_div_mul]

theorem div_mod_pow3 (v r : Nat) (hr : 0 < r) :
    let q := v % r ^ 3
    q % r = v % r ∧
    (q / r) % r = (v / r) % r ∧
    (q / r) / r = (v / r ^ 2) % r ∧
    v / r ^ 3 = ((v / r) / r) / r := by
  intro q
  have h3a : r ^ 3 = r * r ^ 2 := by ring
  have h3b : r ^ 3 = r ^ 2 * r := by ring
  have h2 : r ^ 2 = r * r := by ring
  have hqr : q / r = (v / r) % r ^ 2 := by
    dsimp only [q]; rw [h3a, Nat.mod_mul_right_div_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [q]; rw [h3a, Nat.mod_mul_right_mod]
  · rw [hqr, (div_mod_pow2 (v / r) r hr).1]
  · rw [hqr, (div_mod_pow2 (v / r) r hr).2.1, Nat.div_div_eq_div_mul, ← h2]
  · rw [h3b, ← Nat.div_div_eq_div_mul, h2, ← Nat.div_div_eq_div_mul]

theorem div_mod_pow4 (v r : Nat) (hr : 0 < r) :
    let q := v % r ^ 4
    q % r = v % r ∧
    (q / r) % r = (v / r) % r ∧
    ((q / r) / r) % r = (v / r ^ 2) % r ∧
    ((q / r) / r) / r = (v / r ^ 3) % r ∧
    v / r ^ 4 = (((v / r) / r) / r) / r := by
  intro q
  have h4a : r ^ 4 = r * r ^ 3 := by ring
  have hqr : q / r = (v / r) % r ^ 3 := by
    dsimp only [q]; rw [h4a, Nat.mod_mul_right_div_self]
  have h3 := div_mod_pow3 (v / r) r hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [q]; rw [h4a, Nat.mod_mul_right_mod]
  · rw [hqr]; exact h3.1
  · rw [hqr]; rw [h3.2.1, Nat.div_div_eq_div_mul, show r * r = r ^ 2 by ring]
  · rw [hqr]; rw [h3.2.2.1, Nat.div_div_eq_div_mul, show r * r ^ 2 = r ^ 3 by ring]
  · rw [h4a, ← Nat.div_div_eq_div_mul, h3.2.2.2]

/-! ### Exact `smallRadList` prefixes, products, and limb-shrinkage bounds -/

def smallHeadList : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3,
   AUTH_TOP_HI_RADIX,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 64]

theorem smallRadList_eq_split :
    smallRadList = smallHeadList ++ List.replicate 5 146 ++ List.replicate 166 136 := by
  unfold smallRadList smallHeadList
  rw [List.append_assoc, ← List.replicate_add]
  rfl

theorem smallHeadList_len : smallHeadList.length = 10 := rfl

theorem smallHeadRad_eq (k : Nat) (hk : k < 10) :
    smallHeadRad k = smallHeadList.getD k 0 := by
  unfold smallHeadRad; rw [smallRadList_eq_split, List.append_assoc]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [smallHeadList_len]; exact hk)]

theorem smallHeadRad_bounds (k : Nat) (hk : k < 10) :
    0 < smallHeadRad k ∧ smallHeadRad k < 2 ^ 32 := by
  have h : ∀ j : Fin 10, 0 < smallHeadRad j.val ∧ smallHeadRad j.val < 2 ^ 32 := by decide +kernel
  exact h ⟨k, hk⟩

theorem smallHead_prod_val :
    smallHeadList.prod =
      672396 * 672396 * 733984 * 2689581 * 70 * 212 * 212 * 253 * 212 * 64 := by
  decide +kernel

theorem shrink_10 : 2 ^ 1336 ≤ smallHeadList.prod * 2 ^ (32 * 40) := by
  rw [smallHead_prod_val]; decide +kernel

theorem shrink_15 : 2 ^ 1336 ≤ (smallHeadList.prod * 146 ^ 5) * 2 ^ (32 * 39) := by
  rw [smallHead_prod_val]; decide +kernel

theorem shrink_167_10 : 2 ^ 1336 ≤ (smallHeadList.prod * 146 ^ 5 * 136 ^ 40) * 2 ^ (32 * 30) := by
  rw [smallHead_prod_val]; decide +kernel

theorem shrink_167_20 : 2 ^ 1336 ≤ (smallHeadList.prod * 146 ^ 5 * 136 ^ 80) * 2 ^ (32 * 20) := by
  rw [smallHead_prod_val]; decide +kernel

theorem shrink_167_30 : 2 ^ 1336 ≤ (smallHeadList.prod * 146 ^ 5 * 136 ^ 120) * 2 ^ (32 * 11) := by
  rw [smallHead_prod_val]; decide +kernel

theorem shrink_167_40 : 2 ^ 1336 ≤ (smallHeadList.prod * 146 ^ 5 * 136 ^ 160) * 2 ^ (32 * 2) := by
  rw [smallHead_prod_val]; decide +kernel

theorem shrink_167_41 : 2 ^ 1336 ≤ (smallHeadList.prod * 146 ^ 5 * 136 ^ 164) * 2 ^ (32 * 1) := by
  rw [smallHead_prod_val]; decide +kernel

theorem shrink_final : 2 ^ 1336 ≤ smallRadList.prod * 2 ^ 32 := by
  rw [smallRadList_prod_eq]; decide +kernel

theorem div_lt_of_lt_mul_le {v P B : Nat} (hv : v < 2 ^ 1336) (hP : 0 < P) (h : 2 ^ 1336 ≤ P * B) :
    v / P < B :=
  (Nat.div_lt_iff_lt_mul hP).mpr (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hv h)

/-! ### Sub-buffer extraction helpers for `SMALL171` and raw signature regions -/

theorem readBuffer_sub_raw {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 WIDE_BYTES = raw) (byteOff len : Nat) (hbd : byteOff + len ≤ WIDE_BYTES) :
    readBuffer s (80 + byteOff) len = raw.extractLsb' (8 * byteOff) (8 * len) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [readBuffer_getLsbD s (80 + byteOff) len bit hbit, BitVec.getLsbD_extractLsb']
  simp only [hbit, decide_true, Bool.true_and]
  rw [← hraw, readBuffer_getLsbD s 80 WIDE_BYTES (8 * byteOff + bit) (by omega)]
  have hdiv : (8 * byteOff + bit) / 8 = byteOff + bit / 8 := by omega
  have hmod : (8 * byteOff + bit) % 8 = bit % 8 := by omega
  rw [hdiv, hmod, show 80 + byteOff + bit / 8 = 80 + (byteOff + bit / 8) by omega]

private theorem testBit_div_pow2 (n k j : Nat) : (n / 2 ^ k).testBit j = n.testBit (k + j) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem small_limb4_of_readBuffer {s : MachineState} {raw : Sig}
<<<<<<< ours
    (hraw : readBuffer s 80 WIDE_BYTES = raw) (k : Nat) (hk : k < 43) :
||||||| base
    (hraw : readBuffer s 80 S_BYTES = raw) (k : Nat) (hk : k < 43) :
=======
    (hraw : readBuffer s 80 S_BYTES = raw) (k : Nat) (hk : k < 41) :
>>>>>>> theirs
    (readBuffer s (0xab2 + 4 * k) 4).toNat =
      ((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * k)) % 2 ^ 32 := by
  have hsub := readBuffer_sub_raw hraw (2658 + 4 * k) 4 (by unfold WIDE_BYTES; omega)
  rw [show (0xab2 + 4 * k : Nat) = 80 + (2658 + 4 * k) by omega, hsub]
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow,
    testBit_div_pow2, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hj : j < 32
  · simp only [hj, decide_true, Bool.true_and,
      show j < 8 * 4 by omega,
      show 32 * k + j < SMALL_BITS by unfold SMALL_BITS SMALL_BYTES; omega,
      show 8 * (2658 + 4 * k) + j = BIT_OFF_SMALL + (32 * k + j) by
        unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega]
  · simp only [hj, decide_false, Bool.false_and, show ¬(j < 8 * 4) by omega]

<<<<<<< ours
theorem small_limb2_of_readBuffer {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 WIDE_BYTES = raw) :
    (readBuffer s 0xb5e 2).toNat =
      ((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * 43)) % 2 ^ 32 := by
  have hsub := readBuffer_sub_raw hraw (2658 + 4 * 43) 2 (by unfold WIDE_BYTES; omega)
  rw [show (0xb5e : Nat) = 80 + (2658 + 4 * 43) by decide, hsub]
||||||| base
theorem small_limb2_of_readBuffer {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 S_BYTES = raw) :
    (readBuffer s 0xb5e 2).toNat =
      ((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * 43)) % 2 ^ 32 := by
  have hsub := readBuffer_sub_raw hraw (2658 + 4 * 43) 2 (by unfold S_BYTES; omega)
  rw [show (0xb5e : Nat) = 80 + (2658 + 4 * 43) by decide, hsub]
=======
theorem small_limb3_of_readBuffer {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 S_BYTES = raw) :
    (readBuffer s 0xb56 3).toNat =
      ((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * 41)) % 2 ^ 32 := by
  have hsub := readBuffer_sub_raw hraw (2658 + 4 * 41) 3 (by unfold S_BYTES; omega)
  rw [show (0xb56 : Nat) = 80 + (2658 + 4 * 41) by decide, hsub]
>>>>>>> theirs
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow,
    testBit_div_pow2, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hj : j < 24
  · simp only [show j < 8 * 3 by omega, show j < 32 by omega, decide_true, Bool.true_and,
      show 32 * 41 + j < SMALL_BITS by unfold SMALL_BITS SMALL_BYTES; omega,
      show 8 * (2658 + 4 * 41) + j = BIT_OFF_SMALL + (32 * 41 + j) by
        unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega]
  · simp only [show ¬(j < 8 * 3) by omega, decide_false, Bool.false_and,
      show ¬(32 * 41 + j < SMALL_BITS) by unfold SMALL_BITS SMALL_BYTES; omega, Bool.and_false]

/-! ### `CODE_divmod_limbs32` (`0x1c8c`, 16 insns) -/

private def dmlInit : List (BitVec 32) := sliceCode CODE_divmod_limbs32 0 6
private def dmlLoop : List (BitVec 32) := sliceCode CODE_divmod_limbs32 6 8
private def dmlFin  : List (BitVec 32) := sliceCode CODE_divmod_limbs32 14 1

shrincs_block dmlSymInit := symRun {} dmlInit 0x1000#64 8
shrincs_block dmlSymLoop := symRun {} dmlLoop 0x1000#64 12
shrincs_block dmlSymFin  := symRun {} dmlFin  0x1000#64 4

private theorem dmlIndepInit : allPcIndep dmlInit = true := rfl
private theorem dmlIndepLoop : allPcIndep dmlLoop = true := rfl
private theorem dmlIndepFin  : allPcIndep dmlFin  = true := rfl
private theorem dmlMemInit   : dmlSymInit.res.st.mem = [] := rfl
private theorem dmlMemFin    : dmlSymFin.res.st.mem  = [] := rfl
private theorem dmlRetInsn   : CODE_divmod_limbs32[15]? = some 0x00008067#32 := by decide

def divmodLimbs32Clob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]

private theorem dml_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_divmod_limbs32)
    (n N D : Nat) (hn44 : n ≤ 44) (hD0 : 0 < D) (hD32 : D < 2 ^ 32) :
    ∀ (i : Nat) (_hi : i < n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_SMALL_LIMBS →
      s.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * (i + 1))) % D) →
      s.getReg .x10 = BitVec.ofNat 64 D →
      (∀ j ≤ i, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 ((N / 2 ^ (32 * j)) % 2 ^ 32)) →
      (∀ j, i < j → j < n → s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps image s (8 * (i + 1)) (14 * (i + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 14) ∧
        t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧
        (∀ j < n, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) =
          BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) ∧
        RegsPreserved divmodLimbs32Clob s t ∧
        MemEqOutside [(0x1800, 0x1800 + 8 * (i + 1))] s t := by
  intro i
  induction i with
  | zero =>
    intro _hi s hpc hx5 hx6 hx7 hx10 hlo hhi
    have haddr0 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 0) = ADDR_SMALL_LIMBS := by
      simp [BitVec.add_zero]
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) dmlLoop := by
      simpa [dmlLoop, sliceCode] using CodeAt.sub hcode 6 8 (by decide)
    have hoblL : dmlSymLoop.res.obligs s := by
      simp only [Result.obligs, dmlSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx5, haddr0, BitVec.add_zero, and_true]; decide
    have hstL := symRun_reloc dmlSymLoop dmlIndepLoop hsubL s hpc hoblL
    set t := dmlSymLoop.res.st.toState s _ with ht
    have hregL : RegsPreserved divmodLimbs32Clob s t := SymState.regsPreserved (by decide) s _
    have hlimb0 : s.getMem ADDR_SMALL_LIMBS = BitVec.ofNat 64 (N % 2 ^ 32) := by
      have h := hlo 0 le_rfl; simpa [haddr0] using h
    have hrem : (N / 2 ^ 32) % D < D := Nat.mod_lt _ hD0
    have hcur_eq : (BitVec.ofNat 64 ((N / 2 ^ 32) % D) <<< 32) ||| BitVec.ofNat 64 (N % 2 ^ 32) =
        BitVec.ofNat 64 (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := N % 2 ^ 32) (b := (N / 2 ^ 32) % D) (k := 32)
        (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < 2 ^ 64 := by
      have h1 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hN_split : N = ((N / 2 ^ 32) / D * 2 ^ 32) * D + (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      have h1 := Nat.div_add_mod N (2 ^ 32)
      have h2 := Nat.div_add_mod (N / 2 ^ 32) D
      nlinarith
    have hdiv0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D = (N / D) % 2 ^ 32 := by
      have hq : N / D = (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D + (N / 2 ^ 32) / D * 2 ^ 32 := by
        conv_lhs => rw [hN_split, Nat.add_comm]
        rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hrem0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) % D = N % D := by
      conv_rhs => rw [hN_split, Nat.add_comm]
      rw [Nat.add_mul_mod_self_right]
    have hmem_out : MemEqOutside [(0x1800, 0x1808)] s t := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [dmlSymLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx5, haddr0, BitVec.add_zero] at h1
        change a.toNat = 0x1800 at h1; omega)]
    refine ⟨t, Steps.of_eq hstL
        (by rw [show dmlSymLoop.res.steps = 8 from rfl])
        (by rw [show dmlSymLoop.res.cycles = 14 from rfl]),
      by simp only [ht, SymState.toState_pc, dmlSymLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, haddr0]
         rw [show (!BitVec.ult (ADDR_SMALL_LIMBS + 18446744073709551608#64) ADDR_SMALL_LIMBS) = false by decide]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, dmlSymLoop.res, RegFile.get, E.eval, BinOp.eval,
           hx5, hx7, hx10, haddr0, BitVec.add_zero, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
           show 32 * (0 + 1) = 32 from rfl, hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)),
           hrem0],
      fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0
          simp only [ht, SymState.toState_getMem, dmlSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hx5, hx7, hx10, haddr0, BitVec.add_zero, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
            show 32 * (0 + 1) = 32 from rfl, ↓reduceIte, hcur_eq,
            rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdiv0, Nat.mul_zero, pow_zero, Nat.div_one]
        · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)).toNat = 0x1800 + 8 * j := by
            rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_out _ (by intro r hr; simp at hr; subst hr; omega)]
          exact hhi j (by omega) hj,
      hregL, hmem_out⟩
  | succ i ih =>
    intro _hi s hpc hx5 hx6 hx7 hx10 hlo hhi
    set addrI := ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) with haddrI
    have haddrI_toNat : addrI.toNat = 0x1800 + 8 * (i + 1) := by
      rw [haddrI, BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) dmlLoop := by
      simpa [dmlLoop, sliceCode] using CodeAt.sub hcode 6 8 (by decide)
    have hoblL : dmlSymLoop.res.obligs s := by
      simp only [Result.obligs, dmlSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx5, ← haddrI, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddrI_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrI_toNat]; omega)
    have hstL := symRun_reloc dmlSymLoop dmlIndepLoop hsubL s hpc hoblL
    set u := dmlSymLoop.res.st.toState s _ with hu
    have hregL : RegsPreserved divmodLimbs32Clob s u := SymState.regsPreserved (by decide) s _
    have hdec : addrI + 18446744073709551608#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) := by
      rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
        bv_add_neg_imm (by rw [haddrI_toNat]; omega), haddrI_toNat]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hgeu : (!BitVec.ult (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) ADDR_SMALL_LIMBS) = true := by
      have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl,
        decide_eq_false (by omega : ¬(0x1800 + 8 * i < 0x1800)), Bool.not_false]
    have hM_def : N / 2 ^ (32 * (i + 1)) = (N / 2 ^ (32 * (i + 2))) * 2 ^ 32 + (N / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have h1 := Nat.div_add_mod (N / 2 ^ (32 * (i + 1))) (2 ^ 32)
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * (i + 1) + 32 = 32 * (i + 2) by omega] at h1
      linarith
    set M := N / 2 ^ (32 * (i + 1))
    set Mhi := N / 2 ^ (32 * (i + 2))
    have hrem : Mhi % D < D := Nat.mod_lt _ hD0
    have hlimbI : s.getMem addrI = BitVec.ofNat 64 (M % 2 ^ 32) := hlo (i + 1) le_rfl
    have hcur_eq : (BitVec.ofNat 64 (Mhi % D) <<< 32) ||| BitVec.ofNat 64 (M % 2 ^ 32) =
        BitVec.ofNat 64 ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := M % 2 ^ 32) (b := Mhi % D) (k := 32)
        (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < 2 ^ 64 := by
      have h1 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : Mhi % D + 1 ≤ D := hrem
        have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hM_split : M = (Mhi / D * 2 ^ 32) * D + ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      have h2 := Nat.div_add_mod Mhi D
      nlinarith
    have hdivI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D = ((N / D) / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have hMD : M / D = (N / D) / 2 ^ (32 * (i + 1)) := by
        dsimp only [M]; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [← hMD]
      have hq : M / D = ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D + Mhi / D * 2 ^ 32 := by
        conv_lhs => rw [hM_split, Nat.add_comm]
        rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : Mhi % D + 1 ≤ D := hrem
        have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hremI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) % D = M % D := by
      conv_rhs => rw [hM_split, Nat.add_comm]
      rw [Nat.add_mul_mod_self_right]
    have hmem_su : MemEqOutside [(0x1800 + 8 * (i + 1), 0x1800 + 8 * (i + 2))] s u := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [dmlSymLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx5, ← haddrI, BitVec.add_zero] at h1
        rw [haddrI_toNat] at h1; omega)]
    have hu_pc : u.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, dmlSymLoop.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx6, ← haddrI, hdec, hgeu, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hu_5 : u.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) := by
      simp only [hu, SymState.toState_getReg, dmlSymLoop.res, RegFile.get, E.eval, BinOp.eval,
        hx5, ← haddrI, hdec]
    have hu_6 : u.getReg .x6 = ADDR_SMALL_LIMBS := by
      simp only [hu, SymState.toState_getReg, dmlSymLoop.res, RegFile.get, E.eval, hx6]
    have hu_7 : u.getReg .x7 = BitVec.ofNat 64 (M % D) := by
      simp only [hu, SymState.toState_getReg, dmlSymLoop.res, RegFile.get, E.eval, BinOp.eval,
        hx5, hx7, hx10, ← haddrI, BitVec.add_zero, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
        hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hremI]
    have hu_10 : u.getReg .x10 = BitVec.ofNat 64 D := by
      simp only [hu, SymState.toState_getReg, dmlSymLoop.res, RegFile.get, E.eval, hx10]
    have hu_lo : ∀ j ≤ i, u.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 ((N / 2 ^ (32 * j)) % 2 ^ 32) := fun j hj => by
      have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)).toNat = 0x1800 + 8 * j := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem_su _ (by intro r hr; simp at hr; subst hr; omega)]
      exact hlo j (by omega)
    have hu_hi : ∀ j, i < j → j < n → u.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32) := fun j hj1 hj2 => by
      by_cases hjeq : j = i + 1
      · subst hjeq
        simp only [hu, SymState.toState_getMem, dmlSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx5, hx7, hx10, ← haddrI, BitVec.add_zero, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
          ↓reduceIte, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdivI]
      · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)).toNat = 0x1800 + 8 * j := by
          rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hmem_su _ (by intro r hr; simp at hr; subst hr; omega)]
        exact hhi j (by omega) hj2
    obtain ⟨t, hstT, htpc, ht7, htLimbs, hregT, hmemT⟩ :=
      ih (by omega) u hu_pc hu_5 hu_6 hu_7 hu_10 hu_lo hu_hi
    refine ⟨t, Steps.of_eq (hstL.trans hstT)
        (by rw [show dmlSymLoop.res.steps = 8 from rfl]; omega)
        (by rw [show dmlSymLoop.res.cycles = 14 from rfl]; omega),
      htpc, ht7, htLimbs, hregL.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
            hmem_su a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-- Complete specification of `CODE_divmod_limbs32` (`0x1c8c`, 16 insns). -/
theorem divmodLimbs32_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_divmod_limbs32)
    (n N D : Nat) (hn1 : 1 ≤ n) (hn44 : n ≤ 44) (hD0 : 0 < D) (hD32 : D < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = base)
    (hlimbs : LimbsInMem s n N)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (8 + 8 * n) (8 + 14 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧
      LimbsInMem t n (N / D) ∧
      RegsPreserved divmodLimbs32Clob s t ∧
      MemEqOutside [(0x1800, 0x1800 + 8 * n)] s t := by
  have hsubI : CodeAt image base dmlInit := by simpa [dmlInit, sliceCode] using CodeAt.sub hcode 0 6 (by decide)
  have hstI := symRun_reloc dmlSymInit dmlIndepInit hsubI s hpc
    (by simp [Result.obligs, dmlSymInit.res, Oblig.all])
  set u1 := dmlSymInit.res.st.toState s _ with hu1
  have hregI : RegsPreserved [.x5, .x6, .x7] s u1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dmlMemInit s _
  have hsub1 : BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hsh3 : BitVec.ofNat 64 (n - 1) <<< 3 = BitVec.ofNat 64 (8 * (n - 1)) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (n - 1) * 2 ^ 3 = 8 * (n - 1) by omega]
  have hzeroTop : (N / 2 ^ (32 * (n - 1 + 1))) % D = 0 := by
    rw [show n - 1 + 1 = n by omega, Nat.div_eq_of_lt hlimbs.1, Nat.zero_mod]
  obtain ⟨u2, hstL, hu2pc, hu2_7, hu2_limbs, hregL, hmemL⟩ :=
    dml_loop_spec hcode n N D hn44 hD0 hD32 (n - 1) (by omega) u1
      (by simp only [hu1, SymState.toState_pc, dmlSymInit.res, E.eval]; exact bv_reloc_eq base _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, dmlSymInit.res, RegFile.get, E.eval, BinOp.eval,
            ha1, hsub1, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3, BitVec.add_comm])
      (by simp only [hu1, SymState.toState_getReg, dmlSymInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, dmlSymInit.res, RegFile.get, E.eval, hzeroTop])
      (by rw [hregI .x10 (by decide), ha0])
      (fun j hj => by rw [hmemI]; exact hlimbs.2 j (by omega))
      (fun j hj1 hj2 => by omega)
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dmlFin := by
    simpa [dmlFin, sliceCode] using CodeAt.sub hcode 14 1 (by decide)
  have hstF := symRun_reloc dmlSymFin dmlIndepFin hsubF u2 hu2pc
    (by simp [Result.obligs, dmlSymFin.res, Oblig.all])
  set u3 := dmlSymFin.res.st.toState u2 _ with hu3
  have hregF : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemF : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil dmlMemFin u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 15) := by
    simp only [hu3, SymState.toState_pc, dmlSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 15 dmlRetInsn u3 hu3pc
  set t := u3.setPC (u3.getReg .x1 &&& ~~~1#64) with ht
  have hregAll : RegsPreserved divmodLimbs32Clob s u3 :=
    (hregI.mono (by decide)).trans (hregL.trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hdivLt : N / D < 2 ^ (32 * n) := lt_of_le_of_lt (Nat.div_le_self _ _) hlimbs.1
  refine ⟨t, Steps.of_eq (hstI.trans (hstL.trans (hstF.trans hret)))
      (by rw [show dmlSymInit.res.steps = 6 from rfl, show dmlSymFin.res.steps = 1 from rfl]; omega)
      (by rw [show dmlSymInit.res.cycles = 6 from rfl, show dmlSymFin.res.cycles = 1 from rfl]; omega),
    by change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    by rw [ht, MachineState.getReg_setPC]
       simp only [hu3, SymState.toState_getReg, dmlSymFin.res, RegFile.get, E.eval, BinOp.eval, hu2_7, BitVec.add_zero],
    ⟨hdivLt, fun j hj => by rw [ht, MachineState.getMem_setPC, hmemF]; exact hu2_limbs j hj⟩,
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [ht, MachineState.getMem_setPC, hmemF,
        hmemL a (by intro r hr; simp at hr; subst hr; omega), hmemI]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
