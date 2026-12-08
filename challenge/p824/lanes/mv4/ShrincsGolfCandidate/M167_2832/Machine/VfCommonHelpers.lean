import ShrincsGolfCandidate.M167_2822.Machine.SVImages
import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds
import ShrincsGolfCandidate.M167_2832.Scheme

/-!
# `M167_2832` Verify Stack Shared Helpers & Memory Predicates (`VfCommonHelpers.lean`)

Provides:
1. BitVec, `rv64_divu`/`rv64_remu`/`rv64_mulhu`, and 128-bit arithmetic bridges (`u128_mul_add_merkle`,
   `u128_add_mul64`, `u128_sub`, `u128_lt`).
2. `JAL` / `SimRun.bind_flat` / `Submission.run` / `AllQueriesBounded` / `verify_init_mem` helpers.
3. Memory layout predicates for the Verify stack (`SigInMem`, `DigestInMem`, `Dp0InMem`, `CumAInMem`)
   and their `MemEqOutside` preservation lemmas.
4. The fixed field bounds for BGS round verification and the ideal four-layer HT program.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: BitVec, Shift, Mask, Division, and 128-Bit Arithmetic Helpers
    ============================================================================ -/

theorem bv_ult_eq (a b : Word) : a.ult b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

theorem bv_uge_eq (a b : Word) : (!a.ult b) = decide (b.toNat ≤ a.toNat) := by
  rw [bv_ult_eq]; by_cases h : a.toNat < b.toNat
  · simp [h]
  · simp [h]; omega

theorem reg_mem_of_subset {a b : List Reg} (h : a.all (fun r => b.contains r) = true)
    {r : Reg} (hr : r ∈ a) : r ∈ b := by
  have h1 := List.all_eq_true.mp h r hr
  simpa [List.contains_iff_mem] using h1

theorem jal_getReg_x1 (s : MachineState) (v pc : Word) :
    ((s.setReg .x1 v).setPC pc).getReg .x1 = v := by
  rw [MachineState.getReg_setPC]; rfl

theorem jal_getReg_ne (s : MachineState) (v pc : Word) {r : Reg} (hne : r ≠ .x1) :
    ((s.setReg .x1 v).setPC pc).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r v hne.symm]

theorem jal_getMem (s : MachineState) (v pc a : Word) :
    ((s.setReg .x1 v).setPC pc).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC]; rfl

theorem jal_getByte (s : MachineState) (v pc a : Word) :
    ((s.setReg .x1 v).setPC pc).getByte a = s.getByte a := rfl

theorem bv_shl_ofNat_toNat (n k : Nat) (_hk : k < 64) (hbound : n * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< k).toNat = n * 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hn : n < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right n (by omega)) hbound
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hbound]

theorem bv_shl_ofNat_eq (n k : Nat) (hk : k < 64) (hbound : n * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_ofNat_toNat n k hk hbound, bv_ofNat_toNat_of_lt hbound]

theorem bv_shr_ofNat_toNat (n k : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> k).toNat = n / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]

theorem bv_shr_ofNat_eq (n k : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shr_ofNat_toNat n k hn, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv_and_mask_toNat (x : Word) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have h1 : x &&& BitVec.ofNat 64 (2 ^ k - 1) = (x.extractLsb' 0 k).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      Nat.testBit_two_pow_sub_one, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', Nat.zero_add]
    by_cases hik : i < k <;> simp [hik]
  rw [h1, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) hk))]

theorem bv_and_mask_eq (x : Word) (k : Nat) (hk : k < 64) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mask_toNat x k hk,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (Nat.pow_lt_pow_right (by decide) hk))]

theorem bv_ofNat_zext8 (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem rv64_divu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  have hne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hb] at this; simp at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu_toNat _ _ hne, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem rv64_remu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  have hne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hb] at this; simp at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hb0) hb)]

theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))

theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]

theorem bv_add_neg_imm {sp : Word} {k : Nat} (hk : k ≤ sp.toNat) :
    sp + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (sp.toNat - k) := by
  have hlt := sp.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - k < 2 ^ 64)]
  by_cases hk0 : k = 0
  · subst hk0; simp [Nat.mod_eq_of_lt hlt]
  · rw [bv_ofNat_toNat_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
    have h1 : sp.toNat + (2 ^ 64 - k) = (sp.toNat - k) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_sub_add_cancel_nat {sp : Word} {k : Nat} (hk : k ≤ sp.toNat) :
    BitVec.ofNat 64 (sp.toNat - k) + BitVec.ofNat 64 k = sp := by
  have hlt := sp.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - k < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), Nat.sub_add_cancel hk, Nat.mod_eq_of_lt hlt]

theorem accessValid_of_align8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat (BitVec.ofNat 64 a) 8
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact hhi)
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact h8)

/-- 128-bit addition `acc + x` where `acc + x < 2^128` (`sltu` carry propagation). -/
theorem u128_add_eq {A B : Nat} (hAB : A + B < 2 ^ 128) :
    let a0 := BitVec.ofNat 64 (A % 2 ^ 64)
    let a1 := BitVec.ofNat 64 (A / 2 ^ 64)
    let b0 := BitVec.ofNat 64 (B % 2 ^ 64)
    let b1 := BitVec.ofNat 64 (B / 2 ^ 64)
    let s0 := a0 + b0
    let c  : Word := if s0.ult b0 = true then 1 else 0
    s0 = BitVec.ofNat 64 ((A + B) % 2 ^ 64) ∧
    a1 + b1 + c = BitVec.ofNat 64 ((A + B) / 2 ^ 64) := by
  intro a0 a1 b0 b1 s0 c
  have hA1 : A / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    omega)
  have hB1 : B / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    omega)
  have hS1 : (A + B) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    omega)
  have ha0 : a0.toNat = A % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hb0 : b0.toNat = B % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have hs0_eq : s0 = BitVec.ofNat 64 ((A + B) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ha0, hb0, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity)), ← Nat.add_mod]
  have hs0_toNat : s0.toNat = (A % 2 ^ 64 + B % 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_add, ha0, hb0]
  have hc_toNat : c.toNat = (A % 2 ^ 64 + B % 2 ^ 64) / 2 ^ 64 := by
    simp only [c, BitVec.ult, hs0_toNat, hb0]
    by_cases hov : A % 2 ^ 64 + B % 2 ^ 64 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hov, Nat.div_eq_of_lt hov, decide_eq_false (by omega)]; rfl
    · have hlt2 : A % 2 ^ 64 + B % 2 ^ 64 < 2 * 2 ^ 64 := by
        have := Nat.mod_lt A (by positivity : 0 < 2 ^ 64)
        have := Nat.mod_lt B (by positivity : 0 < 2 ^ 64); omega
      have hsub : (A % 2 ^ 64 + B % 2 ^ 64) % 2 ^ 64 = A % 2 ^ 64 + B % 2 ^ 64 - 2 ^ 64 := by
        have h1 : A % 2 ^ 64 + B % 2 ^ 64 = (A % 2 ^ 64 + B % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (A % 2 ^ 64 + B % 2 ^ 64) / 2 ^ 64 = 1 := by
        have h1 : A % 2 ^ 64 + B % 2 ^ 64 = (A % 2 ^ 64 + B % 2 ^ 64 - 2 ^ 64) + 1 * 2 ^ 64 := by omega
        rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hsub, hdiv, decide_eq_true (by have := Nat.mod_lt A (by positivity : 0 < 2 ^ 64); omega)]; rfl
  have hdiv_sum : (A + B) / 2 ^ 64 = A / 2 ^ 64 + B / 2 ^ 64 + (A % 2 ^ 64 + B % 2 ^ 64) / 2 ^ 64 := by
    have hA := (Nat.div_add_mod A (2 ^ 64)).symm
    have hB := (Nat.div_add_mod B (2 ^ 64)).symm
    have hsum : A + B = 2 ^ 64 * (A / 2 ^ 64 + B / 2 ^ 64) + (A % 2 ^ 64 + B % 2 ^ 64) := by linarith
    rw [hsum, Nat.mul_add_div (by positivity : 0 < 2 ^ 64)]
  refine ⟨hs0_eq, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt hA1, bv_ofNat_toNat_of_lt hB1,
    hc_toNat, bv_ofNat_toNat_of_lt hS1, hdiv_sum,
    Nat.mod_eq_of_lt (by omega : A / 2 ^ 64 + B / 2 ^ 64 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- 128-bit subtraction `A - B` for `B ≤ A < 2^128`. -/
theorem u128_sub_eq {A B : Nat} (hBA : B ≤ A) (hA : A < 2 ^ 128) :
    let a0 := BitVec.ofNat 64 (A % 2 ^ 64)
    let a1 := BitVec.ofNat 64 (A / 2 ^ 64)
    let b0 := BitVec.ofNat 64 (B % 2 ^ 64)
    let b1 := BitVec.ofNat 64 (B / 2 ^ 64)
    let br : Word := if a0.ult b0 = true then 1 else 0
    a0 - b0 = BitVec.ofNat 64 ((A - B) % 2 ^ 64) ∧
    a1 - b1 - br = BitVec.ofNat 64 ((A - B) / 2 ^ 64) := by
  intro a0 a1 b0 b1 br
  set R := A - B
  have hBR : B + R = A := by omega
  have hadd := u128_add_eq (A := B) (B := R) (by omega)
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hR0 : R % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hB0 : B % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hA0 : A % 2 ^ 64 = (B % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 := by rw [← hBR, Nat.add_mod]
  have hlo : a0 - b0 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    have h1 : b0 + BitVec.ofNat 64 (R % 2 ^ 64) = a0 := by simpa [a0, b0, hBR] using hadd.1
    rw [← h1]; bv_omega
  have hbr : br = if (BitVec.ofNat 64 (B % 2 ^ 64) + BitVec.ofNat 64 (R % 2 ^ 64)).ult
      (BitVec.ofNat 64 (R % 2 ^ 64)) = true then 1 else 0 := by
    have h1 := hadd.1; rw [hBR] at h1
    have hult : a0.ult b0 = (BitVec.ofNat 64 (B % 2 ^ 64) + BitVec.ofNat 64 (R % 2 ^ 64)).ult
        (BitVec.ofNat 64 (R % 2 ^ 64)) := by
      rw [BitVec.ult, BitVec.ult, BitVec.toNat_add,
        bv_ofNat_toNat_of_lt (Nat.mod_lt A (by positivity)), bv_ofNat_toNat_of_lt hB0,
        bv_ofNat_toNat_of_lt hR0, hA0]
      by_cases hc : B % 2 ^ 64 + R % 2 ^ 64 < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hc, decide_eq_false (by omega), decide_eq_false (by omega)]
      · have hsub : (B % 2 ^ 64 + R % 2 ^ 64) % 2 ^ 64 = B % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64 := by
          have h2 : B % 2 ^ 64 + R % 2 ^ 64 = (B % 2 ^ 64 + R % 2 ^ 64 - 2 ^ 64) + 2 ^ 64 := by omega
          conv_lhs => rw [h2]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, decide_eq_true (by omega), decide_eq_true (by omega)]
    simp only [br, hult]
  refine ⟨hlo, ?_⟩
  have h2 : b1 + BitVec.ofNat 64 (R / 2 ^ 64) + br = a1 := by
    rw [hbr]; simpa only [a1, b1, hBR] using hadd.2
  rw [← h2]; bv_omega

/-- 128-bit unsigned comparison `(a0, a1) < (b0, b1)`. -/
theorem u128_lt_iff {A B : Nat} (hA : A < 2 ^ 128) (hB : B < 2 ^ 128) :
    let a0 := BitVec.ofNat 64 (A % 2 ^ 64)
    let a1 := BitVec.ofNat 64 (A / 2 ^ 64)
    let b0 := BitVec.ofNat 64 (B % 2 ^ 64)
    let b1 := BitVec.ofNat 64 (B / 2 ^ 64)
    (a1.ult b1 = true ∨ (a1 = b1 ∧ a0.ult b0 = true)) ↔ A < B := by
  intro a0 a1 b0 b1
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hA1 : A / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  have hB1 : B / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  have hA0 : A % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hB0 : B % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  simp only [BitVec.ult, decide_eq_true_eq, a0, a1, b0, b1,
    bv_ofNat_toNat_of_lt hA1, bv_ofNat_toNat_of_lt hB1,
    bv_ofNat_toNat_of_lt hA0, bv_ofNat_toNat_of_lt hB0]
  have heq_iff : BitVec.ofNat 64 (A / 2 ^ 64) = BitVec.ofNat 64 (B / 2 ^ 64) ↔ A / 2 ^ 64 = B / 2 ^ 64 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt hA1, bv_ofNat_toNat_of_lt hB1] at this
    · intro h; rw [h]
  rw [heq_iff]
  have hAs := Nat.div_add_mod A (2 ^ 64)
  have hBs := Nat.div_add_mod B (2 ^ 64)
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · have : 2 ^ 64 * (A / 2 ^ 64 + 1) ≤ 2 ^ 64 * (B / 2 ^ 64) := Nat.mul_le_mul_left _ hlt
      have hmul : 2 ^ 64 * (A / 2 ^ 64 + 1) = 2 ^ 64 * (A / 2 ^ 64) + 2 ^ 64 := by ring
      omega
    · omega
  · intro hAB
    by_cases h1 : A / 2 ^ 64 < B / 2 ^ 64
    · exact Or.inl h1
    · by_cases h2 : A / 2 ^ 64 = B / 2 ^ 64
      · exact Or.inr ⟨h2, by omega⟩
      · have hgt : B / 2 ^ 64 + 1 ≤ A / 2 ^ 64 := by omega
        have : 2 ^ 64 * (B / 2 ^ 64 + 1) ≤ 2 ^ 64 * (A / 2 ^ 64) := Nat.mul_le_mul_left _ hgt
        have hmul : 2 ^ 64 * (B / 2 ^ 64 + 1) = 2 ^ 64 * (B / 2 ^ 64) + 2 ^ 64 := by ring
        omega

/-- Unified 128-bit `rem * T + carry` Merkle-node reconstruction arithmetic
    matching BOTH `vf_start` (`authTopReconstruct`) and `ht_verify` (`auth0Reconstruct`). -/
theorem u128_mul_add_merkle {rem T carry : Nat}
    (hT : T < 2 ^ 64) (hcarry : carry < 2 ^ 64) (hfit : rem * T + carry < 2 ^ 128) :
    let r0 : Word := BitVec.ofNat 64 (rem % 2 ^ 64)
    let r1 : Word := BitVec.ofNat 64 (rem / 2 ^ 64)
    let tW : Word := BitVec.ofNat 64 T
    let cW : Word := BitVec.ofNat 64 carry
    let p0 : Word := r0 * tW
    let p1 : Word := rv64_mulhu r0 tW + r1 * tW
    let lo : Word := p0 + cW
    let cr : Word := if lo.ult cW = true then 1 else 0
    let hi : Word := p1 + cr
    let V  : Nat  := rem * T + carry
    lo = BitVec.ofNat 64 (V % 2 ^ 64) ∧
    hi = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    ((hi >>> 56).ult 136#64 = true ↔ V < MERKLE_RADIX) ∧
    (V < MERKLE_RADIX →
      nodeLo0 (BitVec.ofNat 129 V) = lo ∧
      nodeLo1 (BitVec.ofNat 129 V) = hi ∧
      BitVec.ofNat 64 (nodeHiBit (BitVec.ofNat 129 V)) = 0#64) := by
  intro r0 r1 tW cW p0 p1 lo cr hi V
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hP_lt : rem * T < 2 ^ 128 := by omega
  have hr0_toNat : r0.toNat = rem % 2 ^ 64 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))
  have htW_toNat : tW.toNat = T := bv_ofNat_toNat_of_lt hT
  have hP_split : rem * T = (rem % 2 ^ 64) * T + 2 ^ 64 * ((rem / 2 ^ 64) * T) := by
    have := Nat.div_add_mod rem (2 ^ 64)
    calc rem * T = (2 ^ 64 * (rem / 2 ^ 64) + rem % 2 ^ 64) * T := by rw [this]
      _ = (rem % 2 ^ 64) * T + 2 ^ 64 * ((rem / 2 ^ 64) * T) := by ring
  have hP0 : p0 = BitVec.ofNat 64 ((rem * T) % 2 ^ 64) := by
    show r0 * tW = _
    rw [bv_ofNat_mul, hP_split, Nat.add_mul_mod_self_left]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hP1 : p1 = BitVec.ofNat 64 ((rem * T) / 2 ^ 64) := by
    show rv64_mulhu r0 tW + r1 * tW = _
    have hmh : rv64_mulhu r0 tW = BitVec.ofNat 64 (((rem % 2 ^ 64) * T) / 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [rv64_mulhu_toNat, hr0_toNat, htW_toNat,
        bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by
          have : (rem % 2 ^ 64) * T < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt (Nat.mod_lt _ (by positivity)) hT
          omega))]
    rw [hmh, bv_ofNat_mul, bv_ofNat_add, hP_split, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ 64)]
  have hadd := u128_add_eq (A := rem * T) (B := carry) hfit
  have hc0 : BitVec.ofNat 64 (carry % 2 ^ 64) = cW := by rw [Nat.mod_eq_of_lt hcarry]
  have hc1 : BitVec.ofNat 64 (carry / 2 ^ 64) = 0#64 := by rw [Nat.div_eq_of_lt hcarry]
  have hlo : lo = BitVec.ofNat 64 (V % 2 ^ 64) := by
    simpa only [lo, hP0, hc0] using hadd.1
  have hhi : hi = BitVec.ofNat 64 (V / 2 ^ 64) := by
    have h2 := hadd.2
    simp only [hc0, hc1, BitVec.add_zero] at h2
    simpa only [hi, hP1, cr, lo, hP0] using h2
  have hV_hi_lt : V / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  have hcmp : (hi >>> 56).ult 136#64 = true ↔ V < MERKLE_RADIX := by
    rw [hhi, BitVec.ult, bv_shr_ofNat_toNat _ 56 hV_hi_lt, show (136#64 : Word).toNat = 136 from rfl,
      decide_eq_true_eq, Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 56 = 2 ^ 120 by rw [← pow_add]]
    unfold MERKLE_RADIX HI_A LO_A
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 120), Nat.mul_comm]
  refine ⟨hlo, hhi, hcmp, fun hlt => ?_⟩
  have hV128 : V < 2 ^ 128 := lt_trans hlt merkleRadix_lt
  have hV129 : V < 2 ^ 129 := lt_trans hV128 (by decide)
  have hnd_toNat : (BitVec.ofNat 129 V).toNat = V := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV129]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo]; apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd_toNat,
      bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
  · rw [hhi]; apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd_toNat,
      Nat.mod_eq_of_lt hV_hi_lt, bv_ofNat_toNat_of_lt hV_hi_lt]
  · have hm : InMerkle (BitVec.ofNat 129 V) := by unfold InMerkle; rwa [hnd_toNat]
    rw [merkle_hiBit_zero hm]

/-! ============================================================================
    SECTION 2: `SimRun`, `AllQueriesBounded`, `Submission.run`, & Initial Verify State
    ============================================================================ -/

theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

theorem allQueriesBounded_pure {α : Type} (a : α) :
    AllQueriesBounded (pure a : OracleComp HashSpec α) := trivial

theorem allQueriesBounded_hQuery (q : Query) (hq : q.blocks ≤ MEMORY_BYTES / 64) :
    AllQueriesBounded (hQuery q) := ⟨hq, fun _ => trivial⟩

theorem allQueriesBounded_bind {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem allQueriesBounded_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog)
    (hb : AllQueriesBounded (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run; exact allQueriesBounded_bind hb fun _ => trivial

theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    hashCalls h (sub.run prog inp) =
      hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem rodataAt_of_memEq {s t : MachineState} (hro : RodataAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : RodataAt t :=
  hro.of_getMem_eq fun a _ => hm a

private abbrev vfData := ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata

private theorem vfData_length : vfData.length = 1040 := rodataBytes_length

theorem verify_init_mem (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    let s0 := initialState submission .verify (msg, pk, raw)
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = DATA_BASE ∧
    RodataAt s0 ∧
    readBuffer s0 80 S_BYTES = raw ∧
    s0.getMem 0x20#64 = pk.extractLsb' 0 64 ∧
    s0.getMem 0x28#64 = pk.extractLsb' 64 64 ∧
    s0.getMem 0x30#64 = msg.extractLsb' 0 64 ∧
    s0.getMem 0x38#64 = msg.extractLsb' 64 64 ∧
    s0.getMem 0x40#64 = msg.extractLsb' 128 64 ∧
    s0.getMem 0x48#64 = msg.extractLsb' 192 64 ∧
    (∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s0.getMem a = 0#64) := by
  have hsBytes : S_BYTES = 2822 := signature_bytes
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  have hdb : BitVec.ofNat 64 (Riscv.dataBase verifyImage) = DATA_BASE :=
    congrArg (BitVec.ofNat 64) dataBase_verify
  let boot (base : Word) := ((((Riscv.initialMachine.writeBytesAsWords base vfData).writeBytesAsWords
      48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
      80#64 (bytes raw)).setReg .x2 base
  have hfold : s0 = boot DATA_BASE := by
    change boot (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = boot DATA_BASE
    exact congrArg boot hdb
  set sA := Riscv.initialMachine.writeBytesAsWords DATA_BASE vfData
  set sB := sA.writeBytesAsWords 48#64 (bytes msg)
  set sC := sB.writeBytesAsWords 32#64 (bytes pk)
  set sD := sC.writeBytesAsWords 80#64 (bytes raw)
  have hs0_eq : s0 = sD.setReg .x2 DATA_BASE := hfold
  have hpc0 : s0.pc = 0x1000#64 := by
    rw [hs0_eq]; change sD.pc = 0x1000#64
    simp only [sD, sC, sB, sA, pc_writeBytesAsWords]; rfl
  have hro0 : RodataAt s0 := by
    rw [hs0_eq]
    have h1 : RodataAt sA := RodataAt.of_writeBytesAsWords Riscv.initialMachine
    have h2 : RodataAt sB := h1.writeBytesAsWords_below 48#64 (bytes msg) (by simp [bytes, RODATA_LO])
    have h3 : RodataAt sC := h2.writeBytesAsWords_below 32#64 (bytes pk) (by simp [bytes, RODATA_LO])
    have h4 : RodataAt sD := h3.writeBytesAsWords_below 80#64 (bytes raw) (by simp [bytes, RODATA_LO, hsBytes])
    exact h4.setReg .x2 DATA_BASE
  have hraw0 : readBuffer s0 80 S_BYTES = raw := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD s0 80 S_BYTES bit hbit]
    have hbyte : s0.getByte (BitVec.ofNat 64 (80 + bit / 8)) = raw.extractLsb' (8 * (bit / 8)) 8 := by
      rw [hs0_eq]; change sD.getByte (BitVec.ofNat 64 (80 + bit / 8)) = _
      have := getByte_writeBytesAsWords_bytes sC 80#64 raw (by decide) (by decide) (bit / 8)
        (by change bit < 8 * S_BYTES at hbit; omega)
      simpa only [show (80#64 : Word) + BitVec.ofNat 64 (bit / 8) = BitVec.ofNat 64 (80 + bit / 8) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; change bit < 8 * S_BYTES at hbit; omega] using this
    rw [hbyte, BitVec.getLsbD_extractLsb']
    simp only [show bit % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (bit / 8) + bit % 8 = bit by omega]
  have hmemCD : ∀ a : Word, a.toNat < 80 → s0.getMem a = sC.getMem a := fun a ha => by
    rw [hs0_eq]; change sD.getMem a = sC.getMem a
    exact getMem_writeBytesAsWords_ne sC 80#64 (bytes raw) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp only [bytes, List.length_map, List.length_range, hsBytes] at hk
      rw [BitVec.toNat_add, show (80#64 : Word).toNat = 80 from rfl,
        bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hmemBC : ∀ a : Word, 48 ≤ a.toNat → a.toNat < 80 → sC.getMem a = sB.getMem a := fun a h1 h2 =>
    getMem_writeBytesAsWords_ne sB 32#64 (bytes pk) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp only [bytes, List.length_map, List.length_range] at hk
      rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl,
        bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hpk_b : ∀ i < 16, sC.getByte (32#64 + BitVec.ofNat 64 i) = pk.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sB 32#64 pk (by decide) (by decide) i hi
  have hmsg_b : ∀ i < 32, sB.getByte (48#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sA 48#64 msg (by decide) (by decide) i hi
  have hzero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s0.getMem a = 0#64 := fun a h1 h2 => by
    rw [hs0_eq]; change sD.getMem a = 0#64
    rw [getMem_writeBytesAsWords_ne sC 80#64 (bytes raw) a (fun k hk heq => by
      have := congrArg BitVec.toNat heq; simp only [bytes, List.length_map, List.length_range, hsBytes] at hk
      rw [BitVec.toNat_add, show (80#64 : Word).toNat = 80 from rfl,
        bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this; omega)]
    rw [getMem_writeBytesAsWords_ne sB 32#64 (bytes pk) a (fun k hk heq => by
      have := congrArg BitVec.toNat heq; simp only [bytes, List.length_map, List.length_range] at hk
      rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl,
        bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this; omega)]
    rw [getMem_writeBytesAsWords_ne sA 48#64 (bytes msg) a (fun k hk heq => by
      have := congrArg BitVec.toNat heq; simp only [bytes, List.length_map, List.length_range] at hk
      rw [BitVec.toNat_add, show (48#64 : Word).toNat = 48 from rfl,
        bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this; omega)]
    rw [getMem_writeBytesAsWords_ne Riscv.initialMachine DATA_BASE vfData a (fun k hk heq => by
      have := congrArg BitVec.toNat heq; rw [vfData_length] at hk
      rw [BitVec.toNat_add, DATA_BASE_toNat, RODATA_LO,
        bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at this; omega)]
    rfl
  refine ⟨hpc0, by rw [hs0_eq]; rfl, hro0, hraw0,
    by rw [hmemCD 0x20#64 (by decide)]; simpa using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 0 (by decide),
    by rw [hmemCD 0x28#64 (by decide)]; simpa using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 1 (by decide),
    by rw [hmemCD 0x30#64 (by decide), hmemBC 0x30#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 0 (by decide),
    by rw [hmemCD 0x38#64 (by decide), hmemBC 0x38#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 1 (by decide),
    by rw [hmemCD 0x40#64 (by decide), hmemBC 0x40#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 2 (by decide),
    by rw [hmemCD 0x48#64 (by decide), hmemBC 0x48#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 3 (by decide),
    hzero⟩

/-! ============================================================================
    SECTION 3: Verify Stack Memory Predicates (`SigInMem`, `DigestInMem`, `Dp0InMem`, `CumAInMem`)
    ============================================================================ -/

/-- Unpacked `ParsedSig` stored in `ADDR_R97`, `ADDR_CTRS`, `ADDR_CARRY_REM`, and `ADDR_NARR[0..170]`. -/
structure SigInMem (s : MachineState) (p : ParsedSig) : Prop where
  enc       : Encodable p
  rLo       : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  rHi       : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 32).setWidth 64
  rHt       : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.rHt l)
  topRemLo  : s.getMem ADDR_CARRY_REM = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64)
  topRemHi  : s.getMem (ADDR_CARRY_REM + 8#64) = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64)
  auth0Lo   : ∀ l : Fin 4,
    s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (l.val + 1))) = BitVec.ofNat 64 (p.auth0Rem l % 2 ^ 64)
  auth0Hi   : ∀ l : Fin 4,
    s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (l.val + 1) + 8)) = BitVec.ofNat 64 (p.auth0Rem l / 2 ^ 64)
  step1     : ∀ i : Fin N_STEP1, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * i.val)) (p.step1 i)
  chains    : ∀ i : Fin N_CHAINS, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + i.val))) (p.chains i)
  merkle    : ∀ j : Fin N_MERKLE_UNCARRY, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + j.val))) (p.merkle j)

theorem SigInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {p : ParsedSig}
    (hs : SigInMem s p) (hm : MemEqOutside ranges s t)
    (h1 : ∀ r ∈ ranges, r.2 ≤ 0x1060 ∨ 0x10e0 ≤ r.1)
    (h2 : ∀ r ∈ ranges, r.2 ≤ 0x2000 ∨ 0x3560 ≤ r.1) : SigInMem t p := by
  have hlo : ∀ a : Word, 0x1060 ≤ a.toNat → a.toNat < 0x10e0 → t.getMem a = s.getMem a := fun a ha1 ha2 =>
    hm a fun r hr => by rcases h1 r hr with h | h <;> omega
  have hna : ∀ a : Word, 0x2000 ≤ a.toNat → a.toNat < 0x3560 → t.getMem a = s.getMem a := fun a ha1 ha2 =>
    hm a fun r hr => by rcases h2 r hr with h | h <;> omega
  have hnode : ∀ k < 171, ∀ nd, NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * k)) nd →
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * k)) nd := fun k hk nd hn => by
    have h0 : (ADDR_NARR + BitVec.ofNat 64 (32 * k)).toNat = 0x2000 + 32 * k := by
      rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have h8 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 8#64).toNat = 0x2000 + 32 * k + 8 := by
      rw [BitVec.toNat_add, h0, show (8#64 : Word).toNat = 8 from rfl]; omega
    have h16 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 16#64).toNat = 0x2000 + 32 * k + 16 := by
      rw [BitVec.toNat_add, h0, show (16#64 : Word).toNat = 16 from rfl]; omega
    exact ⟨(hna _ (by omega) (by omega)).trans hn.1,
           (hna _ (by omega) (by omega)).trans hn.2.1,
           (hna _ (by omega) (by omega)).trans hn.2.2⟩
  refine ⟨hs.enc,
    (hlo _ (by decide) (by decide)).trans hs.rLo,
    (hlo _ (by decide) (by decide)).trans hs.rHi,
    fun l => (hlo _ (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs.rHt l),
    (hlo _ (by decide) (by decide)).trans hs.topRemLo,
    (hlo _ (by decide) (by decide)).trans hs.topRemHi,
    fun l => (hlo _ (by rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs.auth0Lo l),
    fun l => (hlo _ (by rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs.auth0Hi l),
    fun i => hnode i.val (by have := i.isLt; unfold N_STEP1 at this; omega) _ (hs.step1 i),
    fun i => hnode (5 + i.val) (by have := i.isLt; unfold N_CHAINS at this; omega) _ (hs.chains i),
    fun j => hnode (134 + j.val) (by have := j.isLt; unfold N_MERKLE_UNCARRY at this; omega) _ (hs.merkle j)⟩

/-- The physical view used by the unchanged Wide decoder. -/
abbrev WideSigInMem := SigInMem

/-- On success the machine holds the staging record; the semantic top quotient is unshifted. -/
abbrev StagedSigInMem (s : MachineState) (p : ParsedSig) := SigInMem s (stageNormalized p)

/-- The two missing bytes in the travelling Merkle slots, in normalized semantics. -/
def ExpandedLowerZeros (p : ParsedSig) : Prop :=
  (p.merkle ⟨12, by decide⟩).toNat % 256 = 0 ∧ (p.merkle ⟨21, by decide⟩).toNat % 256 = 0

/-- Equations needed from the compact codec. These are explicit proof arguments at the
    refinement boundary until the DEF lane is joined. Bit indices are in Wide coordinates. -/
structure VerifyWireLaws : Prop where
  expandBit : ∀ (c : CompactSig) (i : Nat), i < 8 * WIDE_BYTES →
    (expandWide c).getLsbD i =
      if i / 8 = 2190 ∨ i / 8 = 2325 ∨ i / 8 = 2565 then false
      else c.getLsbD (i - 8 * (if 2565 < i / 8 then 3 else if 2325 < i / 8 then 2
                                           else if 2190 < i / 8 then 1 else 0))
  decodeStage : ∀ c : CompactSig,
    decodeSig (expandWide c) = (decodeCompactSig c).map stageNormalized
  lowerEq : ∀ (y x : Node), y.toNat % 256 = 0 →
    restoreLower y x = y ||| (x &&& 255#129)
  topEq : ∀ (q : Nat) (x : Node) (r : Nat), q < 111 * 2^96 → InMerkle x → r < HMSG_T_MSG →
    restoreTop q x r = authTopReconstruct
      (161 * q + (22 * (x.toNat % 161 + 161 - r % 161)) % 161) r

/-- Decoded `H_msg` fields stored in `0x10e0..0x1240` (`ADDR_POS`, `ADDR_UINIT`, `ADDR_LEAVES`, `ADDR_OWNERS`, `ADDR_BGS_RK`). -/
structure DigestInMem (s : MachineState) (gd : GoodDigest) (carryMsg : Nat) : Prop where
  pos      : s.getMem ADDR_POS = BitVec.ofNat 64 gd.posNat
  htLeaf   : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 * (l + 1))) = BitVec.ofNat 64 (gd.htLeafAt l)
  carry    : s.getMem (ADDR_POS + 40#64) = BitVec.ofNat 64 carryMsg
  uInit    : s.getMem ADDR_UINIT = BitVec.ofNat 64 gd.uInit.val
  leaves   : ∀ r < 12, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.leaf r)
  owners   : ∀ r < 12, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  ranks    : ∀ r < 12, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.rank r)

theorem DigestInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {gd : GoodDigest} {carryMsg : Nat}
    (hd : DigestInMem s gd carryMsg) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x10e0 ∨ 0x1240 ≤ rng.1) : DigestInMem t gd carryMsg := by
  have heq : ∀ a : Word, 0x10e0 ≤ a.toNat → a.toNat < 0x1240 → t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a fun rng hrng => by rcases hr rng hrng with h | h <;> omega
  refine ⟨(heq _ (by decide) (by decide)).trans hd.pos,
    fun l hl => (heq _ (by rw [BitVec.toNat_add, show ADDR_POS.toNat = 0x10e0 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_add, show ADDR_POS.toNat = 0x10e0 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hd.htLeaf l hl),
    (heq _ (by decide) (by decide)).trans hd.carry,
    (heq _ (by decide) (by decide)).trans hd.uInit,
    fun r hr' => (heq _ (by rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hd.leaves r hr'),
    fun r hr' => (heq _ (by rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hd.owners r hr'),
    fun r hr' => (heq _ (by rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hd.ranks r hr')⟩

/-- Zero-prefix-padded `c = 0` WOTS+C DP table at `base` (`12` rows × `8 KiB` stride). -/
def Dp0InMem (s : MachineState) (base : Word) (nh w V : Nat) : Prop :=
  let endSMax := ((V + 4) / 4) * 4
  ∀ k ≤ nh,
    (∀ j < 64, s.getMem (base + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64) ∧
    (∀ sv < endSMax, s.getMem (base + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 0 sv))

theorem Dp0InMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {base : Word} {nh w V : Nat}
    (hdp : Dp0InMem s base nh w V) (hm : MemEqOutside ranges s t)
    (hV : V ≤ 500) (hnh : nh ≤ 11) (hbaseHi : base.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ base.toNat ∨ base.toNat + 12 * 8192 ≤ rng.1) :
    Dp0InMem t base nh w V := by
  intro k hk
  have heq : ∀ off < 12 * 8192, t.getMem (base + BitVec.ofNat 64 off) = s.getMem (base + BitVec.ofNat 64 off) := by
    intro off hoff
    have htoNat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hbaseHi; omega)]
      exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hbaseHi; omega)
    exact hm _ fun rng hrng => by rcases hr rng hrng with h | h <;> omega
  refine ⟨fun j hj => (heq _ (by omega)).trans ((hdp k hk).1 j hj),
          fun sv hsv => (heq _ (by omega)).trans ((hdp k hk).2 sv hsv)⟩

/-- Exact 128-bit cumulative split table entry `cumA[idx]` (`idx ∈ 0..838`) for Shape A. -/
def cumAVal (idx : Nat) : Nat :=
  mitmPref 43 41 11 11 418 (idx / 2) + if idx % 2 = 0 then 0 else mitmCnt0 43 41 11 11 418 (idx / 2)

/-- Shape A cumulative split table stored at `ADDR_CUM_A` (`839 × 16 B = 13,424 B`). -/
def CumAInMem (s : MachineState) : Prop :=
  ∀ idx ≤ 838,
    s.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)) = BitVec.ofNat 64 (cumAVal idx % 2 ^ 64) ∧
    s.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)) = BitVec.ofNat 64 (cumAVal idx / 2 ^ 64)

theorem CumAInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hc : CumAInMem s) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x40000 ∨ 0x43470 ≤ rng.1) : CumAInMem t := by
  intro idx hidx
  have heq : ∀ off < 0x3470, t.getMem (ADDR_CUM_A + BitVec.ofNat 64 off) = s.getMem (ADDR_CUM_A + BitVec.ofNat 64 off) := by
    intro off hoff
    have htoNat : (ADDR_CUM_A + BitVec.ofNat 64 off).toNat = 0x40000 + off := by
      rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact hm _ fun rng hrng => by rcases hr rng hrng with h | h <;> omega
  exact ⟨(heq _ (by omega)).trans (hc idx hidx).1, (heq _ (by omega)).trans (hc idx hidx).2⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

namespace ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyRounds

open ShrincsGolfCandidate.M167_2832

/-! The round verifier packs the owner and leaf into fixed-width fields. Keep the
    corresponding bounds in its namespace: the scheme also exports bounds with
    these names, but its field limits depend on the round. -/

theorem gd_owner_lt (gd : GoodDigest) (ri : Nat) : gd.owner ri < 256 :=
  bgsOwnerOf_lt_256 gd.uInit gd.leaves0 ri

theorem gd_leaf_lt (gd : GoodDigest) (ri : Nat) : gd.leaf ri < 16 := by
  unfold GoodDigest.leaf
  by_cases hearly : ri < 11
  · rw [dif_pos hearly]
    exact (gd.leaves0 ⟨ri, hearly⟩).isLt
  · rw [dif_neg hearly]
    by_cases hlast : ri = 11
    · rw [if_pos hlast]
      exact Nat.lt_trans gd.leaf11.isLt (by decide : (4 : Nat) < 16)
    · rw [if_neg hlast]
      exact Nat.zero_lt_succ 15

private theorem unrankL_getD_le (rk : Fin BGS_NL) (j : Fin 3) :
    (BgsCode.unrankL rk.val).getD j.val 0 ≤ capL j.val := by
  -- Both representations read the same unrankRec list at j.val.
  have hE : BgsCode.shapeL.E = BGS_EL := rfl
  simpa only [BgsCode.rLDigit, BgsCode.unrankCW, BgsCode.unrankL, Fin.val_cast, hE] using
    BgsCode.rLDigit_le rk j

theorem gd_round11_d2_le (gd : GoodDigest) : (gd.roundDigits 11).getD 2 0 ≤ 20 := by
  have hround : gd.roundDigits 11 = BgsCode.unrankL gd.rk11.val := by
    rw [GoodDigest.roundDigits, if_neg (by decide : (11 : Nat) ≠ 0), if_pos (rfl : (11 : Nat) = 11)]
  calc
    (gd.roundDigits 11).getD 2 0 = (BgsCode.unrankL gd.rk11.val).getD 2 0 :=
      congrArg (fun ds : List Nat => ds.getD 2 0) hround
    _ ≤ capL 2 := unrankL_getD_le gd.rk11 ⟨2, by decide⟩
    _ = 20 := rfl

end ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyRounds

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme

/-- Chained 4-layer HT verification matching `Scheme.verifyIdeal` (the third argument of every
    layer is the saved message residue `topCarry`). -/
def htVerifyIdealM (gd : GoodDigest) (p : ParsedSig) (topCarry : Nat) (bgsL bgsR : Node) :
    OracleComp HashSpec (Option (BitVec 256)) := do
  match ← verifyHtLayerM gd p topCarry 0 (by decide) bgsL bgsR with
  | none => pure none
  | some ((l0, r0), _) =>
    match ← verifyHtLayerM gd p topCarry 1 (by decide) l0 r0 with
    | none => pure none
    | some ((l1, r1), _) =>
      match ← verifyHtLayerM gd p topCarry 2 (by decide) l1 r1 with
      | none => pure none
      | some ((l2, r2), _) =>
        match ← verifyHtLayerM gd p topCarry 3 (by decide) l2 r2 with
        | none => pure none
        | some (_, finalRaw) => pure (some finalRaw)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof
