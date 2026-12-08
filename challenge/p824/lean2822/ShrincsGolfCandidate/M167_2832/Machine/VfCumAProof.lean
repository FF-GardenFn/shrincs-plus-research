import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

/-!
# `M167_2832` Shape-A Cumulative Split Table Proof (`VfCumAProof.lean`)

Proves `buildCumA_spec` (`CODE_build_cum_a`, 46 insns, `12,586` steps / `20,128` cycles,
writes only `[(0x40000, 0x43470)]`): establishes `CumAInMem t` from `Dp0InMem s ADDR_DP0_A 11 43 418`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def bcumaInit : List (BitVec 32) := sliceCode CODE_build_cum_a 0 15
private def bcumaA    : List (BitVec 32) := sliceCode CODE_build_cum_a 15 13
private def bcumaB    : List (BitVec 32) := sliceCode CODE_build_cum_a 28 17

shrincs_block bcumaSymInit := symRun {} bcumaInit 0x1000#64 20
shrincs_block bcumaSymA    := symRun {} bcumaA    0x1000#64 16
shrincs_block bcumaSymB    := symRun {} bcumaB    0x1000#64 20

private theorem bcumaIndepInit : allPcIndep bcumaInit = true := rfl
private theorem bcumaIndepA    : allPcIndep bcumaA    = true := rfl
private theorem bcumaIndepB    : allPcIndep bcumaB    = true := rfl

theorem cumAVal_lt_2p128 (idx : Nat) (hidx : idx ≤ 838) : cumAVal idx < 2 ^ 128 := by
  have htot : mitmPref 43 41 11 11 418 419 = N_HTX 0 := mitmPref_total 0
  have hmono : ∀ a b, a ≤ b → mitmPref 43 41 11 11 418 a ≤ mitmPref 43 41 11 11 418 b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (by change _ ≤ mitmPref 43 41 11 11 418 _ + _; exact Nat.le_add_right _ _)
  have h128 : N_HTX 0 < 2 ^ 128 := by decide
  have hle : cumAVal idx ≤ mitmPref 43 41 11 11 418 419 := by
    unfold cumAVal
    split_ifs with hev
    · rw [Nat.add_zero]; exact hmono _ _ (by omega)
    · have hstep : mitmPref 43 41 11 11 418 (idx / 2) + mitmCnt0 43 41 11 11 418 (idx / 2) ≤
          mitmPref 43 41 11 11 418 (idx / 2 + 1) := by
        conv_rhs => unfold mitmPref mitmCnt
        omega
      exact le_trans hstep (hmono _ _ (by omega))
  omega

private theorem cumAVal_even (s0 : Nat) : cumAVal (2 * s0) = mitmPref 43 41 11 11 418 s0 := by
  unfold cumAVal; simp [show 2 * s0 / 2 = s0 by omega]

private theorem cumAVal_odd (s0 : Nat) :
    cumAVal (2 * s0 + 1) = mitmPref 43 41 11 11 418 s0 + mitmCnt0 43 41 11 11 418 s0 := by
  unfold cumAVal; simp [show (2 * s0 + 1) / 2 = s0 by omega, show (2 * s0 + 1) % 2 = 1 by omega]

private theorem cumAVal_next_even (s0 : Nat) :
    cumAVal (2 * (s0 + 1)) = cumAVal (2 * s0 + 1) + mitmCnt1 43 41 11 11 418 s0 := by
  rw [cumAVal_even, cumAVal_odd, mitmPref, mitmCnt, Nat.add_assoc]

/-- Single iteration of `bcuma_loop` (`[15..44]`, 30 steps / 48 cycles). -/
private theorem bcuma_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s0 rem : Nat) (hs0 : s0 + (rem + 1) = 419)
    (s : MachineState) (hdp : Dp0InMem s ADDR_DP0_A 11 43 418)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 15))
    (hx10 : s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * s0) % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * s0) / 2 ^ 64))
    (hx13 : s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0))
    (hx14 : s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41))
    (hx15 : s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0)))
    (hx16 : s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (rem + 1))
    (hx31 : s.getReg .x31 = 11#64) :
    ∃ t : MachineState,
      Steps image s 30 48 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rem = 0 then 45 else 15)) ∧
      t.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * (s0 + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * (s0 + 1)) % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * (s0 + 1)) / 2 ^ 64) ∧
      t.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) ∧
      t.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) ∧
      (0 < rem →
        t.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - (s0 + 1))) ∧
        t.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41)) ∧
      t.getReg .x17 = BitVec.ofNat 64 rem ∧
      t.getReg .x31 = 11#64 ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) % 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2) % 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2) / 2 ^ 64) ∧
      RegsPreserved wotsDpClob s t ∧
      MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 48)] s t := by
  have hdp_r1 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ 418 - s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (418 - s0 - 41)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := 418 - s0) (d := 41) (by decide) (by decide) (by omega)
  have hdp_l1 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := s0) (d := 41) (by decide) (by decide) (by omega)
  have hl0_val : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0)) =
      BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by
    simpa only [show 43 - 2 = 41 from rfl] using (hdp 11 le_rfl).2 s0 (by omega)
  have hr0_val : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0))) =
      BitVec.ofNat 64 (dpCnt 43 41 11 0 (418 - s0)) := by
    simpa only [show 43 - 2 = 41 from rfl] using (hdp 11 le_rfl).2 (418 - s0) (by omega)
  have hr1_mul : (if 41 ≤ 418 - s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (418 - s0 - 41)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 (418 - s0)) := by
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 (418 - s0) (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hl1_mul : (if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := by
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 s0 (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hrAtMost : BitVec.ofNat 64 (dpCnt 43 41 11 0 (418 - s0)) + BitVec.ofNat 64 (dpCnt 43 41 11 1 (418 - s0)) =
      BitVec.ofNat 64 (dpAtMost 43 41 11 1 (418 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
  have hdstA0 : ADDR_CUM_A + BitVec.ofNat 64 (32 * s0) + 16#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1)) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 32 * s0 + 16 = 16 * (2 * s0 + 1) by omega]
  have hdstA1 : ADDR_CUM_A + BitVec.ofNat 64 (32 * s0) + 24#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8) := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 32 * s0 + 24 = 16 * (2 * s0 + 1) + 8 by omega]
  have hdstB0 : ADDR_CUM_A + BitVec.ofNat 64 (32 * s0) + 32#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2)) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 32 * s0 + 32 = 16 * (2 * s0 + 2) by omega]
  have hdstB1 : ADDR_CUM_A + BitVec.ofNat 64 (32 * s0) + 40#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2) + 8) := by
    rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 32 * s0 + 40 = 16 * (2 * s0 + 2) + 8 by omega]
  have hcum_toNat : ∀ off < 0x3500, (ADDR_CUM_A + BitVec.ofNat 64 off).toNat = 0x40000 + off := fun off hoff => by
    rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hdp_toNat : ∀ k' sv' d', k' ≤ 11 → sv' ≤ 418 → d' ≤ 41 →
      (ADDR_DP0_A + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv') - BitVec.ofNat 64 (8 * d')).toNat =
        0x10000 + (8192 * k' + 512 + 8 * sv' - 8 * d') := fun k' sv' d' hk' hsv' hd' => by
    rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add,
      show ADDR_DP0_A.toNat = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  -- `[15..27]` bcumaA
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) bcumaA := by
    simpa [bcumaA] using CodeAt.sub hcode 15 13 (by decide)
  have hoblA : bcumaSymA.res.obligs s := by
    simp only [Result.obligs, bcumaSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx10, hx13, hx15, hx16, BitVec.add_zero, hdstA0, hdstA1, and_true]
    refine ⟨accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hdp_toNat 10 (418 - s0) 41 (by decide) (by omega) le_rfl]; unfold MEMORY_BYTES; omega)
        (by rw [hdp_toNat 10 (418 - s0) 41 (by decide) (by omega) le_rfl]; omega),
      accessValid_of_nat _ 8 (by have h := hdp_toNat 11 (418 - s0) 0 (by decide) (by omega) (by decide)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdp_toNat 11 (418 - s0) 0 (by decide) (by omega) (by decide)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega),
      accessValid_of_nat _ 8 (by have h := hdp_toNat 11 s0 0 (by decide) (by omega) (by decide)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdp_toNat 11 s0 0 (by decide) (by omega) (by decide)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega)⟩
  have hstA := symRun_reloc bcumaSymA bcumaIndepA hsubA s hpc hoblA
  set u1 := bcumaSymA.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 28) := by
    simp only [hu1, SymState.toState_pc, bcumaSymA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregA : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x28, .x29, .x30] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 32)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [bcumaSymA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx10, hdstA0, hdstA1] at h1
        rw [hcum_toNat _ (by omega)] at h1; omega))]
  have haccA_eq : cumAVal (2 * s0) + dpCnt 43 41 11 0 s0 * dpAtMost 43 41 11 1 (418 - s0) = cumAVal (2 * s0 + 1) := by
    rw [cumAVal_even, cumAVal_odd]; unfold mitmCnt0; rfl
  have hmacA := u128_mac_eq (acc := cumAVal (2 * s0)) (x := dpCnt 43 41 11 0 s0)
    (y := dpAtMost 43 41 11 1 (418 - s0))
    (lt_trans (dpCnt_zero_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpAtMost_lt_2p63 43 11 1 (418 - s0) (by decide) (by decide) le_rfl) (by decide))
    (by rw [haccA_eq]; exact cumAVal_lt_2p128 (2 * s0 + 1) (by omega))
  rw [haccA_eq] at hmacA
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymA.res, RegFile.get, E.eval, BinOp.eval,
      hx11, hx13, hx15, hx16, hx31, BitVec.add_zero, hl0_val, hr0_val, hdp_r1, hr1_mul, hrAtMost]
    exact hmacA.1
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymA.res, RegFile.get, E.eval, BinOp.eval,
      hx11, hx12, hx13, hx15, hx16, hx31, BitVec.add_zero, hl0_val, hr0_val, hdp_r1, hr1_mul, hrAtMost]
    exact hmacA.2
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (418 - s0)) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymA.res, RegFile.get, E.eval, BinOp.eval,
      hx15, BitVec.add_zero, hr0_val]
  have hu1_slotA0 : u1.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1))) =
      BitVec.ofNat 64 (cumAVal (2 * s0 + 1) % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getMem, bcumaSymA.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hx10, hx11, hx13, hx15, hx16, hx31, BitVec.add_zero, hdstA0, hdstA1,
      show ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1)) ≠ ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8) by
        intro h; have h1 := congrArg BitVec.toNat h; rw [hcum_toNat _ (by omega), hcum_toNat _ (by omega)] at h1; omega,
      ↓reduceIte, hl0_val, hr0_val, hdp_r1, hr1_mul, hrAtMost]
    exact hmacA.1
  have hu1_slotA1 : u1.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8)) =
      BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getMem, bcumaSymA.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hx10, hx11, hx12, hx13, hx15, hx16, hx31, BitVec.add_zero, hdstA1, ↓reduceIte,
      hl0_val, hr0_val, hdp_r1, hr1_mul, hrAtMost]
    exact hmacA.2
  -- `[28..44]` bcumaB
  have hu1_10 : u1.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0) := by rw [hregA .x10 (by decide), hx10]
  have hu1_13 : u1.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) := by rw [hregA .x13 (by decide), hx13]
  have hu1_14 : u1.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregA .x14 (by decide), hx14]
  have hu1_15 : u1.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0)) := by rw [hregA .x15 (by decide), hx15]
  have hu1_16 : u1.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregA .x16 (by decide), hx16]
  have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 (rem + 1) := by rw [hregA .x17 (by decide), hx17]
  have hu1_31 : u1.getReg .x31 = 11#64 := by rw [hregA .x31 (by decide), hx31]
  have hu1_l1 : u1.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64 := by
    rw [hmemA _ (by intro r hr; simp at hr; subst hr; left; rw [hdp_toNat 10 s0 41 (by decide) (by omega) le_rfl]; omega)]
    exact hdp_l1
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) bcumaB := by
    simpa [bcumaB] using CodeAt.sub hcode 28 17 (by decide)
  have hoblB : bcumaSymB.res.obligs u1 := by
    simp only [Result.obligs, bcumaSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu1_10, hu1_14, BitVec.add_zero, hdstB0, hdstB1, and_true]
    refine ⟨accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hdp_toNat 10 s0 41 (by decide) (by omega) le_rfl]; unfold MEMORY_BYTES; omega)
        (by rw [hdp_toNat 10 s0 41 (by decide) (by omega) le_rfl]; omega)⟩
  have hstB := symRun_reloc bcumaSymB bcumaIndepB hsubB u1 hu1pc hoblB
  set t := bcumaSymB.res.st.toState u1 _ with ht
  have hregB : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x29, .x30] u1 t :=
    SymState.regsPreserved (by decide) u1 _
  have hmemB : MemEqOutside [(0x40000 + 32 * s0 + 32, 0x40000 + 32 * s0 + 48)] u1 t := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [ht, SymState.toState_getMem, memEval_eq_of_ne u1 _ a (by
      intro kv hkv; simp only [bcumaSymB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu1_10, hdstB0, hdstB1] at h1
        rw [hcum_toNat _ (by omega)] at h1; omega))]
  have haccB_eq : cumAVal (2 * s0 + 1) + dpCnt 43 41 11 1 s0 * dpCnt 43 41 11 0 (418 - s0) =
      cumAVal (2 * (s0 + 1)) := by rw [cumAVal_next_even]; unfold mitmCnt1 dpAtMost; rfl
  have hmacB := u128_mac_eq (acc := cumAVal (2 * s0 + 1)) (x := dpCnt 43 41 11 1 s0)
    (y := dpCnt 43 41 11 0 (418 - s0))
    (lt_trans (dpCnt_one_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpCnt_zero_lt_2p63 43 11 (418 - s0) (by decide) (by decide) le_rfl) (by decide))
    (by rw [haccB_eq]; exact cumAVal_lt_2p128 (2 * (s0 + 1)) (by omega))
  rw [haccB_eq] at hmacB
  have hcnt_sub : BitVec.ofNat 64 (rem + 1) + (18446744073709551615#64 : Word) = BitVec.ofNat 64 rem := by
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.add_sub_cancel]
  have hsub8 : ∀ n, 8 ≤ n → n < 2 ^ 64 →
      BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := fun n h1 h2 => by
    have h : (18446744073709551608#64 : Word) = signExtend12 (-8#12) := rfl
    rw [h]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt h2, bv_ofNat_toNat_of_lt (by omega),
      show (signExtend12 (-8#12)).toNat = 2 ^ 64 - 8 by decide]
    omega
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if rem = 0 then 45 else 15)) := by
    simp only [ht, SymState.toState_pc, bcumaSymB.res, E.eval, BinOp.eval, CmpOp.eval,
      hu1_17, hcnt_sub]
    by_cases hr0 : rem = 0
    · subst hr0; simp only [show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · have hneT : (BitVec.ofNat 64 rem != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1; omega
      simp only [hr0, hneT, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
  refine ⟨t,
    Steps.of_eq (hstA.trans hstB) (by simp [bcumaSymA.res, bcumaSymB.res]) (by simp [bcumaSymA.res, bcumaSymB.res]),
    htpc,
    by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval, hu1_10]
       rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 32 * s0 + 32 = 32 * (s0 + 1) by omega],
    by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval,
         hu1_6, hu1_11, hu1_14, hu1_31, BitVec.add_zero, hu1_l1, hl1_mul]; exact hmacB.1,
    by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval,
         hu1_6, hu1_11, hu1_12, hu1_14, hu1_31, BitVec.add_zero, hu1_l1, hl1_mul]; exact hmacB.2,
    by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval, hu1_13]
       rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 11 + 512 + 8 * s0 + 8 = 8192 * 11 + 512 + 8 * (s0 + 1) by omega],
    by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval, hu1_14]
       rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 10 + 512 + 8 * s0 + 8 = 8192 * 10 + 512 + 8 * (s0 + 1) by omega],
    fun hrem => ⟨
      by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval, hu1_15]
         rw [BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 11 + 512 + 8 * (418 - s0) - 8 = 8192 * 11 + 512 + 8 * (418 - (s0 + 1)) by omega],
      by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval, hu1_16]
         rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 10 + 512 + 8 * (418 - s0) - 8 = 8192 * 10 + 512 + 8 * (418 - (s0 + 1)) by omega]⟩,
    by simp only [ht, SymState.toState_getReg, bcumaSymB.res, RegFile.get, E.eval, BinOp.eval,
         hu1_17, hcnt_sub],
    by rw [hregB .x31 (by decide), hu1_31],
    by rw [hmemB _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hu1_slotA0,
    by rw [hmemB _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hu1_slotA1,
    by simp only [ht, SymState.toState_getMem, bcumaSymB.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu1_6, hu1_10, hu1_11, hu1_14, hu1_31, BitVec.add_zero, hdstB0, hdstB1,
         show ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2)) ≠ ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2) + 8) by
           intro h; have h1 := congrArg BitVec.toNat h; rw [hcum_toNat _ (by omega), hcum_toNat _ (by omega)] at h1; omega,
         ↓reduceIte, hu1_l1, hl1_mul]
       rw [show 2 * s0 + 2 = 2 * (s0 + 1) by omega]; exact hmacB.1,
    by simp only [ht, SymState.toState_getMem, bcumaSymB.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu1_6, hu1_10, hu1_11, hu1_12, hu1_14, hu1_31, BitVec.add_zero, hdstB1, ↓reduceIte, hu1_l1, hl1_mul]
       rw [show 2 * s0 + 2 = 2 * (s0 + 1) by omega]; exact hmacB.2,
    (hregA.mono (by decide)).trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemB a (by intro r hr; simp at hr; subst hr; omega),
        hmemA a (by intro r hr; simp at hr; subst hr; omega)]⟩

private theorem bcuma_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a) :
    ∀ (rem s0 : Nat) (_hs0 : s0 + (rem + 1) = 419) (s : MachineState),
      Dp0InMem s ADDR_DP0_A 11 43 418 →
      s.pc = base + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0) →
      s.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * s0) % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * s0) / 2 ^ 64) →
      s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) →
      s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0)) →
      s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x17 = BitVec.ofNat 64 (rem + 1) →
      s.getReg .x31 = 11#64 →
      ∃ t : MachineState,
        Steps image s (30 * (rem + 1)) (48 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 45) ∧
        (∀ idx, 2 * s0 + 1 ≤ idx → idx ≤ 838 →
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)) = BitVec.ofNat 64 (cumAVal idx % 2 ^ 64) ∧
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)) = BitVec.ofNat 64 (cumAVal idx / 2 ^ 64)) ∧
        RegsPreserved wotsDpClob s t ∧
        MemEqOutside [(0x40000 + 32 * s0 + 16, 0x43470)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro s0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx31
    obtain ⟨t, hst, htpc, _, _, _, _, _, _, _, _, hA0, hA1, hB0, hB1, hreg, hmem⟩ :=
      bcuma_iter_spec hcode s0 0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx31
    refine ⟨t, Steps.of_eq hst (by omega) (by omega), by simpa using htpc, ?_, hreg,
      fun a ha => hmem a (by intro r hr; simp at hr; subst hr; have := ha _ List.mem_cons_self; omega)⟩
    intro idx h1 h2
    rcases (show idx = 2 * s0 + 1 ∨ idx = 2 * s0 + 2 by omega) with rfl | rfl
    · exact ⟨hA0, hA1⟩
    · exact ⟨hB0, hB1⟩
  | succ rem ih =>
    intro s0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx31
    obtain ⟨u1, hst1, hu1pc, hu1_10, hu1_11, hu1_12, hu1_13, hu1_14, hu1_1516, hu1_17, hu1_31,
            hA0, hA1, hB0, hB1, hreg1, hmem1⟩ :=
      bcuma_iter_spec hcode s0 (rem + 1) hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx31
    rw [if_neg (by omega)] at hu1pc
    obtain ⟨hu1_15, hu1_16⟩ := hu1_1516 (by omega)
    have hdp1 : Dp0InMem u1 ADDR_DP0_A 11 43 418 :=
      hdp.of_memEqOutside hmem1 (by decide) (by decide) (by decide)
        (by intro r hr; simp at hr; subst hr; right; change 0x10000 + 12 * 8192 ≤ _; omega)
    obtain ⟨t, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (s0 + 1) (by omega) u1 hdp1 hu1pc hu1_10 hu1_11 hu1_12 hu1_13 hu1_14 hu1_15 hu1_16 hu1_17 hu1_31
    have hcum_toNat : ∀ off < 0x3500, (ADDR_CUM_A + BitVec.ofNat 64 off).toNat = 0x40000 + off := fun off hoff => by
      rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ?_,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩
    intro idx h1 h2
    by_cases hlt : idx < 2 * (s0 + 1) + 1
    · rcases (show idx = 2 * s0 + 1 ∨ idx = 2 * s0 + 2 by omega) with rfl | rfl
      · exact ⟨by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hA0,
               by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hA1⟩
      · exact ⟨by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hB0,
               by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hB1⟩
    · exact htMem idx (by omega) h2

/-- Complete specification of `CODE_build_cum_a` (`0x1734`, 46 insns). -/
theorem buildCumA_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0InMem s ADDR_DP0_A 11 43 418) :
    ∃ t : MachineState,
      Steps image s 12586 20128 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CumAInMem t ∧
      RegsPreserved wotsDpClob s t ∧
      MemEqOutside [(0x40000, 0x43470)] s t := by
  have hsubInit : CodeAt image base bcumaInit := by simpa [bcumaInit, sliceCode] using CodeAt.sub hcode 0 15 (by decide)
  have hoblInit : bcumaSymInit.res.obligs s := by
    simp [Result.obligs, bcumaSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hstInit := symRun_reloc bcumaSymInit bcumaIndepInit hsubInit s hpc hoblInit
  set u1 := bcumaSymInit.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 15) := by
    simp only [hu1, SymState.toState_pc, bcumaSymInit.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregInit : RegsPreserved wotsDpClob s u1 := SymState.regsPreserved (by decide) s _
  have hmemInit : MemEqOutside [(0x40000, 0x40010)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [bcumaSymInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval] at h1
        first | (change a.toNat = 0x40000 at h1; omega) | (change a.toNat = 0x40008 at h1; omega)))]
  have hdp1 : Dp0InMem u1 ADDR_DP0_A 11 43 418 :=
    hdp.of_memEqOutside hmemInit (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; subst hr; right; decide)
  have hu1_c00 : u1.getMem ADDR_CUM_A = 0#64 := by
    simp only [hu1, SymState.toState_getMem, bcumaSymInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
      show ADDR_CUM_A ≠ 262152#64 by decide, show ADDR_CUM_A = 262144#64 from rfl, ↓reduceIte]
  have hu1_c01 : u1.getMem (ADDR_CUM_A + 8#64) = 0#64 := by
    simp only [hu1, SymState.toState_getMem, bcumaSymInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
      show ADDR_CUM_A + 8#64 = 262152#64 from rfl, ↓reduceIte]
  obtain ⟨u2, hstL, hu2pc, hu2Mem, hregL, hmemL⟩ :=
    bcuma_loop_spec hcode 418 0 (by decide) u1 hdp1 hu1pc
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, bcumaSymInit.res, RegFile.get, E.eval, BinOp.eval])
  have hret := Steps.of_ret hcode 45 rfl u2 hu2pc
  have hregAll : RegsPreserved wotsDpClob s u2 := hregInit.trans hregL (fun _ h => h) (fun _ h => h)
  refine ⟨u2.setPC (u2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstInit.trans (hstL.trans hret))
      (by simp [bcumaSymInit.res]) (by simp [bcumaSymInit.res]),
    by change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    ?_,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [MachineState.getMem_setPC,
        hmemL a (by intro r hr; simp at hr; subst hr; omega),
        hmemInit a (by intro r hr; simp at hr; subst hr; omega)]⟩
  intro idx hidx
  cases idx with
  | zero =>
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, Nat.mul_zero, Nat.zero_add,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      hmemL _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmemL _ (by intro r hr; simp at hr; subst hr; left; decide),
      hu1_c00, hu1_c01]
    exact ⟨rfl, rfl⟩
  | succ idx' =>
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC]
    exact hu2Mem (idx' + 1) (by omega) hidx

end ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
