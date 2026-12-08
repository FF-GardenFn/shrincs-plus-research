import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

/-!
# `M167_2832` `build_cum_a` Specification (`SgWotsCumAProof.lean`)

Proves `buildCumA_spec` (`CODE_build_cum_a`, 46 insns) building `CumATableAt` at `ADDR_CUM_A = 0x40000`
from `Dp0TableAt s ADDR_DP0_A 11 43 418`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def bcaInit : List (BitVec 32) := CODE_build_cum_a.take 15
private def bcaMul0 : List (BitVec 32) := (CODE_build_cum_a.drop 15).take 7
private def bcaAcc0 : List (BitVec 32) := (CODE_build_cum_a.drop 22).take 6
private def bcaMul1 : List (BitVec 32) := (CODE_build_cum_a.drop 28).take 4
private def bcaAcc1a : List (BitVec 32) := (CODE_build_cum_a.drop 32).take 6
private def bcaAcc1b : List (BitVec 32) := (CODE_build_cum_a.drop 38).take 7

shrincs_block bcaInitSym := symRun {} bcaInit 0x1000#64 20
shrincs_block bcaMul0Sym := symRun {} bcaMul0 0x1000#64 10
shrincs_block bcaAcc0Sym := symRun {} bcaAcc0 0x1000#64 10
shrincs_block bcaMul1Sym := symRun {} bcaMul1 0x1000#64 8
shrincs_block bcaAcc1aSym := symRun {} bcaAcc1a 0x1000#64 10
shrincs_block bcaAcc1bSym := symRun {} bcaAcc1b 0x1000#64 10

private theorem bcaIndepInit : allPcIndep bcaInit = true := rfl
private theorem bcaIndepMul0 : allPcIndep bcaMul0 = true := rfl
private theorem bcaIndepAcc0 : allPcIndep bcaAcc0 = true := rfl
private theorem bcaIndepMul1 : allPcIndep bcaMul1 = true := rfl
private theorem bcaIndepAcc1a : allPcIndep bcaAcc1a = true := rfl
private theorem bcaIndepAcc1b : allPcIndep bcaAcc1b = true := rfl

def buildCumAClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem buildCumAClob_sub_callerClob : ∀ r, r ∈ buildCumAClob → r ∈ callerClob := by decide

private def bcaMul0Clob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30]
private def bcaAcc0Clob : List Reg := [.x11, .x12, .x29]
private def bcaMul1Clob : List Reg := [.x5, .x29, .x30]
private def bcaAcc1bClob : List Reg := [.x10, .x13, .x14, .x15, .x16, .x17]

private theorem bcaPresInit : regFilePreserved buildCumAClob bcaInitSym.res.st.regs = true := rfl
private theorem bcaPresMul0 : regFilePreserved bcaMul0Clob   bcaMul0Sym.res.st.regs = true := rfl
private theorem bcaPresAcc0 : regFilePreserved bcaAcc0Clob   bcaAcc0Sym.res.st.regs = true := rfl
private theorem bcaPresMul1 : regFilePreserved bcaMul1Clob   bcaMul1Sym.res.st.regs = true := rfl
private theorem bcaPresAcc1a : regFilePreserved bcaAcc0Clob  bcaAcc1aSym.res.st.regs = true := rfl
private theorem bcaPresAcc1b : regFilePreserved bcaAcc1bClob bcaAcc1bSym.res.st.regs = true := rfl

private theorem bcaMemMul0 : bcaMul0Sym.res.st.mem = [] := rfl
private theorem bcaMemMul1 : bcaMul1Sym.res.st.mem = [] := rfl
private theorem bcaMemAcc1b : bcaAcc1bSym.res.st.mem = [] := rfl

/-- Exact 128-bit add step on bare words: `(accLo, accHi) + (plo, phi)` matching RV64 `add`/`sltu`/`add`/`add`. -/
private theorem u128_add_words {acc x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (htot : acc + x * y < 2 ^ 128) :
    let plo := BitVec.ofNat 64 x * BitVec.ofNat 64 y
    let phi := rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)
    let lo' := BitVec.ofNat 64 acc + plo
    lo' = BitVec.ofNat 64 (acc + x * y) ∧
    BitVec.ofNat 64 (acc / 2 ^ 64) + phi + (if BitVec.ult lo' plo then 1#64 else 0#64) =
      BitVec.ofNat 64 ((acc + x * y) / 2 ^ 64) :=
  u128_add_mul hx hy htot

/-- First half of one `bcuma_loop` iteration (`15..27`): computes & stores `CUM_A[2*s0 + 1]`. -/
private theorem bcuma_half0 {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (r' s0 : Nat) (hs0r : s0 + (r' + 1) = 419)
    (s : MachineState)
    (hpc : s.pc = base + 0x3c#64)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 418)
    (h10 : s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0 / 2 ^ 64))
    (h13 : s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0))
    (h15 : s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0)))
    (h16 : s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41))
    (h31 : s.getReg .x31 = 11#64) :
    ∃ s2 : MachineState,
      Steps image s 13 22 s2 ∧
      s2.pc = base + 0x70#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x28, .x29, .x30] s s2 ∧
      MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 32)] s s2 ∧
      s2.getReg .x6  = BitVec.ofNat 64 (dpCnt 43 41 11 0 (418 - s0)) ∧
      s2.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1)) ∧
      s2.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) ∧
      s2.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1)) ∧
      s2.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) := by
  set s1_idx := 418 - s0
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have ha10_nat : (s.getReg .x10).toNat = 0x40000 + 32 * s0 := by
    rw [h10, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  have ha10_16 : (s.getReg .x10 + 16#64).toNat = 0x40000 + 32 * s0 + 16 := by
    rw [BitVec.toNat_add, ha10_nat, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha10_24 : (s.getReg .x10 + 24#64).toNat = 0x40000 + 32 * s0 + 24 := by
    rw [BitVec.toNat_add, ha10_nat, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha13_nat : (s.getReg .x13).toNat = 0x10000 + (8192 * 11 + 512 + 8 * s0) := by
    rw [h13, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
  have ha15_nat : (s.getReg .x15).toNat = 0x10000 + (8192 * 11 + 512 + 8 * s1_idx) := by
    rw [h15, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
  have ha16_eq : s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s1_idx - 8 * 41) := by
    rw [h16, add_sub_assoc]; congr 1
    have h := bv_ofNat_add (a := 8192 * 10 + 512 + 8 * s1_idx - 8 * 41) (b := 8 * 41)
    rw [show 8192 * 10 + 512 + 8 * s1_idx - 8 * 41 + 8 * 41 = 8192 * 10 + 512 + 8 * s1_idx by omega] at h
    rw [← h]; abel
  have ha16_nat : (s.getReg .x16).toNat = 0x10000 + (8192 * 10 + 512 + 8 * s1_idx - 8 * 41) := by
    rw [ha16_eq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
  have hl0_val : s.getMem (s.getReg .x13) = BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by
    rw [h13]; exact (hdp 11 le_rfl).2 s0 (by unfold dp0RowLen; omega)
  have hr0_val : s.getMem (s.getReg .x15) = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by
    rw [h15]; exact (hdp 11 le_rfl).2 s1_idx (by unfold dp0RowLen; omega)
  have hr1_raw : s.getMem (s.getReg .x16) =
      if 41 ≤ s1_idx then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s1_idx - 41)) else 0#64 := by
    rw [h16]; exact (hdp 10 (by decide)).read_sub (by unfold dp0RowLen; omega) (by decide)
  have hr1_mul : s.getMem (s.getReg .x16) * 11#64 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s1_idx) := by
    rw [hr1_raw, dpCnt_one_eq 43 41 (by decide) 11 s1_idx]
    split_ifs with h41
    · apply BitVec.eq_of_toNat_eq
      have hlt1 : dpCnt 43 41 10 0 (s1_idx - 41) < 2 ^ 63 :=
        dpCnt_zero_lt_pow63 (w := 43) (k := 10) (s := s1_idx - 41) (by decide) (by decide) (by decide)
      have hlt2 : 11 * dpCnt 43 41 10 0 (s1_idx - 41) < 2 ^ 63 := by
        have h := dpCnt_one_lt_pow63 (w := 43) (k := 11) (s := s1_idx) (by decide) (by decide) (by decide)
        rwa [show 43 - 2 = 41 from rfl, dpCnt_one_eq 43 41 (by decide) 11 s1_idx, if_pos h41] at h
      rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (11#64 : Word).toNat = 11 from rfl,
        show 11 - 1 = 10 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    · simp
  have hr01_val : s.getMem (s.getReg .x15) + s.getMem (s.getReg .x16) * 11#64 =
      BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := by
    rw [hr0_val, hr1_mul, bv_ofNat_add]; rfl
  have hpref_next_lt : mitmPref 43 41 11 11 418 (s0 + 1) < 2 ^ 128 :=
    lt_of_le_of_lt (mitmPref_le_total 0 (by show s0 + 1 ≤ 418 + 1; omega)) (nhtx_lt_pow128 0)
  have hmid_lt : mitmPref 43 41 11 11 418 s0 + mitmCnt0 43 41 11 11 418 s0 < 2 ^ 128 := by
    rw [mitmPref, mitmCnt] at hpref_next_lt; omega
  have hblkM0 := symRun_reloc bcaMul0Sym bcaIndepMul0 (CodeAt.sub hcode 15 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bcaMul0Sym.res, Oblig.holds, Addr.eval, E.eval]
        refine ⟨?_, ?_, ?_⟩
        · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega)
        · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega)
        · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega))
  set s1 := bcaMul0Sym.res.st.toState s (bcaMul0Sym.res.pc.eval s + ((base + 0x3c#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x58#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaMul0Sym.res, E.eval]
    exact bv_reloc_off base 0x3c#64 0x101c#64 0x58#64 (by decide)
  have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bcaMemMul0 s _
  have hs1_pres : RegsPreserved bcaMul0Clob s s1 := regsPreserved_of_sym bcaPresMul0 s _
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [bcaMul0Sym.res, RegFile.get, E.eval, Addr.eval]
    exact hr0_val
  have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) * BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [bcaMul0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [h31, hl0_val, hr01_val]
  have hs1_30 : s1.getReg .x30 = rv64_mulhu (BitVec.ofNat 64 (dpCnt 43 41 11 0 s0)) (BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaMul0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [h31, hl0_val, hr01_val]
  have hs1_10 : s1.getReg .x10 = s.getReg .x10 := hs1_pres .x10 (by simp [bcaMul0Clob])
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0) := (hs1_pres .x11 (by simp [bcaMul0Clob])).trans h11
  have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0 / 2 ^ 64) := (hs1_pres .x12 (by simp [bcaMul0Clob])).trans h12
  have hblkA0 := symRun_reloc bcaAcc0Sym bcaIndepAcc0 (CodeAt.sub hcode 22 6 (by decide)) s1 hs1_pc
    (by dsimp only [Result.obligs, Oblig.all, bcaAcc0Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_10]
        exact ⟨accessValid_of_align8 (by rw [ha10_24]; omega) (by rw [ha10_24]; omega),
               accessValid_of_align8 (by rw [ha10_16]; omega) (by rw [ha10_16]; omega)⟩)
  set s2 := bcaAcc0Sym.res.st.toState s1 (bcaAcc0Sym.res.pc.eval s1 + ((base + 0x58#64) - 0x1000#64))
  have hs2_pc : s2.pc = base + 0x70#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaAcc0Sym.res, E.eval]
    exact bv_reloc_off base 0x58#64 0x1018#64 0x70#64 (by decide)
  have hs2_pres : RegsPreserved bcaAcc0Clob s1 s2 := regsPreserved_of_sym bcaPresAcc0 s1 _
  have hs2_mem1 : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 32)] s1 s2 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bcaAcc0Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs1_10]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [ha10_24] at h; omega)
    · dsimp only [Addr.eval, E.eval]; rw [hs1_10]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [ha10_16] at h; omega)
  have hmul0 := u128_add_words (acc := mitmPref 43 41 11 11 418 s0)
    (x := dpCnt 43 41 11 0 s0) (y := dpAtMost 43 41 11 1 s1_idx)
    (lt_trans (dpCnt_zero_lt_pow63 (by decide) (by decide) (by decide)) (by decide))
    (lt_trans (dpAtMost_lt_pow63 (by decide) (by decide) (by decide)) (by decide))
    (by simpa [mitmCnt0, s1_idx] using hmid_lt)
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaAcc0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs1_11, hs1_29, cumAVal_odd]; exact hmul0.1
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) := by
    rw [SymState.toState_getReg]
    change s1.getReg .x12 + s1.getReg .x30 +
      (if BitVec.ult (s1.getReg .x11 + s1.getReg .x29) (s1.getReg .x29) then 1#64 else 0#64) = _
    rw [hs1_11, hs1_12, hs1_29, hs1_30, cumAVal_odd]
    exact hmul0.2
  have hs2_get_odd :
      s2.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1)) ∧
      s2.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) := by
    constructor
    · rw [SymState.toState_getMem]; dsimp only [bcaAcc0Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_10]; intro heq
                                have h := congrArg BitVec.toNat heq; rw [ha10_24, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at h
                                simp [ADDR_CUM_A] at h; omega),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]
                                conv_rhs => rw [hs1_10, h10, BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
                                apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega)]
      exact hs2_11
    · rw [SymState.toState_getMem]; dsimp only [bcaAcc0Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]
                                conv_rhs => rw [hs1_10, h10, BitVec.add_assoc, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
                                apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega)]
      exact hs2_12
  exact ⟨s2, Steps.of_eq (hblkM0.trans hblkA0) rfl rfl, hs2_pc,
    (hs1_pres.sgWeaken (by decide)).sgComp (hs2_pres.sgWeaken (by decide)),
    (sgMemEq_nil_weaken hs1_mem).trans hs2_mem1,
    (hs2_pres .x6 (by simp [bcaAcc0Clob])).trans hs1_6,
    hs2_11, hs2_12, hs2_get_odd.1, hs2_get_odd.2⟩

/-- Second half (part A, `28..37`): computes & stores `CUM_A[2*s0 + 2]`. -/
private theorem bcuma_half1a {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (r' s0 : Nat) (hs0r : s0 + (r' + 1) = 419)
    (s2 : MachineState)
    (hpc : s2.pc = base + 0x70#64)
    (hdp : Dp0TableAt s2 ADDR_DP0_A 11 43 418)
    (h6  : s2.getReg .x6  = BitVec.ofNat 64 (dpCnt 43 41 11 0 (418 - s0)))
    (h10 : s2.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0))
    (h11 : s2.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1)))
    (h12 : s2.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64))
    (h14 : s2.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41))
    (h31 : s2.getReg .x31 = 11#64) :
    ∃ s4a : MachineState,
      Steps image s2 10 19 s4a ∧
      s4a.pc = base + 0x98#64 ∧
      RegsPreserved [.x5, .x11, .x12, .x29, .x30] s2 s4a ∧
      MemEqOutside [(0x40000 + 32 * s0 + 32, 0x40000 + 32 * s0 + 48)] s2 s4a ∧
      s4a.getReg .x11 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 (s0 + 1)) ∧
      s4a.getReg .x12 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 (s0 + 1) / 2 ^ 64) ∧
      s4a.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2)) ∧
      s4a.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2) / 2 ^ 64) := by
  set s1_idx := 418 - s0
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have ha10_nat : (s2.getReg .x10).toNat = 0x40000 + 32 * s0 := by
    rw [h10, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  have ha10_32 : (s2.getReg .x10 + 32#64).toNat = 0x40000 + 32 * s0 + 32 := by
    rw [BitVec.toNat_add, ha10_nat, show (32#64 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha10_40 : (s2.getReg .x10 + 40#64).toNat = 0x40000 + 32 * s0 + 40 := by
    rw [BitVec.toNat_add, ha10_nat, show (40#64 : Word).toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha14_eq : s2.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0 - 8 * 41) := by
    rw [h14, add_sub_assoc]; congr 1
    have h := bv_ofNat_add (a := 8192 * 10 + 512 + 8 * s0 - 8 * 41) (b := 8 * 41)
    rw [show 8192 * 10 + 512 + 8 * s0 - 8 * 41 + 8 * 41 = 8192 * 10 + 512 + 8 * s0 by omega] at h
    rw [← h]; abel
  have ha14_nat : (s2.getReg .x14).toNat = 0x10000 + (8192 * 10 + 512 + 8 * s0 - 8 * 41) := by
    rw [ha14_eq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
  have hl1_raw : s2.getMem (s2.getReg .x14) =
      if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64 := by
    rw [h14]; exact (hdp 10 (by decide)).read_sub (by unfold dp0RowLen; omega) (by decide)
  have hl1_mul : s2.getMem (s2.getReg .x14) * 11#64 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := by
    rw [hl1_raw, dpCnt_one_eq 43 41 (by decide) 11 s0]
    split_ifs with h41
    · apply BitVec.eq_of_toNat_eq
      have hlt1 : dpCnt 43 41 10 0 (s0 - 41) < 2 ^ 63 :=
        dpCnt_zero_lt_pow63 (w := 43) (k := 10) (s := s0 - 41) (by decide) (by decide) (by decide)
      have hlt2 : 11 * dpCnt 43 41 10 0 (s0 - 41) < 2 ^ 63 := by
        have h := dpCnt_one_lt_pow63 (w := 43) (k := 11) (s := s0) (by decide) (by decide) (by decide)
        rwa [show 43 - 2 = 41 from rfl, dpCnt_one_eq 43 41 (by decide) 11 s0, if_pos h41] at h
      rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (11#64 : Word).toNat = 11 from rfl,
        show 11 - 1 = 10 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    · simp
  have hpref_next_lt : mitmPref 43 41 11 11 418 (s0 + 1) < 2 ^ 128 :=
    lt_of_le_of_lt (mitmPref_le_total 0 (by show s0 + 1 ≤ 418 + 1; omega)) (nhtx_lt_pow128 0)
  have hblkM1 := symRun_reloc bcaMul1Sym bcaIndepMul1 (CodeAt.sub hcode 28 4 (by decide)) s2 hpc
    (by dsimp only [Result.obligs, Oblig.all, bcaMul1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega))
  set s3 := bcaMul1Sym.res.st.toState s2 (bcaMul1Sym.res.pc.eval s2 + ((base + 0x70#64) - 0x1000#64))
  have hs3_pc : s3.pc = base + 0x80#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaMul1Sym.res, E.eval]
    exact bv_reloc_off base 0x70#64 0x1010#64 0x80#64 (by decide)
  have hs3_mem : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty bcaMemMul1 s2 _
  have hs3_pres : RegsPreserved bcaMul1Clob s2 s3 := regsPreserved_of_sym bcaPresMul1 s2 _
  have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) * BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [bcaMul1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [h31, h6, hl1_mul]
  have hs3_30 : s3.getReg .x30 = rv64_mulhu (BitVec.ofNat 64 (dpCnt 43 41 11 1 s0)) (BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaMul1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [h31, h6, hl1_mul]
  have hs3_10 : s3.getReg .x10 = s2.getReg .x10 := hs3_pres .x10 (by simp [bcaMul1Clob])
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1)) := (hs3_pres .x11 (by simp [bcaMul1Clob])).trans h11
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) := (hs3_pres .x12 (by simp [bcaMul1Clob])).trans h12
  have hblkA1a := symRun_reloc bcaAcc1aSym bcaIndepAcc1a (CodeAt.sub hcode 32 6 (by decide)) s3 hs3_pc
    (by dsimp only [Result.obligs, Oblig.all, bcaAcc1aSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs3_10]
        exact ⟨accessValid_of_align8 (by rw [ha10_40]; omega) (by rw [ha10_40]; omega),
               accessValid_of_align8 (by rw [ha10_32]; omega) (by rw [ha10_32]; omega)⟩)
  set s4a := bcaAcc1aSym.res.st.toState s3 (bcaAcc1aSym.res.pc.eval s3 + ((base + 0x80#64) - 0x1000#64))
  have hs4a_pc : s4a.pc = base + 0x98#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaAcc1aSym.res, E.eval]
    exact bv_reloc_off base 0x80#64 0x1018#64 0x98#64 (by decide)
  have hs4a_mem3 : MemEqOutside [(0x40000 + 32 * s0 + 32, 0x40000 + 32 * s0 + 48)] s3 s4a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bcaAcc1aSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs3_10]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [ha10_40] at h; omega)
    · dsimp only [Addr.eval, E.eval]; rw [hs3_10]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [ha10_32] at h; omega)
  have hcum_next : cumAVal (2 * s0 + 1) + dpCnt 43 41 11 1 s0 * dpCnt 43 41 11 0 s1_idx =
      mitmPref 43 41 11 11 418 (s0 + 1) := by
    rw [cumAVal_odd, mitmPref, mitmCnt, mitmCnt1, dpAtMost]; simp [s1_idx]; omega
  have hmul1 := u128_add_words (acc := cumAVal (2 * s0 + 1))
    (x := dpCnt 43 41 11 1 s0) (y := dpCnt 43 41 11 0 s1_idx)
    (lt_trans (dpCnt_one_lt_pow63 (by decide) (by decide) (by decide)) (by decide))
    (lt_trans (dpCnt_zero_lt_pow63 (by decide) (by decide) (by decide)) (by decide))
    (by omega)
  have hs4a_11 : s4a.getReg .x11 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 (s0 + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaAcc1aSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs3_11, hs3_29, ← hcum_next]; exact hmul1.1
  have hs4a_12 : s4a.getReg .x12 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 (s0 + 1) / 2 ^ 64) := by
    rw [SymState.toState_getReg]
    change s3.getReg .x12 + s3.getReg .x30 +
      (if BitVec.ult (s3.getReg .x11 + s3.getReg .x29) (s3.getReg .x29) then 1#64 else 0#64) = _
    rw [hs3_11, hs3_12, hs3_29, hs3_30, ← hcum_next]
    exact hmul1.2
  have hs4a_get_even :
      s4a.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2)) ∧
      s4a.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2) / 2 ^ 64) := by
    rw [show 2 * s0 + 2 = 2 * (s0 + 1) by omega, cumAVal_even]
    constructor
    · rw [SymState.toState_getMem]; dsimp only [bcaAcc1aSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs3_10]; intro heq
                                have h := congrArg BitVec.toNat heq; rw [ha10_40, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at h
                                simp [ADDR_CUM_A] at h; omega),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]
                                conv_rhs => rw [hs3_10, h10, BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
                                apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega)]
      exact hs4a_11
    · rw [SymState.toState_getMem]; dsimp only [bcaAcc1aSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]
                                conv_rhs => rw [hs3_10, h10, BitVec.add_assoc, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, bv_ofNat_add]
                                apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega)]
      exact hs4a_12
  exact ⟨s4a, Steps.of_eq (hblkM1.trans hblkA1a) rfl rfl, hs4a_pc,
    (hs3_pres.sgWeaken (by decide)).sgComp ((regsPreserved_of_sym bcaPresAcc1a s3 _).sgWeaken (by decide)),
    (sgMemEq_nil_weaken hs3_mem).trans hs4a_mem3,
    hs4a_11, hs4a_12, hs4a_get_even.1, hs4a_get_even.2⟩

/-- Second half (part B, `38..44`): pointer updates + `bnez`. -/
private theorem bcuma_half1b {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (r' s0 : Nat) (hs0r : s0 + (r' + 1) = 419)
    (s4a : MachineState)
    (hpc : s4a.pc = base + 0x98#64)
    (h10 : s4a.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0))
    (h13 : s4a.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0))
    (h14 : s4a.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41))
    (h15 : s4a.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0)))
    (h16 : s4a.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41))
    (h17 : s4a.getReg .x17 = BitVec.ofNat 64 (r' + 1)) :
    ∃ s4 : MachineState,
      Steps image s4a 7 7 s4 ∧
      s4.pc = (if r' = 0 then base + 0xb4#64 else base + 0x3c#64) ∧
      RegsPreserved bcaAcc1bClob s4a s4 ∧
      MemEqOutside [] s4a s4 ∧
      s4.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * (s0 + 1)) ∧
      s4.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) ∧
      s4.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) ∧
      (0 < r' → s4.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - (s0 + 1)))) ∧
      (0 < r' → s4.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41)) ∧
      s4.getReg .x17 = BitVec.ofNat 64 r' := by
  have hblk := symRun_reloc bcaAcc1bSym bcaIndepAcc1b (CodeAt.sub hcode 38 7 (by decide)) s4a hpc (by trivial)
  set s4 := bcaAcc1bSym.res.st.toState s4a (bcaAcc1bSym.res.pc.eval s4a + ((base + 0x98#64) - 0x1000#64))
  have h17_next : s4a.getReg .x17 + (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 r' := by
    rw [h17, show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub (by omega) (by omega)]; simp
  have hs4_pc : s4.pc = (if r' = 0 then base + 0xb4#64 else base + 0x3c#64) := by
    rw [SymState.toState_pc]; dsimp only [bcaAcc1bSym.res]
    cases r' with
    | zero =>
      simp only [↓reduceIte]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h17_next]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x98#64 0x101c#64 0xb4#64 (by decide)
    | succ r'' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h17_next]
                              simp only [bne_iff_ne, ne_eq]
                              intro h; have := congrArg BitVec.toNat h
                              rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x98#64 0xfa4#64 0x3c#64 (by decide)
  have hs4_10 : s4.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * (s0 + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaAcc1bSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h10, BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs4_13 : s4.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaAcc1bSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h13, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs4_14 : s4.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) := by
    rw [SymState.toState_getReg]; dsimp only [bcaAcc1bSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h14, sub_add_eq_add_sub, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    apply congrArg (· - BitVec.ofNat 64 (8 * 41)); apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs4_15 : 0 < r' → s4.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - (s0 + 1))) := by
    intro hr'
    rw [SymState.toState_getReg]; dsimp only [bcaAcc1bSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h15, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub (by omega) (by omega)]
    apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs4_16 : 0 < r' → s4.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41) := by
    intro hr'
    rw [SymState.toState_getReg]; dsimp only [bcaAcc1bSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h16, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
      ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
    apply congrArg (· - BitVec.ofNat 64 (8 * 41)); apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs4_17 : s4.getReg .x17 = BitVec.ofNat 64 r' := by
    rw [SymState.toState_getReg]; dsimp only [bcaAcc1bSym.res, RegFile.get, E.eval, BinOp.eval]; exact h17_next
  exact ⟨s4, Steps.of_eq hblk rfl rfl, hs4_pc, regsPreserved_of_sym bcaPresAcc1b s4a _,
    memEqOutside_of_sym_empty bcaMemAcc1b s4a _, hs4_10, hs4_13, hs4_14, hs4_15, hs4_16, hs4_17⟩

/-- One iteration of `bcuma_loop` (indices `15..44`), composing `bcuma_half0`, `bcuma_half1a`, `bcuma_half1b`. -/
private theorem bcuma_step {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (r' s0 : Nat) (hs0r : s0 + (r' + 1) = 419)
    (s : MachineState)
    (hpc : s.pc = base + 0x3c#64)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 418)
    (h10 : s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0 / 2 ^ 64))
    (h13 : s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0))
    (h14 : s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41))
    (h15 : s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0)))
    (h16 : s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (r' + 1))
    (h31 : s.getReg .x31 = 11#64) :
    ∃ s4 : MachineState,
      Steps image s 30 48 s4 ∧
      s4.pc = (if r' = 0 then base + 0xb4#64 else base + 0x3c#64) ∧
      RegsPreserved buildCumAClob s s4 ∧
      MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 48)] s s4 ∧
      s4.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * (s0 + 1)) ∧
      s4.getReg .x11 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 (s0 + 1)) ∧
      s4.getReg .x12 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 (s0 + 1) / 2 ^ 64) ∧
      s4.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) ∧
      s4.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) ∧
      (0 < r' → s4.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - (s0 + 1)))) ∧
      (0 < r' → s4.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41)) ∧
      s4.getReg .x17 = BitVec.ofNat 64 r' ∧
      s4.getReg .x31 = 11#64 ∧
      s4.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1)) ∧
      s4.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 1) / 2 ^ 64) ∧
      s4.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2))) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2)) ∧
      s4.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 2) + 8)) = BitVec.ofNat 64 (cumAVal (2 * s0 + 2) / 2 ^ 64) := by
  obtain ⟨s2, hst0, hs2_pc, hs2_pr, hs2_m, hs2_6, hs2_11, hs2_12, hs2_odd0, hs2_odd8⟩ :=
    bcuma_half0 hcode r' s0 hs0r s hpc hdp h10 h11 h12 h13 h15 h16 h31
  have hs2_dp : Dp0TableAt s2 ADDR_DP0_A 11 43 418 :=
    hdp.of_memEqOutside hs2_m le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_A]; omega)
  obtain ⟨s4a, hst1a, hs4a_pc, hs4a_pr, hs4a_m, hs4a_11, hs4a_12, hs4a_even0, hs4a_even8⟩ :=
    bcuma_half1a hcode r' s0 hs0r s2 hs2_pc hs2_dp hs2_6
      ((hs2_pr .x10 (by decide)).trans h10) hs2_11 hs2_12
      ((hs2_pr .x14 (by decide)).trans h14) ((hs2_pr .x31 (by decide)).trans h31)
  have hpr01a : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x28, .x29, .x30] s s4a :=
    hs2_pr.sgComp (hs4a_pr.sgWeaken (by decide))
  obtain ⟨s4, hst1b, hs4_pc, hs4_pr, hs4_m, hs4_10, hs4_13, hs4_14, hs4_15, hs4_16, hs4_17⟩ :=
    bcuma_half1b hcode r' s0 hs0r s4a hs4a_pc
      ((hpr01a .x10 (by decide)).trans h10) ((hpr01a .x13 (by decide)).trans h13)
      ((hpr01a .x14 (by decide)).trans h14) ((hpr01a .x15 (by decide)).trans h15)
      ((hpr01a .x16 (by decide)).trans h16) ((hpr01a .x17 (by decide)).trans h17)
  have hm0 : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 48)] s s2 :=
    hs2_m.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                       exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
  have hm1a : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 48)] s2 s4a :=
    hs4a_m.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                        exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
  have hm1b : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x40000 + 32 * s0 + 48)] s4a s4 :=
    sgMemEq_nil_weaken hs4_m
  have h0 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1))).toNat = 0x40000 + 32 * s0 + 16 := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  have h8 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * (2 * s0 + 1) + 8)).toNat = 0x40000 + 32 * s0 + 24 := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  exact ⟨s4, Steps.of_eq ((hst0.trans hst1a).trans hst1b) rfl rfl, hs4_pc,
    (hpr01a.sgWeaken (by decide)).sgComp (hs4_pr.sgWeaken (by decide)),
    (hm0.trans hm1a).trans hm1b,
    hs4_10, (hs4_pr .x11 (by decide)).trans hs4a_11, (hs4_pr .x12 (by decide)).trans hs4a_12,
    hs4_13, hs4_14, hs4_15, hs4_16, hs4_17,
    ((hs4_pr .x31 (by decide)).trans (hpr01a .x31 (by decide))).trans h31,
    ((hs4_m _ (by simp)).trans (hs4a_m _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [h0]; omega))).trans hs2_odd0,
    ((hs4_m _ (by simp)).trans (hs4a_m _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [h8]; omega))).trans hs2_odd8,
    (hs4_m _ (by simp)).trans hs4a_even0, (hs4_m _ (by simp)).trans hs4a_even8⟩

/-- Inner loop `bcuma_loop` (indices `15..44`) writing `CUM_A[2*s0 + 1 .. 838]`. -/
private theorem bcuma_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a) :
    ∀ (rem s0 : Nat), s0 + rem = 419 → 0 < rem →
    ∀ (s : MachineState),
      s.pc = base + 0x3c#64 →
      Dp0TableAt s ADDR_DP0_A 11 43 418 →
      s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (32 * s0) →
      s.getReg .x11 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0) →
      s.getReg .x12 = BitVec.ofNat 64 (mitmPref 43 41 11 11 418 s0 / 2 ^ 64) →
      s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) →
      s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (418 - s0)) →
      s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (418 - s0)) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x17 = BitVec.ofNat 64 rem →
      s.getReg .x31 = 11#64 →
      ∃ t : MachineState,
        Steps image s (30 * rem) (48 * rem) t ∧
        t.pc = base + 0xb4#64 ∧
        RegsPreserved buildCumAClob s t ∧
        MemEqOutside [(0x40000 + 32 * s0 + 16, 0x43470)] s t ∧
        ∀ idx, 2 * s0 + 1 ≤ idx → idx ≤ 838 →
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)) = BitVec.ofNat 64 (cumAVal idx) ∧
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)) = BitVec.ofNat 64 (cumAVal idx / 2 ^ 64) := by
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ r' ih =>
    intro s0 hs0r _ s hpc hdp h10 h11 h12 h13 h14 h15 h16 h17 h31
    obtain ⟨s4, hsteps_iter, hs4_pc, hs4_pres, hs4_mem_iter, hs4_10, hs4_11, hs4_12, hs4_13, hs4_14, hs4_15, hs4_16, hs4_17, hs4_31,
      hs4_odd0, hs4_odd8, hs4_even0, hs4_even8⟩ :=
      bcuma_step hcode r' s0 hs0r s hpc hdp h10 h11 h12 h13 h14 h15 h16 h17 h31
    cases r' with
    | zero =>
      simp only [↓reduceIte] at hs4_pc
      refine ⟨s4, hsteps_iter, hs4_pc, hs4_pres, ?_, ?_⟩
      · exact hs4_mem_iter.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                        exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
      · intro idx hlo hhi
        have hcases : idx = 2 * s0 + 1 ∨ idx = 2 * s0 + 2 := by omega
        rcases hcases with rfl | rfl
        · exact ⟨hs4_odd0, hs4_odd8⟩
        · exact ⟨hs4_even0, hs4_even8⟩
    | succ r'' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hs4_pc
      have hs4_dp : Dp0TableAt s4 ADDR_DP0_A 11 43 418 :=
        hdp.of_memEqOutside hs4_mem_iter le_rfl (by decide) (by decide)
          (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_A]; omega)
      obtain ⟨t, hstepsR, htpc, htpres, htmem, htget⟩ :=
        ih (s0 + 1) (by omega) (by omega) s4 hs4_pc hs4_dp hs4_10 hs4_11 hs4_12 hs4_13 hs4_14
          (hs4_15 (by omega)) (hs4_16 (by omega)) hs4_17 hs4_31
      have hmem_all : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x43470)] s t := by
        have hm1 : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x43470)] s s4 :=
          hs4_mem_iter.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                    exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
        have hm2 : MemEqOutside [(0x40000 + 32 * s0 + 16, 0x43470)] s4 t :=
          htmem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                             exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
        exact hm1.trans hm2
      refine ⟨t, Steps.of_eq (hsteps_iter.trans hstepsR) (by omega) (by omega),
        htpc, hs4_pres.sgComp htpres, hmem_all, ?_⟩
      intro idx hlo hhi
      by_cases hidx : idx ≤ 2 * s0 + 2
      · have hnat0 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)).toNat = 0x40000 + 16 * idx := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
        have hnat8 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)).toNat = 0x40000 + 16 * idx + 8 := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
        have hpres0 := htmem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat0]; omega)
        have hpres8 := htmem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat8]; omega)
        have hcases : idx = 2 * s0 + 1 ∨ idx = 2 * s0 + 2 := by omega
        rcases hcases with rfl | rfl
        · exact ⟨hpres0.trans hs4_odd0, hpres8.trans hs4_odd8⟩
        · exact ⟨hpres0.trans hs4_even0, hpres8.trans hs4_even8⟩
      · exact htget idx (by omega) hhi

/-- Exact cost of the 419 iterations, including setup and return. -/
theorem buildCumA_spec_exact {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 418) :
    ∃ t, Steps image s 12586 20128 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildCumAClob s t ∧
      MemEqOutside [cumARange] s t ∧
      CumATableAt t := by
  have hblk0 := symRun_reloc bcaInitSym bcaIndepInit (CodeAt.sub hcode 0 15 (by decide)) s
    (by rw [hpc]; simp)
    (by simp [Result.obligs, Oblig.all, bcaInitSym.res, Oblig.holds, Addr.eval, E.eval])
  set s1 := bcaInitSym.res.st.toState s (bcaInitSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x3c#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaInitSym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x3c#64
  have hs1_mem0 : MemEqOutside [(0x40000, 0x40010)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bcaInitSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [Addr.eval] at h)
  have hs1_pres : RegsPreserved buildCumAClob s s1 := regsPreserved_of_sym bcaPresInit s _
  have hs1_dp : Dp0TableAt s1 ADDR_DP0_A 11 43 418 :=
    hdp.of_memEqOutside hs1_mem0 le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)
  have hs1_get0 :
      s1.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * 0)) = BitVec.ofNat 64 (cumAVal 0) ∧
      s1.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * 0 + 8)) = BitVec.ofNat 64 (cumAVal 0 / 2 ^ 64) := by
    constructor
    · rw [SymState.toState_getMem]; dsimp only [bcaInitSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
    · rw [SymState.toState_getMem]; dsimp only [bcaInitSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
  obtain ⟨s2, hstepsL, hs2_pc, hs2_pres, hs2_mem, hs2_get⟩ :=
    bcuma_loop hcode 419 0 (by decide) (by decide) s1 hs1_pc hs1_dp
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      rfl rfl
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      rfl rfl
  have hret := Steps.of_ret hcode 45 rfl s2 hs2_pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hpres_all : RegsPreserved buildCumAClob s t := (hs1_pres.sgComp hs2_pres).sgComp (fun _ _ => rfl)
  have hmem_all : MemEqOutside [cumARange] s t := by
    have hm1 : MemEqOutside [cumARange] s s1 :=
      hs1_mem0.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                            exact ⟨cumARange, List.mem_cons_self .., by decide, by decide⟩)
    have hm2 : MemEqOutside [cumARange] s1 s2 :=
      hs2_mem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                           exact ⟨cumARange, List.mem_cons_self .., by decide, by decide⟩)
    exact (hm1.trans hm2).trans (fun _ _ => rfl)
  refine ⟨t, Steps.of_eq ((hblk0.trans hstepsL).trans hret)
    (by simp [bcaInitSym.res]) (by simp [bcaInitSym.res]), ?_, hpres_all, hmem_all, ?_⟩
  · change s2.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
    rw [(hs1_pres.sgComp hs2_pres) .x1 (by simp [buildCumAClob])]
  · intro idx hidx
    cases idx with
    | zero =>
      exact ⟨(hs2_mem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)).trans hs1_get0.1,
             (hs2_mem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)).trans hs1_get0.2⟩
    | succ idx' => exact hs2_get (idx' + 1) (by omega) hidx

/-- The cycle bound used by signing setup. -/
theorem buildCumA_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 418) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 21000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildCumAClob s t ∧
      MemEqOutside [cumARange] s t ∧
      CumATableAt t := by
  obtain ⟨t, hsteps, post⟩ := buildCumA_spec_exact hcode s hpc hdp
  exact ⟨12586, 20128, t, hsteps, by decide, post⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
