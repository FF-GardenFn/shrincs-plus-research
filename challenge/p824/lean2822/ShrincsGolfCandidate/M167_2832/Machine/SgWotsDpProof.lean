import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

/-!
# `M167_2832` `build_dp0_only` Specification (`SgWotsDpProof.lean`)

Proves `buildDp0Only_spec` (`CODE_build_dp0_only`, 55 insns) building `Dp0TableAt` at
`ADDR_DP0_A` (`11, 43, 418`) or `ADDR_DP0_B` (`11, 53, 471`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof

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
open scoped BigOperators

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def dp0Pro   : List (BitVec 32) := CODE_build_dp0_only.take 6
private def dp0KHd   : List (BitVec 32) := (CODE_build_dp0_only.drop 6).take 4
private def dp0Mv    : List (BitVec 32) := (CODE_build_dp0_only.drop 10).take 1
private def dp0SInit : List (BitVec 32) := (CODE_build_dp0_only.drop 11).take 8
private def dp0U0    : List (BitVec 32) := (CODE_build_dp0_only.drop 19).take 7
private def dp0U1    : List (BitVec 32) := (CODE_build_dp0_only.drop 26).take 7
private def dp0U2    : List (BitVec 32) := (CODE_build_dp0_only.drop 33).take 7
private def dp0U3    : List (BitVec 32) := (CODE_build_dp0_only.drop 40).take 7
private def dp0STail : List (BitVec 32) := (CODE_build_dp0_only.drop 47).take 4
private def dp0KTail : List (BitVec 32) := (CODE_build_dp0_only.drop 51).take 3

shrincs_block dp0ProSym   := symRun {} dp0Pro   0x1000#64 10
shrincs_block dp0KHdSym   := symRun {} dp0KHd   0x1000#64 8
shrincs_block dp0MvSym    := symRun {} dp0Mv    0x1000#64 4
shrincs_block dp0SInitSym := symRun {} dp0SInit 0x1000#64 12
shrincs_block dp0U0Sym    := symRun {} dp0U0    0x1000#64 10
shrincs_block dp0U1Sym    := symRun {} dp0U1    0x1000#64 10
shrincs_block dp0U2Sym    := symRun {} dp0U2    0x1000#64 10
shrincs_block dp0U3Sym    := symRun {} dp0U3    0x1000#64 10
shrincs_block dp0STailSym := symRun {} dp0STail 0x1000#64 8
shrincs_block dp0KTailSym := symRun {} dp0KTail 0x1000#64 6

private theorem dp0IndepPro   : allPcIndep dp0Pro   = true := rfl
private theorem dp0IndepKHd   : allPcIndep dp0KHd   = true := rfl
private theorem dp0IndepMv    : allPcIndep dp0Mv    = true := rfl
private theorem dp0IndepSInit : allPcIndep dp0SInit = true := rfl
private theorem dp0IndepU0    : allPcIndep dp0U0    = true := rfl
private theorem dp0IndepU1    : allPcIndep dp0U1    = true := rfl
private theorem dp0IndepU2    : allPcIndep dp0U2    = true := rfl
private theorem dp0IndepU3    : allPcIndep dp0U3    = true := rfl
private theorem dp0IndepSTail : allPcIndep dp0STail = true := rfl
private theorem dp0IndepKTail : allPcIndep dp0KTail = true := rfl

def buildDp0Clob : List Reg :=
  [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem buildDp0Clob_sub_callerClob : ∀ r, r ∈ buildDp0Clob → r ∈ callerClob := by decide

private def dp0KHdClob   : List Reg := [.x5, .x29, .x30]
private def dp0MvClob    : List Reg := [.x5]
private def dp0SInitClob : List Reg := [.x5, .x7, .x10, .x28, .x30, .x31]
private def dp0SClob     : List Reg := [.x5, .x6, .x7, .x10, .x28, .x30]
private def dp0KTailClob : List Reg := [.x16, .x17]

private theorem dp0PresPro   : regFilePreserved buildDp0Clob dp0ProSym.res.st.regs   = true := rfl
private theorem dp0PresKHd   : regFilePreserved dp0KHdClob   dp0KHdSym.res.st.regs   = true := rfl
private theorem dp0PresMv    : regFilePreserved dp0MvClob    dp0MvSym.res.st.regs    = true := rfl
private theorem dp0PresSInit : regFilePreserved dp0SInitClob dp0SInitSym.res.st.regs = true := rfl
private theorem dp0PresU0    : regFilePreserved dp0SClob     dp0U0Sym.res.st.regs    = true := rfl
private theorem dp0PresU1    : regFilePreserved dp0SClob     dp0U1Sym.res.st.regs    = true := rfl
private theorem dp0PresU2    : regFilePreserved dp0SClob     dp0U2Sym.res.st.regs    = true := rfl
private theorem dp0PresU3    : regFilePreserved dp0SClob     dp0U3Sym.res.st.regs    = true := rfl
private theorem dp0PresSTail : regFilePreserved dp0SClob     dp0STailSym.res.st.regs = true := rfl
private theorem dp0PresKTail : regFilePreserved dp0KTailClob dp0KTailSym.res.st.regs = true := rfl

private theorem dp0MemKHd   : dp0KHdSym.res.st.mem   = [] := rfl
private theorem dp0MemMv    : dp0MvSym.res.st.mem    = [] := rfl
private theorem dp0MemSInit : dp0SInitSym.res.st.mem = [] := rfl
private theorem dp0MemSTail : dp0STailSym.res.st.mem = [] := rfl
private theorem dp0MemKTail : dp0KTailSym.res.st.mem = [] := rfl

/-- Exact sliding-window sum `∑_{d < w} dp0[k][s - d]` (returns `0` for `s = 0` predecessor). -/
private def dpWin (w k : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => ∑ d ∈ Finset.range w, if d ≤ s then dpCnt w (w - 2) k 0 (s - d) else 0

private theorem dpWin_step (w k s : Nat) (hw2 : 2 ≤ w) :
    dpWin w k s + dpCnt w (w - 2) k 0 s =
      dpWin w k (s + 1) + (if w ≤ s then dpCnt w (w - 2) k 0 (s - w) else 0) := by
  cases s with
  | zero =>
    simp only [dpWin, Nat.zero_add, show ¬ (w ≤ 0) by omega, ↓reduceIte, Nat.add_zero]
    conv_rhs => rw [show w = (w - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h0 : ∑ x ∈ Finset.range (w - 1), (if x + 1 ≤ 0 then dpCnt w (w - 2) k 0 (0 - (x + 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp
    rw [show w - 1 + 1 = w by omega, h0, Nat.zero_add]
  | succ s =>
    simp only [dpWin]
    have h1 := Finset.sum_range_succ (fun d => if d ≤ s + 1 then dpCnt w (w - 2) k 0 (s + 1 - d) else 0) w
    have h2 := Finset.sum_range_succ' (fun d => if d ≤ s + 1 then dpCnt w (w - 2) k 0 (s + 1 - d) else 0) w
    have h3 : (∑ x ∈ Finset.range w, if x + 1 ≤ s + 1 then dpCnt w (w - 2) k 0 (s + 1 - (x + 1)) else 0) =
        ∑ d ∈ Finset.range w, if d ≤ s then dpCnt w (w - 2) k 0 (s - d) else 0 := by
      apply Finset.sum_congr rfl; intro d _
      by_cases hds : d ≤ s
      · rw [if_pos (by omega), if_pos hds, show s + 1 - (d + 1) = s - d by omega]
      · rw [if_neg (by omega), if_neg hds]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h2
    rw [h3] at h2
    omega

private theorem dpWin_sub_b (w k s : Nat) (hw2 : 2 ≤ w) :
    dpWin w k (s + 1) =
      dpCnt w (w - 2) (k + 1) 0 s + (if w - 2 ≤ s then dpCnt w (w - 2) k 0 (s - (w - 2)) else 0) := by
  simp only [dpWin]; rw [dpCnt]
  have hmem : w - 2 ∈ Finset.range w := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  simp only [↓reduceIte, ite_self, Nat.zero_add]
  have hrest : (∑ d ∈ (Finset.range w).erase (w - 2),
      if d ≤ s then dpCnt w (w - 2) k 0 (s - d) else 0) =
      ∑ d ∈ (Finset.range w).erase (w - 2),
        if d ≤ s then if d = w - 2 then 0 else dpCnt w (w - 2) k 0 (s - d) else 0 := by
    apply Finset.sum_congr rfl; intro d hd
    have hne : d ≠ w - 2 := (Finset.mem_erase.mp hd).1
    split_ifs <;> simp [hne]
  rw [hrest, Nat.add_comm]

private theorem dp0_u_step_arith {w k s : Nat} (hw2 : 2 ≤ w) :
    let vAdd := BitVec.ofNat 64 (dpCnt w (w - 2) k 0 s)
    let vSub := if w ≤ s then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (s - w)) else 0#64
    let vB   := if w - 2 ≤ s then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (s - (w - 2))) else 0#64
    let win' := BitVec.ofNat 64 (dpWin w k s) + vAdd - vSub
    win' = BitVec.ofNat 64 (dpWin w k (s + 1)) ∧
    win' - vB = BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 s) := by
  dsimp only
  have hvSub : (if w ≤ s then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (s - w)) else 0#64) =
      BitVec.ofNat 64 (if w ≤ s then dpCnt w (w - 2) k 0 (s - w) else 0) := by split_ifs <;> rfl
  have hvB : (if w - 2 ≤ s then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (s - (w - 2))) else 0#64) =
      BitVec.ofNat 64 (if w - 2 ≤ s then dpCnt w (w - 2) k 0 (s - (w - 2)) else 0) := by split_ifs <;> rfl
  rw [hvSub, hvB]
  have hwin : BitVec.ofNat 64 (dpWin w k s) + BitVec.ofNat 64 (dpCnt w (w - 2) k 0 s) -
      BitVec.ofNat 64 (if w ≤ s then dpCnt w (w - 2) k 0 (s - w) else 0) =
      BitVec.ofNat 64 (dpWin w k (s + 1)) :=
    bv_ofNat_add_sub_eq (dpWin_step w k s hw2)
  refine ⟨hwin, ?_⟩
  rw [hwin]
  have hcur := bv_ofNat_add_sub_eq (a := dpWin w k (s + 1)) (b := 0)
    (c := if w - 2 ≤ s then dpCnt w (w - 2) k 0 (s - (w - 2)) else 0)
    (d := dpCnt w (w - 2) (k + 1) 0 s) (by have := dpWin_sub_b w k s hw2; omega)
  simpa using hcur

/-- Inner 4-unrolled sliding-window loop `dp0_s_loop` (indices `19..50`) filling row `k + 1` up to `4 * tot`. -/
private theorem dp0_s_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (w V k : Nat) (hw2 : 2 ≤ w) (hw64 : w ≤ 64) (hV : V ≤ 500) (hk : k < 11)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (tot : Nat) (htot : 4 * tot ≤ dp0RowLen V) :
    ∀ (rem q : Nat), q + rem = tot → 0 < rem →
    ∀ (s : MachineState),
      s.pc = base + 0x4c#64 →
      Dp0RowAt s dpBase w V k →
      s.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * q) →
      s.getReg .x30 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * q) - BitVec.ofNat 64 (8 * w) →
      s.getReg .x10 = dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 32 * q) →
      s.getReg .x31 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * tot) →
      s.getReg .x7  = BitVec.ofNat 64 (dpWin w k (4 * q)) →
      ∃ t : MachineState,
        Steps image s (32 * rem) (32 * rem) t ∧
        t.pc = base + 0xcc#64 ∧
        RegsPreserved dp0SClob s t ∧
        MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                       dpBase.toNat + 8192 * (k + 1) + 512 + 32 * tot)] s t ∧
        ∀ j < 4 * rem,
          t.getMem (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (4 * q + j))) =
            BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (4 * q + j)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have htot504 : 4 * tot ≤ 504 := by unfold dp0RowLen at htot; omega
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ r' ih =>
    intro q hqr _ s hpc hrow h28 h30 h10 h31 h7
    have hq_lt : 4 * q + 3 < dp0RowLen V := by omega
    have hadd_nat : ∀ u < 4,
        (s.getReg .x28 + BitVec.ofNat 64 (8 * u)).toNat = dpBase.toNat + (8192 * k + 512 + 32 * q + 8 * u) := by
      intro u hu; rw [h28, BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hsub_nat : ∀ u < 4,
        (s.getReg .x30 + BitVec.ofNat 64 (8 * u)).toNat = dpBase.toNat + (8192 * k + 512 + 32 * q + 8 * u - 8 * w) := by
      intro u hu
      have heq : s.getReg .x30 + BitVec.ofNat 64 (8 * u) =
          dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * q + 8 * u - 8 * w) := by
        rw [h30, sub_add_eq_add_sub, BitVec.add_assoc, bv_ofNat_add, add_sub_assoc]
        congr 1
        have hsum : BitVec.ofNat 64 (8192 * k + 512 + 32 * q + 8 * u - 8 * w) + BitVec.ofNat 64 (8 * w) =
            BitVec.ofNat 64 (8192 * k + 512 + 32 * q + 8 * u) := by rw [bv_ofNat_add]; congr 1; omega
        rw [← hsum]; abel
      rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub16_nat : ∀ u < 4,
        (s.getReg .x30 + BitVec.ofNat 64 (8 * u + 16)).toNat =
          dpBase.toNat + (8192 * k + 512 + 32 * q + 8 * u - 8 * (w - 2)) := by
      intro u hu
      have heq : s.getReg .x30 + BitVec.ofNat 64 (8 * u + 16) =
          dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * q + 8 * u - 8 * (w - 2)) := by
        rw [h30, sub_add_eq_add_sub, BitVec.add_assoc, bv_ofNat_add, add_sub_assoc]
        congr 1
        have hsum : BitVec.ofNat 64 (8192 * k + 512 + 32 * q + 8 * u - 8 * (w - 2)) + BitVec.ofNat 64 (8 * w) =
            BitVec.ofNat 64 (8192 * k + 512 + 32 * q + (8 * u + 16)) := by rw [bv_ofNat_add]; congr 1; omega
        rw [← hsum]; abel
      rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcur_nat : ∀ u < 4,
        (s.getReg .x10 + BitVec.ofNat 64 (8 * u)).toNat = dpBase.toNat + (8192 * (k + 1) + 512 + 32 * q + 8 * u) := by
      intro u hu; rw [h10, BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hread : ∀ (st : MachineState),
        MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                       dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 32)] s st →
        ∀ u < 4,
          st.getMem (s.getReg .x28 + BitVec.ofNat 64 (8 * u)) = BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (4 * q + u)) ∧
          st.getMem (s.getReg .x30 + BitVec.ofNat 64 (8 * u)) =
            (if w ≤ 4 * q + u then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (4 * q + u - w)) else 0#64) ∧
          st.getMem (s.getReg .x30 + BitVec.ofNat 64 (8 * u + 16)) =
            (if w - 2 ≤ 4 * q + u then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (4 * q + u - (w - 2))) else 0#64) := by
      intro st hmem u hu
      have hdisj1 : ∀ a : Word, a.toNat < dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q → st.getMem a = s.getMem a :=
        fun a ha => hmem a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; exact ha)
      refine ⟨?_, ?_, ?_⟩
      · rw [hdisj1 _ (by rw [hadd_nat u hu]; omega), h28, BitVec.add_assoc, bv_ofNat_add,
          show 8192 * k + 512 + 32 * q + 8 * u = 8192 * k + 512 + 8 * (4 * q + u) by omega]
        exact hrow.2 (4 * q + u) (by omega)
      · rw [hdisj1 _ (by rw [hsub_nat u hu]; omega), h30, sub_add_eq_add_sub, BitVec.add_assoc, bv_ofNat_add,
          show 8192 * k + 512 + 32 * q + 8 * u = 8192 * k + 512 + 8 * (4 * q + u) by omega]
        exact hrow.read_sub (by omega) hw64
      · rw [hdisj1 _ (by rw [hsub16_nat u hu]; omega)]
        have ha : s.getReg .x30 + BitVec.ofNat 64 (8 * u + 16) =
            dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (4 * q + u)) - BitVec.ofNat 64 (8 * (w - 2)) := by
          rw [h30, sub_add_eq_add_sub, BitVec.add_assoc, bv_ofNat_add, add_sub_assoc, add_sub_assoc]
          congr 1
          have h1 : BitVec.ofNat 64 (8192 * k + 512 + 8 * (4 * q + u) - 8 * (w - 2)) + BitVec.ofNat 64 (8 * w) =
              BitVec.ofNat 64 (8192 * k + 512 + 32 * q + (8 * u + 16)) := by rw [bv_ofNat_add]; congr 1; omega
          have h2 : BitVec.ofNat 64 (8192 * k + 512 + 8 * (4 * q + u) - 8 * (w - 2)) + BitVec.ofNat 64 (8 * (w - 2)) =
              BitVec.ofNat 64 (8192 * k + 512 + 8 * (4 * q + u)) := by rw [bv_ofNat_add]; congr 1; omega
          rw [← h1, ← h2]; abel
        rw [ha]; exact hrow.read_sub (by omega) (by omega)
    have hadd_v : ∀ u < 4, accessValid (s.getReg .x28 + BitVec.ofNat 64 (8 * u)) 8 = true := fun u hu =>
      accessValid_of_align8 (by rw [hadd_nat u hu]; omega) (by rw [hadd_nat u hu]; omega)
    have hsub_v : ∀ u < 4, accessValid (s.getReg .x30 + BitVec.ofNat 64 (8 * u)) 8 = true := fun u hu =>
      accessValid_of_align8 (by rw [hsub_nat u hu]; omega) (by rw [hsub_nat u hu]; omega)
    have hsub16_v : ∀ u < 4, accessValid (s.getReg .x30 + BitVec.ofNat 64 (8 * u + 16)) 8 = true := fun u hu =>
      accessValid_of_align8 (by rw [hsub16_nat u hu]; omega) (by rw [hsub16_nat u hu]; omega)
    have hcur_v : ∀ u < 4, accessValid (s.getReg .x10 + BitVec.ofNat 64 (8 * u)) 8 = true := fun u hu =>
      accessValid_of_align8 (by rw [hcur_nat u hu]; omega) (by rw [hcur_nat u hu]; omega)
    have hcur0_nat : (s.getReg .x10).toNat = dpBase.toNat + (8192 * (k + 1) + 512 + 32 * q) := by
      have h := hcur_nat 0 (by decide)
      rwa [show 8 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h
    have hcur1_nat : (s.getReg .x10 + 8#64).toNat = dpBase.toNat + (8192 * (k + 1) + 512 + 32 * q + 8) :=
      hcur_nat 1 (by decide)
    have hcur2_nat : (s.getReg .x10 + 16#64).toNat = dpBase.toNat + (8192 * (k + 1) + 512 + 32 * q + 16) :=
      hcur_nat 2 (by decide)
    -- U0: 19..25 (LIFO obligs: x10, x30+16, x30, x28)
    have hblk0 := symRun_reloc dp0U0Sym dp0IndepU0 (CodeAt.sub hcode 19 7 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, dp0U0Sym.res, Oblig.holds, Addr.eval, E.eval]
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact hcur_v 0 (by decide)
          · exact hsub16_v 0 (by decide)
          · exact hsub_v 0 (by decide)
          · exact hadd_v 0 (by decide))
    set s1 := dp0U0Sym.res.st.toState s (dp0U0Sym.res.pc.eval s + ((base + 0x4c#64) - 0x1000#64))
    have hs1_pc : s1.pc = base + 0x68#64 := by
      rw [SymState.toState_pc]; dsimp only [dp0U0Sym.res, E.eval]
      exact bv_reloc_off base 0x4c#64 0x101c#64 0x68#64 (by decide)
    have hs1_mem0 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                   dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [dp0U0Sym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [hcur0_nat] at h; omega)
    have hs1_mem32 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                    dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 32)] s s1 :=
      hs1_mem0.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                            exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
    have hr0 := hread s (fun _ _ => rfl) 0 (by decide)
    have ha0 := dp0_u_step_arith (w := w) (k := k) (s := 4 * q + 0) hw2
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (dpWin w k (4 * q + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dp0U0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h7]
      have h1 := hr0.1; have h2 := hr0.2.1; simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2
      rw [h1, h2]; exact ha0.1
    have hs1_get0 : s1.getMem (s.getReg .x10) = BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (4 * q + 0)) := by
      rw [SymState.toState_getMem]; dsimp only [dp0U0Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]; rw [h7]
      have h1 := hr0.1; have h2 := hr0.2.1; have h3 := hr0.2.2
      simp only [Nat.mul_zero, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2 h3
      rw [h1, h2, h3]; exact ha0.2
    have hs1_28 : s1.getReg .x28 = s.getReg .x28 := rfl
    have hs1_30 : s1.getReg .x30 = s.getReg .x30 := rfl
    have hs1_10 : s1.getReg .x10 = s.getReg .x10 := rfl
    have hs1_31 : s1.getReg .x31 = s.getReg .x31 := rfl
    -- U1: 26..32 (LIFO obligs: x10+8, x30+24, x30+8, x28+8)
    have hblk1 := symRun_reloc dp0U1Sym dp0IndepU1 (CodeAt.sub hcode 26 7 (by decide)) s1 hs1_pc
      (by dsimp only [Result.obligs, Oblig.all, dp0U1Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs1_28, hs1_30, hs1_10]
          exact ⟨hcur_v 1 (by decide), hsub16_v 1 (by decide), hsub_v 1 (by decide), hadd_v 1 (by decide)⟩)
    set s2 := dp0U1Sym.res.st.toState s1 (dp0U1Sym.res.pc.eval s1 + ((base + 0x68#64) - 0x1000#64))
    have hs2_pc : s2.pc = base + 0x84#64 := by
      rw [SymState.toState_pc]; dsimp only [dp0U1Sym.res, E.eval]
      exact bv_reloc_off base 0x68#64 0x101c#64 0x84#64 (by decide)
    have hs2_mem1 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 8,
                                   dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 16)] s1 s2 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [dp0U1Sym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only [Addr.eval, E.eval]; rw [hs1_10]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [hcur1_nat] at h; omega)
    have hs2_mem32 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                    dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 32)] s s2 :=
      hs1_mem32.trans (hs2_mem1.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                             exact ⟨_, List.mem_cons_self .., by omega, by omega⟩))
    have hr1 := hread s1 hs1_mem32 1 (by decide)
    have ha1 := dp0_u_step_arith (w := w) (k := k) (s := 4 * q + 1) hw2
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (dpWin w k (4 * q + 2)) := by
      rw [SymState.toState_getReg]; dsimp only [dp0U1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hs1_28, hs1_30, hs1_7, hr1.1, hr1.2.1]; exact ha1.1
    have hs2_get1 : s2.getMem (s.getReg .x10 + 8#64) = BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (4 * q + 1)) := by
      rw [SymState.toState_getMem]; dsimp only [dp0U1Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_10])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]; rw [hs1_28, hs1_30, hs1_7, hr1.1, hr1.2.1, hr1.2.2]; exact ha1.2
    have hs2_28 : s2.getReg .x28 = s.getReg .x28 := hs1_28
    have hs2_30 : s2.getReg .x30 = s.getReg .x30 := hs1_30
    have hs2_10 : s2.getReg .x10 = s.getReg .x10 := hs1_10
    have hs2_31 : s2.getReg .x31 = s.getReg .x31 := hs1_31
    -- U2: 33..39 (LIFO obligs: x10+16, x30+32, x30+16, x28+16)
    have hblk2 := symRun_reloc dp0U2Sym dp0IndepU2 (CodeAt.sub hcode 33 7 (by decide)) s2 hs2_pc
      (by dsimp only [Result.obligs, Oblig.all, dp0U2Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs2_28, hs2_30, hs2_10]
          exact ⟨hcur_v 2 (by decide), hsub16_v 2 (by decide), hsub_v 2 (by decide), hadd_v 2 (by decide)⟩)
    set s3 := dp0U2Sym.res.st.toState s2 (dp0U2Sym.res.pc.eval s2 + ((base + 0x84#64) - 0x1000#64))
    have hs3_pc : s3.pc = base + 0xa0#64 := by
      rw [SymState.toState_pc]; dsimp only [dp0U2Sym.res, E.eval]
      exact bv_reloc_off base 0x84#64 0x101c#64 0xa0#64 (by decide)
    have hs3_mem2 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 16,
                                   dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 24)] s2 s3 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [dp0U2Sym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only [Addr.eval, E.eval]; rw [hs2_10]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [hcur2_nat] at h; omega)
    have hs3_mem32 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                    dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 32)] s s3 :=
      hs2_mem32.trans (hs3_mem2.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                             exact ⟨_, List.mem_cons_self .., by omega, by omega⟩))
    have hr2 := hread s2 hs2_mem32 2 (by decide)
    have ha2 := dp0_u_step_arith (w := w) (k := k) (s := 4 * q + 2) hw2
    have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (dpWin w k (4 * q + 3)) := by
      rw [SymState.toState_getReg]; dsimp only [dp0U2Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hs2_28, hs2_30, hs2_7, hr2.1, hr2.2.1]; exact ha2.1
    have hs3_get2 : s3.getMem (s.getReg .x10 + 16#64) = BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (4 * q + 2)) := by
      rw [SymState.toState_getMem]; dsimp only [dp0U2Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs2_10])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]; rw [hs2_28, hs2_30, hs2_7, hr2.1, hr2.2.1, hr2.2.2]; exact ha2.2
    have hs3_28 : s3.getReg .x28 = s.getReg .x28 := hs2_28
    have hs3_30 : s3.getReg .x30 = s.getReg .x30 := hs2_30
    have hs3_10 : s3.getReg .x10 = s.getReg .x10 := hs2_10
    have hs3_31 : s3.getReg .x31 = s.getReg .x31 := hs2_31
    -- U3: 40..46 (LIFO obligs: x10+24, x30+40, x30+24, x28+24)
    have hblk3 := symRun_reloc dp0U3Sym dp0IndepU3 (CodeAt.sub hcode 40 7 (by decide)) s3 hs3_pc
      (by dsimp only [Result.obligs, Oblig.all, dp0U3Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs3_28, hs3_30, hs3_10]
          exact ⟨hcur_v 3 (by decide), hsub16_v 3 (by decide), hsub_v 3 (by decide), hadd_v 3 (by decide)⟩)
    set s4 := dp0U3Sym.res.st.toState s3 (dp0U3Sym.res.pc.eval s3 + ((base + 0xa0#64) - 0x1000#64))
    have hs4_pc : s4.pc = base + 0xbc#64 := by
      rw [SymState.toState_pc]; dsimp only [dp0U3Sym.res, E.eval]
      exact bv_reloc_off base 0xa0#64 0x101c#64 0xbc#64 (by decide)
    have hs4_mem3 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 24,
                                   dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 32)] s3 s4 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [dp0U3Sym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv; dsimp only [Addr.eval, E.eval]; rw [hs3_10]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;>
        (have := hcur_nat 3 (by decide); change (s.getReg .x10 + 24#64).toNat = _ at this; omega)
    have hs4_mem32 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                    dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 32)] s s4 :=
      hs3_mem32.trans (hs4_mem3.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                             exact ⟨_, List.mem_cons_self .., by omega, by omega⟩))
    have hr3 := hread s3 hs3_mem32 3 (by decide)
    have ha3 := dp0_u_step_arith (w := w) (k := k) (s := 4 * q + 3) hw2
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 (dpWin w k (4 * (q + 1))) := by
      rw [SymState.toState_getReg]; dsimp only [dp0U3Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hs3_28, hs3_30, hs3_7, hr3.1, hr3.2.1]; exact ha3.1
    have hs4_get3 : s4.getMem (s.getReg .x10 + 24#64) = BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (4 * q + 3)) := by
      rw [SymState.toState_getMem]; dsimp only [dp0U3Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs3_10])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]; rw [hs3_28, hs3_30, hs3_7, hr3.1, hr3.2.1, hr3.2.2]; exact ha3.2
    have hs4_28 : s4.getReg .x28 = s.getReg .x28 := hs3_28
    have hs4_30 : s4.getReg .x30 = s.getReg .x30 := hs3_30
    have hs4_10 : s4.getReg .x10 = s.getReg .x10 := hs3_10
    have hs4_31 : s4.getReg .x31 = s.getReg .x31 := hs3_31
    -- STail: 47..50
    have hblkT := symRun_reloc dp0STailSym dp0IndepSTail (CodeAt.sub hcode 47 4 (by decide)) s4 hs4_pc (by trivial)
    set s5 := dp0STailSym.res.st.toState s4 (dp0STailSym.res.pc.eval s4 + ((base + 0xbc#64) - 0x1000#64))
    have hs5_mem4 : MemEqOutside [] s4 s5 := memEqOutside_of_sym_empty dp0MemSTail s4 _
    have hs5_mem32 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                    dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q + 32)] s s5 :=
      hs4_mem32.trans (sgMemEq_nil_weaken hs5_mem4)
    have hs5_pres : RegsPreserved dp0SClob s s5 :=
      ((((regsPreserved_of_sym dp0PresU0 s _).sgComp (regsPreserved_of_sym dp0PresU1 s1 _)).sgComp
        (regsPreserved_of_sym dp0PresU2 s2 _)).sgComp (regsPreserved_of_sym dp0PresU3 s3 _)).sgComp
        (regsPreserved_of_sym dp0PresSTail s4 _)
    have hs5_get4 : ∀ u < 4,
        s5.getMem (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (4 * q + u))) =
          BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 (4 * q + u)) := by
      intro u hu
      have ha_eq : dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (4 * q + u)) =
          s.getReg .x10 + BitVec.ofNat 64 (8 * u) := by
        rw [h10, BitVec.add_assoc, bv_ofNat_add]; apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      rw [ha_eq, hs5_mem4 _ (by simp)]
      rcases u with _ | _ | _ | _ | u'
      · simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [hs4_mem3 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hcur0_nat]; omega)]
        rw [hs3_mem2 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hcur0_nat]; omega)]
        rw [hs2_mem1 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hcur0_nat]; omega)]
        exact hs1_get0
      · rw [hs4_mem3 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl, hcur1_nat]; omega)]
        rw [hs3_mem2 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl, hcur1_nat]; omega)]
        exact hs2_get1
      · rw [hs4_mem3 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl, hcur2_nat]; omega)]
        exact hs3_get2
      · exact hs4_get3
      · omega
    have hsteps_one : Steps image s 32 32 s5 :=
      (((hblk0.trans hblk1).trans hblk2).trans hblk3).trans hblkT
    have hult_iff : BitVec.ult (s4.getReg .x28 + 32#64) (s4.getReg .x31) = true ↔ q + 1 < tot := by
      rw [bv_ult_iff, hs4_28, hs4_31, h28, h31, BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
        bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_add,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    cases r' with
    | zero =>
      have hs5_pc : s5.pc = base + 0xcc#64 := by
        rw [SymState.toState_pc]; dsimp only [dp0STailSym.res]
        rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact mt hult_iff.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off base 0xbc#64 0x1010#64 0xcc#64 (by decide)
      refine ⟨s5, hsteps_one, hs5_pc, hs5_pres, ?_, hs5_get4⟩
      exact hs5_mem32.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                   exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
    | succ r'' =>
      have hs5_pc : s5.pc = base + 0x4c#64 := by
        rw [SymState.toState_pc]; dsimp only [dp0STailSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult_iff.mpr (by omega))]
        dsimp only [E.eval]; exact bv_reloc_off base 0xbc#64 0xf90#64 0x4c#64 (by decide)
      have hs5_row : Dp0RowAt s5 dpBase w V k := by
        refine ⟨fun i hi => ?_, fun u hu => ?_⟩
        · have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 8 * i)).toNat = dpBase.toNat + (8192 * k + 8 * i) := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hs5_mem32 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)]
          exact hrow.1 i hi
        · unfold dp0RowLen at hu
          have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * u)).toNat = dpBase.toNat + (8192 * k + 512 + 8 * u) := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hs5_mem32 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)]
          exact hrow.2 u hu
      have hs5_28 : s5.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * (q + 1)) := by
        rw [SymState.toState_getReg]; dsimp only [dp0STailSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs4_28, h28, BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hs5_30 : s5.getReg .x30 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * (q + 1)) - BitVec.ofNat 64 (8 * w) := by
        rw [SymState.toState_getReg]; dsimp only [dp0STailSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs4_30, h30, sub_add_eq_add_sub, BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
        apply congrArg (· - BitVec.ofNat 64 (8 * w)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hs5_10 : s5.getReg .x10 = dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 32 * (q + 1)) := by
        rw [SymState.toState_getReg]; dsimp only [dp0STailSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs4_10, h10, BitVec.add_assoc, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hs5_31 : s5.getReg .x31 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 32 * tot) := by
        rw [SymState.toState_getReg]; dsimp only [dp0STailSym.res, RegFile.get, E.eval]; rw [hs4_31, h31]
      have hs5_7 : s5.getReg .x7 = BitVec.ofNat 64 (dpWin w k (4 * (q + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [dp0STailSym.res, RegFile.get, E.eval]; exact hs4_7
      obtain ⟨t, hstepsR, htpc, htpres, htmem, htget⟩ :=
        ih (q + 1) (by omega) (by omega) s5 hs5_pc hs5_row hs5_28 hs5_30 hs5_10 hs5_31 hs5_7
      have hmem_all : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                     dpBase.toNat + 8192 * (k + 1) + 512 + 32 * tot)] s t := by
        have hm1 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                  dpBase.toNat + 8192 * (k + 1) + 512 + 32 * tot)] s s5 :=
          hs5_mem32.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                 exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
        have hm2 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 32 * q,
                                  dpBase.toNat + 8192 * (k + 1) + 512 + 32 * tot)] s5 t :=
          htmem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                             exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
        exact hm1.trans hm2
      refine ⟨t, by simpa [show 32 + 32 * (r'' + 1) = 32 * (r'' + 1 + 1) by omega] using hsteps_one.trans hstepsR,
        htpc, hs5_pres.sgComp htpres, hmem_all, ?_⟩
      intro j hj
      by_cases hj4 : j < 4
      · have hnat : (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (4 * q + j))).toNat =
            dpBase.toNat + (8192 * (k + 1) + 512 + 8 * (4 * q + j)) := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [htmem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)]
        exact hs5_get4 j hj4
      · have h := htget (j - 4) (by omega)
        rwa [show 4 * (q + 1) + (j - 4) = 4 * q + j by omega] at h

/-- Outer row loop `dp0_k_loop` (indices `6..53`) filling rows `k .. nh`. -/
private theorem dp0_k_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (nh w V : Nat) (hnh1 : 1 ≤ nh) (hnh11 : nh ≤ 11) (hw2 : 2 ≤ w) (hw64 : w ≤ 64) (hV : V ≤ 500)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES) :
    ∀ (rem k : Nat), k + rem = nh + 1 → 1 ≤ k → 0 < rem →
    ∀ (s : MachineState),
      s.pc = base + 0x18#64 →
      (∀ r < k, Dp0RowAt s dpBase w V r) →
      (∀ r, k ≤ r → r ≤ nh → ∀ off < 1024, s.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * off)) = 0#64) →
      s.getReg .x11 = BitVec.ofNat 64 nh →
      s.getReg .x13 = BitVec.ofNat 64 V →
      s.getReg .x14 = BitVec.ofNat 64 (w - 1) →
      s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 k →
      s.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512) →
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 4500 * rem ∧
        t.pc = base + 0xd8#64 ∧
        RegsPreserved buildDp0Clob s t ∧
        MemEqOutside [(dpBase.toNat + 8192 * k, dpBase.toNat + 8192 * (nh + 1))] s t ∧
        Dp0TableAt t dpBase nh w V := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem; induction rem with
  | zero => intro _ _ _ h; omega
  | succ r' ih =>
    intro k hkr hk1 _ s hpc hprev hzero h11 h13 h14 h15 h16 h17
    -- KHd: 6..9
    have hblkH := symRun_reloc dp0KHdSym dp0IndepKHd (CodeAt.sub hcode 6 4 (by decide)) s hpc (by trivial)
    set s1 := dp0KHdSym.res.st.toState s (dp0KHdSym.res.pc.eval s + ((base + 0x18#64) - 0x1000#64))
    have hs1_mem0 : MemEqOutside [] s s1 := memEqOutside_of_sym_empty dp0MemKHd s _
    have hs1_presH : RegsPreserved dp0KHdClob s s1 := regsPreserved_of_sym dp0PresKHd s _
    have hs1_29 : s1.getReg .x29 = dpBase + BitVec.ofNat 64 (8192 * k + 512) := by
      rw [SymState.toState_getReg]; dsimp only [dp0KHdSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h17, BitVec.add_assoc, show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]
      apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hkw_bound : k * (w - 1) ≤ 11 * 63 := Nat.mul_le_mul (by omega) (by omega)
    have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (k * (w - 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dp0KHdSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h16, h14]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hult_V : BitVec.ult (s1.getReg .x5) (s.getReg .x13) = true ↔ k * (w - 1) < V := by
      rw [bv_ult_iff, hs1_5, h13, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    set maxS := min V (k * (w - 1))
    have hto_ok : ∃ stM cycM s2, Steps image s1 stM cycM s2 ∧ cycM ≤ 2 ∧
        s2.pc = base + 0x2c#64 ∧ RegsPreserved dp0MvClob s1 s2 ∧ MemEqOutside [] s1 s2 ∧
        s2.getReg .x5 = BitVec.ofNat 64 maxS := by
      by_cases hlt : k * (w - 1) < V
      · have hs1_pc : s1.pc = base + 0x2c#64 := by
          rw [SymState.toState_pc]; dsimp only [dp0KHdSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult_V.mpr hlt)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x18#64 0x1014#64 0x2c#64 (by decide)
        refine ⟨0, 0, s1, Steps.refl s1, by decide, hs1_pc, fun _ _ => rfl, fun _ _ => rfl, by rw [hs1_5]; congr 1; omega⟩
      · have hs1_pc : s1.pc = base + 0x28#64 := by
          rw [SymState.toState_pc]; dsimp only [dp0KHdSym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact mt hult_V.mp hlt))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x18#64 0x1010#64 0x28#64 (by decide)
        have hblkM := symRun_reloc dp0MvSym dp0IndepMv (CodeAt.sub hcode 10 1 (by decide)) s1 hs1_pc (by trivial)
        set s2 := dp0MvSym.res.st.toState s1 (dp0MvSym.res.pc.eval s1 + ((base + 0x28#64) - 0x1000#64))
        have hs2_pc : s2.pc = base + 0x2c#64 := by
          rw [SymState.toState_pc]; dsimp only [dp0MvSym.res, E.eval]
          exact bv_reloc_off base 0x28#64 0x1004#64 0x2c#64 (by decide)
        refine ⟨_, _, s2, hblkM, by decide, hs2_pc, regsPreserved_of_sym dp0PresMv s1 _, memEqOutside_of_sym_empty dp0MemMv s1 _,
          by rw [SymState.toState_getReg]; dsimp only [dp0MvSym.res, RegFile.get, E.eval]
             rw [(hs1_presH .x13 (by simp [dp0KHdClob])).trans h13]; congr 1; omega⟩
    obtain ⟨stM, cycM, s2, hstepsM, hcycM, hs2_pc, hs2_presM, hs2_mem1, hs2_5⟩ := hto_ok
    have hs2_pres : RegsPreserved dp0KHdClob s s2 := hs1_presH.sgComp (hs2_presM.sgWeaken (by decide))
    have hs2_29 : s2.getReg .x29 = dpBase + BitVec.ofNat 64 (8192 * k + 512) := (hs2_presM .x29 (by simp [dp0MvClob])).trans hs1_29
    have hs2_17 : s2.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512) := (hs2_pres .x17 (by simp [dp0KHdClob])).trans h17
    have hs2_15 : s2.getReg .x15 = BitVec.ofNat 64 (8 * w) := (hs2_pres .x15 (by simp [dp0KHdClob])).trans h15
    have hs2_16 : s2.getReg .x16 = BitVec.ofNat 64 k := (hs2_pres .x16 (by simp [dp0KHdClob])).trans h16
    have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 nh := (hs2_pres .x11 (by simp [dp0KHdClob])).trans h11
    have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 V := (hs2_pres .x13 (by simp [dp0KHdClob])).trans h13
    have hs2_14 : s2.getReg .x14 = BitVec.ofNat 64 (w - 1) := (hs2_pres .x14 (by simp [dp0KHdClob])).trans h14
    -- SInit: 11..18
    have hblkSI := symRun_reloc dp0SInitSym dp0IndepSInit (CodeAt.sub hcode 11 8 (by decide)) s2 hs2_pc (by trivial)
    set s3 := dp0SInitSym.res.st.toState s2 (dp0SInitSym.res.pc.eval s2 + ((base + 0x2c#64) - 0x1000#64))
    have hs3_pc : s3.pc = base + 0x4c#64 := by
      rw [SymState.toState_pc]; dsimp only [dp0SInitSym.res, E.eval]
      exact bv_reloc_off base 0x2c#64 0x1020#64 0x4c#64 (by decide)
    have hs3_mem2 : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty dp0MemSInit s2 _
    have hs3_mem0 : MemEqOutside [] s s3 := (hs1_mem0.trans hs2_mem1).trans hs3_mem2
    have hs3_presSI : RegsPreserved dp0SInitClob s2 s3 := regsPreserved_of_sym dp0PresSInit s2 _
    set tot := (maxS + 4) / 4
    have htot_pos : 0 < tot := by omega
    have htot_le : 4 * tot ≤ dp0RowLen V := by
      have : maxS ≤ V := Nat.min_le_left _ _; unfold dp0RowLen; omega
    have hs3_row : Dp0RowAt s3 dpBase w V (k - 1) := by
      refine ⟨fun i hi => by rw [hs3_mem0 _ (by simp)]; exact (hprev (k - 1) (by omega)).1 i hi,
              fun u hu => by rw [hs3_mem0 _ (by simp)]; exact (hprev (k - 1) (by omega)).2 u hu⟩
    have hs3_31 : s3.getReg .x31 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 32 * tot) := by
      rw [SymState.toState_getReg]; dsimp only [dp0SInitSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_3, hs2_17, hs2_5, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
        bv_andi_neg4 (maxS + 4)]
      have hsh : BitVec.ofNat 64 (tot * 4) <<< 3 = BitVec.ofNat 64 (32 * tot) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by unfold dp0RowLen at htot_le; omega),
          bv_ofNat_toNat_of_lt (by unfold dp0RowLen at htot_le; omega),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by unfold dp0RowLen at htot_le; omega)]; ring
      rw [hsh, BitVec.add_assoc, bv_ofNat_add]
    have hs3_28 : s3.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 32 * 0) := by
      rw [SymState.toState_getReg]; dsimp only [dp0SInitSym.res, RegFile.get, E.eval]; simpa using hs2_17
    have hs3_30 : s3.getReg .x30 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 32 * 0) - BitVec.ofNat 64 (8 * w) := by
      rw [SymState.toState_getReg]; dsimp only [dp0SInitSym.res, RegFile.get, E.eval, BinOp.eval]
      simpa [hs2_15] using congrArg (· - BitVec.ofNat 64 (8 * w)) hs2_17
    have hs3_10 : s3.getReg .x10 = dpBase + BitVec.ofNat 64 (8192 * (k - 1 + 1) + 512 + 32 * 0) := by
      rw [SymState.toState_getReg]; dsimp only [dp0SInitSym.res, RegFile.get, E.eval]
      rw [hs2_29]; apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (dpWin w (k - 1) (4 * 0)) := rfl
    -- Inner s loop: 19..50
    obtain ⟨s4, hstepsS, hs4_pc, hs4_presS, hs4_mem3, hs4_get⟩ :=
      dp0_s_loop hcode w V (k - 1) hw2 hw64 hV (by omega) hdp8 hdpHi tot htot_le tot 0 (by omega) htot_pos
        s3 hs3_pc hs3_row hs3_28 hs3_30 hs3_10 hs3_31 hs3_7
    have hs4_mem3_k : MemEqOutside [(dpBase.toNat + 8192 * k + 512, dpBase.toNat + 8192 * k + 512 + 32 * tot)] s3 s4 := by
      simpa [show k - 1 + 1 = k by omega] using hs4_mem3
    -- KTail: 51..53
    have hblkKT := symRun_reloc dp0KTailSym dp0IndepKTail (CodeAt.sub hcode 51 3 (by decide)) s4 hs4_pc (by trivial)
    set s5 := dp0KTailSym.res.st.toState s4 (dp0KTailSym.res.pc.eval s4 + ((base + 0xcc#64) - 0x1000#64))
    have hs5_mem4 : MemEqOutside [] s4 s5 := memEqOutside_of_sym_empty dp0MemKTail s4 _
    have hs5_mem_k : MemEqOutside [(dpBase.toNat + 8192 * k + 512, dpBase.toNat + 8192 * k + 512 + 32 * tot)] s s5 :=
      ((sgMemEq_nil_weaken hs3_mem0).trans hs4_mem3_k).trans (sgMemEq_nil_weaken hs5_mem4)
    have hs5_presKT : RegsPreserved dp0KTailClob s4 s5 := regsPreserved_of_sym dp0PresKTail s4 _
    have hs5_pres : RegsPreserved buildDp0Clob s s5 :=
      (((hs2_pres.sgWeaken (by decide)).sgComp (hs3_presSI.sgWeaken (by decide))).sgComp
        (hs4_presS.sgWeaken (by decide))).sgComp (hs5_presKT.sgWeaken (by decide))
    have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 k :=
      (hs4_presS .x16 (by simp [dp0SClob])).trans ((hs3_presSI .x16 (by simp [dp0SInitClob])).trans hs2_16)
    have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 nh :=
      (hs4_presS .x11 (by simp [dp0SClob])).trans ((hs3_presSI .x11 (by simp [dp0SInitClob])).trans hs2_11)
    have hs4_29 : s4.getReg .x29 = dpBase + BitVec.ofNat 64 (8192 * k + 512) :=
      (hs4_presS .x29 (by simp [dp0SClob])).trans ((hs3_presSI .x29 (by simp [dp0SInitClob])).trans hs2_29)
    have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 nh := (hs5_presKT .x11 (by simp [dp0KTailClob])).trans hs4_11
    have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 V :=
      (hs5_presKT .x13 (by simp [dp0KTailClob])).trans ((hs4_presS .x13 (by simp [dp0SClob])).trans ((hs3_presSI .x13 (by simp [dp0SInitClob])).trans hs2_13))
    have hs5_14 : s5.getReg .x14 = BitVec.ofNat 64 (w - 1) :=
      (hs5_presKT .x14 (by simp [dp0KTailClob])).trans ((hs4_presS .x14 (by simp [dp0SClob])).trans ((hs3_presSI .x14 (by simp [dp0SInitClob])).trans hs2_14))
    have hs5_15 : s5.getReg .x15 = BitVec.ofNat 64 (8 * w) :=
      (hs5_presKT .x15 (by simp [dp0KTailClob])).trans ((hs4_presS .x15 (by simp [dp0SClob])).trans ((hs3_presSI .x15 (by simp [dp0SInitClob])).trans hs2_15))
    -- Row k is complete!
    have hs5_row_k : Dp0RowAt s5 dpBase w V k := by
      refine ⟨fun i hi => ?_, fun u hu => ?_⟩
      · have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 8 * i)).toNat = dpBase.toNat + (8192 * k + 8 * i) := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hs5_mem_k _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)]
        exact hzero k le_rfl (by omega) i (by omega)
      · by_cases hu_lt : u < 4 * tot
        · rw [hs5_mem4 _ (by simp)]
          have h := hs4_get u hu_lt
          simpa [show k - 1 + 1 = k by omega] using h
        · unfold dp0RowLen at hu
          have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * u)).toNat = dpBase.toNat + (8192 * k + 512 + 8 * u) := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hs5_mem_k _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; rw [hnat]; omega)]
          have hkw_lt : k * (w - 1) < u := by omega
          rw [dpCnt_zero_above w (w - 2) k u hkw_lt]
          have := hzero k le_rfl (by omega) (64 + u) (by omega)
          simpa [show 8192 * k + 8 * (64 + u) = 8192 * k + 512 + 8 * u by omega] using this
    have hs5_prev : ∀ r < k + 1, Dp0RowAt s5 dpBase w V r := by
      intro r hr
      by_cases hrk : r = k
      · subst hrk; exact hs5_row_k
      · refine ⟨fun i hi => ?_, fun u hu => ?_⟩
        · have hnat : (dpBase + BitVec.ofNat 64 (8192 * r + 8 * i)).toNat = dpBase.toNat + (8192 * r + 8 * i) := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hs5_mem_k _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)]
          exact (hprev r (by omega)).1 i hi
        · unfold dp0RowLen at hu
          have hnat : (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * u)).toNat = dpBase.toNat + (8192 * r + 512 + 8 * u) := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hs5_mem_k _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)]
          exact (hprev r (by omega)).2 u hu
    have hsteps_iter := (((hblkH.trans hstepsM).trans hblkSI).trans hstepsS).trans hblkKT
    have hcyc_iter : dp0KHdSym.res.cycles + cycM + dp0SInitSym.res.cycles + 32 * tot + dp0KTailSym.res.cycles ≤ 4500 := by
      dsimp only [dp0KHdSym.res, dp0SInitSym.res, dp0KTailSym.res]; unfold dp0RowLen at htot_le; omega
    have hbge_iff : (!BitVec.ult (s4.getReg .x11) (s4.getReg .x16 + 1#64)) = true ↔ k + 1 ≤ nh := by
      rw [bv_not_ult_iff, hs4_11, hs4_16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases r' with
    | zero =>
      have hs5_pc : s5.pc = base + 0xd8#64 := by
        rw [SymState.toState_pc]; dsimp only [dp0KTailSym.res]
        rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact mt hbge_iff.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off base 0xcc#64 0x100c#64 0xd8#64 (by decide)
      refine ⟨_, _, s5, hsteps_iter, by omega, hs5_pc, hs5_pres, ?_, fun r hr => hs5_prev r (by omega)⟩
      exact hs5_mem_k.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                   unfold dp0RowLen at htot_le; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)
    | succ r'' =>
      have hs5_pc : s5.pc = base + 0x18#64 := by
        rw [SymState.toState_pc]; dsimp only [dp0KTailSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hbge_iff.mpr (by omega))]
        dsimp only [E.eval]; exact bv_reloc_off base 0xcc#64 0xf4c#64 0x18#64 (by decide)
      have hs5_zero : ∀ r, k + 1 ≤ r → r ≤ nh → ∀ off < 1024,
          s5.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * off)) = 0#64 := by
        intro r hr1 hr2 off hoff
        have hnat : (dpBase + BitVec.ofNat 64 (8192 * r + 8 * off)).toNat = dpBase.toNat + (8192 * r + 8 * off) := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hs5_mem_k _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                            right; unfold dp0RowLen at htot_le; rw [hnat]; omega)]
        exact hzero r (by omega) hr2 off hoff
      have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (k + 1) := by
        rw [SymState.toState_getReg]; dsimp only [dp0KTailSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs4_16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs5_17 : s5.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * (k + 1 - 1) + 512) := by
        rw [SymState.toState_getReg]; dsimp only [dp0KTailSym.res, RegFile.get, E.eval]
        simpa using hs4_29
      obtain ⟨stR, cycR, t, hstepsR, hcycR, htpc, htpres, htmem, htdp⟩ :=
        ih (k + 1) (by omega) (by omega) (by omega) s5 hs5_pc hs5_prev hs5_zero
          hs5_11 hs5_13 hs5_14 hs5_15 hs5_16 hs5_17
      refine ⟨_, _, t, hsteps_iter.trans hstepsR, by omega, htpc, hs5_pres.sgComp htpres, ?_, htdp⟩
      have hm1 : MemEqOutside [(dpBase.toNat + 8192 * k, dpBase.toNat + 8192 * (nh + 1))] s s5 :=
        hs5_mem_k.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                               unfold dp0RowLen at htot_le; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)
      have hm2 : MemEqOutside [(dpBase.toNat + 8192 * k, dpBase.toNat + 8192 * (nh + 1))] s5 t :=
        htmem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                           exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
      exact hm1.trans hm2

/-- Full specification of `build_dp0_only` (`CODE_build_dp0_only`, 55 insns). -/
theorem buildDp0Only_spec {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (nh w V : Nat) (hnh1 : 1 ≤ nh) (hnh11 : nh ≤ 11) (hw2 : 2 ≤ w) (hw64 : w ≤ 64) (hV : V ≤ 500)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = base) (hzero : Dp0Zeroed s dpBase)
    (ha0 : s.getReg .x10 = dpBase)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 nh)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 V) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 50000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildDp0Clob s t ∧
      MemEqOutside [dp0Range dpBase] s t ∧
      Dp0TableAt t dpBase nh w V := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have h512_nat : (dpBase + 512#64).toNat = dpBase.toNat + 512 := by
    rw [BitVec.toNat_add, show (512#64 : Word).toNat = 512 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hblk0 := symRun_reloc dp0ProSym dp0IndepPro (CodeAt.sub hcode 0 6 (by decide)) s
    (by rw [hpc]; simp)
    (by dsimp only [Result.obligs, Oblig.all, dp0ProSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [ha0]; exact accessValid_of_align8 (by omega) (by omega))
  set s1 := dp0ProSym.res.st.toState s (dp0ProSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x18#64 := by
    rw [SymState.toState_pc]; dsimp only [dp0ProSym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x18#64
  have hs1_mem0 : MemEqOutside [(dpBase.toNat + 512, dpBase.toNat + 520)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [dp0ProSym.res] at hkv
    simp only [List.mem_singleton] at hkv; subst hkv; dsimp only [Addr.eval, E.eval]; rw [ha0]
    intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> omega
  have hs1_pres : RegsPreserved buildDp0Clob s s1 := regsPreserved_of_sym dp0PresPro s _
  have hs1_row0 : Dp0RowAt s1 dpBase w V 0 := by
    refine ⟨fun i hi => ?_, fun u hu => ?_⟩
    · have hnat : (dpBase + BitVec.ofNat 64 (8192 * 0 + 8 * i)).toNat = dpBase.toNat + 8 * i := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hs1_mem0 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)]
      simpa using hzero i (by omega)
    · cases u with
      | zero =>
        rw [SymState.toState_getMem]; dsimp only [dp0ProSym.res]
        rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [ha0])]
        rfl
      | succ u' =>
        unfold dp0RowLen at hu
        have hnat : (dpBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * (u' + 1))).toNat =
            dpBase.toNat + 512 + 8 * (u' + 1) := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hs1_mem0 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; rw [hnat]; omega)]
        have := hzero (64 + (u' + 1)) (by omega)
        simpa [dpCnt, show 8 * (64 + (u' + 1)) = 8192 * 0 + 512 + 8 * (u' + 1) by omega] using this
  have hs1_zero : ∀ r, 1 ≤ r → r ≤ nh → ∀ off < 1024,
      s1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * off)) = 0#64 := by
    intro r hr1 hr2 off hoff
    have hnat : (dpBase + BitVec.ofNat 64 (8192 * r + 8 * off)).toNat = dpBase.toNat + (8192 * r + 8 * off) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hs1_mem0 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; rw [hnat]; omega)]
    have := hzero (1024 * r + off) (by omega)
    simpa [show 8 * (1024 * r + off) = 8192 * r + 8 * off by omega] using this
  have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (w - 1) := by
    rw [SymState.toState_getReg]; dsimp only [dp0ProSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [ha2, show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub (by omega) (by omega)]
  have hs1_15 : s1.getReg .x15 = BitVec.ofNat 64 (8 * w) := by
    rw [SymState.toState_getReg]; dsimp only [dp0ProSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_3, ha2]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hs1_17 : s1.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * (1 - 1) + 512) := by
    rw [SymState.toState_getReg]; dsimp only [dp0ProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [ha0]
  obtain ⟨stK, cycK, s2, hstepsK, hcycK, hs2_pc, hs2_pres, hs2_mem, hs2_dp⟩ :=
    dp0_k_loop hcode nh w V hnh1 hnh11 hw2 hw64 hV hdp8 hdpHi nh 1 (by omega) le_rfl (by omega)
      s1 hs1_pc (fun r hr => by
        have hr0 : r = 0 := by omega
        subst hr0; exact hs1_row0) hs1_zero
      ((hs1_pres .x11 (by simp [buildDp0Clob])).trans ha1)
      ((hs1_pres .x13 (by simp [buildDp0Clob])).trans ha3)
      hs1_14 hs1_15 rfl hs1_17
  have hret := Steps.of_ret hcode 54 rfl s2 hs2_pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hpres_all : RegsPreserved buildDp0Clob s t := (hs1_pres.sgComp hs2_pres).sgComp (fun _ _ => rfl)
  have hmem_all : MemEqOutside [dp0Range dpBase] s t := by
    have hm1 : MemEqOutside [dp0Range dpBase] s s1 :=
      hs1_mem0.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                            exact ⟨dp0Range dpBase, List.mem_cons_self .., by simp only [dp0Range]; omega, by simp only [dp0Range]; omega⟩)
    have hm2 : MemEqOutside [dp0Range dpBase] s1 s2 := by
      have hhi_le : dpBase.toNat + 8192 * (nh + 1) ≤ dpBase.toNat + 0x18000 :=
        Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left 8192 (Nat.succ_le_succ hnh11)) (by decide)) _
      exact hs2_mem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                 exact ⟨dp0Range dpBase, List.mem_cons_self .., Nat.le_add_right _ _, hhi_le⟩)
    exact (hm1.trans hm2).trans (fun _ _ => rfl)
  refine ⟨_, _, t, (hblk0.trans hstepsK).trans hret, by dsimp only [dp0ProSym.res]; omega, ?_, hpres_all, hmem_all, hs2_dp⟩
  change s2.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
  rw [(hs1_pres.sgComp hs2_pres) .x1 (by simp [buildDp0Clob])]

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
