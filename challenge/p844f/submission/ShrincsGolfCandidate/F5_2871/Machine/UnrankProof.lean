import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F5_2871.Machine.CommonSub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 2: `unrank_shape` (`CODE_unrank_shape`, 33 insns)
    ============================================================================ -/

def shapeCount : Fin 4 → Nat
  | ⟨0, _⟩ => BGS_N0
  | ⟨1, _⟩ => BGS_NGL
  | ⟨2, _⟩ => BGS_NG
  | ⟨3, _⟩ => BGS_NL

def shapeCapFn (sh : Fin 4) (j : Nat) : Nat :=
  if h : j < 5 then shapeCapByte sh ⟨j, h⟩ else 0

def shapeDigits (sh : Fin 4) (rank : Nat) : List Nat :=
  unrankWith (shapeSwFn sh) (shapeCapFn sh) 0 (shapeSum sh) rank (shapeLen sh)

theorem shapeDigits_eq (sh : Fin 4) (rank : Nat) :
    shapeDigits sh rank =
      match sh.val with
      | 0 => r0Digits rank
      | 1 => rglDigits rank
      | 2 => rgDigits rank
      | _ => rlDigits rank := by
  have haux : ∀ (ways : Nat → Nat → Nat) (c1 c2 : Nat → Nat) (k sum rk n : Nat),
      (∀ j, k ≤ j → j < k + n → c1 j = c2 j) →
      unrankWith ways c1 k sum rk n = unrankWith ways c2 k sum rk n := by
    intro ways c1 c2 k sum rk n
    induction n generalizing k sum rk with
    | zero => intro _; rfl
    | succ m ih =>
      intro hEq
      simp only [unrankWith, hEq k le_rfl (by omega)]
      congr 1
      exact ih (k + 1) _ _ (fun j hj1 hj2 => hEq j (by omega) (by omega))
  fin_cases sh <;> dsimp only [shapeDigits, shapeSwFn, shapeSum, shapeLen,
      r0Digits, rglDigits, rgDigits, rlDigits] <;>
    apply haux <;>
    (intro j _ hj; interval_cases j <;> rfl)

private theorem checkSwLt65536 :
    (List.finRange 4).all (fun sh =>
      (List.range (shapeLen sh)).all (fun k =>
        (List.range (shapeSum sh + 1)).all (fun rem =>
          decide (shapeSwFn sh (k + 1) rem < 65536)))) = true := by
  decide +kernel

private theorem shapeCapByte_lt_256 (sh : Fin 4) (j : Fin 5) : shapeCapByte sh j < 256 := by
  fin_cases sh <;> fin_cases j <;> decide

private theorem shapeSwFn_lt_65536 (sh : Fin 4) (k : Nat) (hk : k < shapeLen sh)
    (rem : Nat) (hrem : rem ≤ shapeSum sh) : shapeSwFn sh (k + 1) rem < 65536 := by
  have h1 := List.all_eq_true.mp checkSwLt65536 sh (List.mem_finRange sh)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  have h3 := List.all_eq_true.mp h2 rem (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h3

private theorem bv_ofNat_zext16 (n : Nat) (hn : n < 65536) :
    (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem scan_le_bound (ways : Nat → Nat) (sum : Nat) :
    ∀ (fuel d rk : Nat), (RankedWords.scan ways sum fuel d rk).1 ≤ d + fuel := by
  intro fuel; induction fuel with
  | zero => intro d rk; simp [RankedWords.scan]
  | succ m ih =>
    intro d rk; simp only [RankedWords.scan]
    split
    · omega
    · have := ih (d + 1) (rk - ways (sum - d)); omega

private theorem scan_snd_le (ways : Nat → Nat) (sum : Nat) :
    ∀ (fuel d rk : Nat), (RankedWords.scan ways sum fuel d rk).2 ≤ rk := by
  intro fuel; induction fuel with
  | zero => intro d rk; simp [RankedWords.scan]
  | succ m ih =>
    intro d rk; simp only [RankedWords.scan]
    split
    · exact le_rfl
    · exact le_trans (ih (d + 1) _) (Nat.sub_le _ _)

private def unrankBlkSetup : List (BitVec 32) := CODE_unrank_shape.take 12
private def unrankBlkKAddr : List (BitVec 32) := (CODE_unrank_shape.drop 12).take 1
private def unrankBlkMinBr : List (BitVec 32) := (CODE_unrank_shape.drop 14).take 1
private def unrankBlkMinMv : List (BitVec 32) := (CODE_unrank_shape.drop 15).take 1
private def unrankBlkDInit : List (BitVec 32) := (CODE_unrank_shape.drop 16).take 2
private def unrankBlkDAddr : List (BitVec 32) := (CODE_unrank_shape.drop 18).take 3
private def unrankBlkDCmp : List (BitVec 32) := (CODE_unrank_shape.drop 22).take 1
private def unrankBlkDStep : List (BitVec 32) := (CODE_unrank_shape.drop 23).take 3
private def unrankBlkKPost : List (BitVec 32) := (CODE_unrank_shape.drop 26).take 7

shrincs_block unrankSymSetup := symRun {} unrankBlkSetup 0x1000#64 16
shrincs_block unrankSymKAddr := symRun {} unrankBlkKAddr 0x1000#64 4
shrincs_block unrankSymMinBr := symRun {} unrankBlkMinBr 0x1000#64 4
shrincs_block unrankSymMinMv := symRun {} unrankBlkMinMv 0x1000#64 4
shrincs_block unrankSymDInit := symRun {} unrankBlkDInit 0x1000#64 4
shrincs_block unrankSymDAddr := symRun {} unrankBlkDAddr 0x1000#64 6
shrincs_block unrankSymDCmp := symRun {} unrankBlkDCmp 0x1000#64 4
shrincs_block unrankSymDStep := symRun {} unrankBlkDStep 0x1000#64 8
shrincs_block unrankSymKPost := symRun {} unrankBlkKPost 0x1000#64 12

private theorem unrankIndepSetup : allPcIndep unrankBlkSetup = true := by decide
private theorem unrankIndepKAddr : allPcIndep unrankBlkKAddr = true := by decide
private theorem unrankIndepMinBr : allPcIndep unrankBlkMinBr = true := by decide
private theorem unrankIndepMinMv : allPcIndep unrankBlkMinMv = true := by decide
private theorem unrankIndepDInit : allPcIndep unrankBlkDInit = true := by decide
private theorem unrankIndepDAddr : allPcIndep unrankBlkDAddr = true := by decide
private theorem unrankIndepDCmp : allPcIndep unrankBlkDCmp = true := by decide
private theorem unrankIndepDStep : allPcIndep unrankBlkDStep = true := by decide
private theorem unrankIndepKPost : allPcIndep unrankBlkKPost = true := by decide

def unrankShapeClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x16, .x28, .x29, .x30]

private theorem unrankMemNilSetup : unrankSymSetup.res.st.mem = [] := rfl
private theorem unrankMemNilKAddr : unrankSymKAddr.res.st.mem = [] := rfl
private theorem unrankMemNilMinBr : unrankSymMinBr.res.st.mem = [] := rfl
private theorem unrankMemNilMinMv : unrankSymMinMv.res.st.mem = [] := rfl
private theorem unrankMemNilDInit : unrankSymDInit.res.st.mem = [] := rfl
private theorem unrankMemNilDAddr : unrankSymDAddr.res.st.mem = [] := rfl
private theorem unrankMemNilDCmp : unrankSymDCmp.res.st.mem = [] := rfl
private theorem unrankMemNilDStep : unrankSymDStep.res.st.mem = [] := rfl

private theorem unrank_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_shape) (sh : Fin 4) (k rem hi : Nat)
    (hk : k < shapeLen sh) (hrem : rem ≤ shapeSum sh) (hhi : hi ≤ rem) :
    ∀ (fuel d rk : Nat) (_hfuel : d + fuel = hi) (_hfpos : 0 < fuel) (_hrk : rk < 2 ^ 64)
      (s : MachineState),
      RodataAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 18) →
      s.getReg .x11 = BitVec.ofNat 64 rk →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      s.getReg .x15 = DATA_BASE + BitVec.ofNat 64 (576 + 36 * (shapeSwRow sh + k)) →
      s.getReg .x7 = BitVec.ofNat 64 hi →
      s.getReg .x28 = BitVec.ofNat 64 d →
      ∃ st t,
        st ≤ 8 * fuel ∧
        Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 26) ∧
        t.getReg .x28 = BitVec.ofNat 64 (RankedWords.scan (shapeSwFn sh (k + 1)) rem fuel d rk).1 ∧
        t.getReg .x11 = BitVec.ofNat 64 (RankedWords.scan (shapeSwFn sh (k + 1)) rem fuel d rk).2 ∧
        RegsPreserved [.x11, .x28, .x29, .x30] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hpos; omega
  | succ m ih =>
    intro d rk hfuel _ hrk s hro hpc h11 h14 h15 h7 h28
    have hd_lt_hi : d < hi := by omega
    have hrem_d : rem - d ≤ shapeSum sh := by omega
    have hsubDA : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) unrankBlkDAddr := by
      simpa [unrankBlkDAddr] using CodeAt.sub hcode 18 3 (by decide)
    have hstDA := symRun_reloc unrankSymDAddr unrankIndepDAddr hsubDA s hpc
      (by simp [Result.obligs, unrankSymDAddr.res, Oblig.all])
    set s1 := unrankSymDAddr.res.st.toState s (unrankSymDAddr.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [hs1, SymState.toState_pc, unrankSymDAddr.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hregDA : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmemDA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil unrankMemNilDAddr s _
    have hs1_29 : s1.getReg .x29 = DATA_BASE + BitVec.ofNat 64 (576 + 36 * (shapeSwRow sh + k) + 2 * (rem - d)) := by
      simp only [hs1, SymState.toState_getReg, unrankSymDAddr.res, RegFile.get, E.eval, BinOp.eval,
        h14, h28, h15, show (1#64 : Word).toNat % 64 = 1 from rfl]
      rw [bv_ofNat_sub (by omega) (by fin_cases sh <;> simp [shapeSum] at hrem <;> omega)]
      have hsh1 : BitVec.ofNat 64 (rem - d) <<< 1 = BitVec.ofNat 64 (2 * (rem - d)) := by
        apply BitVec.eq_of_toNat_eq
        have hlt : (rem - d) * 2 ^ 1 < 2 ^ 64 := by
          fin_cases sh <;> simp [shapeSum] at hrem_d <;> omega
        rw [bv_shl_ofNat_toNat (rem - d) 1 (by decide) hlt, bv_ofNat_toNat_of_lt (by omega)]; ring
      rw [hsh1, BitVec.add_assoc, bv_ofNat_add]
    have hfLhu : fetch image s1 = some (.base (.LHU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at hcode 21 0x000edf03#32 rfl s1 hs1_pc]; rfl
    have haddrLt : 576 + 36 * (shapeSwRow sh + k) + 2 * (rem - d) + 2 ≤ 1200 := by
      fin_cases sh <;> simp [shapeLen, shapeSum, shapeSwRow] at hk hrem_d ⊢ <;> omega
    have hvLhu : accessValid (s1.getReg .x29 + signExtend12 0#12) 2 = true := by
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hs1_29]
      apply accessValid_of_nat
      · simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hstLhu := Steps.of_lhu hfLhu hvLhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 22) := by
      change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hw_lt : shapeSwFn sh (k + 1) (rem - d) < 65536 := shapeSwFn_lt_65536 sh k hk (rem - d) hrem_d
    have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (shapeSwFn sh (k + 1) (rem - d)) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hs1_29]
      have hro1 : RodataAt s1 := rodataAt_of_memEq hro hmemDA
      rw [hro1.swHalf sh k hk (rem - d) hrem_d, bv_ofNat_zext16 _ hw_lt]
    have hregLhu : RegsPreserved [.x30] s1 s2 := fun r hr => by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x30 r _ (fun h => hr (by subst h; simp))]
    have hmemLhu : ∀ a, s2.getMem a = s1.getMem a := fun a => rfl
    have hsubDC : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) unrankBlkDCmp := by
      simpa [unrankBlkDCmp] using CodeAt.sub hcode 22 1 (by decide)
    have hstDC := symRun_reloc unrankSymDCmp unrankIndepDCmp hsubDC s2 hs2_pc
      (by simp [Result.obligs, unrankSymDCmp.res, Oblig.all])
    set s3 := unrankSymDCmp.res.st.toState s2 (unrankSymDCmp.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs3
    have hregDC : RegsPreserved [] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemDC : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil unrankMemNilDCmp s2 _
    have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 rk := by
      rw [hregLhu .x11 (by decide), hregDA .x11 (by decide), h11]
    have hcmp : (BitVec.ofNat 64 rk).ult (BitVec.ofNat 64 (shapeSwFn sh (k + 1) (rem - d))) =
        decide (rk < shapeSwFn sh (k + 1) (rem - d)) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk, bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : rk < shapeSwFn sh (k + 1) (rem - d)
    · -- Exit loop at `[22]` -> `base + 4*26`
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [hs3, SymState.toState_pc, unrankSymDCmp.res, E.eval, CmpOp.eval, hs2_11, hs2_30, hcmp,
          hlt, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨5, s3, by omega,
        Steps.of_eq ((hstDA.trans hstLhu).trans hstDC) (by decide) (by decide), hs3_pc, ?_, ?_, ?_, ?_⟩
      · simp only [RankedWords.scan, hlt, ↓reduceIte]
        rw [hregDC .x28 (by decide), hregLhu .x28 (by decide), hregDA .x28 (by decide), h28]
      · simp only [RankedWords.scan, hlt, ↓reduceIte]
        rw [hregDC .x11 (by decide), hs2_11]
      · intro r hr
        rw [hregDC r (by simp), hregLhu r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregDA r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · intro a; rw [hmemDC a, hmemLhu a, hmemDA a]
    · -- Continue to `[23..25]`: `rank -= w; d += 1; bltu d, hi, -28`
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 23) := by
        simp only [hs3, SymState.toState_pc, unrankSymDCmp.res, E.eval, CmpOp.eval, hs2_11, hs2_30, hcmp,
          hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubDS : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) unrankBlkDStep := by
        simpa [unrankBlkDStep] using CodeAt.sub hcode 23 3 (by decide)
      have hstDS := symRun_reloc unrankSymDStep unrankIndepDStep hsubDS s3 hs3_pc
        (by simp [Result.obligs, unrankSymDStep.res, Oblig.all])
      set s4 := unrankSymDStep.res.st.toState s3 (unrankSymDStep.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs4
      have hregDS : RegsPreserved [.x11, .x28] s3 s4 := SymState.regsPreserved (by decide) s3 _
      have hmemDS : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil unrankMemNilDStep s3 _
      have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 rk := by rw [hregDC .x11 (by decide), hs2_11]
      have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (shapeSwFn sh (k + 1) (rem - d)) := by
        rw [hregDC .x30 (by decide), hs2_30]
      have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 d := by
        rw [hregDC .x28 (by decide), hregLhu .x28 (by decide), hregDA .x28 (by decide), h28]
      have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 hi := by
        rw [hregDC .x7 (by decide), hregLhu .x7 (by decide), hregDA .x7 (by decide), h7]
      have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (rk - shapeSwFn sh (k + 1) (rem - d)) := by
        simp only [hs4, SymState.toState_getReg, unrankSymDStep.res, RegFile.get, E.eval, BinOp.eval,
          hs3_11, hs3_30]
        exact bv_ofNat_sub (by omega) hrk
      have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 (d + 1) := by
        simp only [hs4, SymState.toState_getReg, unrankSymDStep.res, RegFile.get, E.eval, BinOp.eval, hs3_28]
        exact bv_ofNat_add d 1
      have hreg04 : RegsPreserved [.x11, .x28, .x29, .x30] s s4 := fun r hr => by
        rw [hregDS r (fun hm => hr (reg_mem_of_subset rfl hm)), hregDC r (by simp),
          hregLhu r (fun hm => hr (reg_mem_of_subset rfl hm)), hregDA r (fun hm => hr (reg_mem_of_subset rfl hm))]
      have hmem04 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmemDS a, hmemDC a, hmemLhu a, hmemDA a]
      have hst04 : Steps image s 8 8 s4 :=
        Steps.of_eq (((hstDA.trans hstLhu).trans hstDC).trans hstDS) (by decide) (by decide)
      have hhi_lt : hi < 2 ^ 64 := by fin_cases sh <;> simp [shapeSum] at hrem <;> omega
      have hcmpD : (BitVec.ofNat 64 d + 1#64).ult (BitVec.ofNat 64 hi) = decide (d + 1 < hi) := by
        rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hhi_lt]
      cases m with
      | zero =>
        have hnotlt : ¬ (d + 1 < hi) := by omega
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 26) := by
          simp only [hs4, SymState.toState_pc, unrankSymDStep.res, E.eval, BinOp.eval, CmpOp.eval,
            hs3_28, hs3_7, hcmpD, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨8, s4, by omega, hst04, hs4_pc, ?_, ?_, hreg04, hmem04⟩
        · simp only [RankedWords.scan, hlt, ↓reduceIte]; exact hs4_28
        · simp only [RankedWords.scan, hlt, ↓reduceIte]; exact hs4_11
      | succ m' =>
        have hltD : d + 1 < hi := by omega
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp only [hs4, SymState.toState_pc, unrankSymDStep.res, E.eval, BinOp.eval, CmpOp.eval,
            hs3_28, hs3_7, hcmpD, hltD, decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨st', t, hstLe, hstT, htpc, ht28, ht11, hreg4T, hmem4T⟩ :=
          ih (d + 1) (rk - shapeSwFn sh (k + 1) (rem - d)) (by omega) (by omega) (by omega)
            s4 (rodataAt_of_memEq hro hmem04) hs4_pc hs4_11
            (by rw [hreg04 .x14 (by decide), h14])
            (by rw [hreg04 .x15 (by decide), h15])
            (by rw [hreg04 .x7 (by decide), h7]) hs4_28
        refine ⟨8 + st', t, by omega, hst04.trans hstT, htpc, ?_, ?_, ?_, ?_⟩
        · simp only [RankedWords.scan, hlt, ↓reduceIte]; exact ht28
        · simp only [RankedWords.scan, hlt, ↓reduceIte]; exact ht11
        · exact hreg04.trans hreg4T (fun _ h => h) (fun _ h => h)
        · intro a; rw [hmem4T a, hmem04 a]

private theorem unrank_k_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_shape) (sh : Fin 4) (outPtr : Word)
    (hal : outPtr.toNat % 8 = 0) (hrng : outPtr.toNat + 8 * shapeLen sh ≤ DATA_BASE.toNat) :
    ∀ (remK k rem rk : Nat) (_hk : k + remK = shapeLen sh) (_hpos : 0 < remK)
      (_hrem : rem ≤ shapeSum sh) (_hrk : rk < 2 ^ 64) (s : MachineState),
      RodataAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val) →
      s.getReg .x11 = BitVec.ofNat 64 rk →
      s.getReg .x12 = outPtr →
      s.getReg .x13 = BitVec.ofNat 64 (shapeLen sh) →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      s.getReg .x15 = DATA_BASE + BitVec.ofNat 64 (576 + 36 * (shapeSwRow sh + k)) →
      s.getReg .x16 = BitVec.ofNat 64 k →
      ∃ st t,
        st ≤ remK * (13 + 8 * shapeSum sh) ∧
        Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 33) ∧
        (∀ j : Nat, j < remK →
          t.getMem (outPtr + BitVec.ofNat 64 (8 * (k + j))) =
            BitVec.ofNat 64 ((unrankWith (shapeSwFn sh) (shapeCapFn sh) k rem rk remK).getD j 0)) ∧
        RegsPreserved [.x6, .x7, .x11, .x14, .x15, .x16, .x28, .x29, .x30] s t ∧
        MemEqOutside [(outPtr.toNat + 8 * k, outPtr.toNat + 8 * shapeLen sh)] s t := by
  intro remK
  induction remK with
  | zero => intro _ _ _ _ hpos; omega
  | succ m ih =>
    intro k rem rk hk _ hrem hrk s hro hpc h5 h11 h12 h13 h14 h15 h16
    have hk_lt : k < shapeLen sh := by omega
    have hk5 : k < 5 := by fin_cases sh <;> simp [shapeLen] at hk_lt <;> omega
    have hshLen_lt : shapeLen sh < 2 ^ 64 := by fin_cases sh <;> decide
    have hrem_lt : rem < 2 ^ 64 := by fin_cases sh <;> simp [shapeSum] at hrem <;> omega
    -- [12]: `add t1, t0, a6`
    have hsubKA : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) unrankBlkKAddr := by
      simpa [unrankBlkKAddr] using CodeAt.sub hcode 12 1 (by decide)
    have hstKA := symRun_reloc unrankSymKAddr unrankIndepKAddr hsubKA s hpc
      (by simp [Result.obligs, unrankSymKAddr.res, Oblig.all])
    set s1 := unrankSymKAddr.res.st.toState s (unrankSymKAddr.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, SymState.toState_pc, unrankSymKAddr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregKA : RegsPreserved [.x6] s s1 := SymState.regsPreserved (by decide) s _
    have hmemKA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil unrankMemNilKAddr s _
    have hs1_6 : s1.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + k) := by
      simp only [hs1, SymState.toState_getReg, unrankSymKAddr.res, RegFile.get, E.eval, BinOp.eval, h5, h16]
      rw [BitVec.add_assoc, bv_ofNat_add]
    -- [13]: `lbu t2, 0(t1)`
    have hfLbu : fetch image s1 = some (.base (.LBU .x7 .x6 0#12)) := by
      rw [CodeAt.fetch_at hcode 13 0x00034383#32 rfl s1 hs1_pc]; rfl
    have hvLbu : accessValid (s1.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hs1_6]
      apply accessValid_of_nat
      · have := sh.isLt; simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · omega
    have hstLbu := Steps.of_lbu hfLbu hvLbu
    set s2 := (s1.setReg .x7 ((s1.getByte (s1.getReg .x6 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 14) := by
      change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hcap_lt : shapeCapByte sh ⟨k, hk5⟩ < 256 := shapeCapByte_lt_256 sh ⟨k, hk5⟩
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (shapeCapFn sh k) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hs1_6]
      have hro1 : RodataAt s1 := rodataAt_of_memEq hro hmemKA
      rw [hro1.shapeCap sh ⟨k, hk5⟩, bv_ofNat_zext8 _ hcap_lt]
      simp [shapeCapFn, hk5]
    have hregLbu : RegsPreserved [.x7] s1 s2 := fun r hr => by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x7 r _ (fun h => hr (by subst h; simp))]
    have hmemLbu : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
    -- [14..15]: `hi = min (shapeCapFn sh k) rem`
    set hi := min (shapeCapFn sh k) rem with hhi_def
    have hmin_step : ∃ stM s3, stM ≤ 2 ∧ Steps image s2 stM stM s3 ∧
        s3.pc = base + BitVec.ofNat 64 (4 * 16) ∧
        s3.getReg .x7 = BitVec.ofNat 64 hi ∧
        RegsPreserved [.x7] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
      have hsubMB : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) unrankBlkMinBr := by
        simpa [unrankBlkMinBr] using CodeAt.sub hcode 14 1 (by decide)
      have hstMB := symRun_reloc unrankSymMinBr unrankIndepMinBr hsubMB s2 hs2_pc
        (by simp [Result.obligs, unrankSymMinBr.res, Oblig.all])
      set s2a := unrankSymMinBr.res.st.toState s2 (unrankSymMinBr.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs2a
      have hregMB : RegsPreserved [] s2 s2a := SymState.regsPreserved (by decide) s2 _
      have hmemMB : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil unrankMemNilMinBr s2 _
      have hs2_14 : s2.getReg .x14 = BitVec.ofNat 64 rem := by
        rw [hregLbu .x14 (by decide), hregKA .x14 (by decide), h14]
      have hcap_lt64 : shapeCapFn sh k < 2 ^ 64 := by simp only [shapeCapFn, hk5, ↓reduceDIte]; omega
      have hcmpM : (BitVec.ofNat 64 (shapeCapFn sh k)).ult (BitVec.ofNat 64 rem) =
          decide (shapeCapFn sh k < rem) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hcap_lt64, bv_ofNat_toNat_of_lt hrem_lt]
      by_cases hltM : shapeCapFn sh k < rem
      · refine ⟨1, s2a, by omega, Steps.of_eq hstMB rfl rfl, ?_, ?_, fun r _ => hregMB r (by simp), hmemMB⟩
        · simp only [hs2a, SymState.toState_pc, unrankSymMinBr.res, E.eval, CmpOp.eval, hs2_7, hs2_14,
            hcmpM, hltM, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        · rw [hregMB .x7 (by decide), hs2_7, hhi_def, Nat.min_eq_left (by omega)]
      · have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 15) := by
          simp only [hs2a, SymState.toState_pc, unrankSymMinBr.res, E.eval, CmpOp.eval, hs2_7, hs2_14,
            hcmpM, hltM, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        have hsubMM : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) unrankBlkMinMv := by
          simpa [unrankBlkMinMv] using CodeAt.sub hcode 15 1 (by decide)
        have hstMM := symRun_reloc unrankSymMinMv unrankIndepMinMv hsubMM s2a hs2a_pc
          (by simp [Result.obligs, unrankSymMinMv.res, Oblig.all])
        set s2b := unrankSymMinMv.res.st.toState s2a (unrankSymMinMv.res.pc.eval s2a + ((base + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs2b
        have hregMM : RegsPreserved [.x7] s2a s2b := SymState.regsPreserved (by decide) s2a _
        have hmemMM : ∀ a, s2b.getMem a = s2a.getMem a := SymState.memEq_of_nil unrankMemNilMinMv s2a _
        refine ⟨2, s2b, by omega, Steps.of_eq (hstMB.trans hstMM) rfl rfl, ?_, ?_, ?_, ?_⟩
        · simp only [hs2b, SymState.toState_pc, unrankSymMinMv.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        · simp only [hs2b, SymState.toState_getReg, unrankSymMinMv.res, RegFile.get, E.eval,
            hregMB .x14 (by decide), hs2_14, hhi_def]
          exact congrArg (BitVec.ofNat 64) (Nat.min_eq_right (by omega)).symm
        · intro r hr; rw [hregMM r hr, hregMB r (by simp)]
        · intro a; rw [hmemMM a, hmemMB a]
    obtain ⟨stM, s3, hstM_le, hstM, hs3_pc, hs3_7, hregM, hmemM⟩ := hmin_step
    -- [16..17]: `li t3, 0; beqz t2, unrank_pick_done`
    have hsubDI : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) unrankBlkDInit := by
      simpa [unrankBlkDInit] using CodeAt.sub hcode 16 2 (by decide)
    have hstDI := symRun_reloc unrankSymDInit unrankIndepDInit hsubDI s3 hs3_pc
      (by simp [Result.obligs, unrankSymDInit.res, Oblig.all])
    set s4 := unrankSymDInit.res.st.toState s3 (unrankSymDInit.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs4
    have hregDI : RegsPreserved [.x28] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemDI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil unrankMemNilDInit s3 _
    have hreg04 : RegsPreserved [.x6, .x7, .x28] s s4 := fun r hr => by
      rw [hregDI r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregM r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregLbu r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregKA r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem04 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmemDI a, hmemM a, hmemLbu a, hmemKA a]
    have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 0 := by
      simp [hs4, unrankSymDInit.res, RegFile.get, E.eval]
    -- Inner `d` scan -> `s5` at `base + 4*26` with `(t3, a1) = pick ...`
    set pickRes := RankedWords.pick (shapeSwFn sh (k + 1)) (shapeCapFn sh k) rem rk with hpick_def
    have hhi_le_rem : hi ≤ rem := Nat.min_le_right _ _
    have hhi_lt64 : hi < 2 ^ 64 := lt_of_le_of_lt hhi_le_rem hrem_lt
    have hpick_step : ∃ stD s5, stD ≤ 8 * shapeSum sh ∧ Steps image s4 stD stD s5 ∧
        s5.pc = base + BitVec.ofNat 64 (4 * 26) ∧
        s5.getReg .x28 = BitVec.ofNat 64 pickRes.1 ∧
        s5.getReg .x11 = BitVec.ofNat 64 pickRes.2 ∧
        RegsPreserved [.x11, .x28, .x29, .x30] s4 s5 ∧
        (∀ a, s5.getMem a = s4.getMem a) := by
      cases hhi0 : hi with
      | zero =>
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 26) := by
          simp only [hs4, SymState.toState_pc, unrankSymDInit.res, E.eval, CmpOp.eval, hs3_7, hhi0]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨0, s4, by omega, Steps.refl s4, hs4_pc, ?_, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        · simp only [hpick_def, RankedWords.pick, ← hhi_def, hhi0, RankedWords.scan]; exact hs4_28
        · simp only [hpick_def, RankedWords.pick, ← hhi_def, hhi0, RankedWords.scan]
          rw [hreg04 .x11 (by decide), h11]
      | succ hi' =>
        have hne0 : (BitVec.ofNat 64 (hi' + 1) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega : hi' + 1 < 2 ^ 64)] at this; simp at this
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp only [hs4, SymState.toState_pc, unrankSymDInit.res, E.eval, CmpOp.eval, hs3_7, hhi0, hne0,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨stD, s5, hstD_le, hstD, hs5_pc, hs5_28, hs5_11, hregD, hmemD⟩ :=
          unrank_d_loop hcode sh k rem (hi' + 1) hk_lt hrem (by omega) (hi' + 1) 0 rk (by omega) (by omega) hrk
            s4 (rodataAt_of_memEq hro hmem04) hs4_pc
            (by rw [hreg04 .x11 (by decide), h11])
            (by rw [hreg04 .x14 (by decide), h14])
            (by rw [hreg04 .x15 (by decide), h15])
            (by rw [hregDI .x7 (by decide), hs3_7, hhi0]) hs4_28
        refine ⟨stD, s5, by omega, hstD, hs5_pc, ?_, ?_, hregD, hmemD⟩
        · simp only [hpick_def, RankedWords.pick, ← hhi_def, hhi0]; exact hs5_28
        · simp only [hpick_def, RankedWords.pick, ← hhi_def, hhi0]; exact hs5_11
    obtain ⟨stD, s5, hstD_le, hstD, hs5_pc, hs5_28, hs5_11, hreg45, hmem45⟩ := hpick_step
    have hreg05 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x30] s s5 :=
      hreg04.trans hreg45 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem05 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hmem45 a, hmem04 a]
    -- [26..32]: store `out[k] = d`, update `rem -= d`, `sw += 36`, `k += 1`, loop if `k + 1 < shapeLen sh`
    have hsubKP : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) unrankBlkKPost := by
      simpa [unrankBlkKPost] using CodeAt.sub hcode 26 7 (by decide)
    have hs5_12 : s5.getReg .x12 = outPtr := by rw [hreg05 .x12 (by decide), h12]
    have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 (shapeLen sh) := by rw [hreg05 .x13 (by decide), h13]
    have hs5_14 : s5.getReg .x14 = BitVec.ofNat 64 rem := by rw [hreg05 .x14 (by decide), h14]
    have hs5_15 : s5.getReg .x15 = DATA_BASE + BitVec.ofNat 64 (576 + 36 * (shapeSwRow sh + k)) := by
      rw [hreg05 .x15 (by decide), h15]
    have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 k := by rw [hreg05 .x16 (by decide), h16]
    have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have houtAddr : outPtr + (BitVec.ofNat 64 k <<< 3) = outPtr + BitVec.ofNat 64 (8 * k) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [bv_shl_ofNat_toNat k 3 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]; ring
    have houtAddr' : (BitVec.ofNat 64 k <<< 3) + outPtr = outPtr + BitVec.ofNat 64 (8 * k) := by
      rw [BitVec.add_comm]; exact houtAddr
    have hoblKP : unrankSymKPost.res.obligs s5 := by
      simp only [Result.obligs, unrankSymKPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hs5_12, hs5_16, hsh3, BitVec.add_zero, houtAddr, houtAddr', and_true, true_and]
      apply accessValid_of_nat
      · simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] at hrng ⊢; omega
      · simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hrng ⊢; omega
    have hstKP := symRun_reloc unrankSymKPost unrankIndepKPost hsubKP s5 hs5_pc hoblKP
    set s6 := unrankSymKPost.res.st.toState s5 (unrankSymKPost.res.pc.eval s5 + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hs6
    have hregKP : RegsPreserved [.x14, .x15, .x16, .x29] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemKP_out : MemEqOutside [(outPtr.toNat + 8 * k, outPtr.toNat + 8 * (k + 1))] s5 s6 := by
      rw [hs6]
      apply SymState.memEqOutside s5 _
      intro kv hkv a ha
      have h0 := ha (outPtr.toNat + 8 * k, outPtr.toNat + 8 * (k + 1)) (by simp)
      simp only [unrankSymKPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq
      simp only [Addr.eval, E.eval, BinOp.eval, hs5_12, hs5_16, hsh3, BitVec.add_zero, houtAddr, houtAddr'] at heq
      have := congrArg BitVec.toNat heq
      simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hrng this; omega
    have hs6_slot : s6.getMem (outPtr + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 pickRes.1 := by
      simp only [hs6, SymState.toState_getMem, unrankSymKPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs5_12, hs5_16, hsh3, BitVec.add_zero, houtAddr, houtAddr', ↓reduceIte, hs5_28]
    have hreg06 : RegsPreserved [.x6, .x7, .x11, .x14, .x15, .x16, .x28, .x29, .x30] s s6 :=
      hreg05.trans hregKP (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem06 : MemEqOutside [(outPtr.toNat + 8 * k, outPtr.toNat + 8 * shapeLen sh)] s s6 := fun a ha => by
      have h0 := ha (outPtr.toNat + 8 * k, outPtr.toNat + 8 * shapeLen sh) (by simp)
      rw [hmemKP_out a (fun rng hrng => by simp at hrng; subst hrng; omega), hmem05 a]
    have hst06 : Steps image s (1 + 1 + stM + 2 + stD + 7) (1 + 1 + stM + 2 + stD + 7) s6 :=
      Steps.of_eq (((((hstKA.trans hstLbu).trans hstM).trans hstDI).trans hstD).trans hstKP)
        (by simp [unrankSymKAddr.res, unrankSymDInit.res, unrankSymKPost.res])
        (by simp [unrankSymKAddr.res, unrankSymDInit.res, unrankSymKPost.res])
    have hcmpK : (BitVec.ofNat 64 k + 1#64).ult (BitVec.ofNat 64 (shapeLen sh)) =
        decide (k + 1 < shapeLen sh) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hshLen_lt]
    cases m with
    | zero =>
      have hnotlt : ¬ (k + 1 < shapeLen sh) := by omega
      have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 33) := by
        simp only [hs6, SymState.toState_pc, unrankSymKPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_16, hs5_13, hcmpK, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨1 + 1 + stM + 2 + stD + 7, s6, by omega, hst06, hs6_pc, ?_, hreg06, hmem06⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simpa [unrankWith, ← hpick_def] using hs6_slot
    | succ m' =>
      have hltK : k + 1 < shapeLen sh := by omega
      have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [hs6, SymState.toState_pc, unrankSymKPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_16, hs5_13, hcmpK, hltK, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hpick_le : pickRes.1 ≤ rem := by
        have := scan_le_bound (shapeSwFn sh (k + 1)) rem hi 0 rk
        simp only [hpick_def, RankedWords.pick, ← hhi_def] at this ⊢; omega
      have hpick_rk : pickRes.2 ≤ rk := by
        simp only [hpick_def, RankedWords.pick]; exact scan_snd_le _ _ _ _ _
      have hro6 : RodataAt s6 := hro.of_memEqOutside hmem06 (fun rng hrng' => by
        simp at hrng'; subst hrng'; exact hrng)
      have hs6_14 : s6.getReg .x14 = BitVec.ofNat 64 (rem - pickRes.1) := by
        simp only [hs6, SymState.toState_getReg, unrankSymKPost.res, RegFile.get, E.eval, BinOp.eval,
          hs5_14, hs5_28]
        exact bv_ofNat_sub hpick_le hrem_lt
      have hs6_15 : s6.getReg .x15 = DATA_BASE + BitVec.ofNat 64 (576 + 36 * (shapeSwRow sh + (k + 1))) := by
        simp only [hs6, SymState.toState_getReg, unrankSymKPost.res, RegFile.get, E.eval, BinOp.eval, hs5_15]
        rw [BitVec.add_assoc, bv_ofNat_add]
        exact congrArg (DATA_BASE + BitVec.ofNat 64 ·) (by omega)
      have hs6_16 : s6.getReg .x16 = BitVec.ofNat 64 (k + 1) := by
        simp only [hs6, SymState.toState_getReg, unrankSymKPost.res, RegFile.get, E.eval, BinOp.eval, hs5_16]
        exact bv_ofNat_add k 1
      obtain ⟨stT, t, hstT_le, hstT, htpc, htmem, hreg6T, hmem6T⟩ :=
        ih (k + 1) (rem - pickRes.1) pickRes.2 (by omega) (by omega) (by omega) (by omega)
          s6 hro6 hs6_pc
          (by rw [hreg06 .x5 (by decide), h5])
          (by rw [hregKP .x11 (by decide), hs5_11])
          (by rw [hreg06 .x12 (by decide), h12])
          (by rw [hreg06 .x13 (by decide), h13])
          hs6_14 hs6_15 hs6_16
      have hmulStep : (m' + 1 + 1) * (13 + 8 * shapeSum sh) =
          (13 + 8 * shapeSum sh) + (m' + 1) * (13 + 8 * shapeSum sh) := by ring
      refine ⟨(1 + 1 + stM + 2 + stD + 7) + stT, t, by omega, hst06.trans hstT, htpc, ?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero, unrankWith, ← hpick_def, List.getD_cons_zero]
          rw [hmem6T (outPtr + BitVec.ofNat 64 (8 * k)) (fun rng hrng => by
            simp at hrng; subst hrng; left
            simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hrng ⊢; omega)]
          exact hs6_slot
        | succ j' =>
          have hidx : k + (j' + 1) = (k + 1) + j' := by omega
          rw [hidx, htmem j' (by omega)]
          simp [unrankWith, ← hpick_def]
      · exact hreg06.trans hreg6T (fun _ h => h) (fun _ h => h)
      · exact hmem06.trans (hmem6T.mono (fun a ha rng hrng => by
          simp at hrng; subst hrng
          have h0 := ha (outPtr.toNat + 8 * k, outPtr.toNat + 8 * shapeLen sh) (by simp)
          omega))

/-- Full specification of `unrank_shape` (`CODE_unrank_shape`, 34 insns). -/
theorem unrankShape_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_shape) (s : MachineState)
    (hro : RodataAt s) (hpc : s.pc = base) (sh : Fin 4) (rank : Nat) (hrk : rank < 2 ^ 64)
    (outPtr : Word) (hal : outPtr.toNat % 8 = 0)
    (hrng : outPtr.toNat + 8 * shapeLen sh ≤ DATA_BASE.toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 sh.val)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s.getReg .x12 = outPtr) :
    ∃ st t,
      st ≤ 13 + shapeLen sh * (13 + 8 * shapeSum sh) ∧
      Steps image s st st t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin (shapeLen sh),
        t.getMem (outPtr + BitVec.ofNat 64 (8 * j.val)) =
          BitVec.ofNat 64 ((shapeDigits sh rank).getD j.val 0)) ∧
      RegsPreserved unrankShapeClob s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * shapeLen sh)] s t := by
  have hsubS : CodeAt image base unrankBlkSetup := by
    simpa [unrankBlkSetup] using CodeAt.sub hcode 0 12 (by decide)
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hmetaAddr : 0xfffd70#64 + (BitVec.ofNat 64 sh.val <<< 3) = DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val) := by
    apply BitVec.eq_of_toNat_eq
    have := sh.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat sh.val 3 (by decide) (by omega)]
    simp only [DATA_BASE, BitVec.toNat_ofNat]; omega
  have hmetaAddr' : (BitVec.ofNat 64 sh.val <<< 3) + 0xfffd70#64 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val) := by
    rw [BitVec.add_comm]; exact hmetaAddr
  have hmetaAl : (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val)).toNat % 8 = 0 := by
    have := sh.isLt; simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hoblS : unrankSymSetup.res.obligs s := by
    simp only [Result.obligs, unrankSymSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0]
    fin_cases sh <;> decide
  have hstS := symRun_reloc unrankSymSetup unrankIndepSetup hsubS s hpc hoblS
  set s1 := unrankSymSetup.res.st.toState s (unrankSymSetup.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hs1, SymState.toState_pc, unrankSymSetup.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregS : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16] s s1 := SymState.regsPreserved (by decide) s _
  have hmemS : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil unrankMemNilSetup s _
  have hroMeta := hro.shapeMeta sh
  have hbyte : ∀ b : Nat, b < 8 →
      extractByte (s.getMem (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val))) b =
        s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + b)) := fun b hb => by
    have := sh.isLt
    have hge := getByte_aligned_eq s DATA_BASE (by decide) (68 + sh.val) b hb (by simp [DATA_BASE]; omega)
    have ha1 : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * (68 + sh.val) + b)) =
        DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + b) := by
      apply BitVec.eq_of_toNat_eq; simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ha2 : DATA_BASE + BitVec.ofNat 64 (8 * (68 + sh.val)) =
        DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val) :=
      congrArg (DATA_BASE + BitVec.ofNat 64 ·) (by omega)
    rw [ha1, ha2] at hge; exact hge.symm
  have hs1_5 : s1.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val) := by
    simp only [hs1, SymState.toState_getReg, unrankSymSetup.res, RegFile.get, E.eval, BinOp.eval,
      ha0, hsh3, hmetaAddr, hmetaAddr']
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 (shapeLen sh) := by
    simp only [hs1, SymState.toState_getReg, unrankSymSetup.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, ha0, hsh3, hmetaAddr, hmetaAddr', BitVec.add_zero]
    rw [hbyte 5 (by decide), hroMeta.1, bv_ofNat_zext8 _ (by fin_cases sh <;> decide)]
  have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (shapeSum sh) := by
    simp only [hs1, SymState.toState_getReg, unrankSymSetup.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, ha0, hsh3, hmetaAddr, hmetaAddr', BitVec.add_zero]
    rw [hbyte 6 (by decide), hroMeta.2.1, bv_ofNat_zext8 _ (by fin_cases sh <;> decide)]
  have hs1_15 : s1.getReg .x15 = DATA_BASE + BitVec.ofNat 64 (576 + 36 * (shapeSwRow sh + 0)) := by
    simp only [hs1, SymState.toState_getReg, unrankSymSetup.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, ha0, hsh3, hmetaAddr, hmetaAddr', BitVec.add_zero,
      show (2#64 : Word).toNat % 64 = 2 from rfl]
    rw [hbyte 7 (by decide), hroMeta.2.2, bv_ofNat_zext8 _ (by fin_cases sh <;> decide)]
    apply BitVec.eq_of_toNat_eq
    have hsw : 9 * shapeSwRow sh < 256 := by fin_cases sh <;> decide
    rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat (9 * shapeSwRow sh) 2 (by decide) (by omega)]
    simp only [DATA_BASE, BitVec.toNat_ofNat]; omega
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 0 := by
    simp [hs1, unrankSymSetup.res, RegFile.get, E.eval]
  obtain ⟨stL, s2, hstL_le, hstL, hs2_pc, hs2_mem, hreg12, hmem12⟩ :=
    unrank_k_loop hcode sh outPtr hal hrng (shapeLen sh) 0 (shapeSum sh) rank (by simp)
      (by fin_cases sh <;> decide) le_rfl hrk s1 (rodataAt_of_memEq hro hmemS) hs1_pc hs1_5
      (by rw [hregS .x11 (by decide), ha1])
      (by rw [hregS .x12 (by decide), ha2])
      hs1_13 hs1_14 hs1_15 hs1_16
  have hret := Steps.of_ret hcode 33 rfl s2 hs2_pc
  refine ⟨12 + stL + 1, s2.setPC (s2.getReg .x1 &&& ~~~1#64), by omega,
    Steps.of_eq ((hstS.trans hstL).trans hret) (by simp [unrankSymSetup.res])
      (by simp [unrankSymSetup.res]), ?_, ?_, ?_, ?_⟩
  · change s2.getReg .x1 &&& ~~~1#64 = _
    rw [hreg12 .x1 (by decide), hregS .x1 (by decide)]
  · intro j
    rw [MachineState.getMem_setPC]
    simpa [shapeDigits] using hs2_mem j.val j.isLt
  · intro r hr
    rw [MachineState.getReg_setPC, hreg12 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregS r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    rw [MachineState.getMem_setPC, hmem12 a (by simpa using ha), hmemS a]

/-! ============================================================================
    SECTION 3: `check_hmsg` (`CODE_check_hmsg`, 18 insns)
    ============================================================================ -/

private def chBlk0 : List (BitVec 32) := CODE_check_hmsg.take 8
private def chBlk1 : List (BitVec 32) := (CODE_check_hmsg.drop 8).take 3
private def chBlk2 : List (BitVec 32) := (CODE_check_hmsg.drop 11).take 3
private def chBlkOk : List (BitVec 32) := (CODE_check_hmsg.drop 14).take 1
private def chBlkFail : List (BitVec 32) := (CODE_check_hmsg.drop 16).take 1

shrincs_block chSym0 := symRun {} chBlk0 0x1000#64 12
shrincs_block chSym1 := symRun {} chBlk1 0x1000#64 6
shrincs_block chSym2 := symRun {} chBlk2 0x1000#64 6
shrincs_block chSymOk := symRun {} chBlkOk 0x1000#64 4
shrincs_block chSymFail := symRun {} chBlkFail 0x1000#64 4

private theorem chIndep0 : allPcIndep chBlk0 = true := by decide
private theorem chIndep1 : allPcIndep chBlk1 = true := by decide
private theorem chIndep2 : allPcIndep chBlk2 = true := by decide
private theorem chIndepOk : allPcIndep chBlkOk = true := by decide
private theorem chIndepFail : allPcIndep chBlkFail = true := by decide

private theorem chMemNil0 : chSym0.res.st.mem = [] := rfl
private theorem chMemNil1 : chSym1.res.st.mem = [] := rfl
private theorem chMemNil2 : chSym2.res.st.mem = [] := rfl
private theorem chMemNilOk : chSymOk.res.st.mem = [] := rfl
private theorem chMemNilFail : chSymFail.res.st.mem = [] := rfl

def checkHMsgClob : List Reg := [.x5, .x6, .x7, .x10, .x28]

/-- Full specification of `check_hmsg` (`CODE_check_hmsg`, 18 insns). -/
theorem checkHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_check_hmsg) (s : MachineState)
    (hro : RodataAt s) (hpc : s.pc = base) (ans : BitVec 256)
    (hm0 : s.getMem ADDR_DIG = ans.extractLsb' 0 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64) :
    ∃ st t,
      st ≤ 16 ∧
      Steps image s st st t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgAccept ans then 1#64 else 0#64) ∧
      RegsPreserved checkHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hbc := rodataAt_bgsConsts hro
  have hsub0 : CodeAt image base chBlk0 := by simpa [chBlk0] using CodeAt.sub hcode 0 8 (by decide)
  have hst0 := symRun_reloc chSym0 chIndep0 hsub0 s hpc
    (by simp [Result.obligs, chSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s1 := chSym0.res.st.toState s (chSym0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hreg0 : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chMemNil0 s _
  set w0 := ans.extractLsb' 0 64
  set w2 := ans.extractLsb' 128 64
  set w3 := ans.extractLsb' 192 64
  have hfailFrom : ∀ (u : MachineState), u.pc = base + BitVec.ofNat 64 (4 * 16) →
      ∃ t, Steps image u 2 2 t ∧ t.pc = u.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
        RegsPreserved [.x10] u t ∧ (∀ a, t.getMem a = u.getMem a) := fun u hupc => by
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) chBlkFail := by
      simpa [chBlkFail] using CodeAt.sub hcode 16 1 (by decide)
    have hstF := symRun_reloc chSymFail chIndepFail hsubF u hupc
      (by simp [Result.obligs, chSymFail.res, Oblig.all])
    set u1 := chSymFail.res.st.toState u (chSymFail.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [hu1, SymState.toState_pc, chSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregF : RegsPreserved [.x10] u u1 := SymState.regsPreserved (by decide) u _
    have hmemF : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil chMemNilFail u _
    have hret := Steps.of_ret hcode 17 rfl u1 hu1_pc
    refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hstF.trans hret) rfl rfl,
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hregF .x1 (by decide)],
      by rw [MachineState.getReg_setPC]; simp [hu1, chSymFail.res, RegFile.get, E.eval],
      fun r hr => by rw [MachineState.getReg_setPC, hregF r hr],
      fun a => by rw [MachineState.getMem_setPC, hmemF a]⟩
  have hc0 : (!(w0 >>> 37).ult 1209#64) = decide (BGS_GATE_LIM ≤ (w0 >>> BGS_GATE_SHIFT).toNat) := by
    rw [bv_uge_eq]; rfl
  by_cases h0 : (w0 >>> BGS_GATE_SHIFT).toNat < BGS_GATE_LIM
  · -- Passed gate check -> `[8..10]`
    have hge0 : ¬ (BGS_GATE_LIM ≤ (w0 >>> BGS_GATE_SHIFT).toNat) := by omega
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
      simp only [hs1, SymState.toState_pc, chSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        show (0x1060#64 : Word) = ADDR_DIG from rfl, hm0,
        show (37#64 : Word).toNat % 64 = 37 from rfl, hc0, hge0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hs1_5 : s1.getReg .x5 = ADDR_DIG := by simp [hs1, chSym0.res, RegFile.get, E.eval, ADDR_DIG]
    have hs1_6 : s1.getReg .x6 = DATA_BASE + 512#64 := by simp [hs1, chSym0.res, RegFile.get, E.eval, DATA_BASE]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) chBlk1 := by
      simpa [chBlk1] using CodeAt.sub hcode 8 3 (by decide)
    have hobl1 : chSym1.res.obligs s1 := by
      simp only [Result.obligs, chSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_5, hs1_6, BitVec.add_zero]
      decide
    have hst1 := symRun_reloc chSym1 chIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := chSym1.res.st.toState s1 (chSym1.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hs2
    have hreg1 : RegsPreserved [.x7, .x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil chMemNil1 s1 _
    have hc1 : (!w2.ult (BitVec.ofNat 64 BGS_LIM2)) = decide (BGS_LIM2 ≤ w2.toNat) := by
      rw [bv_uge_eq, bv_ofNat_toNat_of_lt bgs_lim2_lt]
    by_cases h1 : w2.toNat < BGS_LIM2
    · -- Passed w2 check -> `[11..13]`
      have hge1 : ¬ (BGS_LIM2 ≤ w2.toNat) := by omega
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [hs2, SymState.toState_pc, chSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_5, hs1_6,
          BitVec.add_zero, hmem0, hm2, hbc.1, hc1, hge1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hs2_5 : s2.getReg .x5 = ADDR_DIG := by rw [hreg1 .x5 (by decide), hs1_5]
      have hs2_6 : s2.getReg .x6 = DATA_BASE + 512#64 := by rw [hreg1 .x6 (by decide), hs1_6]
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) chBlk2 := by
        simpa [chBlk2] using CodeAt.sub hcode 11 3 (by decide)
      have hobl2 : chSym2.res.obligs s2 := by
        simp only [Result.obligs, chSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_5, hs2_6]
        decide
      have hst2 := symRun_reloc chSym2 chIndep2 hsub2 s2 hs2_pc hobl2
      set s3 := chSym2.res.st.toState s2 (chSym2.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs3
      have hreg2 : RegsPreserved [.x7, .x28] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil chMemNil2 s2 _
      have hc2 : (!w3.ult (BitVec.ofNat 64 BGS_LIM3)) = decide (BGS_LIM3 ≤ w3.toNat) := by
        rw [bv_uge_eq, bv_ofNat_toNat_of_lt bgs_lim3_lt]
      have hbc3 : s.getMem (DATA_BASE + 512#64 + 16#64) = BitVec.ofNat 64 BGS_LIM3 := by
        rw [show (DATA_BASE + 512#64 + 16#64 : Word) = DATA_BASE + 528#64 from rfl]; exact hbc.2.2.1
      have hw0_eq : (ans.extractLsb' 0 64).toNat >>> BGS_GATE_SHIFT = (w0 >>> BGS_GATE_SHIFT).toNat := by
        simp [w0, BitVec.toNat_ushiftRight]
      by_cases h2 : w3.toNat < BGS_LIM3
      · -- Accept! `[14..15]`
        have hge2 : ¬ (BGS_LIM3 ≤ w3.toNat) := by omega
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 14) := by
          simp only [hs3, SymState.toState_pc, chSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_5, hs2_6,
            hmem1, hmem0, hm3, hbc3, hc2, hge2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) chBlkOk := by
          simpa [chBlkOk] using CodeAt.sub hcode 14 1 (by decide)
        have hstOk := symRun_reloc chSymOk chIndepOk hsubOk s3 hs3_pc
          (by simp [Result.obligs, chSymOk.res, Oblig.all])
        set s4 := chSymOk.res.st.toState s3 (chSymOk.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs4
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 15) := by
          simp only [hs4, SymState.toState_pc, chSymOk.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregOk : RegsPreserved [.x10] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmemOk : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil chMemNilOk s3 _
        have hret := Steps.of_ret hcode 15 rfl s4 hs4_pc
        refine ⟨16, s4.setPC (s4.getReg .x1 &&& ~~~1#64), le_rfl,
          Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hstOk).trans hret) (by decide) (by decide),
          ?_, ?_, ?_, ?_⟩
        · change s4.getReg .x1 &&& ~~~1#64 = _
          rw [hregOk .x1 (by decide), hreg2 .x1 (by decide), hreg1 .x1 (by decide), hreg0 .x1 (by decide)]
        · have hacc : hmsgAccept ans = true := by
            simp only [hmsgAccept, hmsgAcceptWords, Bool.and_eq_true, decide_eq_true_eq, hw0_eq]
            exact ⟨⟨h0, h1⟩, h2⟩
          rw [hacc, if_pos rfl, MachineState.getReg_setPC]; simp [hs4, chSymOk.res, RegFile.get, E.eval]
        · intro r hr
          rw [MachineState.getReg_setPC,
            hregOk r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        · intro a; rw [MachineState.getMem_setPC, hmemOk a, hmem2 a, hmem1 a, hmem0 a]
      · -- Fail at w3 -> `[16..17]`
        have hge2 : BGS_LIM3 ≤ w3.toNat := by omega
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [hs3, SymState.toState_pc, chSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_5, hs2_6,
            hmem1, hmem0, hm3, hbc3, hc2, hge2, decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := hfailFrom s3 hs3_pc
        have hacc : hmsgAccept ans = false := by
          simp only [hmsgAccept, hmsgAcceptWords, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inr h2
        refine ⟨16, t, le_rfl,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
        · rw [htpc, hreg2 .x1 (by decide), hreg1 .x1 (by decide), hreg0 .x1 (by decide)]
        · rw [hacc, if_neg Bool.false_ne_true, ht10]
        · intro r hr
          rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        · intro a; rw [hmemF a, hmem2 a, hmem1 a, hmem0 a]
    · -- Fail at w2 -> `[16..17]`
      have hge1 : BGS_LIM2 ≤ w2.toNat := by omega
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 16) := by
        simp only [hs2, SymState.toState_pc, chSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_5, hs1_6,
          BitVec.add_zero, hmem0, hm2, hbc.1, hc1, hge1, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := hfailFrom s2 hs2_pc
      have hacc : hmsgAccept ans = false := by
        simp only [hmsgAccept, hmsgAcceptWords, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inl (Or.inr h1)
      refine ⟨13, t, by decide, Steps.of_eq ((hst0.trans hst1).trans hstF) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
      · rw [htpc, hreg1 .x1 (by decide), hreg0 .x1 (by decide)]
      · rw [hacc, if_neg Bool.false_ne_true, ht10]
      · intro r hr
        rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · intro a; rw [hmemF a, hmem1 a, hmem0 a]
  · -- Fail at gate -> `[16..17]`
    have hge0 : BGS_GATE_LIM ≤ (w0 >>> BGS_GATE_SHIFT).toNat := by omega
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [hs1, SymState.toState_pc, chSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        show (0x1060#64 : Word) = ADDR_DIG from rfl, hm0,
        show (37#64 : Word).toNat % 64 = 37 from rfl, hc0, hge0, decide_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := hfailFrom s1 hs1_pc
    have hw0_eq : (ans.extractLsb' 0 64).toNat >>> BGS_GATE_SHIFT = (w0 >>> BGS_GATE_SHIFT).toNat := by
      simp [w0, BitVec.toNat_ushiftRight]
    have hacc : hmsgAccept ans = false := by
      simp only [hmsgAccept, hmsgAcceptWords, Bool.and_eq_false_iff, decide_eq_false_iff_not, hw0_eq]
      exact Or.inl (Or.inl h0)
    refine ⟨10, t, by decide, Steps.of_eq (hst0.trans hstF) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
    · rw [htpc, hreg0 .x1 (by decide)]
    · rw [hacc, if_neg Bool.false_ne_true, ht10]
    · intro r hr
      rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    · intro a; rw [hmemF a, hmem0 a]


end ShrincsGolfCandidate.F5_2871.Machine.CommonSub
