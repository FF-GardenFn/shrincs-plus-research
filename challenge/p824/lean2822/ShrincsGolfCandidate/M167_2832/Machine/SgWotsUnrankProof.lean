import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankR
import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof

/-!
# `M167_2832` Full `unrank_wots_mitm` Specification (`SgWotsUnrankProof.lean`)

Composes prologue (`0..13`), `uwm_split_spec` (`14..123`), `divmod128_64_spec` (`124`),
`uwm_L_loop` (`132..169`), `uwm_R_loop` (`174..212`), digit-21 pad & `step1Idx` scan (`213..226`),
and epilogue (`227..241`) into `unrankWotsMitM_spec`, matching `WotsCode.unrankWots` and
`WotsCode.step1Idx` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankR

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Glue Blocks (`0..13`, `125..131`, `170..173`, `213..240`) -/

private def uwmPro     : List (BitVec 32) := CODE_unrank_wots_mitm.take 14
private def uwmPostDm  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 125).take 7
private def uwmRInit   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 170).take 4
private def uwmPadChk  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 213).take 2
private def uwmPadWr   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 215).take 1
private def uwmS1Init  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 216).take 2
private def uwmS1Body  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 218).take 4
private def uwmS1Next  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 222).take 2
private def uwmS1Miss  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 224).take 1
private def uwmS1Hit   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 225).take 1
private def uwmS1Store : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 226).take 1
private def uwmEp      : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 227).take 14

shrincs_block uwmProSym     := symRun {} uwmPro     0x1000#64 20
shrincs_block uwmPostDmSym  := symRun {} uwmPostDm  0x1000#64 12
shrincs_block uwmRInitSym   := symRun {} uwmRInit   0x1000#64 8
shrincs_block uwmPadChkSym  := symRun {} uwmPadChk  0x1000#64 5
shrincs_block uwmPadWrSym   := symRun {} uwmPadWr   0x1000#64 4
shrincs_block uwmS1InitSym  := symRun {} uwmS1Init  0x1000#64 5
shrincs_block uwmS1BodySym  := symRun {} uwmS1Body  0x1000#64 8
shrincs_block uwmS1NextSym  := symRun {} uwmS1Next  0x1000#64 5
shrincs_block uwmS1MissSym  := symRun {} uwmS1Miss  0x1000#64 4
shrincs_block uwmS1HitSym   := symRun {} uwmS1Hit   0x1000#64 4
shrincs_block uwmS1StoreSym := symRun {} uwmS1Store 0x1000#64 4
shrincs_block uwmEpSym      := symRun {} uwmEp      0x1000#64 20

private theorem uwmIndepPro     : allPcIndep uwmPro     = true := rfl
private theorem uwmIndepPostDm  : allPcIndep uwmPostDm  = true := rfl
private theorem uwmIndepRInit   : allPcIndep uwmRInit   = true := rfl
private theorem uwmIndepPadChk  : allPcIndep uwmPadChk  = true := rfl
private theorem uwmIndepPadWr   : allPcIndep uwmPadWr   = true := rfl
private theorem uwmIndepS1Init  : allPcIndep uwmS1Init  = true := rfl
private theorem uwmIndepS1Body  : allPcIndep uwmS1Body  = true := rfl
private theorem uwmIndepS1Next  : allPcIndep uwmS1Next  = true := rfl
private theorem uwmIndepS1Miss  : allPcIndep uwmS1Miss  = true := rfl
private theorem uwmIndepS1Hit   : allPcIndep uwmS1Hit   = true := rfl
private theorem uwmIndepS1Store : allPcIndep uwmS1Store = true := rfl
private theorem uwmIndepEp      : allPcIndep uwmEp      = true := rfl

private def uwmPostDmClob : List Reg := [.x10, .x11, .x12, .x25, .x26, .x27]
private def uwmRInitClob  : List Reg := [.x5, .x10, .x11, .x12]
private def uwmS1Clob     : List Reg := [.x5, .x6, .x7, .x28]
private def uwmEpRegs     : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

private theorem uwmPresPro     : regFilePreserved [.x2]         uwmProSym.res.st.regs     = true := rfl
private theorem uwmPresPostDm  : regFilePreserved uwmPostDmClob uwmPostDmSym.res.st.regs  = true := rfl
private theorem uwmPresRInit   : regFilePreserved uwmRInitClob  uwmRInitSym.res.st.regs   = true := rfl
private theorem uwmPresPadChk  : regFilePreserved [.x5]         uwmPadChkSym.res.st.regs  = true := rfl
private theorem uwmPresPadWr   : regFilePreserved []            uwmPadWrSym.res.st.regs   = true := rfl
private theorem uwmPresS1Init  : regFilePreserved [.x5, .x6]    uwmS1InitSym.res.st.regs  = true := rfl
private theorem uwmPresS1Body  : regFilePreserved [.x7, .x28]   uwmS1BodySym.res.st.regs  = true := rfl
private theorem uwmPresS1Next  : regFilePreserved [.x5]         uwmS1NextSym.res.st.regs  = true := rfl
private theorem uwmPresS1Miss  : regFilePreserved []            uwmS1MissSym.res.st.regs  = true := rfl
private theorem uwmPresS1Hit   : regFilePreserved [.x6]         uwmS1HitSym.res.st.regs   = true := rfl
private theorem uwmPresS1Store : regFilePreserved []            uwmS1StoreSym.res.st.regs = true := rfl
private theorem uwmPresEp      : regFilePreserved uwmEpRegs     uwmEpSym.res.st.regs      = true := rfl

private theorem uwmMemPostDm  : uwmPostDmSym.res.st.mem  = [] := rfl
private theorem uwmMemRInit   : uwmRInitSym.res.st.mem   = [] := rfl
private theorem uwmMemPadChk  : uwmPadChkSym.res.st.mem  = [] := rfl
private theorem uwmMemS1Init  : uwmS1InitSym.res.st.mem  = [] := rfl
private theorem uwmMemS1Body  : uwmS1BodySym.res.st.mem  = [] := rfl
private theorem uwmMemS1Next  : uwmS1NextSym.res.st.mem  = [] := rfl
private theorem uwmMemS1Miss  : uwmS1MissSym.res.st.mem  = [] := rfl
private theorem uwmMemS1Hit   : uwmS1HitSym.res.st.mem   = [] := rfl
private theorem uwmMemEp      : uwmEpSym.res.st.mem      = [] := rfl

/-! ### Section 2: `step1Idx` Scan Loop (`216..226`) -/

private theorem find?_range_zero (p : Nat → Bool) (i : Nat) :
    (List.range' i 0).find? p = none := rfl

private theorem find?_range_succ (p : Nat → Bool) (i rem' : Nat) :
    (List.range' i (rem' + 1)).find? p =
      if p i then some i else (List.range' (i + 1) rem').find? p := by
  simp only [List.range'_succ, List.find?_cons]; cases p i <;> rfl

private def uwmBodyKeep : List Reg := [.x2, .x3, .x4, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

private theorem uwmKeep_not_dm : ∀ r ∈ uwmBodyKeep, r ∉ divmod128Clob := by decide
private theorem uwmKeep_ne_x1  : ∀ r ∈ uwmBodyKeep, r ≠ .x1 := by decide
private theorem uwmKeep_not_pd : ∀ r ∈ uwmBodyKeep, r ∉ uwmPostDmClob := by decide
private theorem uwmKeep_not_ri : ∀ r ∈ uwmBodyKeep, r ∉ uwmRInitClob := by decide
private theorem uwmKeep_not_L  : ∀ r ∈ uwmBodyKeep, r ∉ uwmLClob := by decide

private theorem not_mem_callerClob_cases (r : Reg) (hr : r ∉ callerClob) :
    r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨
    r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨
    r = .x25 ∨ r = .x26 ∨ r = .x27 := by
  cases r <;> simp only [callerClob, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, or_self] at hr <;>
    first | exact absurd (by decide) hr | decide

private theorem uwm_s1i_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (ly : Nat) (_hly : ly < 4) (digs : WotsDigits) :
    ∀ (rem i : Nat), i + rem = htL ly → 0 < rem →
    ∀ (s : MachineState),
      s.pc = base + 0x368#64 →
      WotsDigsInMem s digs (htL ly) →
      s.getReg .x8  = BitVec.ofNat 64 (htL ly) →
      s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      s.getReg .x5  = BitVec.ofNat 64 i →
      s.getReg .x6  = 0#64 →
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 8 * rem ∧
        t.pc = base + 0x388#64 ∧
        RegsPreserved uwmS1Clob s t ∧
        MemEqOutside [] s t ∧
        t.getReg .x6 = BitVec.ofNat 64 (((List.range' i rem).find? (fun c => wotsNat digs c == htW ly - 2)).getD 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 64 := htW_le_64 ly
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ rem' ih =>
    intro i hir _ s hpc hdigs h8 h22 h27 h5 h6
    have hi_lt : i < htL ly := by omega
    have hi_sh3 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have haddr_nat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
    have hblkB := symRun_reloc uwmS1BodySym uwmIndepS1Body (CodeAt.sub hcode 218 4 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, uwmS1BodySym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, h5, h27, hi_sh3, BitVec.add_zero]
          exact accessValid_of_align8 (by rw [haddr_nat]; omega) (by rw [haddr_nat]; omega))
    set s1 := uwmS1BodySym.res.st.toState s (uwmS1BodySym.res.pc.eval s + ((base + 0x368#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemS1Body s _
    have hs1pr : RegsPreserved [.x7, .x28] s s1 := regsPreserved_of_sym uwmPresS1Body s _
    have hdig_lt : wotsNat digs i < 64 := by
      unfold wotsNat; rw [dif_pos (by omega)]; exact (digs ⟨i, by omega⟩).isLt
    have hld : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (wotsNat digs i) :=
      hdigs i hi_lt
    by_cases hhit : wotsNat digs i = htW ly - 2
    · have hs1pc : s1.pc = base + 0x384#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1BodySym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                rw [sh_3, h5, h27, h22, hi_sh3, hld, hhit]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x368#64 0x101c#64 0x384#64 (by decide)
      have hblkH := symRun_reloc uwmS1HitSym uwmIndepS1Hit (CodeAt.sub hcode 225 1 (by decide)) s1 hs1pc (by trivial)
      set t := uwmS1HitSym.res.st.toState s1 (uwmS1HitSym.res.pc.eval s1 + ((base + 0x384#64) - 0x1000#64))
      have htpc : t.pc = base + 0x388#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1HitSym.res, E.eval]
        exact bv_reloc_off base 0x384#64 0x1004#64 0x388#64 (by decide)
      refine ⟨_, _, t, hblkB.trans hblkH, by dsimp only [uwmS1BodySym.res, uwmS1HitSym.res]; omega,
        htpc, (hs1pr.sgWeaken (by decide)).sgComp ((regsPreserved_of_sym uwmPresS1Hit s1 _).sgWeaken (by decide)),
        hs1m.trans (memEqOutside_of_sym_empty uwmMemS1Hit s1 _), ?_⟩
      rw [find?_range_succ, if_pos (beq_iff_eq.mpr hhit), Option.getD_some]
      rw [SymState.toState_getReg]; dsimp only [uwmS1HitSym.res, RegFile.get, E.eval]
      exact (hs1pr .x5 (by simp)).trans h5
    · have hs1pc : s1.pc = base + 0x378#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmS1BodySym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                 rw [sh_3, h5, h27, h22, hi_sh3, hld, beq_eq_false_iff_ne]
                                 exact sg_bv_ofNat_ne (by omega) (by omega) hhit)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x368#64 0x1010#64 0x378#64 (by decide)
      have hblkNx := symRun_reloc uwmS1NextSym uwmIndepS1Next (CodeAt.sub hcode 222 2 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmS1NextSym.res.st.toState s1 (uwmS1NextSym.res.pc.eval s1 + ((base + 0x378#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemS1Next s1 _)
      have hs2pr1 : RegsPreserved [.x5] s1 s2 := regsPreserved_of_sym uwmPresS1Next s1 _
      have hs2pr : RegsPreserved uwmS1Clob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
      have h5_next : s1.getReg .x5 + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [hs1pr .x5 (by simp), h5, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hult : BitVec.ult (s1.getReg .x5 + 1#64) (s1.getReg .x8) = true ↔ i + 1 < htL ly := by
        rw [bv_ult_iff, h5_next, hs1pr .x8 (by simp), h8, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      cases rem' with
      | zero =>
        have hs2pc : s2.pc = base + 0x380#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmS1NextSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp (by omega)))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x378#64 0x1008#64 0x380#64 (by decide)
        have hblkMs := symRun_reloc uwmS1MissSym uwmIndepS1Miss (CodeAt.sub hcode 224 1 (by decide)) s2 hs2pc (by trivial)
        set t := uwmS1MissSym.res.st.toState s2 (uwmS1MissSym.res.pc.eval s2 + ((base + 0x380#64) - 0x1000#64))
        have htpc : t.pc = base + 0x388#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmS1MissSym.res, E.eval]
          exact bv_reloc_off base 0x380#64 0x1008#64 0x388#64 (by decide)
        have htpr2 : RegsPreserved [] s2 t := regsPreserved_of_sym uwmPresS1Miss s2 _
        refine ⟨_, _, t, (hblkB.trans hblkNx).trans hblkMs,
          by dsimp only [uwmS1BodySym.res, uwmS1NextSym.res, uwmS1MissSym.res]; omega,
          htpc, hs2pr.sgComp (htpr2.sgWeaken (by simp)), hs2m.trans (memEqOutside_of_sym_empty uwmMemS1Miss s2 _), ?_⟩
        rw [find?_range_succ, if_neg (by simp [hhit]), find?_range_zero, Option.getD_none]
        exact (htpr2 .x6 (by simp)).trans ((hs2pr1 .x6 (by simp)).trans ((hs1pr .x6 (by simp)).trans h6))
      | succ rem'' =>
        have hs2pc : s2.pc = base + 0x368#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmS1NextSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult.mpr (by omega))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x378#64 0xff0#64 0x368#64 (by decide)
        have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 (i + 1) := by
          rw [SymState.toState_getReg]; dsimp only [uwmS1NextSym.res, RegFile.get, E.eval, BinOp.eval]; exact h5_next
        obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, ht6⟩ :=
          ih (i + 1) (by omega) (by omega) s2 hs2pc
            (hdigs.of_memEqOutside hs2m (by simp))
            ((hs2pr .x8 (by simp [uwmS1Clob])).trans h8)
            ((hs2pr .x22 (by simp [uwmS1Clob])).trans h22)
            ((hs2pr .x27 (by simp [uwmS1Clob])).trans h27)
            hs2_5 ((hs2pr1 .x6 (by simp)).trans ((hs1pr .x6 (by simp)).trans h6))
        refine ⟨_, _, t, (hblkB.trans hblkNx).trans hstR,
          by dsimp only [uwmS1BodySym.res, uwmS1NextSym.res]; omega,
          htpc, hs2pr.sgComp htpr, hs2m.trans htm, ?_⟩
        rw [find?_range_succ, if_neg (by simp [hhit])]; exact ht6

/-! ### Section 3: Body (`base + 0x38` → `base + 0x38c`) & Full `unrankWotsMitM_spec` -/

private theorem uwm_body_spec {image : Image}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm)
    (hdm : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly)
    (s1 : MachineState) (hs1pc : s1.pc = SG_PC_unrank_wots_mitm + 0x38#64)
    (hro : RodataAt s1)
    (hdpA : Dp0TableAt s1 ADDR_DP0_A 11 43 418)
    (hdpB : Dp0TableAt s1 ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s1)
    (ha0 : s1.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s1.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    let digs := unrankWots ly rank
    ∃ st cyc t,
      Steps image s1 st cyc t ∧
      cyc ≤ 49500 ∧
      t.pc = SG_PC_unrank_wots_mitm + 0x38c#64 ∧
      t.getReg .x2 = s1.getReg .x2 ∧
      t.getReg .x3 = s1.getReg .x3 ∧
      t.getReg .x4 = s1.getReg .x4 ∧
      MemEqOutside [(0x1260, 0x1318)] s1 t ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat digs 21) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_unrank_wots_mitm
  have hW2 : 2 ≤ htW ly := htW_ge_2 ly
  have hW54 : htW ly ≤ 54 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htW]
  have hV463 : htV ly ≤ 471 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htV]
  have hl0_pos : 0 < htHalfL0 ly := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL0]
  have hl0_11 : htHalfL0 ly ≤ 11 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL0]
  have hl1_pos : 0 < htHalfL1 ly := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1]
  have hl1_11 : htHalfL1 ly ≤ 11 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1]
  have hL_eq : htHalfL0 ly + htHalfL1 ly = htL ly := (htL_eq_half_add ly).symm
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hdp_cur : Dp0TableAt s1 (htDp0Base ly) 11 (htW ly) (htV ly) := by
    rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, htW, htV]
  have hdpLo : 0x10000 ≤ (htDp0Base ly).toNat := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B]
  have hdpHi : (htDp0Base ly).toNat ≤ 0x30000 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B]
  have hdp8 : (htDp0Base ly).toNat % 8 = 0 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B]
  -- 1. Split (`14..123`)
  obtain ⟨stSp, cycSp, s2, hstSp, hcycSp, hs2pc, hs2pr, hs2m, hs2_8, hs2_9, hs2_18, hs2_19, hs2_20, hs2_21, hs2_22,
    hs2_23, hs2_24, hs2_10, hs2_11, hs2_12⟩ :=
    uwm_split_spec hcode ly rank hly hrk s1 hs1pc hro hdpA hdpB hcum ha0 ha1 ha2
  set spM := mitmSplit ly rank
  set s0 := spM.1; set c0 := spM.2.1; set rem := spM.2.2.1; set rCnt := spM.2.2.2
  have hprops := mitmSplit_props ly rank hly hrk
  dsimp only [spM, s0, c0, rem, rCnt] at hprops
  obtain ⟨hs0V, hc01, hrem128, hrPos, hr63, hrkL_lt, hrkR_lt, hunrank_eq⟩ := hprops
  -- 2. Call `divmod_128_64` (`124`)
  have hf_call : fetch image s2 = some (.base (.JAL .x1 0x1ff960#21)) := by
    rw [CodeAt.fetch_at hcode 124 0x961ff0ef#32 rfl s2 hs2pc]; rfl
  have hstCall := Steps.of_jal_ra hf_call
  set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1ff960#21)
  have hs3pc : s3.pc = SG_PC_divmod_128_64 := by
    change s2.pc + signExtend21 0x1ff960#21 = SG_PC_divmod_128_64
    rw [hs2pc]; decide
  have hs3_x1 : s3.getReg .x1 = base + 0x1f4#64 := by
    change s2.pc + 4#64 = base + 0x1f4#64; rw [hs2pc]; decide
  have hV_eq : (BitVec.ofNat 64 rem).toNat + (BitVec.ofNat 64 (rem / 2 ^ 64)).toNat * 2 ^ 64 = rem := by
    have hhi : rem / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hrem128)
    rw [BitVec.toNat_ofNat, bv_ofNat_toNat_of_lt hhi, Nat.mul_comm]; exact Nat.mod_add_div rem (2 ^ 64)
  obtain ⟨s4, stDm, cycDm, _, hcycDm, hstDm, hs4pc', hs4_10, hs4_11, hs4_12, hs4pr3, hs4m3⟩ :=
    divmod128_64_spec hdm s3 hs3pc (BitVec.ofNat 64 rem) (BitVec.ofNat 64 (rem / 2 ^ 64)) rCnt hrPos hr63
      hs2_10 hs2_11 hs2_12
  have hs4pc : s4.pc = base + 0x1f4#64 := by rw [hs4pc', hs3_x1]; decide
  have hs4m2 : MemEqOutside [] s2 s4 := fun a _ => hs4m3 a
  have hq64 : rem / rCnt < 2 ^ 64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc01 with h0 | h1
    · rw [h0] at hrkL_lt; exact lt_trans hrkL_lt (lt_trans (dpCnt_zero_lt_pow63 hW2 hW54 hl0_11) (by decide))
    · rw [h1] at hrkL_lt; exact lt_trans hrkL_lt (lt_trans (dpCnt_one_lt_pow63 hW2 hW54 hl0_11) (by decide))
  have hs4_10' : s4.getReg .x10 = BitVec.ofNat 64 (rem / rCnt) := by
    rw [hs4_10, hV_eq, Nat.mod_eq_of_lt hq64]
  have hs4_12' : s4.getReg .x12 = BitVec.ofNat 64 (rem % rCnt) := by rw [hs4_12, hV_eq]
  have hs4_keep : ∀ r, r ∈ uwmBodyKeep →
      s4.getReg r = s2.getReg r := fun r hr =>
    (hs4pr3 r (uwmKeep_not_dm r hr)).trans (by
      change ((s2.setReg .x1 (s2.pc + 4#64)).setPC _).getReg r = s2.getReg r
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (uwmKeep_ne_x1 r hr).symm])
  -- 3. Post-divmod setup (`125..131`)
  have hblkPD := symRun_reloc uwmPostDmSym uwmIndepPostDm (CodeAt.sub hcode 125 7 (by decide)) s4 hs4pc (by trivial)
  set s5 := uwmPostDmSym.res.st.toState s4 (uwmPostDmSym.res.pc.eval s4 + ((base + 0x1f4#64) - 0x1000#64))
  have hs5pc : s5.pc = base + 0x210#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmPostDmSym.res, E.eval]
    exact bv_reloc_off base 0x1f4#64 0x101c#64 0x210#64 (by decide)
  have hs5m4 : MemEqOutside [] s4 s5 := memEqOutside_of_sym_empty uwmMemPostDm s4 _
  have hs5pr4 : RegsPreserved uwmPostDmClob s4 s5 := regsPreserved_of_sym uwmPresPostDm s4 _
  have hs5_keep : ∀ r, r ∈ uwmBodyKeep →
      s5.getReg r = s2.getReg r := fun r hr =>
    (hs5pr4 r (uwmKeep_not_pd r hr)).trans (hs4_keep r hr)
  have hs5_25 : s5.getReg .x25 = BitVec.ofNat 64 (rem / rCnt) := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]; exact hs4_10'
  have hs5_26 : s5.getReg .x26 = BitVec.ofNat 64 (rem % rCnt) := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]; exact hs4_12'
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 s0 := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]
    exact (hs4_keep .x23 (by decide)).trans hs2_23
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 c0 := by
    rw [SymState.toState_getReg]; dsimp only [uwmPostDmSym.res, RegFile.get, E.eval]
    exact (hs4_keep .x24 (by decide)).trans hs2_24
  have hs5_12 : s5.getReg .x12 = BitVec.ofNat 64 0 := by rw [SymState.toState_getReg]; rfl
  have hs5_27 : s5.getReg .x27 = ADDR_WOTS_DIGS := by
    rw [SymState.toState_getReg]; rfl
  have hm_1_5 : MemEqOutside [] s1 s5 := (hs2m.trans hs4m2).trans hs5m4
  -- 4. Left-half loop (`132..169`)
  obtain ⟨stL, cycL, s6, hstL, hcycL, hs6pc, hs6pr5, hs6m5, hs6get⟩ :=
    uwm_L_loop hcode (htW ly) (htV ly) (htHalfL0 ly) hW2 hW54 hV463 hl0_11 hdpLo hdpHi hdp8
      (htHalfL0 ly) 0 s0 c0 (rem / rCnt) (Nat.zero_add _) hl0_pos hs0V hc01 hrkL_lt
      s5 hs5pc (hdp_cur.of_memEqOutside hm_1_5 le_rfl (by omega) (by omega) (by simp))
      ((hs5_keep .x19 (by decide)).trans hs2_19) ((hs5_keep .x20 (by decide)).trans hs2_20)
      ((hs5_keep .x22 (by decide)).trans hs2_22) hs5_27 hs5_10 hs5_11 hs5_12 hs5_25
  -- 5. Setup for right half (`170..173`)
  have hblkRI := symRun_reloc uwmRInitSym uwmIndepRInit (CodeAt.sub hcode 170 4 (by decide)) s6 hs6pc (by trivial)
  set s7 := uwmRInitSym.res.st.toState s6 (uwmRInitSym.res.pc.eval s6 + ((base + 0x2a8#64) - 0x1000#64))
  have hs7pc : s7.pc = base + 0x2b8#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmRInitSym.res, E.eval]
    exact bv_reloc_off base 0x2a8#64 0x1010#64 0x2b8#64 (by decide)
  have hs7m6 : MemEqOutside [] s6 s7 := memEqOutside_of_sym_empty uwmMemRInit s6 _
  have hs7pr6 : RegsPreserved uwmRInitClob s6 s7 := regsPreserved_of_sym uwmPresRInit s6 _
  have hs7_keep : ∀ r, r ∈ uwmBodyKeep →
      s7.getReg r = s2.getReg r := fun r hr =>
    (hs7pr6 r (uwmKeep_not_ri r hr)).trans ((hs6pr5 r (uwmKeep_not_L r hr)).trans (hs5_keep r hr))
  have hs7_10 : s7.getReg .x10 = BitVec.ofNat 64 (htV ly - s0) := by
    rw [SymState.toState_getReg]; dsimp only [uwmRInitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [(hs6pr5 .x18 (by simp [uwmLClob])).trans ((hs5_keep .x18 (by decide)).trans hs2_18),
        (hs6pr5 .x23 (by simp [uwmLClob])).trans ((hs5_keep .x23 (by decide)).trans hs2_23),
        bv_ofNat_sub hs0V (by omega)]
  have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 (1 - c0) := by
    rw [SymState.toState_getReg]; dsimp only [uwmRInitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [(hs6pr5 .x24 (by simp [uwmLClob])).trans ((hs5_keep .x24 (by decide)).trans hs2_24),
        show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub hc01 (by decide)]
  have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 0 := by rw [SymState.toState_getReg]; rfl
  have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 (rem % rCnt) :=
    (hs7pr6 .x26 (by simp [uwmRInitClob])).trans ((hs6pr5 .x26 (by simp [uwmLClob])).trans hs5_26)
  have hs7_27 : s7.getReg .x27 = ADDR_WOTS_DIGS :=
    (hs7pr6 .x27 (by simp [uwmRInitClob])).trans ((hs6pr5 .x27 (by simp [uwmLClob])).trans hs5_27)
  have hs7_dp : Dp0TableAt s7 (htDp0Base ly) 11 (htW ly) (htV ly) :=
    ((hdp_cur.of_memEqOutside hm_1_5 le_rfl (by omega) (by omega) (by simp)).of_memEqOutside hs6m5 le_rfl (by omega) (by omega)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; omega)).of_memEqOutside hs7m6 le_rfl (by omega) (by omega) (by simp)
  -- 6. Right-half loop (`174..212`)
  obtain ⟨stR, cycR, s8, hstR, hcycR, hs8pc, hs8pr7, hs8m7, hs8get⟩ :=
    uwm_R_loop hcode (htW ly) (htV ly) (htHalfL0 ly) (htHalfL1 ly) hW2 hW54 hV463 hl0_11 hl1_11 hdpLo hdpHi hdp8
      (htHalfL1 ly) 0 (htV ly - s0) (1 - c0) (rem % rCnt) (Nat.zero_add _) hl1_pos (by omega) (by omega) hrkR_lt
      s7 hs7pc hs7_dp
      ((hs7_keep .x19 (by decide)).trans hs2_19) ((hs7_keep .x20 (by decide)).trans hs2_20)
      ((hs7_keep .x21 (by decide)).trans hs2_21) ((hs7_keep .x22 (by decide)).trans hs2_22)
      hs7_27 hs7_10 hs7_11 hs7_12 hs7_26
  -- Combine left & right digits in s8
  set uL := unrankExact (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem / rCnt)
  set uR := unrankAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0) (rem % rCnt)
  have huL_spec := unrankExact_spec (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem / rCnt) hrkL_lt
  have huR_spec := unrankAtMost_spec (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0) (rem % rCnt) (by omega) hrkR_lt
  have hs8_digs : WotsDigsInMem s8 (unrankWots ly rank) (htL ly) := by
    intro c hc
    have hget_dig : wotsNat (unrankWots ly rank) c = (uL ++ uR).getD c 0 := by
      unfold wotsNat unrankWots listToWotsDigits
      rw [dif_pos (by omega), hunrank_eq]; dsimp only
      have hmem_lt : (uL ++ uR).getD c 0 < 64 := by
        have hc_len : c < (uL ++ uR).length := by rw [List.length_append, huL_spec.1, huR_spec.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_len, Option.getD_some]
        have hmem := List.getElem_mem hc_len
        rcases List.mem_append.mp hmem with hmL | hmR
        · exact lt_of_lt_of_le (huL_spec.2.2.1 _ hmL) (htW_le_64 ly)
        · exact lt_of_lt_of_le (huR_spec.2.2.1 _ hmR) (htW_le_64 ly)
      rw [dif_pos hmem_lt]
    rw [hget_dig]
    by_cases hcl : c < htHalfL0 ly
    · have hnat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)).toNat = 0x1260 + 8 * c := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
      have hpres := (hs8m7 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat]; omega)).trans (hs7m6 _ (by simp))
      rw [hpres, show 8 * c = 8 * (0 + c) by omega, hs6get c hcl]
      congr 1; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [huL_spec.1]; exact hcl)]
    · have hcr : c - htHalfL0 ly < htHalfL1 ly := by omega
      have hidx : htHalfL0 ly + 0 + (c - htHalfL0 ly) = c := by omega
      have hgetR := hs8get (c - htHalfL0 ly) hcr
      rw [hidx] at hgetR; rw [hgetR]; congr 1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [huL_spec.1]; omega), huL_spec.1]
  have hs8_8  : s8.getReg .x8  = BitVec.ofNat 64 (htL ly)     := (hs8pr7 .x8  (by simp [uwmRClob])).trans ((hs7_keep .x8  (by decide)).trans hs2_8)
  have hs8_22 : s8.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := (hs8pr7 .x22 (by simp [uwmRClob])).trans ((hs7_keep .x22 (by decide)).trans hs2_22)
  have hs8_27 : s8.getReg .x27 = ADDR_WOTS_DIGS               := (hs8pr7 .x27 (by simp [uwmRClob])).trans hs7_27
  have hs8_x2 : s8.getReg .x2  = s1.getReg .x2                := (hs8pr7 .x2  (by simp [uwmRClob])).trans ((hs7_keep .x2  (by decide)).trans (hs2pr .x2 (by decide)))
  have hs8_x3 : s8.getReg .x3  = s1.getReg .x3                := (hs8pr7 .x3  (by simp [uwmRClob])).trans ((hs7_keep .x3  (by decide)).trans (hs2pr .x3 (by decide)))
  have hs8_x4 : s8.getReg .x4  = s1.getReg .x4                := (hs8pr7 .x4  (by simp [uwmRClob])).trans ((hs7_keep .x4  (by decide)).trans (hs2pr .x4 (by decide)))
  have hm_5_8 : MemEqOutside [(0x1260, 0x1318)] s5 s8 := by
    have h6 : MemEqOutside [(0x1260, 0x1318)] s5 s6 := hs6m5.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)
    have h8 : MemEqOutside [(0x1260, 0x1318)] s7 s8 := hs8m7.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)
    exact (h6.trans (sgMemEq_nil_weaken hs7m6)).trans h8
  -- 7. Pad digit 21 if htL ly = 21 (`213..215`)
  have hblkPC := symRun_reloc uwmPadChkSym uwmIndepPadChk (CodeAt.sub hcode 213 2 (by decide)) s8 hs8pc (by trivial)
  set s9a := uwmPadChkSym.res.st.toState s8 (uwmPadChkSym.res.pc.eval s8 + ((base + 0x354#64) - 0x1000#64))
  have hs9am : MemEqOutside [] s8 s9a := memEqOutside_of_sym_empty uwmMemPadChk s8 _
  have hs9apr : RegsPreserved [.x5] s8 s9a := regsPreserved_of_sym uwmPresPadChk s8 _
  have hpad : ∃ stP cycP s9, Steps image s8 stP cycP s9 ∧ cycP ≤ 3 ∧ s9.pc = base + 0x360#64 ∧
      RegsPreserved [.x5] s8 s9 ∧ MemEqOutside [(0x1308, 0x1310)] s8 s9 ∧
      WotsDigsInMem s9 (unrankWots ly rank) (htL ly) ∧
      s9.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat (unrankWots ly rank) 21) := by
    by_cases hL22eq : htL ly = 22
    · have hs9apc : s9a.pc = base + 0x360#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmPadChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs8_8, hL22eq]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x354#64 0x100c#64 0x360#64 (by decide)
      refine ⟨_, _, s9a, hblkPC, by dsimp only [uwmPadChkSym.res]; decide, hs9apc, hs9apr,
        sgMemEq_nil_weaken hs9am, hs8_digs.of_memEqOutside hs9am (by simp), ?_⟩
      rw [hs9am _ (by simp)]
      have h21 := hs8_digs 21 (by omega)
      simpa [show BitVec.ofNat 64 (8 * 21) = (168#64 : Word) from rfl] using h21
    · have hL21eq : htL ly = 21 := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl
        · exfalso; exact hL22eq rfl
        · exfalso; exact hL22eq rfl
        · rfl
        · exfalso; exact hL22eq rfl
      have hs9apc : s9a.pc = base + 0x35c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmPadChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs8_8, hL21eq]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x354#64 0x1008#64 0x35c#64 (by decide)
      have hs9a_27 : s9a.getReg .x27 = ADDR_WOTS_DIGS := (hs9apr .x27 (by simp)).trans hs8_27
      have hblkPW := symRun_reloc uwmPadWrSym uwmIndepPadWr (CodeAt.sub hcode 215 1 (by decide)) s9a hs9apc
        (by dsimp only [Result.obligs, Oblig.all, uwmPadWrSym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs9a_27]; decide)
      set s9 := uwmPadWrSym.res.st.toState s9a (uwmPadWrSym.res.pc.eval s9a + ((base + 0x35c#64) - 0x1000#64))
      have hs9pc : s9.pc = base + 0x360#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmPadWrSym.res, E.eval]
        exact bv_reloc_off base 0x35c#64 0x1004#64 0x360#64 (by decide)
      have hs9m_a : MemEqOutside [(0x1308, 0x1310)] s9a s9 := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmPadWrSym.res] at hkv
        simp only [List.mem_singleton] at hkv; subst hkv
        dsimp only [Addr.eval, E.eval]; rw [hs9a_27]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_WOTS_DIGS] at h
      have hs9m : MemEqOutside [(0x1308, 0x1310)] s8 s9 := (sgMemEq_nil_weaken hs9am).trans hs9m_a
      have hw21 : wotsNat (unrankWots ly rank) 21 = 0 := by
        unfold wotsNat unrankWots listToWotsDigits; rw [dif_pos (by decide), hunrank_eq]; dsimp only
        have hlen21 : (uL ++ uR).length = 21 := by rw [List.length_append, huL_spec.1, huR_spec.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; rfl
      refine ⟨_, _, s9, hblkPC.trans hblkPW, by dsimp only [uwmPadChkSym.res, uwmPadWrSym.res]; decide,
        hs9pc, hs9apr.sgComp ((regsPreserved_of_sym uwmPresPadWr s9a _).sgWeaken (by simp)), hs9m,
        hs8_digs.of_memEqOutside hs9m (fun c hc r hr => by
          simp only [List.mem_singleton] at hr; subst hr; left
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega), ?_⟩
      rw [hw21, SymState.toState_getMem]; dsimp only [uwmPadWrSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs9a_27])]; rfl
  obtain ⟨stP, cycP, s9, hstP, hcycP, hs9pc, hs9pr8, hs9m8, hs9_digs, hs9_21⟩ := hpad
  -- 8. `step1Idx` scan (`216..226`)
  have hblkSI := symRun_reloc uwmS1InitSym uwmIndepS1Init (CodeAt.sub hcode 216 2 (by decide)) s9 hs9pc (by trivial)
  set s10 := uwmS1InitSym.res.st.toState s9 (uwmS1InitSym.res.pc.eval s9 + ((base + 0x360#64) - 0x1000#64))
  have hs10pc : s10.pc = base + 0x368#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmS1InitSym.res, E.eval]
    exact bv_reloc_off base 0x360#64 0x1008#64 0x368#64 (by decide)
  have hs10m9 : MemEqOutside [] s9 s10 := memEqOutside_of_sym_empty uwmMemS1Init s9 _
  have hs10pr9 : RegsPreserved [.x5, .x6] s9 s10 := regsPreserved_of_sym uwmPresS1Init s9 _
  obtain ⟨stS1, cycS1, s11, hstS1, hcycS1, hs11pc, hs11pr10, hs11m10, hs11_6⟩ :=
    uwm_s1i_loop hcode ly hly (unrankWots ly rank) (htL ly) 0 (Nat.zero_add _) (by omega) s10 hs10pc
      (hs9_digs.of_memEqOutside hs10m9 (by simp))
      ((hs10pr9 .x8  (by simp)).trans ((hs9pr8 .x8  (by simp)).trans hs8_8))
      ((hs10pr9 .x22 (by simp)).trans ((hs9pr8 .x22 (by simp)).trans hs8_22))
      ((hs10pr9 .x27 (by simp)).trans ((hs9pr8 .x27 (by simp)).trans hs8_27))
      (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl)
  have hs11_27 : s11.getReg .x27 = ADDR_WOTS_DIGS :=
    (hs11pr10 .x27 (by simp [uwmS1Clob])).trans ((hs10pr9 .x27 (by simp)).trans ((hs9pr8 .x27 (by simp)).trans hs8_27))
  have hblkSt := symRun_reloc uwmS1StoreSym uwmIndepS1Store (CodeAt.sub hcode 226 1 (by decide)) s11 hs11pc
    (by dsimp only [Result.obligs, Oblig.all, uwmS1StoreSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs11_27]; decide)
  set t := uwmS1StoreSym.res.st.toState s11 (uwmS1StoreSym.res.pc.eval s11 + ((base + 0x388#64) - 0x1000#64))
  have htpc : t.pc = base + 0x38c#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmS1StoreSym.res, E.eval]
    exact bv_reloc_off base 0x388#64 0x1004#64 0x38c#64 (by decide)
  have htm11 : MemEqOutside [(0x1310, 0x1318)] s11 t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmS1StoreSym.res] at hkv
    simp only [List.mem_singleton] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs11_27]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_WOTS_DIGS] at h
  have ht_x2 : t.getReg .x2 = s1.getReg .x2 :=
    ((regsPreserved_of_sym uwmPresS1Store s11 _) .x2 (by simp)).trans
      ((hs11pr10 .x2 (by simp [uwmS1Clob])).trans ((hs10pr9 .x2 (by simp)).trans ((hs9pr8 .x2 (by simp)).trans hs8_x2)))
  have ht_x3 : t.getReg .x3 = s1.getReg .x3 :=
    ((regsPreserved_of_sym uwmPresS1Store s11 _) .x3 (by simp)).trans
      ((hs11pr10 .x3 (by simp [uwmS1Clob])).trans ((hs10pr9 .x3 (by simp)).trans ((hs9pr8 .x3 (by simp)).trans hs8_x3)))
  have ht_x4 : t.getReg .x4 = s1.getReg .x4 :=
    ((regsPreserved_of_sym uwmPresS1Store s11 _) .x4 (by simp)).trans
      ((hs11pr10 .x4 (by simp [uwmS1Clob])).trans ((hs10pr9 .x4 (by simp)).trans ((hs9pr8 .x4 (by simp)).trans hs8_x4)))
  have hm_8_t : MemEqOutside [(0x1260, 0x1318)] s8 t := by
    have h9 : MemEqOutside [(0x1260, 0x1318)] s8 s9 := hs9m8.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by decide, by decide⟩)
    have ht : MemEqOutside [(0x1260, 0x1318)] s11 t := htm11.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by decide, by decide⟩)
    exact ((h9.trans (sgMemEq_nil_weaken hs10m9)).trans (sgMemEq_nil_weaken hs11m10)).trans ht
  have ht_s1i : t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly (unrankWots ly rank)) := by
    rw [SymState.toState_getMem]; dsimp only [uwmS1StoreSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs11_27])]
    dsimp only [E.eval]; rw [hs11_6, step1Idx, List.range_eq_range']
  refine ⟨_, _, t, ((((((((hstSp.trans hstCall).trans hstDm).trans hblkPD).trans hstL).trans hblkRI).trans hstR).trans hstP).trans hblkSI).trans (hstS1.trans hblkSt),
    by dsimp only [uwmPostDmSym.res, uwmRInitSym.res, uwmS1InitSym.res, uwmS1StoreSym.res]; omega,
    htpc, ht_x2, ht_x3, ht_x4, ((sgMemEq_nil_weaken hm_1_5).trans hm_5_8).trans hm_8_t,
    (hs9_digs.of_memEqOutside (hs10m9.trans hs11m10) (by simp)).of_memEqOutside htm11 (fun c hc r hr => by
      simp only [List.mem_singleton] at hr; subst hr; left
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega),
    (htm11 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)).trans
      ((hs11m10 _ (by simp)).trans ((hs10m9 _ (by simp)).trans hs9_21)),
    ht_s1i⟩

/-- Full specification of `unrank_wots_mitm` (`CODE_unrank_wots_mitm`, 242 insns) in `signImage`:
    writes `WotsDigsInMem t digs (htL ly)`, digit-21 pad `0` (for `ly = 2`), and
    `step1Idx ly digs` at `ADDR_WOTS_DIGS + 22*8` for `digs = unrankWots ly rank`. -/
theorem unrankWotsMitM_spec {image : Image}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm)
    (hdm : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm)
    (hro : RodataAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 418)
    (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hspLo : 0x100000 ≤ (s.getReg .x2).toNat) (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    let digs := unrankWots ly rank
    ∃ st cyc t,
      Steps image s st cyc t ∧
      cyc ≤ 50000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 112, (s.getReg .x2).toNat), (0x1260, 0x1318)] s t ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat digs 21) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hro_lo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_unrank_wots_mitm
  set sp := s.getReg .x2
  have hsp16M : sp.toNat ≤ 0x1000000 := by omega
  have hsp_sub_eq : ∀ (c : Word) (off : Nat), 0 < off → off ≤ 112 → c = BitVec.ofNat 64 (2 ^ 64 - off) →
      sp + c = BitVec.ofNat 64 (sp.toNat - off) := by
    intro c off hpos hoff hc; subst hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have : sp.toNat + (2 ^ 64 - off) = 2 ^ 64 + (sp.toNat - off) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsp_valid : ∀ (c : Word) (off : Nat), 8 ≤ off → off ≤ 112 → off % 8 = 0 →
      c = BitVec.ofNat 64 (2 ^ 64 - off) → accessValid (sp + c) 8 = true := by
    intro c off h8lo hoff h8 hc
    rw [hsp_sub_eq c off (by omega) hoff hc]
    exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hsp16  : sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16)  := hsp_sub_eq _ 16  (by decide) (by decide) rfl
  have hsp24  : sp + 0xffffffffffffffe8#64 = BitVec.ofNat 64 (sp.toNat - 24)  := hsp_sub_eq _ 24  (by decide) (by decide) rfl
  have hsp32  : sp + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (sp.toNat - 32)  := hsp_sub_eq _ 32  (by decide) (by decide) rfl
  have hsp40  : sp + 0xffffffffffffffd8#64 = BitVec.ofNat 64 (sp.toNat - 40)  := hsp_sub_eq _ 40  (by decide) (by decide) rfl
  have hsp48  : sp + 0xffffffffffffffd0#64 = BitVec.ofNat 64 (sp.toNat - 48)  := hsp_sub_eq _ 48  (by decide) (by decide) rfl
  have hsp56  : sp + 0xffffffffffffffc8#64 = BitVec.ofNat 64 (sp.toNat - 56)  := hsp_sub_eq _ 56  (by decide) (by decide) rfl
  have hsp64  : sp + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (sp.toNat - 64)  := hsp_sub_eq _ 64  (by decide) (by decide) rfl
  have hsp72  : sp + 0xffffffffffffffb8#64 = BitVec.ofNat 64 (sp.toNat - 72)  := hsp_sub_eq _ 72  (by decide) (by decide) rfl
  have hsp80  : sp + 0xffffffffffffffb0#64 = BitVec.ofNat 64 (sp.toNat - 80)  := hsp_sub_eq _ 80  (by decide) (by decide) rfl
  have hsp88  : sp + 0xffffffffffffffa8#64 = BitVec.ofNat 64 (sp.toNat - 88)  := hsp_sub_eq _ 88  (by decide) (by decide) rfl
  have hsp96  : sp + 0xffffffffffffffa0#64 = BitVec.ofNat 64 (sp.toNat - 96)  := hsp_sub_eq _ 96  (by decide) (by decide) rfl
  have hsp104 : sp + 0xffffffffffffff98#64 = BitVec.ofNat 64 (sp.toNat - 104) := hsp_sub_eq _ 104 (by decide) (by decide) rfl
  have hsp112 : sp + 0xffffffffffffff90#64 = BitVec.ofNat 64 (sp.toNat - 112) := hsp_sub_eq _ 112 (by decide) (by decide) rfl
  have hsp_eq : s.getReg .x2 = sp := rfl
  -- 1. Prologue (`0..13`)
  have hblkPro := symRun_reloc uwmProSym uwmIndepPro (CodeAt.sub hcode 0 14 (by decide)) s (by rw [hpc]; simp)
    (by dsimp only [Result.obligs, Oblig.all, uwmProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hsp_eq]
        refine ⟨hsp_valid _ 16 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 24 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 32 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 40 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 48 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 56 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 64 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 72 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 80 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 88 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 96 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 104 (by decide) (by decide) (by decide) rfl,
                hsp_valid _ 112 (by decide) (by decide) (by decide) rfl⟩)
  set s1 := uwmProSym.res.st.toState s (uwmProSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x38#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmProSym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x38#64
  have hs1pr : RegsPreserved [.x2] s s1 := regsPreserved_of_sym uwmPresPro s _
  have hs1_sp : s1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := by
    rw [SymState.toState_getReg]; dsimp only [uwmProSym.res, RegFile.get, E.eval, BinOp.eval]
    exact hsp112
  have hs1m : MemEqOutside [(sp.toNat - 112, sp.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        rw [hsp_eq] at h
        first | rw [hsp16] at h | rw [hsp24] at h | rw [hsp32] at h | rw [hsp40] at h
              | rw [hsp48] at h | rw [hsp56] at h | rw [hsp64] at h | rw [hsp72] at h
              | rw [hsp80] at h | rw [hsp88] at h | rw [hsp96] at h | rw [hsp104] at h
              | rw [hsp112] at h
        rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega))
  set slots : List (Nat × Word) :=
    [(16, s.getReg .x27), (24, s.getReg .x26), (32, s.getReg .x25), (40, s.getReg .x24),
     (48, s.getReg .x23), (56, s.getReg .x22), (64, s.getReg .x21), (72, s.getReg .x20),
     (80, s.getReg .x19), (88, s.getReg .x18), (96, s.getReg .x9), (104, s.getReg .x8),
     (112, s.getReg .x1)]
  have hs1_slots_eq : uwmProSym.res.st.mem.map (fun p => (p.1.eval s, p.2.eval s)) =
      slots.map (fun q => (BitVec.ofNat 64 (sp.toNat - q.1), q.2)) := by
    dsimp only [uwmProSym.res, slots, List.map, Addr.eval, E.eval, BinOp.eval]
    rw [hsp_eq, hsp16, hsp24, hsp32, hsp40, hsp48, hsp56, hsp64, hsp72, hsp80, hsp88, hsp96, hsp104, hsp112]
  have hs1_slot : ∀ k v, (k, v) ∈ slots → s1.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hm => by
    rw [SymState.toState_getMem]
    exact memEval_sp_slot hspLo hsp16M hs1_slots_eq (by dsimp only [slots, List.map]; decide)
      (by intro q hq; dsimp only [slots] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)) hm
  -- 2. Body (`14..226`)
  have hs1_ro : RodataAt s1 := hro.of_memEqOutside hs1m
    (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact hspHi)
  have hs1_dpA : Dp0TableAt s1 ADDR_DP0_A 11 43 418 :=
    hdpA.of_memEqOutside hs1m le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_A]; omega)
  have hs1_dpB : Dp0TableAt s1 ADDR_DP0_B 11 53 471 :=
    hdpB.of_memEqOutside hs1m le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_B]; omega)
  have hs1_cum : CumATableAt s1 :=
    hcum.of_memEqOutside hs1m (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; omega)
  obtain ⟨stB, cycB, sB, hstB, hcycB, hsBpc, hsB_sp, hsB_x3, hsB_x4, hsBm1, hsB_digs, hsB_21, hsB_s1i⟩ :=
    uwm_body_spec hcode hdm ly rank hly hrk s1 hs1pc hs1_ro hs1_dpA hs1_dpB hs1_cum
      ((hs1pr .x10 (by simp)).trans ha0) ((hs1pr .x11 (by simp)).trans ha1) ((hs1pr .x12 (by simp)).trans ha2)
  -- 3. Epilogue (`227..240`) + ret (`241`)
  have hsp_ep_eq : ∀ (off : Nat), off ≤ 96 →
      BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (112 - off)) := by
    intro off hoff; rw [bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
  have hsp_ep_valid : ∀ (off : Nat), off ≤ 96 → off % 8 = 0 →
      accessValid (BitVec.ofNat 64 (sp.toNat - 112) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff h8; rw [hsp_ep_eq off hoff]
    exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hsB_sp' : sB.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112) := hsB_sp.trans hs1_sp
  have hblkEp := symRun_reloc uwmEpSym uwmIndepEp (CodeAt.sub hcode 227 14 (by decide)) sB hsBpc
    (by dsimp only [Result.obligs, Oblig.all, uwmEpSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsB_sp']
        refine ⟨hsp_ep_valid 96 (by decide) (by decide), hsp_ep_valid 88 (by decide) (by decide),
                hsp_ep_valid 80 (by decide) (by decide), hsp_ep_valid 72 (by decide) (by decide),
                hsp_ep_valid 64 (by decide) (by decide), hsp_ep_valid 56 (by decide) (by decide),
                hsp_ep_valid 48 (by decide) (by decide), hsp_ep_valid 40 (by decide) (by decide),
                hsp_ep_valid 32 (by decide) (by decide), hsp_ep_valid 24 (by decide) (by decide),
                hsp_ep_valid 16 (by decide) (by decide), hsp_ep_valid 8  (by decide) (by decide),
                by rw [BitVec.add_zero]; exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                     (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩)
  set sE := uwmEpSym.res.st.toState sB (uwmEpSym.res.pc.eval sB + ((base + 0x38c#64) - 0x1000#64))
  have hsEpc : sE.pc = base + 0x3c4#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmEpSym.res, E.eval]
    exact bv_reloc_off base 0x38c#64 0x1038#64 0x3c4#64 (by decide)
  have hsEmB : MemEqOutside [] sB sE := memEqOutside_of_sym_empty uwmMemEp sB _
  have hret := Steps.of_ret hcode 241 rfl sE hsEpc
  set t := sE.setPC (sE.getReg .x1 &&& ~~~1#64)
  have hsB_slot : ∀ k v, (k, v) ∈ slots → sB.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hm => by
    have hk112 : k ≤ 112 := by
      dsimp only [slots] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h <;> (have := (Prod.mk.inj h).1; omega)
    exact (hsBm1 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                       right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs1_slot k v hm)
  have hsE_ra : sE.getReg .x1 = s.getReg .x1 := by
    rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]
    rw [hsB_sp']; exact hsB_slot 112 _ (by simp [slots])
  have hsE_sp : sE.getReg .x2 = sp := by
    rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hsB_sp', show (112#64 : Word) = BitVec.ofNat 64 112 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hrest : ∀ (r : Reg) (off : Nat), off ≤ 96 → (112 - off, s.getReg r) ∈ slots →
      sB.getMem (sB.getReg .x2 + BitVec.ofNat 64 off) = s.getReg r := fun r off hoff hm => by
    rw [hsB_sp', hsp_ep_eq off hoff]; exact hsB_slot (112 - off) _ hm
  have hpres_all : RegsPreserved callerClob s t := by
    intro r hr
    have hnot := not_mem_callerClob_cases r hr
    change sE.getReg r = s.getReg r
    rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [MachineState.getReg]
    · exact hsE_ra
    · exact hsE_sp
    · exact ((regsPreserved_of_sym uwmPresEp sB _) .x3 (by decide)).trans (hsB_x3.trans (hs1pr .x3 (by simp)))
    · exact ((regsPreserved_of_sym uwmPresEp sB _) .x4 (by decide)).trans (hsB_x4.trans (hs1pr .x4 (by simp)))
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x8 8 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x9 16 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x18 24 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x19 32 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x20 40 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x21 48 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x22 56 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x23 64 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x24 72 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x25 80 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x26 88 (by decide) (by simp [slots])
    · rw [SymState.toState_getReg]; dsimp only [uwmEpSym.res, RegFile.get, E.eval, Addr.eval]; exact hrest .x27 96 (by decide) (by simp [slots])
  have hm_all : MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1318)] s t := by
    have h1 : MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1318)] s s1 := hs1m.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
    have h2 : MemEqOutside [(sp.toNat - 112, sp.toNat), (0x1260, 0x1318)] s1 sB := hsBm1.sgWeaken (by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
    exact ((h1.trans h2).trans (sgMemEq_nil_weaken hsEmB)).trans (fun _ _ => rfl)
  refine ⟨_, _, t, ((hblkPro.trans hstB).trans hblkEp).trans hret,
    by dsimp only [uwmProSym.res, uwmEpSym.res]; omega,
    by change sE.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64; rw [hsE_ra],
    hpres_all, hm_all,
    hsB_digs.of_memEqOutside hsEmB (by simp),
    (hsEmB _ (by simp)).trans hsB_21,
    (hsEmB _ (by simp)).trans hsB_s1i⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
