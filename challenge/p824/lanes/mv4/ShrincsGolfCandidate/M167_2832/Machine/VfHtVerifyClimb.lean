-- Adapted from the live verifier and the Apache-2.0 pilot verification proofs.
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimbLoop

/-!
# `M167_2832` HT Merkle Climb & Top-Pair Update Proof (`VfHtVerifyClimb.lean`)

Proves lockstep `SimRun` refinement for `[175..252]` of `CODE_ht_verify`:
1. `hv_mk_init` (`[175..181]`): initialize climb count `s7 = htClimbN ly`, `s8 = htMerkleNarrOff ly`,
   `s9 = lf`, `s10 = 0`.
2. `hv_mk_loop` (`[182..227]`): imported via `VfHtVerifyClimbLoop.hv_mk_loop_spec`.
3. Top-pair update / layer exit (`[228..252]`): for `ly = 3`, branches to `hv_ok` (`[253]`);
   for `ly < 3`, loads `topSib` from `ADDR_NARR[htMerkleNarrOff ly + htHeight ly - 2]`, writes
   the ordered `(nextLeft, nextRight)` pair to `104..144(sp)`, increments `s0`, and jumps to `[21]`.

This row (2,822 bytes): on layer 3 the loop stops after eight joins at the computed half `x`; the guarded
top iteration (`VfHtVerifyClimbLoop.hv_mk_top_spec`) restores the opposite half from the staged
quotient and the message residue (`restoreTop`), fails at `hv_fail` (`[255]`) on a range miss, and
otherwise issues the final `wireH 3 0 0 8` join ordered by `lf / 256`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SVVerifyCode
open ShrincsGolfCandidate.M167_2832.Machine.SVRestore
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimbLoop

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks for `[175..181]` and `[228..252]` -/

private def hvMkInitA : List (BitVec 32) := sliceCode CODE_ht_verify 175 3
shrincs_block hvSymMkInitA := symRun {} hvMkInitA 0x1000#64 8
private theorem hvIndepMkInitA : allPcIndep hvMkInitA = true := rfl
private theorem hvMemMkInitA   : hvSymMkInitA.res.st.mem = [] := rfl
private theorem hvPresMkInitA  : regFilePreserved [.x5, .x23] hvSymMkInitA.res.st.regs = true := rfl

private def hvMkInitDec : List (BitVec 32) := sliceCode CODE_ht_verify 178 1
shrincs_block hvSymMkInitDec := symRun {} hvMkInitDec 0x1000#64 4
private theorem hvIndepMkInitDec : allPcIndep hvMkInitDec = true := rfl
private theorem hvMemMkInitDec   : hvSymMkInitDec.res.st.mem = [] := rfl
private theorem hvPresMkInitDec  : regFilePreserved [.x23] hvSymMkInitDec.res.st.regs = true := rfl

private def hvMkInitB : List (BitVec 32) := sliceCode CODE_ht_verify 179 3
shrincs_block hvSymMkInitB := symRun {} hvMkInitB 0x1000#64 8
private theorem hvIndepMkInitB : allPcIndep hvMkInitB = true := rfl
private theorem hvMemMkInitB   : hvSymMkInitB.res.st.mem = [] := rfl
private theorem hvPresMkInitB  : regFilePreserved [.x24, .x25, .x26] hvSymMkInitB.res.st.regs = true := rfl

private def hvTopChk3 : List (BitVec 32) := sliceCode CODE_ht_verify 228 2
shrincs_block hvSymTopChk3 := symRun {} hvTopChk3 0x1000#64 6
private theorem hvIndepTopChk3 : allPcIndep hvTopChk3 = true := rfl
private theorem hvMemTopChk3   : hvSymTopChk3.res.st.mem = [] := rfl
private theorem hvPresTopChk3  : regFilePreserved [.x5] hvSymTopChk3.res.st.regs = true := rfl

private def hvTopPtr : List (BitVec 32) := sliceCode CODE_ht_verify 230 4
shrincs_block hvSymTopPtr := symRun {} hvTopPtr 0x1000#64 8

private theorem hvTopPtr_addr (s : MachineState) (pc : Word) (slot : Nat)
    (hslot : s.getReg .x24 = BitVec.ofNat 64 slot) (hlt : slot < 171) :
    (hvSymTopPtr.res.st.toState s pc).getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * slot) := by
  have hshift : BitVec.ofNat 64 slot <<< (5 : Nat) = BitVec.ofNat 64 (slot * 32) :=
    bv_shl_ofNat_eq slot 5 (by decide) (by omega)
  calc
    (hvSymTopPtr.res.st.toState s pc).getReg .x5 = (s.getReg .x24 <<< (5 : Nat)) + ADDR_NARR :=
      SymState.toState_getReg hvSymTopPtr.res.st s pc .x5
    _ = BitVec.ofNat 64 (slot * 32) + ADDR_NARR := by rw [hslot, hshift]
    _ = ADDR_NARR + BitVec.ofNat 64 (slot * 32) := BitVec.add_comm _ _
    _ = _ := congrArg (fun n => ADDR_NARR + BitVec.ofNat 64 n) (Nat.mul_comm slot 32)

private def hvTopLoad : List (BitVec 32) := sliceCode CODE_ht_verify 234 4
shrincs_block hvSymTopLoad := symRun {} hvTopLoad 0x1000#64 14
private theorem hvIndepTopLoad : allPcIndep hvTopLoad = true := rfl
private theorem hvMemTopLoad   : hvSymTopLoad.res.st.mem = [] := rfl
private theorem hvPresTopLoad  : regFilePreserved [.x7, .x28, .x29] hvSymTopLoad.res.st.regs = true := rfl

private def hvTopEven : List (BitVec 32) := sliceCode CODE_ht_verify 238 7
shrincs_block hvSymTopEven := symRun {} hvTopEven 0x1000#64 12
private theorem hvIndepTopEven : allPcIndep hvTopEven = true := rfl
private theorem hvPresTopEven  : regFilePreserved [] hvSymTopEven.res.st.regs = true := rfl

private def hvTopOdd : List (BitVec 32) := sliceCode CODE_ht_verify 245 6
shrincs_block hvSymTopOdd := symRun {} hvTopOdd 0x1000#64 10
private theorem hvIndepTopOdd : allPcIndep hvTopOdd = true := rfl
private theorem hvPresTopOdd  : regFilePreserved [] hvSymTopOdd.res.st.regs = true := rfl

private def hvNextLy : List (BitVec 32) := sliceCode CODE_ht_verify 251 2
shrincs_block hvSymNextLy := symRun {} hvNextLy 0x1000#64 6
private theorem hvIndepNextLy : allPcIndep hvNextLy = true := rfl
private theorem hvMemNextLy   : hvSymNextLy.res.st.mem = [] := rfl
private theorem hvPresNextLy  : regFilePreserved [.x8] hvSymNextLy.res.st.regs = true := rfl

def hvClimbFinishClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

/-! ### The climb depends only on the first `k + rem` authentication entries -/

private theorem htAuthList_stage (p : ParsedSig) (auth0 authTop : Node) (ly : Nat) :
    htAuthList (stageNormalized p) auth0 authTop ly = htAuthList p auth0 authTop ly := by
  have sameSlice (off len : Nat) :
      sliceMerkle (stageNormalized p) off len = sliceMerkle p off len := rfl
  simp only [htAuthList, sameSlice]

theorem htVerifyClimbM_congr (ly tree : Nat) (L1 L2 : List Node) :
    ∀ rem k idx cur lastRaw, (∀ j, k ≤ j → j < k + rem → L1.getD j 0 = L2.getD j 0) →
      htVerifyClimbM ly tree L1 rem k idx cur lastRaw = htVerifyClimbM ly tree L2 rem k idx cur lastRaw := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; rfl
  | succ rem ih =>
    intro k idx cur lastRaw h
    simp only [htVerifyClimbM]
    rw [h k le_rfl (by omega)]
    congr 1; funext hv
    exact ih _ _ _ _ (fun j hj1 hj2 => h j (by omega) (by omega))

theorem htAuthList3_getD_lt (p : ParsedSig) (auth0 authTop : Node) {j : Nat} (hj : j < 8) :
    (htAuthList p auth0 authTop 3).getD j 0 = (auth0 :: sliceMerkle p (htMerkleOff 3) 7).getD j 0 := by
  have hlen : (auth0 :: sliceMerkle p (htMerkleOff 3) 7).length = 8 := by simp [sliceMerkle]
  unfold htAuthList
  rw [if_neg (by decide), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  congr 1
  exact List.getElem?_append_left (by omega)

/-- The next stage reads the half-root from the climb result. Open the pair in the
    continuation, without reducing the program that produced it. -/
private theorem bind_climb_half {α : Type} (walk : OracleComp HashSpec (Node × BitVec 256))
    (next : Node → OracleComp HashSpec α) :
    (do let (x, _) ← walk; next x) = (walk >>= fun r => next r.1) := by
  refine congrArg (fun k : Node × BitVec 256 → OracleComp HashSpec α => walk >>= k) ?_
  funext r
  rcases r with ⟨x, raw⟩
  rfl

/-! ### Complete `[175..252]` Spec (`hv_mk_init` + `hv_mk_loop` + top pair / late restore / `hv_ok`) -/

theorem hv_climb_finish_spec (wire : VerifyWireLaws) {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hhmm : CodeAt image (base - 0x12a0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0x12d4#64) CODE_hout_nodem)
    (hrl : CodeAt image (base + 0x498#64) CODE_restore_lower)
    (hrb : CodeAt image (base + 0x4b0#64) CODE_restore_top)
    (hrp : CodeAt image (base - 0x13f8#64) SVVerifyCode.CODE_VF_restore_add)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 160 ≤ sp.toNat) (hspHi : sp.toNat + 160 ≤ RODATA_LO)
    (ly tree lf carryMsg : Nat) (p : ParsedSig) (auth0 leafM : Node)
    (hly : ly < 4) (hlf : lf < 2 ^ (htHeight ly))
    (hnorm : NormalizedEncodable p) (hzeros : ExpandedLowerZeros p) (hcarry : carryMsg < HMSG_T_MSG)
    (s : MachineState) (hro : RodataAt s) (hsig : StagedSigInMem s p)
    (ha0 : NodeAt s ADDR_AUTH0 auth0)
    (hcm : s.getMem (ADDR_POS + 40#64) = BitVec.ofNat 64 carryMsg)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 175))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 lf)
    (hx20 : s.getReg .x20 = nodeLo0 leafM)
    (hx21 : s.getReg .x21 = nodeLo1 leafM)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (nodeHiBit leafM)) :
    let comp : OracleComp HashSpec (Option ((Node × Node) × BitVec 256)) :=
      if ly < 3 then do
        let h := htHeight ly
        let midAuth := sliceMerkle p (htMerkleOff ly) (h - 2)
        let authList := auth0 :: midAuth
        let (curH, _) ← htVerifyClimbM ly tree authList (h - 1) 0 lf leafM 0
        let topIdx := htMerkleOff ly + (h - 2)
        let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
        let topBit := (lf / 2 ^ (h - 1)) % 2
        let pair := if topBit = 0 then (curH, travel ly topS curH) else (travel ly topS curH, curH)
        pure (some (pair, 0))
      else do
        let midAuth := sliceMerkle p (htMerkleOff 3) 7
        let (x, _) ← htVerifyClimbM 3 tree (auth0 :: midAuth) 8 0 lf leafM 0
        match restoreTop p.authTopRem x carryMsg with
        | none => pure none
        | some y =>
            let (left, right) := if lf / 256 = 0 then (x, y) else (y, x)
            let finalRaw ← hQuery (wireH 3 tree 0 8 left right)
            pure (some ((0, 0), finalRaw))
    SimRun image s comp (26 + 67 * htClimbN ly + (if ly = 3 then 80 else if ly = 2 then 4 else 6))
      (fun t res c =>
        RegsPreserved hvClimbFinishClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1340, 0x1358), (sp.toNat + 104, sp.toNat + 152)] s t ∧
        c.steps ≤ 26 + 67 * htClimbN ly + (if ly = 3 then 80 else if ly = 2 then 4 else 6) ∧
        c.cycles ≤ 26 + 199 * htClimbN ly + (if ly = 3 then 80 else if ly = 2 then 4 else 6) ∧
        match res with
        | none => t.pc = base + BitVec.ofNat 64 (4 * 255)
        | some (pair, finalRaw) =>
            t.pc = (if ly < 3 then base + BitVec.ofNat 64 (4 * 21) else base + BitVec.ofNat 64 (4 * 253)) ∧
            (ly < 3 →
              t.getReg .x8 = BitVec.ofNat 64 (ly + 1) ∧
              NodeAt t (sp + 104#64) pair.1 ∧ NodeAt t (sp + 128#64) pair.2) ∧
            (ly = 3 →
              t.getMem ADDR_HOUT = finalRaw.extractLsb' 0 64 ∧
              t.getMem (ADDR_HOUT + 8#64) = finalRaw.extractLsb' 64 64 ∧
              t.getMem (ADDR_HOUT + 16#64) = finalRaw.extractLsb' 128 64 ∧
              t.getMem (ADDR_HOUT + 24#64) = finalRaw.extractLsb' 192 64)) := by
  intro comp
  have hlf1024 : lf < 1024 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htHeight] at hlf; omega)
  have hclPos : 1 ≤ htClimbN ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly hly
  have hmv0 : accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly)) 8 = true := by
    have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly)).toNat = 16776176 + 128 * ly := by
      rw [BitVec.toNat_add, show DATA_BASE.toNat = 16776176 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  have hmv120 : accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64) 8 = true := by
    have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly + 120) := by
      rw [BitVec.add_assoc, show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, bv_ofNat_add]
    have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly + 120)).toNat = 16776176 + (128 * ly + 120) := by
      rw [BitVec.toNat_add, show DATA_BASE.toNat = 16776176 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [h1]; exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  -- `[175..181]` initialize `s7 = htClimbN ly`, `s8 = htMerkleNarrOff ly`, `s9 = lf`, `s10 = 0`
  have hsubIA : CodeAt image (base + BitVec.ofNat 64 (4 * 175)) hvMkInitA := by
    simpa [hvMkInitA, sliceCode] using CodeAt.sub hcode 175 3 (by decide)
  have hsubID : CodeAt image (base + BitVec.ofNat 64 (4 * 178)) hvMkInitDec := by
    simpa [hvMkInitDec, sliceCode] using CodeAt.sub hcode 178 1 (by decide)
  have hsubIB : CodeAt image (base + BitVec.ofNat 64 (4 * 179)) hvMkInitB := by
    simpa [hvMkInitB, sliceCode] using CodeAt.sub hcode 179 3 (by decide)
  have hstIA := symRun_reloc hvSymMkInitA hvIndepMkInitA hsubIA s hpc
    (by simp only [Result.obligs, hvSymMkInitA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx9,
          BitVec.add_zero, hmv0, and_self])
  set u0 := hvSymMkInitA.res.st.toState s _ with hu0
  have hregIA : RegsPreserved [.x5, .x23] s u0 := SymState.regsPreserved hvPresMkInitA s _
  have hmemIA : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil hvMemMkInitA s _
  have hu0_23 : u0.getReg .x23 = BitVec.ofNat 64 (htHeight ly) := by
    simp only [hu0, SymState.toState_getReg, hvSymMkInitA.res, RegFile.get, E.eval, Addr.eval, hx9, BitVec.add_zero]
    exact hmeta.1
  have hinit1 : ∃ u1 : MachineState, ∃ stI : Nat, stI ≤ 4 ∧ Steps image s stI stI u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 179) ∧ u1.getReg .x23 = BitVec.ofNat 64 (htClimbN ly) ∧
      RegsPreserved [.x5, .x23] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
    by_cases h3 : ly = 3
    · subst h3
      refine ⟨u0, 3, by decide, Steps.of_eq hstIA (by simp [hvSymMkInitA.res]) (by simp [hvSymMkInitA.res]),
        by simp only [hu0, SymState.toState_pc, hvSymMkInitA.res, E.eval, CmpOp.eval, hx8,
             show BitVec.ofNat 64 3 = 3#64 from rfl, beq_self_eq_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        by simpa [htClimbN, htHeight] using hu0_23, hregIA, hmemIA⟩
    · have hne3 : (BitVec.ofNat 64 ly == 3#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact h3 this
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 178) := by
        simp only [hu0, SymState.toState_pc, hvSymMkInitA.res, E.eval, CmpOp.eval, hx8, hne3,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstID := symRun_reloc hvSymMkInitDec hvIndepMkInitDec hsubID u0 hu0pc
        (by simp [Result.obligs, hvSymMkInitDec.res, Oblig.all])
      set u1 := hvSymMkInitDec.res.st.toState u0 _ with hu1
      have hregID : RegsPreserved [.x23] u0 u1 := SymState.regsPreserved hvPresMkInitDec u0 _
      have hhpos : 1 ≤ htHeight ly ∧ htHeight ly ≤ 10 := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      refine ⟨u1, 4, le_rfl, Steps.of_eq (hstIA.trans hstID)
          (by simp [hvSymMkInitA.res, hvSymMkInitDec.res]) (by simp [hvSymMkInitA.res, hvSymMkInitDec.res]),
        by simp only [hu1, SymState.toState_pc, hvSymMkInitDec.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu1, SymState.toState_getReg, hvSymMkInitDec.res, RegFile.get, E.eval, BinOp.eval, hu0_23,
             htClimbN, h3, ↓reduceIte, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
           rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)],
        hregIA.trans (hregID.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil hvMemMkInitDec, hmemIA]⟩
  obtain ⟨u1, stI, hstI_le, hstI, hu1pc, hu1_23, hregI1, hmemI1⟩ := hinit1
  have hstIB := symRun_reloc hvSymMkInitB hvIndepMkInitB hsubIB u1 hu1pc
    (by simp only [Result.obligs, hvSymMkInitB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregI1 .x9 (by decide), hx9, hmv120, and_self])
  set u2 := hvSymMkInitB.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 182) := by
    simp only [hu2, SymState.toState_pc, hvSymMkInitB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregIB : RegsPreserved [.x24, .x25, .x26] u1 u2 := SymState.regsPreserved hvPresMkInitB u1 _
  have hmemI2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemMkInitB, hmemI1]
  have hreg_s2 : RegsPreserved [.x5, .x23, .x24, .x25, .x26] s u2 :=
    (hregI1.mono (by decide)).trans (hregIB.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hstPre : Steps image s (stI + 3) (stI + 3) u2 :=
    Steps.of_eq (hstI.trans hstIB) (by simp [hvSymMkInitB.res]) (by simp [hvSymMkInitB.res])
  have hsigU2 : StagedSigInMem u2 p :=
    hsig.of_memEqOutside (show MemEqOutside [] s u2 from fun a _ => hmemI2 a) (fun _ h => by cases h) (fun _ h => by cases h)
  have ha0U2 : NodeAt u2 ADDR_AUTH0 auth0 :=
    ha0.of_memEqOutside (show MemEqOutside [] s u2 from fun a _ => hmemI2 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hu2_24 : u2.getReg .x24 = BitVec.ofNat 64 (htMerkleNarrOff ly + (if 0 = 0 then 0 else 0 - 1)) := by
    simp only [hu2, SymState.toState_getReg, hvSymMkInitB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hregI1 .x9 (by decide), hx9, hmemI1, ↓reduceIte, Nat.add_zero]
    exact hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hu2_25 : u2.getReg .x25 = BitVec.ofNat 64 lf := by
    simp [hu2, hvSymMkInitB.res, RegFile.get, E.eval, hregI1 .x19 (by decide), hx19]
  have hu2_26 : u2.getReg .x26 = BitVec.ofNat 64 0 := by
    simp [hu2, hvSymMkInitB.res, RegFile.get, E.eval]
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 228)) hvTopChk3 := by
    simpa [hvTopChk3, sliceCode] using CodeAt.sub hcode 228 2 (by decide)
  have hsubTL : CodeAt image (base + BitVec.ofNat 64 (4 * 234)) hvTopLoad :=
    CodeAt.sub hcode 234 4 (by decide)
  have hsubPtr : CodeAt image (base + BitVec.ofNat 64 (4 * 230)) hvTopPtr :=
    CodeAt.sub hcode 230 4 (by decide)
  have hsubTE : CodeAt image (base + BitVec.ofNat 64 (4 * 238)) hvTopEven := by
    simpa [hvTopEven, sliceCode] using CodeAt.sub hcode 238 7 (by decide)
  have hsubTO : CodeAt image (base + BitVec.ofNat 64 (4 * 245)) hvTopOdd := by
    simpa [hvTopOdd, sliceCode] using CodeAt.sub hcode 245 6 (by decide)
  have hsubNL : CodeAt image (base + BitVec.ofNat 64 (4 * 251)) hvNextLy := by
    simpa [hvNextLy, sliceCode] using CodeAt.sub hcode 251 2 (by decide)
  by_cases h3 : ly < 3
  · have hne3 : ly ≠ 3 := by omega
    -- `[182..227]` full Merkle climb loop (`htClimbN ly` joins), exit at `[228]`
    have hloop := hv_mk_loop_spec hcode hhmm hhnm ly tree (stageNormalized p) auth0 0 hly
      (htClimbN ly - 1) 0 lf leafM 0 (by omega) (by omega) hlf1024 u2 hsigU2 ha0U2
      hu2pc (by rw [hreg_s2 .x8 (by decide), hx8]) (by rw [hreg_s2 .x18 (by decide), hx18])
      (by rw [hreg_s2 .x20 (by decide), hx20]) (by rw [hreg_s2 .x21 (by decide), hx21])
      (by rw [hreg_s2 .x22 (by decide), hx22]) (by rw [hregIB .x23 (by decide), hu1_23])
      hu2_24 hu2_25 hu2_26
    rw [htAuthList_stage p auth0 0 ly, show htClimbN ly - 1 + 1 = htClimbN ly by omega] at hloop
    have hsimLoop := SimRun.steps_then hstPre hloop
    set postFn : Node → Option ((Node × Node) × BitVec 256) := fun x =>
      let h := htHeight ly
      let topIdx := htMerkleOff ly + (h - 2)
      let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
      let topBit := (lf / 2 ^ (h - 1)) % 2
      some (if topBit = 0 then (x, travel ly topS x) else (travel ly topS x, x), 0)
    have hcomp_eq : comp =
        htVerifyClimbM ly tree (htAuthList p auth0 0 ly) (htClimbN ly) 0 lf leafM 0 >>= fun r =>
          pure (postFn r.1) := by
      simpa only [comp, htAuthList, htClimbN, if_pos h3, if_neg hne3, postFn] using
        (bind_climb_half (htVerifyClimbM ly tree (htAuthList p auth0 0 ly) (htClimbN ly) 0 lf leafM 0)
          (fun x => pure (postFn x)))
    rw [hcomp_eq]
    refine SimRun.bind_to hsimLoop (k2 := 19 + (if ly = 2 then 4 else 6)) (fun u3 r c1 hP1 _ => by
      obtain ⟨c1', ⟨hu3pc, hu3_20, hu3_21, hu3_22, hu3_24, hu3_25, _, hm0, hm8, hm16, hm24, hregL, hmemL, hstL, hcycL, hblkL, hcalL, _⟩, _, hc1_eq⟩ := hP1
      rw [if_neg (by omega)] at hu3pc
      have hu3_24' : u3.getReg .x24 = BitVec.ofNat 64 (htMerkleNarrOff ly + (htHeight ly - 2)) := by
        rw [hu3_24]; congr 1; simp only [htClimbN, hne3, ↓reduceIte]; omega
      have hreg_s3 : RegsPreserved hvClimbFinishClob s u3 :=
        (hreg_s2.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 ly :=
        (hregL .x8 (by decide)).trans ((hreg_s2 .x8 (by decide)).trans hx8)
      have hmem3_s : MemEqOutside [(0x1000, 0x1060)] s u3 := fun a ha => by rw [hmemL a ha, hmemI2]
      have hstTC := symRun_reloc hvSymTopChk3 hvIndepTopChk3 hsubTC u3 hu3pc
        (by simp [Result.obligs, hvSymTopChk3.res, Oblig.all])
      set u3c := hvSymTopChk3.res.st.toState u3 _ with hu3c
      have hregTC : RegsPreserved [.x5] u3 u3c := SymState.regsPreserved hvPresTopChk3 u3 _
      have hmemTC : ∀ a, u3c.getMem a = u3.getMem a := SymState.memEq_of_nil hvMemTopChk3 u3 _
      have hly_ne3 : (BitVec.ofNat 64 ly == 3#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hne3 this
      have hu3cpc : u3c.pc = base + BitVec.ofNat 64 (4 * 230) := by
        simp only [hu3c, SymState.toState_pc, hvSymTopChk3.res, E.eval, CmpOp.eval,
          hu3_8, hly_ne3, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      set topIdx := htMerkleOff ly + (htHeight ly - 2)
      have htopIdx_lt : topIdx < N_MERKLE_UNCARRY := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
      set topSlot := htMerkleNarrOff ly + (htHeight ly - 2)
      have htopSlot_eq : topSlot = 134 + topIdx := by
        dsimp only [topSlot, topIdx]; rw [htMerkleNarrOff_eq ly hly]; omega
      have htopSlot_lt : topSlot < 171 := by unfold N_MERKLE_UNCARRY at htopIdx_lt; omega
      have htop_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)).toNat = 0x2000 + 32 * topSlot := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have htv0 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)) 8 = true :=
        accessValid_of_nat _ 8 (by rw [htop_toNat]; unfold MEMORY_BYTES; omega) (by rw [htop_toNat]; omega)
      have htv8 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 8#64) 8 = true :=
        accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htop_toNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
          (by rw [BitVec.toNat_add, htop_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega)
      have htv16 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot) + 16#64) 8 = true :=
        accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, htop_toNat, show (16#64 : Word).toNat = 16 from rfl]; unfold MEMORY_BYTES; omega)
          (by rw [BitVec.toNat_add, htop_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega)
      have hu3c_24 : u3c.getReg .x24 = BitVec.ofNat 64 topSlot := by
        rw [hregTC .x24 (by decide), hu3_24']
      set topS := p.merkle ⟨topIdx, htopIdx_lt⟩
      have htopNode : NodeAt u3c (ADDR_NARR + BitVec.ofNat 64 (32 * topSlot)) topS := by
        have hsn := hsig.merkle ⟨topIdx, htopIdx_lt⟩
        rw [htopSlot_eq]
        have htoNat' : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + topIdx))).toNat = 0x2000 + 32 * (134 + topIdx) := by
          rw [← htopSlot_eq]; exact htop_toNat
        exact ⟨by rw [hmemTC, hmem3_s _ (by intro rng hr; simp at hr; subst hr; rw [htoNat']; omega)]; exact hsn.1,
               by rw [hmemTC, hmem3_s _ (by intro rng hr; simp at hr; subst hr; rw [BitVec.toNat_add, htoNat', show (8#64 : Word).toNat = 8 from rfl]; omega)]; exact hsn.2.1,
               by rw [hmemTC, hmem3_s _ (by intro rng hr; simp at hr; subst hr; rw [BitVec.toNat_add, htoNat', show (16#64 : Word).toNat = 16 from rfl]; omega)]; exact hsn.2.2⟩
      have stPtr := symRun_reloc hvSymTopPtr (by decide) hsubPtr u3c hu3cpc
        (by simp [Result.obligs,hvSymTopPtr.res,Oblig.all])
      set v := hvSymTopPtr.res.st.toState u3c _ with hv
      have rp : RegsPreserved [.x5,.x6] u3c v := SymState.regsPreserved (show regFilePreserved [.x5,.x6] hvSymTopPtr.res.st.regs = true from rfl) u3c _
      have mp : ∀ a, v.getMem a = u3c.getMem a := SymState.memEq_of_nil (show hvSymTopPtr.res.st.mem = [] from rfl) u3c _
      have vp : v.pc = base+0x498#64 := by
        simp only [hv,SymState.toState_pc,hvSymTopPtr.res,E.eval]; exact bv_reloc_off base _ _ _ rfl
      let addr := ADDR_NARR + BitVec.ofNat 64 (32*topSlot)
      have v5 : v.getReg .x5 = addr :=
        hvTopPtr_addr u3c _ topSlot hu3c_24 htopSlot_lt
      have hz : padEnabled ly = true → topS.toNat % 256 = 0 := by
        obtain ⟨z0,z1⟩ := hzeros
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with h | h | h
        · subst ly; exact fun _ => z0
        · subst ly; exact fun _ => z1
        · subst ly; intro he; change false = true at he; cases he
      obtain ⟨w, stR, wp, w6, sHi, sBit, rr, mr⟩ :=
        vf_lower_spec wire hrl ly h3 topS r.1 hz v addr vp v5 htv0 ((mp _).trans htopNode.1)
          ((rp .x8 (by decide)).trans ((hregTC .x8 (by decide)).trans hu3_8))
          (by rw [rp .x20 (by decide), hregTC .x20 (by decide), hu3_20])
      have w5 : w.getReg .x5 = addr := (rr .x5 (by decide)).trans v5
      have stHi := symRun_reloc hvSymTopLoad hvIndepTopLoad hsubTL w wp
        (by simp only [Result.obligs,hvSymTopLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,w5,
          addr,htv8,htv16,and_self])
      set u4 := hvSymTopLoad.res.st.toState w _ with hu4
      have rHi : RegsPreserved [.x7,.x28,.x29] w u4 := SymState.regsPreserved hvPresTopLoad w _
      have rPtrRestore : RegsPreserved [.x5,.x6,.x7] u3c w :=
        rp.trans rr (by decide) (by decide)
      have hregTL : RegsPreserved [.x5,.x6,.x7,.x28,.x29] u3c u4 :=
        rPtrRestore.trans rHi (by decide) (by decide)
      have hmemTL : ∀ a, u4.getMem a = u3.getMem a := fun a => by
        rw [SymState.memEq_of_nil hvMemTopLoad,mr,mp,hmemTC]
      have hu4_6 : u4.getReg .x6 = nodeLo0 (travel ly topS r.1) :=
        (rHi .x6 (by decide)).trans w6
      have hu4_7 : u4.getReg .x7 = nodeLo1 (travel ly topS r.1) := by
        simp only [hu4,SymState.toState_getReg,hvSymTopLoad.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,
          w5,addr,mr,mp,htopNode.2.1,sHi]
      have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 (nodeHiBit (travel ly topS r.1)) := by
        simp only [hu4,SymState.toState_getReg,hvSymTopLoad.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,
          w5,addr,mr,mp,htopNode.2.2,sBit]
      have hstTL : Steps image u3c (8+(if ly=2 then 4 else 6)) (8+(if ly=2 then 4 else 6)) u4 :=
        Steps.of_eq ((stPtr.trans stR).trans stHi)
          (by simp [hvSymTopPtr.res,hvSymTopLoad.res]; omega) (by simp [hvSymTopPtr.res,hvSymTopLoad.res]; omega)
      have hspOff : ∀ off < 160, (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := fun off hoff => by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
      have hspV : ∀ off, off % 8 = 0 → off < 152 → accessValid (sp + BitVec.ofNat 64 off) 8 = true := fun off h8 hlt =>
        accessValid_of_nat _ 8 (by rw [hspOff off (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
          (by rw [hspOff off (by omega)]; omega)
      have hspNe : ∀ a b : Nat, a < 152 → b < 152 → a ≠ b → sp + BitVec.ofNat 64 a ≠ sp + BitVec.ofNat 64 b := by
        intro a b ha hb hab heq
        have := congrArg BitVec.toNat heq; rw [hspOff a (by omega), hspOff b (by omega)] at this; omega
      have hu4_2 : u4.getReg .x2 = sp := by
        rw [hregTL .x2 (by decide), hregTC .x2 (by decide), hreg_s3 .x2 (by decide), hx2]
      have hu3c_25 : u3c.getReg .x25 = BitVec.ofNat 64 (lf / 2 ^ (htHeight ly - 1)) := by
        rw [hregTC .x25 (by decide), hu3_25]; simp [htClimbN, hne3]
      set pair := if (lf / 2 ^ (htHeight ly - 1)) % 2 = 0 then (r.1, travel ly topS r.1) else (travel ly topS r.1, r.1)
      have hdiv_lt : lf / 2 ^ (htHeight ly - 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hpairSt : ∃ u5 : MachineState, ∃ stP : Nat, stP ≤ 7 ∧
          Steps image u4 stP stP u5 ∧ u5.pc = base + BitVec.ofNat 64 (4 * 251) ∧
          NodeAt u5 (sp + 104#64) pair.1 ∧ NodeAt u5 (sp + 128#64) pair.2 ∧
          (∀ reg, u5.getReg reg = u4.getReg reg) ∧
          MemEqOutside [(sp.toNat + 104, sp.toNat + 152)] u4 u5 := by
        by_cases hev : (lf / 2 ^ (htHeight ly - 1)) % 2 = 0
        · have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 238) := by
            simp only [hu4, SymState.toState_pc, hvSymTopLoad.res, E.eval, BinOp.eval, CmpOp.eval, bne,
              rr .x25 (by decide), rp .x25 (by decide), hu3c_25, bv_ofNat_and1_eq0 _ hdiv_lt, hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstTE := symRun_reloc hvSymTopEven hvIndepTopEven hsubTE u4 hu4pc
            (by simp only [Result.obligs, hvSymTopEven.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu4_2, hspV 104 (by decide) (by decide), hspV 112 (by decide) (by decide),
                  hspV 120 (by decide) (by decide), hspV 128 (by decide) (by decide),
                  hspV 136 (by decide) (by decide), hspV 144 (by decide) (by decide), and_self])
          set u5 := hvSymTopEven.res.st.toState u4 _ with hu5
          refine ⟨u5, 7, le_rfl, Steps.of_eq hstTE (by simp [hvSymTopEven.res]) (by simp [hvSymTopEven.res]),
            by simp only [hu5, SymState.toState_pc, hvSymTopEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, pair, hev, ↓reduceIte,
                  hspNe 104 144 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide),
                  hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide),
                  hspNe 104 112 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 8#64 = sp + 112#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, pair, hev, ↓reduceIte,
                  hspNe 112 144 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide),
                  hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 16#64 = sp + 120#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, pair, hev, ↓reduceIte,
                  hspNe 120 144 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide),
                  hspNe 120 128 (by decide) (by decide) (by decide)]⟩,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_6, pair, hev, ↓reduceIte,
                  hspNe 128 144 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 8#64 = sp + 136#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_7, pair, hev, ↓reduceIte, hspNe 136 144 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 16#64 = sp + 144#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopEven.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_28, pair, hev, ↓reduceIte]⟩,
            fun reg => SymState.regsPreserved hvPresTopEven u4 _ reg (by simp),
            by apply SymState.memEqOutside u4 _
               intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
               simp only [hvSymTopEven.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
               rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                 intro heq; have := congrArg BitVec.toNat heq
                 simp only [Addr.eval, E.eval, BinOp.eval, hu4_2] at this
                 rw [hspOff _ (by decide)] at this; omega)⟩
        · have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 245) := by
            simp only [hu4, SymState.toState_pc, hvSymTopLoad.res, E.eval, BinOp.eval, CmpOp.eval, bne,
              rr .x25 (by decide), rp .x25 (by decide), hu3c_25, bv_ofNat_and1_eq0 _ hdiv_lt, hev, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstTO := symRun_reloc hvSymTopOdd hvIndepTopOdd hsubTO u4 hu4pc
            (by simp only [Result.obligs, hvSymTopOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu4_2, hspV 104 (by decide) (by decide), hspV 112 (by decide) (by decide),
                  hspV 120 (by decide) (by decide), hspV 128 (by decide) (by decide),
                  hspV 136 (by decide) (by decide), hspV 144 (by decide) (by decide), and_self])
          set u5 := hvSymTopOdd.res.st.toState u4 _ with hu5
          refine ⟨u5, 6, by decide, Steps.of_eq hstTO (by simp [hvSymTopOdd.res]) (by simp [hvSymTopOdd.res]),
            by simp only [hu5, SymState.toState_pc, hvSymTopOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_6, pair, hev, ↓reduceIte,
                  hspNe 104 144 (by decide) (by decide) (by decide), hspNe 104 136 (by decide) (by decide) (by decide),
                  hspNe 104 128 (by decide) (by decide) (by decide), hspNe 104 120 (by decide) (by decide) (by decide),
                  hspNe 104 112 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 8#64 = sp + 112#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_7, pair, hev, ↓reduceIte,
                  hspNe 112 144 (by decide) (by decide) (by decide), hspNe 112 136 (by decide) (by decide) (by decide),
                  hspNe 112 128 (by decide) (by decide) (by decide), hspNe 112 120 (by decide) (by decide) (by decide)],
             by rw [show sp + 104#64 + 16#64 = sp + 120#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hu4_28, pair, hev, ↓reduceIte,
                  hspNe 120 144 (by decide) (by decide) (by decide), hspNe 120 136 (by decide) (by decide) (by decide),
                  hspNe 120 128 (by decide) (by decide) (by decide)]⟩,
            ⟨by simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x20 (by decide), hregTC .x20 (by decide), hu3_20, pair, hev, ↓reduceIte,
                  hspNe 128 144 (by decide) (by decide) (by decide), hspNe 128 136 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 8#64 = sp + 136#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x21 (by decide), hregTC .x21 (by decide), hu3_21, pair, hev, ↓reduceIte,
                  hspNe 136 144 (by decide) (by decide) (by decide)],
             by rw [show sp + 128#64 + 16#64 = sp + 144#64 by rw [BitVec.add_assoc]; rfl]
                simp only [hu5, SymState.toState_getMem, hvSymTopOdd.res, memEval, Addr.eval, E.eval, BinOp.eval, hu4_2,
                  hregTL .x22 (by decide), hregTC .x22 (by decide), hu3_22, pair, hev, ↓reduceIte]⟩,
            fun reg => SymState.regsPreserved hvPresTopOdd u4 _ reg (by simp),
            by apply SymState.memEqOutside u4 _
               intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
               simp only [hvSymTopOdd.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
               rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                 intro heq; have := congrArg BitVec.toNat heq
                 simp only [Addr.eval, E.eval, BinOp.eval, hu4_2] at this
                 rw [hspOff _ (by decide)] at this; omega)⟩
      obtain ⟨u5, stP, hstP_le, hstP, hu5pc, hp1, hp2, hregP, hmemP⟩ := hpairSt
      have hstNL := symRun_reloc hvSymNextLy hvIndepNextLy hsubNL u5 hu5pc
        (by simp [Result.obligs, hvSymNextLy.res, Oblig.all])
      set t := hvSymNextLy.res.st.toState u5 _ with ht
      have hregNL : RegsPreserved [.x8] u5 t := SymState.regsPreserved hvPresNextLy u5 _
      have hmemNL : ∀ a, t.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemNextLy u5 _
      have hstTail : Steps image u3 (2 + (8+(if ly=2 then 4 else 6)) + stP + 2) (2 + (8+(if ly=2 then 4 else 6)) + stP + 2) t :=
        Steps.of_eq (hstTC.trans (hstTL.trans (hstP.trans hstNL)))
          (by simp [hvSymTopChk3.res, hvSymTopLoad.res, hvSymNextLy.res]; omega)
          (by simp [hvSymTopChk3.res, hvSymTopLoad.res, hvSymNextLy.res]; omega)
      refine (SimRun.of_steps_val (postFn r.1) hstTail).conseq (by omega) ?_
      rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
      have hres_eq : postFn r.1 = some (pair, 0) := by
        simp only [postFn, topIdx, dif_pos htopIdx_lt, topS, pair]
      have hregP' : RegsPreserved hvClimbFinishClob u4 u5 := fun reg _ => hregP reg
      have hregAll : RegsPreserved hvClimbFinishClob s t :=
        (((hreg_s3.trans (hregTC.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregTL.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          hregP' (fun _ h => h) (fun _ h => h)).trans
          (hregNL.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine ⟨hregAll,
        fun a ha => by
          rw [hmemNL, hmemP a (by intro rng hr; simp at hr; subst hr; exact ha (sp.toNat + 104, sp.toNat + 152) (by simp)),
              hmemTL, hmem3_s a (by intro rng hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))],
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hne3, ↓reduceIte]; omega,
        by simp only [hc1_eq, ExecCost.add, ExecCost.zero, hne3, ↓reduceIte]; omega, ?_⟩
      rw [hres_eq]
      exact ⟨by rw [if_pos h3]; simp only [ht, SymState.toState_pc, hvSymNextLy.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun _ => ⟨by simp only [ht, SymState.toState_getReg, hvSymNextLy.res, RegFile.get, E.eval, BinOp.eval,
                       hregP, hregTL .x8 (by decide), hregTC .x8 (by decide), hregL .x8 (by decide),
                       hreg_s2 .x8 (by decide), hx8, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          ⟨(hmemNL _).trans hp1.1, (hmemNL _).trans hp1.2.1, (hmemNL _).trans hp1.2.2⟩,
          ⟨(hmemNL _).trans hp2.1, (hmemNL _).trans hp2.2.1, (hmemNL _).trans hp2.2.2⟩⟩,
        fun hly3 => absurd hly3 hne3⟩)
      (by rw [if_neg hne3]; omega)
  · have hly3 : ly = 3 := by omega
    subst hly3
    -- `[182..227]` eight ordinary joins, stopping at `[182]` with `x26 = 8`
    have hloop := hv_mk_loop_spec hcode hhmm hhnm 3 tree (stageNormalized p) auth0 0 hly
      7 0 lf leafM 0 (by decide) (by decide) hlf1024 u2 hsigU2 ha0U2
      hu2pc (by rw [hreg_s2 .x8 (by decide), hx8]) (by rw [hreg_s2 .x18 (by decide), hx18])
      (by rw [hreg_s2 .x20 (by decide), hx20]) (by rw [hreg_s2 .x21 (by decide), hx21])
      (by rw [hreg_s2 .x22 (by decide), hx22]) (by rw [hregIB .x23 (by decide), hu1_23])
      hu2_24 hu2_25 hu2_26
    rw [htAuthList_stage p auth0 0 3] at hloop
    have hsimLoop := SimRun.steps_then hstPre hloop
    have hcl : htVerifyClimbM 3 tree (auth0 :: sliceMerkle p (htMerkleOff 3) 7) 8 0 lf leafM 0 =
        htVerifyClimbM 3 tree (htAuthList p auth0 0 3) (7 + 1) 0 lf leafM 0 :=
      htVerifyClimbM_congr 3 tree _ _ 8 0 lf leafM 0
        (fun j _ hj => (htAuthList3_getD_lt p auth0 0 (by omega)).symm)
    set topFn : Node → OracleComp HashSpec (Option ((Node × Node) × BitVec 256)) := fun x =>
      match restoreTop p.authTopRem x carryMsg with
      | none => pure none
      | some y =>
          let (left, right) := if lf / 256 = 0 then (x, y) else (y, x)
          do let finalRaw ← hQuery (wireH 3 tree 0 8 left right)
             pure (some (((0 : Node), (0 : Node)), finalRaw)) with htopFn
    have hcomp_eq : comp =
        htVerifyClimbM 3 tree (htAuthList p auth0 0 3) (7 + 1) 0 lf leafM 0 >>= fun r => topFn r.1 := by
      have sameBind := congrArg
        (fun walk : OracleComp HashSpec (Node × BitVec 256) => walk >>= fun r => topFn r.1) hcl
      refine Eq.trans ?_ sameBind
      simpa only [comp, if_neg (Nat.lt_irrefl 3), topFn] using
        (bind_climb_half (htVerifyClimbM 3 tree (auth0 :: sliceMerkle p (htMerkleOff 3) 7) 8 0 lf leafM 0) topFn)
    rw [hcomp_eq]
    refine SimRun.bind_to hsimLoop (k2 := 147 + 2) (fun u3 r c1 hP1 _ => by
      obtain ⟨c1', ⟨hu3pc, hu3_20, hu3_21, hu3_22, _, hu3_25, hu3_26, _, _, _, _, hregL, hmemL, hstL, hcycL, _, _, hxMerk⟩, _, hc1_eq⟩ := hP1
      rw [if_pos (by decide)] at hu3pc
      have hreg_s3 : RegsPreserved hvClimbFinishClob s u3 :=
        (hreg_s2.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem3_s : MemEqOutside [(0x1000, 0x1060)] s u3 := fun a ha => by rw [hmemL a ha, hmemI2]
      have hmem3 : ∀ a : Word, ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1060) → u3.getMem a = s.getMem a :=
        fun a ha => hmem3_s a (fun r hr => by simp at hr; subst hr; omega)
      have hlf512 : lf < 512 := by simpa [htHeight] using hlf
      have hq0lt : p.authTopRem < 111 * 2^96 := normalized_top_lt hnorm
      rcases r with ⟨x, raw⟩
      dsimp only at hu3_20 hu3_21 hu3_22
      have htop := hv_mk_top_spec wire hcode hhmm hhnm hrb hrp tree lf p.authTopRem carryMsg x hlf512
        hxMerk hq0lt hcarry u3
        (hro.of_memEqOutside hmem3_s (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide))
        (by rw [hmem3 ADDR_CARRY_REM (by decide)]; exact hsig.topRemLo)
        (by rw [hmem3 (ADDR_CARRY_REM + 8#64) (by decide)]; exact hsig.topRemHi)
        (by rw [hmem3 (ADDR_POS + 40#64) (by decide)]; exact hcm)
        hu3pc
        (by rw [hregL .x8 (by decide), hreg_s2 .x8 (by decide), hx8])
        (by rw [hregL .x18 (by decide), hreg_s2 .x18 (by decide), hx18])
        hu3_20 hu3_21 hu3_22
        (by rw [hregL .x23 (by decide), hregIB .x23 (by decide), hu1_23])
        hu3_25 hu3_26
      show SimRun image u3 (topFn x) (147 + 2) _
      refine SimRun.then_steps_var htop (fun t res c2 hP2 _ => ?_)
      obtain ⟨hregT, hmemT, hstT, hcycT, hresT⟩ := hP2
      cases res with
      | none =>
        refine ⟨0, 0, t, Nat.zero_le _, Steps.refl t, ?_⟩
        refine ⟨hreg_s3.trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a ha => by
            rw [hmemT a (by intro rng hr; simp at hr; rcases hr with rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1340, 0x1358) (by simp)),
              hmem3_s a (by intro rng hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))],
          by simp only [hc1_eq, ExecCost.add, ExecCost.zero, htClimbN, Nat.reduceEqDiff, ↓reduceIte]; omega,
          by simp only [hc1_eq, ExecCost.add, ExecCost.zero, htClimbN, Nat.reduceEqDiff, ↓reduceIte]; omega,
          hresT⟩
      | some v =>
        rcases v with ⟨pr, finalRaw⟩
        obtain ⟨htpc, hm0, hm8, hm16, hm24⟩ := hresT
        have hstTC := symRun_reloc hvSymTopChk3 hvIndepTopChk3 hsubTC t htpc
          (by simp [Result.obligs, hvSymTopChk3.res, Oblig.all])
        set tc := hvSymTopChk3.res.st.toState t _ with htc
        have hregTC : RegsPreserved [.x5] t tc := SymState.regsPreserved hvPresTopChk3 t _
        have hmemTC : ∀ a, tc.getMem a = t.getMem a := SymState.memEq_of_nil hvMemTopChk3 t _
        have hregTop : RegsPreserved hvClimbFinishClob s t :=
          hreg_s3.trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have htcpc : tc.pc = base + BitVec.ofNat 64 (4 * 253) := by
          simp only [htc, SymState.toState_pc, hvSymTopChk3.res, E.eval, CmpOp.eval,
            hregT .x8 (by decide), hregL .x8 (by decide), hreg_s2 .x8 (by decide), hx8,
            show BitVec.ofNat 64 3 = 3#64 from rfl,
            beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨2, 2, tc, le_refl _, Steps.of_eq hstTC rfl rfl, ?_⟩
        refine ⟨hregTop.trans (hregTC.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a ha => by
            rw [hmemTC, hmemT a (by intro rng hr; simp at hr; rcases hr with rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1340, 0x1358) (by simp)),
              hmem3_s a (by intro rng hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))],
          by simp only [hc1_eq, ExecCost.add, ExecCost.zero, htClimbN, Nat.reduceEqDiff, ↓reduceIte]; omega,
          by simp only [hc1_eq, ExecCost.add, ExecCost.zero, htClimbN, Nat.reduceEqDiff, ↓reduceIte]; omega, ?_⟩
        exact ⟨by rw [if_neg (by decide)]; exact htcpc,
          fun h => absurd h (by decide),
          fun _ => ⟨(hmemTC _).trans hm0, (hmemTC _).trans hm8, (hmemTC _).trans hm16, (hmemTC _).trans hm24⟩⟩)
      (by simp only [htClimbN, Nat.reduceEqDiff, ↓reduceIte]; omega)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb
