import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `unpack_sig` Phases 1–2 (`UnpackSigTail.lean`)

Proves:
- Phase 1 (`us_phase1_tail`, `VF_CODE_unpack_sig[0..61]`): prologue stack save at `sp = DATA_BASE`,
  20-limb LE load of `tail640` (`raw[2772..2851]`), base-`5^13` (×13) and base-`5^9` (×1) quint
  extraction into `ADDR_NARR[0..176].q` + `s4 = ctr2Hi`, and `validTail` check (`ADDR_TAIL[7] >>> 1 = 0`, `ADDR_TAIL[8..19] = 0`).
- Phase 2 (`us_phase2_top_mid`, `VF_CODE_unpack_sig[62..136]`): `topBits` unpacking into `ADDR_SALT`
  and `ADDR_CTRS`, zeroing `ADDR_MIDBUF[0..192)`, copying `midLo` (`raw[2603..2771]`) + `remMid`
  into `ADDR_MIDBUF` (`MidBufHolds (allMid.zeroExtend 1536)`), and chain-loop setup.
- Epilogue (`us_epilogue`, `VF_CODE_unpack_sig[228..236]`): restores `ra, s0..s5, sp` and returns.

Derived from submission 23aece34's file of the same name (Apache 2.0). Changed for the dense layer labels: the
signature is 2,852 bytes; the tail is `raw[2772..2851]` (bit 22176); the top field is 225 bits (remMid 8, salt at bit
8, ctr0 at 137, ctr1 at 160, ctr2Lo at 183, ctr3 at 203..224), so the canonical-tail check reads `limb 7 >>> 1` and
limbs 8..19 (`topNat_lt_pow225_iff`, from `topNat_lt_pow256_iff_limbs_zero`; `topNat_lt_pow220_iff` is retired) and
ctr3 takes its top bit from limb 7 through `us_c3_shim` (`VF_CODE_us_c3_shim` at `0x14f4`, entered from word 109
and returning to word 111; T3 is limb 6 alone); 169 middle bytes are copied and remMid is byte 169 of
`ADDR_MIDBUF` (`allMid : BitVec 1360`).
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

abbrev VF_US_BASE : Word := 0x16ac#64
abbrev US_SP_FRAME : Word := 0xfffc70#64  -- DATA_BASE - 64

/-! ### Shared `unpack_sig` Symbolic Blocks (Phases 1–2 & Epilogue) -/

private def usBlkPro : List (BitVec 32) := VF_CODE_unpack_sig.take 14
private def usBlkTLPre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 14).take 2
private def usBlkTLPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 17).take 5
private def usBlkQInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 22).take 3
private def usBlkQ13Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 25).take 2
private def usBlkQ13Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 28).take 3
private def usBlkQInner : List (BitVec 32) := (VF_CODE_unpack_sig.drop 31).take 6
private def usBlkQ13Post : List (BitVec 32) := (VF_CODE_unpack_sig.drop 37).take 2
private def usBlkQ10Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 39).take 2
private def usBlkQ10Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 42).take 3
private def usBlkChkInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 51).take 6
private def usBlkChkLoop : List (BitVec 32) := (VF_CODE_unpack_sig.drop 57).take 4
private def usBlkChkBr : List (BitVec 32) := (VF_CODE_unpack_sig.drop 61).take 1

private def usBlkTopLoad : List (BitVec 32) := (VF_CODE_unpack_sig.drop 62).take 15
private def usBlkSaltSt : List (BitVec 32) := (VF_CODE_unpack_sig.drop 77).take 14
private def usBlkCtrSt : List (BitVec 32) := (VF_CODE_unpack_sig.drop 91).take 21
private def usBlkCtrSt3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 111).take 1
private def usBlkMZInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 112).take 4
private def usBlkMZLoop : List (BitVec 32) := (VF_CODE_unpack_sig.drop 116).take 3
private def usBlkMCInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 119).take 6
private def usBlkMCAddr1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 125).take 1
private def usBlkMCAddr2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 127).take 1
private def usBlkMCPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 129).take 2
private def usBlkChainInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 132).take 5

private def usBlkInv : List (BitVec 32) := (VF_CODE_unpack_sig.drop 227).take 1
private def usBlkEp : List (BitVec 32) := (VF_CODE_unpack_sig.drop 228).take 8

shrincs_block usSymPro := symRun {} usBlkPro 0x1000#64 18
shrincs_block usSymTLPre := symRun {} usBlkTLPre 0x1000#64 4
shrincs_block usSymTLPost := symRun {} usBlkTLPost 0x1000#64 8
shrincs_block usSymQInit := symRun {} usBlkQInit 0x1000#64 5
shrincs_block usSymQ13Pre := symRun {} usBlkQ13Pre 0x1000#64 4
shrincs_block usSymQ13Mid := symRun {} usBlkQ13Mid 0x1000#64 5
shrincs_block usSymQInner := symRun {} usBlkQInner 0x1000#64 8
shrincs_block usSymQ13Post := symRun {} usBlkQ13Post 0x1000#64 4
shrincs_block usSymQ10Pre := symRun {} usBlkQ10Pre 0x1000#64 4
shrincs_block usSymQ10Mid := symRun {} usBlkQ10Mid 0x1000#64 5
shrincs_block usSymChkInit := symRun {} usBlkChkInit 0x1000#64 8
shrincs_block usSymChkLoop := symRun {} usBlkChkLoop 0x1000#64 6
shrincs_block usSymChkBr := symRun {} usBlkChkBr 0x1000#64 3

shrincs_block usSymTopLoad := symRun {} usBlkTopLoad 0x1000#64 20
shrincs_block usSymSaltSt := symRun {} usBlkSaltSt 0x1000#64 18
shrincs_block usSymCtrSt := symRun {} usBlkCtrSt 0x1000#64 25
shrincs_block usSymC3Shim := symRun {} VF_CODE_us_c3_shim 0x1000#64 6
shrincs_block usSymCtrSt3 := symRun {} usBlkCtrSt3 0x1000#64 3
shrincs_block usSymMZInit := symRun {} usBlkMZInit 0x1000#64 6
shrincs_block usSymMZLoop := symRun {} usBlkMZLoop 0x1000#64 5
shrincs_block usSymMCInit := symRun {} usBlkMCInit 0x1000#64 8
shrincs_block usSymMCAddr1 := symRun {} usBlkMCAddr1 0x1000#64 3
shrincs_block usSymMCAddr2 := symRun {} usBlkMCAddr2 0x1000#64 3
shrincs_block usSymMCPost := symRun {} usBlkMCPost 0x1000#64 4
shrincs_block usSymChainInit := symRun {} usBlkChainInit 0x1000#64 8

shrincs_block usSymInv := symRun {} usBlkInv 0x1000#64 3
shrincs_block usSymEp := symRun {} usBlkEp 0x1000#64 12

private theorem usIndepPro : allPcIndep usBlkPro = true := by decide
private theorem usIndepTLPre : allPcIndep usBlkTLPre = true := by decide
private theorem usIndepTLPost : allPcIndep usBlkTLPost = true := by decide
private theorem usIndepQInit : allPcIndep usBlkQInit = true := by decide
private theorem usIndepQ13Pre : allPcIndep usBlkQ13Pre = true := by decide
private theorem usIndepQ13Mid : allPcIndep usBlkQ13Mid = true := by decide
private theorem usIndepQInner : allPcIndep usBlkQInner = true := by decide
private theorem usIndepQ13Post : allPcIndep usBlkQ13Post = true := by decide
private theorem usIndepQ10Pre : allPcIndep usBlkQ10Pre = true := by decide
private theorem usIndepQ10Mid : allPcIndep usBlkQ10Mid = true := by decide
private theorem usIndepChkInit : allPcIndep usBlkChkInit = true := by decide
private theorem usIndepChkLoop : allPcIndep usBlkChkLoop = true := by decide
private theorem usIndepChkBr : allPcIndep usBlkChkBr = true := by decide
private theorem usIndepTopLoad : allPcIndep usBlkTopLoad = true := by decide
private theorem usIndepSaltSt : allPcIndep usBlkSaltSt = true := by decide
private theorem usIndepCtrSt : allPcIndep usBlkCtrSt = true := by decide
private theorem usIndepC3Shim : allPcIndep VF_CODE_us_c3_shim = true := by decide
private theorem usIndepCtrSt3 : allPcIndep usBlkCtrSt3 = true := by decide
private theorem usIndepMZInit : allPcIndep usBlkMZInit = true := by decide
private theorem usIndepMZLoop : allPcIndep usBlkMZLoop = true := by decide
private theorem usIndepMCInit : allPcIndep usBlkMCInit = true := by decide
private theorem usIndepMCAddr1 : allPcIndep usBlkMCAddr1 = true := by decide
private theorem usIndepMCAddr2 : allPcIndep usBlkMCAddr2 = true := by decide
private theorem usIndepMCPost : allPcIndep usBlkMCPost = true := by decide
private theorem usIndepChainInit : allPcIndep usBlkChainInit = true := by decide
private theorem usIndepInv : allPcIndep usBlkInv = true := by decide
private theorem usIndepEp : allPcIndep usBlkEp = true := by decide

private theorem usMemNilTLPre : usSymTLPre.res.st.mem = [] := rfl
private theorem usMemNilQInit : usSymQInit.res.st.mem = [] := rfl
private theorem usMemNilQ13Pre : usSymQ13Pre.res.st.mem = [] := rfl
private theorem usMemNilQ13Mid : usSymQ13Mid.res.st.mem = [] := rfl
private theorem usMemNilQ13Post : usSymQ13Post.res.st.mem = [] := rfl
private theorem usMemNilQ10Pre : usSymQ10Pre.res.st.mem = [] := rfl
private theorem usMemNilQ10Mid : usSymQ10Mid.res.st.mem = [] := rfl
private theorem usMemNilChkInit : usSymChkInit.res.st.mem = [] := rfl
private theorem usMemNilChkLoop : usSymChkLoop.res.st.mem = [] := rfl
private theorem usMemNilChkBr : usSymChkBr.res.st.mem = [] := rfl
private theorem usMemNilTopLoad : usSymTopLoad.res.st.mem = [] := rfl
private theorem usMemNilC3Shim : usSymC3Shim.res.st.mem = [] := rfl
private theorem usMemNilMZInit : usSymMZInit.res.st.mem = [] := rfl
private theorem usMemNilMCInit : usSymMCInit.res.st.mem = [] := rfl
private theorem usMemNilMCAddr1 : usSymMCAddr1.res.st.mem = [] := rfl
private theorem usMemNilMCAddr2 : usSymMCAddr2.res.st.mem = [] := rfl
private theorem usMemNilMCPost : usSymMCPost.res.st.mem = [] := rfl
private theorem usMemNilChainInit : usSymChainInit.res.st.mem = [] := rfl
private theorem usMemNilInv : usSymInv.res.st.mem = [] := rfl
private theorem usMemNilEp : usSymEp.res.st.mem = [] := rfl

private theorem usQ10InnerCodeEq : (VF_CODE_unpack_sig.drop 45).take 6 = usBlkQInner := by decide

theorem usSub (idx len : Nat) (blk : List (BitVec 32))
    (h : (VF_CODE_unpack_sig.drop idx).take len = blk) (hb : idx + len ≤ 237) :
    CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]
  exact CodeAt.sub codeAt_VF_unpack_sig idx len (by have : VF_CODE_unpack_sig.length = 237 := rfl; omega)

private theorem getReg_setByte (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

private theorem bv_mask_getLsbD_false (m k b : Nat) (hm : m < 2 ^ k) (hkb : k ≤ b) :
    (BitVec.ofNat 64 m).getLsbD b = false := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : m % 2 ^ 64 < 2 ^ b := lt_of_le_of_lt (Nat.mod_le _ _)
    (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hkb))
  rw [Nat.div_eq_of_lt hlt]; rfl

/-- Epilogue of `unpack_sig` (`[228..236]`): restores `ra, s0..s5`, `sp = DATA_BASE`, returns. -/
theorem us_epilogue (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 228))
    (h2 : s.getReg .x2 = US_SP_FRAME) :
    ∃ t,
      Steps verifyImage s 9 9 t ∧
      t.pc = s.getMem US_SP_FRAME &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem US_SP_FRAME ∧
      t.getReg .x2 = DATA_BASE ∧
      t.getReg .x8 = s.getMem (US_SP_FRAME + 8#64) ∧
      t.getReg .x9 = s.getMem (US_SP_FRAME + 16#64) ∧
      t.getReg .x18 = s.getMem (US_SP_FRAME + 24#64) ∧
      t.getReg .x19 = s.getMem (US_SP_FRAME + 32#64) ∧
      t.getReg .x20 = s.getMem (US_SP_FRAME + 40#64) ∧
      t.getReg .x21 = s.getMem (US_SP_FRAME + 48#64) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : usSymEp.res.obligs s := by
    simp only [Result.obligs, usSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, BitVec.add_zero]
    decide
  have hst := symRun_reloc usSymEp usIndepEp (usSub 228 8 usBlkEp rfl (by decide)) s hpc hobl
  set s1 := usSymEp.res.st.toState s (usSymEp.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 228)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 236) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymEp.res, E.eval]; decide
  have hreg : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilEp s _
  have hret := Steps.of_ret codeAt_VF_unpack_sig 236 rfl s1 hs1_pc
  refine ⟨s1.setPC (s1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hst.trans hret) (by simp [usSymEp.res]) (by simp [usSymEp.res]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = _
    rw [hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, h2]; decide
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg r hr
  · intro a; rw [MachineState.getMem_setPC]; exact hmem a

/-! ### Phase 1 Loop Helpers (`us_tail_load`, `us_q_inner`, `us_q13_grp`, `us_chk_top`) -/

private theorem readBuffer_slice_eq (s : MachineState) (base off len total : Nat)
    (h : off + len ≤ total) :
    readBuffer s (base + off) len = (readBuffer s base total).extractLsb' (8 * off) (8 * len) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [readBuffer_getLsbD s (base + off) len bit hbit, BitVec.getLsbD_extractLsb']
  simp only [hbit, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD s base total (8 * off + bit) (by omega)]
  have hd : (8 * off + bit) / 8 = off + bit / 8 := by omega
  have hm : (8 * off + bit) % 8 = bit % 8 := by omega
  rw [hd, hm, Nat.add_assoc]

private theorem us_tail_load_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 20) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2772 + 4 * i) →
      s.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 20#64 →
      ∃ t,
        Steps verifyImage s (41 * rem) (41 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) ∧
        (∀ k : Fin 20, i ≤ k.val →
          t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
            BitVec.ofNat 64 (((raw.extractLsb' 22176 640).toNat / 2 ^ (32 * k.val)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 160)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h8 h9 h18 h19
    have hi_lt : i < 20 := by omega
    -- [14..15]
    have hstPre := symRun_reloc usSymTLPre usIndepTLPre (usSub 14 2 usBlkTLPre rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymTLPre.res, Oblig.all])
    set s1 := usSymTLPre.res.st.toState s (usSymTLPre.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 16) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymTLPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilTLPre s _
    -- [16]: `jal x1, load_le_bytes` (`0xf91ff0ef`, simm = -112)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 112)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 16 0xf91ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 112))) with hs2
    have hs2_pc : s2.pc = 0x167c#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstLLB, hs3_pc, hs3_10, hregLLB, hmemLLB⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 2772 + 4 * i)) 4
        (by decide) (by decide) (by simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [usSymTLPre.res, RegFile.get, E.eval, BinOp.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [usSymTLPre.res, RegFile.get, E.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by
      rw [hs3_pc]; decide
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemLLB, hs2, jal_getMem, hmemPre]
    have hs3_val : s3.getReg .x10 = BitVec.ofNat 64 (((raw.extractLsb' 22176 640).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs3_10]
      have hrb2 : readBuffer s2 (BitVec.ofNat 64 (80 + 2772 + 4 * i)).toNat 4 = readBuffer s (80 + (2772 + 4 * i)) 4 := by
        have haddr : (BitVec.ofNat 64 (80 + 2772 + 4 * i)).toNat = 80 + (2772 + 4 * i) := by
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [haddr]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hb : s2.getByte (BitVec.ofNat 64 (80 + (2772 + 4 * i) + k)) = s.getByte (BitVec.ofNat 64 (80 + (2772 + 4 * i) + k)) := by
          unfold MachineState.getByte; rw [hs2, jal_getMem, hmemPre]
        rw [hb]
      rw [hrb2, readBuffer_slice_eq s 80 (2772 + 4 * i) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
      congr 1
      have hex : (raw.extractLsb' (8 * (2772 + 4 * i)) (8 * 4)) =
          (raw.extractLsb' 22176 640).extractLsb' (32 * i) 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
          show 32 * i + b < 640 by omega, show 22176 + (32 * i + b) = 8 * (2772 + 4 * i) + b by omega]
      rw [hex, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    -- [17..21]: store + increment + branch
    have hsubPost := CodeAt.sub codeAt_VF_unpack_sig 17 5 (by decide)
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 2772 + 4 * i) := by
      rw [hregLLB .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) := by
      rw [hregLLB .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x9 (by decide), h9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 i := by
      rw [hregLLB .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x18 (by decide), h18]
    have hs3_19 : s3.getReg .x19 = 20#64 := by
      rw [hregLLB .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
    have hoblPost : usSymTLPost.res.obligs s3 := by
      simp only [Result.obligs, usSymTLPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstPost := symRun_reloc usSymTLPost usIndepTLPost (usSub 17 5 usBlkTLPost rfl (by decide)) s3 hs3_pc' hoblPost
    set s4 := usSymTLPost.res.st.toState s3 (usSymTLPost.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs4
    have hregPost : RegsPreserved [.x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemPost : MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1))] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1)) (by simp)
      simp only [usSymTLPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs3_9, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem04 : MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1))] s s4 :=
      fun a ha => (hmemPost a ha).trans (hmem03 a)
    have hreg04 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s s4 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregLLB r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_slot : s4.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' 22176 640).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs4, SymState.toState_getMem]; simp only [usSymTLPost.res, memEval, Addr.eval, E.eval,
        hs3_9, BitVec.add_zero, ↓reduceIte, hs3_val]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 20#64 = decide (i + 1 < 20) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst04 : Steps verifyImage s 41 41 s4 :=
      Steps.of_eq (((hstPre.trans hstJal).trans hstLLB).trans hstPost)
        (by simp [usSymTLPre.res, usSymTLPost.res]) (by simp [usSymTLPre.res, usSymTLPost.res])
    cases m with
    | zero =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show ¬ (i + 1 < 20) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s4, by simpa using hst04, hs4_pc, ?_, hreg04, ?_⟩
      · intro k hk
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hs4_slot
      · exact hmem04.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 160) (by simp); omega)
    | succ m' =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show i + 1 < 20 by omega, decide_true, ↓reduceIte]
        decide
      have hraw4 : readBuffer s4 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s4.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
          hmem04.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_TAIL, BitVec.toNat_ofNat]; omega)
            (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
              simp only [ADDR_TAIL, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
        rw [hb]
      obtain ⟨t, hstT, htpc, htmem, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc hraw4
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_8,
                show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_9]
              apply BitVec.eq_of_toNat_eq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_18, bv_ofNat_add])
          (by rw [hregPost .x19 (by decide), hs3_19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ?_,
        hreg04.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : i + 1 ≤ k.val
        · exact htmem k hgt
        · have hkeq : k.val = i := by omega
          rw [hkeq, hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          exact hs4_slot
      · refine (hmem04.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 160) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 160) (by simp); omega

private theorem us_q_inner_loop (loopIdx : Nat) (hcodeEq : (VF_CODE_unpack_sig.drop loopIdx).take 6 = usBlkQInner)
    (hidxBound : loopIdx + 6 ≤ 237) (baseIdx cnt : Nat) (hcnt : cnt ≤ 13) (hbase : baseIdx + cnt ≤ N_NODES) :
    ∀ (rem j val : Nat) (_hj : j + rem = cnt) (_hpos : 0 < rem) (_hval : val < 2 ^ 64) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx) →
      s.getReg .x10 = BitVec.ofNat 64 val →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) →
      s.getReg .x5 = BitVec.ofNat 64 j →
      s.getReg .x6 = BitVec.ofNat 64 cnt →
      s.getReg .x7 = 5#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (12 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * (loopIdx + 6)) ∧
        t.getReg .x10 = BitVec.ofNat 64 (val / 5 ^ rem) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + cnt)) ∧
        (∀ k, k < rem →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j + k) + 16)) =
            BitVec.ofNat 64 ((val / 5 ^ k) % 5)) ∧
        RegsPreserved [.x5, .x10, .x18, .x28] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro j val hj _ hval s hpc h10 h18 h5 h6 h7
    have hsub : CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx)) usBlkQInner := by
      rw [← hcodeEq]; exact CodeAt.sub codeAt_VF_unpack_sig loopIdx 6 (by have : VF_CODE_unpack_sig.length = 237 := rfl; omega)
    have hobl : usSymQInner.res.obligs s := by
      simp only [Result.obligs, usSymQInner.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h18]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega)
    have hst := symRun_reloc usSymQInner usIndepQInner hsub s hpc hobl
    set s1 := usSymQInner.res.st.toState s (usSymQInner.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x10, .x18, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1)) (by simp)
      simp only [usSymQInner.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h18] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hbase this; omega
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (val / 5) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h10, h7]
      exact rv64_divu_ofNat val 5 hval (by decide) (by decide)
    have hs1_18 : s1.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + (j + 1))) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h18]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
    have hs1_slot : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16)) = BitVec.ofNat 64 (val % 5) := by
      rw [hs1, SymState.toState_getMem]; simp only [usSymQInner.res, memEval, Addr.eval, E.eval, BinOp.eval, h18, h10, h7]
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16) = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) + 16#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
      rw [ha, if_pos rfl]
      exact rv64_remu_ofNat val 5 hval (by decide) (by decide)
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 cnt) = decide (j + 1 < cnt) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * (loopIdx + 6)) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymQInner.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (j + 1 < cnt) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off VF_US_BASE _ _ _ (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      refine ⟨s1, Steps.of_eq hst (by simp [usSymQInner.res]) (by simp [usSymQInner.res]), hs1_pc,
        by simpa using hs1_10, by simpa [show j + 1 = cnt by omega] using hs1_18, ?_, hreg, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; simpa using hs1_slot
      · simpa [show baseIdx + cnt = baseIdx + j + 1 by omega] using hmem
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymQInner.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show j + 1 < cnt by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off VF_US_BASE _ _ _ (by
          rw [show (0x1000#64 - 0x1000#64 : Word) = 0#64 from rfl, BitVec.add_zero])
      obtain ⟨t, hstT, htpc, ht10, ht18, htmem, hregT, hmemT⟩ :=
        ih (j + 1) (val / 5) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hval)
          s1 hs1_pc hs1_10 hs1_18
          (by rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h5, bv_ofNat_add])
          (by rw [hreg .x6 (by decide), h6]) (by rw [hreg .x7 (by decide), h7])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [usSymQInner.res]; omega) (by simp [usSymQInner.res]; omega),
        htpc, by rw [ht10, Nat.div_div_eq_div_mul, ← pow_succ'], ht18, ?_,
        hreg.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, pow_zero, Nat.div_one]
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega)]
          exact hs1_slot
        | succ k' =>
          have h1 := htmem k' (by omega)
          rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
          simpa only [show baseIdx + (j + 1) + k' = baseIdx + j + (k' + 1) by omega] using h1
      · refine (hmem.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt)) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt)) (by simp); omega

private theorem us_q13_grp_loop (tailNat : Nat) (htail : tailNat < 2 ^ 640) :
    ∀ (rem g : Nat) (_hg : g + rem = 13) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) →
      s.getReg .x8 = BitVec.ofNat 64 g →
      s.getReg .x9 = 13#64 →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (13 * g)) →
      TailLimbsHold s (tailNat / 5 ^ (13 * g)) →
      ∃ t,
        Steps verifyImage s (253 * rem) (451 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 39) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * 169) ∧
        TailLimbsHold t (tailNat / 5 ^ 169) ∧
        (∀ k, 13 * g ≤ k → k < 169 →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k + 16)) =
            BitVec.ofNat 64 ((tailNat / 5 ^ k) % 5)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x18, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160),
                      (ADDR_NARR.toNat + 32 * (13 * g), ADDR_NARR.toNat + 32 * 169)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro g hg _ s hpc h8 h9 h18 htl
    have hg_lt : g < 13 := by omega
    -- [25..26]: `li a0, POW5_13`
    have hstPre := symRun_reloc usSymQ13Pre usIndepQ13Pre (usSub 25 2 usBlkQ13Pre rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymQ13Pre.res, Oblig.all])
    set s1 := usSymQ13Pre.res.st.toState s (usSymQ13Pre.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 27) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymQ13Pre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilQ13Pre s _
    -- [27]: `jal x1, divmod_u32` (`0xed5ff0ef`, simm = -300)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 300)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 27 0xed5ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 300))) with hs2
    have hs2_pc : s2.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstDM, hs3_pc, hs3_10, hs3_tl, hregDM, hmemDM⟩ :=
      divmodU32_spec codeAt_VF_divmod_u32 s2 hs2_pc (tailNat / 5 ^ (13 * g)) (5 ^ 13)
        (lt_of_le_of_lt (Nat.div_le_self _ _) htail) (by decide) (by decide)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymQ13Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (fun k => by rw [hs2, jal_getMem, hmemPre]; exact htl k)
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs3_pc]; decide
    -- [28..30]: `li t0, 0; li t1, 13; li t2, 5`
    have hstMid := symRun_reloc usSymQ13Mid usIndepQ13Mid (usSub 28 3 usBlkQ13Mid rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, usSymQ13Mid.res, Oblig.all])
    set s4 := usSymQ13Mid.res.st.toState s3 (usSymQ13Mid.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 31) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymQ13Mid.res, E.eval]; decide
    have hregMid : RegsPreserved [.x5, .x6, .x7] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMid : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilQ13Mid s3 _
    -- [31..36]: inner loop (`cnt = 13`)
    set grpVal := (tailNat / 5 ^ (13 * g)) % 5 ^ 13
    have hgrp_lt : grpVal < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    obtain ⟨s5, hstIn, hs5_pc, _, hs5_18, hs5_q, hregIn, hmemIn⟩ :=
      us_q_inner_loop 31 rfl (by decide) (13 * g) 13 le_rfl (by unfold N_NODES; omega)
        13 0 grpVal (by decide) (by decide) hgrp_lt s4 hs4_pc
        (by rw [hregMid .x10 (by decide), hs3_10])
        (by rw [hregMid .x18 (by decide), hregDM .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
              hregPre .x18 (by decide), h18]; simp)
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ13Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ13Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ13Mid.res, RegFile.get, E.eval])
    -- [37..38]: `addi s0, s0, 1; bltu s0, s1, -52`
    have hstPost := symRun_reloc usSymQ13Post usIndepQ13Post (usSub 37 2 usBlkQ13Post rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, usSymQ13Post.res, Oblig.all])
    set s6 := usSymQ13Post.res.st.toState s5 (usSymQ13Post.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs6
    have hregPost : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemPost : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilQ13Post s5 _
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 g := by
      rw [hregIn .x8 (by decide), hregMid .x8 (by decide), hregDM .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x8 (by decide), h8]
    have hs5_9 : s5.getReg .x9 = 13#64 := by
      rw [hregIn .x9 (by decide), hregMid .x9 (by decide), hregDM .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x9 (by decide), h9]
    have hreg06 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x18, .x28, .x29, .x30] s s6 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregIn r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregMid r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem06 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160),
                                (ADDR_NARR.toNat + 32 * (13 * g), ADDR_NARR.toNat + 32 * (13 * (g + 1)))] s s6 := by
      intro a ha
      have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
      have h1 := ha (ADDR_NARR.toNat + 32 * (13 * g), ADDR_NARR.toNat + 32 * (13 * (g + 1))) (by simp)
      rw [hmemPost, hmemIn a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemMid, hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hs2, jal_getMem, hmemPre]
    have hs6_tl : TailLimbsHold s6 (tailNat / 5 ^ (13 * (g + 1))) := fun k => by
      rw [hmemPost, hmemIn _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hmemMid]
      have hdiv : tailNat / 5 ^ (13 * g) / 5 ^ 13 = tailNat / 5 ^ (13 * (g + 1)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 13 * g + 13 = 13 * (g + 1) by omega]
      rw [← hdiv]; exact hs3_tl k
    have hs6_q : ∀ k, k < 13 →
        s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (13 * g + k) + 16)) =
          BitVec.ofNat 64 ((tailNat / 5 ^ (13 * g + k)) % 5) := fun k hk => by
      rw [hmemPost]
      have h1 := hs5_q k hk
      simp only [Nat.add_zero] at h1; rw [h1]; congr 1
      have hpow : 5 ^ 13 = 5 ^ k * (5 * 5 ^ (13 - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      set X := tailNat / 5 ^ (13 * g)
      have hdiv : (X % 5 ^ 13) / 5 ^ k % 5 = (X / 5 ^ k) % 5 := by
        have hd := Nat.div_add_mod X (5 ^ 13)
        have hX : X = 5 ^ k * (5 * (5 ^ (13 - k - 1) * (X / 5 ^ 13))) + X % 5 ^ 13 := by
          have h1' : 5 ^ 13 * (X / 5 ^ 13) = 5 ^ k * (5 * (5 ^ (13 - k - 1) * (X / 5 ^ 13))) := by
            rw [hpow]; ring
          omega
        conv_rhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 5 ^ k), Nat.mul_add_mod_self_left]
      rw [hdiv, Nat.div_div_eq_div_mul, ← pow_add]
    have hcmp : (BitVec.ofNat 64 g + 1#64).ult 13#64 = decide (g + 1 < 13) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst06 : Steps verifyImage s 253 451 s6 :=
      Steps.of_eq (((((hstPre.trans hstJal).trans hstDM).trans hstMid).trans hstIn).trans hstPost)
        (by simp [usSymQ13Pre.res, usSymQ13Mid.res, usSymQ13Post.res])
        (by simp [usSymQ13Pre.res, usSymQ13Mid.res, usSymQ13Post.res])
    cases m with
    | zero =>
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 39) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ13Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show ¬ (g + 1 < 13) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hg12 : 13 * (g + 1) = 169 := by omega
      refine ⟨s6, by simpa using hst06, hs6_pc,
        by rw [hregPost .x18 (by decide), hs5_18, show 13 * g + 13 = 169 by omega],
        by simpa [hg12] using hs6_tl, ?_, hreg06, by simpa [hg12] using hmem06⟩
      · intro k hk1 hk2; have h1 := hs6_q (k - 13 * g) (by omega)
        simpa [show 13 * g + (k - 13 * g) = k by omega] using h1
    | succ m' =>
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ13Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show g + 1 < 13 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht18, httl, htq, hregT, hmemT⟩ :=
        ih (g + 1) (by omega) (by omega) s6 hs6_pc
          (by rw [hs6, SymState.toState_getReg]; simp only [usSymQ13Post.res, RegFile.get, E.eval, BinOp.eval, hs5_8, bv_ofNat_add])
          (by rw [hregPost .x9 (by decide), hs5_9])
          (by rw [hregPost .x18 (by decide), hs5_18]; exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega))
          hs6_tl
      refine ⟨t, Steps.of_eq (hst06.trans hstT) (by omega) (by omega), htpc, ht18, httl, ?_,
        hreg06.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hhi : 13 * (g + 1) ≤ k
        · exact htq k hhi hk2
        · rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · right; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            · left; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have h1 := hs6_q (k - 13 * g) (by omega)
          simpa [show 13 * g + (k - 13 * g) = k by omega] using h1
      · refine (hmem06.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (13 * g), ADDR_NARR.toNat + 32 * 169) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega
        · intro a ha rng hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (13 * g), ADDR_NARR.toNat + 32 * 169) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega

private theorem us_chk_top_loop (topNat : Nat) :
    ∀ (rem i : Nat) (_hi : i + rem = 20) (_hpos : 0 < rem) (acc : Word) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 57) →
      s.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_TAIL + 160#64 →
      s.getReg .x7 = acc →
      TailLimbsHold s topNat →
      ∃ t,
        Steps verifyImage s (4 * rem) (4 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 61) ∧
        (t.getReg .x7 = 0#64 ↔ (acc = 0#64 ∧ ∀ k : Fin 20, i ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0)) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ acc s hpc h5 h6 h7 htl
    have hi_lt : i < 20 := by omega
    have hobl : usSymChkLoop.res.obligs s := by
      simp only [Result.obligs, usSymChkLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc usSymChkLoop usIndepChkLoop (usSub 57 4 usBlkChkLoop rfl (by decide)) s hpc hobl
    set s1 := usSymChkLoop.res.st.toState s (usSymChkLoop.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 57)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilChkLoop s _
    set limb := (topNat / 2 ^ (32 * i)) % 2 ^ 32
    have hlimb_lt : limb < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hs1_7 : s1.getReg .x7 = acc ||| BitVec.ofNat 64 limb := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymChkLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        h5, h7, BitVec.add_zero, htl ⟨i, hi_lt⟩]; rfl
    have hor0 : (acc ||| BitVec.ofNat 64 limb = 0#64) ↔ (acc = 0#64 ∧ limb = 0) := by
      constructor
      · intro h
        have h1 : ∀ b < 64, (acc ||| BitVec.ofNat 64 limb).getLsbD b = false := fun b hb => by rw [h]; simp
        have ha : acc = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          have := h1 b hb; simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this; simp [this.1]
        have hl : BitVec.ofNat 64 limb = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          have := h1 b hb; simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this; simp [this.2]
        refine ⟨ha, ?_⟩
        have := congrArg BitVec.toNat hl; rwa [bv_ofNat_toNat_of_lt hlimb_lt] at this
      · rintro ⟨rfl, hl⟩; rw [hl]; simp
    have hptr_next : ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_TAIL + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_TAIL + BitVec.ofNat 64 ·) (by omega)
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_TAIL + 160#64) = decide (i + 1 < 20) := by
      rw [hptr_next, bv_ult_eq]; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 20 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 61) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymChkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 20) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [usSymChkLoop.res]) (by simp [usSymChkLoop.res]), hs1_pc, ?_, hreg, hmem⟩
      rw [hs1_7, hor0]; constructor
      · rintro ⟨ha, hl⟩; refine ⟨ha, fun k hk => ?_⟩
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 57) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymChkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 20 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht7, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) (acc ||| BitVec.ofNat 64 limb) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [usSymChkLoop.res, RegFile.get, E.eval, BinOp.eval, h5, hptr_next])
          (by rw [hreg .x6 (by decide), h6]) hs1_7 (fun k => by rw [hmem]; exact htl k)
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [usSymChkLoop.res]; omega) (by simp [usSymChkLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem a)⟩
      rw [ht7, hor0]; constructor
      · rintro ⟨⟨ha, hl⟩, hall⟩; refine ⟨ha, fun k hk => ?_⟩
        by_cases hgt : i + 1 ≤ k.val
        · exact hall k hgt
        · have hkeq : k.val = i := by omega
          rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩, fun k hk => hall k (by omega)⟩

private theorem topNat_lt_pow224_iff_limbs_zero (topNat : Nat) (htop : topNat < 2 ^ 640) :
    (∀ k : Fin 20, 7 ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ topNat < 2 ^ 224 := by
  constructor
  · intro hall
    have hge : ∀ m, m ≤ 13 → topNat / 2 ^ (32 * (20 - m)) = 0 := by
      intro m; induction m with
      | zero => intro _; exact Nat.div_eq_of_lt htop
      | succ m' ih =>
        intro hm
        have hprev := ih (by omega)
        set k := 20 - (m' + 1)
        have hk7 : 7 ≤ k := by omega
        have hk20 : k < 20 := by omega
        have hmod0 : (topNat / 2 ^ (32 * k)) % 2 ^ 32 = 0 := hall ⟨k, hk20⟩ hk7
        have hdiv0 : (topNat / 2 ^ (32 * k)) / 2 ^ 32 = 0 := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * k + 32 = 32 * (20 - m') by omega]; exact hprev
        have hd := Nat.div_add_mod (topNat / 2 ^ (32 * k)) (2 ^ 32)
        rw [hdiv0, hmod0] at hd; omega
    have h7 := hge 13 le_rfl
    have hlt : topNat < 2 ^ 224 := by
      by_contra h
      have hge1 : 1 ≤ topNat / 2 ^ 224 := Nat.div_pos (by omega) (by positivity)
      simp only [show 32 * (20 - 13) = 224 by decide] at h7; omega
    exact hlt
  · intro hlt k hk
    have hpow : 2 ^ 224 ≤ 2 ^ (32 * k.val) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)]; simp

private theorem topNat_lt_pow256_iff_limbs_zero (topNat : Nat) (htop : topNat < 2 ^ 640) :
    (∀ k : Fin 20, 8 ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ topNat < 2 ^ 256 := by
  constructor
  · intro hall
    have hge : ∀ m, m ≤ 12 → topNat / 2 ^ (32 * (20 - m)) = 0 := by
      intro m; induction m with
      | zero => intro _; exact Nat.div_eq_of_lt htop
      | succ m' ih =>
        intro hm
        have hprev := ih (by omega)
        set k := 20 - (m' + 1)
        have hk8 : 8 ≤ k := by omega
        have hk20 : k < 20 := by omega
        have hmod0 : (topNat / 2 ^ (32 * k)) % 2 ^ 32 = 0 := hall ⟨k, hk20⟩ hk8
        have hdiv0 : (topNat / 2 ^ (32 * k)) / 2 ^ 32 = 0 := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * k + 32 = 32 * (20 - m') by omega]; exact hprev
        have hd := Nat.div_add_mod (topNat / 2 ^ (32 * k)) (2 ^ 32)
        rw [hdiv0, hmod0] at hd; omega
    have h8 := hge 12 le_rfl
    have hlt : topNat < 2 ^ 256 := by
      by_contra h
      have hge1 : 1 ≤ topNat / 2 ^ 256 := Nat.div_pos (by omega) (by positivity)
      simp only [show 32 * (20 - 12) = 256 by decide] at h8; omega
    exact hlt
  · intro hlt k hk
    have hpow : 2 ^ 256 ≤ 2 ^ (32 * k.val) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)]; simp

/-- The 2,852-byte canonical tail (225-bit top field): `topNat < 2^225` iff `limb 7 >>> 1 = 0` and limbs 8..19
    are zero (what `us_chk_top` ORs together after the chk init). -/
private theorem topNat_lt_pow225_iff (topNat : Nat) (htop : topNat < 2 ^ 640) :
    (BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) >>> 1 = 0#64 ∧
      ∀ k : Fin 20, 8 ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ topNat < 2 ^ 225 := by
  rw [topNat_lt_pow256_iff_limbs_zero topNat htop]
  have hshr : ∀ x : Nat, x < 2 ^ 32 → (BitVec.ofNat 64 x >>> 1 = 0#64 ↔ x < 2 ^ 1) := by
    intro x hx
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hx (by decide)),
        Nat.shiftRight_eq_div_pow] at h'
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h'
      by_contra hc
      have : 1 ≤ x / 2 ^ 1 := Nat.div_pos (by omega) (by positivity)
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hx (by decide)),
        Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
  constructor
  · rintro ⟨h7, h256⟩
    have hdiv : topNat / 2 ^ 224 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h256)
    have h7' := (hshr _ (Nat.mod_lt _ (by decide))).mp h7
    rw [show 32 * 7 = 224 from rfl, Nat.mod_eq_of_lt hdiv] at h7'
    have h225 := (Nat.div_lt_iff_lt_mul (by positivity)).mp h7'
    rwa [← pow_add] at h225
  · intro h225
    refine ⟨?_, lt_trans h225 (by decide)⟩
    apply (hshr _ (Nat.mod_lt _ (by decide))).mpr
    have hdiv : topNat / 2 ^ 224 < 2 ^ 1 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← pow_add]; exact h225)
    rw [show 32 * 7 = 224 from rfl, Nat.mod_eq_of_lt (lt_trans hdiv (by decide))]; exact hdiv

private theorem tailNat_lt_limit_iff (tailNat : Nat) :
    tailNat / 5 ^ N_QUINTS < 2 ^ 225 ↔ tailNat < TAIL_LIMIT := by
  have hlim : TAIL_LIMIT = 2 ^ 225 * 5 ^ N_QUINTS := by unfold TAIL_LIMIT; rw [mul_comm]
  rw [hlim, Nat.div_lt_iff_lt_mul (by positivity)]

/-- Phase 1 of `unpack_sig` (`[0..61]`): loads `tail640`, extracts all 177 node quints into
    `ADDR_NARR[0..176].q` and `ctr2Hi` into `x20`, checks `validTail`. -/
theorem us_phase1_tail (s : MachineState) (hpc : s.pc = VF_US_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) :
    let tailNat := (raw.extractLsb' 22176 640).toNat
    ∃ st cyc t,
      st ≤ 4700 ∧ cyc ≤ 7500 ∧
      Steps verifyImage s st cyc t ∧
      t.getReg .x2 = US_SP_FRAME ∧
      t.getMem US_SP_FRAME = s.getReg .x1 ∧
      t.getMem (US_SP_FRAME + 8#64) = s.getReg .x8 ∧
      t.getMem (US_SP_FRAME + 16#64) = s.getReg .x9 ∧
      t.getMem (US_SP_FRAME + 24#64) = s.getReg .x18 ∧
      t.getMem (US_SP_FRAME + 32#64) = s.getReg .x19 ∧
      t.getMem (US_SP_FRAME + 40#64) = s.getReg .x20 ∧
      t.getMem (US_SP_FRAME + 48#64) = s.getReg .x21 ∧
      t.pc = (if tailNat < TAIL_LIMIT then VF_US_BASE + BitVec.ofNat 64 (4 * 62)
              else VF_US_BASE + BitVec.ofNat 64 (4 * 227)) ∧
      (tailNat < TAIL_LIMIT →
        TailLimbsHold t (tailNat / 5 ^ N_QUINTS) ∧
        t.getReg .x20 = BitVec.ofNat 64 ((tailNat % 5 ^ N_QUINTS / 5 ^ N_NODES) % 5) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            BitVec.ofNat 64 (((tailNat % 5 ^ N_QUINTS) / 5 ^ k.val) % 5))) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (US_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  set tailNat := (raw.extractLsb' 22176 640).toNat
  have htail_lt : tailNat < 2 ^ 640 := (raw.extractLsb' 22176 640).isLt
  -- Prologue `[0..13]`
  have hsubPro := CodeAt.sub codeAt_VF_unpack_sig 0 14 (by decide)
  have hoblPro : usSymPro.res.obligs s := by
    simp only [Result.obligs, usSymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    decide
  have hstPro := symRun_reloc usSymPro usIndepPro (by simpa [usBlkPro] using hsubPro) s hpc hoblPro
  set s1 := usSymPro.res.st.toState s (usSymPro.res.pc.eval s + (VF_US_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymPro.res, E.eval]; decide
  have hregPro : RegsPreserved [.x2, .x8, .x9, .x18, .x19] s s1 := SymState.regsPreserved (by decide) s _
  have hmemPro : MemEqOutside [(US_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [usSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq
       subst heq; revert h0; decide)
  have hs1_2 : s1.getReg .x2 = US_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have hs1_sp :
      s1.getMem US_SP_FRAME = s.getReg .x1 ∧
      s1.getMem (US_SP_FRAME + 8#64) = s.getReg .x8 ∧
      s1.getMem (US_SP_FRAME + 16#64) = s.getReg .x9 ∧
      s1.getMem (US_SP_FRAME + 24#64) = s.getReg .x18 ∧
      s1.getMem (US_SP_FRAME + 32#64) = s.getReg .x19 ∧
      s1.getMem (US_SP_FRAME + 40#64) = s.getReg .x20 ∧
      s1.getMem (US_SP_FRAME + 48#64) = s.getReg .x21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hs1, SymState.toState_getMem]; simp [usSymPro.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, US_SP_FRAME, DATA_BASE])
  have hraw1 : readBuffer s1 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hb : s1.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmemPro.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          simp only [US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
    rw [hb]
  -- `us_tail_load` `[14..21]`
  obtain ⟨s2, hstTL, hs2_pc, hs2_tl, hregTL, hmemTL⟩ :=
    us_tail_load_loop raw 20 0 (by decide) (by decide) s1 hs1_pc hraw1
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
  -- `[22..24]` init + `us_q13_grp` `[25..38]`
  have hstQI := symRun_reloc usSymQInit usIndepQInit (usSub 22 3 usBlkQInit rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, usSymQInit.res, Oblig.all])
  set s3 := usSymQInit.res.st.toState s2 (usSymQInit.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
    rw [hs3, SymState.toState_pc]; simp only [usSymQInit.res, E.eval]; decide
  have hregQI : RegsPreserved [.x8, .x9, .x18] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemQI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilQInit s2 _
  obtain ⟨s4, hstQ13, hs4_pc, hs4_18, hs4_tl, hs4_q, hregQ13, hmemQ13⟩ :=
    us_q13_grp_loop tailNat htail_lt 13 0 (by decide) (by decide) s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval, ADDR_NARR])
      (fun k => by rw [hmemQI, show tailNat / 5 ^ (13 * 0) = tailNat by simp]; exact hs2_tl k (Nat.zero_le _))
  -- `[39..40]` + `divmod(POW5_10)` `[41]` + `[42..44]` + `us_q10_inner` `[45..50]`
  have hstQ10P := symRun_reloc usSymQ10Pre usIndepQ10Pre (usSub 39 2 usBlkQ10Pre rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, usSymQ10Pre.res, Oblig.all])
  set s4a := usSymQ10Pre.res.st.toState s4 (usSymQ10Pre.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs4a
  have hs4a_pc : s4a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 41) := by
    rw [hs4a, SymState.toState_pc]; simp only [usSymQ10Pre.res, E.eval]; decide
  have hregQ10P : RegsPreserved [.x10] s4 s4a := SymState.regsPreserved (by decide) s4 _
  have hmemQ10P : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilQ10Pre s4 _
  have hfJal10 : fetch verifyImage s4a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 356)))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 41 0xe9dff0ef#32 rfl s4a hs4a_pc]; rfl
  have hstJal10 := Steps.of_jal_ra hfJal10
  set s4b := (s4a.setReg .x1 (s4a.pc + 4#64)).setPC (s4a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 356))) with hs4b
  have hs4b_pc : s4b.pc = 0x15ec#64 := by change s4a.pc + _ = _; rw [hs4a_pc]; decide
  have hs4b_ra : s4b.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs4b, jal_getReg_x1, hs4a_pc]; decide
  obtain ⟨s5, hstDM10, hs5_pc, hs5_10, hs5_tl, hregDM10, hmemDM10⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s4b hs4b_pc (tailNat / 5 ^ 169) (5 ^ 9)
      (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt) (by decide) (by decide)
      (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]
          simp only [usSymQ10Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (fun k => by rw [hs4b, jal_getMem, hmemQ10P]; exact hs4_tl k)
  rw [hs4b_ra] at hs5_pc
  have hs5_pc' : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs5_pc]; decide
  have hstQ10M := symRun_reloc usSymQ10Mid usIndepQ10Mid (usSub 42 3 usBlkQ10Mid rfl (by decide)) s5 hs5_pc'
    (by simp [Result.obligs, usSymQ10Mid.res, Oblig.all])
  set s5a := usSymQ10Mid.res.st.toState s5 (usSymQ10Mid.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs5a
  have hs5a_pc : s5a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 45) := by
    rw [hs5a, SymState.toState_pc]; simp only [usSymQ10Mid.res, E.eval]; decide
  have hregQ10M : RegsPreserved [.x5, .x6, .x7] s5 s5a := SymState.regsPreserved (by decide) s5 _
  have hmemQ10M : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilQ10Mid s5 _
  set q10Val := (tailNat / 5 ^ 169) % 5 ^ 9
  have hq10_lt : q10Val < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s6, hstQ10, hs6_pc, hs6_10, _, hs6_q, hregQ10, hmemQ10⟩ :=
    us_q_inner_loop 45 usQ10InnerCodeEq (by decide) 169 8 (by decide) (by decide)
      8 0 q10Val (by decide) (by decide) hq10_lt s5a hs5a_pc
      (by rw [hregQ10M .x10 (by decide), hs5_10])
      (by rw [hregQ10M .x18 (by decide), hregDM10 .x18 (by decide), hs4b, jal_getReg_ne _ _ _ (by decide),
            hregQ10P .x18 (by decide), hs4_18])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ10Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ10Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ10Mid.res, RegFile.get, E.eval])
  -- `[51..56]` (`s4 = ctr2Hi` + chk init) + `us_chk_top` `[57..60]` + `[61]` branch
  have hstCI := symRun_reloc usSymChkInit usIndepChkInit (usSub 51 6 usBlkChkInit rfl (by decide)) s6 hs6_pc
    (by simp only [Result.obligs, usSymChkInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
  set s7 := usSymChkInit.res.st.toState s6 (usSymChkInit.res.pc.eval s6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 57) := by
    rw [hs7, SymState.toState_pc]; simp only [usSymChkInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x5, .x6, .x7, .x20] s6 s7 := SymState.regsPreserved (by decide) s6 _
  have hmemCI : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil usMemNilChkInit s6 _
  have hdiv179 : tailNat / 5 ^ 169 / 5 ^ 9 = tailNat / 5 ^ N_QUINTS := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hs7_tl : TailLimbsHold s7 (tailNat / 5 ^ N_QUINTS) := fun k => by
    rw [hmemCI, hmemQ10 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left
      have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmemQ10M, ← hdiv179]
    exact hs5_tl k
  have htl7 : s6.getMem 0x1938#64 =
      BitVec.ofNat 64 (((tailNat / 5 ^ N_QUINTS) / 2 ^ (32 * 7)) % 2 ^ 32) := by
    have h := hs7_tl ⟨7, by decide⟩
    rw [hmemCI] at h; exact h
  obtain ⟨s8, hstChk, hs8_pc, hs8_7, hregChk, hmemChk⟩ :=
    us_chk_top_loop (tailNat / 5 ^ N_QUINTS) 12 8 (by decide) (by decide)
      (BitVec.ofNat 64 (((tailNat / 5 ^ N_QUINTS) / 2 ^ (32 * 7)) % 2 ^ 32) >>> 1) s7 hs7_pc
      (by rw [hs7, SymState.toState_getReg]; simp [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      (by rw [hs7, SymState.toState_getReg]; simp [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      (by rw [hs7, SymState.toState_getReg]
          simp only [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval]
          rw [show (0x1938#64 : Word) = 0x1938#64 from rfl] at htl7
          simp only [htl7]; rfl)
      hs7_tl
  have hstBr := symRun_reloc usSymChkBr usIndepChkBr (usSub 61 1 usBlkChkBr rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, usSymChkBr.res, Oblig.all])
  set s9 := usSymChkBr.res.st.toState s8 (usSymChkBr.res.pc.eval s8 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with hs9
  have hregBr : RegsPreserved [] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemBr : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil usMemNilChkBr s8 _
  have hvalid_iff : s8.getReg .x7 = 0#64 ↔ tailNat < TAIL_LIMIT := by
    rw [hs8_7, topNat_lt_pow225_iff _ (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt), tailNat_lt_limit_iff]
  have hs9_pc : s9.pc = if tailNat < TAIL_LIMIT then VF_US_BASE + BitVec.ofNat 64 (4 * 62)
                        else VF_US_BASE + BitVec.ofNat 64 (4 * 227) := by
    rw [hs9, SymState.toState_pc]; simp only [usSymChkBr.res, E.eval, CmpOp.eval]
    by_cases hval : tailNat < TAIL_LIMIT
    · have h0 : s8.getReg .x7 = 0#64 := hvalid_iff.mpr hval
      simp only [hval, ↓reduceIte, h0, bne_self_eq_false, Bool.false_eq_true]; decide
    · have hne : s8.getReg .x7 ≠ 0#64 := fun h => hval (hvalid_iff.mp h)
      have hbne : (s8.getReg .x7 != 0#64) = true := bne_iff_ne.mpr hne
      simp only [hval, ↓reduceIte, hbne]; decide
  have hmem19 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160),
                              (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES)] s1 s9 := by
    intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    rw [hmemBr, hmemChk, hmemCI,
      hmemQ10 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        exact h1.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
          (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQ10M, hmemDM10 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs4b, jal_getMem, hmemQ10P,
      hmemQ13 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · exact h0
        · exact h1.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQI, hmemTL a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using h0)]
  have hmem19_sp : ∀ off : Nat, off ≤ 48 → s9.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) :=
    fun off hoff => hmem19 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; simp only [US_SP_FRAME, ADDR_TAIL, ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hreg19 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30] s1 s9 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregBr r (by simp),
      hregChk r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ10 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ10M r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregDM10 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs4b, jal_getReg_ne _ _ _ hr1,
      hregQ10P r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ13 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmod179_digit : ∀ k : Nat, k < 178 →
      (tailNat / 5 ^ k) % 5 = ((tailNat % 5 ^ N_QUINTS) / 5 ^ k) % 5 := fun k hk => by
    have hpow : 5 ^ N_QUINTS = 5 ^ k * (5 * 5 ^ (178 - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; unfold N_QUINTS; omega
    have hd := Nat.div_add_mod tailNat (5 ^ N_QUINTS)
    have hX : tailNat = 5 ^ k * (5 * (5 ^ (178 - k - 1) * (tailNat / 5 ^ N_QUINTS))) + tailNat % 5 ^ N_QUINTS := by
      have h1' : 5 ^ N_QUINTS * (tailNat / 5 ^ N_QUINTS) = 5 ^ k * (5 * (5 ^ (178 - k - 1) * (tailNat / 5 ^ N_QUINTS))) := by
        rw [hpow]; ring
      omega
    conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 5 ^ k), Nat.mul_add_mod_self_left]
  refine ⟨_, _, s9,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ10Pre.res, usSymQ10Mid.res, usSymChkInit.res, usSymChkBr.res]; omega,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ10Pre.res, usSymQ10Mid.res, usSymChkInit.res, usSymChkBr.res]; omega,
    (((((((((((hstPro.trans hstTL).trans hstQI).trans hstQ13).trans hstQ10P).trans hstJal10).trans hstDM10).trans hstQ10M).trans hstQ10).trans hstCI).trans hstChk).trans hstBr),
    by rw [hreg19 .x2 (by decide), hs1_2],
    by have := hmem19_sp 0 (by decide); simp only [BitVec.add_zero] at this; rw [this, hs1_sp.1],
    by rw [hmem19_sp 8 (by decide), hs1_sp.2.1],
    by rw [hmem19_sp 16 (by decide), hs1_sp.2.2.1],
    by rw [hmem19_sp 24 (by decide), hs1_sp.2.2.2.1],
    by rw [hmem19_sp 32 (by decide), hs1_sp.2.2.2.2.1],
    by rw [hmem19_sp 40 (by decide), hs1_sp.2.2.2.2.2.1],
    by rw [hmem19_sp 48 (by decide), hs1_sp.2.2.2.2.2.2],
    hs9_pc, ?_, ?_, ?_⟩
  · intro _
    refine ⟨fun k => by rw [hmemBr, hmemChk]; exact hs7_tl k, ?_, ?_⟩
    · rw [hregBr .x20 (by decide), hregChk .x20 (by decide), hs7, SymState.toState_getReg]
      simp only [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, hs6_10,
        hregQ10 .x7 (by decide), hs5a, SymState.toState_getReg, usSymQ10Mid.res]
      rw [rv64_remu_ofNat _ 5 (lt_of_le_of_lt (Nat.div_le_self _ _) hq10_lt) (by decide) (by decide)]
      congr 1; rw [← hmod179_digit 177 (by decide)]
      set X := tailNat / 5 ^ 169
      have hpow : 5 ^ 9 = 5 ^ 8 * 5 := by decide
      have hd := Nat.div_add_mod X (5 ^ 9)
      have hX : X = 5 ^ 8 * (5 * (X / 5 ^ 9)) + X % 5 ^ 9 := by
        have h1' : 5 ^ 9 * (X / 5 ^ 9) = 5 ^ 8 * (5 * (X / 5 ^ 9)) := by rw [hpow]; ring
        omega
      have h1 : (X / 5 ^ 8) % 5 = (X % 5 ^ 9 / 5 ^ 8) % 5 := by
        conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 5 ^ 8), Nat.mul_add_mod_self_left]
      rw [← h1, Nat.div_div_eq_div_mul, ← pow_add]
    · intro k
      rw [hmemBr, hmemChk, hmemCI]
      by_cases h169 : k.val < 169
      · rw [hmemQ10 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemQ10M, hmemDM10 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add]; omega),
          hs4b, jal_getMem, hmemQ10P, hs4_q k.val (Nat.zero_le _) h169, hmod179_digit k.val (by omega)]
      · have h1 := hs6_q (k.val - 169) (by have := k.isLt; unfold N_NODES at this; omega)
        simp only [Nat.add_zero, show 169 + (k.val - 169) = k.val by omega] at h1
        rw [h1]; congr 1; rw [← hmod179_digit k.val (by have := k.isLt; unfold N_NODES at this; omega)]
        set X := tailNat / 5 ^ 169
        set j := k.val - 169
        have hj : j < 8 := by have := k.isLt; unfold N_NODES at this; omega
        have hpow : 5 ^ 9 = 5 ^ j * (5 * 5 ^ (9 - j - 1)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
        have hd := Nat.div_add_mod X (5 ^ 9)
        have hX : X = 5 ^ j * (5 * (5 ^ (9 - j - 1) * (X / 5 ^ 9))) + X % 5 ^ 9 := by
          have h1' : 5 ^ 9 * (X / 5 ^ 9) = 5 ^ j * (5 * (5 ^ (9 - j - 1) * (X / 5 ^ 9))) := by rw [hpow]; ring
          omega
        have h2 : (X / 5 ^ j) % 5 = (X % 5 ^ 9 / 5 ^ j) % 5 := by
          conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 5 ^ j), Nat.mul_add_mod_self_left]
        rw [← h2, Nat.div_div_eq_div_mul, ← pow_add, show 169 + j = k.val by omega]
  · intro r hr
    rw [hreg19 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregPro r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 160) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    have h2 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [hmem19 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> omega),
      hmemPro a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]

/-! ### Phase 2 Loop Helpers (`us_mid_zero`, `us_mid_copy`) and `us_phase2_top_mid` -/

private theorem us_mid_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 24) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 116) →
      s.getReg .x5 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_MIDBUF + 192#64 →
      ∃ t,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 119) ∧
        (∀ k, i ≤ k → k < 24 → t.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6
    have hi_lt : i < 24 := by omega
    have hobl : usSymMZLoop.res.obligs s := by
      simp only [Result.obligs, usSymMZLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc usSymMZLoop usIndepMZLoop (usSub 116 3 usBlkMZLoop rfl (by decide)) s hpc hobl
    set s1 := usSymMZLoop.res.st.toState s (usSymMZLoop.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 116)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1)) (by simp)
      simp only [usSymMZLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_i : s1.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i)) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp [usSymMZLoop.res, memEval, Addr.eval, E.eval, h5]
    have hptr : ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_MIDBUF + BitVec.ofNat 64 ·) (by omega)
    have hcmp : (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_MIDBUF + 192#64) = decide (i + 1 < 24) := by
      rw [hptr, bv_ult_eq]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 24 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 119) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 24) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [usSymMZLoop.res]) (by simp [usSymMZLoop.res]), hs1_pc, ?_, hreg,
        by simpa [show 8 * (i + 1) = 192 by omega] using hmem⟩
      · intro k hk1 hk2
        have hkeq : k = i := by omega
        rw [hkeq]; exact hs1_i
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 116) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 24 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [usSymMZLoop.res, RegFile.get, E.eval, BinOp.eval, h5, hptr])
          (by rw [hreg .x6 (by decide), h6])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [usSymMZLoop.res]; omega) (by simp [usSymMZLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : i + 1 ≤ k
        · exact htz k hgt hk2
        · have hkeq : k = i := by omega
          rw [hkeq, hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hs1_i
      · refine (hmem.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192) (by simp); omega

private theorem us_mid_copy_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 169) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 125) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x5 = BitVec.ofNat 64 (80 + 2603) →
      s.getReg .x6 = ADDR_MIDBUF →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = 169#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (6 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 131) ∧
        (∀ j, i ≤ j → j < 169 → t.getByte (ADDR_MIDBUF + BitVec.ofNat 64 j) = raw.extractLsb' (20824 + 8 * j) 8) ∧
        (∀ a : Word, (a.toNat < ADDR_MIDBUF.toNat + i ∨ ADDR_MIDBUF.toNat + 169 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h5 h6 h7 h28
    have hi_lt : i < 169 := by omega
    have hst1 := symRun_reloc usSymMCAddr1 usIndepMCAddr1 (usSub 125 1 usBlkMCAddr1 rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymMCAddr1.res, Oblig.all])
    set s1 := usSymMCAddr1.res.st.toState s (usSymMCAddr1.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 125)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 126) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMCAddr1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMCAddr1 s _
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (80 + (2603 + i)) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymMCAddr1.res, RegFile.get, E.eval, BinOp.eval, h5, h7, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    -- [126]: `lbu x30, 0(x29)`
    have hfL : fetch verifyImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 126 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hstL := Steps.of_lbu hfL (by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega))
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 127) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    -- [127]: `add x29, x6, x7`
    have hst2 := symRun_reloc usSymMCAddr2 usIndepMCAddr2 (usSub 127 1 usBlkMCAddr2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, usSymMCAddr2.res, Oblig.all])
    set s3 := usSymMCAddr2.res.st.toState s2 (usSymMCAddr2.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 127)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 128) := by
      rw [hs3, SymState.toState_pc]; simp only [usSymMCAddr2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilMCAddr2 s2 _
    have hs3_29 : s3.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs3, SymState.toState_getReg]; simp only [usSymMCAddr2.res, RegFile.get, E.eval, BinOp.eval,
        hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x30 .x6 _ (by decide),
        MachineState.getReg_setReg_ne s1 .x30 .x7 _ (by decide), hreg1 .x6 (by decide), hreg1 .x7 (by decide), h6, h7]
    have hs3_30 : s3.getReg .x30 = (raw.extractLsb' (20824 + 8 * i) 8).zeroExtend 64 := by
      rw [hreg2 .x30 (by decide), hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide)]
      have hb : s1.getByte (s1.getReg .x29 + signExtend12 0#12) = raw.extractLsb' (20824 + 8 * i) 8 := by
        have h1 : s1.getByte (BitVec.ofNat 64 (80 + (2603 + i))) = s.getByte (BitVec.ofNat 64 (80 + (2603 + i))) := by
          unfold MachineState.getByte; rw [hmem1]
        rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, h1, ← hraw,
          ← readBuffer_extractByte s 80 SIG_BYTES (2603 + i) (by unfold SIG_BYTES; omega)]
        congr 1; omega
      rw [hb]
    -- [128]: `sb x30, 0(x29)`
    have hfS : fetch verifyImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 128 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hstS := Steps.of_sb hfS (by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by simp [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add]; omega) (by omega))
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) (BitVec.truncate 8 (s3.getReg .x30))).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 129) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    -- [129..130]: `addi x7, x7, 1; bltu x7, x28, -20`
    have hstP := symRun_reloc usSymMCPost usIndepMCPost (usSub 129 2 usBlkMCPost rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, usSymMCPost.res, Oblig.all])
    set s5 := usSymMCPost.res.st.toState s4 (usSymMCPost.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 129)) - 0x1000#64)) with hs5
    have hregP : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmemP : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilMCPost s4 _
    have hreg05 : RegsPreserved [.x7, .x29, .x30] s s5 := fun r hr => by
      have hr30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, MachineState.getReg_setPC,
        getReg_setByte, hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr30.symm, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x7 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs4_28 : s4.getReg .x28 = 169#64 := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x28 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x28 (by decide), h28]
    have hs5_bi : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = raw.extractLsb' (20824 + 8 * i) 8 := by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte _ = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_eq, hs3_30]
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, show b < 64 by omega]
    have hs5_bne : ∀ a, a ≠ ADDR_MIDBUF + BitVec.ofNat 64 i → s5.getByte a = s.getByte a := fun a hne => by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte a = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_ne _ _ _ _ hne]
      unfold MachineState.getByte; rw [hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hmem05 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s s5 := fun a ha => by
      have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
      rw [hmemP, hs4, MachineState.getMem_setPC]
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getMem_setByte_ne _ _ _ _
        (fun heq => by have := congrArg BitVec.toNat heq; rw [alignToDword_toNat] at this; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
        hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 169#64 = decide (i + 1 < 169) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst05 : Steps verifyImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hstP)
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 131) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 169) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro j hj1 hj2
        have hjeq : j = i := by omega
        rw [hjeq]; exact hs5_bi
      · intro a ha; apply hs5_bne; intro heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at ha this; omega
    | succ m' =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 125) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 169 by omega, decide_true, ↓reduceIte]
        decide
      have hraw5 : readBuffer s5 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s5.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
          hs5_bne _ (fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] at hk' this; omega)
        rw [hb]
      obtain ⟨t, hstT, htpc, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s5 hs5_pc hraw5
          (by rw [hreg05 .x5 (by decide), h5]) (by rw [hreg05 .x6 (by decide), h6])
          (by rw [hs5, SymState.toState_getReg]; simp only [usSymMCPost.res, RegFile.get, E.eval, BinOp.eval, hs4_7, bv_ofNat_add])
          (by rw [hreg05 .x28 (by decide), h28])
      refine ⟨t, Steps.of_eq (hst05.trans hstT) (by omega) (by omega), htpc, ?_, ?_,
        hreg05.trans hregT (fun _ h => h) (fun _ h => h), hmem05.trans hmemT⟩
      · intro j hj1 hj2
        by_cases hgt : i + 1 ≤ j
        · exact htb j hgt hj2
        · have hjeq : j = i := by omega
          rw [hjeq, htbout _ (by left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]; exact hs5_bi
      · intro a ha
        rw [htbout a (by omega)]
        exact hs5_bne a (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at ha this; omega)

private theorem bv_word_of_limbs (topNat : Nat) (htop : topNat < 2 ^ 225) (w : Nat) (_hw : w < 4) :
    let lo := (topNat / 2 ^ (32 * (2 * w))) % 2 ^ 32
    let hi := (topNat / 2 ^ (32 * (2 * w + 1))) % 2 ^ 32
    (BitVec.ofNat 64 lo ||| (BitVec.ofNat 64 hi <<< 32)) =
      (BitVec.ofNat TOP_BITS topNat).extractLsb' (64 * w) 64 := by
  intro lo hi
  have hlo : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : hi < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hprod : hi * 2 ^ 32 < 2 ^ 64 := by
    have : hi * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
    exact lt_of_lt_of_le this (by decide)
  rw [bv_or_shift_eq_add hlo (by decide) hprod]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by clear htop; omega), BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt htop, Nat.shiftRight_eq_div_pow]
  set X := topNat / 2 ^ (64 * w)
  have hlo' : lo = X % 2 ^ 32 := by
    dsimp only [lo, X]; rw [show 32 * (2 * w) = 64 * w by ring]
  have hhi' : hi = (X / 2 ^ 32) % 2 ^ 32 := by
    dsimp only [hi, X]; rw [show 32 * (2 * w + 1) = 64 * w + 32 by ring, pow_add, ← Nat.div_div_eq_div_mul]
  rw [hlo', hhi']
  have hd := Nat.div_add_mod (X % 2 ^ 64) (2 ^ 32)
  have hm1 : (X % 2 ^ 64) % 2 ^ 32 = X % 2 ^ 32 := Nat.mod_mod_of_dvd X (by decide)
  have hd1 : (X % 2 ^ 64) / 2 ^ 32 = (X / 2 ^ 32) % 2 ^ 32 := by
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hX := Nat.div_add_mod X (2 ^ 64)
    have hX' : X = 2 ^ 32 * (2 ^ 32 * (X / 2 ^ 64)) + X % 2 ^ 64 := by
      have h1' : 2 ^ 64 * (X / 2 ^ 64) = 2 ^ 32 * (2 ^ 32 * (X / 2 ^ 64)) := by rw [h64]; ring
      clear htop; omega
    have hlt : X % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := by
      apply Nat.div_lt_of_lt_mul; rw [← h64]; exact Nat.mod_lt _ (by decide)
    conv_rhs => rw [hX', Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hm1, hd1] at hd; rw [mul_comm _ (2 ^ 32), add_comm]; exact hd

private theorem bv_top_extract_split (top : BitVec TOP_BITS) (a b : Nat) (hb : b ≤ 64) (_hab : 64 * a + b + 64 ≤ TOP_BITS + 64) :
    ((top.extractLsb' (64 * a) 64 >>> b) ||| (top.extractLsb' (64 * (a + 1)) 64 <<< (64 - b))) =
      top.extractLsb' (64 * a + b) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hlt : b + i < 64
  · have hge : i < 64 - b := by omega
    simp [hlt, hge, show 64 * a + (b + i) = 64 * a + b + i by omega]
  · have hge : ¬ (i < 64 - b) := by omega
    have hsub : i - (64 - b) < 64 := by omega
    simp [hlt, hge, hsub, show 64 * (a + 1) + (i - (64 - b)) = 64 * a + b + i by omega]

/-- Phase 2 of `unpack_sig` (`[62..136]`): unpacks `ADDR_SALT`, `ADDR_CTRS`, zeroes+fills
    `ADDR_MIDBUF` (`MidBufHolds (allMid.zeroExtend 1536)`), initializes chain loop. -/
theorem us_phase2_top_mid (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 62))
    (raw : Bytes SIG_BYTES) (hraw : readBuffer s 80 SIG_BYTES = raw)
    (hvalid : (raw.extractLsb' 22176 640).toNat < TAIL_LIMIT)
    (htl : TailLimbsHold s ((raw.extractLsb' 22176 640).toNat / 5 ^ N_QUINTS))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (((raw.extractLsb' 22176 640).toNat % 5 ^ N_QUINTS / 5 ^ N_NODES) % 5)) :
    let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS ((raw.extractLsb' 22176 640).toNat / 5 ^ N_QUINTS)
    let allMid : BitVec 1360 := topBits.extractLsb' 0 8 ++ raw.extractLsb' 20824 1352
    ∃ st cyc t,
      st ≤ 1300 ∧ cyc ≤ 1300 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 137) ∧
      t.getMem ADDR_SALT = saltLo (decodeSig raw).salt ∧
      t.getMem (ADDR_SALT + 8#64) = saltHi (decodeSig raw).salt ∧
      t.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 (decodeSig raw).salt) ∧
      (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = ((decodeSig raw).ht l).ctr.zeroExtend 64) ∧
      MidBufHolds t (allMid.zeroExtend 1536) ∧
      t.getReg .x8 = 80#64 ∧
      t.getReg .x9 = ADDR_NARR ∧
      t.getReg .x18 = 0#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 N_CHAIN ∧
      t.getReg .x20 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_CTRS.toNat + 32),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s t := by
  set tailNat := (raw.extractLsb' 22176 640).toNat
  set topNat := tailNat / 5 ^ N_QUINTS
  set topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  set allMid : BitVec 1360 := topBits.extractLsb' 0 8 ++ raw.extractLsb' 20824 1352
  have htop_lt : topNat < 2 ^ 225 := (tailNat_lt_limit_iff tailNat).mpr hvalid
  -- 1. Load T0..T3 (`[62..76]`)
  have hstTL := symRun_reloc usSymTopLoad usIndepTopLoad (usSub 62 15 usBlkTopLoad rfl (by decide)) s hpc
    (by simp [Result.obligs, usSymTopLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s1 := usSymTopLoad.res.st.toState s (usSymTopLoad.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 62)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 77) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymTopLoad.res, E.eval]; decide
  have hregTL : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved (by decide) s _
  have hmemTL : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilTopLoad s _
  have htl0 : s.getMem 0x1900#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 0)) % 2 ^ 32) := htl ⟨0, by decide⟩
  have htl1 : s.getMem 0x1908#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 1)) % 2 ^ 32) := htl ⟨1, by decide⟩
  have htl2 : s.getMem 0x1910#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 2)) % 2 ^ 32) := htl ⟨2, by decide⟩
  have htl3 : s.getMem 0x1918#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 3)) % 2 ^ 32) := htl ⟨3, by decide⟩
  have htl4 : s.getMem 0x1920#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 4)) % 2 ^ 32) := htl ⟨4, by decide⟩
  have htl5 : s.getMem 0x1928#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 5)) % 2 ^ 32) := htl ⟨5, by decide⟩
  have htl6 : s.getMem 0x1930#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 6)) % 2 ^ 32) := htl ⟨6, by decide⟩
  have hs1_T0 : s1.getReg .x6 = topBits.extractLsb' 0 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, htl0, htl1]
    exact bv_word_of_limbs topNat htop_lt 0 (by decide)
  have hs1_T1 : s1.getReg .x7 = topBits.extractLsb' 64 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, htl2, htl3]
    exact bv_word_of_limbs topNat htop_lt 1 (by decide)
  have hs1_T2 : s1.getReg .x28 = topBits.extractLsb' 128 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, htl4, htl5]
    exact bv_word_of_limbs topNat htop_lt 2 (by decide)
  -- T3 is limb 6 alone (32 bits); top bit 224 sits in limb 7 and reaches ctr3 through `us_c3_shim`
  have hs1_T3 : s1.getReg .x29 = (topBits.extractLsb' 192 32).zeroExtend 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, Addr.eval, htl6]
    apply BitVec.eq_of_toNat_eq
    have hm : (topNat / 2 ^ 192) % 2 ^ 32 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop_lt, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hm]
  have htl7 : s.getMem 0x1938#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) := htl ⟨7, by decide⟩
  have hq224 : topNat / 2 ^ 224 < 2 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact htop_lt)
  have hl7eq : BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) = (topBits.extractLsb' 224 1).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [show 32 * 7 = 224 from rfl,
      Nat.mod_eq_of_lt (show topNat / 2 ^ 224 < 2 ^ 32 from lt_trans hq224 (by decide)),
      bv_ofNat_toNat_of_lt (show topNat / 2 ^ 224 < 2 ^ 64 from lt_trans hq224 (by decide)),
      BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htop_lt, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 from rfl,
      Nat.mod_eq_of_lt hq224, Nat.mod_eq_of_lt (show topNat / 2 ^ 224 < 2 ^ 64 from lt_trans hq224 (by decide))]
  -- 2. Store `ADDR_SALT[0..2]` + `s5 = remMid` (`[77..90]`)
  have hstSS := symRun_reloc usSymSaltSt usIndepSaltSt (usSub 77 14 usBlkSaltSt rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, usSymSaltSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s2 := usSymSaltSt.res.st.toState s1 (usSymSaltSt.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 77)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 91) := by
    rw [hs2, SymState.toState_pc]; simp only [usSymSaltSt.res, E.eval]; decide
  have hregSS : RegsPreserved [.x5, .x21, .x30, .x31] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemSS : MemEqOutside [(ADDR_SALT.toNat, ADDR_SALT.toNat + 24)] s1 s2 := by
    rw [hs2]; apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_SALT.toNat + 24) (by simp)
    simp only [usSymSaltSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval] at heq
       have := congrArg BitVec.toNat heq; simp only [ADDR_SALT, BitVec.toNat_ofNat] at h0 this; omega)
  have hs2_21 : s2.getReg .x21 = (topBits.extractLsb' 0 8).zeroExtend 64 := by
    rw [hs2, SymState.toState_getReg]; simp only [usSymSaltSt.res, RegFile.get, E.eval, BinOp.eval, hs1_T0]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hb, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h7 : b < 8
    · have ht : (255#64 : Word).getLsbD b = true := by interval_cases b <;> decide
      simp [h7, ht]
    · have hf : (255#64 : Word).getLsbD b = false := bv_mask_getLsbD_false 255 8 b (by decide) (by omega)
      simp [h7, hf]
  have hsalt_eq : (decodeSig raw).salt = topBits.extractLsb' 8 129 := rfl
  have hs2_salt0 : s2.getMem ADDR_SALT = saltLo (decodeSig raw).salt := by
    rw [hs2, SymState.toState_getMem]; simp only [usSymSaltSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_SALT, hs1_T0, hs1_T1, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (56#64 : Word).toNat % 64 = 56 from rfl,
      show (0x10a0#64 : Word) ≠ 0x10b0#64 by decide, show (0x10a0#64 : Word) ≠ 0x10a8#64 by decide, ↓reduceIte]
    rw [bv_top_extract_split topBits 0 8 (by decide) (by decide), hsalt_eq]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [saltLo, BitVec.getLsbD_extractLsb', hb, show b < 129 by omega]
  have hs2_salt1 : s2.getMem (ADDR_SALT + 8#64) = saltHi (decodeSig raw).salt := by
    rw [hs2, SymState.toState_getMem]; simp only [usSymSaltSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_SALT, hs1_T1, hs1_T2, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (56#64 : Word).toNat % 64 = 56 from rfl,
      show (0x10a0#64 + 8#64 : Word) ≠ 0x10b0#64 by decide,
      show (0x10a0#64 + 8#64 : Word) = 0x10a8#64 by decide, ↓reduceIte]
    rw [bv_top_extract_split topBits 1 8 (by decide) (by decide), hsalt_eq]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [saltHi, BitVec.getLsbD_extractLsb', hb, show 64 + b < 129 by omega, show 8 + (64 + b) = 64 * 1 + 8 + b by omega]
  have hs2_salt2 : s2.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 (decodeSig raw).salt) := by
    rw [hs2, SymState.toState_getMem]; simp only [usSymSaltSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_SALT, hs1_T2, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (0x10a0#64 + 16#64 : Word) = 0x10b0#64 by decide, ↓reduceIte, hsalt_eq]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and, saltTop1]
    cases b with
    | zero =>
      simp only [show 8 + 0 < 64 by decide, decide_true, Bool.true_and, show (1#64 : Word).getLsbD 0 = true from rfl,
        Bool.and_true]
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp only [show 0 < 1 by decide, decide_true, Bool.true_and, Nat.add_zero, BitVec.getLsbD_extractLsb',
        show 128 < 129 by decide, show 128 + (8 + 0) = 8 + 128 by decide, show Nat.testBit 1 0 = true from rfl,
        Bool.and_true]
    | succ b' =>
      have hpow : 2 ^ 1 ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le b'))
      have hf1 : Nat.testBit 1 (b' + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide) hpow)]; rfl
      have htop1_lt : ((topBits.extractLsb' 8 129).extractLsb' 128 1).toNat < 2 ^ 1 :=
        ((topBits.extractLsb' 8 129).extractLsb' 128 1).isLt
      have hf2 : Nat.testBit ((topBits.extractLsb' 8 129).extractLsb' 128 1).toNat (b' + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le htop1_lt hpow)]; rfl
      rw [hf1, Bool.and_false, hf2]
  -- 3. Store `ADDR_CTRS[0..2]` (`[91..109]`, ending `jal us_c3_shim`), `us_c3_shim` (`0x14f4`: ctr3's top bit
  --    from limb 7), store ctr3 (`[111]`)
  have hstCSa := symRun_reloc usSymCtrSt usIndepCtrSt (usSub 91 21 usBlkCtrSt rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, usSymCtrSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s3a := usSymCtrSt.res.st.toState s2 (usSymCtrSt.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 91)) - 0x1000#64)) with hs3a
  have hs3a_pc : s3a.pc = 0x14f4#64 := by
    rw [hs3a, SymState.toState_pc]; simp only [usSymCtrSt.res, E.eval]; decide
  have hregCSa : RegsPreserved [.x5, .x20, .x30, .x31] s2 s3a := SymState.regsPreserved (by decide) s2 _
  have hmemCSa : MemEqOutside [(ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32)] s2 s3a := by
    rw [hs3a]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32) (by simp)
    simp only [usSymCtrSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval] at heq
       have := congrArg BitVec.toNat heq; simp only [ADDR_CTRS, BitVec.toNat_ofNat] at h0 this; omega)
  have hstSh := symRun_reloc usSymC3Shim usIndepC3Shim codeAt_VF_us_c3_shim s3a hs3a_pc
    (by simp [Result.obligs, usSymC3Shim.res, Oblig.all])
  set s3b := usSymC3Shim.res.st.toState s3a (usSymC3Shim.res.pc.eval s3a + (0x14f4#64 - 0x1000#64)) with hs3b
  have hs3b_pc : s3b.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 111) := by
    rw [hs3b, SymState.toState_pc]; simp only [usSymC3Shim.res, E.eval]; decide
  have hregSh : RegsPreserved [.x30, .x31] s3a s3b := SymState.regsPreserved (by decide) s3a _
  have hmemSh : ∀ a, s3b.getMem a = s3a.getMem a := SymState.memEq_of_nil usMemNilC3Shim s3a _
  have hs3b_5 : s3b.getReg .x5 = ADDR_CTRS := by
    rw [hregSh .x5 (by decide), hs3a, SymState.toState_getReg]
    simp [usSymCtrSt.res, RegFile.get, E.eval, BinOp.eval, ADDR_CTRS]
  have hstCSb := symRun_reloc usSymCtrSt3 usIndepCtrSt3 (usSub 111 1 usBlkCtrSt3 rfl (by decide)) s3b hs3b_pc
    (by simp only [Result.obligs, usSymCtrSt3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3b_5] <;> decide)
  set s3 := usSymCtrSt3.res.st.toState s3b (usSymCtrSt3.res.pc.eval s3b + ((VF_US_BASE + BitVec.ofNat 64 (4 * 111)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 112) := by
    rw [hs3, SymState.toState_pc]; simp only [usSymCtrSt3.res, E.eval]; decide
  have hregCSb : RegsPreserved [] s3b s3 := SymState.regsPreserved (by decide) s3b _
  have hmemCSb : MemEqOutside [(ADDR_CTRS.toNat + 24, ADDR_CTRS.toNat + 32)] s3b s3 := by
    rw [hs3]; apply SymState.memEqOutside s3b _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat + 24, ADDR_CTRS.toNat + 32) (by simp)
    simp only [usSymCtrSt3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; simp only [Addr.eval, E.eval, hs3b_5] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
  have hregCS : RegsPreserved [.x5, .x20, .x30, .x31] s2 s3 := fun r hr => by
    rw [hregCSb r (by simp), hregSh r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCSa r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmemCS : MemEqOutside [(ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32)] s2 s3 := fun a ha => by
    have h0 := ha (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32) (by simp)
    rw [hmemCSb a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_CTRS, BitVec.toNat_ofNat] at h0 ⊢; omega),
      hmemSh, hmemCSa a ha]
  have hstCS : Steps verifyImage s2 (usSymCtrSt.res.steps + usSymC3Shim.res.steps + usSymCtrSt3.res.steps)
      (usSymCtrSt.res.cycles + usSymC3Shim.res.cycles + usSymCtrSt3.res.cycles) s3 :=
    (hstCSa.trans hstSh).trans hstCSb
  have hs2_28 : s2.getReg .x28 = topBits.extractLsb' 128 64 := by rw [hregSS .x28 (by decide), hs1_T2]
  have hs2_29 : s2.getReg .x29 = (topBits.extractLsb' 192 32).zeroExtend 64 := by rw [hregSS .x29 (by decide), hs1_T3]
  have hl7 : s3a.getMem 0x1938#64 = (topBits.extractLsb' 224 1).zeroExtend 64 := by
    rw [hmemCSa _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
      hmemSS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide), hmemTL, htl7, hl7eq]
  have hs3b_30 : s3b.getReg .x30 =
      ((topBits.extractLsb' 192 32).zeroExtend 64 >>> 11) ||| ((topBits.extractLsb' 224 1).zeroExtend 64 <<< 21) := by
    have ha : s3a.getReg .x30 = (topBits.extractLsb' 192 32).zeroExtend 64 >>> 11 := by
      rw [hs3a, SymState.toState_getReg]
      simp only [usSymCtrSt.res, RegFile.get, E.eval, BinOp.eval, hs2_29, show (11#64 : Word).toNat % 64 = 11 from rfl]
    rw [hs3b, SymState.toState_getReg]
    simp only [usSymC3Shim.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, ha, hl7,
      show (21#64 : Word).toNat % 64 = 21 from rfl]
  have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 ((tailNat % 5 ^ N_QUINTS / 5 ^ N_NODES) % 5) := by
    rw [hregSS .x20 (by decide), hregTL .x20 (by decide), h20]
  have hs3_ctrs : ∀ l : Fin 4, s3.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = ((decodeSig raw).ht l).ctr.zeroExtend 64 := by
    intro l
    have hlow : l.val < 3 → s3.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = s3a.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) :=
      fun hl => by
        rw [hmemCSb _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_CTRS, BitVec.toNat_add]; omega),
          hmemSh]
    fin_cases l
    · rw [hlow (by decide), hs3a, SymState.toState_getMem]; simp only [usSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_CTRS, hs2_28, show (9#64 : Word).toNat % 64 = 9 from rfl, show (41#64 : Word).toNat % 64 = 41 from rfl,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) ≠ 0x10d8#64 by decide,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) ≠ 0x10d0#64 by decide,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) ≠ 0x10c8#64 by decide,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) = 0x10c0#64 by decide, ↓reduceIte]
      change ((topBits.extractLsb' 128 64 >>> 9) <<< 41) >>> 41 = (topBits.extractLsb' 137 23).zeroExtend 64
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
        BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
      by_cases h23 : b < 23
      · simp [h23, show 41 + b < 64 by omega, show ¬ (41 + b < 41) by omega, show 9 + b < 64 by omega, show 128 + (9 + b) = 137 + b by omega]
      · simp [h23, show ¬ (41 + b < 64) by omega]
    · rw [hlow (by decide), hs3a, SymState.toState_getMem]; simp only [usSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_CTRS, hs2_28, show (32#64 : Word).toNat % 64 = 32 from rfl, show (41#64 : Word).toNat % 64 = 41 from rfl,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 1) : Word) ≠ 0x10d8#64 by decide,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 1) : Word) ≠ 0x10d0#64 by decide,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 1) : Word) = 0x10c8#64 by decide, ↓reduceIte]
      change ((topBits.extractLsb' 128 64 >>> 32) <<< 41) >>> 41 = (topBits.extractLsb' 160 23).zeroExtend 64
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
        BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
      by_cases h24 : b < 23
      · simp [h24, show 41 + b < 64 by omega, show ¬ (41 + b < 41) by omega, show 32 + b < 64 by omega, show 128 + (32 + b) = 160 + b by omega]
      · simp [h24, show ¬ (41 + b < 64) by omega]
    · rw [hlow (by decide), hs3a, SymState.toState_getMem]; simp only [usSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_CTRS, hs2_28, hs2_29, hs2_20, show (55#64 : Word).toNat % 64 = 55 from rfl,
        show (9#64 : Word).toNat % 64 = 9 from rfl, show (20#64 : Word).toNat % 64 = 20 from rfl,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 2) : Word) ≠ 0x10d8#64 by decide,
        show (0x10c0#64 + BitVec.ofNat 64 (8 * 2) : Word) = 0x10d0#64 by decide, ↓reduceIte]
      set c2hi := (tailNat % 5 ^ N_QUINTS / 5 ^ N_NODES) % 5
      set c2lo := topBits.extractLsb' 183 20
      have hc2hi_lt : c2hi < 5 := Nat.mod_lt _ (by decide)
      have hc2lo_eq : (topBits.extractLsb' 128 64 >>> 55) ||| (((topBits.extractLsb' 192 32).zeroExtend 64 &&& 2047#64) <<< 9) = c2lo.zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
          BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, c2lo]
        by_cases h9 : b < 9
        · simp [h9, show 55 + b < 64 by omega, show b < 20 by omega, show 128 + (55 + b) = 183 + b by omega]
        · by_cases h20' : b < 20
          · have ht : (2047#64 : Word).getLsbD (b - 9) = true := by
              have : b - 9 < 11 := by omega
              interval_cases (b - 9) <;> decide
            simp [h9, h20', show ¬ (55 + b < 64) by omega, show b - 9 < 64 by omega, show b - 9 < 32 by omega, ht, show 192 + (b - 9) = 183 + b by omega]
          · have hf : (2047#64 : Word).getLsbD (b - 9) = false := bv_mask_getLsbD_false 2047 11 (b - 9) (by decide) (by omega)
            simp [h9, h20', show ¬ (55 + b < 64) by omega, hf]
      rw [hc2lo_eq]
      change c2lo.zeroExtend 64 ||| (BitVec.ofNat 64 c2hi <<< 20) =
        (BitVec.ofNat 23 (c2lo.toNat + 2 ^ 20 * c2hi)).zeroExtend 64
      have hlo_lt : (c2lo.zeroExtend 64).toNat < 2 ^ 20 := by
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans c2lo.isLt (by decide))]; exact c2lo.isLt
      rw [bv_or_shift_eq_add_bv _ _ 20 hlo_lt (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        bv_ofNat_toNat_of_lt (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := c2lo.isLt; omega),
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (lt_trans c2lo.isLt (by decide)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := c2lo.isLt; omega),
        Nat.mod_eq_of_lt (by have := c2lo.isLt; omega)]; ring
    · -- ctr3 = `(limb 6 >>> 11) ||| (limb 7 <<< 21)`, stored at `[111]`
      rw [hs3, SymState.toState_getMem]
      simp only [usSymCtrSt3.res, memEval, Addr.eval, E.eval, hs3b_5,
        show (ADDR_CTRS + BitVec.ofNat 64 (8 * 3) : Word) = ADDR_CTRS + 24#64 by decide, ↓reduceIte, hs3b_30]
      change ((topBits.extractLsb' 192 32).zeroExtend 64 >>> 11) ||| ((topBits.extractLsb' 224 1).zeroExtend 64 <<< 21) =
        (topBits.extractLsb' 203 22).zeroExtend 64
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
        BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
      by_cases h21 : b < 21
      · simp [h21, show 11 + b < 64 by omega, show 11 + b < 32 by omega, show b < 22 by omega,
          show 192 + (11 + b) = 203 + b by omega]
      · by_cases h21e : b = 21
        · subst h21e; simp
        · simp [h21, show ¬ (b < 22) by omega, show ¬ (11 + b < 32) by omega, show ¬ (b - 21 < 1) by omega]
  -- 4. Zero `ADDR_MIDBUF` (`[112..118]`) + Copy `midLo` (`[119..130]`) + `sb remMid` (`[131]`) + chain init (`[132..136]`)
  have hstMZI := symRun_reloc usSymMZInit usIndepMZInit (usSub 112 4 usBlkMZInit rfl (by decide)) s3 hs3_pc
    (by simp [Result.obligs, usSymMZInit.res, Oblig.all])
  set s4 := usSymMZInit.res.st.toState s3 (usSymMZInit.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 112)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 116) := by
    rw [hs4, SymState.toState_pc]; simp only [usSymMZInit.res, E.eval]; decide
  have hregMZI : RegsPreserved [.x5, .x6] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmemMZI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMZInit s3 _
  obtain ⟨s5, hstMZ, hs5_pc, hs5_zero, hregMZ, hmemMZ⟩ :=
    us_mid_zero_loop 24 0 (by decide) (by decide) s4 hs4_pc
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
  have hstMCI := symRun_reloc usSymMCInit usIndepMCInit (usSub 119 6 usBlkMCInit rfl (by decide)) s5 hs5_pc
    (by simp [Result.obligs, usSymMCInit.res, Oblig.all])
  set s6 := usSymMCInit.res.st.toState s5 (usSymMCInit.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 119)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 125) := by
    rw [hs6, SymState.toState_pc]; simp only [usSymMCInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmemMCI : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilMCInit s5 _
  have hmem06 : MemEqOutside [(ADDR_SALT.toNat, ADDR_CTRS.toNat + 32), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s s6 := by
    intro a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_CTRS.toNat + 32) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    rw [hmemMCI, hmemMZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemMZI, hmemCS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_ofNat] at h0 ⊢; omega),
      hmemSS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_ofNat] at h0 ⊢; omega),
      hmemTL]
  have hraw6 : readBuffer s6 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hb : s6.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmem06.getByte (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          rcases hrng with rfl | rfl <;> (left; simp only [ADDR_SALT, ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))
    rw [hb]
  obtain ⟨s7, hstMC, hs7_pc, hs7_bytes, hs7_bout, hregMC, hmemMC⟩ :=
    us_mid_copy_loop raw 169 0 (by decide) (by decide) s6 hs6_pc hraw6
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
  -- `[131]`: `sb x21, 169(x6)` (`0x0b5304a3`)
  have hs7_6 : s7.getReg .x6 = ADDR_MIDBUF := by
    rw [hregMC .x6 (by decide), hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF]
  have hs7_21 : s7.getReg .x21 = (topBits.extractLsb' 0 8).zeroExtend 64 := by
    rw [hregMC .x21 (by decide), hregMCI .x21 (by decide), hregMZ .x21 (by decide),
      hregMZI .x21 (by decide), hregCS .x21 (by decide), hs2_21]
  have hfSb : fetch verifyImage s7 = some (.base (.SB .x6 .x21 169#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 131 0x0b5304a3#32 rfl s7 hs7_pc]; rfl
  have hstSb := Steps.of_sb hfSb (by rw [hs7_6, show signExtend12 169#12 = 169#64 from rfl]; decide)
  set s8 := (s7.setByte (s7.getReg .x6 + signExtend12 169#12) (BitVec.truncate 8 (s7.getReg .x21))).setPC (s7.pc + 4#64) with hs8
  have hs8_pc : s8.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 132) := by change s7.pc + 4#64 = _; rw [hs7_pc]; decide
  -- `[132..136]`: chain init
  have hstCI := symRun_reloc usSymChainInit usIndepChainInit (usSub 132 5 usBlkChainInit rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, usSymChainInit.res, Oblig.all])
  set s9 := usSymChainInit.res.st.toState s8 (usSymChainInit.res.pc.eval s8 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 132)) - 0x1000#64)) with hs9
  have hs9_pc : s9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 137) := by
    rw [hs9, SymState.toState_pc]; simp only [usSymChainInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemCI : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil usMemNilChainInit s8 _
  have hmem39 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s3 s9 := fun a ha => by
    have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    rw [hmemCI, hs8, MachineState.getMem_setPC, hs7_6, show signExtend12 169#12 = 169#64 from rfl, getMem_setByte_ne _ _ _ _
      (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
      hmemMC a ha, hmemMCI, hmemMZ a (by simpa using ha), hmemMZI]
  refine ⟨_, _, s9,
    by simp only [usSymTopLoad.res, usSymSaltSt.res, usSymCtrSt.res, usSymC3Shim.res, usSymCtrSt3.res, usSymMZInit.res, usSymMCInit.res, usSymChainInit.res]; omega,
    by simp only [usSymTopLoad.res, usSymSaltSt.res, usSymCtrSt.res, usSymC3Shim.res, usSymCtrSt3.res, usSymMZInit.res, usSymMCInit.res, usSymChainInit.res]; omega,
    (((((((hstTL.trans hstSS).trans hstCS).trans hstMZI).trans hstMZ).trans hstMCI).trans hstMC).trans hstSb).trans hstCI,
    hs9_pc, ?_, ?_, ?_, ?_, ?_,
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, ADDR_NARR],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, N_CHAIN],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    ?_, ?_⟩
  · rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt0]
  · rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt1]
  · rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt2]
  · intro l
    rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := l.isLt; simp [ADDR_CTRS, ADDR_MIDBUF, BitVec.toNat_add]; omega)]
    exact hs3_ctrs l
  · -- `MidBufHolds s9 (allMid.zeroExtend 1536)`
    intro i hi
    unfold MachineState.getByte; rw [hmemCI, hs8, MachineState.getMem_setPC]
    change (s7.setByte _ _).getByte _ = _
    rw [hs7_6, show signExtend12 169#12 = 169#64 from rfl]
    by_cases h169 : i < 169
    · rw [getByte_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
        hs7_bytes i (Nat.zero_le _) h169]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [allMid, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
        hb, decide_true, Bool.true_and, show 8 * i + b < 1536 by omega, show 8 * i + b < 1360 by omega,
        show 8 * i + b < 1352 by omega, ↓reduceIte, show 20824 + 8 * i + b = 20824 + (8 * i + b) by omega]
    · by_cases heq169 : i = 169
      · subst heq169
        rw [getByte_setByte_eq, hs7_21]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_append, allMid, hb, decide_true, Bool.true_and, show b < 64 by omega,
          show 8 * 169 + b < 1536 by omega, show ¬ (8 * 169 + b < 1352) by omega, ↓reduceIte]
        by_cases hb7 : b < 8
        · simp only [hb7, decide_true, Bool.true_and, show 8 * 169 + b < 1360 by omega,
            show 8 * 169 + b - 1352 = b by omega, Nat.zero_add]
        · exact absurd hb hb7
      · rw [getByte_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
          hs7_bout _ (by right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
        have hzero_b : s6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = 0#8 := by
          have hge := getByte_aligned_eq s6 ADDR_MIDBUF (by decide) (i / 8) (i % 8) (Nat.mod_lt _ (by decide))
            (by simp [ADDR_MIDBUF]; omega)
          have ha1 : BitVec.ofNat 64 (ADDR_MIDBUF.toNat + (8 * (i / 8) + i % 8)) = ADDR_MIDBUF + BitVec.ofNat 64 i := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
          rw [ha1] at hge; rw [hge, hmemMCI, hs5_zero (i / 8) (Nat.zero_le _) (by omega)]
          unfold extractByte; simp
        rw [hzero_b]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
          decide_true, Bool.true_and, show 8 * i + b < 1536 by omega, BitVec.getLsbD_zero]
        have hge : 1360 ≤ 8 * i + b := by omega
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le allMid.isLt (Nat.pow_le_pow_right (by decide) hge))]; rfl
  · intro r hr
    rw [hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)), hs8, MachineState.getReg_setPC, getReg_setByte,
      hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregSS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_CTRS.toNat + 32) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    rw [hmem39 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_ofNat] at h0 ⊢; omega),
      hmemSS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_ofNat] at h0 ⊢; omega),
      hmemTL]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
