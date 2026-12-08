import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `unpack_sig2` Phases 1–2 (`Unpack2Tail.lean`, 2851-byte wire, radix 155)

Proves, for the verifier routine `unpack_sig2` (`VF_CODE_unpack_sig2`, 257 insns at `0x22e0`):
- Phase 1 (`u2_phase1_tail`, `[0..69]`): prologue stack save at `sp = DATA_BASE`, 48-limb LE load of the
  1512-bit tail (`raw[2662..2850]`) into `ADDR_LIMBS`, 44 base-`155^4` divisions (4 radix-155 symbols each) and
  one base-`155 * 106964` division (symbol 176 and `ctrHi`), writing the raw symbol of node `k` to
  `ADDR_NARR + 32k + 16`, and the `validTail` check (`limb6 >> 12 = 0` and limbs `7..47` zero).
- Phase 2 (`u2_phase2_top_mid`, `[70..143]`): `topBits` → `ADDR_SALT`, `ADDR_CTRS` (with `ctrHi` digits),
  `ADDR_MIDBUF[0..112)` zeroed and filled with the 475-bit `allMid` (`midLo` + `mid3`), chain-loop setup.
- Epilogue (`u2_epilogue`, `[248..256]`).

Derived from submission 5e052658's file of the same name (Apache 2.0). Changed for the dense layer labels: the
signature is 2,851 bytes; the tail is `raw[2662..2850]` (bit 21296); the middle region is 59 bytes (472 of the 475
middle bits) and the top field is 204 bits (salt and the four counter lows as before, 3 leftover middle bits at
201..203), so the canonical check is `limb6 >> 12 = 0` (`u2_topNat_lt_pow204_iff`, `u2_tail_lt_limit_iff` at
`2 ^ 204`), `allMid` is 475 bits, 59 middle bytes are copied and the leftover bits are byte 59 of `ADDR_MIDBUF`.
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

abbrev VF_U2_BASE : Word := 0x22e0#64
abbrev U2_SP_FRAME : Word := 0xfffc70#64  -- DATA_BASE - 64

/-- The 1512-bit tail integer of a raw 2851-byte signature. -/
abbrev u2TailNat (raw : Bytes SIG_BYTES) : Nat := (raw.extractLsb' 21296 1512).toNat

/-! ### Symbolic Blocks (Phases 1–2 & Epilogue) -/

private def u2BlkPro : List (BitVec 32) := VF_CODE_unpack_sig2.take 14
private def u2BlkTLPre : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 14).take 2
private def u2BlkTLPost : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 17).take 5
private def u2BlkTL36Pre : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 22).take 2
private def u2BlkTL36Post : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 25).take 8
private def u2BlkGPre : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 33).take 1
private def u2BlkGMid : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 35).take 3
private def u2BlkInner : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 38).take 6
private def u2BlkGPost : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 44).take 2
private def u2BlkFPre : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 46).take 2
private def u2BlkFMid : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 49).take 3
private def u2BlkChkInit : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 58).take 7
private def u2BlkChkLoop : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 65).take 4
private def u2BlkChkBr : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 69).take 1

private def u2BlkTopLoad : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 70).take 13
private def u2BlkSaltCtr : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 83).take 37
private def u2BlkMZInit : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 120).take 3
private def u2BlkMZLoop : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 123).take 3
private def u2BlkMCInit : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 126).take 6
private def u2BlkMCAddr1 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 132).take 1
private def u2BlkMCAddr2 : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 134).take 1
private def u2BlkMCPost : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 136).take 2
private def u2BlkChainInit : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 139).take 5

private def u2BlkEp : List (BitVec 32) := (VF_CODE_unpack_sig2.drop 248).take 8

shrincs_block u2SymPro := symRun {} u2BlkPro 0x1000#64 18
shrincs_block u2SymTLPre := symRun {} u2BlkTLPre 0x1000#64 4
shrincs_block u2SymTLPost := symRun {} u2BlkTLPost 0x1000#64 8
shrincs_block u2SymTL36Pre := symRun {} u2BlkTL36Pre 0x1000#64 4
shrincs_block u2SymTL36Post := symRun {} u2BlkTL36Post 0x1000#64 10
shrincs_block u2SymGPre := symRun {} u2BlkGPre 0x1000#64 3
shrincs_block u2SymGMid := symRun {} u2BlkGMid 0x1000#64 5
shrincs_block u2SymInner := symRun {} u2BlkInner 0x1000#64 8
shrincs_block u2SymGPost := symRun {} u2BlkGPost 0x1000#64 4
shrincs_block u2SymFPre := symRun {} u2BlkFPre 0x1000#64 4
shrincs_block u2SymFMid := symRun {} u2BlkFMid 0x1000#64 5
shrincs_block u2SymChkInit := symRun {} u2BlkChkInit 0x1000#64 9
shrincs_block u2SymChkLoop := symRun {} u2BlkChkLoop 0x1000#64 6
shrincs_block u2SymChkBr := symRun {} u2BlkChkBr 0x1000#64 3

shrincs_block u2SymTopLoad := symRun {} u2BlkTopLoad 0x1000#64 16
shrincs_block u2SymSaltCtr := symRun {} u2BlkSaltCtr 0x1000#64 42
shrincs_block u2SymMZInit := symRun {} u2BlkMZInit 0x1000#64 5
shrincs_block u2SymMZLoop := symRun {} u2BlkMZLoop 0x1000#64 5
shrincs_block u2SymMCInit := symRun {} u2BlkMCInit 0x1000#64 8
shrincs_block u2SymMCAddr1 := symRun {} u2BlkMCAddr1 0x1000#64 3
shrincs_block u2SymMCAddr2 := symRun {} u2BlkMCAddr2 0x1000#64 3
shrincs_block u2SymMCPost := symRun {} u2BlkMCPost 0x1000#64 4
shrincs_block u2SymChainInit := symRun {} u2BlkChainInit 0x1000#64 8

shrincs_block u2SymEp := symRun {} u2BlkEp 0x1000#64 12

private theorem u2IndepPro : allPcIndep u2BlkPro = true := by decide
private theorem u2IndepTLPre : allPcIndep u2BlkTLPre = true := by decide
private theorem u2IndepTLPost : allPcIndep u2BlkTLPost = true := by decide
private theorem u2IndepTL36Pre : allPcIndep u2BlkTL36Pre = true := by decide
private theorem u2IndepTL36Post : allPcIndep u2BlkTL36Post = true := by decide
private theorem u2IndepGPre : allPcIndep u2BlkGPre = true := by decide
private theorem u2IndepGMid : allPcIndep u2BlkGMid = true := by decide
private theorem u2IndepInner : allPcIndep u2BlkInner = true := by decide
private theorem u2IndepGPost : allPcIndep u2BlkGPost = true := by decide
private theorem u2IndepFPre : allPcIndep u2BlkFPre = true := by decide
private theorem u2IndepFMid : allPcIndep u2BlkFMid = true := by decide
private theorem u2IndepChkInit : allPcIndep u2BlkChkInit = true := by decide
private theorem u2IndepChkLoop : allPcIndep u2BlkChkLoop = true := by decide
private theorem u2IndepChkBr : allPcIndep u2BlkChkBr = true := by decide
private theorem u2IndepTopLoad : allPcIndep u2BlkTopLoad = true := by decide
private theorem u2IndepSaltCtr : allPcIndep u2BlkSaltCtr = true := by decide
private theorem u2IndepMZInit : allPcIndep u2BlkMZInit = true := by decide
private theorem u2IndepMZLoop : allPcIndep u2BlkMZLoop = true := by decide
private theorem u2IndepMCInit : allPcIndep u2BlkMCInit = true := by decide
private theorem u2IndepMCAddr1 : allPcIndep u2BlkMCAddr1 = true := by decide
private theorem u2IndepMCAddr2 : allPcIndep u2BlkMCAddr2 = true := by decide
private theorem u2IndepMCPost : allPcIndep u2BlkMCPost = true := by decide
private theorem u2IndepChainInit : allPcIndep u2BlkChainInit = true := by decide
private theorem u2IndepEp : allPcIndep u2BlkEp = true := by decide

private theorem u2MemNilTLPre : u2SymTLPre.res.st.mem = [] := rfl
private theorem u2MemNilTL36Pre : u2SymTL36Pre.res.st.mem = [] := rfl
private theorem u2MemNilGPre : u2SymGPre.res.st.mem = [] := rfl
private theorem u2MemNilGMid : u2SymGMid.res.st.mem = [] := rfl
private theorem u2MemNilGPost : u2SymGPost.res.st.mem = [] := rfl
private theorem u2MemNilFPre : u2SymFPre.res.st.mem = [] := rfl
private theorem u2MemNilFMid : u2SymFMid.res.st.mem = [] := rfl
private theorem u2MemNilChkInit : u2SymChkInit.res.st.mem = [] := rfl
private theorem u2MemNilChkLoop : u2SymChkLoop.res.st.mem = [] := rfl
private theorem u2MemNilChkBr : u2SymChkBr.res.st.mem = [] := rfl
private theorem u2MemNilTopLoad : u2SymTopLoad.res.st.mem = [] := rfl
private theorem u2MemNilMZInit : u2SymMZInit.res.st.mem = [] := rfl
private theorem u2MemNilMCInit : u2SymMCInit.res.st.mem = [] := rfl
private theorem u2MemNilMCAddr1 : u2SymMCAddr1.res.st.mem = [] := rfl
private theorem u2MemNilMCAddr2 : u2SymMCAddr2.res.st.mem = [] := rfl
private theorem u2MemNilMCPost : u2SymMCPost.res.st.mem = [] := rfl
private theorem u2MemNilChainInit : u2SymChainInit.res.st.mem = [] := rfl
private theorem u2MemNilEp : u2SymEp.res.st.mem = [] := rfl

private theorem u2Inner1CodeEq : (VF_CODE_unpack_sig2.drop 52).take 6 = u2BlkInner := by decide

theorem u2Sub (idx len : Nat) (blk : List (BitVec 32))
    (h : (VF_CODE_unpack_sig2.drop idx).take len = blk) (hb : idx + len ≤ 257) :
    CodeAt verifyImage (VF_U2_BASE + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]
  exact CodeAt.sub codeAt_VF_unpack_sig2 idx len (by have : VF_CODE_unpack_sig2.length = 257 := rfl; omega)

private theorem getReg_setByte (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

theorem u2_bv_mask_getLsbD_false (m k b : Nat) (hm : m < 2 ^ k) (hkb : k ≤ b) :
    (BitVec.ofNat 64 m).getLsbD b = false := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : m % 2 ^ 64 < 2 ^ b := lt_of_le_of_lt (Nat.mod_le _ _)
    (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hkb))
  rw [Nat.div_eq_of_lt hlt]; rfl

/-- Epilogue of `unpack_sig2` (`[248..256]`): restores `ra, s0..s5`, `sp = DATA_BASE`, returns. -/
theorem u2_epilogue (s : MachineState) (hpc : s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 248))
    (h2 : s.getReg .x2 = U2_SP_FRAME) :
    ∃ t,
      Steps verifyImage s 9 9 t ∧
      t.pc = s.getMem U2_SP_FRAME &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem U2_SP_FRAME ∧
      t.getReg .x2 = DATA_BASE ∧
      t.getReg .x8 = s.getMem (U2_SP_FRAME + 8#64) ∧
      t.getReg .x9 = s.getMem (U2_SP_FRAME + 16#64) ∧
      t.getReg .x18 = s.getMem (U2_SP_FRAME + 24#64) ∧
      t.getReg .x19 = s.getMem (U2_SP_FRAME + 32#64) ∧
      t.getReg .x20 = s.getMem (U2_SP_FRAME + 40#64) ∧
      t.getReg .x21 = s.getMem (U2_SP_FRAME + 48#64) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : u2SymEp.res.obligs s := by
    simp only [Result.obligs, u2SymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, BitVec.add_zero]
    decide
  have hst := symRun_reloc u2SymEp u2IndepEp (u2Sub 248 8 u2BlkEp rfl (by decide)) s hpc hobl
  set s1 := u2SymEp.res.st.toState s (u2SymEp.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 248)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 256) := by
    rw [hs1, SymState.toState_pc]; simp only [u2SymEp.res, E.eval]; decide
  have hreg : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil u2MemNilEp s _
  have hret := Steps.of_ret codeAt_VF_unpack_sig2 256 rfl s1 hs1_pc
  refine ⟨s1.setPC (s1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hst.trans hret) (by simp [u2SymEp.res]) (by simp [u2SymEp.res]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = _
    rw [hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, BinOp.eval, h2]; decide
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [u2SymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg r hr
  · intro a; rw [MachineState.getMem_setPC]; exact hmem a

/-! ### Phase 1 Loop Helpers -/

theorem u2_readBuffer_slice_eq (s : MachineState) (base off len total : Nat)
    (h : off + len ≤ total) :
    readBuffer s (base + off) len = (readBuffer s base total).extractLsb' (8 * off) (8 * len) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [readBuffer_getLsbD s (base + off) len bit hbit, BitVec.getLsbD_extractLsb']
  simp only [hbit, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD s base total (8 * off + bit) (by omega)]
  have hd : (8 * off + bit) / 8 = off + bit / 8 := by omega
  have hm : (8 * off + bit) % 8 = bit % 8 := by omega
  rw [hd, hm, Nat.add_assoc]

/-- `load_le_bytes` reads of the signature buffer at `80 + off` (bytes preserved from `s0`). -/
private theorem u2_readBuffer_of_bytes (s s0 : MachineState) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s0 80 SIG_BYTES = raw) (off n : Nat) (hoff : off + n ≤ SIG_BYTES)
    (hb : ∀ k, k < n → s.getByte (BitVec.ofNat 64 (80 + off + k)) = s0.getByte (BitVec.ofNat 64 (80 + off + k))) :
    readBuffer s (80 + off) n = raw.extractLsb' (8 * off) (8 * n) := by
  have h1 : readBuffer s (80 + off) n = readBuffer s0 (80 + off) n := by
    apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hb k (Finset.mem_range.mp hk)]
  rw [h1, u2_readBuffer_slice_eq s0 80 off n SIG_BYTES hoff, hraw]

private theorem u2_tail_load_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 47) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 14) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2662 + 4 * i) →
      s.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 47#64 →
      ∃ t,
        Steps verifyImage s (41 * rem) (41 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2662 + 4 * 47) ∧
        t.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * 47) ∧
        (∀ k : Fin 48, i ≤ k.val → k.val < 47 →
          t.getMem (ADDR_LIMBS + BitVec.ofNat 64 (8 * k.val)) =
            BitVec.ofNat 64 ((u2TailNat raw / 2 ^ (32 * k.val)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_LIMBS.toNat + 8 * i, ADDR_LIMBS.toNat + 384)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h8 h9 h18 h19
    have hi_lt : i < 47 := by omega
    have hstPre := symRun_reloc u2SymTLPre u2IndepTLPre (u2Sub 14 2 u2BlkTLPre rfl (by decide)) s hpc
      (by simp [Result.obligs, u2SymTLPre.res, Oblig.all])
    set s1 := u2SymTLPre.res.st.toState s (u2SymTLPre.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 16) := by
      rw [hs1, SymState.toState_pc]; simp only [u2SymTLPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil u2MemNilTLPre s _
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3236)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 16 0xb5cff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3236))) with hs2
    have hs2_pc : s2.pc = 0x167c#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstLLB, hs3_pc, hs3_10, hregLLB, hmemLLB⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 2662 + 4 * i)) 4
        (by decide) (by decide) (by simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [u2SymTLPre.res, RegFile.get, E.eval, BinOp.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [u2SymTLPre.res, RegFile.get, E.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 17) := by
      rw [hs3_pc]; decide
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemLLB, hs2, jal_getMem, hmemPre]
    have hs3_val : s3.getReg .x10 = BitVec.ofNat 64 ((u2TailNat raw / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs3_10]
      have hrb2 : readBuffer s2 (BitVec.ofNat 64 (80 + 2662 + 4 * i)).toNat 4 = readBuffer s (80 + (2662 + 4 * i)) 4 := by
        have haddr : (BitVec.ofNat 64 (80 + 2662 + 4 * i)).toNat = 80 + (2662 + 4 * i) := by
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [haddr]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hb : s2.getByte (BitVec.ofNat 64 (80 + (2662 + 4 * i) + k)) = s.getByte (BitVec.ofNat 64 (80 + (2662 + 4 * i) + k)) := by
          unfold MachineState.getByte; rw [hs2, jal_getMem, hmemPre]
        rw [hb]
      rw [hrb2, u2_readBuffer_slice_eq s 80 (2662 + 4 * i) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
      congr 1
      have hex : (raw.extractLsb' (8 * (2662 + 4 * i)) (8 * 4)) =
          (raw.extractLsb' 21296 1512).extractLsb' (32 * i) 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
          show 32 * i + b < 1512 by omega, show 21296 + (32 * i + b) = 8 * (2662 + 4 * i) + b by omega]
      rw [hex, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 2662 + 4 * i) := by
      rw [hregLLB .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * i) := by
      rw [hregLLB .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x9 (by decide), h9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 i := by
      rw [hregLLB .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x18 (by decide), h18]
    have hs3_19 : s3.getReg .x19 = 47#64 := by
      rw [hregLLB .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
    have hoblPost : u2SymTLPost.res.obligs s3 := by
      simp only [Result.obligs, u2SymTLPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_LIMBS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstPost := symRun_reloc u2SymTLPost u2IndepTLPost (u2Sub 17 5 u2BlkTLPost rfl (by decide)) s3 hs3_pc' hoblPost
    set s4 := u2SymTLPost.res.st.toState s3 (u2SymTLPost.res.pc.eval s3 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs4
    have hregPost : RegsPreserved [.x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemPost : MemEqOutside [(ADDR_LIMBS.toNat + 8 * i, ADDR_LIMBS.toNat + 8 * (i + 1))] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha
      have h0 := ha (ADDR_LIMBS.toNat + 8 * i, ADDR_LIMBS.toNat + 8 * (i + 1)) (by simp)
      simp only [u2SymTLPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs3_9, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_LIMBS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem04 : MemEqOutside [(ADDR_LIMBS.toNat + 8 * i, ADDR_LIMBS.toNat + 8 * (i + 1))] s s4 :=
      fun a ha => (hmemPost a ha).trans (hmem03 a)
    have hreg04 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s s4 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregLLB r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_slot : s4.getMem (ADDR_LIMBS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((u2TailNat raw / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs4, SymState.toState_getMem]; simp only [u2SymTLPost.res, memEval, Addr.eval, E.eval,
        hs3_9, BitVec.add_zero, ↓reduceIte, hs3_val]
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (80 + 2662 + 4 * (i + 1)) := by
      rw [hs4, SymState.toState_getReg]; simp only [u2SymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_8,
        show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hs4_9 : s4.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hs4, SymState.toState_getReg]; simp only [u2SymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_9]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_LIMBS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 47#64 = decide (i + 1 < 47) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst04 : Steps verifyImage s 41 41 s4 :=
      Steps.of_eq (((hstPre.trans hstJal).trans hstLLB).trans hstPost)
        (by simp [u2SymTLPre.res, u2SymTLPost.res]) (by simp [u2SymTLPre.res, u2SymTLPost.res])
    cases m with
    | zero =>
      have hs4_pc : s4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 22) := by
        rw [hs4, SymState.toState_pc]; simp only [u2SymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show ¬ (i + 1 < 47) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hi46 : i + 1 = 47 := by omega
      refine ⟨s4, by simpa using hst04, hs4_pc, by rw [hs4_8, hi46], by rw [hs4_9, hi46], ?_, hreg04, ?_⟩
      · intro k hk hk2
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hs4_slot
      · exact hmem04.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_LIMBS.toNat + 8 * i, ADDR_LIMBS.toNat + 384) (by simp); omega)
    | succ m' =>
      have hs4_pc : s4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 14) := by
        rw [hs4, SymState.toState_pc]; simp only [u2SymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show i + 1 < 47 by omega, decide_true, ↓reduceIte]
        decide
      have hraw4 : readBuffer s4 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s4.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
          hmem04.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_LIMBS, BitVec.toNat_ofNat]; omega)
            (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
              simp only [ADDR_LIMBS, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
        rw [hb]
      obtain ⟨t, hstT, htpc, ht8, ht9, htmem, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc hraw4 hs4_8 hs4_9
          (by rw [hs4, SymState.toState_getReg]; simp only [u2SymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_18, bv_ofNat_add])
          (by rw [hregPost .x19 (by decide), hs3_19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ?_,
        hreg04.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk hk2
        by_cases hgt : i + 1 ≤ k.val
        · exact htmem k hgt hk2
        · have hkeq : k.val = i := by omega
          rw [hkeq, hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_LIMBS, BitVec.toNat_add]; omega)]
          exact hs4_slot
      · refine (hmem04.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_LIMBS.toNat + 8 * i, ADDR_LIMBS.toNat + 384) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_LIMBS.toNat + 8 * i, ADDR_LIMBS.toNat + 384) (by simp); omega

/-- Digit extraction commutes with reduction modulo a multiple of `B^(j+1)`. -/
theorem u2_mod_digit (X M B j c : Nat) (hB : 0 < B) (hM : M = B ^ (j + 1) * c) :
    (X % M) / B ^ j % B = X / B ^ j % B := by
  have hd := Nat.div_add_mod X M
  have hX : X = B ^ j * (B * (c * (X / M))) + X % M := by
    have h1 : M * (X / M) = B ^ j * (B * (c * (X / M))) := by rw [hM, pow_succ]; ring
    omega
  conv_rhs => rw [hX, Nat.mul_add_div (by positivity : 0 < B ^ j), Nat.mul_add_mod_self_left]

private theorem u2_inner_loop (loopIdx : Nat) (hcodeEq : (VF_CODE_unpack_sig2.drop loopIdx).take 6 = u2BlkInner)
    (hidxBound : loopIdx + 6 ≤ 257) (baseIdx cnt : Nat) (hcnt : cnt ≤ 6) (hbase : baseIdx + cnt ≤ N_NODES) :
    ∀ (rem j val : Nat) (_hj : j + rem = cnt) (_hpos : 0 < rem) (_hval : val < 2 ^ 64) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * loopIdx) →
      s.getReg .x10 = BitVec.ofNat 64 val →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) →
      s.getReg .x5 = BitVec.ofNat 64 j →
      s.getReg .x6 = BitVec.ofNat 64 cnt →
      s.getReg .x7 = 155#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (12 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * (loopIdx + 6)) ∧
        t.getReg .x10 = BitVec.ofNat 64 (val / 155 ^ rem) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + cnt)) ∧
        (∀ k, k < rem →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j + k) + 16)) =
            BitVec.ofNat 64 ((val / 155 ^ k) % 155)) ∧
        RegsPreserved [.x5, .x10, .x18, .x28] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro j val hj _ hval s hpc h10 h18 h5 h6 h7
    have hsub : CodeAt verifyImage (VF_U2_BASE + BitVec.ofNat 64 (4 * loopIdx)) u2BlkInner := by
      rw [← hcodeEq]; exact CodeAt.sub codeAt_VF_unpack_sig2 loopIdx 6 (by have : VF_CODE_unpack_sig2.length = 257 := rfl; omega)
    have hobl : u2SymInner.res.obligs s := by
      simp only [Result.obligs, u2SymInner.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h18]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega)
    have hst := symRun_reloc u2SymInner u2IndepInner hsub s hpc hobl
    set s1 := u2SymInner.res.st.toState s (u2SymInner.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * loopIdx)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x10, .x18, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1)) (by simp)
      simp only [u2SymInner.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h18] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hbase this; omega
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (val / 155) := by
      rw [hs1, SymState.toState_getReg]; simp only [u2SymInner.res, RegFile.get, E.eval, BinOp.eval, h10, h7]
      exact rv64_divu_ofNat val 155 hval (by decide) (by decide)
    have hs1_18 : s1.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + (j + 1))) := by
      rw [hs1, SymState.toState_getReg]; simp only [u2SymInner.res, RegFile.get, E.eval, BinOp.eval, h18]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
    have hs1_slot : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16)) = BitVec.ofNat 64 (val % 155) := by
      rw [hs1, SymState.toState_getMem]; simp only [u2SymInner.res, memEval, Addr.eval, E.eval, BinOp.eval, h18, h10, h7]
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16) = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) + 16#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
      rw [ha, if_pos rfl]
      exact rv64_remu_ofNat val 155 hval (by decide) (by decide)
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 cnt) = decide (j + 1 < cnt) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * (loopIdx + 6)) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymInner.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (j + 1 < cnt) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off VF_U2_BASE _ _ _ (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      refine ⟨s1, Steps.of_eq hst (by simp [u2SymInner.res]) (by simp [u2SymInner.res]), hs1_pc,
        by simpa using hs1_10, by simpa [show j + 1 = cnt by omega] using hs1_18, ?_, hreg, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; simpa using hs1_slot
      · simpa [show baseIdx + cnt = baseIdx + j + 1 by omega] using hmem
    | succ m' =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * loopIdx) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymInner.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show j + 1 < cnt by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off VF_U2_BASE _ _ _ (by
          rw [show (0x1000#64 - 0x1000#64 : Word) = 0#64 from rfl, BitVec.add_zero])
      obtain ⟨t, hstT, htpc, ht10, ht18, htmem, hregT, hmemT⟩ :=
        ih (j + 1) (val / 155) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hval)
          s1 hs1_pc hs1_10 hs1_18
          (by rw [hs1, SymState.toState_getReg]; simp only [u2SymInner.res, RegFile.get, E.eval, BinOp.eval, h5, bv_ofNat_add])
          (by rw [hreg .x6 (by decide), h6]) (by rw [hreg .x7 (by decide), h7])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [u2SymInner.res]; omega) (by simp [u2SymInner.res]; omega),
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

private theorem u2_grp_loop (tailNat : Nat) (htail : tailNat < 2 ^ 1536) :
    ∀ (rem g : Nat) (_hg : g + rem = 44) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 33) →
      s.getReg .x8 = BitVec.ofNat 64 g →
      s.getReg .x9 = 44#64 →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (4 * g)) →
      s.getReg .x19 = BitVec.ofNat 64 (155 ^ 4) →
      DivLimbsHold s (tailNat / 155 ^ (4 * g)) →
      ∃ t,
        Steps verifyImage s (422 * rem) (734 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 46) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * 176) ∧
        DivLimbsHold t (tailNat / 155 ^ 176) ∧
        (∀ k, 4 * g ≤ k → k < 176 →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k + 16)) =
            BitVec.ofNat 64 ((tailNat / 155 ^ k) % 155)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x18, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384),
                      (ADDR_NARR.toNat + 32 * (4 * g), ADDR_NARR.toNat + 32 * 176)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro g hg _ s hpc h8 h9 h18 h19 htl
    have hg_lt : g < 44 := by omega
    -- [33]: `mv a0, s3`
    have hstPre := symRun_reloc u2SymGPre u2IndepGPre (u2Sub 33 1 u2BlkGPre rfl (by decide)) s hpc
      (by simp [Result.obligs, u2SymGPre.res, Oblig.all])
    set s1 := u2SymGPre.res.st.toState s (u2SymGPre.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 34) := by
      rw [hs1, SymState.toState_pc]; simp only [u2SymGPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil u2MemNilGPre s _
    -- [34]: `jal x1, divmod_u32`
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3452)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 34 0xa84ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3452))) with hs2
    have hs2_pc : s2.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstDM, hs3_pc, hs3_10, hs3_tl, hregDM, hmemDM⟩ :=
      divmodU32_spec codeAt_VF_divmod_u32 s2 hs2_pc (tailNat / 155 ^ (4 * g)) (155 ^ 4)
        (lt_of_le_of_lt (Nat.div_le_self _ _) htail) (by decide) (by decide)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [u2SymGPre.res, RegFile.get, E.eval, h19])
        (fun k => by rw [hs2, jal_getMem, hmemPre]; exact htl k)
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hs3_pc]; decide
    -- [35..37]: `li t0, 0; li t1, 4; li t2, 155`
    have hstMid := symRun_reloc u2SymGMid u2IndepGMid (u2Sub 35 3 u2BlkGMid rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, u2SymGMid.res, Oblig.all])
    set s4 := u2SymGMid.res.st.toState s3 (u2SymGMid.res.pc.eval s3 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 38) := by
      rw [hs4, SymState.toState_pc]; simp only [u2SymGMid.res, E.eval]; decide
    have hregMid : RegsPreserved [.x5, .x6, .x7] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMid : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil u2MemNilGMid s3 _
    -- [38..43]: inner loop (`cnt = 4`)
    set grpVal := (tailNat / 155 ^ (4 * g)) % 155 ^ 4
    have hgrp_lt : grpVal < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    obtain ⟨s5, hstIn, hs5_pc, _, hs5_18, hs5_q, hregIn, hmemIn⟩ :=
      u2_inner_loop 38 rfl (by decide) (4 * g) 4 (by decide) (by unfold N_NODES; omega)
        4 0 grpVal (by decide) (by decide) hgrp_lt s4 hs4_pc
        (by rw [hregMid .x10 (by decide), hs3_10])
        (by rw [hregMid .x18 (by decide), hregDM .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
              hregPre .x18 (by decide), h18]; simp)
        (by rw [hs4, SymState.toState_getReg]; simp [u2SymGMid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [u2SymGMid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [u2SymGMid.res, RegFile.get, E.eval])
    -- [44..45]: `addi s0, s0, 1; bltu s0, s1, u2_grp`
    have hstPost := symRun_reloc u2SymGPost u2IndepGPost (u2Sub 44 2 u2BlkGPost rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, u2SymGPost.res, Oblig.all])
    set s6 := u2SymGPost.res.st.toState s5 (u2SymGPost.res.pc.eval s5 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 44)) - 0x1000#64)) with hs6
    have hregPost : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemPost : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil u2MemNilGPost s5 _
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 g := by
      rw [hregIn .x8 (by decide), hregMid .x8 (by decide), hregDM .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x8 (by decide), h8]
    have hs5_9 : s5.getReg .x9 = 44#64 := by
      rw [hregIn .x9 (by decide), hregMid .x9 (by decide), hregDM .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x9 (by decide), h9]
    have hs5_19 : s5.getReg .x19 = BitVec.ofNat 64 (155 ^ 4) := by
      rw [hregIn .x19 (by decide), hregMid .x19 (by decide), hregDM .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x19 (by decide), h19]
    have hreg06 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x18, .x28, .x29, .x30] s s6 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregIn r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregMid r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem06 : MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384),
                                (ADDR_NARR.toNat + 32 * (4 * g), ADDR_NARR.toNat + 32 * (4 * (g + 1)))] s s6 := by
      intro a ha
      have h0 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
      have h1 := ha (ADDR_NARR.toNat + 32 * (4 * g), ADDR_NARR.toNat + 32 * (4 * (g + 1))) (by simp)
      rw [hmemPost, hmemIn a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemMid, hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
        hs2, jal_getMem, hmemPre]
    have hs6_tl : DivLimbsHold s6 (tailNat / 155 ^ (4 * (g + 1))) := fun k => by
      rw [hmemPost, hmemIn _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        have := k.isLt; simp only [ADDR_LIMBS, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hmemMid]
      have hdiv : tailNat / 155 ^ (4 * g) / 155 ^ 4 = tailNat / 155 ^ (4 * (g + 1)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 4 * g + 4 = 4 * (g + 1) by omega]
      rw [← hdiv]; exact hs3_tl k
    have hs6_q : ∀ k, k < 4 →
        s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (4 * g + k) + 16)) =
          BitVec.ofNat 64 ((tailNat / 155 ^ (4 * g + k)) % 155) := fun k hk => by
      rw [hmemPost]
      have h1 := hs5_q k hk
      simp only [Nat.add_zero] at h1; rw [h1]; congr 1
      rw [u2_mod_digit _ (155 ^ 4) 155 k (155 ^ (4 - k - 1)) (by decide)
        (by rw [← pow_add]; congr 1; omega), Nat.div_div_eq_div_mul, ← pow_add]
    have hcmp : (BitVec.ofNat 64 g + 1#64).ult 44#64 = decide (g + 1 < 44) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst06 : Steps verifyImage s 422 734 s6 :=
      Steps.of_eq (((((hstPre.trans hstJal).trans hstDM).trans hstMid).trans hstIn).trans hstPost)
        (by simp [u2SymGPre.res, u2SymGMid.res, u2SymGPost.res])
        (by simp [u2SymGPre.res, u2SymGMid.res, u2SymGPost.res])
    cases m with
    | zero =>
      have hs6_pc : s6.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 46) := by
        rw [hs6, SymState.toState_pc]; simp only [u2SymGPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show ¬ (g + 1 < 44) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hg43 : 4 * (g + 1) = 176 := by omega
      refine ⟨s6, by simpa using hst06, hs6_pc,
        by rw [hregPost .x18 (by decide), hs5_18, show 4 * g + 4 = 176 by omega],
        by simpa [hg43] using hs6_tl, ?_, hreg06, by simpa [hg43] using hmem06⟩
      · intro k hk1 hk2; have h1 := hs6_q (k - 4 * g) (by omega)
        simpa [show 4 * g + (k - 4 * g) = k by omega] using h1
    | succ m' =>
      have hs6_pc : s6.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 33) := by
        rw [hs6, SymState.toState_pc]; simp only [u2SymGPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show g + 1 < 44 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht18, httl, htq, hregT, hmemT⟩ :=
        ih (g + 1) (by omega) (by omega) s6 hs6_pc
          (by rw [hs6, SymState.toState_getReg]; simp only [u2SymGPost.res, RegFile.get, E.eval, BinOp.eval, hs5_8, bv_ofNat_add])
          (by rw [hregPost .x9 (by decide), hs5_9])
          (by rw [hregPost .x18 (by decide), hs5_18]; exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega))
          (by rw [hregPost .x19 (by decide), hs5_19])
          hs6_tl
      refine ⟨t, Steps.of_eq (hst06.trans hstT) (by omega) (by omega), htpc, ht18, httl, ?_,
        hreg06.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hhi : 4 * (g + 1) ≤ k
        · exact htq k hhi hk2
        · rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · left; simp only [ADDR_LIMBS, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            · left; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have h1 := hs6_q (k - 4 * g) (by omega)
          simpa [show 4 * g + (k - 4 * g) = k by omega] using h1
      · refine (hmem06.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (4 * g), ADDR_NARR.toNat + 32 * 176) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega
        · intro a ha rng hrng
          have h0 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (4 * g), ADDR_NARR.toNat + 32 * 176) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega

private theorem u2_chk_top_loop (topNat : Nat) :
    ∀ (rem i : Nat) (_hi : i + rem = 48) (_hpos : 0 < rem) (acc : Word) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 65) →
      s.getReg .x6 = ADDR_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x28 = ADDR_LIMBS + 384#64 →
      s.getReg .x7 = acc →
      DivLimbsHold s topNat →
      ∃ t,
        Steps verifyImage s (4 * rem) (4 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 69) ∧
        (t.getReg .x7 = 0#64 ↔ (acc = 0#64 ∧ ∀ k : Fin 48, i ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0)) ∧
        RegsPreserved [.x6, .x7, .x29] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ acc s hpc h6 h28 h7 htl
    have hi_lt : i < 48 := by omega
    have hobl : u2SymChkLoop.res.obligs s := by
      simp only [Result.obligs, u2SymChkLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_LIMBS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc u2SymChkLoop u2IndepChkLoop (u2Sub 65 4 u2BlkChkLoop rfl (by decide)) s hpc hobl
    set s1 := u2SymChkLoop.res.st.toState s (u2SymChkLoop.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 65)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x6, .x7, .x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil u2MemNilChkLoop s _
    set limb := (topNat / 2 ^ (32 * i)) % 2 ^ 32
    have hlimb_lt : limb < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hs1_7 : s1.getReg .x7 = acc ||| BitVec.ofNat 64 limb := by
      rw [hs1, SymState.toState_getReg]; simp only [u2SymChkLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        h6, h7, BitVec.add_zero, htl ⟨i, hi_lt⟩]; rfl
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
    have hptr_next : ADDR_LIMBS + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_LIMBS + BitVec.ofNat 64 ·) (by omega)
    have hcmp : (ADDR_LIMBS + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_LIMBS + 384#64) = decide (i + 1 < 48) := by
      rw [hptr_next, bv_ult_eq]; simp only [ADDR_LIMBS, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 48 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 69) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymChkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h28, hcmp, show ¬ (i + 1 < 48) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [u2SymChkLoop.res]) (by simp [u2SymChkLoop.res]), hs1_pc, ?_, hreg, hmem⟩
      rw [hs1_7, hor0]; constructor
      · rintro ⟨ha, hl⟩; refine ⟨ha, fun k hk => ?_⟩
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩
    | succ m' =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 65) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymChkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h28, hcmp, show i + 1 < 48 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht7, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) (acc ||| BitVec.ofNat 64 limb) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [u2SymChkLoop.res, RegFile.get, E.eval, BinOp.eval, h6, hptr_next])
          (by rw [hreg .x28 (by decide), h28]) hs1_7 (fun k => by rw [hmem]; exact htl k)
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [u2SymChkLoop.res]; omega) (by simp [u2SymChkLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem a)⟩
      rw [ht7, hor0]; constructor
      · rintro ⟨⟨ha, hl⟩, hall⟩; refine ⟨ha, fun k hk => ?_⟩
        by_cases hgt : i + 1 ≤ k.val
        · exact hall k hgt
        · have hkeq : k.val = i := by omega
          rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩, fun k hk => hall k (by omega)⟩

private theorem u2_topNat_lt_pow224_iff (topNat : Nat) (htop : topNat < 2 ^ 1536) :
    (∀ k : Fin 48, 7 ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ topNat < 2 ^ 224 := by
  constructor
  · intro hall
    have hge : ∀ m, m ≤ 41 → topNat / 2 ^ (32 * (48 - m)) = 0 := by
      intro m; induction m with
      | zero => intro _; exact Nat.div_eq_of_lt htop
      | succ m' ih =>
        intro hm
        have hprev := ih (by omega)
        set k := 48 - (m' + 1)
        have hk7 : 7 ≤ k := by omega
        have hk48 : k < 48 := by omega
        have hmod0 : (topNat / 2 ^ (32 * k)) % 2 ^ 32 = 0 := hall ⟨k, hk48⟩ hk7
        have hdiv0 : (topNat / 2 ^ (32 * k)) / 2 ^ 32 = 0 := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * k + 32 = 32 * (48 - m') by omega]; exact hprev
        have hd := Nat.div_add_mod (topNat / 2 ^ (32 * k)) (2 ^ 32)
        rw [hdiv0, hmod0] at hd; omega
    have h7 := hge 41 le_rfl
    by_contra h
    have hge1 : 1 ≤ topNat / 2 ^ 224 := Nat.div_pos (by omega) (by positivity)
    simp only [show 32 * (48 - 41) = 224 by decide] at h7; omega
  · intro hlt k hk
    have hpow : 2 ^ 224 ≤ 2 ^ (32 * k.val) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)]; simp

private theorem u2_topNat_lt_pow204_iff (topNat : Nat) (htop : topNat < 2 ^ 1536) :
    (((topNat / 2 ^ (32 * 6)) % 2 ^ 32) / 2 ^ 12 = 0 ∧
      ∀ k : Fin 48, 7 ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ topNat < 2 ^ 204 := by
  rw [u2_topNat_lt_pow224_iff topNat htop]
  constructor
  · rintro ⟨h6, h224⟩
    have hq : topNat / 2 ^ 192 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h224)
    rw [show 32 * 6 = 192 by decide, Nat.mod_eq_of_lt hq, Nat.div_div_eq_div_mul, ← pow_add] at h6
    by_contra h
    have : 1 ≤ topNat / 2 ^ (192 + 12) := Nat.div_pos (by omega) (by positivity)
    omega
  · intro h
    refine ⟨?_, lt_of_lt_of_le h (by decide)⟩
    have hq : topNat / 2 ^ 192 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega)
    rw [show 32 * 6 = 192 by decide, Nat.mod_eq_of_lt hq, Nat.div_div_eq_div_mul, ← pow_add]
    exact Nat.div_eq_of_lt h

theorem u2_tail_lt_limit_iff (tailNat : Nat) :
    tailNat / 155 ^ 177 / 106964 < 2 ^ 204 ↔ tailNat < TAIL_LIMIT := by
  have hlim : TAIL_LIMIT = 2 ^ 204 * (155 ^ 177 * 106964) := by
    unfold TAIL_LIMIT N_NODES CTR_HI_RADIX TOP_BITS; ring
  rw [Nat.div_div_eq_div_mul, hlim, Nat.div_lt_iff_lt_mul (by positivity)]

theorem u2_const_D : (16579420 : Nat) = 155 * 106964 := by norm_num

/-- Phase 1 of `unpack_sig2` (`[0..69]`): loads the 48 tail limbs, writes the raw radix-155 symbol of every node
    to `ADDR_NARR + 32k + 16`, `ctrHi` to `x20`, the `topBits` limbs to `ADDR_LIMBS`, and checks `validTail`. -/
theorem u2_phase1_tail (s : MachineState) (hpc : s.pc = VF_U2_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) :
    ∃ st cyc t,
      st ≤ 21107 ∧ cyc ≤ 35129 ∧
      Steps verifyImage s st cyc t ∧
      t.getReg .x2 = U2_SP_FRAME ∧
      t.getMem U2_SP_FRAME = s.getReg .x1 ∧
      t.getMem (U2_SP_FRAME + 8#64) = s.getReg .x8 ∧
      t.getMem (U2_SP_FRAME + 16#64) = s.getReg .x9 ∧
      t.getMem (U2_SP_FRAME + 24#64) = s.getReg .x18 ∧
      t.getMem (U2_SP_FRAME + 32#64) = s.getReg .x19 ∧
      t.getMem (U2_SP_FRAME + 40#64) = s.getReg .x20 ∧
      t.getMem (U2_SP_FRAME + 48#64) = s.getReg .x21 ∧
      t.pc = (if u2TailNat raw < TAIL_LIMIT then VF_U2_BASE + BitVec.ofNat 64 (4 * 70)
              else VF_U2_BASE + BitVec.ofNat 64 (4 * 247)) ∧
      (u2TailNat raw < TAIL_LIMIT →
        DivLimbsHold t (u2TailNat raw / 155 ^ 177 / 106964) ∧
        t.getReg .x20 = BitVec.ofNat 64 ((u2TailNat raw / 155 ^ 177) % 106964) ∧
        t.getReg .x5 = ADDR_LIMBS ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            BitVec.ofNat 64 ((u2TailNat raw / 155 ^ k.val) % 155))) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (U2_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  set tailNat := u2TailNat raw with htailNat
  have htail_lt : tailNat < 2 ^ 1512 := (raw.extractLsb' 21296 1512).isLt
  have htail_lt' : tailNat < 2 ^ 1536 := lt_trans htail_lt (by decide)
  -- Prologue `[0..13]`
  have hsubPro := CodeAt.sub codeAt_VF_unpack_sig2 0 14 (by decide)
  have hoblPro : u2SymPro.res.obligs s := by
    simp only [Result.obligs, u2SymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    decide
  have hstPro := symRun_reloc u2SymPro u2IndepPro (by simpa [u2BlkPro] using hsubPro) s hpc hoblPro
  set s1 := u2SymPro.res.st.toState s (u2SymPro.res.pc.eval s + (VF_U2_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 14) := by
    rw [hs1, SymState.toState_pc]; simp only [u2SymPro.res, E.eval]; decide
  have hregPro : RegsPreserved [.x2, .x8, .x9, .x18, .x19] s s1 := SymState.regsPreserved (by decide) s _
  have hmemPro : MemEqOutside [(U2_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (U2_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [u2SymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq
       subst heq; revert h0; decide)
  have hs1_2 : s1.getReg .x2 = U2_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp [u2SymPro.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have hs1_sp :
      s1.getMem U2_SP_FRAME = s.getReg .x1 ∧
      s1.getMem (U2_SP_FRAME + 8#64) = s.getReg .x8 ∧
      s1.getMem (U2_SP_FRAME + 16#64) = s.getReg .x9 ∧
      s1.getMem (U2_SP_FRAME + 24#64) = s.getReg .x18 ∧
      s1.getMem (U2_SP_FRAME + 32#64) = s.getReg .x19 ∧
      s1.getMem (U2_SP_FRAME + 40#64) = s.getReg .x20 ∧
      s1.getMem (U2_SP_FRAME + 48#64) = s.getReg .x21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hs1, SymState.toState_getMem]; simp [u2SymPro.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, U2_SP_FRAME, DATA_BASE])
  have hraw1 : readBuffer s1 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hb : s1.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmemPro.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          simp only [U2_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
    rw [hb]
  -- `u2_tail_load` `[14..21]` (limbs 0..46)
  obtain ⟨s2, hstTL, hs2_pc, hs2_8, hs2_9, hs2_tl, hregTL, hmemTL⟩ :=
    u2_tail_load_loop raw 47 0 (by decide) (by decide) s1 hs1_pc hraw1
      (by rw [hs1, SymState.toState_getReg]; simp [u2SymPro.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [u2SymPro.res, RegFile.get, E.eval, BinOp.eval, ADDR_LIMBS])
      (by rw [hs1, SymState.toState_getReg]; simp [u2SymPro.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [u2SymPro.res, RegFile.get, E.eval])
  -- `[22..23]` + `jal load_le_bytes(1)` `[24]`: limb 47 (`raw[2850]`)
  have hstT1 := symRun_reloc u2SymTL36Pre u2IndepTL36Pre (u2Sub 22 2 u2BlkTL36Pre rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, u2SymTL36Pre.res, Oblig.all])
  set s2a := u2SymTL36Pre.res.st.toState s2 (u2SymTL36Pre.res.pc.eval s2 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs2a
  have hs2a_pc : s2a.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 24) := by
    rw [hs2a, SymState.toState_pc]; simp only [u2SymTL36Pre.res, E.eval]; decide
  have hregT1 : RegsPreserved [.x10, .x11] s2 s2a := SymState.regsPreserved (by decide) s2 _
  have hmemT1 : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil u2MemNilTL36Pre s2 _
  have hfJ36 : fetch verifyImage s2a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3268)))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 24 0xb3cff0ef#32 rfl s2a hs2a_pc]; rfl
  have hstJ36 := Steps.of_jal_ra hfJ36
  set s2b := (s2a.setReg .x1 (s2a.pc + 4#64)).setPC (s2a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3268))) with hs2b
  have hs2b_pc : s2b.pc = 0x167c#64 := by change s2a.pc + _ = _; rw [hs2a_pc]; decide
  have hs2b_ra : s2b.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 25) := by rw [hs2b, jal_getReg_x1, hs2a_pc]; decide
  obtain ⟨s2c, hstL36, hs2c_pc, hs2c_10, hregL36, hmemL36⟩ :=
    loadLeBytes_spec codeAt_VF_load_le_bytes s2b hs2b_pc (BitVec.ofNat 64 (80 + 2662 + 4 * 47)) 1
      (by decide) (by decide) (by simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
      (by rw [hs2b, jal_getReg_ne _ _ _ (by decide), hs2a, SymState.toState_getReg]
          simp [u2SymTL36Pre.res, RegFile.get, E.eval, BinOp.eval, hs2_8])
      (by rw [hs2b, jal_getReg_ne _ _ _ (by decide), hs2a, SymState.toState_getReg]
          simp [u2SymTL36Pre.res, RegFile.get, E.eval])
  rw [hs2b_ra] at hs2c_pc
  have hs2c_pc' : s2c.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 25) := by rw [hs2c_pc]; decide
  have hmem12c : ∀ a, s2c.getMem a = s2.getMem a := fun a => by rw [hmemL36, hs2b, jal_getMem, hmemT1]
  have hraw2 : readBuffer s2 80 SIG_BYTES = raw := by
    rw [← hraw1]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [hmemTL.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
      (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
        simp only [ADDR_LIMBS, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
  have hs2c_val : s2c.getReg .x10 = BitVec.ofNat 64 ((tailNat / 2 ^ (32 * 47)) % 2 ^ 32) := by
    rw [hs2c_10]
    have hrb : readBuffer s2b (BitVec.ofNat 64 (80 + 2662 + 4 * 47)).toNat 1 = raw.extractLsb' (8 * (2662 + 4 * 47)) (8 * 1) := by
      rw [bv_ofNat_toNat_of_lt (by omega), show 80 + 2662 + 4 * 47 = 80 + (2662 + 4 * 47) by omega]
      exact u2_readBuffer_of_bytes s2b s2 raw hraw2 _ 1 (by unfold SIG_BYTES; omega) (fun k _ => by
        unfold MachineState.getByte; rw [hs2b, jal_getMem, hmemT1])
    rw [hrb]; apply congrArg (BitVec.ofNat 64)
    have hex : raw.extractLsb' (8 * (2662 + 4 * 47)) (8 * 1) = (raw.extractLsb' 21296 1512).extractLsb' 1504 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 1504 + b < 1512 by omega, show 21296 + (1504 + b) = 8 * (2662 + 4 * 47) + b by omega]
    rw [hex, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show 32 * 47 = 1504 by decide]
    have hlt : tailNat / 2 ^ 1504 < 2 ^ 8 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact htail_lt)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (lt_trans hlt (by decide))]
  -- `[25..32]`: store limb 47, `s3 = 155^4`, group-loop init
  have hs2c_9 : s2c.getReg .x9 = ADDR_LIMBS + BitVec.ofNat 64 (8 * 47) := by
    rw [hregL36 .x9 (by decide), hs2b, jal_getReg_ne _ _ _ (by decide), hregT1 .x9 (by decide), hs2_9]
  have hoblT2 : u2SymTL36Post.res.obligs s2c := by
    simp only [Result.obligs, u2SymTL36Post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2c_9, BitVec.add_zero]
    decide
  have hstT2 := symRun_reloc u2SymTL36Post u2IndepTL36Post (u2Sub 25 8 u2BlkTL36Post rfl (by decide)) s2c hs2c_pc' hoblT2
  set s3 := u2SymTL36Post.res.st.toState s2c (u2SymTL36Post.res.pc.eval s2c + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 33) := by
    rw [hs3, SymState.toState_pc]; simp only [u2SymTL36Post.res, E.eval]; decide
  have hregT2 : RegsPreserved [.x8, .x9, .x18, .x19] s2c s3 := SymState.regsPreserved (by decide) s2c _
  have hmemT2 : ∀ a, a ≠ ADDR_LIMBS + BitVec.ofNat 64 (8 * 47) → s3.getMem a = s2c.getMem a := fun a ha => by
    rw [hs3, SymState.toState_getMem]
    simp only [u2SymTL36Post.res, memEval, Addr.eval, E.eval, hs2c_9, BitVec.add_zero, if_neg ha]
  have hs3_47 : s3.getMem (ADDR_LIMBS + BitVec.ofNat 64 (8 * 47)) = BitVec.ofNat 64 ((tailNat / 2 ^ (32 * 47)) % 2 ^ 32) := by
    rw [hs3, SymState.toState_getMem]
    simp only [u2SymTL36Post.res, memEval, Addr.eval, E.eval, hs2c_9, BitVec.add_zero, ↓reduceIte, hs2c_val]
  have hs3_tl : DivLimbsHold s3 (tailNat / 155 ^ (4 * 0)) := by
    intro k
    rw [show tailNat / 155 ^ (4 * 0) = tailNat by simp]
    by_cases hk : k.val < 47
    · rw [hmemT2 _ (fun heq => by
          have := congrArg BitVec.toNat heq; simp only [ADDR_LIMBS, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
        hmem12c]
      exact hs2_tl k (Nat.zero_le _) hk
    · have hk47 : k.val = 47 := by have := k.isLt; omega
      rw [hk47]; exact hs3_47
  -- `u2_grp` `[33..45]`
  obtain ⟨s4, hstG, hs4_pc, hs4_18, hs4_tl, hs4_q, hregG, hmemG⟩ :=
    u2_grp_loop tailNat htail_lt' 44 0 (by decide) (by decide) s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp [u2SymTL36Post.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [u2SymTL36Post.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [u2SymTL36Post.res, RegFile.get, E.eval, ADDR_NARR])
      (by rw [hs3, SymState.toState_getReg]; simp [u2SymTL36Post.res, RegFile.get, E.eval, BinOp.eval])
      hs3_tl
  -- `[46..47]` + `divmod(155 * 106964)` `[48]` + `[49..51]` + `u2_inner1` `[52..57]`
  have hstFP := symRun_reloc u2SymFPre u2IndepFPre (u2Sub 46 2 u2BlkFPre rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, u2SymFPre.res, Oblig.all])
  set s4a := u2SymFPre.res.st.toState s4 (u2SymFPre.res.pc.eval s4 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 46)) - 0x1000#64)) with hs4a
  have hs4a_pc : s4a.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 48) := by
    rw [hs4a, SymState.toState_pc]; simp only [u2SymFPre.res, E.eval]; decide
  have hregFP : RegsPreserved [.x10] s4 s4a := SymState.regsPreserved (by decide) s4 _
  have hmemFP : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil u2MemNilFPre s4 _
  have hfJF : fetch verifyImage s4a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3508)))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 48 0xa4cff0ef#32 rfl s4a hs4a_pc]; rfl
  have hstJF := Steps.of_jal_ra hfJF
  set s4b := (s4a.setReg .x1 (s4a.pc + 4#64)).setPC (s4a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3508))) with hs4b
  have hs4b_pc : s4b.pc = 0x15ec#64 := by change s4a.pc + _ = _; rw [hs4a_pc]; decide
  have hs4b_ra : s4b.getReg .x1 = VF_U2_BASE + BitVec.ofNat 64 (4 * 49) := by rw [hs4b, jal_getReg_x1, hs4a_pc]; decide
  obtain ⟨s5, hstDMF, hs5_pc, hs5_10, hs5_tl, hregDMF, hmemDMF⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s4b hs4b_pc (tailNat / 155 ^ 176) 16579420
      (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt') (by decide) (by decide)
      (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]
          simp only [u2SymFPre.res, RegFile.get, E.eval, BinOp.eval])
      (fun k => by rw [hs4b, jal_getMem, hmemFP]; exact hs4_tl k)
  rw [hs4b_ra] at hs5_pc
  have hs5_pc' : s5.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 49) := by rw [hs5_pc]; decide
  have hstFM := symRun_reloc u2SymFMid u2IndepFMid (u2Sub 49 3 u2BlkFMid rfl (by decide)) s5 hs5_pc'
    (by simp [Result.obligs, u2SymFMid.res, Oblig.all])
  set s5a := u2SymFMid.res.st.toState s5 (u2SymFMid.res.pc.eval s5 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs5a
  have hs5a_pc : s5a.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 52) := by
    rw [hs5a, SymState.toState_pc]; simp only [u2SymFMid.res, E.eval]; decide
  have hregFM : RegsPreserved [.x5, .x6, .x7] s5 s5a := SymState.regsPreserved (by decide) s5 _
  have hmemFM : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil u2MemNilFMid s5 _
  set fVal := (tailNat / 155 ^ 176) % 16579420
  have hf_lt : fVal < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s6, hstF4, hs6_pc, hs6_10, _, hs6_q, hregF4, hmemF4⟩ :=
    u2_inner_loop 52 u2Inner1CodeEq (by decide) 176 1 (by decide) (by decide)
      1 0 fVal (by decide) (by decide) hf_lt s5a hs5a_pc
      (by rw [hregFM .x10 (by decide), hs5_10])
      (by rw [hregFM .x18 (by decide), hregDMF .x18 (by decide), hs4b, jal_getReg_ne _ _ _ (by decide),
            hregFP .x18 (by decide), hs4_18])
      (by rw [hs5a, SymState.toState_getReg]; simp [u2SymFMid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [u2SymFMid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [u2SymFMid.res, RegFile.get, E.eval])
  -- `[58..64]` (`s4 = ctrHi` + check init) + `u2_chk_top` `[65..68]` + `[69]` branch
  set topNat := tailNat / 155 ^ 177 / 106964 with htopNat
  have htop_eq : tailNat / 155 ^ 176 / 16579420 = topNat := by
    rw [htopNat]; simp only [Nat.div_div_eq_div_mul]
    rw [u2_const_D, ← mul_assoc, ← pow_succ]
  have htop_lt : topNat < 2 ^ 1536 := lt_of_le_of_lt (Nat.div_le_self _ _)
    (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt')
  have hs6_tl : DivLimbsHold s6 topNat := fun k => by
    rw [hmemF4 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; right
      have := k.isLt; simp only [ADDR_LIMBS, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmemFM, ← htop_eq]
    exact hs5_tl k
  have hstCI := symRun_reloc u2SymChkInit u2IndepChkInit (u2Sub 58 7 u2BlkChkInit rfl (by decide)) s6 hs6_pc
    (by simp [Result.obligs, u2SymChkInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
  set s7 := u2SymChkInit.res.st.toState s6 (u2SymChkInit.res.pc.eval s6 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 58)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 65) := by
    rw [hs7, SymState.toState_pc]; simp only [u2SymChkInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x5, .x6, .x7, .x20, .x28] s6 s7 := SymState.regsPreserved (by decide) s6 _
  have hmemCI : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil u2MemNilChkInit s6 _
  have hl6 : s6.getMem 0x3830#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 6)) % 2 ^ 32) := hs6_tl ⟨6, by decide⟩
  have hs7_7 : s7.getReg .x7 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 6)) % 2 ^ 32) >>> 12 := by
    rw [hs7, SymState.toState_getReg]
    simp only [u2SymChkInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hl6]; rfl
  obtain ⟨s8, hstChk, hs8_pc, hs8_7, hregChk, hmemChk⟩ :=
    u2_chk_top_loop topNat 41 7 (by decide) (by decide) _ s7 hs7_pc
      (by rw [hs7, SymState.toState_getReg]; simp [u2SymChkInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_LIMBS])
      (by rw [hs7, SymState.toState_getReg]; simp [u2SymChkInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_LIMBS])
      hs7_7 (fun k => by rw [hmemCI]; exact hs6_tl k)
  have hstBr := symRun_reloc u2SymChkBr u2IndepChkBr (u2Sub 69 1 u2BlkChkBr rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, u2SymChkBr.res, Oblig.all])
  set s9 := u2SymChkBr.res.st.toState s8 (u2SymChkBr.res.pc.eval s8 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 69)) - 0x1000#64)) with hs9
  have hregBr : RegsPreserved [] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemBr : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil u2MemNilChkBr s8 _
  have hacc0 : (BitVec.ofNat 64 ((topNat / 2 ^ (32 * 6)) % 2 ^ 32) >>> 12 = 0#64) ↔
      ((topNat / 2 ^ (32 * 6)) % 2 ^ 32) / 2 ^ 12 = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
        Nat.shiftRight_eq_div_pow] at this
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
        Nat.shiftRight_eq_div_pow, h]; rfl
  have hvalid_iff : s8.getReg .x7 = 0#64 ↔ tailNat < TAIL_LIMIT := by
    rw [hs8_7, hacc0, u2_topNat_lt_pow204_iff topNat htop_lt, htopNat, u2_tail_lt_limit_iff]
  have hs9_pc : s9.pc = if tailNat < TAIL_LIMIT then VF_U2_BASE + BitVec.ofNat 64 (4 * 70)
                        else VF_U2_BASE + BitVec.ofNat 64 (4 * 247) := by
    rw [hs9, SymState.toState_pc]; simp only [u2SymChkBr.res, E.eval, CmpOp.eval]
    by_cases hval : tailNat < TAIL_LIMIT
    · have h0 : s8.getReg .x7 = 0#64 := hvalid_iff.mpr hval
      simp only [hval, ↓reduceIte, h0, bne_self_eq_false, Bool.false_eq_true]; decide
    · have hne : s8.getReg .x7 ≠ 0#64 := fun h => hval (hvalid_iff.mp h)
      have hbne : (s8.getReg .x7 != 0#64) = true := bne_iff_ne.mpr hne
      simp only [hval, ↓reduceIte, hbne]; decide
  -- frames
  have hmem19 : MemEqOutside [(ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384),
                              (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES)] s1 s9 := by
    intro a ha
    have h0 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    rw [hmemBr, hmemChk, hmemCI,
      hmemF4 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        exact h1.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
          (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemFM, hmemDMF a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs4b, jal_getMem, hmemFP,
      hmemG a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · exact h0
        · exact h1.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemT2 a (fun heq => by subst heq; simp only [ADDR_LIMBS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega),
      hmem12c, hmemTL a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using h0)]
  have hmem19_sp : ∀ off : Nat, off ≤ 48 → s9.getMem (U2_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (U2_SP_FRAME + BitVec.ofNat 64 off) :=
    fun off hoff => hmem19 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; simp only [U2_SP_FRAME, ADDR_LIMBS, ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hreg19 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30] s1 s9 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregBr r (by simp),
      hregChk r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregF4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregFM r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregDMF r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs4b, jal_getReg_ne _ _ _ hr1,
      hregFP r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregG r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregT2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregL36 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs2b, jal_getReg_ne _ _ _ hr1,
      hregT1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  refine ⟨_, _, s9,
    by simp only [u2SymPro.res, u2SymTL36Pre.res, u2SymTL36Post.res, u2SymFPre.res, u2SymFMid.res, u2SymChkInit.res, u2SymChkBr.res]; omega,
    by simp only [u2SymPro.res, u2SymTL36Pre.res, u2SymTL36Post.res, u2SymFPre.res, u2SymFMid.res, u2SymChkInit.res, u2SymChkBr.res]; omega,
    ((((((((((((((hstPro.trans hstTL).trans hstT1).trans hstJ36).trans hstL36).trans hstT2).trans hstG).trans hstFP).trans hstJF).trans hstDMF).trans hstFM).trans hstF4).trans hstCI).trans hstChk).trans hstBr),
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
    refine ⟨fun k => by rw [hmemBr, hmemChk, hmemCI]; exact hs6_tl k, ?_,
      by rw [hregBr .x5 (by decide), hregChk .x5 (by decide), hs7, SymState.toState_getReg]
         simp [u2SymChkInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_LIMBS], ?_⟩
    · rw [hregBr .x20 (by decide), hregChk .x20 (by decide), hs7, SymState.toState_getReg]
      simp only [u2SymChkInit.res, RegFile.get, E.eval, hs6_10]
      apply congrArg (BitVec.ofNat 64)
      show (tailNat / 155 ^ 176) % 16579420 / 155 ^ 1 = _
      rw [pow_one, u2_const_D, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_succ]
    · intro k
      rw [hmemBr, hmemChk, hmemCI]
      by_cases h176 : k.val < 176
      · rw [hmemF4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemFM, hmemDMF _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_LIMBS, ADDR_NARR, BitVec.toNat_add]; omega),
          hs4b, jal_getMem, hmemFP, hs4_q k.val (Nat.zero_le _) h176]
      · have hk1 : k.val - 176 < 1 := by have := k.isLt; unfold N_NODES at this; omega
        have h1 := hs6_q (k.val - 176) hk1
        simp only [Nat.add_zero, show 176 + (k.val - 176) = k.val by omega] at h1
        rw [h1]; apply congrArg (BitVec.ofNat 64)
        show (tailNat / 155 ^ 176) % 16579420 / 155 ^ (k.val - 176) % 155 = _
        rw [u2_mod_digit _ 16579420 155 (k.val - 176) 106964 (by decide)
          (by rw [show k.val - 176 + 1 = 1 by omega]; norm_num),
          Nat.div_div_eq_div_mul, ← pow_add, show 176 + (k.val - 176) = k.val by omega]
  · intro r hr
    rw [hreg19 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregPro r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_LIMBS.toNat, ADDR_LIMBS.toNat + 384) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    have h2 := ha (U2_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [hmem19 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> omega),
      hmemPro a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]

/-! ### Phase 2 (`[70..143]`): `topBits` fields, `ADDR_MIDBUF`, chain-loop setup -/

/-- `allMid = mid3 ++ midLo` (`475` bits; `midLo` = sig bytes `2603..2661`, `mid3` = `topBits[201..203]`) of a raw
    signature, exactly as in `decodeSig`. -/
def u2AllMid (raw : Bytes SIG_BYTES) : BitVec 475 :=
  (BitVec.ofNat TOP_BITS (u2TailNat raw / 155 ^ 177 / 106964)).extractLsb' 201 3 ++ raw.extractLsb' 20824 472

/-- `ADDR_MIDBUF[0..112)` holds the bytes of `M` (zero-extended to `112` bytes). -/
def MidBuf112Holds (s : MachineState) (M : BitVec 475) : Prop :=
  ∀ i : Nat, i < 112 → s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = (M.zeroExtend 896).extractLsb' (8 * i) 8

private theorem u2_mid_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 14) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 123) →
      s.getReg .x5 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_MIDBUF + 112#64 →
      ∃ t,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 126) ∧
        (∀ k, i ≤ k → k < 14 → t.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 112)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6
    have hi_lt : i < 14 := by omega
    have hobl : u2SymMZLoop.res.obligs s := by
      simp only [Result.obligs, u2SymMZLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc u2SymMZLoop u2IndepMZLoop (u2Sub 123 3 u2BlkMZLoop rfl (by decide)) s hpc hobl
    set s1 := u2SymMZLoop.res.st.toState s (u2SymMZLoop.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 123)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1)) (by simp)
      simp only [u2SymMZLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_i : s1.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i)) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp [u2SymMZLoop.res, memEval, Addr.eval, E.eval, h5]
    have hptr : ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_MIDBUF + BitVec.ofNat 64 ·) (by omega)
    have hcmp : (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_MIDBUF + 112#64) = decide (i + 1 < 14) := by
      rw [hptr, bv_ult_eq]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 14 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 126) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 14) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [u2SymMZLoop.res]) (by simp [u2SymMZLoop.res]), hs1_pc, ?_, hreg,
        by simpa [show 8 * (i + 1) = 112 by omega] using hmem⟩
      · intro k hk1 hk2
        have hkeq : k = i := by omega
        rw [hkeq]; exact hs1_i
    | succ m' =>
      have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 123) := by
        rw [hs1, SymState.toState_pc]; simp only [u2SymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 14 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [u2SymMZLoop.res, RegFile.get, E.eval, BinOp.eval, h5, hptr])
          (by rw [hreg .x6 (by decide), h6])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [u2SymMZLoop.res]; omega) (by simp [u2SymMZLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : i + 1 ≤ k
        · exact htz k hgt hk2
        · have hkeq : k = i := by omega
          rw [hkeq, hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hs1_i
      · refine (hmem.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 112) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 112) (by simp); omega

private theorem u2_mid_copy_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 59) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 132) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x5 = BitVec.ofNat 64 (80 + 2603) →
      s.getReg .x6 = ADDR_MIDBUF →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = 59#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (6 * rem) t ∧
        t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 138) ∧
        (∀ j, i ≤ j → j < 59 → t.getByte (ADDR_MIDBUF + BitVec.ofNat 64 j) = raw.extractLsb' (20824 + 8 * j) 8) ∧
        (∀ a : Word, (a.toNat < ADDR_MIDBUF.toNat + i ∨ ADDR_MIDBUF.toNat + 59 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h5 h6 h7 h28
    have hi_lt : i < 59 := by omega
    have hst1 := symRun_reloc u2SymMCAddr1 u2IndepMCAddr1 (u2Sub 132 1 u2BlkMCAddr1 rfl (by decide)) s hpc
      (by simp [Result.obligs, u2SymMCAddr1.res, Oblig.all])
    set s1 := u2SymMCAddr1.res.st.toState s (u2SymMCAddr1.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 132)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 133) := by
      rw [hs1, SymState.toState_pc]; simp only [u2SymMCAddr1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil u2MemNilMCAddr1 s _
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (80 + (2603 + i)) := by
      rw [hs1, SymState.toState_getReg]; simp only [u2SymMCAddr1.res, RegFile.get, E.eval, BinOp.eval, h5, h7, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    -- [133]: `lbu x30, 0(x29)`
    have hfL : fetch verifyImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 133 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hstL := Steps.of_lbu hfL (by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega))
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 134) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    -- [134]: `add x29, x6, x7`
    have hst2 := symRun_reloc u2SymMCAddr2 u2IndepMCAddr2 (u2Sub 134 1 u2BlkMCAddr2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, u2SymMCAddr2.res, Oblig.all])
    set s3 := u2SymMCAddr2.res.st.toState s2 (u2SymMCAddr2.res.pc.eval s2 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 134)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 135) := by
      rw [hs3, SymState.toState_pc]; simp only [u2SymMCAddr2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil u2MemNilMCAddr2 s2 _
    have hs3_29 : s3.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs3, SymState.toState_getReg]; simp only [u2SymMCAddr2.res, RegFile.get, E.eval, BinOp.eval,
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
    -- [135]: `sb x30, 0(x29)`
    have hfS : fetch verifyImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 135 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hstS := Steps.of_sb hfS (by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by simp [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add]; omega) (by omega))
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) (BitVec.truncate 8 (s3.getReg .x30))).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 136) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    -- [136..138]: `addi x7, x7, 1; bltu x7, x28, u2_mid_copy`
    have hstP := symRun_reloc u2SymMCPost u2IndepMCPost (u2Sub 136 2 u2BlkMCPost rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, u2SymMCPost.res, Oblig.all])
    set s5 := u2SymMCPost.res.st.toState s4 (u2SymMCPost.res.pc.eval s4 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 136)) - 0x1000#64)) with hs5
    have hregP : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmemP : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil u2MemNilMCPost s4 _
    have hreg05 : RegsPreserved [.x7, .x29, .x30] s s5 := fun r hr => by
      have hr30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, MachineState.getReg_setPC,
        getReg_setByte, hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr30.symm, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x7 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs4_28 : s4.getReg .x28 = 59#64 := by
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
    have hmem05 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112)] s s5 := fun a ha => by
      have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112) (by simp)
      rw [hmemP, hs4, MachineState.getMem_setPC]
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getMem_setByte_ne _ _ _ _
        (fun heq => by have := congrArg BitVec.toNat heq; rw [alignToDword_toNat] at this; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
        hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 59#64 = decide (i + 1 < 59) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst05 : Steps verifyImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hstP)
        (by simp [u2SymMCAddr1.res, u2SymMCAddr2.res, u2SymMCPost.res])
        (by simp [u2SymMCAddr1.res, u2SymMCAddr2.res, u2SymMCPost.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 138) := by
        rw [hs5, SymState.toState_pc]; simp only [u2SymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 59) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro j hj1 hj2
        have hjeq : j = i := by omega
        rw [hjeq]; exact hs5_bi
      · intro a ha; apply hs5_bne; intro heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at ha this; omega
    | succ m' =>
      have hs5_pc : s5.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 132) := by
        rw [hs5, SymState.toState_pc]; simp only [u2SymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 59 by omega, decide_true, ↓reduceIte]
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
          (by rw [hs5, SymState.toState_getReg]; simp only [u2SymMCPost.res, RegFile.get, E.eval, BinOp.eval, hs4_7, bv_ofNat_add])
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

theorem u2_word_of_limbs (topNat : Nat) (htop : topNat < 2 ^ TOP_BITS) (w : Nat) (_hw : w < 3) :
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

/-- `(h <<< k) ||| a` for a `k`-bit `a` is the zero-extension of the `n`-bit value `a + 2^k * h`. -/
theorem u2_or_shl (h : Nat) (a : Word) (k n : Nat) (hk : k ≤ 64) (ha : a.toNat < 2 ^ k)
    (hval : a.toNat + 2 ^ k * h < 2 ^ n) (hn : n ≤ 64) :
    (BitVec.ofNat 64 h <<< k) ||| a = (BitVec.ofNat n (a.toNat + 2 ^ k * h)).zeroExtend 64 := by
  have hn64 : a.toNat + 2 ^ k * h < 2 ^ 64 := lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) hn)
  have hh : h < 2 ^ 64 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : h ≤ 2 ^ k * h := Nat.le_mul_of_pos_left h (by omega)
    omega
  rw [BitVec.or_comm, bv_or_shift_eq_add_bv a (BitVec.ofNat 64 h) k ha hk
    (by rw [bv_ofNat_toNat_of_lt hh]; rw [mul_comm]; exact lt_of_le_of_lt (Nat.le_add_left _ _) hn64)]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt hh, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hval, Nat.mod_eq_of_lt hn64, mul_comm h, Nat.mod_eq_of_lt hn64]

theorem u2_ctr3_eq (top : BitVec TOP_BITS) :
    (top.extractLsb' 128 64 >>> 55) ||| ((top.extractLsb' 192 64 &&& 511#64) <<< 9) =
      (top.extractLsb' 183 18).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  by_cases h3 : b < 9
  · simp [h3, show 55 + b < 64 by omega, show b < 18 by omega, show 128 + (55 + b) = 183 + b by omega]
  · by_cases h21 : b < 18
    · have h511 : (511#64 : Word).getLsbD (b - 9) = true := by
        rw [show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl, BitVec.getLsbD_ofNat]
        simp only [show b - 9 < 64 by omega, decide_true, Bool.true_and]
        rw [Nat.testBit_two_pow_sub_one]; simp; omega
      simp [h3, h21, show ¬ (55 + b < 64) by omega, show b - 9 < 64 by omega, show 192 + (b - 9) = 183 + b by omega, h511]
    · have h511 : (511#64 : Word).getLsbD (b - 9) = false :=
        u2_bv_mask_getLsbD_false 511 9 (b - 9) (by decide) (by omega)
      have h511' : (511#64 : Word)[b - 9]'(by omega) = false := by rw [← BitVec.getLsbD_eq_getElem]; exact h511
      simp [h3, h21, show ¬ (55 + b < 64) by omega, show b - 9 < 64 by omega, h511, h511']

theorem u2_mid6_eq (top : BitVec TOP_BITS) :
    top.extractLsb' 192 64 >>> 9 = (top.extractLsb' 201 3).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    hb, decide_true, Bool.true_and]
  by_cases h6 : b < 3
  · simp [h6, show 9 + b < 64 by omega, show 192 + (9 + b) = 201 + b by omega]
  · by_cases h55 : 9 + b < 64
    · have hf : top.getLsbD (192 + (9 + b)) = false := BitVec.getLsbD_of_ge _ _ (by unfold TOP_BITS; omega)
      simp [h6, h55, hf]
    · simp [h6, h55]

theorem u2_field_eq (top : BitVec TOP_BITS) (l r f : Nat) (hl : l < 64) (hr : r < 64) (hf : f + l + (64 - r) = 64) (hrl : l ≤ r) :
    (top.extractLsb' 128 64 <<< l) >>> r = (top.extractLsb' (128 + (r - l)) (64 - r)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  by_cases hw : b < 64 - r
  · simp [hw, show r + b < 64 by omega, show ¬ (r + b < l) by omega, show r + b - l < 64 by omega,
      show 128 + (r + b - l) = 128 + (r - l) + b by omega]
  · simp [hw, show ¬ (r + b < 64) by omega]

theorem u2_bit_eq (top : BitVec TOP_BITS) (k : Nat) (hk : k < 64) :
    (top.extractLsb' 128 64 >>> k) &&& 1#64 = (top.extractLsb' (128 + k) 1).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  cases b with
  | zero => simp [hk]
  | succ b' =>
    have h1 : (1#64 : Word).getLsbD (b' + 1) = false := u2_bv_mask_getLsbD_false 1 1 (b' + 1) (by decide) (by omega)
    simp [h1]

theorem u2_field_eq' (top : BitVec TOP_BITS) (l r p w : Nat) (hl : l < 64) (hr : r < 64) (hrl : l ≤ r)
    (hp : p = 128 + (r - l)) (hw : w = 64 - r) :
    (top.extractLsb' 128 64 <<< l) >>> r = (top.extractLsb' p w).zeroExtend 64 := by
  subst hp hw; exact u2_field_eq top l r (r - l) hl hr (by omega) hrl

theorem u2_zext_toNat {w : Nat} (x : BitVec w) (hw : w ≤ 64) : (x.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hw))

private theorem u2_shamt (k : Nat) (hk : k < 64) : (BitVec.ofNat 64 k).toNat % 64 = k := by
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

/-- Phase 2 of `unpack_sig2` (`[70..143]`): `ADDR_SALT`, `ADDR_CTRS`, `ADDR_MIDBUF[0..112)`, chain-loop setup. -/
theorem u2_phase2_top_mid (s : MachineState) (hpc : s.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 70))
    (raw : Bytes SIG_BYTES) (hraw : readBuffer s 80 SIG_BYTES = raw)
    (hvalid : u2TailNat raw < TAIL_LIMIT)
    (htl : DivLimbsHold s (u2TailNat raw / 155 ^ 177 / 106964))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ((u2TailNat raw / 155 ^ 177) % 106964))
    (h5 : s.getReg .x5 = ADDR_LIMBS) :
    ∃ st cyc t,
      st ≤ 467 ∧ cyc ≤ 485 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 144) ∧
      t.getMem ADDR_SALT = saltLo (decodeSig raw).salt ∧
      t.getMem (ADDR_SALT + 8#64) = saltHi (decodeSig raw).salt ∧
      t.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 (decodeSig raw).salt) ∧
      (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = ((decodeSig raw).ht l).ctr.zeroExtend 64) ∧
      MidBuf112Holds t (u2AllMid raw) ∧
      t.getReg .x8 = 80#64 ∧
      t.getReg .x9 = ADDR_NARR ∧
      t.getReg .x18 = 0#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 N_CHAIN ∧
      t.getReg .x20 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_CTRS.toNat + 32),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112)] s t := by
  set tailNat := u2TailNat raw with htailNat
  set topNat := tailNat / 155 ^ 177 / 106964 with htopNat
  set ctrHi := (tailNat / 155 ^ 177) % 106964 with hctrHi
  set topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat with htopBits
  have htop_lt : topNat < 2 ^ 204 := (u2_tail_lt_limit_iff tailNat).mpr hvalid
  have hctr_lt : ctrHi < 106964 := Nat.mod_lt _ (by decide)
  -- 1. Load W0..W3 (`[70..82]`)
  have htl0 : s.getMem ADDR_LIMBS = BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * 0))) % 2 ^ 32) := htl ⟨0, by decide⟩
  have htl1 : s.getMem (ADDR_LIMBS + 8#64) = BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * 0 + 1))) % 2 ^ 32) := htl ⟨1, by decide⟩
  have htl2 : s.getMem (ADDR_LIMBS + 16#64) = BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * 1))) % 2 ^ 32) := htl ⟨2, by decide⟩
  have htl3 : s.getMem (ADDR_LIMBS + 24#64) = BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * 1 + 1))) % 2 ^ 32) := htl ⟨3, by decide⟩
  have htl4 : s.getMem (ADDR_LIMBS + 32#64) = BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * 2))) % 2 ^ 32) := htl ⟨4, by decide⟩
  have htl5 : s.getMem (ADDR_LIMBS + 40#64) = BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * 2 + 1))) % 2 ^ 32) := htl ⟨5, by decide⟩
  have htl6 : s.getMem (ADDR_LIMBS + 48#64) = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 6)) % 2 ^ 32) := htl ⟨6, by decide⟩
  have hstTL := symRun_reloc u2SymTopLoad u2IndepTopLoad (u2Sub 70 13 u2BlkTopLoad rfl (by decide)) s hpc
    (by simp only [Result.obligs, u2SymTopLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5] <;> decide)
  set s1 := u2SymTopLoad.res.st.toState s (u2SymTopLoad.res.pc.eval s + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 83) := by
    rw [hs1, SymState.toState_pc]; simp only [u2SymTopLoad.res, E.eval]; decide
  have hregTL : RegsPreserved [.x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved (by decide) s _
  have hmemTL : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil u2MemNilTopLoad s _
  have hs1_W0 : s1.getReg .x6 = topBits.extractLsb' 0 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [u2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      h5, BitVec.add_zero, show (32#64 : Word).toNat % 64 = 32 from rfl, htl0, htl1]
    exact u2_word_of_limbs topNat htop_lt 0 (by decide)
  have hs1_W1 : s1.getReg .x7 = topBits.extractLsb' 64 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [u2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      h5, show (32#64 : Word).toNat % 64 = 32 from rfl, htl2, htl3]
    exact u2_word_of_limbs topNat htop_lt 1 (by decide)
  have hs1_W2 : s1.getReg .x28 = topBits.extractLsb' 128 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [u2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      h5, show (32#64 : Word).toNat % 64 = 32 from rfl, htl4, htl5]
    exact u2_word_of_limbs topNat htop_lt 2 (by decide)
  have hs1_W3 : s1.getReg .x29 = topBits.extractLsb' 192 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [u2SymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h5, htl6]
    apply BitVec.eq_of_toNat_eq
    have hdiv : topNat / 2 ^ 192 < 2 ^ 32 := by
      apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact lt_trans htop_lt (by decide)
    rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop_lt, Nat.shiftRight_eq_div_pow,
      show 32 * 6 = 192 from rfl, Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt (lt_trans hdiv (by decide))]
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 ctrHi := by rw [hregTL .x20 (by decide), h20]
  -- 2. `ADDR_SALT`, `ADDR_CTRS` (`[83..119]`)
  have hstSC := symRun_reloc u2SymSaltCtr u2IndepSaltCtr (u2Sub 83 37 u2BlkSaltCtr rfl (by decide)) s1 hs1_pc
    (by simp only [Result.obligs, u2SymSaltCtr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide)
  set s2 := u2SymSaltCtr.res.st.toState s1 (u2SymSaltCtr.res.pc.eval s1 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 83)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 120) := by
    rw [hs2, SymState.toState_pc]; simp only [u2SymSaltCtr.res, E.eval]; decide
  have hregSC : RegsPreserved [.x5, .x11, .x20, .x21, .x29, .x30, .x31] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemSC : MemEqOutside [(ADDR_SALT.toNat, ADDR_CTRS.toNat + 32)] s1 s2 := by
    rw [hs2]; apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_CTRS.toNat + 32) (by simp)
    simp only [u2SymSaltCtr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval] at heq
       have := congrArg BitVec.toNat heq; simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_ofNat] at h0 this; omega)
  have hs2_21 : s2.getReg .x21 = (topBits.extractLsb' 201 3).zeroExtend 64 := by
    rw [hs2, SymState.toState_getReg]; simp only [u2SymSaltCtr.res, RegFile.get, E.eval, BinOp.eval, hs1_W3,
      show (9#64 : Word).toNat % 64 = 9 from rfl]
    exact u2_mid6_eq topBits
  have hsalt_eq : (decodeSig raw).salt = topBits.extractLsb' 0 129 := rfl
  have hs2_salt0 : s2.getMem ADDR_SALT = saltLo (decodeSig raw).salt := by
    rw [hs2, SymState.toState_getMem]
    simp (config := { decide := true }) only [u2SymSaltCtr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_SALT, hs1_W0, ↓reduceIte]
    rw [hsalt_eq]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [saltLo, BitVec.getLsbD_extractLsb', hb, show b < 129 by omega]
  have hs2_salt1 : s2.getMem (ADDR_SALT + 8#64) = saltHi (decodeSig raw).salt := by
    rw [hs2, SymState.toState_getMem]
    simp (config := { decide := true }) only [u2SymSaltCtr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_SALT, hs1_W1, ↓reduceIte]
    rw [hsalt_eq]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [saltHi, BitVec.getLsbD_extractLsb', hb, show 64 + b < 129 by omega]
  have hs2_salt2 : s2.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 (decodeSig raw).salt) := by
    rw [hs2, SymState.toState_getMem]
    simp (config := { decide := true }) only [u2SymSaltCtr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_SALT, hs1_W2, ↓reduceIte]
    have h1 : topBits.extractLsb' 128 64 &&& 1#64 = (topBits.extractLsb' 128 1).zeroExtend 64 := by
      simpa using u2_bit_eq topBits 0 (by decide)
    have h2 : (topBits.extractLsb' 0 129).extractLsb' 128 1 = topBits.extractLsb' 128 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_extractLsb', hb, show 128 + b < 129 by omega]
    rw [h1, hsalt_eq]; unfold saltTop1; rw [h2]
    apply BitVec.eq_of_toNat_eq
    rw [u2_zext_toNat _ (by decide), bv_ofNat_toNat_of_lt (lt_trans (BitVec.isLt _) (by decide))]
  have hctr64 : ctrHi < 2 ^ 64 := by omega
  have hc0 : ((decodeSig raw).ht ⟨0, by decide⟩).ctr =
      BitVec.ofNat 23 ((topBits.extractLsb' 129 18).toNat + 2 ^ 18 * (ctrHi % 22)) := rfl
  have hc1 : ((decodeSig raw).ht ⟨1, by decide⟩).ctr =
      BitVec.ofNat 23 ((topBits.extractLsb' 147 18).toNat + 2 ^ 18 * (ctrHi / 22 % 22)) := rfl
  have hc2 : ((decodeSig raw).ht ⟨2, by decide⟩).ctr =
      BitVec.ofNat 23 ((topBits.extractLsb' 165 18).toNat + 2 ^ 18 * (ctrHi / 484 % 17)) := rfl
  have hc3 : ((decodeSig raw).ht ⟨3, by decide⟩).ctr =
      BitVec.ofNat 22 ((topBits.extractLsb' 183 18).toNat + 2 ^ 18 * (ctrHi / 8228)) := rfl
  have h484 : ctrHi / 22 / 22 = ctrHi / 484 := by rw [Nat.div_div_eq_div_mul]
  have h8228 : ctrHi / 22 / 22 / 17 = ctrHi / 8228 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hs2_ctrs : ∀ l : Fin 4, s2.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = ((decodeSig raw).ht l).ctr.zeroExtend 64 := by
    intro l; fin_cases l
    · rw [hs2, SymState.toState_getMem]
      simp (config := { decide := true }) only [u2SymSaltCtr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS, ↓reduceIte,
        hs1_W2, hs1_20, rv64_remu_ofNat ctrHi 22 hctr64 (by decide) (by decide),
        show (18#64 : Word).toNat % 64 = 18 from rfl, show (45#64 : Word).toNat % 64 = 45 from rfl,
        show (46#64 : Word).toNat % 64 = 46 from rfl]
      change _ = (((decodeSig raw).ht ⟨0, by decide⟩).ctr).zeroExtend 64
      rw [hc0, u2_field_eq' topBits 45 46 129 18 (by decide) (by decide) (by decide) rfl rfl,
        u2_or_shl _ _ 18 23 (by decide) (by rw [u2_zext_toNat _ (by decide)]; exact BitVec.isLt _)
          (by rw [u2_zext_toNat _ (by decide)]; have := (topBits.extractLsb' 129 18).isLt; have := Nat.mod_lt ctrHi (show 22 > 0 by decide); omega)
          (by decide),
        u2_zext_toNat _ (by decide)]
      all_goals rfl
    · rw [hs2, SymState.toState_getMem]
      simp (config := { decide := true }) only [u2SymSaltCtr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS, ↓reduceIte,
        hs1_W2, hs1_20, rv64_divu_ofNat ctrHi 22 hctr64 (by decide) (by decide),
        rv64_remu_ofNat (ctrHi / 22) 22 (by omega) (by decide) (by decide),
        show (18#64 : Word).toNat % 64 = 18 from rfl, show (27#64 : Word).toNat % 64 = 27 from rfl,
        show (46#64 : Word).toNat % 64 = 46 from rfl]
      change _ = (((decodeSig raw).ht ⟨1, by decide⟩).ctr).zeroExtend 64
      rw [hc1, u2_field_eq' topBits 27 46 147 18 (by decide) (by decide) (by decide) rfl rfl,
        u2_or_shl _ _ 18 23 (by decide) (by rw [u2_zext_toNat _ (by decide)]; exact BitVec.isLt _)
          (by rw [u2_zext_toNat _ (by decide)]; have := (topBits.extractLsb' 147 18).isLt; have := Nat.mod_lt (ctrHi / 22) (show 22 > 0 by decide); omega)
          (by decide),
        u2_zext_toNat _ (by decide)]
      all_goals rfl
    · rw [hs2, SymState.toState_getMem]
      simp (config := { decide := true }) only [u2SymSaltCtr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS, ↓reduceIte,
        hs1_W2, hs1_20, rv64_divu_ofNat ctrHi 22 hctr64 (by decide) (by decide),
        rv64_divu_ofNat (ctrHi / 22) 22 (by omega) (by decide) (by decide),
        rv64_remu_ofNat (ctrHi / 22 / 22) 17 (by omega) (by decide) (by decide),
        show (18#64 : Word).toNat % 64 = 18 from rfl, show (9#64 : Word).toNat % 64 = 9 from rfl,
        show (46#64 : Word).toNat % 64 = 46 from rfl]
      change _ = (((decodeSig raw).ht ⟨2, by decide⟩).ctr).zeroExtend 64
      rw [hc2, u2_field_eq' topBits 9 46 165 18 (by decide) (by decide) (by decide) rfl rfl, h484,
        u2_or_shl _ _ 18 23 (by decide) (by rw [u2_zext_toNat _ (by decide)]; exact BitVec.isLt _)
          (by rw [u2_zext_toNat _ (by decide)]; have := (topBits.extractLsb' 165 18).isLt; have := Nat.mod_lt (ctrHi / 484) (show 17 > 0 by decide); omega)
          (by decide),
        u2_zext_toNat _ (by decide)]
      all_goals rfl
    · rw [hs2, SymState.toState_getMem]
      simp (config := { decide := true }) only [u2SymSaltCtr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_CTRS, ↓reduceIte,
        hs1_W2, hs1_W3, hs1_20, rv64_divu_ofNat ctrHi 22 hctr64 (by decide) (by decide),
        rv64_divu_ofNat (ctrHi / 22) 22 (by omega) (by decide) (by decide),
        rv64_divu_ofNat (ctrHi / 22 / 22) 17 (by omega) (by decide) (by decide),
        show (18#64 : Word).toNat % 64 = 18 from rfl, show (9#64 : Word).toNat % 64 = 9 from rfl,
        show (55#64 : Word).toNat % 64 = 55 from rfl]
      change _ = (((decodeSig raw).ht ⟨3, by decide⟩).ctr).zeroExtend 64
      rw [hc3, BitVec.or_assoc, u2_ctr3_eq topBits, h8228,
        u2_or_shl _ _ 18 22 (by decide) (by rw [u2_zext_toNat _ (by decide)]; exact BitVec.isLt _)
          (by rw [u2_zext_toNat _ (by decide)]; have := (topBits.extractLsb' 183 18).isLt; have : ctrHi / 8228 ≤ 12 := by omega
              omega)
          (by decide),
        u2_zext_toNat _ (by decide)]
      all_goals rfl
  -- 3. Zero `ADDR_MIDBUF[0..112)` (`[120..125]`), copy `midLo` (`[126..137]`), `sb mid3` (`[138]`), chain init (`[139..143]`)
  have hstMZI := symRun_reloc u2SymMZInit u2IndepMZInit (u2Sub 120 3 u2BlkMZInit rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, u2SymMZInit.res, Oblig.all])
  set s3 := u2SymMZInit.res.st.toState s2 (u2SymMZInit.res.pc.eval s2 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 120)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 123) := by
    rw [hs3, SymState.toState_pc]; simp only [u2SymMZInit.res, E.eval]; decide
  have hregMZI : RegsPreserved [.x5, .x6] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemMZI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil u2MemNilMZInit s2 _
  obtain ⟨s4, hstMZ, hs4_pc, hs4_zero, hregMZ, hmemMZ⟩ :=
    u2_mid_zero_loop 14 0 (by decide) (by decide) s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp [u2SymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs3, SymState.toState_getReg]; simp [u2SymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
  have hstMCI := symRun_reloc u2SymMCInit u2IndepMCInit (u2Sub 126 6 u2BlkMCInit rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, u2SymMCInit.res, Oblig.all])
  set s5 := u2SymMCInit.res.st.toState s4 (u2SymMCInit.res.pc.eval s4 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 126)) - 0x1000#64)) with hs5
  have hs5_pc : s5.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 132) := by
    rw [hs5, SymState.toState_pc]; simp only [u2SymMCInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmemMCI : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil u2MemNilMCInit s4 _
  have hmem05 : MemEqOutside [(ADDR_SALT.toNat, ADDR_CTRS.toNat + 32), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112)] s s5 := by
    intro a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_CTRS.toNat + 32) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112) (by simp)
    rw [hmemMCI, hmemMZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemMZI, hmemSC a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hmemTL]
  have hraw5 : readBuffer s5 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hb : s5.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmem05.getByte (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          rcases hrng with rfl | rfl <;> (left; simp only [ADDR_SALT, ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))
    rw [hb]
  obtain ⟨s6, hstMC, hs6_pc, hs6_bytes, hs6_bout, hregMC, hmemMC⟩ :=
    u2_mid_copy_loop raw 59 0 (by decide) (by decide) s5 hs5_pc hraw5
      (by rw [hs5, SymState.toState_getReg]; simp [u2SymMCInit.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs5, SymState.toState_getReg]; simp [u2SymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs5, SymState.toState_getReg]; simp [u2SymMCInit.res, RegFile.get, E.eval])
      (by rw [hs5, SymState.toState_getReg]; simp [u2SymMCInit.res, RegFile.get, E.eval])
  -- `[138]`: `sb x21, 59(x6)` (`0x03530da3`)
  have hs6_6 : s6.getReg .x6 = ADDR_MIDBUF := by
    rw [hregMC .x6 (by decide), hs5, SymState.toState_getReg]; simp [u2SymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF]
  have hs6_21 : s6.getReg .x21 = (topBits.extractLsb' 201 3).zeroExtend 64 := by
    rw [hregMC .x21 (by decide), hregMCI .x21 (by decide), hregMZ .x21 (by decide),
      hregMZI .x21 (by decide), hs2_21]
  have hfSb : fetch verifyImage s6 = some (.base (.SB .x6 .x21 59#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig2 138 0x03530da3#32 rfl s6 hs6_pc]; rfl
  have hstSb := Steps.of_sb hfSb (by rw [hs6_6, show signExtend12 59#12 = 59#64 from rfl]; decide)
  set s7 := (s6.setByte (s6.getReg .x6 + signExtend12 59#12) (BitVec.truncate 8 (s6.getReg .x21))).setPC (s6.pc + 4#64) with hs7
  have hs7_pc : s7.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 139) := by change s6.pc + 4#64 = _; rw [hs6_pc]; decide
  have hstCI := symRun_reloc u2SymChainInit u2IndepChainInit (u2Sub 139 5 u2BlkChainInit rfl (by decide)) s7 hs7_pc
    (by simp [Result.obligs, u2SymChainInit.res, Oblig.all])
  set s8 := u2SymChainInit.res.st.toState s7 (u2SymChainInit.res.pc.eval s7 + ((VF_U2_BASE + BitVec.ofNat 64 (4 * 139)) - 0x1000#64)) with hs8
  have hs8_pc : s8.pc = VF_U2_BASE + BitVec.ofNat 64 (4 * 144) := by
    rw [hs8, SymState.toState_pc]; simp only [u2SymChainInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s7 s8 := SymState.regsPreserved (by decide) s7 _
  have hmemCI : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil u2MemNilChainInit s7 _
  have hmem28 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112)] s2 s8 := fun a ha => by
    have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112) (by simp)
    rw [hmemCI, hs7, MachineState.getMem_setPC, hs6_6, show signExtend12 59#12 = 59#64 from rfl, getMem_setByte_ne _ _ _ _
      (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
      hmemMC a ha, hmemMCI, hmemMZ a (by simpa using ha), hmemMZI]
  refine ⟨_, _, s8,
    by simp only [u2SymTopLoad.res, u2SymSaltCtr.res, u2SymMZInit.res, u2SymMCInit.res, u2SymChainInit.res]; omega,
    by simp only [u2SymTopLoad.res, u2SymSaltCtr.res, u2SymMZInit.res, u2SymMCInit.res, u2SymChainInit.res]; omega,
    (((((((hstTL.trans hstSC).trans hstMZI).trans hstMZ).trans hstMCI).trans hstMC).trans hstSb).trans hstCI),
    hs8_pc, ?_, ?_, ?_, ?_, ?_,
    by rw [hs8, SymState.toState_getReg]; simp [u2SymChainInit.res, RegFile.get, E.eval],
    by rw [hs8, SymState.toState_getReg]; simp [u2SymChainInit.res, RegFile.get, E.eval, ADDR_NARR],
    by rw [hs8, SymState.toState_getReg]; simp [u2SymChainInit.res, RegFile.get, E.eval],
    by rw [hs8, SymState.toState_getReg]; simp [u2SymChainInit.res, RegFile.get, E.eval, N_CHAIN],
    by rw [hs8, SymState.toState_getReg]; simp [u2SymChainInit.res, RegFile.get, E.eval],
    ?_, ?_⟩
  · rw [hmem28 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt0]
  · rw [hmem28 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt1]
  · rw [hmem28 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt2]
  · intro l
    rw [hmem28 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := l.isLt; simp [ADDR_CTRS, ADDR_MIDBUF, BitVec.toNat_add]; omega)]
    exact hs2_ctrs l
  · -- `MidBuf112Holds s8 (u2AllMid raw)`
    intro i hi
    unfold MachineState.getByte; rw [hmemCI, hs7, MachineState.getMem_setPC]
    change (s6.setByte _ _).getByte _ = _
    rw [hs6_6, show signExtend12 59#12 = 59#64 from rfl]
    by_cases h60 : i < 59
    · rw [getByte_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
        hs6_bytes i (Nat.zero_le _) h60]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [u2AllMid, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
        hb, decide_true, Bool.true_and, show 8 * i + b < 896 by omega, show 8 * i + b < 475 by omega,
        show 8 * i + b < 472 by omega, ↓reduceIte, show 20824 + 8 * i + b = 20824 + (8 * i + b) by omega]
    · by_cases heq60 : i = 59
      · subst heq60
        rw [getByte_setByte_eq, hs6_21]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_append, u2AllMid, hb, decide_true, Bool.true_and, show b < 64 by omega,
          show 8 * 59 + b < 896 by omega, show ¬ (8 * 59 + b < 472) by omega, ↓reduceIte]
        by_cases hb6 : b < 3
        · simp only [hb6, decide_true, Bool.true_and, show 8 * 59 + b < 475 by omega,
            show 8 * 59 + b - 472 = b by omega]
          rfl
        · simp only [hb6, decide_false, Bool.false_and, show ¬ (8 * 59 + b < 475) by omega,
            show ¬ (8 * 59 + b - 472 < 3) by omega]
      · rw [getByte_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
          hs6_bout _ (by right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
        have hzero_b : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = 0#8 := by
          have hge := getByte_aligned_eq s5 ADDR_MIDBUF (by decide) (i / 8) (i % 8) (Nat.mod_lt _ (by decide))
            (by simp [ADDR_MIDBUF]; omega)
          have ha1 : BitVec.ofNat 64 (ADDR_MIDBUF.toNat + (8 * (i / 8) + i % 8)) = ADDR_MIDBUF + BitVec.ofNat 64 i := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
          rw [ha1] at hge; rw [hge, hmemMCI, hs4_zero (i / 8) (Nat.zero_le _) (by omega)]
          unfold extractByte; simp
        rw [hzero_b]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
          decide_true, Bool.true_and, show 8 * i + b < 896 by omega, BitVec.getLsbD_zero]
        have hge : 475 ≤ 8 * i + b := by omega
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le (u2AllMid raw).isLt (Nat.pow_le_pow_right (by decide) hge))]; rfl
  · intro r hr
    rw [hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7, MachineState.getReg_setPC, getReg_setByte,
      hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregSC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_CTRS.toNat + 32) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 112) (by simp)
    rw [hmem28 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemSC a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hmemTL]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
