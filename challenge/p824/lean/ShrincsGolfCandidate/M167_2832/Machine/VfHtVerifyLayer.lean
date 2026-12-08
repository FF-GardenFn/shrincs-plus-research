-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyChains
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb

/-!
# `M167_2832` Single HT Layer Verification Proof (`VfHtVerifyLayer.lean`)

Proves `[21..252]` of `CODE_ht_verify` (`0x2474`, 271 insns):
1. `hv_hwots_decode_spec` (`[21..103]`): `H_wots` ECALL, `divmod_144_nhtx`, hit-bound check,
   `auth0` carry reconstruction (`u128_mul_add_merkle`), range check, `ADDR_AUTH0` store, and
   `unrank_wots_mitm`.
2. `hv_layer_spec` (`[21..252]`): composes `hv_hwots_decode_spec` + `hv_chains_leaf_spec` +
   `hv_climb_finish_spec` into an exact lockstep `SimRun` for `Scheme.verifyHtLayerM`.
   Pilot (2,831 bytes): the third argument is the saved message residue; on layer 3 the opposite top
   half is restored after the eighth join (`AUTH_TOP` written only on success), and `none` includes the
   late range failure.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyLayer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyChains
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyClimb

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Straight-Line Blocks for `[21..103]` -/

private def hvWotsHdr : List (BitVec 32) := sliceCode CODE_ht_verify 21 31
shrincs_block hvSymWotsHdr := symRun {} hvWotsHdr 0x1000#64 36
private theorem hvIndepWotsHdr : allPcIndep hvWotsHdr = true := rfl
private theorem hvMemWotsHdr   : hvSymWotsHdr.res.st.mem = [] := rfl
private theorem hvPresWotsHdr  :
    regFilePreserved [.x5, .x6, .x7, .x9, .x18, .x19, .x28, .x29, .x30] hvSymWotsHdr.res.st.regs = true := rfl

private def hvWotsBufA : List (BitVec 32) := sliceCode CODE_ht_verify 52 3
shrincs_block hvSymWotsBufA := symRun {} hvWotsBufA 0x1000#64 8
private theorem hvIndepWotsBufA : allPcIndep hvWotsBufA = true := rfl
private theorem hvPresWotsBufA  : regFilePreserved [.x10] hvSymWotsBufA.res.st.regs = true := rfl

private def hvWotsBufB : List (BitVec 32) := sliceCode CODE_ht_verify 55 4
shrincs_block hvSymWotsBufB := symRun {} hvWotsBufB 0x1000#64 8
private theorem hvIndepWotsBufB : allPcIndep hvWotsBufB = true := rfl
private theorem hvMemWotsBufB   : hvSymWotsBufB.res.st.mem = [] := rfl
private theorem hvPresWotsBufB  : regFilePreserved [.x6, .x7, .x28, .x29] hvSymWotsBufB.res.st.regs = true := rfl

private def hvWotsBufC : List (BitVec 32) := sliceCode CODE_ht_verify 59 10
shrincs_block hvSymWotsBufC := symRun {} hvWotsBufC 0x1000#64 14
private theorem hvIndepWotsBufC : allPcIndep hvWotsBufC = true := rfl
private theorem hvPresWotsBufC  : regFilePreserved [.x5, .x11, .x12] hvSymWotsBufC.res.st.regs = true := rfl

private def hvDmPrep : List (BitVec 32) := sliceCode CODE_ht_verify 70 6
shrincs_block hvSymDmPrep := symRun {} hvDmPrep 0x1000#64 10
private theorem hvIndepDmPrep : allPcIndep hvDmPrep = true := rfl
private theorem hvMemDmPrep   : hvSymDmPrep.res.st.mem = [] := rfl
private theorem hvPresDmPrep  :
    regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] hvSymDmPrep.res.st.regs = true := rfl

private def hvHitChk : List (BitVec 32) := sliceCode CODE_ht_verify 77 2
shrincs_block hvSymHitChk := symRun {} hvHitChk 0x1000#64 6
private theorem hvIndepHitChk : allPcIndep hvHitChk = true := rfl
private theorem hvMemHitChk   : hvSymHitChk.res.st.mem = [] := rfl
private theorem hvPresHitChk  : regFilePreserved [.x5] hvSymHitChk.res.st.regs = true := rfl

private def hvAuth0 : List (BitVec 32) := sliceCode CODE_ht_verify 79 18
shrincs_block hvSymAuth0 := symRun {} hvAuth0 0x1000#64 24
private theorem hvIndepAuth0 : allPcIndep hvAuth0 = true := rfl
private theorem hvMemAuth0   : hvSymAuth0.res.st.mem = [] := rfl
private theorem hvPresAuth0  :
    regFilePreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] hvSymAuth0.res.st.regs = true := rfl

private def hvAuth0St : List (BitVec 32) := sliceCode CODE_ht_verify 97 6
shrincs_block hvSymAuth0St := symRun {} hvAuth0St 0x1000#64 10
private theorem hvIndepAuth0St : allPcIndep hvAuth0St = true := rfl
private theorem hvPresAuth0St  : regFilePreserved [.x5, .x10] hvSymAuth0St.res.st.regs = true := rfl

def hvDecodeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x28, .x29, .x30, .x31]

def hvLayerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private theorem rodata_valid8 (ly off : Nat) (hly : ly < 4) (h8 : off % 8 = 0) (hlt : off < 128) :
    accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true := by
  have h1 : DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off =
      DATA_BASE + BitVec.ofNat 64 (128 * ly + off) := by rw [BitVec.add_assoc, bv_ofNat_add]
  have htn : (DATA_BASE + BitVec.ofNat 64 (128 * ly + off)).toNat = 16776176 + (128 * ly + off) := by
    rw [BitVec.toNat_add, show DATA_BASE.toNat = 16776176 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [h1]; exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)

private theorem rodata_valid8_zero (ly : Nat) (hly : ly < 4) :
    accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly)) 8 = true := by
  simpa using rodata_valid8 ly 0 hly (by decide) (by decide)

/-! ### Part 1: `H_wots` Buffer Prep + ECALL (`[21..69]`) -/

private theorem hv_hwots_ecall_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat + 160 ≤ RODATA_LO)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (hL : NodeAt s (sp + 104#64) curLeft) (hR : NodeAt s (sp + 128#64) curRight)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 21))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly) :
    let tree := htTree ly gd.posNat
    let lf := gd.htLeafAt ly
    let rCtr := p.rHt ⟨ly, hly⟩
    SimRun image s (hQuery (wireHWots ly tree lf rCtr curLeft curRight)) 49
      (fun t wa c =>
        t.pc = base + BitVec.ofNat 64 (4 * 70) ∧
        t.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly) ∧
        t.getReg .x12 = ADDR_HOUT ∧
        t.getReg .x18 = BitVec.ofNat 64 tree ∧
        t.getReg .x19 = BitVec.ofNat 64 lf ∧
        t.getMem ADDR_HOUT = wa.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = wa.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = wa.extractLsb' 128 64 ∧
        RegsPreserved hvDecodeClob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps = 49 ∧ c.cycles = 48 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  intro tree lf rCtr
  have hlf_lt : lf < 4096 := lt_trans (gd_htLeafAt_lt_pow gd hly) (by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)
  have hrCtr_lt : rCtr < 2 ^ 24 := lt_trans (hsig.enc.1 ⟨ly, hly⟩) (htMaxCtr_lt_pow24 ly)
  have hspOff : ∀ off < 160, (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hspV : ∀ off, off % 8 = 0 → off < 152 → accessValid (sp + BitVec.ofNat 64 off) 8 = true := fun off h8 hlt =>
    accessValid_of_nat _ 8 (by rw [hspOff off (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [hspOff off (by omega)]; omega)
  have hdb_eq : (16777216#64 : Word) + 18446744073709550576#64 = DATA_BASE := by decide
  have hs1Addr : DATA_BASE + (BitVec.ofNat 64 ly <<< 7) = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
    rw [bv_shl_ofNat_eq ly 7 (by decide) (by omega)]; exact congrArg (DATA_BASE + BitVec.ofNat 64 ·) (by omega)
  have hs1Addr' : (BitVec.ofNat 64 ly <<< 7) + 16776176#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
    rw [BitVec.add_comm]; exact hs1Addr
  have hs1Addr16' : (BitVec.ofNat 64 ly <<< 7) + 16776192#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly) + 16#64 := by
    rw [show (16776192#64 : Word) = 16776176#64 + 16#64 from rfl, ← BitVec.add_assoc, hs1Addr']
  have hlfAddr : (4320#64 : Word) + (BitVec.ofNat 64 ly <<< 3) + 8#64 = ADDR_POS + BitVec.ofNat 64 (8 * (ly + 1)) := by
    rw [bv_shl_ofNat_eq ly 3 (by decide) (by omega), show (4320#64 : Word) = ADDR_POS from rfl,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg (ADDR_POS + BitVec.ofNat 64 ·) (by omega)
  have hlfAddr' : (BitVec.ofNat 64 ly <<< 3) + (4328#64 : Word) = ADDR_POS + BitVec.ofNat 64 (8 * (ly + 1)) := by
    rw [show (4328#64 : Word) = 4320#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_comm _ 4320#64]
    exact hlfAddr
  have hlf_v : accessValid (ADDR_POS + BitVec.ofNat 64 (8 * (ly + 1))) 8 = true := by
    have htn : (ADDR_POS + BitVec.ofNat 64 (8 * (ly + 1))).toNat = 0x10e0 + 8 * (ly + 1) := by
      rw [BitVec.toNat_add, show ADDR_POS.toNat = 0x10e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  have hctrAddr : (4208#64 : Word) + (BitVec.ofNat 64 ly <<< 3) = ADDR_CTRS + BitVec.ofNat 64 (8 * ly) := by
    rw [bv_shl_ofNat_eq ly 3 (by decide) (by omega)]
    exact congrArg (ADDR_CTRS + BitVec.ofNat 64 ·) (by omega)
  have hctrAddr' : (BitVec.ofNat 64 ly <<< 3) + (4208#64 : Word) = ADDR_CTRS + BitVec.ofNat 64 (8 * ly) := by
    rw [BitVec.add_comm]; exact hctrAddr
  have hctr_v : accessValid (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) 8 = true := by
    have htn : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat = 0x1070 + 8 * ly := by
      rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  have hsp120 : sp + 104#64 + 16#64 = sp + 120#64 := by rw [BitVec.add_assoc]; rfl
  have hsp144 : sp + 128#64 + 16#64 = sp + 144#64 := by rw [BitVec.add_assoc]; rfl
  have hsp112 : sp + 104#64 + 8#64 = sp + 112#64 := by rw [BitVec.add_assoc]; rfl
  have hsp136 : sp + 128#64 + 8#64 = sp + 136#64 := by rw [BitVec.add_assoc]; rfl
  -- `[21..51]` hvWotsHdr
  have hsubHdr : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) hvWotsHdr := by
    simpa [hvWotsHdr, sliceCode] using CodeAt.sub hcode 21 31 (by decide)
  have hstHdr := symRun_reloc hvSymWotsHdr hvIndepWotsHdr hsubHdr s hpc
    (by simp only [Result.obligs, hvSymWotsHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, hx8, hdb_eq, show (7#64 : Word).toNat % 64 = 7 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hs1Addr, hs1Addr', hs1Addr16', hlfAddr, hlfAddr', hctrAddr, hctrAddr', BitVec.add_zero,
          show accessValid 4320#64 8 = true by decide, rodata_valid8_zero ly hly,
          rodata_valid8 ly 16 hly (by decide) (by decide), hlf_v, hctr_v,
          hspV 120 (by decide) (by decide), hspV 144 (by decide) (by decide), and_self])
  set u1 := hvSymWotsHdr.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 52) := by
    simp only [hu1, SymState.toState_pc, hvSymWotsHdr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregHdr : RegsPreserved [.x5, .x6, .x7, .x9, .x18, .x19, .x28, .x29, .x30] s u1 :=
    SymState.regsPreserved hvPresWotsHdr s _
  have hmemHdr : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil hvMemWotsHdr s _
  have hmeta := hro.htMeta ly hly
  have hu1_9 : u1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
    simp only [hu1, SymState.toState_getReg, hvSymWotsHdr.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hdb_eq, show (7#64 : Word).toNat % 64 = 7 from rfl, hs1Addr, hs1Addr']
  have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 tree := by
    simp only [hu1, SymState.toState_getReg, hvSymWotsHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hx8, hdb_eq, show (7#64 : Word).toNat % 64 = 7 from rfl, hs1Addr, hs1Addr', hs1Addr16', BitVec.add_zero,
      show (4320#64 : Word) = ADDR_POS from rfl, hd.pos, hmeta.1, hmeta.2.2.1]
    exact gd_htTree_eq_shr gd hly
  have hu1_19 : u1.getReg .x19 = BitVec.ofNat 64 lf := by
    simp only [hu1, SymState.toState_getReg, hvSymWotsHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hx8, show (3#64 : Word).toNat % 64 = 3 from rfl, hlfAddr, hlfAddr']
    exact hd.htLeaf ly hly
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (
      TAG_H_WOTS + (ly % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 +
      (rCtr % 2 ^ 24) * 2 ^ 24 + nodeHiBit curLeft * 2 ^ 48 + nodeHiBit curRight * 2 ^ 49) := by
    simp only [hu1, SymState.toState_getReg, hvSymWotsHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hx2, hx8, show (3#64 : Word).toNat % 64 = 3 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (12#64 : Word).toNat % 64 = 12 from rfl, show (24#64 : Word).toNat % 64 = 24 from rfl,
      show (48#64 : Word).toNat % 64 = 48 from rfl, show (49#64 : Word).toNat % 64 = 49 from rfl,
      hlfAddr, hlfAddr', hctrAddr, hctrAddr', hd.htLeaf ly hly, hsig.rHt ⟨ly, hly⟩,
      ← hsp120, ← hsp144, hL.2.2, hR.2.2]
    exact wireHWots_hdr0_rv64 ly lf rCtr curLeft curRight (by omega) hlf_lt hrCtr_lt
  -- `[52..68]` hvWotsBufA + hvWotsBufB + hvWotsBufC
  have hsubBufA : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) hvWotsBufA := by
    simpa [hvWotsBufA, sliceCode] using CodeAt.sub hcode 52 3 (by decide)
  have hsubBufB : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) hvWotsBufB := by
    simpa [hvWotsBufB, sliceCode] using CodeAt.sub hcode 55 4 (by decide)
  have hsubBufC : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) hvWotsBufC := by
    simpa [hvWotsBufC, sliceCode] using CodeAt.sub hcode 59 10 (by decide)
  have hstBufA := symRun_reloc hvSymWotsBufA hvIndepWotsBufA hsubBufA u1 hu1pc
    (by simp only [Result.obligs, hvSymWotsBufA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          show accessValid 4096#64 8 = true by decide, show accessValid 4104#64 8 = true by decide, and_self])
  set u1a := hvSymWotsBufA.res.st.toState u1 _ with hu1a
  have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 55) := by
    simp only [hu1a, SymState.toState_pc, hvSymWotsBufA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregBufA : RegsPreserved [.x10] u1 u1a := SymState.regsPreserved hvPresWotsBufA u1 _
  have hmemBufA : MemEqOutside [(0x1000, 0x1010)] u1 u1a := by
    apply SymState.memEqOutside u1 _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [hvSymWotsBufA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hstBufB := symRun_reloc hvSymWotsBufB hvIndepWotsBufB hsubBufB u1a hu1apc
    (by simp only [Result.obligs, hvSymWotsBufB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregBufA .x2 (by decide), hregHdr .x2 (by decide), hx2,
          hspV 104 (by decide) (by decide), hspV 112 (by decide) (by decide),
          hspV 128 (by decide) (by decide), hspV 136 (by decide) (by decide), and_self])
  set u1b := hvSymWotsBufB.res.st.toState u1a _ with hu1b
  have hu1bpc : u1b.pc = base + BitVec.ofNat 64 (4 * 59) := by
    simp only [hu1b, SymState.toState_pc, hvSymWotsBufB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregBufB : RegsPreserved [.x6, .x7, .x28, .x29] u1a u1b := SymState.regsPreserved hvPresWotsBufB u1a _
  have hmemBufB : ∀ a, u1b.getMem a = u1a.getMem a := SymState.memEq_of_nil hvMemWotsBufB u1a _
  have hu1a_10 : u1a.getReg .x10 = ADDR_HBUF := by simp [hu1a, hvSymWotsBufA.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu1b_10 : u1b.getReg .x10 = ADDR_HBUF := by rw [hregBufB .x10 (by decide), hu1a_10]
  have hsp_out : ∀ off < 152, u1a.getMem (sp + BitVec.ofNat 64 off) = s.getMem (sp + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hmemBufA _ (by intro r hr; simp at hr; subst hr; rw [hspOff off (by omega)]; omega), hmemHdr]
  have hu1b_6 : u1b.getReg .x6 = nodeLo0 curLeft := by
    simp only [hu1b, SymState.toState_getReg, hvSymWotsBufB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hregBufA .x2 (by decide), hregHdr .x2 (by decide), hx2]
    exact (hsp_out 104 (by decide)).trans hL.1
  have hu1b_7 : u1b.getReg .x7 = nodeLo1 curLeft := by
    simp only [hu1b, SymState.toState_getReg, hvSymWotsBufB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hregBufA .x2 (by decide), hregHdr .x2 (by decide), hx2]
    exact (hsp_out 112 (by decide)).trans (by rw [← hsp112]; exact hL.2.1)
  have hu1b_28 : u1b.getReg .x28 = nodeLo0 curRight := by
    simp only [hu1b, SymState.toState_getReg, hvSymWotsBufB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hregBufA .x2 (by decide), hregHdr .x2 (by decide), hx2]
    exact (hsp_out 128 (by decide)).trans hR.1
  have hu1b_29 : u1b.getReg .x29 = nodeLo1 curRight := by
    simp only [hu1b, SymState.toState_getReg, hvSymWotsBufB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hregBufA .x2 (by decide), hregHdr .x2 (by decide), hx2]
    exact (hsp_out 136 (by decide)).trans (by rw [← hsp136]; exact hR.2.1)
  have hstBufC := symRun_reloc hvSymWotsBufC hvIndepWotsBufC hsubBufC u1b hu1bpc
    (by simp only [Result.obligs, hvSymWotsBufC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1b_10, ADDR_HBUF, show accessValid (4096#64 + 16#64) 8 = true by decide,
          show accessValid (4096#64 + 24#64) 8 = true by decide, show accessValid (4096#64 + 32#64) 8 = true by decide,
          show accessValid (4096#64 + 40#64) 8 = true by decide, show accessValid (4096#64 + 48#64) 8 = true by decide,
          show accessValid (4096#64 + 56#64) 8 = true by decide, and_self])
  set u2 := hvSymWotsBufC.res.st.toState u1b _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 69) := by
    simp only [hu2, SymState.toState_pc, hvSymWotsBufC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregBufC : RegsPreserved [.x5, .x11, .x12] u1b u2 := SymState.regsPreserved hvPresWotsBufC u1b _
  have hregBuf : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u2 :=
    ((hregBufA.mono (by decide)).trans (hregBufB.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregBufC.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmemBufC : MemEqOutside [(0x1010, 0x1040)] u1b u2 := by
    apply SymState.memEqOutside u1b _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [hvSymWotsBufC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, hu1b_10, ADDR_HBUF] at this; omega)
  have hmemBuf : MemEqOutside [(0x1000, 0x1040)] u1 u2 := fun a ha => by
    rw [hmemBufC a (by intro r hr; simp at hr; subst hr; rcases ha _ List.mem_cons_self with h | h <;> omega),
        hmemBufB, hmemBufA a (by intro r hr; simp at hr; subst hr; rcases ha _ List.mem_cons_self with h | h <;> omega)]
  have hu2_5 : u2.getReg .x5 = 0#64 := by simp [hu2, hvSymWotsBufC.res, RegFile.get, E.eval]
  have hu2_10 : u2.getReg .x10 = ADDR_HBUF := by rw [hregBufC .x10 (by decide), hu1b_10]
  have hu2_11 : u2.getReg .x11 = 64#64 := by simp [hu2, hvSymWotsBufC.res, RegFile.get, E.eval]
  have hu2_12 : u2.getReg .x12 = ADDR_HOUT := by simp [hu2, hvSymWotsBufC.res, RegFile.get, E.eval, ADDR_HOUT]
  have hf69 : fetch image u2 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 69 0x00000073#32 hv_insn_69 u2 hu2pc, decode_ecall]
  have hvEc : hashArgumentsValid u2 = true :=
    hashArgumentsValid_of u2 ADDR_HBUF ADDR_HOUT 1 hu2_10 hu2_11 hu2_12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hqEc : hashInput u2 = wireHWots ly tree lf rCtr curLeft curRight := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u2 ADDR_HBUF 1 (by decide) _ hu2_10 hu2_11 (by decide) (by decide)
    intro j hj
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 4096#64 from rfl,
          hmemBufC _ (by intro r hr; simp at hr; subst hr; decide), hmemBufB]
      simp only [hu1a, SymState.toState_getMem, hvSymWotsBufA.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, ↓reduceIte, hu1_29]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 4104#64 from rfl,
          hmemBufC _ (by intro r hr; simp at hr; subst hr; decide), hmemBufB]
      simp only [hu1a, SymState.toState_getMem, hvSymWotsBufA.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, ↓reduceIte, hu1_18, Nat.reduceEqDiff]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 4112#64 from rfl]
      simp only [hu2, SymState.toState_getMem, hvSymWotsBufC.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu1b_10, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hu1b_6]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 4120#64 from rfl]
      simp only [hu2, SymState.toState_getMem, hvSymWotsBufC.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu1b_10, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hu1b_7]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 4128#64 from rfl]
      simp only [hu2, SymState.toState_getMem, hvSymWotsBufC.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu1b_10, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hu1b_28]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 4136#64 from rfl]
      simp only [hu2, SymState.toState_getMem, hvSymWotsBufC.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu1b_10, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hu1b_29]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 4144#64 from rfl]
      simp only [hu2, SymState.toState_getMem, hvSymWotsBufC.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu1b_10, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 4152#64 from rfl]
      simp only [hu2, SymState.toState_getMem, hvSymWotsBufC.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu1b_10, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  have hstPre : Steps image s 48 48 u2 :=
    Steps.of_eq (hstHdr.trans (hstBufA.trans (hstBufB.trans hstBufC)))
      (by simp [hvSymWotsHdr.res, hvSymWotsBufA.res, hvSymWotsBufB.res, hvSymWotsBufC.res])
      (by simp [hvSymWotsHdr.res, hvSymWotsBufA.res, hvSymWotsBufB.res, hvSymWotsBufC.res])
  refine (SimRun.steps_then hstPre (SimRun.of_hash hf69 hu2_5 hvEc hqEc)).conseq le_rfl ?_
  rintro t wa c ⟨c', ⟨rfl, hc'_eq⟩, _, hc_eq⟩ _
  have hho := writeHash_getMem_words u2 wa
  rw [hu2_12] at hho
  have hregAll : RegsPreserved hvDecodeClob s (writeHash u2 wa) :=
    fun r hr => by
      rw [writeHash_getReg,
          hregBuf r (by intro h; apply hr; simp [hvDecodeClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          hregHdr r (by intro h; apply hr; simp [hvDecodeClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  refine ⟨by rw [writeHash_pc, hu2pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide),
    by rw [writeHash_getReg, hregBuf .x9 (by decide), hu1_9],
    by rw [writeHash_getReg, hu2_12],
    by rw [writeHash_getReg, hregBuf .x18 (by decide), hu1_18],
    by rw [writeHash_getReg, hregBuf .x19 (by decide), hu1_19],
    hho.1, hho.2.1, hho.2.2.1, hregAll,
    fun a ha => by
      rw [writeHash_getMem_ne u2 wa a
            (by rw [hu2_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; rcases ha _ List.mem_cons_self with h | h <;> omega)
            (by rw [hu2_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; rcases ha _ List.mem_cons_self with h | h <;> omega)
            (by rw [hu2_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; rcases ha _ List.mem_cons_self with h | h <;> omega)
            (by rw [hu2_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; rcases ha _ List.mem_cons_self with h | h <;> omega),
          hmemBuf a (by intro r hr; simp at hr; subst hr; rcases ha _ List.mem_cons_self with h | h <;> omega), hmemHdr],
    by simp [hc_eq, hc'_eq, ExecCost.add],
    by simp [hc_eq, hc'_eq, ExecCost.add],
    by simp [hc_eq, hc'_eq, ExecCost.add],
    by simp [hc_eq, hc'_eq, ExecCost.add]⟩

/-! ### Part 2: Pure Post-ECALL Decode + `auth0` Reconstruct + `unrank_wots_mitm` (`[70..103]`) -/

private theorem hv_hwots_post_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hdm144 : CodeAt image (base - 0x119c#64) CODE_divmod_144_nhtx)
    (hdm128 : CodeAt image ((base - 0xc88#64) - 0x4b0#64) CODE_divmod_128_64)
    (huwm : CodeAt image (base - 0xc88#64) CODE_unrank_wots_mitm)
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (p : ParsedSig) (ly : Nat) (hly : ly < 4) (wa : BitVec 256)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 419)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 53 471)
    (hcum : CumAInMem s)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 70))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hx12 : s.getReg .x12 = ADDR_HOUT)
    (hm0 : s.getMem ADDR_HOUT = wa.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = wa.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = wa.extractLsb' 128 64) :
    let decRes : Option (WotsDigits × Node) :=
      match decodeHWotsCarry ly wa with
      | none => none
      | some (wdigs, tDec) =>
          match auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
          | none => none
          | some auth0 => some (wdigs, auth0)
    ∃ t : MachineState, ∃ st cyc : Nat,
      Steps image s st cyc t ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1260, 0x1318), (0x1360, 0x1380), (sp.toNat - 112, sp.toNat)] s t ∧
      match decRes with
      | none =>
          t.pc = base + BitVec.ofNat 64 (4 * 255) ∧ st ≤ 60 ∧ cyc ≤ 150
      | some (wdigs, auth0) =>
          t.pc = base + BitVec.ofNat 64 (4 * 104) ∧
          wotsValid ly wdigs ∧
          WotsDigsInMem t wdigs (htL ly) ∧
          t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) ∧
          NodeAt t ADDR_AUTH0 auth0 ∧
          st ≤ 60 + (if ly = 2 then 23500 else 7200) ∧
          cyc ≤ 150 + (if ly = 2 then 33100 else 8400) := by
  intro decRes
  have hmeta := hro.htMeta ly hly
  set X := hWotsX144 wa
  have hXeq : (wa.extractLsb' 0 64).toNat + (wa.extractLsb' 64 64).toNat * 2 ^ 64 +
      ((wa.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 = X := (hWotsX144_eq_words wa).symm
  have hXlt : X < 2 ^ 144 := hWotsX144_lt wa
  -- `[70..75]` hvDmPrep
  have hsubDP : CodeAt image (base + BitVec.ofNat 64 (4 * 70)) hvDmPrep := by
    simpa [hvDmPrep, sliceCode] using CodeAt.sub hcode 70 6 (by decide)
  have hstDP := symRun_reloc hvSymDmPrep hvIndepDmPrep hsubDP s hpc
    (by simp only [Result.obligs, hvSymDmPrep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx9, hx12, BitVec.add_zero, ADDR_HOUT,
          show accessValid 4160#64 8 = true by decide, show accessValid (4160#64 + 8#64) 8 = true by decide,
          show accessValid (4160#64 + 16#64) 8 = true by decide,
          rodata_valid8 ly 72 hly (by decide) (by decide), rodata_valid8 ly 80 hly (by decide) (by decide),
          rodata_valid8 ly 88 hly (by decide) (by decide), and_self])
  set u1 := hvSymDmPrep.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 76) := by
    simp only [hu1, SymState.toState_pc, hvSymDmPrep.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregDP : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] s u1 := SymState.regsPreserved hvPresDmPrep s _
  have hmemDP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil hvMemDmPrep s _
  -- `[76]` jal divmod_144_nhtx
  have hf76 : fetch image u1 = some (.base (.JAL .x1 (-4812#21))) := by
    rw [CodeAt.fetch_at hcode 76 0xd35fe0ef#32 hv_insn_76 u1 hu1pc]; rfl
  have hj76 := Steps.of_jal_ra hf76
  set u1j := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-4812#21)) with hu1j
  have hu1jpc : u1j.pc = base - 0x119c#64 := by
    rw [hu1j]; change u1.pc + signExtend21 (-4812#21) = _
    rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 76) + signExtend21 (-4812#21) = -0x119c#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu1j_ra : u1j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 77) := by
    rw [hu1j, jal_getReg_x1, hu1pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 76) + 4#64 = BitVec.ofNat 64 (4 * 77) from rfl]
    exact bv_ret_align hcode 77
  obtain ⟨u2, kDm, cycDm, hkDm, hcycDm, hstDm, hu2pc, hu2_10, hu2_11, hu2_12, hregDm, hmemDm⟩ :=
    divmod144_spec hdm144 u1j hu1jpc ly (wa.extractLsb' 0 64) (wa.extractLsb' 64 64) (wa.extractLsb' 128 64)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, hvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx12, BitVec.add_zero]; exact hm0)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, hvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx12]; exact hm8)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, hvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx12]; exact hm16)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, hvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx9]; exact hmeta.2.2.2.2.2.2.2.2.2.1)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, hvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx9]; exact hmeta.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hu1j, jal_getReg_ne _ _ _ (by decide)]; simp only [hu1, SymState.toState_getReg, hvSymDmPrep.res, RegFile.get, E.eval, Addr.eval, hx9]; exact hmeta.2.2.2.2.2.2.2.2.2.2.2.1)
  rw [hu1j_ra] at hu2pc; rw [hXeq] at hu2_10 hu2_11 hu2_12
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hmemDm, hu1j, jal_getMem, hmemDP]
  have hregJ1 : RegsPreserved [.x1] u1 u1j := fun r hr => by rw [hu1j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  have hreg_s2 : RegsPreserved callerClob s u2 :=
    ((hregDP.mono (by decide)).trans (hregJ1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregDm.mono (by decide)) (fun _ h => h) (fun _ h => h)
  -- `[77..78]` hvHitChk
  have hsubHC : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) hvHitChk := by
    simpa [hvHitChk, sliceCode] using CodeAt.sub hcode 77 2 (by decide)
  have hstHC := symRun_reloc hvSymHitChk hvIndepHitChk hsubHC u2 hu2pc
    (by simp only [Result.obligs, hvSymHitChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hreg_s2 .x9 (by decide), hx9, rodata_valid8 ly 64 hly (by decide) (by decide), and_self])
  set u3 := hvSymHitChk.res.st.toState u2 _ with hu3
  have hregHC : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved hvPresHitChk u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemHitChk, hmem2]
  have hreg_s3 : RegsPreserved callerClob s u3 :=
    hreg_s2.trans (hregHC.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hq_lt64 : X / N_HTX ly < 2 ^ 64 := div_nhtx_lt_pow64 ly X hXlt
  have hkh_lt64 : K_HIT_144 * htCarryT ly < 2 ^ 64 := khit_mul_carryT_lt_pow64 ly
  have hultHit : (BitVec.ofNat 64 (X / N_HTX ly)).ult (BitVec.ofNat 64 (K_HIT_144 * htCarryT ly)) =
      decide (X < K_HIT_144 * htCarryT ly * N_HTX ly) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hq_lt64, bv_ofNat_toNat_of_lt hkh_lt64]
    exact decide_eq_decide.mpr (div_lt_khit_iff ly X)
  by_cases hHit : X < K_HIT_144 * htCarryT ly * N_HTX ly
  · -- Hit accepted: proceed to `[79..96]` hvAuth0
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hu3, SymState.toState_pc, hvSymHitChk.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hreg_s2 .x9 (by decide), hx9, hmem2, hmeta.2.2.2.2.2.2.2.2.1, hu2_10, hultHit,
        hHit, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    set tDec := (X / N_HTX ly) % htCarryT ly
    set rem := p.auth0Rem ⟨ly, hly⟩
    have hremAddr : (4256#64 : Word) + (BitVec.ofNat 64 ly <<< 4) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1)) := by
      rw [bv_shl_ofNat_eq ly 4 (by decide) (by omega), show (4256#64 : Word) = ADDR_CARRY_REM + 16#64 from rfl,
        BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_CARRY_REM + BitVec.ofNat 64 ·) (by omega)
    have hremAddr' : (BitVec.ofNat 64 ly <<< 4) + (4256#64 : Word) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1)) := by
      rw [BitVec.add_comm]; exact hremAddr
    have hremAddr8 : (4256#64 : Word) + (BitVec.ofNat 64 ly <<< 4) + 8#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8) := by
      rw [hremAddr, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hremAddr8' : (BitVec.ofNat 64 ly <<< 4) + (4264#64 : Word) = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8) := by
      rw [show (4264#64 : Word) = 4256#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_comm _ 4256#64]
      exact hremAddr8
    have hrem_v0 : accessValid (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))) 8 = true := by
      have htn : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))).toNat = 0x1090 + 16 * (ly + 1) := by
        rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
    have hrem_v8 : accessValid (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)) 8 = true := by
      have htn : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)).toNat = 0x1090 + 16 * (ly + 1) + 8 := by
        rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
    have hsubA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) hvAuth0 := by
      simpa [hvAuth0, sliceCode] using CodeAt.sub hcode 79 18 (by decide)
    have hstA0 := symRun_reloc hvSymAuth0 hvIndepAuth0 hsubA0 u3 hu3pc
      (by simp only [Result.obligs, hvSymAuth0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hx8, hx9,
            show (4#64 : Word).toNat % 64 = 4 from rfl, BitVec.add_zero,
            hremAddr, hremAddr', hremAddr8, hremAddr8',
            rodata_valid8 ly 48 hly (by decide) (by decide), hrem_v0, hrem_v8, and_self])
    set u4 := hvSymAuth0.res.st.toState u3 _ with hu4
    have hregA0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] u3 u4 :=
      SymState.regsPreserved hvPresAuth0 u3 _
    have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil hvMemAuth0, hmem3]
    have hreg_s4 : RegsPreserved callerClob s u4 :=
      hreg_s3.trans (hregA0.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hTpos : 0 < htCarryT ly := htCarryT_pos ly
    have hT64 : htCarryT ly < 2 ^ 64 := htCarryT_lt_pow64 ly
    have htDec_lt : tDec < htCarryT ly := Nat.mod_lt _ hTpos
    have hrem_lt : rem < htAuth0HiRadix ly * 2 ^ 104 := hsig.enc.2.2.1 ⟨ly, hly⟩
    have hfit : rem * htCarryT ly + tDec < 2 ^ 128 := auth0Rem_fit hly hrem_lt htDec_lt
    have hmkl := u128_mul_add_merkle hT64 (lt_trans htDec_lt hT64) hfit
    have hremu_eq : rv64_remu (BitVec.ofNat 64 (X / N_HTX ly)) (BitVec.ofNat 64 (htCarryT ly)) = BitVec.ofNat 64 tDec :=
      rv64_remu_ofNat _ _ hq_lt64 hTpos hT64
    have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) % 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, hvSymAuth0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hregHC .x10 (by decide), hx8, hx9, hu2_10, hmem3,
        show (4#64 : Word).toNat % 64 = 4 from rfl, BitVec.add_zero,
        hremAddr, hremAddr', hmeta.2.2.2.2.2.2.1, hsig.auth0Lo ⟨ly, hly⟩, hremu_eq]
      exact hmkl.1
    have hu4_31 : u4.getReg .x31 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, hvSymAuth0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hregHC .x10 (by decide), hx8, hx9, hu2_10, hmem3,
        show (4#64 : Word).toNat % 64 = 4 from rfl, BitVec.add_zero,
        hremAddr, hremAddr', hremAddr8, hremAddr8', hmeta.2.2.2.2.2.2.1,
        hsig.auth0Lo ⟨ly, hly⟩, hsig.auth0Hi ⟨ly, hly⟩, hremu_eq]
      exact hmkl.2.1
    have hu4_ult : ((BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64)) >>> 56).ult 136#64 =
        decide (rem * htCarryT ly + tDec < MERKLE_RADIX) := by
      have hiff := hmkl.2.2.1; rw [hmkl.2.1] at hiff
      cases h : ((BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64)) >>> 56).ult 136#64
      · symm; exact decide_eq_false (fun hlt => by have := hiff.mpr hlt; rw [h] at this; cases this)
      · symm; exact decide_eq_true (hiff.mp h)
    by_cases hMk : rem * htCarryT ly + tDec < MERKLE_RADIX
    · -- Both checks pass: store `auth0` at `ADDR_AUTH0` and call `unrank_wots_mitm`
      set auth0 : Node := BitVec.ofNat 129 (rem * htCarryT ly + tDec)
      set rk := X % N_HTX ly
      set wdigs := unrankWots ly rk
      have hdec_eq : decRes = some (wdigs, auth0) := by
        simp only [decRes, decodeHWotsCarry, auth0Reconstruct, X, tDec, rem, rk, wdigs, auth0,
          hHit, hMk, ↓reduceIte]
      rw [hdec_eq]
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 97) := by
        have hmkl2 : rv64_mulhu (BitVec.ofNat 64 (rem % 2 ^ 64)) (BitVec.ofNat 64 (htCarryT ly)) +
            BitVec.ofNat 64 (rem / 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) +
            (if (BitVec.ofNat 64 (rem % 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) + BitVec.ofNat 64 tDec).ult (BitVec.ofNat 64 tDec) = true
             then 1 else 0) = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := hmkl.2.1
        have ha0Lo : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))) = BitVec.ofNat 64 (rem % 2 ^ 64) := hsig.auth0Lo ⟨ly, hly⟩
        have ha0Hi : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)) = BitVec.ofNat 64 (rem / 2 ^ 64) := hsig.auth0Hi ⟨ly, hly⟩
        simp only [hu4, SymState.toState_pc, hvSymAuth0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hregHC .x10 (by decide), hx8, hx9, hu2_10, hmem3,
          show (4#64 : Word).toNat % 64 = 4 from rfl, show (56#64 : Word).toNat % 64 = 56 from rfl, BitVec.add_zero,
          hremAddr, hremAddr', hremAddr8, hremAddr8', hmeta.2.2.2.2.2.2.1,
          ha0Lo, ha0Hi, hremu_eq, hmkl2, hu4_ult,
          hMk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      -- `[97..102]` hvAuth0St
      have hsubSt : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) hvAuth0St := by
        simpa [hvAuth0St, sliceCode] using CodeAt.sub hcode 97 6 (by decide)
      have hstSt := symRun_reloc hvSymAuth0St hvIndepAuth0St hsubSt u4 hu4pc
        (by simp only [Result.obligs, hvSymAuth0St.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
              show accessValid 4960#64 8 = true by decide, show accessValid 4968#64 8 = true by decide,
              show accessValid 4976#64 8 = true by decide, and_self])
      set u5 := hvSymAuth0St.res.st.toState u4 _ with hu5
      have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 103) := by
        simp only [hu5, SymState.toState_pc, hvSymAuth0St.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregSt : RegsPreserved [.x5, .x10] u4 u5 := SymState.regsPreserved hvPresAuth0St u4 _
      have hmemSt : MemEqOutside [(0x1360, 0x1378)] u4 u5 := by
        apply SymState.memEqOutside u4 _
        intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
        simp only [hvSymAuth0St.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
      have hnd := hmkl.2.2.2 hMk
      have hnd0 : nodeLo0 auth0 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) % 2 ^ 64) := hnd.1.trans hmkl.1
      have hnd1 : nodeLo1 auth0 = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := hnd.2.1.trans hmkl.2.1
      have hnd2 : BitVec.ofNat 64 (nodeHiBit auth0) = 0#64 := hnd.2.2
      have ha0_u5 : NodeAt u5 ADDR_AUTH0 auth0 :=
        ⟨by simp only [ADDR_AUTH0, hu5, SymState.toState_getMem, hvSymAuth0St.res, memEval, Addr.eval, E.eval,
              BitVec.reduceEq, ↓reduceIte, hu4_30, hnd0],
         by rw [show ADDR_AUTH0 + 8#64 = 4968#64 from rfl]
            simp only [hu5, SymState.toState_getMem, hvSymAuth0St.res, memEval, Addr.eval, E.eval,
              BitVec.reduceEq, ↓reduceIte, hu4_31, hnd1],
         by rw [show ADDR_AUTH0 + 16#64 = 4976#64 from rfl]
            simp only [hu5, SymState.toState_getMem, hvSymAuth0St.res, memEval, Addr.eval, E.eval,
              BitVec.reduceEq, ↓reduceIte, hnd2]⟩
      -- `[103]` jal unrank_wots_mitm
      have hf103 : fetch image u5 = some (.base (.JAL .x1 (-3620#21))) := by
        rw [CodeAt.fetch_at hcode 103 0x9dcff0ef#32 hv_insn_103 u5 hu5pc]; rfl
      have hj103 := Steps.of_jal_ra hf103
      set u5j := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 (-3620#21)) with hu5j
      have hu5jpc : u5j.pc = base - 0xc88#64 := by
        rw [hu5j]; change u5.pc + signExtend21 (-3620#21) = _
        rw [hu5pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 103) + signExtend21 (-3620#21) = -0xc88#64 by decide,
          BitVec.sub_eq_add_neg]
      have hu5j_ra : u5j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 104) := by
        rw [hu5j, jal_getReg_x1, hu5pc, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 103) + 4#64 = BitVec.ofNat 64 (4 * 104) from rfl]
        exact bv_ret_align hcode 104
      have hbaseU4 : (base - 0xc88#64).toNat % 4 = 0 := by
        rw [BitVec.toNat_sub, show (0xc88#64 : Word).toNat = 0xc88 from rfl]; omega
      have hmem5_s : MemEqOutside [(0x1360, 0x1378)] s u5j := fun a ha => by
        rw [hu5j, jal_getMem, hmemSt a ha, hmem4]
      have hro5 : RodataAt u5j := hro.of_memEqOutside hmem5_s (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide)
      have hdpA5 : Dp0InMem u5j ADDR_DP0_A 11 43 419 := hdpA.of_memEqOutside hmem5_s (by decide) (by decide)
        (by unfold ADDR_DP0_A MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_A; decide)
      have hdpB5 : Dp0InMem u5j ADDR_DP0_B 11 53 471 := hdpB.of_memEqOutside hmem5_s (by decide) (by decide)
        (by unfold ADDR_DP0_B MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_B; decide)
      have hcum5 : CumAInMem u5j := hcum.of_memEqOutside hmem5_s (by intro r hr; simp at hr; subst hr; decide)
      have hu5j_2 : u5j.getReg .x2 = sp := by
        rw [hu5j, jal_getReg_ne _ _ _ (by decide), hregSt .x2 (by decide), hreg_s4 .x2 (by decide), hx2]
      have hrk_lt : rk < N_HTX ly := Nat.mod_lt X (nHtx_pos ly)
      obtain ⟨t, stU, cycU, hstU_le, hcycU_le, hstU, htpc, hwdT, _, hs1iT, hregU, hmemU⟩ :=
        unrankWotsMitm_spec huwm hdm128 hbaseU4 ly rk hly hrk_lt u5j hu5jpc hro5 hdpA5 hdpB5 hcum5
          (by rw [hu5j_2]; exact hsp8) (by rw [hu5j_2]; exact hspLo) (by rw [hu5j_2]; exact hspHi)
          (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]; simp [hu5, hvSymAuth0St.res, RegFile.get, E.eval, hreg_s4 .x8 (by decide), hx8])
          (by rw [hu5j, jal_getReg_ne _ _ _ (by decide), hregSt .x11 (by decide), hregA0 .x11 (by decide), hregHC .x11 (by decide), hu2_11])
          (by rw [hu5j, jal_getReg_ne _ _ _ (by decide), hregSt .x12 (by decide), hregA0 .x12 (by decide), hregHC .x12 (by decide), hu2_12])
      rw [hu5j_ra] at htpc; rw [hu5j_2] at hmemU
      have hregJ5 : RegsPreserved [.x1] u5 u5j := fun r hr => by rw [hu5j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
      have hregAll : RegsPreserved callerClob s t :=
        (((hreg_s4.trans (hregSt.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregJ5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          hregU (fun _ h => h) (fun _ h => h))
      have ha0T : NodeAt t ADDR_AUTH0 auth0 :=
        (show NodeAt u5j ADDR_AUTH0 auth0 from ⟨by rw [hu5j, jal_getMem]; exact ha0_u5.1,
          by rw [hu5j, jal_getMem]; exact ha0_u5.2.1, by rw [hu5j, jal_getMem]; exact ha0_u5.2.2⟩).of_memEqOutside hmemU
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (change (4960 : Nat) < _ ∨ _ ≤ 4960; omega))
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (change (4968 : Nat) < _ ∨ _ ≤ 4968; omega))
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (change (4976 : Nat) < _ ∨ _ ≤ 4976; omega))
      have hstAll : Steps image s (6 + 1 + kDm + 2 + 18 + 6 + 1 + stU)
          (6 + 1 + cycDm + 2 + hvSymAuth0.res.cycles + 6 + 1 + cycU) t :=
        Steps.of_eq (hstDP.trans (hj76.trans (hstDm.trans (hstHC.trans (hstA0.trans (hstSt.trans (hj103.trans hstU)))))))
          (by simp [hvSymDmPrep.res, hvSymHitChk.res, hvSymAuth0.res, hvSymAuth0St.res]; omega)
          (by simp [hvSymDmPrep.res, hvSymHitChk.res, hvSymAuth0St.res]; omega)
      have hcycA0 : hvSymAuth0.res.cycles ≤ 90 := by decide
      refine ⟨t, _, _, hstAll, hregAll,
        fun a ha => by
          rw [hmemU a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> first | exact ha (0x1260, 0x1318) (by simp) | exact ha (sp.toNat - 112, sp.toNat) (by simp)),
              hmem5_s a (by intro r hr; simp at hr; subst hr; rcases ha (0x1360, 0x1380) (by simp) with h | h <;> omega)],
        htpc, (unrankWots_validX hrk_lt).1, hwdT, hs1iT, ha0T, by omega, by omega⟩
    · -- `auth0Reconstruct` failed → branched to `hv_fail` (`[255]`)
      have hdec_eq : decRes = none := by
        simp only [decRes, decodeHWotsCarry, auth0Reconstruct, X, tDec, rem, hHit, hMk, ↓reduceIte]
      rw [hdec_eq]
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 255) := by
        have hmkl2 : rv64_mulhu (BitVec.ofNat 64 (rem % 2 ^ 64)) (BitVec.ofNat 64 (htCarryT ly)) +
            BitVec.ofNat 64 (rem / 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) +
            (if (BitVec.ofNat 64 (rem % 2 ^ 64) * BitVec.ofNat 64 (htCarryT ly) + BitVec.ofNat 64 tDec).ult (BitVec.ofNat 64 tDec) = true
             then 1 else 0) = BitVec.ofNat 64 ((rem * htCarryT ly + tDec) / 2 ^ 64) := hmkl.2.1
        have ha0Lo : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1))) = BitVec.ofNat 64 (rem % 2 ^ 64) := hsig.auth0Lo ⟨ly, hly⟩
        have ha0Hi : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (ly + 1) + 8)) = BitVec.ofNat 64 (rem / 2 ^ 64) := hsig.auth0Hi ⟨ly, hly⟩
        simp only [hu4, SymState.toState_pc, hvSymAuth0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hreg_s3 .x8 (by decide), hreg_s3 .x9 (by decide), hregHC .x10 (by decide), hx8, hx9, hu2_10, hmem3,
          show (4#64 : Word).toNat % 64 = 4 from rfl, show (56#64 : Word).toNat % 64 = 56 from rfl, BitVec.add_zero,
          hremAddr, hremAddr', hremAddr8, hremAddr8', hmeta.2.2.2.2.2.2.1,
          ha0Lo, ha0Hi, hremu_eq, hmkl2, hu4_ult,
          hMk, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstFail : Steps image s (6 + 1 + kDm + 2 + 18) (6 + 1 + cycDm + 2 + hvSymAuth0.res.cycles) u4 :=
        Steps.of_eq (hstDP.trans (hj76.trans (hstDm.trans (hstHC.trans hstA0))))
          (by simp [hvSymDmPrep.res, hvSymHitChk.res, hvSymAuth0.res]; omega)
          (by simp [hvSymDmPrep.res, hvSymHitChk.res]; omega)
      have hcycA0 : hvSymAuth0.res.cycles ≤ 90 := by decide
      exact ⟨u4, _, _, hstFail, hreg_s4, fun a _ => hmem4 a, hu4pc, by omega, by omega⟩
  · -- `decodeHWotsCarry` failed → branched to `hv_fail` (`[255]`)
    have hdec_eq : decRes = none := by
      simp only [decRes, decodeHWotsCarry, X, hHit, ↓reduceIte]
    rw [hdec_eq]
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 255) := by
      simp only [hu3, SymState.toState_pc, hvSymHitChk.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hreg_s2 .x9 (by decide), hx9, hmem2, hmeta.2.2.2.2.2.2.2.2.1, hu2_10, hultHit,
        hHit, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hstFail : Steps image s (6 + 1 + kDm + 2) (6 + 1 + cycDm + 2) u3 :=
      Steps.of_eq (hstDP.trans (hj76.trans (hstDm.trans hstHC)))
        (by simp [hvSymDmPrep.res, hvSymHitChk.res]; omega)
        (by simp [hvSymDmPrep.res, hvSymHitChk.res]; omega)
    exact ⟨u3, _, _, hstFail, hreg_s3, fun a _ => hmem3 a, hu3pc, by omega, by omega⟩

/-! ### Part 3: Full Single HT Layer Composition (`[21..252]` ↔ `Scheme.verifyHtLayerM`) -/

/-- Complete lockstep specification of one iteration of `hv_layer_loop` (`[21..252]`)
    matching `Scheme.verifyHtLayerM gd p carryMsg ly hly curLeft curRight` (pilot: message residue,
    late restoration of the opposite top half on layer 3). -/
theorem hv_layer_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_ht_verify)
    (hdm144 : CodeAt image (base - 0x119c#64) CODE_divmod_144_nhtx)
    (hdm128 : CodeAt image ((base - 0xc88#64) - 0x4b0#64) CODE_divmod_128_64)
    (huwm : CodeAt image (base - 0xc88#64) CODE_unrank_wots_mitm)
    (hrc : CodeAt image (base - 0x1250#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0x12a0#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0x12d4#64) CODE_hout_nodem)
    (hrb : CodeAt image (base + 0x460#64) CODE_VF_restore_byte)
    (hrp : CodeAt image (base - 0x13f8#64) CODE_VF_restore_product)
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat + 160 ≤ RODATA_LO)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node)
    (hq0 : p.authTopRem % 256 = 0) (hcarry : carryMsg < HMSG_T_MSG)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
<<<<<<< ours
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 418)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 54 463)
||||||| base
    (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 418)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 54 463)
=======
    (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 419)
    (hdpB : Dp0InMem s ADDR_DP0_B 11 53 471)
>>>>>>> theirs
    (hcum : CumAInMem s)
    (hL : NodeAt s (sp + 104#64) curLeft) (hR : NodeAt s (sp + 128#64) curRight)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 21))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly) :
<<<<<<< ours
    SimRun image s (verifyHtLayerM gd p carryMsg ly hly curLeft curRight)
      (if ly = 2 then 37000 else if ly = 3 then 18326 else 18300)
||||||| base
    SimRun image s (verifyHtLayerM gd p authTop ly hly curLeft curRight)
      (if ly = 2 then 37000 else 18300)
=======
    SimRun image s (verifyHtLayerM gd p authTop ly hly curLeft curRight)
      (if ly = 2 then 34600 else 17400)
>>>>>>> theirs
      (fun t res c =>
        RegsPreserved hvLayerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380), (0x1600, 0x1780),
<<<<<<< ours
                      (sp.toNat - 112, sp.toNat), (sp.toNat + 104, sp.toNat + 152), (0x1340, 0x1358)] s t ∧
        c.steps ≤ (if ly = 2 then 37000 else if ly = 3 then 18326 else 18300) ∧
        c.cycles ≤ (if ly = 2 then 107100 else if ly = 3 then 76638 else 76600) ∧
||||||| base
                      (sp.toNat - 112, sp.toNat), (sp.toNat + 104, sp.toNat + 152)] s t ∧
        c.steps ≤ (if ly = 2 then 37000 else 18300) ∧
        c.cycles ≤ (if ly = 2 then 107100 else 76600) ∧
=======
                      (sp.toNat - 112, sp.toNat), (sp.toNat + 104, sp.toNat + 152)] s t ∧
        c.steps ≤ (if ly = 2 then 34600 else 17400) ∧
        c.cycles ≤ (if ly = 2 then 108400 else 76100) ∧
>>>>>>> theirs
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
  have hEc := hv_hwots_ecall_spec hcode hsp8 hspLo hspHi gd carryMsg p ly hly curLeft curRight
    s hro hsig hd hL hR hpc hx2 hx8
  have hlf_pow : gd.htLeafAt ly < 2 ^ htHeight ly := gd_htLeafAt_lt_pow gd hly
  have hlf_4096 : gd.htLeafAt ly < 4096 := lt_trans hlf_pow (by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)
  unfold verifyHtLayerM
<<<<<<< ours
  refine SimRun.bind_to hEc (k2 := (if ly = 2 then 37000 else if ly = 3 then 18326 else 18300) - 49)
    (fun u1 wa c0 hP0 _ => by
||||||| base
  refine SimRun.bind_to hEc (k2 := (if ly = 2 then 37000 else 18300) - 49) (fun u1 wa c0 hP0 _ => by
=======
  refine SimRun.bind_to hEc (k2 := (if ly = 2 then 34600 else 17400) - 49) (fun u1 wa c0 hP0 _ => by
>>>>>>> theirs
    obtain ⟨hu1pc, hu1_9, hu1_12, hu1_18, hu1_19, hm0, hm8, hm16, hreg0, hmem0, hst0, hcyc0, _, _⟩ := hP0
    have hro1 : RodataAt u1 := hro.of_memEqOutside hmem0 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; decide)
    have hsig1 : SigInMem u1 p := hsig.of_memEqOutside hmem0
      (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
    have hdpA1 : Dp0InMem u1 ADDR_DP0_A 11 43 419 := hdpA.of_memEqOutside hmem0 (by decide) (by decide)
      (by unfold ADDR_DP0_A MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_A; decide)
    have hdpB1 : Dp0InMem u1 ADDR_DP0_B 11 53 471 := hdpB.of_memEqOutside hmem0 (by decide) (by decide)
      (by unfold ADDR_DP0_B MEMORY_BYTES; decide) (by intro r hr; simp at hr; subst hr; unfold ADDR_DP0_B; decide)
    have hcum1 : CumAInMem u1 := hcum.of_memEqOutside hmem0 (by intro r hr; simp at hr; subst hr; decide)
    have hu1_2 : u1.getReg .x2 = sp := by rw [hreg0 .x2 (by decide), hx2]
    have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 ly := by rw [hreg0 .x8 (by decide), hx8]
    obtain ⟨u2, stP, cycP, hstP, hregP, hmemP, hpost⟩ :=
      hv_hwots_post_spec hcode hdm144 hdm128 huwm hbase4 hsp8 hspLo (by omega) p ly hly wa
        u1 hro1 hsig1 hdpA1 hdpB1 hcum1 hu1pc hu1_2 hu1_8 hu1_9 hu1_12 hm0 hm8 hm16
    have hmem2_s : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380),
        (sp.toNat - 112, sp.toNat)] s u2 := fun a ha => by
      rw [hmemP a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> first | exact ha (0x1260, 0x1318) (by simp) | exact ha (0x1360, 0x1380) (by simp) | exact ha (sp.toNat - 112, sp.toNat) (by simp)),
          hmem0 a (by intro r hr; simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp))]
    have hreg2_s : RegsPreserved hvLayerClob s u2 :=
      (hreg0.mono (by decide)).trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h)
    cases hdec : decodeHWotsCarry ly wa with
    | none =>
      dsimp only
      simp only [hdec] at hpost
      obtain ⟨hu2pc, hstP_le, hcycP_le⟩ := hpost
      refine (SimRun.of_steps_val none hstP).conseq (by split_ifs <;> omega) ?_
      rintro t' r' c1 ⟨rfl, rfl, rfl⟩ _
      refine ⟨hreg2_s,
        fun a ha => hmem2_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1260, 0x1318) (by simp) | exact ha (0x1360, 0x1380) (by simp) | exact ha (sp.toNat - 112, sp.toNat) (by simp)),
        by simp only [ExecCost.add, ExecCost.zero, hst0]; split_ifs <;> omega,
        by simp only [ExecCost.add, ExecCost.zero, hcyc0, ORACLE_QUERY_RISCV_CYCLES]; split_ifs <;> omega,
        hu2pc⟩
    | some dt =>
      rcases dt with ⟨wdigs, tDec⟩
      dsimp only
      simp only [hdec] at hpost
      cases ha0 : auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
      | none =>
        dsimp only
        simp only [ha0] at hpost
        obtain ⟨hu2pc, hstP_le, hcycP_le⟩ := hpost
        refine (SimRun.of_steps_val none hstP).conseq (by split_ifs <;> omega) ?_
        rintro t' r' c1 ⟨rfl, rfl, rfl⟩ _
        refine ⟨hreg2_s,
          fun a ha => hmem2_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1260, 0x1318) (by simp) | exact ha (0x1360, 0x1380) (by simp) | exact ha (sp.toNat - 112, sp.toNat) (by simp)),
          by simp only [ExecCost.add, ExecCost.zero, hst0]; split_ifs <;> omega,
          by simp only [ExecCost.add, ExecCost.zero, hcyc0, ORACLE_QUERY_RISCV_CYCLES]; split_ifs <;> omega,
          hu2pc⟩
      | some auth0 =>
        dsimp only
        simp only [ha0] at hpost
        obtain ⟨hu2pc, hvalid, hwd2, hs1i2, ha0_2, hstP_le, hcycP_le⟩ := hpost
        have hro2 : RodataAt u2 := hro.of_memEqOutside hmem2_s
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega)
        have hsig2 : SigInMem u2 p := hsig.of_memEqOutside hmem2_s
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
        have hd2 : DigestInMem u2 gd carryMsg := hd.of_memEqOutside hmem2_s
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
        have hu2_2 : u2.getReg .x2 = sp := by rw [hregP .x2 (by decide), hu1_2]
        have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 ly := by rw [hregP .x8 (by decide), hu1_8]
        have hu2_9 : u2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
          rw [hregP .x9 (by decide), hu1_9]
        have hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 (htTree ly gd.posNat) := by
          rw [hregP .x18 (by decide), hu1_18]
        have hu2_19 : u2.getReg .x19 = BitVec.ofNat 64 (gd.htLeafAt ly) := by
          rw [hregP .x19 (by decide), hu1_19]
        have hch := hv_chains_leaf_spec hcode hrc hhnm ly (htTree ly gd.posNat) (gd.htLeafAt ly) wdigs p
          hly hlf_4096 hvalid u2 hro2 hsig2 hwd2 hs1i2 hu2pc hu2_8 hu2_9 hu2_18 hu2_19
        have hchP := SimRun.steps_then hstP hch
        -- Rewrite the remaining monadic computation as `(chains+leaf) >>= fun leafM => climbComp leafM`
        set climbComp : Node → OracleComp HashSpec (Option ((Node × Node) × BitVec 256)) := fun leafM =>
          if ly < 3 then do
            let h := htHeight ly
            let midAuth := sliceMerkle p (htMerkleOff ly) (h - 2)
            let authList := auth0 :: midAuth
            let (curH, _) ← htVerifyClimbM ly (htTree ly gd.posNat) authList (h - 1) 0 (gd.htLeafAt ly) leafM 0
            let topIdx := htMerkleOff ly + (h - 2)
            let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
            let topBit := (gd.htLeafAt ly / 2 ^ (h - 1)) % 2
            let pair := if topBit = 0 then (curH, topS) else (topS, curH)
            pure (some (pair, 0))
          else do
            let midAuth := sliceMerkle p (htMerkleOff 3) 7
            let (x, _) ← htVerifyClimbM 3 (htTree ly gd.posNat) (auth0 :: midAuth) 8 0 (gd.htLeafAt ly) leafM 0
            match authTopRestore p.authTopRem carryMsg x with
            | none => pure none
            | some y =>
                let (left, right) := if gd.htLeafAt ly / 256 = 0 then (x, y) else (y, x)
                let finalRaw ← hQuery (wireH 3 (htTree ly gd.posNat) 0 8 left right)
                pure (some ((0, 0), finalRaw))
        have htail_eq :
            (do let s1i := step1Idx ly wdigs
                let ends ← htVerifyChainsM ly (htTree ly gd.posNat) (gd.htLeafAt ly) s1i (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
                let leafRaw ← hQuery (wireWotsLeaf ly (htTree ly gd.posNat) (gd.htLeafAt ly) ends)
                let leafM := merkleNodeOf leafRaw
                if ly < 3 then do
                  let h := htHeight ly
                  let midAuth := sliceMerkle p (htMerkleOff ly) (h - 2)
                  let authList := auth0 :: midAuth
                  let (curH, _) ← htVerifyClimbM ly (htTree ly gd.posNat) authList (h - 1) 0 (gd.htLeafAt ly) leafM 0
                  let topIdx := htMerkleOff ly + (h - 2)
                  let topS := if ht : topIdx < N_MERKLE_UNCARRY then p.merkle ⟨topIdx, ht⟩ else 0
                  let topBit := (gd.htLeafAt ly / 2 ^ (h - 1)) % 2
                  let pair := if topBit = 0 then (curH, topS) else (topS, curH)
                  pure (some (pair, 0))
                else do
                  let midAuth := sliceMerkle p (htMerkleOff 3) 7
                  let (x, _) ← htVerifyClimbM 3 0 (auth0 :: midAuth) 8 0 (gd.htLeafAt ly) leafM 0
                  match authTopRestore p.authTopRem carryMsg x with
                  | none => pure none
                  | some y =>
                      let (left, right) := if gd.htLeafAt ly / 256 = 0 then (x, y) else (y, x)
                      let finalRaw ← hQuery (wireH 3 0 0 8 left right)
                      pure (some ((0, 0), finalRaw))) =
            (do let ends ← htVerifyChainsM ly (htTree ly gd.posNat) (gd.htLeafAt ly) (step1Idx ly wdigs) (htChainOff ly) wdigs p (htL ly) 0 (htChainOff ly) []
                let leafRaw ← hQuery (wireWotsLeaf ly (htTree ly gd.posNat) (gd.htLeafAt ly) ends)
                pure (merkleNodeOf leafRaw)) >>= fun leafM => climbComp leafM := by
          simp only [bind_assoc, pure_bind]
          refine congrArg _ (funext fun ends => ?_)
          refine congrArg _ (funext fun leafRaw => ?_)
          dsimp only [climbComp]
          by_cases h3 : ly < 3
          · simp only [h3, ↓reduceIte]
          · have hly3 : ly = 3 := by omega
            subst hly3
            simp only [lt_irrefl, ↓reduceIte, gd_htTree_3 gd] <;> rfl
        refine (congrArg (fun c => SimRun image u1 c _ _) htail_eq).mpr ?_
        refine SimRun.bind_to hchP (k2 := 26 + 67 * htClimbN ly + (if ly = 3 then 26 else 0))
          (fun u3 leafM c1 hP1 _ => by
          obtain ⟨c1', ⟨hu3pc, hu3_20, hu3_21, hu3_22, hregCh, hmemCh, hstCh, hcycCh, _, _⟩, _, hc1_eq⟩ := hP1
          have hmem3_s : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380),
              (0x1600, 0x1780), (sp.toNat - 112, sp.toNat)] s u3 := fun a ha => by
            rw [hmemCh a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1600, 0x1780) (by simp)),
                hmem2_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1260, 0x1318) (by simp) | exact ha (0x1360, 0x1380) (by simp) | exact ha (sp.toNat - 112, sp.toNat) (by simp))]
          have hro3 : RodataAt u3 := hro.of_memEqOutside hmem3_s
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega)
          have hsig3 : SigInMem u3 p := hsig.of_memEqOutside hmem3_s
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
          have hd3 : DigestInMem u3 gd carryMsg := hd.of_memEqOutside hmem3_s
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
          have ha0_3 : NodeAt u3 ADDR_AUTH0 auth0 := ha0_2.of_memEqOutside hmemCh
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide)
          have hclimb := hv_climb_finish_spec hcode hhmm hhnm hrb hrp hsp8 (by omega) hspHi
            ly (htTree ly gd.posNat) (gd.htLeafAt ly) carryMsg p auth0 leafM hly hlf_pow hq0 hcarry
            u3 hro3 hsig3 ha0_3 hd3.carry hu3pc
            (by rw [hregCh .x2 (by decide), hu2_2])
            (by rw [hregCh .x8 (by decide), hu2_8])
            (by rw [hregCh .x9 (by decide), hu2_9])
            (by rw [hregCh .x18 (by decide), hu2_18])
            (by rw [hregCh .x19 (by decide), hu2_19])
            hu3_20 hu3_21 hu3_22
          refine hclimb.conseq le_rfl ?_
          rintro t' res c2 ⟨hregCl, hmemCl, hstCl, hcycCl, hresCl⟩ _
          have hregAll : RegsPreserved hvLayerClob s t' :=
            (hreg2_s.trans (hregCh.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
              (hregCl.mono (by decide)) (fun _ h => h) (fun _ h => h)
          have hmemAll : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1318), (0x1360, 0x1380),
              (0x1600, 0x1780), (sp.toNat - 112, sp.toNat), (sp.toNat + 104, sp.toNat + 152), (0x1340, 0x1358)] s t' :=
            fun a ha => by
              rw [hmemCl a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1340, 0x1358) (by simp) | exact ha (sp.toNat + 104, sp.toNat + 152) (by simp)),
                  hmem3_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact ha (0x1000, 0x1060) (by simp) | exact ha (0x1260, 0x1318) (by simp) | exact ha (0x1360, 0x1380) (by simp) | exact ha (0x1600, 0x1780) (by simp) | exact ha (sp.toNat - 112, sp.toNat) (by simp))]
          refine ⟨hregAll, hmemAll, ?_, ?_, hresCl⟩
          · simp only [hc1_eq, ExecCost.add, ExecCost.zero, hst0]
            rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
              (simp only [htL, htV, htClimbN, htHeight, Nat.reduceEqDiff, ↓reduceIte] at hstP_le hstCh hstCl ⊢; clear * - hstP_le hstCh hstCl; omega)
          · simp only [hc1_eq, ExecCost.add, ExecCost.zero, hcyc0, ORACLE_QUERY_RISCV_CYCLES] at hcycCh ⊢
            rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
              (simp only [htL, htV, htClimbN, htHeight, Nat.reduceEqDiff, ↓reduceIte] at hcycP_le hcycCh hcycCl ⊢; clear * - hcycP_le hcycCh hcycCl; omega))
          (by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
                (simp only [htL, htV, htClimbN, htHeight, Nat.reduceEqDiff, ↓reduceIte] at hstP_le ⊢; omega)))
    (by split_ifs <;> omega)

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyLayer
