import ShrincsGolfCandidate.M167_2832.Machine.SVExpand
import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1

/-!
# `M167_2832` Complete `CODE_unpack_sig` Specification (`VfUnpackSigProof.lean`)

Composes `VfUnpackSigSmall`, `VfUnpackSigR2`, `VfUnpackSigR0c`, and `VfUnpackSigR0m1`
with stack save/restore to prove `unpackSig_spec` matching `Codec.decodeSig` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall

set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0c
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1

private def usSave     : List (BitVec 32) := sliceCode CODE_unpack_sig 0   10
private def usR0mInit  : List (BitVec 32) := sliceCode CODE_unpack_sig 183 2
private def usR1Init   : List (BitVec 32) := sliceCode CODE_unpack_sig 201 4
private def usOkExit   : List (BitVec 32) := sliceCode CODE_unpack_sig 223 2
private def usFailExit : List (BitVec 32) := sliceCode CODE_unpack_sig 225 1
private def usRestore  : List (BitVec 32) := sliceCode CODE_unpack_sig 226 10

shrincs_block usSymSave     := symRun {} usSave     0x1000#64 14
shrincs_block usSymR0mInit  := symRun {} usR0mInit  0x1000#64 4
shrincs_block usSymR1Init   := symRun {} usR1Init   0x1000#64 6
shrincs_block usSymOkExit   := symRun {} usOkExit   0x1000#64 4
shrincs_block usSymFailExit := symRun {} usFailExit 0x1000#64 4
shrincs_block usSymRestore  := symRun {} usRestore  0x1000#64 14

private theorem usIndepSave     : allPcIndep usSave     = true := rfl
private theorem usIndepR0mInit  : allPcIndep usR0mInit  = true := rfl
private theorem usIndepR1Init   : allPcIndep usR1Init   = true := rfl
private theorem usIndepOkExit   : allPcIndep usOkExit   = true := rfl
private theorem usIndepFailExit : allPcIndep usFailExit = true := rfl
private theorem usIndepRestore  : allPcIndep usRestore  = true := rfl

private theorem usMemR0mInit  : usSymR0mInit.res.st.mem  = [] := rfl
private theorem usMemR1Init   : usSymR1Init.res.st.mem   = [] := rfl
private theorem usMemOkExit   : usSymOkExit.res.st.mem   = [] := rfl
private theorem usMemFailExit : usSymFailExit.res.st.mem = [] := rfl
private theorem usMemRestore  : usSymRestore.res.st.mem  = [] := rfl

private theorem us_ret_236 : CODE_unpack_sig[236]? = some 0x00008067#32 := by decide

/-! ### Stack Restore (`[226..236]`) and Complete `unpackSig_spec` -/

private theorem us_restore_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u : MachineState) (hupc : u.pc = base + BitVec.ofNat 64 (4 * 226))
    (hu_sp : u.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 80))
    (hkeep : u.getReg .x3 = s.getReg .x3 ∧ u.getReg .x4 = s.getReg .x4 ∧
             u.getReg .x24 = s.getReg .x24 ∧ u.getReg .x25 = s.getReg .x25 ∧
             u.getReg .x26 = s.getReg .x26 ∧ u.getReg .x27 = s.getReg .x27)
    (hsaved :
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 0)) = s.getReg .x1 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 1)) = s.getReg .x8 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 2)) = s.getReg .x9 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 3)) = s.getReg .x18 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 4)) = s.getReg .x19 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 5)) = s.getReg .x20 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 6)) = s.getReg .x21 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 7)) = s.getReg .x22 ∧
      u.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 8)) = s.getReg .x23)
    (hsp_eq : s.getReg .x2 = sp) :
    ∃ t : MachineState,
      Steps image u 11 11 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = u.getReg .x10 ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  have hsp_toNat : ∀ k < 9, (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)).toNat = sp.toNat - 80 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_valid : ∀ k < 9, accessValid (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega) (by rw [hsp_toNat k hk]; omega)
  have hld : ∀ (k : Nat) (off : Word), off = BitVec.ofNat 64 (8 * k) →
      BitVec.ofNat 64 (sp.toNat - 80) + off = BitVec.ofNat 64 (sp.toNat - 80 + 8 * k) :=
    fun k off ho => by rw [ho]; exact bv_ofNat_add _ _
  have hsubR : CodeAt image (base + BitVec.ofNat 64 (4 * 226)) usRestore := by
    simpa [usRestore] using CodeAt.sub hcode 226 10 (by decide)
  have hstR := symRun_reloc usSymRestore usIndepRestore hsubR u hupc
    (by simp only [Result.obligs, usSymRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu_sp, BitVec.add_zero, and_true, hld 1 8#64 rfl, hld 2 16#64 rfl, hld 3 24#64 rfl,
          hld 4 32#64 rfl, hld 5 40#64 rfl, hld 6 48#64 rfl, hld 7 56#64 rfl, hld 8 64#64 rfl]
        exact ⟨hsp_valid 8 (by decide), hsp_valid 7 (by decide), hsp_valid 6 (by decide),
          hsp_valid 5 (by decide), hsp_valid 4 (by decide), hsp_valid 3 (by decide),
          hsp_valid 2 (by decide), hsp_valid 1 (by decide),
          by simpa only [Nat.mul_zero, Nat.add_zero] using hsp_valid 0 (by decide)⟩)
  set u1 := usSymRestore.res.st.toState u _ with hu1
  have hregR : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u u1 :=
    SymState.regsPreserved (by decide) u _
  have hmemR : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil usMemRestore u _
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 236) := by
    simp only [hu1, SymState.toState_pc, usSymRestore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 236 us_ret_236 u1 hu1pc
  set t := u1.setPC (u1.getReg .x1 &&& ~~~1#64) with ht
  have hsp_back : BitVec.ofNat 64 (sp.toNat - 80) + 80#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega),
      show (80#64 : Word).toNat = 80 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)]; omega
  have hu1_1 : u1.getReg .x1 = s.getReg .x1 := by
    simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, BitVec.add_zero]
    simpa only [Nat.mul_zero, Nat.add_zero] using hsaved.1
  refine ⟨t, Steps.of_eq (hstR.trans hret) (by rw [show usSymRestore.res.steps = 10 from rfl])
      (by rw [show usSymRestore.res.cycles = 10 from rfl]),
    by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hu1_1],
    by rw [ht, MachineState.getReg_setPC, hregR .x10 (by decide)],
    fun r hr => by
      have hnot : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨
          r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨
          r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
        cases r <;> simp [callerClob] at hr ⊢
      rw [ht, MachineState.getReg_setPC]
      rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [MachineState.getReg]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hsp_back, hsp_eq]
      · rw [hregR .x3 (by decide), hkeep.1]
      · rw [hregR .x4 (by decide), hkeep.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 1 8#64 rfl, hsaved.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 2 16#64 rfl, hsaved.2.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 3 24#64 rfl, hsaved.2.2.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 4 32#64 rfl, hsaved.2.2.2.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 5 40#64 rfl, hsaved.2.2.2.2.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 6 48#64 rfl, hsaved.2.2.2.2.2.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 7 56#64 rfl, hsaved.2.2.2.2.2.2.2.1]
      · simp only [hu1, SymState.toState_getReg, usSymRestore.res, RegFile.get, E.eval, BinOp.eval, hu_sp, hld 8 64#64 rfl, hsaved.2.2.2.2.2.2.2.2]
      · rw [hregR .x24 (by decide), hkeep.2.2.1]
      · rw [hregR .x25 (by decide), hkeep.2.2.2.1]
      · rw [hregR .x26 (by decide), hkeep.2.2.2.2.1]
      · rw [hregR .x27 (by decide), hkeep.2.2.2.2.2],
    fun a => by rw [ht, MachineState.getMem_setPC, hmemR]⟩

/-- Complete specification of `CODE_unpack_sig` (`0x1ccc`, 237 insns). -/
theorem unpackSig_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hll15 : CodeAt image (base - 0xec#64) CODE_load_le_15)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s) (hraw : readBuffer s 80 WIDE_BYTES = raw)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 34000 ∧ cyc ≤ 49000 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeSig raw with
       | none => t.getReg .x10 = 0#64
       | some p => t.getReg .x10 = 1#64 ∧ WideSigInMem t p) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560), (sp.toNat - 80, sp.toNat)] s t := by
  intro sp
  have hsp_eq : s.getReg .x2 = sp := rfl
  have hsp8' : sp.toNat % 8 = 0 := hsp8
  have hspLo' : 0x50000 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ RODATA_LO := hspHi
  have hsp_neg : ∀ k < 9, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - (80 - 8 * k)) =
      BitVec.ofNat 64 (sp.toNat - 80 + 8 * k) := fun k hk => by
    rw [hsp_eq, bv_add_neg_imm (by omega), show sp.toNat - (80 - 8 * k) = sp.toNat - 80 + 8 * k by omega]
  have hsp_toNat : ∀ k < 9, (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)).toNat = sp.toNat - 80 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi'; omega)
  have hsp_valid : ∀ k < 9, accessValid (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega) (by rw [hsp_toNat k hk]; omega)
  have hsp_ne : ∀ j k, j < 9 → k < 9 → j ≠ k →
      BitVec.ofNat 64 (sp.toNat - 80 + 8 * j) ≠ BitVec.ofNat 64 (sp.toNat - 80 + 8 * k) := fun j k hj hk hne heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hsp_toNat j hj, hsp_toNat k hk] at h1; omega
  have hneg :
      s.getReg .x2 + (18446744073709551536#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 0) ∧
      s.getReg .x2 + (18446744073709551544#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 1) ∧
      s.getReg .x2 + (18446744073709551552#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 2) ∧
      s.getReg .x2 + (18446744073709551560#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 3) ∧
      s.getReg .x2 + (18446744073709551568#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 4) ∧
      s.getReg .x2 + (18446744073709551576#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 5) ∧
      s.getReg .x2 + (18446744073709551584#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 6) ∧
      s.getReg .x2 + (18446744073709551592#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 7) ∧
      s.getReg .x2 + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (sp.toNat - 80 + 8 * 8) :=
    ⟨hsp_neg 0 (by decide), hsp_neg 1 (by decide), hsp_neg 2 (by decide), hsp_neg 3 (by decide),
     hsp_neg 4 (by decide), hsp_neg 5 (by decide), hsp_neg 6 (by decide), hsp_neg 7 (by decide),
     hsp_neg 8 (by decide)⟩
  -- `[0..9]` save frame
  have hsubSave : CodeAt image base usSave := by simpa [usSave, sliceCode] using CodeAt.sub hcode 0 10 (by decide)
  have hstSave := symRun_reloc usSymSave usIndepSave hsubSave s hpc
    (by simp only [Result.obligs, usSymSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1, hneg.2.2.2.2.1, hneg.2.2.2.2.2.1,
          hneg.2.2.2.2.2.2.1, hneg.2.2.2.2.2.2.2.1, hneg.2.2.2.2.2.2.2.2, and_true]
        exact ⟨hsp_valid 8 (by decide), hsp_valid 7 (by decide), hsp_valid 6 (by decide),
          hsp_valid 5 (by decide), hsp_valid 4 (by decide), hsp_valid 3 (by decide),
          hsp_valid 2 (by decide), hsp_valid 1 (by decide), hsp_valid 0 (by decide)⟩)
  set u1 := usSymSave.res.st.toState s _ with hu1
  have hregSave : RegsPreserved [.x2] s u1 := SymState.regsPreserved (by decide) s _
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 80) := by
    simp only [hu1, SymState.toState_getReg, usSymSave.res, RegFile.get, E.eval, BinOp.eval,
      hneg.1, Nat.mul_zero, Nat.add_zero]
  have hmemSave : MemEqOutside [(sp.toNat - 80, sp.toNat)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [usSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1, hneg.2.2.2.2.1,
          hneg.2.2.2.2.2.1, hneg.2.2.2.2.2.2.1, hneg.2.2.2.2.2.2.2.1, hneg.2.2.2.2.2.2.2.2] at h1
        rw [hsp_toNat _ (by decide)] at h1; omega))]
  have hsaved :
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 0)) = s.getReg .x1 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 1)) = s.getReg .x8 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 2)) = s.getReg .x9 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 3)) = s.getReg .x18 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 4)) = s.getReg .x19 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 5)) = s.getReg .x20 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 6)) = s.getReg .x21 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 7)) = s.getReg .x22 ∧
      u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * 8)) = s.getReg .x23 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      simp only [hu1, SymState.toState_getMem, usSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2.1, hneg.2.2.2.2.1, hneg.2.2.2.2.2.1,
        hneg.2.2.2.2.2.2.1, hneg.2.2.2.2.2.2.2.1, hneg.2.2.2.2.2.2.2.2, ↓reduceIte]
      repeat first | rw [if_pos rfl] | rw [if_pos trivial] | rw [if_neg (hsp_ne _ _ (by decide) (by decide) (by decide))])
  have hro1 : RodataAt u1 := hro.of_memEqOutside hmemSave (by intro r hr; simp at hr; subst hr; exact hspHi')
  have hraw1 : readBuffer u1 80 WIDE_BYTES = raw :=
    readBuffer_of_memEqOutside hraw hmemSave (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; omega)
  -- `[10..110]` `unpackSig_small_spec`
  obtain ⟨u2, stSm, cycSm, hstSm_le, hcycSm_le, hstSm, hu2pc, hu2_19, hdigs2, hregSm, hmemSm⟩ :=
    unpackSig_small_spec hcode hllb hdml hbase4 raw u1
      (by simp only [hu1, SymState.toState_pc, usSymSave.res, E.eval]; exact bv_reloc_eq base _ _ rfl)
      hro1 hraw1
  set smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
  set digs := FracCodec.decode smallRadList smallVal
  by_cases hok : smallVal < smallRadList.prod
  · -- Valid signature: `decodeSig raw = some p`
    have hdec : decodeSig raw = some (mkDecodedSig raw digs) := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_pos hok]
    set p := mkDecodedSig raw digs
    have hp_enc : Encodable p := decodeSig_encodable hdec
    have hmid7_lt : digs.getD 9 0 < 64 := smallDig_lt hok 9 (by decide)
    have hr0c_lt : ∀ i < 134, digs.getD (10 + i) 0 < 256 := fun i hi =>
      lt_trans (smallDig_lt hok (10 + i) (by omega)) (smallRadList_getD_lt_256 (10 + i) (by omega) (by omega))
    have hr0m_lt : ∀ j < 37, digs.getD (144 + j) 0 < 256 := fun j hj =>
      lt_trans (smallDig_lt hok (144 + j) (by omega)) (smallRadList_getD_lt_256 (144 + j) (by omega) (by omega))
    have hr1_lt : ∀ c < 5, digs.getD (4 + c) 0 < 2 ^ 24 := fun c hc =>
      lt_trans (smallDig_lt hok (4 + c) (by omega)) (smallRadList_getD_carry c hc)
    have hraw2 : readBuffer u2 80 WIDE_BYTES = raw :=
      readBuffer_of_memEqOutside hraw1 hmemSm (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (right; unfold WIDE_BYTES; decide))
    -- `[111..151]` Region 2
    obtain ⟨u3, hstR2, hu3pc, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_21, hu3_22, hu3_23,
            hrLo3, hrHi3, hctrs3, hregR2, hmemR2⟩ :=
      us_region2_spec hcode hllb hbase4 raw digs hmid7_lt u2
        (by simpa [hok] using hu2pc) hraw2 hdigs2 hu2_19
    have hraw3 : readBuffer u3 80 WIDE_BYTES = raw :=
      readBuffer_of_memEqOutside hraw2 hmemR2 (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; decide)
    have hdigs3 : SmallDigsInMem u3 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR2 _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs2 k hk
    -- `[152..182]` Region 0c
    obtain ⟨u4, stR0c, hstR0c_le, hstR0c, hu4pc, hu4_8, hu4_20, hchain4, hregR0c, hmemR0c⟩ :=
      us_r0c_loop hcode hll15 hbase4 raw digs hr0c_lt 133 0 (by decide) u3 hraw3 hdigs3 hu3pc
        hu3_8 hu3_9 hu3_18 hu3_19 (by simpa using hu3_20) hu3_21 hu3_22 hu3_23 (fun k hk => by omega)
    have hraw4 : readBuffer u4 80 WIDE_BYTES = raw :=
      readBuffer_of_memEqOutside hraw3 hmemR0c (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; decide)
    have hdigs4 : SmallDigsInMem u4 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR0c _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs3 k hk
    -- `[183..200]` Region 0m
    have hsub0mI : CodeAt image (base + BitVec.ofNat 64 (4 * 183)) usR0mInit := by
      simpa [usR0mInit] using CodeAt.sub hcode 183 2 (by decide)
    have hst0mI := symRun_reloc usSymR0mInit usIndepR0mInit hsub0mI u4 hu4pc
      (by simp [Result.obligs, usSymR0mInit.res, Oblig.all])
    set u4m := usSymR0mInit.res.st.toState u4 _ with hu4m
    have hreg0mI : RegsPreserved [.x9, .x18] u4 u4m := SymState.regsPreserved (by decide) u4 _
    have hmem0mI : ∀ a, u4m.getMem a = u4.getMem a := SymState.memEq_of_nil usMemR0mInit u4 _
    obtain ⟨u5, hstR0m, hu5pc, hu5_8, hmerkle5, hregR0m, hmemR0m⟩ :=
      us_r0m_loop hcode hll15 hbase4 raw digs hr0m_lt 36 0 (by decide) u4m
        (readBuffer_of_memEq hraw4 hmem0mI)
        (fun k hk => by rw [hmem0mI]; exact hdigs4 k hk)
        (by simp only [hu4m, SymState.toState_pc, usSymR0mInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg0mI .x8 (by decide), hu4_8])
        (by simp [hu4m, usSymR0mInit.res, RegFile.get, E.eval])
        (by simp [hu4m, usSymR0mInit.res, RegFile.get, E.eval])
        (by rw [hreg0mI .x19 (by decide), hregR0c .x19 (by decide), hu3_19])
        (by rw [hreg0mI .x20 (by decide), hu4_20]) (fun k hk => by omega)
    have hraw5 : readBuffer u5 80 WIDE_BYTES = raw :=
      readBuffer_of_memEqOutside (ranges := [(0x2000 + 32 * (134 + 0), 0x3560)]) hraw4 (fun a ha => by rw [hmemR0m a ha, hmem0mI])
        (by intro r hr; simp at hr; subst hr; right; unfold WIDE_BYTES; decide)
    have hdigs5 : SmallDigsInMem u5 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR0m _ (by intro r hr; simp at hr; subst hr; omega), hmem0mI]; exact hdigs4 k hk
    -- `[201..222]` Region 1
    have hsub1I : CodeAt image (base + BitVec.ofNat 64 (4 * 201)) usR1Init := by
      simpa [usR1Init] using CodeAt.sub hcode 201 4 (by decide)
    have hst1I := symRun_reloc usSymR1Init usIndepR1Init hsub1I u5 hu5pc
      (by simp [Result.obligs, usSymR1Init.res, Oblig.all])
    set u5r := usSymR1Init.res.st.toState u5 _ with hu5r
    have hreg1I : RegsPreserved [.x9, .x18, .x20] u5 u5r := SymState.regsPreserved (by decide) u5 _
    have hmem1I : ∀ a, u5r.getMem a = u5.getMem a := SymState.memEq_of_nil usMemR1Init u5 _
    obtain ⟨u6, hstR1, hu6pc, hcar6, hregR1, hmemR1⟩ :=
      us_r1_loop hcode hllb hbase4 raw digs hr1_lt 4 0 (by decide) u5r
        (readBuffer_of_memEq hraw5 hmem1I)
        (fun k hk => by rw [hmem1I]; exact hdigs5 k hk)
        (by simp only [hu5r, SymState.toState_pc, usSymR1Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg1I .x8 (by decide), hu5_8])
        (by simp [hu5r, usSymR1Init.res, RegFile.get, E.eval])
        (by simp [hu5r, usSymR1Init.res, RegFile.get, E.eval])
        (by rw [hreg1I .x19 (by decide), hregR0m .x19 (by decide), hreg0mI .x19 (by decide), hregR0c .x19 (by decide), hu3_19])
        (by simp only [hu5r, SymState.toState_getReg, usSymR1Init.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (fun k hk => by omega)
    -- `[223..224]` `a0 := 1; j [226]`
    have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 223)) usOkExit := by
      simpa [usOkExit] using CodeAt.sub hcode 223 2 (by decide)
    have hstOk := symRun_reloc usSymOkExit usIndepOkExit hsubOk u6 hu6pc
      (by simp [Result.obligs, usSymOkExit.res, Oblig.all])
    set u7 := usSymOkExit.res.st.toState u6 _ with hu7
    have hregOk : RegsPreserved [.x10] u6 u7 := SymState.regsPreserved (by decide) u6 _
    have hmemOk : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usMemOkExit u6 _
    have hmem_u1u7 : MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560)] u1 u7 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
          hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI,
          hmemR0c a (by intro r hr; simp at hr; subst hr; omega),
          hmemR2 a (by intro r hr; simp at hr; subst hr; omega),
          hmemSm a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
    have hreg_u1u7 : ∀ r, r ∈ ([.x2, .x3, .x4, .x24, .x25, .x26, .x27] : List Reg) → u7.getReg r = u1.getReg r := fun r hr => by
      have hm : ∀ (cl : List Reg), (∀ x ∈ cl, x ∉ ([.x2, .x3, .x4, .x24, .x25, .x26, .x27] : List Reg)) →
          ∀ {a b : MachineState}, RegsPreserved cl a b → b.getReg r = a.getReg r :=
        fun cl hd _ _ hp => hp r fun hx => hd _ hx hr
      rw [hm _ (by decide) hregOk, hm _ (by decide) hregR1, hm _ (by decide) hreg1I,
          hm _ (by decide) hregR0m, hm _ (by decide) hreg0mI, hm _ (by decide) hregR0c,
          hm _ (by decide) hregR2, hm _ (by decide) hregSm]
    have hsp_unch : ∀ k < 9, u7.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) =
        u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) := fun k hk =>
      hmem_u1u7 _ (by intro r hr; simp at hr; rw [hsp_toNat k hk]; rcases hr with rfl | rfl <;> omega)
    -- `[226..236]` restore + return
    obtain ⟨t, hstRes, htpc, ht10, hregFin, hmemRes⟩ :=
      us_restore_spec hcode hsp8' hspLo' hspHi' s u7
        (by simp only [hu7, SymState.toState_pc, usSymOkExit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg_u1u7 .x2 (by decide), hu1_sp])
        ⟨by rw [hreg_u1u7 .x3 (by decide), hregSave .x3 (by decide)],
         by rw [hreg_u1u7 .x4 (by decide), hregSave .x4 (by decide)],
         by rw [hreg_u1u7 .x24 (by decide), hregSave .x24 (by decide)],
         by rw [hreg_u1u7 .x25 (by decide), hregSave .x25 (by decide)],
         by rw [hreg_u1u7 .x26 (by decide), hregSave .x26 (by decide)],
         by rw [hreg_u1u7 .x27 (by decide), hregSave .x27 (by decide)]⟩
        ⟨(hsp_unch 0 (by decide)).trans hsaved.1, (hsp_unch 1 (by decide)).trans hsaved.2.1,
         (hsp_unch 2 (by decide)).trans hsaved.2.2.1, (hsp_unch 3 (by decide)).trans hsaved.2.2.2.1,
         (hsp_unch 4 (by decide)).trans hsaved.2.2.2.2.1, (hsp_unch 5 (by decide)).trans hsaved.2.2.2.2.2.1,
         (hsp_unch 6 (by decide)).trans hsaved.2.2.2.2.2.2.1, (hsp_unch 7 (by decide)).trans hsaved.2.2.2.2.2.2.2.1,
         (hsp_unch 8 (by decide)).trans hsaved.2.2.2.2.2.2.2.2⟩ hsp_eq
    have hsig : SigInMem t p := by
      have hmem_t3 : ∀ a : Word, 0x1060 ≤ a.toNat → a.toNat < 0x1090 → t.getMem a = u3.getMem a := fun a h1 h2 => by
        rw [hmemRes, hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
            hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI,
            hmemR0c a (by intro r hr; simp at hr; subst hr; omega)]
      have hmem_t4 : ∀ a : Word, 0x2000 ≤ a.toNat → a.toNat < 0x2000 + 32 * 134 → t.getMem a = u4.getMem a := fun a h1 h2 => by
        rw [hmemRes, hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
            hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI]
      have hmem_t5 : ∀ a : Word, 0x2000 + 32 * 134 ≤ a.toNat → a.toNat < 0x3560 → t.getMem a = u5.getMem a := fun a h1 h2 => by
        rw [hmemRes, hmemOk, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I]
      have hch_t : ∀ k (hk : k < 134), NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * k)) (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩) := by
        intro k hk
        have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * k)).toNat = 0x2000 + 32 * k := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 8#64).toNat = 0x2000 + 32 * k + 8 := by
          rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
        have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 16#64).toNat = 0x2000 + 32 * k + 16 := by
          rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
        exact ⟨(hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).1,
               (hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).2.1,
               (hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).2.2⟩
      refine ⟨hp_enc,
        (hmem_t3 _ (by decide) (by decide)).trans hrLo3,
        (hmem_t3 _ (by decide) (by decide)).trans hrHi3,
        fun l => (hmem_t3 _ (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hctrs3 l),
        by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 0 (by decide)).1,
        by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 0 (by decide)).2,
        fun l => by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 (l.val + 1) (by omega)).1,
        fun l => by rw [hmemRes, hmemOk]; simpa [ParsedSig.carryRem] using (hcar6 (l.val + 1) (by omega)).2,
        fun i => by have := hch_t i.val (by have := i.isLt; unfold N_STEP1 at this; omega)
                    simpa [ParsedSig.chainLike, i.isLt] using this,
        fun i => by have := hch_t (5 + i.val) (by have := i.isLt; unfold N_CHAINS at this; omega)
                    simpa [ParsedSig.chainLike, N_STEP1] using this,
        fun j => by
          have hj : j.val < 37 := j.isLt
          have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + j.val))).toNat = 0x2000 + 32 * (134 + j.val) := by
            rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + j.val)) + 8#64).toNat = 0x2000 + 32 * (134 + j.val) + 8 := by
            rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
          have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + j.val)) + 16#64).toNat = 0x2000 + 32 * (134 + j.val) + 16 := by
            rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
          exact ⟨(hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).1,
                 (hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).2.1,
                 (hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).2.2⟩⟩
    have hstTot := hstSave.trans (hstSm.trans (hstR2.trans (hstR0c.trans (hst0mI.trans (hstR0m.trans
      (hst1I.trans (hstR1.trans (hstOk.trans hstRes))))))))
    refine ⟨t, 10 + stSm + 229 + stR0c + 2 + 59 * 37 + 4 + 106 * 5 + 2 + 11,
      10 + cycSm + 229 + stR0c + 2 + 59 * 37 + 4 + 106 * 5 + 2 + 11,
      by clear * - hstSm_le hstR0c_le; omega, by clear * - hcycSm_le hstR0c_le; omega,
      Steps.of_eq hstTot
        (by rw [show usSymSave.res.steps = 10 from rfl, show usSymR0mInit.res.steps = 2 from rfl,
                show usSymR1Init.res.steps = 4 from rfl, show usSymOkExit.res.steps = 2 from rfl]; clear * -; omega)
        (by rw [show usSymSave.res.cycles = 10 from rfl, show usSymR0mInit.res.cycles = 2 from rfl,
                show usSymR1Init.res.cycles = 4 from rfl, show usSymOkExit.res.cycles = 2 from rfl]; clear * -; omega),
      htpc,
      by rw [hdec]; refine ⟨?_, hsig⟩
         rw [ht10]; simp [hu7, usSymOkExit.res, RegFile.get, E.eval],
      hregFin,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hmemRes, hmem_u1u7 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemSave a (by intro r hr; simp at hr; subst hr; omega)]⟩
  · -- Invalid signature: `decodeSig raw = none`
    have hdec : decodeSig raw = none := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_neg hok]
    have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 225)) usFailExit := by
      simpa [usFailExit] using CodeAt.sub hcode 225 1 (by decide)
    have hstFail := symRun_reloc usSymFailExit usIndepFailExit hsubFail u2 (by simpa [hok] using hu2pc)
      (by simp [Result.obligs, usSymFailExit.res, Oblig.all])
    set u3 := usSymFailExit.res.st.toState u2 _ with hu3
    have hregFail : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemFail : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usMemFailExit u2 _
    have hsp_unch : ∀ k < 9, u3.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) =
        u1.getMem (BitVec.ofNat 64 (sp.toNat - 80 + 8 * k)) := fun k hk => by
      rw [hmemFail, hmemSm _ (by intro r hr; simp at hr; rw [hsp_toNat k hk]; rcases hr with rfl | rfl <;> omega)]
    obtain ⟨t, hstRes, htpc, ht10, hregFin, hmemRes⟩ :=
      us_restore_spec hcode hsp8' hspLo' hspHi' s u3
        (by simp only [hu3, SymState.toState_pc, usSymFailExit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregFail .x2 (by decide), hregSm .x2 (by decide), hu1_sp])
        ⟨by rw [hregFail .x3 (by decide), hregSm .x3 (by decide), hregSave .x3 (by decide)],
         by rw [hregFail .x4 (by decide), hregSm .x4 (by decide), hregSave .x4 (by decide)],
         by rw [hregFail .x24 (by decide), hregSm .x24 (by decide), hregSave .x24 (by decide)],
         by rw [hregFail .x25 (by decide), hregSm .x25 (by decide), hregSave .x25 (by decide)],
         by rw [hregFail .x26 (by decide), hregSm .x26 (by decide), hregSave .x26 (by decide)],
         by rw [hregFail .x27 (by decide), hregSm .x27 (by decide), hregSave .x27 (by decide)]⟩
        ⟨(hsp_unch 0 (by decide)).trans hsaved.1, (hsp_unch 1 (by decide)).trans hsaved.2.1,
         (hsp_unch 2 (by decide)).trans hsaved.2.2.1, (hsp_unch 3 (by decide)).trans hsaved.2.2.2.1,
         (hsp_unch 4 (by decide)).trans hsaved.2.2.2.2.1, (hsp_unch 5 (by decide)).trans hsaved.2.2.2.2.2.1,
         (hsp_unch 6 (by decide)).trans hsaved.2.2.2.2.2.2.1, (hsp_unch 7 (by decide)).trans hsaved.2.2.2.2.2.2.2.1,
         (hsp_unch 8 (by decide)).trans hsaved.2.2.2.2.2.2.2.2⟩ hsp_eq
    refine ⟨t, 10 + stSm + 1 + 11, 10 + cycSm + 1 + 11,
      by clear * - hstSm_le; omega, by clear * - hcycSm_le; omega,
      Steps.of_eq (hstSave.trans (hstSm.trans (hstFail.trans hstRes)))
        (by rw [show usSymSave.res.steps = 10 from rfl, show usSymFailExit.res.steps = 1 from rfl]; clear * -; omega)
        (by rw [show usSymSave.res.cycles = 10 from rfl, show usSymFailExit.res.cycles = 1 from rfl]; clear * -; omega),
      htpc,
      by rw [hdec, ht10]; simp [hu3, usSymFailExit.res, RegFile.get, E.eval],
      hregFin,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hmemRes, hmemFail, hmemSm a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemSave a (by intro r hr; simp at hr; subst hr; omega)]⟩


/-- Inserting the three bytes implies these facts for the *decoded* fields.
    The high SMALL digits need no bounds for this argument: their contributions
    are multiples of 256, even before the 129-bit truncation. -/
theorem decoded_holes (wire : VerifyWireLaws) {raw : CompactSig} {p : ParsedSig}
    (hdec : decodeCompactSig raw = some p) :
    (stageNormalized p).authTopRem % 256 = 0 ∧ ExpandedLowerZeros p := by
  let v := expandWide raw
  have atHole (j : Nat) (hj : j = 2190 ∨ j = 2325 ∨ j = 2565) :
      (v.toNat >>> (8*j)) % 256 = 0 := by
    have b : v.extractLsb' (8*j) 8 = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, v]
      rw [wire.expandBit raw _ (by change 8*j+i < 22600; omega), if_pos (by omega)] <;> simp
    simpa only [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat b
  have za := atHole 2565 (by decide)
  have zb := atHole 2190 (by decide)
  have zc := atHole 2325 (by decide)
  have hw : decodeSig v = some (stageNormalized p) := by
    change decodeSig (expandWide raw) = _
    rw [wire.decodeStage,hdec] <;> rfl
  unfold decodeSig at hw
  cases e : FracCodec.decodeChecked smallRadList ((v.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat) with
  | none => simp [e] at hw
  | some digs =>
    have eqp : mkDecodedSig v digs = stageNormalized p := Option.some.inj (by simpa only [e] using hw)
    change (stageNormalized p).authTopRem % 256 = 0 ∧
      ((stageNormalized p).merkle ⟨12,by decide⟩).toNat % 256 = 0 ∧
      ((stageNormalized p).merkle ⟨21,by decide⟩).toNat % 256 = 0
    rw [← eqp]
    change ((v.extractLsb' (8*2565) 104).toNat + digs.getD 4 0 * 2^104) % 256 = 0 ∧
      (BitVec.ofNat 129 ((v.extractLsb' (8*2190) 120).toNat + digs.getD 156 0 * 2^120)).toNat % 256 = 0 ∧
      (BitVec.ofNat 129 ((v.extractLsb' (8*2325) 120).toNat + digs.getD 165 0 * 2^120)).toNat % 256 = 0
    simp only [BitVec.toNat_ofNat,BitVec.extractLsb'_toNat]
    exact ⟨by omega,by omega,by omega⟩

/-- Compact entry, from the first instruction of expand to the Wide decoder's return.
    In particular, neither the stack nor the three bytes beyond the compact input
    are required to contain zeros at entry. -/
theorem unpackCompact_spec (wire : VerifyWireLaws) (raw : CompactSig) (s : MachineState)
    (hpc : s.pc = 0x28b0#64) (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hlo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ t st cyc, st ≤ 36539 ∧ cyc ≤ 51539 ∧ Steps verifyImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeCompactSig raw with
       | none => t.getReg .x10 = 0#64
       | some p => t.getReg .x10 = 1#64 ∧ StagedSigInMem t p ∧ NormalizedEncodable p ∧
           (stageNormalized p).authTopRem % 256 = 0 ∧
           (p.merkle ⟨12,by decide⟩).toNat % 256 = 0 ∧
           (p.merkle ⟨21,by decide⟩).toNat % 256 = 0) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1060,0x10e0),(0x1800,0x3560),(sp.toNat-80,sp.toNat),(0x8d8,0xb60)] s t := by
  intro sp
  obtain ⟨u,se,pc,rawU,re,me⟩ := SVExpand.vf_expand_spec wire raw s hpc hraw
  have spU := re .x2 (by decide)
  have ro := hro.of_memEqOutside me (by intro r hr; simp at hr; subst r; decide)
  obtain ⟨t,st,cyc,hs,hc,su,tp,res,ru,mu⟩ :=
    unpackSig_spec codeAt_VF_unpack_sig codeAt_VF_load_le_bytes codeAt_VF_load_le_15
      codeAt_VF_divmod_limbs32 (by decide) (expandWide raw) u pc ro rawU
      (by rw [spU]; exact h8) (by rw [spU]; exact hlo) (by rw [spU]; exact hhi)
  rw [spU] at mu
  refine ⟨t,2539+st,2539+cyc,by omega,by omega,se.trans su,?_,?_,
    (re.mono (by decide)).trans ru (fun _ h => h) (fun _ h => h),?_⟩
  · rw [tp,re .x1 (by decide)]
  · rw [wire.decodeStage] at res
    cases h : decodeCompactSig raw with
    | none => simpa only [h, Option.map_none] using res
    | some p =>
      have hu : t.getReg .x10 = 1#64 ∧ SigInMem t (stageNormalized p) := by simpa [h] using res
      have hn := decodeCompactSig_normalized h
      obtain ⟨zt,z0,z1⟩ := decoded_holes wire h
      exact ⟨hu.1,hu.2,hn,zt,z0,z1⟩
  · intro a ha
    rw [mu a (fun r hr => ha r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢; tauto))]
    exact me a (fun r hr => ha r (by simp at hr; subst r; simp))

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof
