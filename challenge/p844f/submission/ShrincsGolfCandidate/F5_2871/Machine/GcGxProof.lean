import ShrincsGolfCandidate.F5_2871.Machine.UnrankProof
import ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs

/-!
# gc-F5 sign: salt-walk gate hook `gc_gx` (`GcGxProof.lean`)

`gc_gx` (sign words 1523..1535, `0x27cc`) is entered by `jal ra, gc_gx` at start-code word 45 (instead of
`jal ra, check_hmsg`). It relabels the digest word 0 in place,
`w0 ^= lo16(T7[((w0 >>> 36) & 1) ^^^ 1]) << 48`, reading `T7` from the top table, and tail-jumps into the
UNCHANGED `check_hmsg`, so the walk accepts exactly `hmsgAcceptT (tgtOfTbl tbl) hmsg`, and the digest buffer is
left holding `gcXor (tgtOfTbl tbl pos) hmsg` (same decoded tuple: `decodeHMsg_gcXor`).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.GcGxProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.GcSignDefs

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-- Gate target read from the table: low 16 bits of `T7[((pos >>> 36) & 1) ^^^ 1]`. -/
def tgtOfTbl (tbl : Nat → Nat → NodeM) (pos : Nat) : Nat :=
  gcTarget (tbl 7 (((pos / 2 ^ 36) % 2) ^^^ 1))

theorem bit_xor_one_lt (b : Nat) (hb : b < 2) : b ^^^ 1 < 2 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

theorem tgtOfTbl_eq (h : Hash) (skSeed : Node) (tbl : Nat → Nat → NodeM)
    (htbl : TblVals h skSeed tbl) (pos : Nat) (hpos : pos < BGS_POS) :
    tgtOfTbl tbl pos = gcTgtF h skSeed pos := by
  have hnode : gcTgtF h skSeed pos =
      gcTarget (xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 7 (((pos / 2 ^ 36) % 2) ^^^ 1)) := by
    first
      | exact gcTgtF_eq_node h skSeed pos hpos
      | exact gcTgtF_eq_node h skSeed pos
  rw [hnode]
  unfold tgtOfTbl
  rw [htbl 7 _ (by decide) (by
    have := bit_xor_one_lt ((pos / 2 ^ 36) % 2) (Nat.mod_lt _ (by decide))
    simpa using this)]

/-- `hmsgAcceptT` with the table target agrees with the spec target on every answer. -/
theorem hmsgAcceptT_tbl_eq (h : Hash) (skSeed : Node) (tbl : Nat → Nat → NodeM)
    (htbl : TblVals h skSeed tbl) (x : BitVec 256) :
    hmsgAcceptT (tgtOfTbl tbl) x = hmsgAcceptT (gcTgtF h skSeed) x := by
  unfold hmsgAcceptT
  rw [tgtOfTbl_eq h skSeed tbl htbl _ (decodeHMsg x).pos.isLt]

def gxBlk : List (BitVec 32) := SG_CODE_gc_gx

shrincs_block gxSym := symRun {} gxBlk 0x1000#64 20

theorem gxIndep : allPcIndep gxBlk = true := rfl

theorem gx_shift48 (x : Word) : x <<< 48 = BitVec.ofNat 64 ((x.toNat % 2 ^ GC_BITS) * 2 ^ 48) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  unfold GC_BITS
  have h64 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← Nat.pow_add]
  have hlt : x.toNat % 2 ^ 16 * 2 ^ 48 < 2 ^ 16 * 2 ^ 48 :=
    Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)
  rw [h64, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt hlt]

/-- Bit 36 of word 0, as the table selector. -/
theorem gx_bit36 (w : Word) :
    ((w >>> 36) &&& 1#64).toNat = (w.toNat % BGS_POS / 2 ^ 36) % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  unfold BGS_POS
  rw [show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have : w.toNat % 2 ^ 37 / 2 ^ 36 = (w.toNat / 2 ^ 36) % 2 := by
    rw [show (2 : Nat) ^ 37 = 2 ^ 36 * 2 by norm_num, Nat.mod_mul_right_div_self]
  rw [this, Nat.mod_mod]

/-- Full specification of `gc_gx` followed by the unchanged `check_hmsg`. -/
theorem gxCheck_spec (tbl : Nat → Nat → NodeM) (hmsg : BitVec 256) (s : MachineState)
    (hpc : s.pc = SG_PC_gc_gx) (hro : RodataAt s) (htbl : TblAt s tbl)
    (hm0 : s.getMem ADDR_DIG = hmsg.extractLsb' 0 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hmsg.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hmsg.extractLsb' 192 64) :
    ∃ st t, st ≤ 29 ∧
      Steps signImage s st st t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgAcceptT (tgtOfTbl tbl) hmsg then 1#64 else 0#64) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t ∧
      MemEqOutside [(0x1060, 0x1068)] s t ∧
      t.getMem ADDR_DIG = (gcXor (tgtOfTbl tbl (decodeHMsg hmsg).pos.val) hmsg).extractLsb' 0 64 := by
  set w0 := hmsg.extractLsb' 0 64 with hw0
  set b := (w0 >>> 36) &&& 1#64 with hb
  have hbv : b = 0#64 ∨ b = 1#64 := by
    have hlt : b.toNat < 2 := by
      rw [hb, gx_bit36]; exact Nat.mod_lt _ (by decide)
    rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    · right; exact BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
  -- the table word read by the block
  set pos := (decodeHMsg hmsg).pos.val with hpos_def
  have hpos_w0 : pos = w0.toNat % BGS_POS := rfl
  set j := ((pos / 2 ^ 36) % 2) ^^^ 1 with hj
  have hbj : b.toNat = (pos / 2 ^ 36) % 2 := by rw [hb, gx_bit36, hpos_w0]
  have hj2 : j < 2 := bit_xor_one_lt _ (Nat.mod_lt _ (by decide))
  have htab := htbl 7 j (by decide) (by simpa using hj2)
  have haddr : 131168#64 - (b <<< 5) = TBL_BASE + BitVec.ofNat 64 (32 * tblIdx 7 j) := by
    rcases hbv with h0 | h1
    · have hj1 : j = 1 := by rw [hj, ← hbj, h0]; rfl
      rw [h0, hj1]; decide
    · have hj0 : j = 0 := by rw [hj, ← hbj, h1]; rfl
      rw [h1, hj0]; decide
  have hld : s.getMem (131168#64 - (b <<< 5)) = (tbl 7 j).1 := by
    rw [haddr]; simpa using htab.1
  have hc36 : (36#64).toNat % 64 = 36 := rfl
  have hc5 : (5#64).toNat % 64 = 5 := rfl
  have hc48 : (48#64).toNat % 64 = 48 := rfl
  have hm0' : s.getMem 4192#64 = w0 := hm0
  have hst := symRun_reloc gxSym gxIndep (by simpa [gxBlk] using codeAt_SG_gc_gx) s hpc
    (by
      simp only [Result.obligs, gxSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
      rw [hc36, hc5, hm0', ← hb]
      rcases hbv with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide)
  set u := gxSym.res.st.toState s (gxSym.res.pc.eval s + (SG_PC_gc_gx - 0x1000#64)) with hu
  have hu_pc : u.pc = 0x133c#64 := by rw [hu, SymState.toState_pc]; simp only [gxSym.res, E.eval]; decide
  have hreg_u : RegsPreserved [.x5, .x7, .x28, .x29] s u := SymState.regsPreserved (by decide) s _
  set t0 := tgtOfTbl tbl pos with ht0
  have ht0_eq : t0 = (tbl 7 j).1.toNat % 2 ^ GC_BITS := rfl
  have hw0' : u.getMem ADDR_DIG = (gcXor t0 hmsg).extractLsb' 0 64 := by
    rw [w0_gcXor, show ADDR_DIG = 4192#64 from rfl, hu, SymState.toState_getMem]
    simp only [gxSym.res, memEval, Addr.eval, E.eval, BinOp.eval, if_true]
    rw [hc36, hc5, hc48, hm0', ← hb, hld, gx_shift48, ht0_eq]
    simp only [Nat.mod_mod]
    rfl
  have hmem_u : MemEqOutside [(0x1060, 0x1068)] s u := by
    rw [hu]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (0x1060, 0x1068) (by simp)
    simp only [gxSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega
  have hm2' : u.getMem (ADDR_DIG + 16#64) = (gcXor t0 hmsg).extractLsb' 128 64 := by
    rw [extractLsb_gcXor_hi t0 hmsg 128 64 (by decide), hmem_u _ (fun rng hrng => by simp at hrng; subst hrng; right; decide)]
    exact hm2
  have hm3' : u.getMem (ADDR_DIG + 24#64) = (gcXor t0 hmsg).extractLsb' 192 64 := by
    rw [extractLsb_gcXor_hi t0 hmsg 192 64 (by decide), hmem_u _ (fun rng hrng => by simp at hrng; subst hrng; right; decide)]
    exact hm3
  have hro_u : RodataAt u := hro.of_memEqOutside hmem_u (fun rng hrng => by simp at hrng; subst hrng; decide)
  obtain ⟨stC, tC, hstC_le, hstC, htC_pc, htC_10, hregC, hmemC⟩ :=
    checkHMsg_spec codeAt_SG_check_hmsg u hro_u hu_pc (gcXor t0 hmsg) hw0' hm2' hm3'
  refine ⟨gxSym.res.steps + stC, tC, ?_, Steps.trans (Steps.of_eq hst (by simp [gxSym.res]) (by simp [gxSym.res])) hstC, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gxSym.res]; omega
  · rw [htC_pc, hreg_u .x1 (by decide)]
  · rw [htC_10]; rfl
  · intro r hr
    rw [hregC r (fun hm => hr (by simp [checkHMsgClob] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)),
      hreg_u r (fun hm => hr (by simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide))]
  · exact fun a ha => (hmemC a).trans (hmem_u a ha)
  · rw [hmemC]; exact hw0'

end ShrincsGolfCandidate.F5_2871.Machine.GcGxProof
