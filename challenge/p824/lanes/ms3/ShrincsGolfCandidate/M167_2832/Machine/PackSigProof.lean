import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

/-!
# `M167_2832` Complete `pack_sig` RV64IM Refinement Proof (`PackSigProof.lean`)

Proves `packSig_spec` (`SG_PC_pack_sig = 0x3104`, 237 insns, deterministic `Steps`, `cyc ≤ 55,000`):
given `ParsedSigInMem s p` and `Encodable p`, `pack_sig` writes the exact 2,825-byte canonical
signature `encodeWide p` into `[0x50, 0xb60)` (`readBuffer t 0x50 WIDE_BYTES = encodeWide p`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.PackSigProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Limb-to-Byte Helpers for Region 3 -/

private theorem ofLimbs_testBit (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ (k b : Nat), k < ls.length → b < 32 →
      (FracCodec.ofLimbs ls).testBit (32 * k + b) = (ls.getD k 0).testBit b := by
  induction ls with
  | nil => intro _ _ hk; simp at hk
  | cons l rest ih =>
    intro k b hk hb
    have hl : l < 2 ^ 32 := hok l (List.mem_cons_self ..)
    have hrest : FracCodec.LimbsOK rest := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero =>
      have hlo : FracCodec.ofLimbs (l :: rest) % 2 ^ 32 = l := by
        rw [FracCodec.ofLimbs_cons, Nat.mul_comm (2 ^ 32), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hl]
      have hbit := congrArg (fun n : Nat => n.testBit b) hlo
      simpa only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, Nat.testBit_mod_two_pow,
        hb, decide_true, Bool.true_and] using hbit
    | succ k =>
      have hhi : FracCodec.ofLimbs (l :: rest) / 2 ^ 32 = FracCodec.ofLimbs rest := by
        rw [FracCodec.ofLimbs_cons, Nat.mul_comm (2 ^ 32), Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32),
          Nat.div_eq_of_lt hl, Nat.zero_add]
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      calc
        (FracCodec.ofLimbs (l :: rest)).testBit (32 * (k + 1) + b) =
            (FracCodec.ofLimbs (l :: rest) / 2 ^ 32).testBit (32 * k + b) := by
              rw [Nat.testBit_div_two_pow]
              exact congrArg (fun j : Nat => (FracCodec.ofLimbs (l :: rest)).testBit j) (by omega)
        _ = (FracCodec.ofLimbs rest).testBit (32 * k + b) :=
          congrArg (fun n : Nat => n.testBit (32 * k + b)) hhi
        _ = ((l :: rest).getD (k + 1) 0).testBit b := by
          rw [List.getD_cons_succ]
          exact ih hrest k b hk' hb

private theorem encodeWide_small_bit (p : ParsedSig) (k : Nat)
    (hlo : BIT_OFF_SMALL ≤ k) (hk : k < 8 * WIDE_BYTES) :
    (encodeWide p).getLsbD k = (FracCodec.encode smallRadList (smallDigitsOf p)).testBit (k - BIT_OFF_SMALL) := by
  have h0 : ¬ k < BIT_OFF_R1 := Nat.not_lt.mpr (le_trans (by decide : BIT_OFF_R1 ≤ BIT_OFF_SMALL) hlo)
  have h1 : ¬ k < BIT_OFF_R2 := Nat.not_lt.mpr (le_trans (by decide : BIT_OFF_R2 ≤ BIT_OFF_SMALL) hlo)
  have h2 : ¬ k < BIT_OFF_MID := Nat.not_lt.mpr (le_trans (by decide : BIT_OFF_MID ≤ BIT_OFF_SMALL) hlo)
  have h3 : ¬ k < BIT_OFF_SMALL := Nat.not_lt.mpr hlo
  unfold encodeWide encodeSig
  rw [getLsbD_bitVecOfFn _ _ k hk]
  simp only [h0, h1, h2, h3, ↓reduceDIte, ↓reduceIte]

private theorem encodeSig_byte_r3 (p : ParsedSig) (ls : List Nat) (hlen : ls.length = 44)
    (hok : FracCodec.LimbsOK ls) (hval : FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p))
    (b : Nat) (hb : b < 167) :
    (encodeWide p).extractLsb' (8 * (2658 + b)) 8 =
      (BitVec.ofNat 64 (ls.getD (b / 4) 0)).extractLsb' (8 * (b % 4)) 8 := by
  have hk : b / 4 < ls.length := by omega
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  have hbase : BIT_OFF_SMALL = 8 * 2658 := rfl
  have hlo : BIT_OFF_SMALL ≤ 8 * (2658 + b) + bit := by rw [hbase]; omega
  have hhi : 8 * (2658 + b) + bit < 8 * WIDE_BYTES := by change _ < 8 * 2825; omega
  have hoff : 8 * (2658 + b) + bit - BIT_OFF_SMALL = 32 * (b / 4) + (8 * (b % 4) + bit) := by
    rw [hbase]; omega
  have hb32 : 8 * (b % 4) + bit < 32 := by omega
  have hb64 : 8 * (b % 4) + bit < 64 := by omega
  have hword : (BitVec.ofNat 64 (ls.getD (b / 4) 0)).getLsbD (8 * (b % 4) + bit) =
      (ls.getD (b / 4) 0).testBit (8 * (b % 4) + bit) := by
    simp only [BitVec.getLsbD_ofNat, hb64, decide_true, Bool.true_and]
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and]
  rw [encodeWide_small_bit p _ hlo hhi, hoff, ← hval, hword]
  exact ofLimbs_testBit ls hok _ _ hk hb32

/-! ============================================================================
    SECTION 1: Prologue (`0..9`), Zero Limbs (`144..150`), & Epilogue (`226..236`)
    ============================================================================ -/

private def psPro    : List (BitVec 32) := CODE_pack_sig.take 10
private def psZInit  : List (BitVec 32) := (CODE_pack_sig.drop 144).take 4
private def psZLoop  : List (BitVec 32) := (CODE_pack_sig.drop 148).take 3
private def psEpi    : List (BitVec 32) := (CODE_pack_sig.drop 226).take 10

shrincs_block psProSym   := symRun {} psPro   0x1000#64 14
shrincs_block psZInitSym := symRun {} psZInit 0x1000#64 6
shrincs_block psZLoopSym := symRun {} psZLoop 0x1000#64 6
shrincs_block psEpiSym   := symRun {} psEpi   0x1000#64 14

private theorem psIndepPro   : allPcIndep psPro   = true := rfl
private theorem psIndepZInit : allPcIndep psZInit = true := rfl
private theorem psIndepZLoop : allPcIndep psZLoop = true := rfl
private theorem psIndepEpi   : allPcIndep psEpi   = true := rfl

private theorem psPresPro   : regFilePreserved [.x2] psProSym.res.st.regs = true := rfl
private theorem psPresZInit : regFilePreserved [.x5, .x6] psZInitSym.res.st.regs = true := rfl
private theorem psPresZLoop : regFilePreserved [.x5] psZLoopSym.res.st.regs = true := rfl
private theorem psPresEpi   : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] psEpiSym.res.st.regs = true := rfl

private theorem psMemZInit : psZInitSym.res.st.mem = [] := rfl
private theorem psMemEpi   : psEpiSym.res.st.mem = [] := rfl

private def psFrameSaved (s0 s : MachineState) (sp80 : Word) : Prop :=
  s.getMem sp80 = s0.getReg .x1 ∧ s.getMem (sp80 + 8#64) = s0.getReg .x8 ∧
  s.getMem (sp80 + 16#64) = s0.getReg .x9 ∧ s.getMem (sp80 + 24#64) = s0.getReg .x18 ∧
  s.getMem (sp80 + 32#64) = s0.getReg .x19 ∧ s.getMem (sp80 + 40#64) = s0.getReg .x20 ∧
  s.getMem (sp80 + 48#64) = s0.getReg .x21 ∧ s.getMem (sp80 + 56#64) = s0.getReg .x22 ∧
  s.getMem (sp80 + 64#64) = s0.getReg .x23

private theorem ps_prologue {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100080 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (hsp : s.getReg .x2 = sp) :
    let sp80 := sp + 0xffffffffffffffb0#64
    ∃ s1, Steps image s 10 10 s1 ∧
      s1.pc = SG_PC_pack_sig + 0x28#64 ∧
      s1.getReg .x2 = sp80 ∧
      RegsPreserved [.x2] s s1 ∧
      MemEqOutside [(sp.toNat - 80, sp.toNat)] s s1 ∧
      psFrameSaved s s1 sp80 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_pack_sig
  set sp80 := sp + 0xffffffffffffffb0#64
  have hoffN : ∀ off : Nat, off ≤ 64 → (sp80 + BitVec.ofNat 64 off).toNat = sp.toNat - 80 + off :=
    fun off ho => hts_sp_off sp 80 0xffffffffffffffb0#64 (by omega) (by omega) (by decide) off (by omega)
  have hspN : sp80.toNat = sp.toNat - 80 := by
    have h := hoffN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hadd : ∀ (c : Word) (off : Nat), off ≤ 64 → c = 0xffffffffffffffb0#64 + BitVec.ofNat 64 off → sp + c = sp80 + BitVec.ofNat 64 off := by
    intro c off _ h; subst h; rw [← BitVec.add_assoc]
  have hst := symRun_reloc psProSym psIndepPro (CodeAt.sub hc 0 10 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psProSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp, hadd 0xfffffffffffffff0#64 64 (by omega) (by decide), hadd 0xffffffffffffffe8#64 56 (by omega) (by decide),
            hadd 0xffffffffffffffe0#64 48 (by omega) (by decide), hadd 0xffffffffffffffd8#64 40 (by omega) (by decide),
            hadd 0xffffffffffffffd0#64 32 (by omega) (by decide), hadd 0xffffffffffffffc8#64 24 (by omega) (by decide),
            hadd 0xffffffffffffffc0#64 16 (by omega) (by decide), hadd 0xffffffffffffffb8#64 8 (by omega) (by decide)]
        refine ⟨bgsAccessValid8 (by rw [hoffN 64 (by omega)]; omega) (by rw [hoffN 64 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 56 (by omega)]; omega) (by rw [hoffN 56 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 48 (by omega)]; omega) (by rw [hoffN 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 40 (by omega)]; omega) (by rw [hoffN 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 32 (by omega)]; omega) (by rw [hoffN 32 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 24 (by omega)]; omega) (by rw [hoffN 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 16 (by omega)]; omega) (by rw [hoffN 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 8 (by omega)]; omega) (by rw [hoffN 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [show (sp + 0xffffffffffffffb0#64 : Word) = sp80 from rfl, hspN]; omega)
                  (by rw [show (sp + 0xffffffffffffffb0#64 : Word) = sp80 from rfl, hspN]; omega)⟩)
  set s1 := psProSym.res.st.toState s (psProSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x28#64 := by
    rw [SymState.toState_pc]; dsimp only [psProSym.res, E.eval]; exact bv_reloc_off base 0#64 0x1028#64 0x28#64 (by decide)
  have hs1_2 : s1.getReg .x2 = sp80 := by
    rw [SymState.toState_getReg]; dsimp only [psProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]
  have hs1m : MemEqOutside [(sp.toNat - 80, sp.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hsp]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hadd 0xfffffffffffffff0#64 64 (by omega) (by decide), hoffN 64 (by omega)] at h
               | rw [hadd 0xffffffffffffffe8#64 56 (by omega) (by decide), hoffN 56 (by omega)] at h
               | rw [hadd 0xffffffffffffffe0#64 48 (by omega) (by decide), hoffN 48 (by omega)] at h
               | rw [hadd 0xffffffffffffffd8#64 40 (by omega) (by decide), hoffN 40 (by omega)] at h
               | rw [hadd 0xffffffffffffffd0#64 32 (by omega) (by decide), hoffN 32 (by omega)] at h
               | rw [hadd 0xffffffffffffffc8#64 24 (by omega) (by decide), hoffN 24 (by omega)] at h
               | rw [hadd 0xffffffffffffffc0#64 16 (by omega) (by decide), hoffN 16 (by omega)] at h
               | rw [hadd 0xffffffffffffffb8#64 8 (by omega) (by decide), hoffN 8 (by omega)] at h
               | rw [show (sp + 0xffffffffffffffb0#64 : Word) = sp80 from rfl, hspN] at h)
        omega))
  have hslot : ∀ k v, (k, v) ∈ [(16, s.getReg .x23), (24, s.getReg .x22), (32, s.getReg .x21),
      (40, s.getReg .x20), (48, s.getReg .x19), (56, s.getReg .x18), (64, s.getReg .x9),
      (72, s.getReg .x8), (80, s.getReg .x1)] → s1.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [SymState.toState_getMem]
    refine memEval_sp_slot (by omega) (by omega) ?_ (by simp [List.nodup_cons])
      (by intro q hq; simp at hq; rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hmem
    dsimp only [psProSym.res, List.map, Addr.eval, E.eval]; rw [hsp]
    have hspSub : ∀ (c : Word) (k' : Nat), k' ≤ 80 → c.toNat + k' = 2 ^ 64 → sp + c = BitVec.ofNat 64 (sp.toNat - k') :=
      fun c k' hk hc' => bv_add_neg_const sp c k' (by omega) (by omega) hc'
    rw [hspSub 0xfffffffffffffff0#64 16 (by omega) (by decide), hspSub 0xffffffffffffffe8#64 24 (by omega) (by decide),
        hspSub 0xffffffffffffffe0#64 32 (by omega) (by decide), hspSub 0xffffffffffffffd8#64 40 (by omega) (by decide),
        hspSub 0xffffffffffffffd0#64 48 (by omega) (by decide), hspSub 0xffffffffffffffc8#64 56 (by omega) (by decide),
        hspSub 0xffffffffffffffc0#64 64 (by omega) (by decide), hspSub 0xffffffffffffffb8#64 72 (by omega) (by decide),
        hspSub 0xffffffffffffffb0#64 80 (by omega) (by decide)]
  have hspOff : ∀ off : Nat, off ≤ 64 → sp80 + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (80 - off)) := fun off ho => by
    apply BitVec.eq_of_toNat_eq; rw [hoffN off ho, bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨s1, Steps.of_eq hst (by dsimp only [psProSym.res]) (by dsimp only [psProSym.res]),
    hs1pc, hs1_2, regsPreserved_of_sym psPresPro s _, hs1m, ?_⟩
  have h0 : sp80 = BitVec.ofNat 64 (sp.toNat - 80) := by
    have h := hspOff 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  refine ⟨by rw [h0]; exact hslot 80 _ (by simp),
    by rw [hspOff 8 (by omega)]; exact hslot 72 _ (by simp),
    by rw [hspOff 16 (by omega)]; exact hslot 64 _ (by simp),
    by rw [hspOff 24 (by omega)]; exact hslot 56 _ (by simp),
    by rw [hspOff 32 (by omega)]; exact hslot 48 _ (by simp),
    by rw [hspOff 40 (by omega)]; exact hslot 40 _ (by simp),
    by rw [hspOff 48 (by omega)]; exact hslot 32 _ (by simp),
    by rw [hspOff 56 (by omega)]; exact hslot 24 _ (by simp),
    by rw [hspOff 64 (by omega)]; exact hslot 16 _ (by simp)⟩

private theorem ps_epilogue {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100080 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s0 s : MachineState) (hsp0 : s0.getReg .x2 = sp) (hpc : s.pc = SG_PC_pack_sig + 0x388#64)
    (hsp : s.getReg .x2 = sp + 0xffffffffffffffb0#64)
    (hfr : psFrameSaved s0 s (sp + 0xffffffffffffffb0#64))
    (hpr : RegsPreserved (.x2 :: psFieldsClob) s0 s) :
    ∃ t, Steps image s 11 11 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s0 t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_pack_sig
  set sp80 := sp + 0xffffffffffffffb0#64
  have hoffN : ∀ off : Nat, off ≤ 64 → (sp80 + BitVec.ofNat 64 off).toNat = sp.toNat - 80 + off :=
    fun off ho => hts_sp_off sp 80 0xffffffffffffffb0#64 (by omega) (by omega) (by decide) off (by omega)
  have hspN : sp80.toNat = sp.toNat - 80 := by
    have h := hoffN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hst := symRun_reloc psEpiSym psIndepEpi (CodeAt.sub hc 226 10 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psEpiSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp]
        refine ⟨bgsAccessValid8 (by rw [hoffN 64 (by omega)]; omega) (by rw [hoffN 64 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 56 (by omega)]; omega) (by rw [hoffN 56 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 48 (by omega)]; omega) (by rw [hoffN 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 40 (by omega)]; omega) (by rw [hoffN 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 32 (by omega)]; omega) (by rw [hoffN 32 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 24 (by omega)]; omega) (by rw [hoffN 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 16 (by omega)]; omega) (by rw [hoffN 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 8 (by omega)]; omega) (by rw [hoffN 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [BitVec.add_zero, hspN]; omega) (by rw [BitVec.add_zero, hspN]; omega)⟩)
  set s1 := psEpiSym.res.st.toState s (psEpiSym.res.pc.eval s + ((base + 0x388#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x3b0#64 := by
    rw [SymState.toState_pc]; dsimp only [psEpiSym.res, E.eval]; exact bv_reloc_off base 0x388#64 0x1028#64 0x3b0#64 (by decide)
  have hs1pr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s s1 := regsPreserved_of_sym psPresEpi s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemEpi s _
  have hret := Steps.of_ret hc 236 rfl s1 (by rw [hs1pc])
  have hspBack : sp80 + 80#64 = sp := by
    dsimp only [sp80]; rw [BitVec.add_assoc, show (0xffffffffffffffb0#64 + 80#64 : Word) = 0#64 from by decide, BitVec.add_zero]
  refine ⟨s1.setPC (s1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hst.trans hret) (by dsimp only [psEpiSym.res]) (by dsimp only [psEpiSym.res]), ?_, ?_,
    fun a => (MachineState.getMem_setPC ..).trans (hs1m a)⟩
  · change s1.getReg .x1 &&& ~~~1#64 = s0.getReg .x1 &&& ~~~1#64
    exact congrArg (· &&& ~~~1#64) (by
      rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.1)
  · intro r hr; rw [MachineState.getReg_setPC]
    by_cases hsav : r ∈ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsav
      rcases hsav with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp, hspBack, hsp0]
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.1
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.2.2.2.1
      · rw [SymState.toState_getReg]; dsimp only [psEpiSym.res, RegFile.get, E.eval, Addr.eval]; rw [hsp]; exact hfr.2.2.2.2.2.2.2.2
    · have h1 : r ∉ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] := by revert hr hsav; cases r <;> decide
      have h2 : r ∉ (.x2 :: psFieldsClob) := by revert hr hsav; cases r <;> decide
      rw [hs1pr r h1, hpr r h2]

private theorem ps_zlimbs_loop {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig) :
    ∀ (rem k : Nat), k + rem = 44 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x250#64 →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = ADDR_SMALL_LIMBS + 352#64 →
      ∃ t, Steps image s (3 * rem) (3 * rem) t ∧
        t.pc = SG_PC_pack_sig + 0x25c#64 ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1960)] s t ∧
        (∀ i, k ≤ i → i < 44 → t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = 0#64) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro k hkrem _ s hpc h5 h6
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hptrN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hst := symRun_reloc psZLoopSym psIndepZLoop (CodeAt.sub hc 148 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psZLoopSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := psZLoopSym.res.st.toState s (psZLoopSym.res.pc.eval s + ((base + 0x250#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5] s s1 := regsPreserved_of_sym psPresZLoop s _
    have hs1m : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psZLoopSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hptrN] at h; omega)
    have hs1_0 : s1.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)) = 0#64 := by
      rw [SymState.toState_getMem]; dsimp only [psZLoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero])]; rfl
    have hs1_5 : s1.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psZLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases rem' with
    | zero =>
      have hk43 : k = 43 := by omega
      have hs1pc : s1.pc = base + 0x25c#64 := by
        rw [SymState.toState_pc]; dsimp only [psZLoopSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x250#64 0x100c#64 0x25c#64 (by decide)
      refine ⟨s1, Steps.of_eq hst (by dsimp only [psZLoopSym.res]) (by dsimp only [psZLoopSym.res]),
        hs1pc, hs1pr, hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩),
        fun i hi1 hi2 => by have hik : i = k := (by omega); rw [hik]; exact hs1_0⟩
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0x250#64 := by
        rw [SymState.toState_pc]; dsimp only [psZLoopSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x250#64 0x1000#64 0x250#64 (by decide)
      obtain ⟨t, hst2, htpc, htpr, htm2, ht0⟩ := ih (k + 1) (by omega) (by omega) s1 hs1pc hs1_5 ((hs1pr .x6 (by simp)).trans h6)
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [psZLoopSym.res]; omega) (by dsimp only [psZLoopSym.res]; omega),
        htpc, hs1pr.sgComp htpr,
        (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), ?_⟩
      intro i hi1 hi2
      by_cases hik : i = k
      · subst hik; rw [htm2 _ (fun r hr => by simp at hr; subst hr; left; rw [hptrN]; omega)]; exact hs1_0
      · exact ht0 i (by omega) hi2

private theorem ps_zlimbs_spec {image : Image} (hc : CodeAt image SG_PC_pack_sig CODE_pack_sig)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x240#64) :
    ∃ t, Steps image s 136 136 t ∧
      t.pc = SG_PC_pack_sig + 0x25c#64 ∧
      RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t (List.replicate 44 0) ∧
      FracCodec.ofLimbs (List.replicate 44 0) = 0 := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psZInitSym psIndepZInit (CodeAt.sub hc 144 4 (by decide)) s hpc (by trivial)
  set s1 := psZInitSym.res.st.toState s (psZInitSym.res.pc.eval s + ((base + 0x240#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x250#64 := by
    rw [SymState.toState_pc]; dsimp only [psZInitSym.res, E.eval]; exact bv_reloc_off base 0x240#64 0x1010#64 0x250#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6] s s1 := regsPreserved_of_sym psPresZInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemZInit s _
  obtain ⟨t, hstL, htpc, htpr, htm, ht0⟩ := ps_zlimbs_loop hc 44 0 rfl (by decide) s1 hs1pc
    (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psZInitSym.res, RegFile.get, E.eval]; decide))
    (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psZInitSym.res, RegFile.get, E.eval]; decide))
  have hrep0 : FracCodec.ofLimbs (List.replicate 44 0) = 0 := by decide
  refine ⟨t, Steps.of_eq (hstI.trans hstL) (by dsimp only [psZInitSym.res]) (by dsimp only [psZInitSym.res]),
    htpc, hs1pr.sgComp (htpr.sgWeaken (by decide)), fun a ha => (htm a ha).trans (hs1m a),
    ⟨by simp, fun x hx => by simp at hx; subst hx; decide, fun i hi => by
      rw [ht0 i (Nat.zero_le _) hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]⟩, hrep0⟩

/-! ============================================================================
    SECTION 2: Store 44 Limbs (`211..225`) & Top-Level `packSig_spec`
    ============================================================================ -/

private def psStInit : List (BitVec 32) := (CODE_pack_sig.drop 211).take 4
private def psStArg  : List (BitVec 32) := (CODE_pack_sig.drop 215).take 3
private def psStNext : List (BitVec 32) := (CODE_pack_sig.drop 219).take 3
private def psStLast : List (BitVec 32) := (CODE_pack_sig.drop 222).take 3

shrincs_block psStInitSym := symRun {} psStInit 0x1000#64 6
shrincs_block psStArgSym  := symRun {} psStArg  0x1000#64 6
shrincs_block psStNextSym := symRun {} psStNext 0x1000#64 6
shrincs_block psStLastSym := symRun {} psStLast 0x1000#64 6

private theorem psIndepStInit : allPcIndep psStInit = true := rfl
private theorem psIndepStArg  : allPcIndep psStArg  = true := rfl
private theorem psIndepStNext : allPcIndep psStNext = true := rfl
private theorem psIndepStLast : allPcIndep psStLast = true := rfl

private theorem psPresStInit : regFilePreserved [.x9, .x18] psStInitSym.res.st.regs = true := rfl
private theorem psPresStArg  : regFilePreserved [.x10, .x11, .x12] psStArgSym.res.st.regs = true := rfl
private theorem psPresStNext : regFilePreserved [.x8, .x9] psStNextSym.res.st.regs = true := rfl
private theorem psPresStLast : regFilePreserved [.x10, .x11, .x12] psStLastSym.res.st.regs = true := rfl

private theorem psMemStInit : psStInitSym.res.st.mem = [] := rfl
private theorem psMemStArg  : psStArgSym.res.st.mem = [] := rfl
private theorem psMemStNext : psStNextSym.res.st.mem = [] := rfl
private theorem psMemStLast : psStLastSym.res.st.mem = [] := rfl

private theorem ps_stlimbs_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (ls : List Nat) (hval : FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p)) :
    ∀ (rem i : Nat), i + rem = 41 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x35c#64 →
      LimbsAt s ls →
      s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * i) →
      s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = ADDR_SMALL_LIMBS + 328#64 →
      SigBytesAt s p (2658 + 4 * i) →
      ∃ st t, Steps image s st st t ∧ st ≤ 30 * rem ∧
        t.pc = SG_PC_pack_sig + 0x378#64 ∧
        t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2822 ∧
        t.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 41) ∧
        RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧
        MemEqOutside [(0x50, 0xb60)] s t ∧
        SigBytesAt t p 2822 := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro i hirem _ s hpc hls h8 h9 h18 hsig
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hlimN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)).toNat = 0x50 + 2658 + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hstA := symRun_reloc psStArgSym psIndepStArg (CodeAt.sub hc.ps 215 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psStArgSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h9, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hlimN]; omega) (by rw [hlimN]; omega))
    set s1 := psStArgSym.res.st.toState s (psStArgSym.res.pc.eval s + ((base + 0x35c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 218) := by
      rw [SymState.toState_pc]; dsimp only [psStArgSym.res, E.eval]; exact bv_reloc_off base 0x35c#64 0x100c#64 0x368#64 (by decide)
    have hs1pr : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym psPresStArg s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStArg s _
    obtain ⟨s2, hstS, hs2pc, hs2pr1, hs2m1, hs2b, hs2bo⟩ :=
      ps_call_store_le_bytes hc 218 0xe05fe0ef#32 0x1fee04#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) (BitVec.ofNat 64 (ls.getD i 0)) 4 (by decide) (by decide)
        (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psStArgSym.res, RegFile.get, E.eval, BinOp.eval]; exact h8)
        (by rw [SymState.toState_getReg]; dsimp only [psStArgSym.res, RegFile.get, E.eval, Addr.eval]; rw [h9]; exact hls.2.2 i (by omega))
        (by rw [SymState.toState_getReg]; rfl)
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hs2sig : SigBytesAt s2 p (2658 + 4 * (i + 1)) := by
      intro k hk
      by_cases hk1 : k < 2658 + 4 * i
      · rw [hs2bo _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        unfold MachineState.getByte; rw [hs1m]; exact hsig k hk1
      · set r := k - (2658 + 4 * i)
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) + BitVec.ofNat 64 r := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hkeq, hs2b r (by omega), show k = 2658 + (4 * i + r) by omega,
          encodeSig_byte_r3 p ls hls.1 hls.2.1 hval (4 * i + r) (by omega),
          show (4 * i + r) / 4 = i by omega, show (4 * i + r) % 4 = r by omega]
    have hstN := symRun_reloc psStNextSym psIndepStNext (CodeAt.sub hc.ps 219 3 (by decide)) s2 hs2pc (by trivial)
    set s3 := psStNextSym.res.st.toState s2 (psStNextSym.res.pc.eval s2 + ((base + 0x36c#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x8, .x9] s2 s3 := regsPreserved_of_sym psPresStNext s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStNext s2 _
    have hs3pr : RegsPreserved (.x8 :: .x9 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m : MemEqOutside [(0x50, 0xb60)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
    have hs3_8 : s3.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x8 (by decide)).trans h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs3_9 : s3.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x9 (by decide)).trans h9, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs3sig : SigBytesAt s3 p (2658 + 4 * (i + 1)) := hs2sig.of_memEqOutside (by omega) (rs := []) (fun a _ => hs3m2 a) (by simp)
    cases rem' with
    | zero =>
      have hi40 : i = 40 := by omega
      have hs3pc : s3.pc = base + 0x378#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x36c#64 0x100c#64 0x378#64 (by decide)
      exact ⟨_, s3, (hstA.trans hstS).trans hstN, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        hs3pc, by rw [hs3_8, hi40], by rw [hs3_9, hi40], hs3pr, hs3m, by simpa [hi40] using hs3sig⟩
    | succ rem'' =>
      have hs3pc : s3.pc = base + 0x35c#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x36c#64 0xff0#64 0x35c#64 (by decide)
      have hs3ls : LimbsAt s3 ls := ⟨hls.1, hls.2.1, fun k hk =>
        (hs3m _ (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega)).trans (hls.2.2 k hk)⟩
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht8, ht9, htpr3, htm3, htsig⟩ :=
        ih (i + 1) (by omega) (by omega) s3 hs3pc hs3ls hs3_8 hs3_9 ((hs3pr .x18 (by decide)).trans h18) hs3sig
      exact ⟨_, t, ((hstA.trans hstS).trans hstN).trans hstR, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        htpc, ht8, ht9, hs3pr.sgComp htpr3, hs3m.trans htm3, htsig⟩

private theorem ps_store_limbs_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (ls : List Nat) (hval : FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x34c#64)
    (hls : LimbsAt s ls) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658)
    (hsig : SigBytesAt s p 2658) :
    ∃ st t, Steps image s st st t ∧ st ≤ 1400 ∧
      t.pc = SG_PC_pack_sig + 0x388#64 ∧
      RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      SigBytesAt t p 2825 := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psStInitSym psIndepStInit (CodeAt.sub hc.ps 211 4 (by decide)) s hpc (by trivial)
  set s1 := psStInitSym.res.st.toState s (psStInitSym.res.pc.eval s + ((base + 0x34c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x35c#64 := by
    rw [SymState.toState_pc]; dsimp only [psStInitSym.res, E.eval]; exact bv_reloc_off base 0x34c#64 0x1010#64 0x35c#64 (by decide)
  have hs1pr : RegsPreserved [.x9, .x18] s s1 := regsPreserved_of_sym psPresStInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStInit s _
  obtain ⟨stL, s2, hstL, hstLLe, hs2pc, hs2_8, hs2_9, hs2pr1, hs2m1, hs2sig⟩ :=
    ps_stlimbs_loop hc p ls hval 41 0 rfl (by decide) s1 hs1pc
      ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
      ((hs1pr .x8 (by simp)).trans h8) (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psStInitSym.res, RegFile.get, E.eval]; decide))
      (by first | rfl | (rw [SymState.toState_getReg]; dsimp only [psStInitSym.res, RegFile.get, E.eval]; decide))
      (hsig.of_memEqOutside (by decide) (rs := []) (fun a _ => hs1m a) (by simp))
  have hs2pr : RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s s2 :=
    (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hs2ls41 : s2.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 41)) = BitVec.ofNat 64 (ls.getD 41 0) :=
    (hs2m _ (fun r hr => by simp at hr; subst hr; right; decide)).trans (hls.2.2 41 (by decide))
  have hstA := symRun_reloc psStLastSym psIndepStLast (CodeAt.sub hc.ps 222 3 (by decide)) s2 hs2pc
    (by dsimp only [Result.obligs, Oblig.all, psStLastSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs2_9]; decide)
  set s3 := psStLastSym.res.st.toState s2 (psStLastSym.res.pc.eval s2 + ((base + 0x378#64) - 0x1000#64))
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 225) := by
    rw [SymState.toState_pc]; dsimp only [psStLastSym.res, E.eval]; exact bv_reloc_off base 0x378#64 0x100c#64 0x384#64 (by decide)
  have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresStLast s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStLast s2 _
  obtain ⟨t, hstS, htpc, htpr3, htm3, htb, htbo⟩ :=
    ps_call_store_le_bytes hc 225 0xde9fe0ef#32 0x1fede8#21 rfl rfl (by decide) s3 hs3pc
      (0x50#64 + BitVec.ofNat 64 2822) (BitVec.ofNat 64 (ls.getD 41 0)) 3 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psStLastSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs2_8)
      (by rw [SymState.toState_getReg]; dsimp only [psStLastSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs2_9]; exact hs2ls41)
      (by rw [SymState.toState_getReg]; rfl)
  refine ⟨_, t, ((hstI.trans hstL).trans hstA).trans hstS, by dsimp only [psStInitSym.res, psStLastSym.res]; omega,
    htpc, hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (htpr3.sgWeaken (by decide))),
    hs2m.trans (fun a ha => (htm3 a ha).trans (hs3m2 a)), ?_⟩
  intro k hk
  by_cases hk1 : k < 2822
  · rw [htbo _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
    unfold MachineState.getByte; rw [hs3m2]; exact hs2sig k hk1
  · set r := k - 2822
    have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2822) + BitVec.ofNat 64 r := by
      rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [bv_ofNat_add, show 2822 + r = k by omega])
    rw [hkeq, htb r (by omega), show k = 2658 + (164 + r) by omega,
      encodeSig_byte_r3 p ls hls.1 hls.2.1 hval (164 + r) (by omega),
      show (164 + r) / 4 = 41 by omega, show (164 + r) % 4 = r by omega]

private theorem readBuffer_of_bytes (t : MachineState) (n : Nat) (w : Bytes n)
    (h : ∀ k < n, t.getByte (0x50#64 + BitVec.ofNat 64 k) = w.extractLsb' (8 * k) 8) :
    readBuffer t 0x50 n = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 8 < n := by omega
  have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hoff : 8 * (i / 8) + i % 8 = i := by omega
  rw [readBuffer_getLsbD t 0x50 n i hi, ← bv_ofNat_add 0x50 (i / 8), h _ hk]
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, hoff]

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2825) :
    readBuffer t 0x50 WIDE_BYTES = encodeWide p :=
  readBuffer_of_bytes t WIDE_BYTES (encodeWide p) hsig

def packSigRange (sp : Word) : List (Nat × Nat) :=
  [(0x50, 0xb60), (0x1800, 0x1960), (0x1a00, 0x1fa8), (sp.toNat - 80, sp.toNat)]

/-- Top-level `pack_sig` specification (`SG_PC_pack_sig = 0x3104`). -/
theorem packSig_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig) (hp : Encodable p)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100080 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (hsp : s.getReg .x2 = sp)
    (hro : RodataAt s) (hpm : ParsedSigInMem s p) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 45000 ∧ cyc ≤ 55000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (packSigRange sp) s t ∧
      readBuffer t 0x50 WIDE_BYTES = encodeWide p := by
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  -- 1. Prologue (`0..9`)
  obtain ⟨s1, hst1, hs1pc, hs1_2, hs1pr, hs1m, hs1fr⟩ := ps_prologue hc.ps sp hsp8 hspLo hspHi s hpc hsp
  have hs1ro : RodataAt s1 := hro.of_memEqOutside hs1m (fun r hr => by simp at hr; subst hr; omega)
  have hs1pm : ParsedSigInMem s1 p := hpm.of_memEqOutside hs1m
    (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
    (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
  -- 2. Fields (`10..143`)
  obtain ⟨st2, s2, hst2, hst2Le, hs2pc, hs2_8, hs2_19, hs2pr, hs2m, hs2sig0, hs2dg0⟩ :=
    ps_fields_spec hc p s1 hs1pc hs1pm
  have hs2sig : SigBytesAt s2 p 2658 := hs2sig0 hp
  have hs2dg : SmallDigsAt s2 p := hs2dg0 hp
  -- 3. Zero limbs (`144..150`)
  obtain ⟨s3, hst3, hs3pc, hs3pr, hs3m, hs3ls, hs3val0⟩ := ps_zlimbs_spec hc.ps s2 hs2pc
  have hs3ro : RodataAt s3 :=
    (hs1ro.of_memEqOutside hs2m (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> decide)).of_memEqOutside hs3m
      (fun r hr => by simp at hr; subst hr; decide)
  have hs3dg : SmallDigsAt s3 p := hs2dg.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; right; decide)
  -- 4. Horner batches (`151..210`)
  obtain ⟨ls', st4, cyc4, s4, hst4, hst4Le, hcyc4Le, hs4pc, hs4pr, hs4m, hs4ls, hs4val⟩ :=
    ps_horner_spec hc p hp s3 hs3pc hs3ro hs3dg hs3ls hs3val0 ((hs3pr .x19 (by simp)).trans hs2_19)
  have hs4sig : SigBytesAt s4 p 2658 :=
    (hs2sig.of_memEqOutside (by decide) hs3m (fun r hr => by simp at hr; subst hr; left; decide)).of_memEqOutside
      (by decide) hs4m (fun r hr => by simp at hr; subst hr; left; decide)
  have hs4_8 : s4.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658 :=
    (hs4pr .x8 (by decide)).trans ((hs3pr .x8 (by simp)).trans hs2_8)
  -- 5. Store 44 limbs (`211..225`)
  obtain ⟨st5, s5, hst5, hst5Le, hs5pc, hs5pr, hs5m, hs5sig⟩ :=
    ps_store_limbs_spec hc p ls' hs4val s4 hs4pc hs4ls hs4_8 hs4sig
  -- 6. Frame preservation & Epilogue (`226..236`)
  have hm15 : MemEqOutside [(0x50, 0xb60), (0x1800, 0x1960), (0x1a00, 0x1fa8)] s1 s5 :=
    (((hs2m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)).trans
      (hs3m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))).trans
      (hs4m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))).trans
      (hs5m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩))
  have hsp80_off : ∀ off : Nat, off ≤ 64 → (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 80 + off :=
    fun off ho => hts_sp_off sp 80 0xffffffffffffffb0#64 (by omega) (by omega) (by decide) off (by omega)
  have hsp80_0 : (sp + 0xffffffffffffffb0#64).toNat = sp.toNat - 80 := by
    have h := hsp80_off 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hfr_m : ∀ off : Nat, off ≤ 64 → s5.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off) =
      s1.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off) := fun off ho =>
    hm15 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; rw [hsp80_off off ho]; omega))
  have hs5fr : psFrameSaved s s5 (sp + 0xffffffffffffffb0#64) :=
    ⟨(hm15 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; rw [hsp80_0]; omega))).trans hs1fr.1,
     (hfr_m 8 (by omega)).trans hs1fr.2.1, (hfr_m 16 (by omega)).trans hs1fr.2.2.1,
     (hfr_m 24 (by omega)).trans hs1fr.2.2.2.1, (hfr_m 32 (by omega)).trans hs1fr.2.2.2.2.1,
     (hfr_m 40 (by omega)).trans hs1fr.2.2.2.2.2.1, (hfr_m 48 (by omega)).trans hs1fr.2.2.2.2.2.2.1,
     (hfr_m 56 (by omega)).trans hs1fr.2.2.2.2.2.2.2.1, (hfr_m 64 (by omega)).trans hs1fr.2.2.2.2.2.2.2.2⟩
  have hs5pr_all : RegsPreserved (.x2 :: psFieldsClob) s s5 :=
    ((((hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))).sgComp
      (hs3pr.sgWeaken (by decide))).sgComp (hs4pr.sgWeaken (by decide))).sgComp (hs5pr.sgWeaken (by decide))
  have hs5_2 : s5.getReg .x2 = sp + 0xffffffffffffffb0#64 :=
    (hs5pr .x2 (by decide)).trans ((hs4pr .x2 (by decide)).trans ((hs3pr .x2 (by simp)).trans ((hs2pr .x2 (by decide)).trans hs1_2)))
  obtain ⟨t, hst6, htpc, htpr, htm6⟩ := ps_epilogue hc.ps sp hsp8 hspLo hspHi s s5 hsp hs5pc hs5_2 hs5fr hs5pr_all
  have hmAll : MemEqOutside (packSigRange sp) s t := fun a ha =>
    (htm6 a).trans (((hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩)).trans
      (hm15.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩))) a ha)
  exact ⟨_, _, t, ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6, by omega, by omega,
    htpc, htpr, hmAll, readBuffer_of_sigBytesAt (hs5sig.of_memEqOutside le_rfl (rs := []) (fun a _ => htm6 a) (by simp))⟩

private theorem ps_stlimbs_loop_any {image : Image} (hc : PackSigCode image) :
    ∀ (rem i : Nat), i + rem = 41 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = SG_PC_pack_sig + 0x35c#64 →
      s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * i) →
      s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = ADDR_SMALL_LIMBS + 328#64 →
      ∃ st t, Steps image s st st t ∧ st ≤ 30 * rem ∧
        t.pc = SG_PC_pack_sig + 0x378#64 ∧
        t.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2822 ∧
        t.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 41) ∧
        RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧
        MemEqOutside [(0x50, 0xb60)] s t := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro i hirem _ s hpc h8 h9 h18
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_pack_sig
    have hlimN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)).toNat = 0x50 + 2658 + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hstA := symRun_reloc psStArgSym psIndepStArg (CodeAt.sub hc.ps 215 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, psStArgSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h9, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hlimN]; omega) (by rw [hlimN]; omega))
    set s1 := psStArgSym.res.st.toState s (psStArgSym.res.pc.eval s + ((base + 0x35c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 218) := by
      rw [SymState.toState_pc]; dsimp only [psStArgSym.res, E.eval]; exact bv_reloc_off base 0x35c#64 0x100c#64 0x368#64 (by decide)
    have hs1pr : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym psPresStArg s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStArg s _
    obtain ⟨s2, hstS, hs2pc, hs2pr1, hs2m1, _, _⟩ :=
      ps_call_store_le_bytes hc 218 0xe05fe0ef#32 0x1fee04#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) (s1.getReg .x11) 4 (by decide) (by decide)
        (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        (by rw [SymState.toState_getReg]; dsimp only [psStArgSym.res, RegFile.get, E.eval, BinOp.eval]; exact h8) rfl
        (by rw [SymState.toState_getReg]; rfl)
    have hs2pr : RegsPreserved callerClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hstN := symRun_reloc psStNextSym psIndepStNext (CodeAt.sub hc.ps 219 3 (by decide)) s2 hs2pc (by trivial)
    set s3 := psStNextSym.res.st.toState s2 (psStNextSym.res.pc.eval s2 + ((base + 0x36c#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x8, .x9] s2 s3 := regsPreserved_of_sym psPresStNext s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStNext s2 _
    have hs3pr : RegsPreserved (.x8 :: .x9 :: callerClob) s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m : MemEqOutside [(0x50, 0xb60)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
    have hs3_8 : s3.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x8 (by decide)).trans h8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (by rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 2658 + 4 * i + 4 = 2658 + 4 * (i + 1) by omega])
    have hs3_9 : s3.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [psStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [(hs2pr .x9 (by decide)).trans h9, BitVec.add_assoc]; exact congrArg (ADDR_SMALL_LIMBS + ·) (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega])
    cases rem' with
    | zero =>
      have hi40 : i = 40 := by omega
      have hs3pc : s3.pc = base + 0x378#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x36c#64 0x100c#64 0x378#64 (by decide)
      exact ⟨_, s3, (hstA.trans hstS).trans hstN, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        hs3pc, by rw [hs3_8, hi40], by rw [hs3_9, hi40], hs3pr, hs3m⟩
    | succ rem'' =>
      have hs3pc : s3.pc = base + 0x35c#64 := by
        rw [SymState.toState_pc]; dsimp only [psStNextSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [(hs2pr .x9 (by decide)).trans h9, (hs2pr .x18 (by decide)).trans h18]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x36c#64 0xff0#64 0x35c#64 (by decide)
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht8, ht9, htpr3, htm3⟩ :=
        ih (i + 1) (by omega) (by omega) s3 hs3pc hs3_8 hs3_9 ((hs3pr .x18 (by decide)).trans h18)
      exact ⟨_, t, ((hstA.trans hstS).trans hstN).trans hstR, by dsimp only [psStArgSym.res, psStNextSym.res]; omega,
        htpc, ht8, ht9, hs3pr.sgComp htpr3, hs3m.trans htm3⟩

private theorem ps_store_limbs_any {image : Image} (hc : PackSigCode image)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + 0x34c#64)
    (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658) :
    ∃ st t, Steps image s st st t ∧ st ≤ 1400 ∧
      t.pc = SG_PC_pack_sig + 0x388#64 ∧
      RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t := by
  set base := SG_PC_pack_sig
  have hstI := symRun_reloc psStInitSym psIndepStInit (CodeAt.sub hc.ps 211 4 (by decide)) s hpc (by trivial)
  set s1 := psStInitSym.res.st.toState s (psStInitSym.res.pc.eval s + ((base + 0x34c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x35c#64 := by
    rw [SymState.toState_pc]; dsimp only [psStInitSym.res, E.eval]; exact bv_reloc_off base 0x34c#64 0x1010#64 0x35c#64 (by decide)
  have hs1pr : RegsPreserved [.x9, .x18] s s1 := regsPreserved_of_sym psPresStInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemStInit s _
  obtain ⟨stL, s2, hstL, hstLLe, hs2pc, hs2_8, hs2_9, hs2pr1, hs2m1⟩ :=
    ps_stlimbs_loop_any hc 41 0 rfl (by decide) s1 hs1pc ((hs1pr .x8 (by simp)).trans h8) rfl rfl
  have hs2pr : RegsPreserved (.x8 :: .x9 :: .x18 :: callerClob) s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
  have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
  have hstA := symRun_reloc psStLastSym psIndepStLast (CodeAt.sub hc.ps 222 3 (by decide)) s2 hs2pc
    (by dsimp only [Result.obligs, Oblig.all, psStLastSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs2_9]; decide)
  set s3 := psStLastSym.res.st.toState s2 (psStLastSym.res.pc.eval s2 + ((base + 0x378#64) - 0x1000#64))
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 225) := by
    rw [SymState.toState_pc]; dsimp only [psStLastSym.res, E.eval]; exact bv_reloc_off base 0x378#64 0x100c#64 0x384#64 (by decide)
  have hs3pr2 : RegsPreserved [.x10, .x11, .x12] s2 s3 := regsPreserved_of_sym psPresStLast s2 _
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemStLast s2 _
  obtain ⟨t, hstS, htpc, htpr3, htm3, _, _⟩ :=
    ps_call_store_le_bytes hc 225 0xde9fe0ef#32 0x1fede8#21 rfl rfl (by decide) s3 hs3pc
      (0x50#64 + BitVec.ofNat 64 2822) (s3.getReg .x11) 3 (by decide) (by decide) (by decide) (by decide)
      (by rw [SymState.toState_getReg]; dsimp only [psStLastSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs2_8) rfl
      (by rw [SymState.toState_getReg]; rfl)
  exact ⟨_, t, ((hstI.trans hstL).trans hstA).trans hstS, by dsimp only [psStInitSym.res, psStLastSym.res]; omega,
    htpc, hs2pr.sgComp ((hs3pr2.sgWeaken (by decide)).sgComp (htpr3.sgWeaken (by decide))),
    hs2m.trans (fun a ha => (htm3 a ha).trans (hs3m2 a))⟩

/-- Unconditional `pack_sig` specification: always runs in `≤ 45000` steps / `≤ 55000` cycles,
    and writes `encodeWide p` whenever `Encodable p`. -/
theorem packSig_spec_cond {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100080 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (hsp : s.getReg .x2 = sp)
    (hro : RodataAt s) (hpm : ParsedSigInMem s p) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 45000 ∧ cyc ≤ 55000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (packSigRange sp) s t ∧
      (Encodable p → readBuffer t 0x50 WIDE_BYTES = encodeWide p) := by
  by_cases hp : Encodable p
  · obtain ⟨st, cyc, t, hst, hstL, hcycL, htpc, htpr, htm, hbuf⟩ := packSig_spec hc p hp sp hsp8 hspLo hspHi s hpc hsp hro hpm
    exact ⟨st, cyc, t, hst, hstL, hcycL, htpc, htpr, htm, fun _ => hbuf⟩
  · have hroLo : RODATA_LO = 0xfffbf0 := rfl
    obtain ⟨s1, hst1, hs1pc, hs1_2, hs1pr, hs1m, hs1fr⟩ := ps_prologue hc.ps sp hsp8 hspLo hspHi s hpc hsp
    have hs1pm : ParsedSigInMem s1 p := hpm.of_memEqOutside hs1m
      (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
      (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
    obtain ⟨st2, s2, hst2, hst2Le, hs2pc, hs2_8, hs2_19, hs2pr, hs2m, _, _⟩ := ps_fields_spec hc p s1 hs1pc hs1pm
    obtain ⟨s3, hst3, hs3pc, hs3pr, hs3m, _, _⟩ := ps_zlimbs_spec hc.ps s2 hs2pc
    obtain ⟨st4, cyc4, s4, hst4, hst4Le, hcyc4Le, hs4pc, hs4pr, hs4m⟩ := ps_horner_steps_any hc s3 hs3pc ((hs3pr .x19 (by simp)).trans hs2_19)
    have hs4_8 : s4.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2658 := (hs4pr .x8 (by decide)).trans ((hs3pr .x8 (by simp)).trans hs2_8)
    obtain ⟨st5, s5, hst5, hst5Le, hs5pc, hs5pr, hs5m⟩ := ps_store_limbs_any hc s4 hs4pc hs4_8
    have hm15 : MemEqOutside [(0x50, 0xb60), (0x1800, 0x1960), (0x1a00, 0x1fa8)] s1 s5 :=
      (((hs2m.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)).trans
        (hs3m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))).trans
        (hs4m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))).trans
        (hs5m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩))
    have hsp80_off : ∀ off : Nat, off ≤ 64 → (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 80 + off :=
      fun off ho => hts_sp_off sp 80 0xffffffffffffffb0#64 (by omega) (by omega) (by decide) off (by omega)
    have hsp80_0 : (sp + 0xffffffffffffffb0#64).toNat = sp.toNat - 80 := by
      have h := hsp80_off 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
    have hfr_m : ∀ off : Nat, off ≤ 64 → s5.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off) =
        s1.getMem (sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off) := fun off ho =>
      hm15 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; rw [hsp80_off off ho]; omega))
    have hs5fr : psFrameSaved s s5 (sp + 0xffffffffffffffb0#64) :=
      ⟨(hm15 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; rw [hsp80_0]; omega))).trans hs1fr.1,
       (hfr_m 8 (by omega)).trans hs1fr.2.1, (hfr_m 16 (by omega)).trans hs1fr.2.2.1,
       (hfr_m 24 (by omega)).trans hs1fr.2.2.2.1, (hfr_m 32 (by omega)).trans hs1fr.2.2.2.2.1,
       (hfr_m 40 (by omega)).trans hs1fr.2.2.2.2.2.1, (hfr_m 48 (by omega)).trans hs1fr.2.2.2.2.2.2.1,
       (hfr_m 56 (by omega)).trans hs1fr.2.2.2.2.2.2.2.1, (hfr_m 64 (by omega)).trans hs1fr.2.2.2.2.2.2.2.2⟩
    have hs5pr_all : RegsPreserved (.x2 :: psFieldsClob) s s5 :=
      ((((hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))).sgComp
        (hs3pr.sgWeaken (by decide))).sgComp (hs4pr.sgWeaken (by decide))).sgComp (hs5pr.sgWeaken (by decide))
    have hs5_2 : s5.getReg .x2 = sp + 0xffffffffffffffb0#64 :=
      (hs5pr .x2 (by decide)).trans ((hs4pr .x2 (by decide)).trans ((hs3pr .x2 (by simp)).trans ((hs2pr .x2 (by decide)).trans hs1_2)))
    obtain ⟨t, hst6, htpc, htpr, htm6⟩ := ps_epilogue hc.ps sp hsp8 hspLo hspHi s s5 hsp hs5pc hs5_2 hs5fr hs5pr_all
    have hmAll : MemEqOutside (packSigRange sp) s t := fun a ha =>
      (htm6 a).trans (((hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩)).trans
        (hm15.sgWeaken (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩))) a ha)
    exact ⟨_, _, t, ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6, by omega, by omega,
      htpc, htpr, hmAll, fun h => absurd h hp⟩

end ShrincsGolfCandidate.M167_2832.Machine.PackSigProof
