import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

/-!
# `M167_2832` Recursive HT Subtree Sign Proof (`HtTreeSignProof.lean`)

Proves `htSubtree_spec` (`CODE_ht_subtree`, 88 insns at `SG_PC_ht_subtree = 0x2a10`),
matching `Scheme.htSubtreeM` for HT layers `0..2` (`h ≤ 9`).
Factored into 5 small pure-`Steps` helpers (`hts_rec_pro`, `hts_rec_mid`, `hts_rec_auth`,
`hts_rec_hdr`, `hts_rec_ep`) so `htSubtree_spec` has zero nested `SymState.toState` chains.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def HasHtsChains (t : MachineState) (layer : Nat) (opt : Option (List Node)) : Prop :=
  ∃ chs, opt = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs

theorem hts_sp64_n (sp : Word) (hspLo : 64 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    (sp + 0xffffffffffffffc0#64).toNat = sp.toNat - 64 := by
  have h := hts_sp_off sp 64 0xffffffffffffffc0#64 hspLo hspHi (by decide) 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h

theorem hts_dec_h (h' : Nat) (hh : h' < 9) :
    BitVec.ofNat 64 (h' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 h' := by
  have h := bv_add_neg_const (BitVec.ofNat 64 (h' + 1)) 0xffffffffffffffff#64 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by decide)
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.add_sub_cancel] at h; exact h

/-! ### Helper 1: Recursive Entry & Prologue (`0`, `28..38`) -/

theorem hts_rec_pro {image : Image} (hc : HtSubtreeCode image)
    (h' baseIdx : Nat) (sp : Word) (s : MachineState)
    (hh : h' < 9) (hpow_le : 2 ^ h' ≤ 512)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s.pc = SG_PC_ht_subtree)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (h' + 1))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 baseIdx) :
    let sp64 := sp + 0xffffffffffffffc0#64
    ∃ s2 : MachineState,
      Steps image s 12 12 s2 ∧
      s2.pc = SG_PC_ht_subtree + 0x9c#64 ∧
      s2.getReg .x2 = sp64 ∧
      s2.getReg .x8 = BitVec.ofNat 64 (h' + 1) ∧
      s2.getReg .x9 = BitVec.ofNat 64 baseIdx ∧
      s2.getReg .x10 = BitVec.ofNat 64 h' ∧
      s2.getReg .x11 = BitVec.ofNat 64 baseIdx ∧
      s2.getReg .x18 = BitVec.ofNat 64 (2 ^ h') ∧
      RegsPreserved [.x2, .x5, .x8, .x9, .x10, .x11, .x18] s s2 ∧
      MemEqOutside [(sp.toNat - 64, sp.toNat)] s s2 ∧
      s2.getMem sp64 = s.getReg .x1 ∧
      s2.getMem (sp64 + 8#64) = s.getReg .x8 ∧
      s2.getMem (sp64 + 16#64) = s.getReg .x9 ∧
      s2.getMem (sp64 + 24#64) = s.getReg .x18 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set sp64 := sp + 0xffffffffffffffc0#64
  have hsp64_n : sp64.toNat = sp.toNat - 64 := hts_sp64_n sp (by omega) hspHi
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hsp_m40 : sp + 0xffffffffffffffd8#64 = sp64 + 24#64 := by dsimp only [sp64]; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m48 : sp + 0xffffffffffffffd0#64 = sp64 + 16#64 := by dsimp only [sp64]; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m56 : sp + 0xffffffffffffffc8#64 = sp64 + 8#64  := by dsimp only [sp64]; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m64 : sp + 0xffffffffffffffc0#64 = sp64         := rfl
  have hsubE : CodeAt image pcBase htsEntry := by simpa [htsEntry] using CodeAt.sub hc.hts 0 1 (by decide)
  have hstE := symRun_reloc htsEntrySym htsIndepEntry hsubE s hpc (by trivial)
  set s1 := htsEntrySym.res.st.toState s (htsEntrySym.res.pc.eval s + (pcBase - 0x1000#64))
  have hne0 : BitVec.ofNat 64 (h' + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; omega
  have hs1pc : s1.pc = pcBase + 0x70#64 := by
    rw [SymState.toState_pc]; dsimp only [htsEntrySym.res]
    rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [ha0]; simp [hne0])]
    dsimp only [E.eval]; exact bv_reloc_eq pcBase 0x1070#64 0x70#64 (by decide)
  have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => regsPreserved_of_sym htsPresEntry s _ r (by simp)
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil htsMemEntry s _
  have hstRP := symRun_reloc htsRProSym htsIndepRPro (CodeAt.sub hc.hts 28 11 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, htsRProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hs1r, hsp, hsp_m40, hsp_m48, hsp_m56, hsp_m64]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 24 (by omega)]; omega) (by rw [hsp64_off 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 16 (by omega)]; omega) (by rw [hsp64_off 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 8 (by omega)]; omega) (by rw [hsp64_off 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_n]; omega) (by rw [hsp64_n]; omega)⟩)
  set s2 := htsRProSym.res.st.toState s1 (htsRProSym.res.pc.eval s1 + ((pcBase + 0x70#64) - 0x1000#64))
  have hs2pc : s2.pc = pcBase + 0x9c#64 := by
    rw [SymState.toState_pc]; dsimp only [htsRProSym.res, E.eval]
    exact bv_reloc_off pcBase 0x70#64 0x102c#64 0x9c#64 (by decide)
  have hs2pr1 : RegsPreserved [.x2, .x5, .x8, .x9, .x10, .x11, .x18] s1 s2 := regsPreserved_of_sym htsPresRPro s1 _
  have hs2m1 : MemEqOutside [(sp.toNat - 64, sp.toNat)] s1 s2 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp]
      (first | rw [hsp_m40] | rw [hsp_m48] | rw [hsp_m56] | rw [hsp_m64]); intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hsp64_off 24 (by omega)] at h | rw [hsp64_off 16 (by omega)] at h
               | rw [hsp64_off 8 (by omega)] at h | rw [hsp64_n] at h)
        omega))
  have hdec_h := hts_dec_h h' hh
  have hhalf_bv : (1#64 : Word) <<< ((BitVec.ofNat 64 h').toNat % 64) = BitVec.ofNat 64 (2 ^ h') := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 from rfl,
      bv_ofNat_toNat_of_lt (by omega : h' < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h' < 64),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 2 ^ h' < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : 2 ^ h' < 2 ^ 64)]
  have hne64 := sg_bv_add_ne sp64
  refine ⟨s2, Steps.of_eq (hstE.trans hstRP) (by dsimp only [htsEntrySym.res, htsRProSym.res])
      (by dsimp only [htsEntrySym.res, htsRProSym.res]), hs2pc,
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1r, hsp],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval]; rw [hs1r, ha0],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval]; rw [hs1r, ha1],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1r, ha0, hdec_h],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval]; rw [hs1r, ha1],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1r, ha0, hdec_h, hhalf_bv],
    fun r hr => (hs2pr1 r hr).trans (hs1r r), fun a ha => (hs2m1 a ha).trans (hs1m a), ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40]; have h := hne64 0#64 24#64 (by decide); simpa using h),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m48]; have h := hne64 0#64 16#64 (by decide); simpa using h),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m56]; have h := hne64 0#64 8#64 (by decide); simpa using h),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m64])]; exact hs1r .x1
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40]; exact hne64 8#64 24#64 (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m48]; exact hne64 8#64 16#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m56])]; exact hs1r .x8
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40]; exact hne64 16#64 24#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m48])]; exact hs1r .x9
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40])]; exact hs1r .x18

/-! ### Helper 2: Save Left Node & Setup Right Call (`40..44`) -/

theorem hts_rec_mid {image : Image} (hc : HtSubtreeCode image)
    (h' baseIdx : Nat) (lNd : Node) (sp : Word) (s4 : MachineState)
    (hh : h' < 9) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s4.pc = SG_PC_ht_subtree + 0xa0#64)
    (h2 : s4.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (h8 : s4.getReg .x8 = BitVec.ofNat 64 (h' + 1))
    (h9 : s4.getReg .x9 = BitVec.ofNat 64 baseIdx)
    (h18 : s4.getReg .x18 = BitVec.ofNat 64 (2 ^ h'))
    (hl0 : s4.getReg .x10 = nodeLo0 lNd) (hl1 : s4.getReg .x11 = nodeLo1 lNd)
    (hl2 : s4.getReg .x12 = BitVec.ofNat 64 (nodeHiBit lNd)) :
    let sp64 := sp + 0xffffffffffffffc0#64
    ∃ s5 : MachineState,
      Steps image s4 5 5 s5 ∧
      s5.pc = SG_PC_ht_subtree + 0xb4#64 ∧
      s5.getReg .x10 = BitVec.ofNat 64 h' ∧
      s5.getReg .x11 = BitVec.ofNat 64 (baseIdx + 2 ^ h') ∧
      RegsPreserved [.x10, .x11] s4 s5 ∧
      MemEqOutside [(sp.toNat - 32, sp.toNat)] s4 s5 ∧
      s5.getMem (sp64 + 32#64) = nodeLo0 lNd ∧
      s5.getMem (sp64 + 40#64) = nodeLo1 lNd ∧
      s5.getMem (sp64 + 48#64) = BitVec.ofNat 64 (nodeHiBit lNd) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set sp64 := sp + 0xffffffffffffffc0#64
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hstMid := symRun_reloc htsRMidSym htsIndepRMid (CodeAt.sub hc.hts 40 5 (by decide)) s4 hpc
    (by dsimp only [Result.obligs, Oblig.all, htsRMidSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h2]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 48 (by omega)]; omega) (by rw [hsp64_off 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 40 (by omega)]; omega) (by rw [hsp64_off 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 32 (by omega)]; omega) (by rw [hsp64_off 32 (by omega)]; omega)⟩)
  set s5 := htsRMidSym.res.st.toState s4 (htsRMidSym.res.pc.eval s4 + ((pcBase + 0xa0#64) - 0x1000#64))
  have hs5pc : s5.pc = pcBase + 0xb4#64 := by
    rw [SymState.toState_pc]; dsimp only [htsRMidSym.res, E.eval]
    exact bv_reloc_off pcBase 0xa0#64 0x1014#64 0xb4#64 (by decide)
  have hs5pr4 : RegsPreserved [.x10, .x11] s4 s5 := regsPreserved_of_sym htsPresRMid s4 _
  have hs5m4 : MemEqOutside [(sp.toNat - 32, sp.toNat)] s4 s5 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRMidSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [h2]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hsp64_off 48 (by omega)] at h | rw [hsp64_off 40 (by omega)] at h
               | rw [hsp64_off 32 (by omega)] at h)
        omega))
  have hne64 := sg_bv_add_ne sp64
  refine ⟨s5, Steps.of_eq hstMid (by dsimp only [htsRMidSym.res]) (by dsimp only [htsRMidSym.res]), hs5pc,
    by rw [SymState.toState_getReg]; dsimp only [htsRMidSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h8, hts_dec_h h' hh],
    by rw [SymState.toState_getReg]; dsimp only [htsRMidSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h9, h18, bv_ofNat_add],
    hs5pr4, hs5m4, ?_, ?_, ?_⟩
  · rw [SymState.toState_getMem]; dsimp only [htsRMidSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h2]; exact hne64 32#64 48#64 (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h2]; exact hne64 32#64 40#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2])]; exact hl0
  · rw [SymState.toState_getMem]; dsimp only [htsRMidSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h2]; exact hne64 40#64 48#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2])]; exact hl1
  · rw [SymState.toState_getMem]; dsimp only [htsRMidSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2])]; exact hl2

/-! ### Helper 3: Post-Recursion Load & Auth-Path Capture (`46..69`) -/

theorem hts_rec_auth {image : Image} (hc : HtSubtreeCode image)
    (layer h' baseIdx targetLf : Nat) (lNd rNd : Node)
    (lAuth rAuth : List Node) (lCh rCh : Option (List Node))
    (sp : Word) (s7 : MachineState)
    (hly : layer < 3) (hh : h' < 9) (hbase : baseIdx + 2 ^ (h' + 1) ≤ 1024) (htgt : targetLf < 1024)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 + 64 * (h' + 1) + 16 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s7.pc = SG_PC_ht_subtree + 0xb8#64)
    (h2 : s7.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (h8 : s7.getReg .x8 = BitVec.ofNat 64 (h' + 1))
    (h9 : s7.getReg .x9 = BitVec.ofNat 64 baseIdx)
    (h18 : s7.getReg .x18 = BitVec.ofNat 64 (2 ^ h'))
    (h22 : s7.getReg .x22 = BitVec.ofNat 64 targetLf)
    (hr0 : s7.getReg .x10 = nodeLo0 rNd) (hr1 : s7.getReg .x11 = nodeLo1 rNd)
    (hr2 : s7.getReg .x12 = BitVec.ofNat 64 (nodeHiBit rNd))
    (hlNd : s7.getMem (sp + 0xffffffffffffffc0#64 + 32#64) = nodeLo0 lNd ∧
            s7.getMem (sp + 0xffffffffffffffc0#64 + 40#64) = nodeLo1 lNd ∧
            s7.getMem (sp + 0xffffffffffffffc0#64 + 48#64) = BitVec.ofNat 64 (nodeHiBit lNd))
    (hL7 : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' →
            NodeArrayAt s7 ADDR_SG_AUTH h' lAuth ∧ HasHtsChains s7 layer lCh)
    (hR7 : baseIdx + 2 ^ h' ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' + 2 ^ h' →
            NodeArrayAt s7 ADDR_SG_AUTH h' rAuth ∧ HasHtsChains s7 layer rCh) :
    ∃ s9 : MachineState, ∃ k9 : Nat, k9 ≤ 21 ∧
      Steps image s7 k9 k9 s9 ∧
      s9.pc = SG_PC_ht_subtree + 0x118#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17] s7 s9 ∧
      s9.getReg .x12 = nodeLo0 lNd ∧ s9.getReg .x13 = nodeLo1 lNd ∧
      s9.getReg .x14 = BitVec.ofNat 64 (nodeHiBit lNd) ∧
      s9.getReg .x15 = nodeLo0 rNd ∧ s9.getReg .x16 = nodeLo1 rNd ∧
      s9.getReg .x17 = BitVec.ofNat 64 (nodeHiBit rNd) ∧
      (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
        MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s7 s9 ∧
        NodeArrayAt s9 ADDR_SG_AUTH (h' + 1)
          (if targetLf < baseIdx + 2 ^ h' then lAuth ++ [rNd] else rAuth ++ [lNd]) ∧
        HasHtsChains s9 layer (if targetLf < baseIdx + 2 ^ h' then lCh else rCh)) ∧
      (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) →
        ∀ a, s9.getMem a = s7.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set sp64 := sp + 0xffffffffffffffc0#64
  have hpow_pos : 1 ≤ 2 ^ h' := Nat.one_le_pow h' 2 (by decide)
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hpow_le : 2 ^ h' ≤ 512 := by have : 2 ^ h' * 2 ≤ 1024 := (by rw [← Nat.pow_succ]; omega); omega
  have hbase_lt : baseIdx < 1024 := by rw [Nat.pow_succ] at hbase; omega
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hstPost := symRun_reloc htsRPostSym htsIndepRPost (CodeAt.sub hc.hts 46 7 (by decide)) s7 hpc
    (by dsimp only [Result.obligs, Oblig.all, htsRPostSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h2]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 48 (by omega)]; omega) (by rw [hsp64_off 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 40 (by omega)]; omega) (by rw [hsp64_off 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 32 (by omega)]; omega) (by rw [hsp64_off 32 (by omega)]; omega)⟩)
  set s8 := htsRPostSym.res.st.toState s7 (htsRPostSym.res.pc.eval s7 + ((pcBase + 0xb8#64) - 0x1000#64))
  have hs8pr7 : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s7 s8 := regsPreserved_of_sym htsPresRPost s7 _
  have hs8m7 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil htsMemRPost s7 _
  have hs8_nodes : s8.getReg .x12 = nodeLo0 lNd ∧ s8.getReg .x13 = nodeLo1 lNd ∧
      s8.getReg .x14 = BitVec.ofNat 64 (nodeHiBit lNd) ∧
      s8.getReg .x15 = nodeLo0 rNd ∧ s8.getReg .x16 = nodeLo1 rNd ∧
      s8.getReg .x17 = BitVec.ofNat 64 (nodeHiBit rNd) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h2, hlNd.1]
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h2, hlNd.2.1]
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h2, hlNd.2.2]
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval]; exact hr0
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval]; exact hr1
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval]; exact hr2
  by_cases hltLo : targetLf < baseIdx
  · have hs8pc : s8.pc = pcBase + 0x118#64 := by
      rw [SymState.toState_pc]; dsimp only [htsRPostSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval]; rw [h22, h9]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off pcBase 0xb8#64 0x1060#64 0x118#64 (by decide)
    exact ⟨s8, 7, by omega, Steps.of_eq hstPost (by dsimp only [htsRPostSym.res]) (by dsimp only [htsRPostSym.res]),
      hs8pc, hs8pr7.sgWeaken (by decide), hs8_nodes.1, hs8_nodes.2.1, hs8_nodes.2.2.1,
      hs8_nodes.2.2.2.1, hs8_nodes.2.2.2.2.1, hs8_nodes.2.2.2.2.2,
      fun h => absurd h (by omega), fun _ => hs8m7⟩
  · have hs8pc : s8.pc = pcBase + 0xd4#64 := by
      rw [SymState.toState_pc]; dsimp only [htsRPostSym.res]
      rw [sgEval_ite_false (by
        dsimp only [CmpOp.eval, E.eval]; rw [h22, h9]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off pcBase 0xb8#64 0x101c#64 0xd4#64 (by decide)
    have hstHi := symRun_reloc htsRHiChkSym htsIndepRHiChk (CodeAt.sub hc.hts 53 3 (by decide)) s8 hs8pc (by trivial)
    set s8a := htsRHiChkSym.res.st.toState s8 (htsRHiChkSym.res.pc.eval s8 + ((pcBase + 0xd4#64) - 0x1000#64))
    have hs8apr : RegsPreserved [.x5] s8 s8a := regsPreserved_of_sym htsPresRHiChk s8 _
    have hs8am : ∀ a, s8a.getMem a = s7.getMem a := fun a => (SymState.memEq_of_nil htsMemRHiChk s8 _ a).trans (hs8m7 a)
    have h2half_bv : BitVec.ofNat 64 baseIdx + (BitVec.ofNat 64 (2 ^ h') <<< 1) =
        BitVec.ofNat 64 (baseIdx + 2 ^ (h' + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 2 ^ h' < 2 ^ 64), Nat.shiftLeft_eq, Nat.pow_succ 2 h',
        Nat.mod_eq_of_lt (by omega : 2 ^ h' * 2 ^ 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : baseIdx + 2 ^ h' * 2 ^ 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ h' * 2 < 2 ^ 64)]; ring
    by_cases hgeHi : baseIdx + 2 ^ (h' + 1) ≤ targetLf
    · have hs8apc : s8a.pc = pcBase + 0x118#64 := by
        rw [SymState.toState_pc]; dsimp only [htsRHiChkSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [sg_sh_1, hs8pr7 .x22 (by simp), h22, hs8pr7 .x9 (by simp), h9,
            hs8pr7 .x18 (by simp), h18, h2half_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ (h' + 1) < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off pcBase 0xd4#64 0x1044#64 0x118#64 (by decide)
      exact ⟨s8a, 10, by omega, Steps.of_eq (hstPost.trans hstHi)
          (by dsimp only [htsRPostSym.res, htsRHiChkSym.res]) (by dsimp only [htsRPostSym.res, htsRHiChkSym.res]),
        hs8apc, (hs8pr7.sgWeaken (by decide)).sgComp (hs8apr.sgWeaken (by decide)),
        (hs8apr .x12 (by simp)).trans hs8_nodes.1, (hs8apr .x13 (by simp)).trans hs8_nodes.2.1,
        (hs8apr .x14 (by simp)).trans hs8_nodes.2.2.1, (hs8apr .x15 (by simp)).trans hs8_nodes.2.2.2.1,
        (hs8apr .x16 (by simp)).trans hs8_nodes.2.2.2.2.1, (hs8apr .x17 (by simp)).trans hs8_nodes.2.2.2.2.2,
        fun h => absurd h (by omega), fun _ => hs8am⟩
    · have hIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) := by omega
      have hs8apc : s8a.pc = pcBase + 0xe0#64 := by
        rw [SymState.toState_pc]; dsimp only [htsRHiChkSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [sg_sh_1, hs8pr7 .x22 (by simp), h22, hs8pr7 .x9 (by simp), h9,
            hs8pr7 .x18 (by simp), h18, h2half_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ (h' + 1) < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off pcBase 0xd4#64 0x100c#64 0xe0#64 (by decide)
      have hstAC := symRun_reloc htsRAuthCSym htsIndepRAuthC (CodeAt.sub hc.hts 56 7 (by decide)) s8a hs8apc (by trivial)
      set s8b := htsRAuthCSym.res.st.toState s8a (htsRAuthCSym.res.pc.eval s8a + ((pcBase + 0xe0#64) - 0x1000#64))
      have hs8bpr : RegsPreserved [.x5, .x6, .x7] s8a s8b := regsPreserved_of_sym htsPresRAuthC s8a _
      have hs8bm : ∀ a, s8b.getMem a = s7.getMem a := fun a => (SymState.memEq_of_nil htsMemRAuthC s8a _ a).trans (hs8am a)
      have hs8b_6 : s8b.getReg .x6 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h') := by
        rw [SymState.toState_getReg]; dsimp only [htsRAuthCSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [sg_sh_5, hs8apr .x8 (by simp), hs8pr7 .x8 (by simp), h8, hts_dec_h h' hh, BitVec.add_comm]
        exact hts_auth_addr h' (by omega)
      have hneAuth := sg_bv_add_ne (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h'))
      have hbaseHalf : BitVec.ofNat 64 baseIdx + BitVec.ofNat 64 (2 ^ h') =
          BitVec.ofNat 64 (baseIdx + 2 ^ h') := bv_ofNat_add _ _
      by_cases hLeft : targetLf < baseIdx + 2 ^ h'
      · have hs8bpc : s8b.pc = pcBase + 0xfc#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRAuthCSym.res]
          rw [sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]
            rw [hs8apr .x22 (by simp), hs8pr7 .x22 (by simp), h22,
              hs8apr .x9 (by simp), hs8pr7 .x9 (by simp), h9,
              hs8apr .x18 (by simp), hs8pr7 .x18 (by simp), h18, hbaseHalf]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
              bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ h' < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off pcBase 0xe0#64 0x101c#64 0xfc#64 (by decide)
        have hstSt := symRun_reloc htsRStRSym htsIndepRStR (CodeAt.sub hc.hts 63 3 (by decide)) s8b hs8bpc
          (by dsimp only [Result.obligs, Oblig.all, htsRStRSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs8b_6]
              refine ⟨bgsAccessValid8 (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)⟩)
        set s8c := htsRStRSym.res.st.toState s8b (htsRStRSym.res.pc.eval s8b + ((pcBase + 0xfc#64) - 0x1000#64))
        have hs8cpc : s8c.pc = pcBase + 0x108#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRStRSym.res, E.eval]
          exact bv_reloc_off pcBase 0xfc#64 0x100c#64 0x108#64 (by decide)
        have hj := hts_j hc.hts 66 0x0100006f#32 0x10#21 rfl rfl s8c hs8cpc
        set s9 := s8c.setPC (s8c.pc + signExtend21 0x10#21)
        have hs9pc : s9.pc = pcBase + 0x118#64 := by dsimp only [s9, MachineState.setPC]; rw [hs8cpc]; decide
        have hs9m7 : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s7 s9 := by
          have hm : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s8b s8c := by
            apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRStRSym.res] at hkv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;> (
              dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; intro heq; subst heq
              rcases ha _ (List.mem_cons_self ..) with h | h <;> (
                dsimp only at h
                (first | rw [hts_auth_toNat h' 16 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 8 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 0 (by omega) (by omega)] at h)
                omega))
          intro a ha; dsimp only [s9]; rw [MachineState.getMem_setPC, hm a ha, hs8bm a]
        have hs9_nd : NodeAt s9 (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h')) rNd := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [s9]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [htsRStRSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 16#64 (by decide); simpa using h),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 8#64 (by decide); simpa using h),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6, BitVec.add_zero])]
            exact (hs8bpr .x15 (by simp)).trans ((hs8apr .x15 (by simp)).trans hs8_nodes.2.2.2.1)
          · dsimp only [s9]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [htsRStRSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; exact hneAuth 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x16 (by simp)).trans ((hs8apr .x16 (by simp)).trans hs8_nodes.2.2.2.2.1)
          · dsimp only [s9]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [htsRStRSym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x17 (by simp)).trans ((hs8apr .x17 (by simp)).trans hs8_nodes.2.2.2.2.2)
        have hs9pr8 : RegsPreserved [.x5, .x6, .x7] s8 s9 := fun r hr => by
          dsimp only [s9]; rw [MachineState.getReg_setPC]
          exact (regsPreserved_of_sym htsPresRStR s8b _ r (by simp)).trans
            ((hs8bpr r hr).trans (hs8apr r (by revert hr; cases r <;> decide)))
        obtain ⟨hlAuth, chs, hlChEq, hchsLen, hlChMem⟩ := hL7 ⟨by omega, hLeft⟩
        have hauth9 : NodeArrayAt s9 ADDR_SG_AUTH (h' + 1) (lAuth ++ [rNd]) :=
          nodeArrayAt_append
            (hlAuth.of_memEqOutside hs9m7 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
              simp at hr; subst hr; right; simp [ADDR_SG_AUTH]))
            (nodeArrayAt_singleton (by simpa using hs9_nd))
        have hch9 : SgChainsInMem s9 chs := fun j hj => (hlChMem j hj).of_memEqOutside hs9m7
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
        exact ⟨s9, 21, le_rfl, Steps.of_eq ((((hstPost.trans hstHi).trans hstAC).trans hstSt).trans hj)
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStRSym.res])
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStRSym.res]),
          hs9pc, (hs8pr7.sgWeaken (by decide)).sgComp (hs9pr8.sgWeaken (by decide)),
          (hs9pr8 .x12 (by simp)).trans hs8_nodes.1, (hs9pr8 .x13 (by simp)).trans hs8_nodes.2.1,
          (hs9pr8 .x14 (by simp)).trans hs8_nodes.2.2.1, (hs9pr8 .x15 (by simp)).trans hs8_nodes.2.2.2.1,
          (hs9pr8 .x16 (by simp)).trans hs8_nodes.2.2.2.2.1, (hs9pr8 .x17 (by simp)).trans hs8_nodes.2.2.2.2.2,
          fun _ => ⟨hs9m7, by rw [if_pos hLeft]; exact hauth9, ⟨chs, by rw [if_pos hLeft]; exact hlChEq, hchsLen, hch9⟩⟩,
          fun h => absurd hIn h⟩
      · have hs8bpc : s8b.pc = pcBase + 0x10c#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRAuthCSym.res]
          rw [sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]
            rw [hs8apr .x22 (by simp), hs8pr7 .x22 (by simp), h22,
              hs8apr .x9 (by simp), hs8pr7 .x9 (by simp), h9,
              hs8apr .x18 (by simp), hs8pr7 .x18 (by simp), h18, hbaseHalf]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
              bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ h' < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off pcBase 0xe0#64 0x102c#64 0x10c#64 (by decide)
        have hstSt := symRun_reloc htsRStLSym htsIndepRStL (CodeAt.sub hc.hts 67 3 (by decide)) s8b hs8bpc
          (by dsimp only [Result.obligs, Oblig.all, htsRStLSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs8b_6]
              refine ⟨bgsAccessValid8 (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)⟩)
        set s9 := htsRStLSym.res.st.toState s8b (htsRStLSym.res.pc.eval s8b + ((pcBase + 0x10c#64) - 0x1000#64))
        have hs9pc : s9.pc = pcBase + 0x118#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRStLSym.res, E.eval]
          exact bv_reloc_off pcBase 0x10c#64 0x100c#64 0x118#64 (by decide)
        have hs9m7 : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s7 s9 := by
          have hm : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s8b s9 := by
            apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRStLSym.res] at hkv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;> (
              dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; intro heq; subst heq
              rcases ha _ (List.mem_cons_self ..) with h | h <;> (
                dsimp only at h
                (first | rw [hts_auth_toNat h' 16 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 8 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 0 (by omega) (by omega)] at h)
                omega))
          intro a ha; rw [hm a ha, hs8bm a]
        have hs9_nd : NodeAt s9 (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h')) lNd := by
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [htsRStLSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 16#64 (by decide); simpa using h),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 8#64 (by decide); simpa using h),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6, BitVec.add_zero])]
            exact (hs8bpr .x12 (by simp)).trans ((hs8apr .x12 (by simp)).trans hs8_nodes.1)
          · rw [SymState.toState_getMem]; dsimp only [htsRStLSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; exact hneAuth 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x13 (by simp)).trans ((hs8apr .x13 (by simp)).trans hs8_nodes.2.1)
          · rw [SymState.toState_getMem]; dsimp only [htsRStLSym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x14 (by simp)).trans ((hs8apr .x14 (by simp)).trans hs8_nodes.2.2.1)
        have hs9pr8 : RegsPreserved [.x5, .x6, .x7] s8 s9 := fun r hr =>
          (regsPreserved_of_sym htsPresRStL s8b _ r (by simp)).trans
            ((hs8bpr r hr).trans (hs8apr r (by revert hr; cases r <;> decide)))
        obtain ⟨hrAuth, chs, hrChEq, hchsLen, hrChMem⟩ := hR7 ⟨by omega, by rw [Nat.pow_succ] at hIn; omega⟩
        have hauth9 : NodeArrayAt s9 ADDR_SG_AUTH (h' + 1) (rAuth ++ [lNd]) :=
          nodeArrayAt_append
            (hrAuth.of_memEqOutside hs9m7 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
              simp at hr; subst hr; right; simp [ADDR_SG_AUTH]))
            (nodeArrayAt_singleton (by simpa using hs9_nd))
        have hch9 : SgChainsInMem s9 chs := fun j hj => (hrChMem j hj).of_memEqOutside hs9m7
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
        exact ⟨s9, 20, by omega, Steps.of_eq (((hstPost.trans hstHi).trans hstAC).trans hstSt)
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStLSym.res])
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStLSym.res]),
          hs9pc, (hs8pr7.sgWeaken (by decide)).sgComp (hs9pr8.sgWeaken (by decide)),
          (hs9pr8 .x12 (by simp)).trans hs8_nodes.1, (hs9pr8 .x13 (by simp)).trans hs8_nodes.2.1,
          (hs9pr8 .x14 (by simp)).trans hs8_nodes.2.2.1, (hs9pr8 .x15 (by simp)).trans hs8_nodes.2.2.2.1,
          (hs9pr8 .x16 (by simp)).trans hs8_nodes.2.2.2.2.1, (hs9pr8 .x17 (by simp)).trans hs8_nodes.2.2.2.2.2,
          fun _ => ⟨hs9m7, by rw [if_neg hLeft]; exact hauth9, ⟨chs, by rw [if_neg hLeft]; exact hrChEq, hchsLen, hch9⟩⟩,
          fun h => absurd hIn h⟩

/-! ### Helper 4: Header Packing (`70..79`) & Epilogue (`81..87`) -/

theorem hts_rec_hdr {image : Image} (hc : HtSubtreeCode image)
    (layer tree h' baseIdx : Nat) (s9 : MachineState)
    (hly : layer < 3) (hh : h' < 9) (hbase : baseIdx < 1024)
    (hpc : s9.pc = SG_PC_ht_subtree + 0x118#64)
    (h8 : s9.getReg .x8 = BitVec.ofNat 64 (h' + 1))
    (h9 : s9.getReg .x9 = BitVec.ofNat 64 baseIdx)
    (h20 : s9.getReg .x20 = BitVec.ofNat 64 layer)
    (h21 : s9.getReg .x21 = BitVec.ofNat 64 tree) :
    ∃ s10 : MachineState,
      Steps image s9 10 10 s10 ∧
      s10.pc = SG_PC_ht_subtree + 0x140#64 ∧
      s10.getReg .x10 = packHdr0 0 KIND_H_HT layer (baseIdx / 2 ^ (h' + 1)) h' 0 0 ∧
      s10.getReg .x11 = BitVec.ofNat 64 tree ∧
      RegsPreserved [.x5, .x10, .x11] s9 s10 ∧
      (∀ a, s10.getMem a = s9.getMem a) := by
  set pcBase := SG_PC_ht_subtree
  have hstHdr := symRun_reloc htsRHdrSym htsIndepRHdr (CodeAt.sub hc.hts 70 10 (by decide)) s9 hpc (by trivial)
  set s10 := htsRHdrSym.res.st.toState s9 (htsRHdrSym.res.pc.eval s9 + ((pcBase + 0x118#64) - 0x1000#64))
  have hs10pc : s10.pc = pcBase + 0x140#64 := by
    rw [SymState.toState_pc]; dsimp only [htsRHdrSym.res, E.eval]
    exact bv_reloc_off pcBase 0x118#64 0x1028#64 0x140#64 (by decide)
  have hidx_lt : baseIdx / 2 ^ (h' + 1) < 1024 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hbase
  have hsrl_eq : BitVec.ofNat 64 baseIdx >>> ((BitVec.ofNat 64 (h' + 1)).toNat % 64) =
      BitVec.ofNat 64 (baseIdx / 2 ^ (h' + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : h' + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h' + 1 < 64),
      Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega : baseIdx / 2 ^ (h' + 1) < 2 ^ 64)]
  refine ⟨s10, Steps.of_eq hstHdr (by dsimp only [htsRHdrSym.res]) (by dsimp only [htsRHdrSym.res]), hs10pc, ?_, ?_,
    regsPreserved_of_sym htsPresRHdr s9 _, SymState.memEq_of_nil htsMemRHdr s9 _⟩
  · rw [SymState.toState_getReg]; dsimp only [htsRHdrSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sg_sh_12, sg_sh_16, sg_sh_28, h20, h9, h8, hsrl_eq, hts_dec_h h' hh]
    exact hts_packHdr0_hHt layer (baseIdx / 2 ^ (h' + 1)) h' hly hidx_lt (by omega)
  · rw [SymState.toState_getReg]; dsimp only [htsRHdrSym.res, RegFile.get, E.eval]; exact h21

/-- At 2b58 the hash result is in a0..a2, but the *right operand* is still in
a5:a6. Only the latter is written to the retired part of the 64-byte frame. -/
theorem hts_retain_step {image : Image} (hc : HtSubtreeCode image)
    (p : Word) (s : MachineState) (hpc : s.pc = 0x2b58#64)
    (hsp : s.getReg .x2 = p) (ha : p.toNat % 8 = 0)
    (hb : p.toNat + 64 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = 0x2b5c#64 ∧
      t.getReg .x1 = s.getMem p ∧ RegsPreserved [.x1] s t ∧
      t.getMem (p + 48#64) = s.getReg .x15 ∧ t.getMem (p + 56#64) = s.getReg .x16 ∧
      MemEqOutside [(p.toNat + 48,p.toNat + 64)] s t := by
  have hm : MEMORY_BYTES = 0x1000000 := rfl
  have off (n : Nat) (hn : n ≤ 64) :
      (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have j := hts_j hc.hts 82 0x2350006f#32 0xa34#21 rfl rfl s hpc
  let u := s.setPC (s.pc + signExtend21 0xa34#21)
  have hpcu : u.pc = 0x358c#64 := by dsimp [u, MachineState.setPC]; rw [hpc]; decide
  have h2u : u.getReg .x2 = p := by simpa only [u, MachineState.getReg_setPC] using hsp
  have hs := symRun_reloc htsKeepSym (by rfl) (CodeAt.sub hc.retain 0 2 (by decide)) u hpcu
    (by dsimp only [Result.obligs, Oblig.all, htsKeepSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h2u]
        exact ⟨bgsAccessValid8 (by rw [off 56 (by decide)]; omega) (by rw [off 56 (by decide)]; omega),
               bgsAccessValid8 (by rw [off 48 (by decide)]; omega) (by rw [off 48 (by decide)]; omega)⟩)
  let v := htsKeepSym.res.st.toState u (htsKeepSym.res.pc.eval u + (0x358c#64 - 0x1000#64))
  have hvpc : v.pc = 0x3594#64 := rfl
  have hvr : RegsPreserved [] u v := SymState.regsPreserved (st := htsKeepSym.res.st) (by rfl) u _
  have hvm : MemEqOutside [(p.toNat+48,p.toNat+64)] u v := by
    apply SymState.memEqOutside; intro kv hkv a ha'
    simp only [htsKeepSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> dsimp only [Addr.eval, E.eval] <;> rw [h2u] <;>
      intro e <;> subst e <;> have h := ha' _ (List.mem_cons_self ..) <;>
      dsimp only at h <;> first | rw [off 56 (by decide)] at h; omega | rw [off 48 (by decide)] at h; omega
  have hv48 : v.getMem (p+48#64) = s.getReg .x15 := by
    rw [SymState.toState_getMem]; dsimp only [htsKeepSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h2u]; exact sg_bv_add_ne p _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2u])]
    rfl
  have hv56 : v.getMem (p+56#64) = s.getReg .x16 := by
    rw [SymState.toState_getMem]; dsimp only [htsKeepSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2u])] <;> rfl
  have hvsp := (hvr .x2 (by simp)).trans h2u
  have hs' := symRun_reloc htsReplaySym (by rfl) (CodeAt.sub hc.retain 2 1 (by decide)) v hvpc
    (by dsimp only [Result.obligs, Oblig.all, htsReplaySym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hvsp, BitVec.add_zero]; exact bgsAccessValid8 (by omega) ha)
  let z := htsReplaySym.res.st.toState v (htsReplaySym.res.pc.eval v + (0x3594#64 - 0x1000#64))
  have hzpc : z.pc = 0x3598#64 := rfl
  have j' := hts_j hc.retain 3 0xdc4ff06f#32 0x1ff5c4#21 rfl rfl z hzpc
  have hzr : RegsPreserved [.x1] v z := SymState.regsPreserved (st := htsReplaySym.res.st) (by rfl) v _
  have hzm : ∀ a, z.getMem a = v.getMem a := SymState.memEq_of_nil (st := htsReplaySym.res.st) (by rfl) v _
  refine ⟨_, Steps.of_eq (((j.trans hs).trans hs').trans j') rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change z.pc + signExtend21 0x1ff5c4#21 = _; rw [hzpc]; decide
  · rw [MachineState.getReg_setPC, SymState.toState_getReg]
    dsimp only [htsReplaySym.res, RegFile.get, E.eval, Addr.eval]
    simp only [hvsp, BitVec.add_zero]
    rw [hvm _ (by intro r hr; simp at hr; subst hr; left; omega)] <;> rfl
  · intro r hr; rw [MachineState.getReg_setPC, hzr r hr, hvr r (by simp)] <;> rfl
  · rw [MachineState.getMem_setPC, hzm, hv48]
  · rw [MachineState.getMem_setPC, hzm, hv56]
  · intro a h; rw [MachineState.getMem_setPC, hzm, hvm a h] <;> rfl

theorem hts_rec_ep {image : Image} (hc : HtSubtreeCode image)
    (raw : BitVec 256) (right : Node) (sp : Word) (s0 s12 : MachineState)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hsp0 : s0.getReg .x2 = sp)
    (hpc : s12.pc = SG_PC_ht_subtree + 0x144#64)
    (h2 : s12.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (hpr : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: callerClob) s0 s12)
    (hm0 : s12.getMem ADDR_HOUT = raw.extractLsb' 0 64)
    (hm8 : s12.getMem (ADDR_HOUT + 8#64) = raw.extractLsb' 64 64)
    (hm16 : s12.getMem (ADDR_HOUT + 16#64) = raw.extractLsb' 128 64)
    (hr0 : s12.getReg .x15 = nodeLo0 right) (hr1 : s12.getReg .x16 = nodeLo1 right)
    (hfr0 : s12.getMem (sp + 0xffffffffffffffc0#64) = s0.getReg .x1)
    (hfr8 : s12.getMem (sp + 0xffffffffffffffc0#64 + 8#64) = s0.getReg .x8)
    (hfr16 : s12.getMem (sp + 0xffffffffffffffc0#64 + 16#64) = s0.getReg .x9)
    (hfr24 : s12.getMem (sp + 0xffffffffffffffc0#64 + 24#64) = s0.getReg .x18) :
    ∃ t : MachineState,
      Steps image s12 24 27 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf raw) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf raw) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf raw)) ∧
      RegsPreserved callerClob s0 t ∧
      MemEqOutside [(sp.toNat-16, sp.toNat)] s12 t ∧
      t.getMem (sp + 0xffffffffffffffc0#64 + 48#64) = nodeLo0 right ∧
      t.getMem (sp + 0xffffffffffffffc0#64 + 56#64) = nodeLo1 right := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set sp64 := sp + 0xffffffffffffffc0#64
  have hsp64_n : sp64.toNat = sp.toNat - 64 := hts_sp64_n sp (by omega) hspHi
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hsp64_back : sp64 + 64#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp64_n, show (64#64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hjalH := sg_jal hc.hts 81 0xfb4fe0ef#32 0x1fe7b4#21 rfl rfl s12 hpc
  set s13 := (s12.setReg .x1 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 0x1fe7b4#21)
  have hs13pc : s13.pc = SG_PC_hout_nodem := by dsimp only [s13, MachineState.setPC]; rw [hpc]; decide
  have hs13_ra : s13.getReg .x1 = pcBase + 0x148#64 := by
    dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  obtain ⟨s14, hstH, hs14pc, h10, h11, h12, hs14pr13, hs14m13⟩ :=
    houtNodeM_spec hc.htl.hnm s13 hs13pc raw
      (by dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm0)
      (by dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm8)
      (by dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm16)
  have hs14pc' : s14.pc = pcBase + 0x148#64 := by rw [hs14pc, hs13_ra]; decide
  have hs14_2 : s14.getReg .x2 = sp64 := by
    rw [hs14pr13 .x2 (by decide)]; dsimp only [s13]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h2]
  have hs14m12 : ∀ a, s14.getMem a = s12.getMem a := fun a => by
    rw [hs14m13 a]; dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨u, hKeep, hupc', hu_ra, hureg, hkeep0, hkeep1, hum0⟩ :=
    hts_retain_step hc sp64 s14 hs14pc' hs14_2 (by omega) (by omega)
  have hum : MemEqOutside [(sp.toNat-16, sp.toNat)] s14 u := by
    have he : (sp64.toNat + 48, sp64.toNat + 64) = (sp.toNat-16,sp.toNat) := by
      apply Prod.ext <;> dsimp only <;> omega
    simpa only [he] using hum0
  have hu_mem (off : Nat) (ho : off ≤ 24) :
      u.getMem (sp64 + BitVec.ofNat 64 off) = s12.getMem (sp64 + BitVec.ofNat 64 off) :=
    (hum _ (fun r hr => by simp at hr; subst hr; left; rw [hsp64_off off (by omega)]; omega)).trans (hs14m12 _)
  have hr0' : s14.getReg .x15 = nodeLo0 right :=
    (hs14pr13 .x15 (by decide)).trans ((by
      dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hr0) : s13.getReg .x15 = _)
  have hr1' : s14.getReg .x16 = nodeLo1 right :=
    (hs14pr13 .x16 (by decide)).trans ((by
      dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hr1) : s13.getReg .x16 = _)
  have hu_2 := (hureg .x2 (by simp)).trans hs14_2
  have hstEp := symRun_reloc htsREpSym htsIndepREp (CodeAt.sub hc.hts 83 4 (by decide)) u hupc'
    (by dsimp only [Result.obligs, Oblig.all, htsREpSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hu_2]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 24 (by omega)]; omega) (by rw [hsp64_off 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 16 (by omega)]; omega) (by rw [hsp64_off 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 8 (by omega)]; omega) (by rw [hsp64_off 8 (by omega)]; omega)⟩)
  set s15 := htsREpSym.res.st.toState u (htsREpSym.res.pc.eval u + ((pcBase + 0x14c#64) - 0x1000#64))
  have hs15pc : s15.pc = pcBase + 0x15c#64 := by
    rw [SymState.toState_pc]; dsimp only [htsREpSym.res, E.eval]
    exact bv_reloc_off pcBase 0x14c#64 0x1010#64 0x15c#64 (by decide)
  have hret := Steps.of_ret hc.hts 87 rfl s15 (by rw [hs15pc])
  have hs15prU : RegsPreserved [.x1, .x2, .x8, .x9, .x18] u s15 := regsPreserved_of_sym htsPresREp u _
  have hs15mu : ∀ a, s15.getMem a = u.getMem a := SymState.memEq_of_nil htsMemREp u _
  refine ⟨s15.setPC (s15.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((hjalH.trans hstH).trans hKeep).trans hstEp).trans hret) (by dsimp only [htsREpSym.res]) (by dsimp only [htsREpSym.res]),
    ?_, by rw [MachineState.getReg_setPC, hs15prU .x10 (by simp), hureg .x10 (by simp), h10],
    by rw [MachineState.getReg_setPC, hs15prU .x11 (by simp), hureg .x11 (by simp), h11],
    by rw [MachineState.getReg_setPC, hs15prU .x12 (by simp), hureg .x12 (by simp), h12], ?_,
    fun a ha => by rw [MachineState.getMem_setPC,hs15mu a,hum a ha,hs14m12 a],
    by rw [MachineState.getMem_setPC,hs15mu,hkeep0,hr0'],
    by rw [MachineState.getMem_setPC,hs15mu,hkeep1,hr1']⟩
  · change s15.getReg .x1 &&& ~~~1#64 = s0.getReg .x1 &&& ~~~1#64
    exact congrArg (· &&& ~~~1#64) (by
      rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval]
      exact hu_ra.trans ((hs14m12 _).trans hfr0))
  · intro r hr; rw [MachineState.getReg_setPC]
    by_cases hsaved : r ∈ ([.x2, .x8, .x9, .x18] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsaved
      rcases hsaved with rfl | rfl | rfl | rfl
      · rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu_2, hsp64_back, hsp0]
      · rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu_2, hu_mem 8 (by decide), hfr8]
      · rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu_2, hu_mem 16 (by decide), hfr16]
      · rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu_2, hu_mem 24 (by decide), hfr24]
    · have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
      have h15 : r ∉ [.x1, .x2, .x8, .x9, .x18] := by revert hr hsaved; cases r <;> decide
      have h14 : r ∉ houtNodeC1Clob := by revert hr hsaved; cases r <;> decide
      have h0  : r ∉ (.x2 :: .x8 :: .x9 :: .x18 :: callerClob) := by revert hr hsaved; cases r <;> decide
      rw [hs15prU r h15, hureg r (by simp [hne1]), hs14pr13 r h14]; dsimp only [s13]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hpr r h0]

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec
