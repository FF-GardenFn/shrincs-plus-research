import ShrincsGolfCandidate.M167_2832.Machine.SVLowerSearch
import ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignTail

/-!
# `M167_2832` HT Sign Tree/Leaf Body Shard (`SgHtSignBody.lean`)

Proves `hs_body_l012_spec` (`134..182`, `204..236`) and `hs_body_l3_spec` (`183..236`),
matching the subtree / leaf-skip + auth copy + step-1 chain split phase of `Scheme.signHtLayerM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody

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
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignTail

open ShrincsGolfCandidate.M167_2832.Machine.SVLowerSearch

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks (`134..164`, `183`) -/

private def hsL012Pre  : List (BitVec 32) := (CODE_ht_sign.drop 134).take 6
private def hsL012Mid  : List (BitVec 32) := (CODE_ht_sign.drop 141).take 5
private def hsTopSt    : List (BitVec 32) := (CODE_ht_sign.drop 148).take 7
private def hsTopAuthR : List (BitVec 32) := (CODE_ht_sign.drop 155).take 3
private def hsTopAuthL : List (BitVec 32) := (CODE_ht_sign.drop 159).take 6
private def hsDoL3Arg  : List (BitVec 32) := (CODE_ht_sign.drop 183).take 1

shrincs_block hsL012PreSym  := symRun {} hsL012Pre  0x1000#64 10
shrincs_block hsL012MidSym  := symRun {} hsL012Mid  0x1000#64 8
shrincs_block hsTopStSym    := symRun {} hsTopSt    0x1000#64 12
shrincs_block hsTopAuthRSym := symRun {} hsTopAuthR 0x1000#64 6
shrincs_block hsTopAuthLSym := symRun {} hsTopAuthL 0x1000#64 10
shrincs_block hsDoL3ArgSym  := symRun {} hsDoL3Arg  0x1000#64 4

private theorem hsIndepL012Pre  : allPcIndep hsL012Pre  = true := rfl
private theorem hsIndepL012Mid  : allPcIndep hsL012Mid  = true := rfl
private theorem hsIndepTopSt    : allPcIndep hsTopSt    = true := rfl
private theorem hsIndepTopAuthR : allPcIndep hsTopAuthR = true := rfl
private theorem hsIndepTopAuthL : allPcIndep hsTopAuthL = true := rfl
private theorem hsIndepDoL3Arg  : allPcIndep hsDoL3Arg  = true := rfl

private theorem hsPresL012Pre  : regFilePreserved [.x5, .x8, .x9, .x10, .x11, .x18] hsL012PreSym.res.st.regs = true := rfl
private theorem hsPresL012Mid  : regFilePreserved [.x10, .x11] hsL012MidSym.res.st.regs = true := rfl
private theorem hsPresTopSt    : regFilePreserved [.x5, .x6] hsTopStSym.res.st.regs = true := rfl
private theorem hsPresTopAuthR : regFilePreserved [] hsTopAuthRSym.res.st.regs = true := rfl
private theorem hsPresTopAuthL : regFilePreserved [.x7, .x28, .x29] hsTopAuthLSym.res.st.regs = true := rfl
private theorem hsPresDoL3Arg  : regFilePreserved [.x10] hsDoL3ArgSym.res.st.regs = true := rfl

private theorem hsMemL012Pre : hsL012PreSym.res.st.mem = [] := rfl
private theorem hsMemDoL3Arg : hsDoL3ArgSym.res.st.mem = [] := rfl

/-! ### Shared Body Predicates, Ranges & Bounds -/

def hsCurPair (s : MachineState) (sp192 : Word) (curL curR : Node) : Prop :=
  (s.getMem (sp192 + 104#64) = nodeLo0 curL ∧ s.getMem (sp192 + 112#64) = nodeLo1 curL ∧
   s.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit curL)) ∧
  (s.getMem (sp192 + 128#64) = nodeLo0 curR ∧ s.getMem (sp192 + 136#64) = nodeLo1 curR ∧
   s.getMem (sp192 + 144#64) = BitVec.ofNat 64 (nodeHiBit curR))

def hsLayerMerkleLen (ly : Nat) : Nat :=
  if ly < 3 then htHeight ly - 1 else 7

/-- Memory footprint written by the subtree/leaf-skip + auth-copy + chain-split body
    (strictly disjoint from `ADDR_CTRS`, `ADDR_CARRY_REM`, `ADDR_WOTS_DIGS`, and saved stack `sp192+0..96`). -/
def hsBodyRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060),
   (0x1600, 0x1780),
   (0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
   (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)),
   (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
   (0x5c600, 0x5cac0),
   (sp192.toNat - 768, sp192.toNat),
   (sp192.toNat + 104, sp192.toNat + 152)]

def hsBodyClob : List Reg := .x8 :: .x9 :: .x18 :: callerClob

def lowerExtra (ly : Nat) : Nat :=
  if ly < 3 then 4*(2^htHeight ly-2) + lowerBudget ly else 0

def hsBodyStepBound (ly : Nat) : Nat :=
  (match ly with | 0 | 1 => 22000000 | 2 => 14000000 | _ => 20000) + lowerExtra ly

def hsBodyCycBound (ly : Nat) : Nat :=
  (match ly with | 0 | 1 => 150000000 | 2 => 94000000 | _ => 150000) + lowerExtra ly

/-! ### Pure-`Steps` Helpers for `ly < 3` Subtree Dispatch & Top Auth (`134..164`) -/

private theorem hs_l012_pre_step {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (ly : Nat) (hly : ly < 3) (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x218#64)
    (hro : RodataAt s) (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    ∃ s1, Steps image s 7 7 s1 ∧
      s1.pc = SG_PC_ht_subtree ∧
      s1.getReg .x1 = SG_PC_ht_sign + 0x234#64 ∧
      s1.getReg .x8 = BitVec.ofNat 64 (htHeight ly) ∧
      s1.getReg .x9 = BitVec.ofNat 64 (htHeight ly - 1) ∧
      s1.getReg .x10 = BitVec.ofNat 64 (htHeight ly - 1) ∧
      s1.getReg .x11 = 0#64 ∧
      s1.getReg .x18 = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)) ∧
      RegsPreserved [.x1, .x5, .x8, .x9, .x10, .x11, .x18] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  have hH_dec : BitVec.ofNat 64 (htHeight ly) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htHeight ly - 1) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hhalf_eq : 1#64 <<< ((BitVec.ofNat 64 (htHeight ly - 1)).toNat % 64) = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hmeta0N : (DATA_BASE + BitVec.ofNat 64 (128 * ly)).toNat = RODATA_LO + 128 * ly := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hst := symRun_reloc hsL012PreSym hsIndepL012Pre (CodeAt.sub hc 134 6 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsL012PreSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h27, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hmeta0N]; omega) (by rw [hmeta0N]; omega))
  set s0 := hsL012PreSym.res.st.toState s (hsL012PreSym.res.pc.eval s + ((base + 0x218#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x230#64 := by
    rw [SymState.toState_pc]; dsimp only [hsL012PreSym.res, E.eval]
    exact bv_reloc_off base 0x218#64 0x1018#64 0x230#64 (by decide)
  have hjal := sg_jal hc 140 0xaddff0ef#32 0x1ffadc#21 rfl rfl s0 hs0pc
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x1ffadc#21)
  have hs0pr := regsPreserved_of_sym hsPresL012Pre s (hsL012PreSym.res.pc.eval s + ((base + 0x218#64) - 0x1000#64))
  have hmeta0 := (hro.htMeta ly (by omega)).1
  refine ⟨s1, Steps.of_eq (hst.trans hjal) (by dsimp only [hsL012PreSym.res]) (by dsimp only [hsL012PreSym.res]),
    by dsimp only [s1, MachineState.setPC]; rw [hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval]; rw [h27]; exact hmeta0,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h27, hmeta0]; exact hH_dec,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h27, hmeta0]; exact hH_dec,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [hsL012PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h27, hmeta0, hH_dec]; exact hhalf_eq,
    fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
      have h2 : r ∉ [.x5, .x8, .x9, .x10, .x11, .x18] := fun h => hr (by simp [h])
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs0pr r h2],
    fun a => by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact SymState.memEq_of_nil hsMemL012Pre s _ a⟩

private theorem hs_l012_mid_step {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (lTop : Node) (sp192 : Word)
    (hsp8 : sp192.toNat % 8 = 0) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x234#64)
    (hsp : s.getReg .x2 = sp192)
    (h10 : s.getReg .x10 = nodeLo0 lTop) (h11 : s.getReg .x11 = nodeLo1 lTop)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit lTop)) :
    ∃ s1, Steps image s 6 6 s1 ∧
      s1.pc = SG_PC_ht_subtree ∧
      s1.getReg .x1 = SG_PC_ht_sign + 0x24c#64 ∧
      s1.getReg .x10 = s.getReg .x9 ∧
      s1.getReg .x11 = s.getReg .x18 ∧
      RegsPreserved [.x1, .x10, .x11] s s1 ∧
      MemEqOutside [(sp192.toNat + 104, sp192.toNat + 128)] s s1 ∧
      s1.getMem (sp192 + 104#64) = nodeLo0 lTop ∧
      s1.getMem (sp192 + 112#64) = nodeLo1 lTop ∧
      s1.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit lTop) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  have hoffN : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hst := symRun_reloc hsL012MidSym hsIndepL012Mid (CodeAt.sub hc 141 5 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsL012MidSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp]
        refine ⟨bgsAccessValid8 (by rw [hoffN 120 (by omega)]; omega) (by rw [hoffN 120 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 112 (by omega)]; omega) (by rw [hoffN 112 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 104 (by omega)]; omega) (by rw [hoffN 104 (by omega)]; omega)⟩)
  set s0 := hsL012MidSym.res.st.toState s (hsL012MidSym.res.pc.eval s + ((base + 0x234#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x248#64 := by
    rw [SymState.toState_pc]; dsimp only [hsL012MidSym.res, E.eval]
    exact bv_reloc_off base 0x234#64 0x1014#64 0x248#64 (by decide)
  have hjal := sg_jal hc 146 0xac5ff0ef#32 0x1ffac4#21 rfl rfl s0 hs0pc
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x1ffac4#21)
  have hs0pr := regsPreserved_of_sym hsPresL012Mid s (hsL012MidSym.res.pc.eval s + ((base + 0x234#64) - 0x1000#64))
  have hne := sg_bv_add_ne sp192
  have hs0m : MemEqOutside [(sp192.toNat + 104, sp192.toNat + 128)] s s0 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsL012MidSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hsp]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hoffN 120 (by omega)] at h | rw [hoffN 112 (by omega)] at h | rw [hoffN 104 (by omega)] at h)
        omega))
  refine ⟨s1, Steps.of_eq (hst.trans hjal) (by dsimp only [hsL012MidSym.res]) (by dsimp only [hsL012MidSym.res]),
    by dsimp only [s1, MachineState.setPC]; rw [hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
      have h2 : r ∉ [.x10, .x11] := fun h => hr (by simp [h])
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs0pr r h2],
    fun a ha => by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs0m a ha,
    ?_, ?_, ?_⟩
  · dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
    dsimp only [hsL012MidSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne 104#64 120#64 (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne 104#64 112#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp])]; exact h10
  · dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
    dsimp only [hsL012MidSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne 112#64 120#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp])]; exact h11
  · dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
    dsimp only [hsL012MidSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp])]; exact h12

private theorem hs_top_auth_store {image : Image} (hc : CodeAt image SG_PC_ht_sign CODE_ht_sign)
    (ly lf : Nat) (lTop rTop : Node) (sp192 : Word)
    (hly : ly < 3) (hlf : lf < 2 ^ htHeight ly)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x250#64)
    (hst128 : s.getMem (sp192+128#64) = nodeLo0 rTop)
    (hsp : s.getReg .x2 = sp192)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (htHeight ly - 1))
    (h10 : s.getReg .x10 = nodeLo0 rTop) (h11 : s.getReg .x11 = nodeLo1 rTop)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit rTop))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (hlTop : s.getMem (sp192 + 104#64) = nodeLo0 lTop ∧ s.getMem (sp192 + 112#64) = nodeLo1 lTop ∧
             s.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit lTop)) :
    let h1 := htHeight ly - 1
    let half := 2 ^ h1
    ∃ st t, Steps image s st st t ∧ st ≤ 14 ∧
      t.pc = SG_PC_ht_sign + 0x294#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x5c600 + 32 * h1, 0x5c600 + 32 * h1 + 24), (sp192.toNat + 128, sp192.toNat + 152)] s t ∧
      NodeAt t (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1)) (if lf < half then rTop else lTop) ∧
      hsCurPair t sp192 lTop rTop := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set h1 := htHeight ly - 1
  set half := 2 ^ h1
  have hh1Lt : h1 < 10 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hhalfLt : half < 1024 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hlfLt : lf < 1024 := lt_of_lt_of_le hlf (by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide)
  have hoffN : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hst1 := symRun_reloc hsTopStSym hsIndepTopSt (CodeAt.sub hc 148 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsTopStSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp]
        refine ⟨bgsAccessValid8 (by rw [hoffN 144 (by omega)]; omega) (by rw [hoffN 144 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 136 (by omega)]; omega) (by rw [hoffN 136 (by omega)]; omega)⟩)
  set s1 := hsTopStSym.res.st.toState s (hsTopStSym.res.pc.eval s + ((base + 0x250#64) - 0x1000#64))
  have hs1pr : RegsPreserved [.x5, .x6] s s1 := regsPreserved_of_sym hsPresTopSt s _
  have hs1m : MemEqOutside [(sp192.toNat + 128, sp192.toNat + 152)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsTopStSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hsp]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hoffN 144 (by omega)] at h | rw [hoffN 136 (by omega)] at h | rw [hoffN 128 (by omega)] at h)
        omega))
  have hs1_5 : s1.getReg .x5 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1) := by
    rw [SymState.toState_getReg]; dsimp only [hsTopStSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sg_sh_5, h9, BitVec.add_comm]; exact hts_auth_addr h1 hh1Lt
  have hneSp := sg_bv_add_ne sp192
  have hs1_cur : hsCurPair s1 sp192 lTop rTop := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact (hs1m _ (fun r hr => by simp at hr; subst hr; left; rw [hoffN 104 (by omega)]; omega)).trans hlTop.1
    · exact (hs1m _ (fun r hr => by simp at hr; subst hr; left; rw [hoffN 112 (by omega)]; omega)).trans hlTop.2.1
    · exact (hs1m _ (fun r hr => by simp at hr; subst hr; left; rw [hoffN 120 (by omega)]; omega)).trans hlTop.2.2
    · rw [SymState.toState_getMem]; dsimp only [hsTopStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hneSp 128#64 144#64 (by decide)),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hneSp 128#64 136#64 (by decide))]; exact hst128
    · rw [SymState.toState_getMem]; dsimp only [hsTopStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hneSp 136#64 144#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp])]; exact h11
    · rw [SymState.toState_getMem]; dsimp only [hsTopStSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp])]; exact h12
  have hneA := sg_bv_add_ne (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1))
  have hauthN := fun off ho => hts_auth_toNat h1 off hh1Lt ho
  have hauthN0 : (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h1)).toNat = 0x5c600 + 32 * h1 := by
    have h := hauthN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  dsimp only
  by_cases hlt : lf < half
  · rw [if_pos hlt]
    have hs1pc : s1.pc = base + 0x26c#64 := by
      rw [SymState.toState_pc]; dsimp only [hsTopStSym.res]
      rw [sgEval_ite_false (by
        dsimp only [CmpOp.eval, E.eval]; rw [h22, h18]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : lf < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : half < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x250#64 0x101c#64 0x26c#64 (by decide)
    have hstR := symRun_reloc hsTopAuthRSym hsIndepTopAuthR (CodeAt.sub hc 155 3 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, hsTopAuthRSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs1_5, BitVec.add_zero]
          refine ⟨bgsAccessValid8 (by rw [hauthN 16 (by omega)]; omega) (by rw [hauthN 16 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hauthN 8 (by omega)]; omega) (by rw [hauthN 8 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hauthN0]; omega) (by rw [hauthN0]; omega)⟩)
    set s2 := hsTopAuthRSym.res.st.toState s1 (hsTopAuthRSym.res.pc.eval s1 + ((base + 0x26c#64) - 0x1000#64))
    have hs2pc : s2.pc = base + 0x278#64 := by
      rw [SymState.toState_pc]; dsimp only [hsTopAuthRSym.res, E.eval]
      exact bv_reloc_off base 0x26c#64 0x100c#64 0x278#64 (by decide)
    have hj := hts_j hc 158 0x01c0006f#32 0x1c#21 rfl rfl s2 hs2pc
    set t := s2.setPC (s2.pc + signExtend21 0x1c#21)
    have hs2m : MemEqOutside [(0x5c600 + 32 * h1, 0x5c600 + 32 * h1 + 24)] s1 s2 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsTopAuthRSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        dsimp only [Addr.eval, E.eval]; rw [hs1_5]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> (
          dsimp only at h
          (first | rw [hauthN 16 (by omega)] at h | rw [hauthN 8 (by omega)] at h | (rw [BitVec.add_zero, hauthN0] at h))
          omega))
    have htm1 : MemEqOutside [(0x5c600 + 32 * h1, 0x5c600 + 32 * h1 + 24)] s1 t :=
      fun a ha => (MachineState.getMem_setPC ..).trans (hs2m a ha)
    refine ⟨_, t, (hst1.trans hstR).trans hj, by dsimp only [hsTopStSym.res, hsTopAuthRSym.res]; omega,
      by dsimp only [t, MachineState.setPC]; rw [hs2pc]; decide,
      fun r hr => by
        dsimp only [t]; rw [MachineState.getReg_setPC, regsPreserved_of_sym hsPresTopAuthR s1 _ r (by simp)]
        exact hs1pr r (by revert hr; cases r <;> decide),
      (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)).trans
        (htm1.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)),
      ⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp only [t]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [hsTopAuthRSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_5]; have h := hneA 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_5]; have h := hneA 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_5, BitVec.add_zero])]
      exact (hs1pr .x10 (by simp)).trans h10
    · dsimp only [t]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [hsTopAuthRSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_5]; exact hneA 8#64 16#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_5])]
      exact (hs1pr .x11 (by simp)).trans h11
    · dsimp only [t]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [hsTopAuthRSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_5])]
      exact (hs1pr .x12 (by simp)).trans h12
    · have hcp : ∀ off : Nat, 104 ≤ off → off ≤ 144 → t.getMem (sp192 + BitVec.ofNat 64 off) = s1.getMem (sp192 + BitVec.ofNat 64 off) :=
        fun off h1' h2' => htm1 _ (fun r hr => by simp at hr; subst hr; right; rw [hoffN off (by omega)]; omega)
      exact ⟨⟨(hcp 104 (by omega) (by omega)).trans hs1_cur.1.1, (hcp 112 (by omega) (by omega)).trans hs1_cur.1.2.1, (hcp 120 (by omega) (by omega)).trans hs1_cur.1.2.2⟩,
             ⟨(hcp 128 (by omega) (by omega)).trans hs1_cur.2.1, (hcp 136 (by omega) (by omega)).trans hs1_cur.2.2.1, (hcp 144 (by omega) (by omega)).trans hs1_cur.2.2.2⟩⟩
  · rw [if_neg hlt]
    have hs1pc : s1.pc = base + 0x27c#64 := by
      rw [SymState.toState_pc]; dsimp only [hsTopStSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval]; rw [h22, h18]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : lf < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : half < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x250#64 0x102c#64 0x27c#64 (by decide)
    have hs1_2 : s1.getReg .x2 = sp192 := (hs1pr .x2 (by simp)).trans hsp
    have hstL := symRun_reloc hsTopAuthLSym hsIndepTopAuthL (CodeAt.sub hc 159 6 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, hsTopAuthLSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs1_2, hs1_5, BitVec.add_zero]
          refine ⟨bgsAccessValid8 (by rw [hauthN 16 (by omega)]; omega) (by rw [hauthN 16 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hauthN 8 (by omega)]; omega) (by rw [hauthN 8 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hauthN0]; omega) (by rw [hauthN0]; omega),
                  bgsAccessValid8 (by rw [hoffN 120 (by omega)]; omega) (by rw [hoffN 120 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hoffN 112 (by omega)]; omega) (by rw [hoffN 112 (by omega)]; omega),
                  bgsAccessValid8 (by rw [hoffN 104 (by omega)]; omega) (by rw [hoffN 104 (by omega)]; omega)⟩)
    set t := hsTopAuthLSym.res.st.toState s1 (hsTopAuthLSym.res.pc.eval s1 + ((base + 0x27c#64) - 0x1000#64))
    have htpc : t.pc = base + 0x294#64 := by
      rw [SymState.toState_pc]; dsimp only [hsTopAuthLSym.res, E.eval]
      exact bv_reloc_off base 0x27c#64 0x1018#64 0x294#64 (by decide)
    have htm1 : MemEqOutside [(0x5c600 + 32 * h1, 0x5c600 + 32 * h1 + 24)] s1 t := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsTopAuthLSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        dsimp only [Addr.eval, E.eval]; rw [hs1_5]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> (
          dsimp only at h
          (first | rw [hauthN 16 (by omega)] at h | rw [hauthN 8 (by omega)] at h | (rw [BitVec.add_zero, hauthN0] at h))
          omega))
    refine ⟨_, t, hst1.trans hstL, by dsimp only [hsTopStSym.res, hsTopAuthLSym.res]; omega, htpc,
      (hs1pr.sgWeaken (by decide)).sgComp ((regsPreserved_of_sym hsPresTopAuthL s1 _).sgWeaken (by decide)),
      (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)).trans
        (htm1.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)),
      ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsTopAuthLSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_5]; have h := hneA 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_5]; have h := hneA 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_5, BitVec.add_zero])]
      dsimp only [E.eval, Addr.eval]; rw [hs1_2]; exact hs1_cur.1.1
    · rw [SymState.toState_getMem]; dsimp only [hsTopAuthLSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_5]; exact hneA 8#64 16#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_5])]
      dsimp only [E.eval, Addr.eval]; rw [hs1_2]; exact hs1_cur.1.2.1
    · rw [SymState.toState_getMem]; dsimp only [hsTopAuthLSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_5])]
      dsimp only [E.eval, Addr.eval]; rw [hs1_2]; exact hs1_cur.1.2.2
    · have hcp : ∀ off : Nat, 104 ≤ off → off ≤ 144 → t.getMem (sp192 + BitVec.ofNat 64 off) = s1.getMem (sp192 + BitVec.ofNat 64 off) :=
        fun off h1' h2' => htm1 _ (fun r hr => by simp at hr; subst hr; right; rw [hoffN off (by omega)]; omega)
      exact ⟨⟨(hcp 104 (by omega) (by omega)).trans hs1_cur.1.1, (hcp 112 (by omega) (by omega)).trans hs1_cur.1.2.1, (hcp 120 (by omega) (by omega)).trans hs1_cur.1.2.2⟩,
             ⟨(hcp 128 (by omega) (by omega)).trans hs1_cur.2.1, (hcp 136 (by omega) (by omega)).trans hs1_cur.2.2.1, (hcp 144 (by omega) (by omega)).trans hs1_cur.2.2.2⟩⟩

/-! ### Body Specification for Layers `0..2` (`134..182`, `204..236`) -/

private theorem hs_hts_sub (ly h1 : Nat) (sp192 : Word) (hh1 : h1 ≤ 9) :
    ∀ b, ∀ r ∈ htsRange sp192 h1 b, ∃ r' ∈ hsBodyRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  have hm0 : (0x1000, 0x1060) ∈ hsBodyRange ly sp192 := List.mem_cons_self ..
  have hm1 : (0x1600, 0x1780) ∈ hsBodyRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hm5 : (0x5c600, 0x5cac0) ∈ hsBodyRange ly sp192 :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have hm6 : (sp192.toNat - 768, sp192.toNat) ∈ hsBodyRange ly sp192 :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  intro b r hr
  cases b <;> simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · exact ⟨_, hm0, le_rfl, le_rfl⟩
    · exact ⟨_, hm1, le_rfl, le_rfl⟩
    · exact ⟨_, hm6, by omega, le_rfl⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hm0, le_rfl, le_rfl⟩
    · exact ⟨_, hm1, le_rfl, le_rfl⟩
    · exact ⟨_, hm5, le_rfl, by omega⟩
    · exact ⟨_, hm5, by decide, le_rfl⟩
    · exact ⟨_, hm6, by omega, le_rfl⟩

abbrev BodyOut := Node × List Node × List Node × Node × Node

def freezeBody (ly lf half : Nat) (ds : WotsDigits) (l r : HtSubOut) :
    PadResult (PadSpine ly) → PadResult BodyOut
  | .exhausted => .exhausted
  | .found w =>
    let y := selectedRight r.1 w
    let a := selectedAuth lf (if lf<half then l.2.1 else r.2.1) w ++ [if lf<half then y else l.1]
    let ch := (if lf<half then l.2.2 else r.2.2).getD []
    let (s1,cs) := splitStep1Chain ly ds ch
    .found (s1,cs,a.drop 1,l.1,y)

/-- This is the scheme-facing version of the second physical call. -/
def rightHalfM (seed : BitVec 128) (ly tree lf : Nat) (ds : WotsDigits) (a : Node) :
    OracleComp HashSpec (HtSubOut × RightRows) :=
  let h := htHeight ly-1
  if ly < 2 then
    (fun v => (v.1,captureRows v.2)) <$> htSubtreeCapM seed ly tree lf ds (lf ^^^ 1) a h (2^h)
  else
    (fun v => (v,emptyRows)) <$> htSubtreeM seed ly tree lf ds (lf ^^^ 1) a h (2^h)

def lowerBodyM (seed : BitVec 128) (ly tree lf : Nat) (ds : WotsDigits) (auth0 : Node) :
    OracleComp HashSpec (PadResult BodyOut) := do
  let h := htHeight ly-1
  let half := 2^h
  let l ← htSubtreeM seed ly tree lf ds (lf ^^^ 1) auth0 h 0
  let (r,rs) ← rightHalfM seed ly tree lf ds auth0
  let out ← selectM ly tree l.1 r.1 rs
  pure (freezeBody ly lf half ds l r out)

private theorem lowerBodyM_eq_walk (caps : CaptureEquation) (seed : BitVec 128)
    (ly tree lf : Nat) (ds : WotsDigits) (a : Node) (hl : ly < 3) :
    lowerBodyM seed ly tree lf ds a = (do
      let h := htHeight ly-1
      let half := 2^h
      let l ← htSubtreeM seed ly tree lf ds (lf ^^^ 1) a h 0
      let (r,rs) ← rightWalkM seed ly tree lf ds (lf ^^^ 1) a h half
      let out ← selectM ly tree l.1 r.1 rs
      pure (freezeBody ly lf half ds l r out)) := by
  unfold lowerBodyM
  apply congrArg (Bind.bind _); funext l
  by_cases on : ly < 2
  · have hh : htHeight ly-1=9 := by interval_cases ly <;> decide
    rw [rightHalfM,if_pos on,hh,caps seed ly tree lf ds (lf ^^^ 1) a on]
  · have eq2 : ly=2 := by omega
    have off : padEnabled ly=false := by rw [eq2]; decide
    rw [rightHalfM,if_neg on]
    conv_lhs => rw [← rightWalkM_project seed ly tree lf ds (lf ^^^ 1) a (htHeight ly-1) _]
    simp only [bind_map_left, Function.comp_apply]
    apply congrArg (Bind.bind _); funext v; rcases v with ⟨r,rs⟩
    simp only [selectM,off,Bool.false_eq_true,if_false,pure_bind,freezeBody,selectedRight,
      selectedAuth,if_pos rfl,true_or,if_true]

def BodyResultAt (ly : Nat) (p : Word) (t : MachineState) : PadResult BodyOut → Prop
  | .exhausted => t.pc = 0x30c8#64 ∧ t.getReg .x10 = 0xfffffffffffffffe#64
  | .found res =>
    t.pc = SG_PC_ht_sign + 0x3b4#64 ∧
    NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) res.1 ∧
    NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) res.2.1 ∧
    NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) res.2.2.1 ∧
    hsCurPair t p res.2.2.2.1 res.2.2.2.2

private theorem lower_sub (ly : Nat) (p : Word) :
    ∀ q ∈ lowerRange p, ∃ z ∈ hsBodyRange ly p, z.1 ≤ q.1 ∧ q.2 ≤ z.2 := by
  intro q h
  simp only [lowerRange,scratch,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,List.mem_cons_self ..,le_rfl,le_rfl⟩
  all_goals first
    | exact ⟨(p.toNat-768,p.toNat),by simp [hsBodyRange],by omega,by omega⟩
    | exact ⟨(0x5c600,0x5cac0),by simp [hsBodyRange],by decide,by decide⟩
    | exact ⟨(p.toNat+104,p.toNat+152),by simp [hsBodyRange],by omega,by omega⟩

theorem hs_body_l012_spec {image : Image} (hc : HtSignCode image) (eqs : PadEquations) (caps : CaptureEquation)
    (skSeed : BitVec 128) (ly tree lf : Nat) (wdigs : WotsDigits) (auth0 : Node) (sp192 : Word)
    (hly : ly < 3) (hlf : lf < htN ly)
    (hdigB : ∀ c < htL ly, wotsNat wdigs c ≤ htW ly - 1)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x218#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hdigs : WotsDigsInMem s wdigs (htL ly))
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hauth0 : NodeAt s ADDR_AUTH0 auth0)
    (hsp : s.getReg .x2 = sp192) (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1)) (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN ly))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly)) (h26 : s.getReg .x26 = BitVec.ofNat 64 (htW ly - 1))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    SimRun image s (lowerBodyM skSeed ly tree lf wdigs auth0) (hsBodyStepBound ly)
      (fun t res c => RegsPreserved hsBodyClob s t ∧ MemEqOutside (hsBodyRange ly sp192) s t ∧
        BodyResultAt ly sp192 t res ∧ c.steps ≤ hsBodyStepBound ly ∧ c.cycles ≤ hsBodyCycBound ly) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set h := htHeight ly
  set h1 := h - 1
  set half := 2 ^ h1
  set sib := lf ^^^ 1
  have hh1 : h1 ≤ 9 ∧ h1 + 1 = h ∧ half + half = 2 ^ h ∧ 2 ^ h ≤ 1024 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hN_le : htN ly ≤ 2 ^ h := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hlfPow : lf < 2 ^ h := lt_of_lt_of_le hlf hN_le
  have hsib_ne : sib ≠ lf := by
    intro heq
    have hbit := congrArg (fun x => x.testBit 0) heq
    simp [sib, Nat.testBit_xor] at hbit; omega
  have hsib_lt : sib < 1024 := by
    have : lf < 2 ^ 10 := by omega
    exact Nat.xor_lt_two_pow this (by decide : 1 < 2 ^ 10)
  have hsubC : HtSubtreeCode image := ⟨hc.htl, hc.hts, hc.retain⟩
  have hspOff : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hw_hts := hs_hts_sub ly h1 sp192 hh1.1
  have hhts_bnd : 2 * htsStepBound (htW ly - 1) h1 + 500 + lowerBudget ly ≤ hsBodyStepBound ly ∧
      2 * htsCycBound (htW ly - 1) h1 + 500 + lowerBudget ly ≤ hsBodyCycBound ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  obtain ⟨s1, hstPre, hs1pc, hs1_ra, hs1_8, hs1_9, hs1_10, hs1_11, hs1_18, hs1pr, hs1m⟩ :=
    hs_l012_pre_step hc.hs ly hly s hpc hro h27
  have hsubL := htSubtree_positive_spec hsubC skSeed ly tree lf wdigs sib auth0 hly hlf hsib_ne hsib_lt hdigB
    h1 hh1.1 0 sp192 s1 (by omega) hsp8 (by omega) (by omega) hs1pc
    ((hs1pr .x2 (by simp)).trans hsp) hs1_10 hs1_11
    ((hs1pr .x20 (by simp)).trans h20) ((hs1pr .x21 (by simp)).trans h21)
    ((hs1pr .x22 (by simp)).trans h22) ((hs1pr .x23 (by simp)).trans h23)
    ((hs1pr .x24 (by simp)).trans h24) ((hs1pr .x25 (by simp)).trans h25)
    ((hs1pr .x26 (by simp)).trans h26)
    ⟨(hs1m _).trans hsk.1, (hs1m _).trans hsk.2⟩
    (fun c hc' => (hs1m _).trans (hdigs c hc'))
    ⟨(hs1m _).trans hauth0.1, (hs1m _).trans hauth0.2.1, (hs1m _).trans hauth0.2.2⟩
  have hrunL := SimRun.steps_then hstPre hsubL
  have hbindL := hrunL.bind
    (ideal₂ := fun lRes => do
      let (r,rs) ← rightWalkM skSeed ly tree lf wdigs sib auth0 h1 half
      let out ← selectM ly tree lRes.1 r.1 rs
      pure (freezeBody ly lf half wdigs lRes r out))
    (m₂ := htsStepBound (htW ly - 1) h1 + 450 + lowerBudget ly)
    (P₂ := fun _ _ _ t res c => RegsPreserved hsBodyClob s t ∧
      MemEqOutside (hsBodyRange ly sp192) s t ∧ BodyResultAt ly sp192 t res ∧
      c.steps ≤ htsStepBound (htW ly - 1) h1 + 450 + lowerBudget ly ∧
      c.cycles ≤ htsCycBound (htW ly - 1) h1 + 450 + lowerBudget ly)
    (fun s2 lRes _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hs2_10, hs2_11, hs2_12, hs2In, hs2Out, hs2pr1, hs2m1, lPos, _, _⟩, _, rfl⟩ := hP2
      have hs2pc' : s2.pc = base + 0x234#64 := by rw [hs2pc, hs1_ra]; decide
      have hs2m_s : MemEqOutside (htsRange sp192 h1 (decide (0 ≤ lf ∧ lf < 0 + half))) s s2 :=
        fun a ha => (hs2m1 a ha).trans (hs1m a)
      obtain ⟨hs2sk, hs2digs, hs2a0⟩ := hts_preserve_inputs hs2m_s (by omega) hly hsk hdigs hauth0
      have hs2_2 : s2.getReg .x2 = sp192 := (hs2pr1 .x2 (by decide)).trans ((hs1pr .x2 (by simp)).trans hsp)
      obtain ⟨s3, hstMid, hs3pc, hs3_ra, hs3_10, hs3_11, hs3pr2, hs3m2, hs3l0, hs3l1, hs3l2⟩ :=
        hs_l012_mid_step hc.hs lRes.1 sp192 hsp8 hspHi s2 hs2pc' hs2_2 hs2_10 hs2_11 hs2_12
      have hs3_r : ∀ r, r ∉ hsBodyClob → s3.getReg r = s.getReg r := fun r hr => by
        have h1' : r ∉ [.x1, .x10, .x11] := by revert hr; cases r <;> decide
        have h2' : r ∉ callerClob := by revert hr; cases r <;> decide
        have h3' : r ∉ [.x1, .x5, .x8, .x9, .x10, .x11, .x18] := by revert hr; cases r <;> decide
        rw [hs3pr2 r h1', hs2pr1 r h2', hs1pr r h3']
      have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 h := (hs3pr2 .x8 (by simp)).trans ((hs2pr1 .x8 (by decide)).trans hs1_8)
      have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 h1 := (hs3pr2 .x9 (by simp)).trans ((hs2pr1 .x9 (by decide)).trans hs1_9)
      have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 half := (hs3pr2 .x18 (by simp)).trans ((hs2pr1 .x18 (by decide)).trans hs1_18)
      have hsubR := htSubtree_right_spec hsubC skSeed ly tree lf wdigs sib auth0 hly hlf hsib_ne hsib_lt hdigB
        h1 hh1.1 half sp192 s3 (by omega) hsp8 (by omega) (by omega) hs3pc
        ((hs3_r .x2 (by decide)).trans hsp)
        (hs3_10.trans ((hs2pr1 .x9 (by decide)).trans hs1_9))
        (hs3_11.trans ((hs2pr1 .x18 (by decide)).trans hs1_18))
        ((hs3_r .x20 (by decide)).trans h20) ((hs3_r .x21 (by decide)).trans h21)
        ((hs3_r .x22 (by decide)).trans h22) ((hs3_r .x23 (by decide)).trans h23)
        ((hs3_r .x24 (by decide)).trans h24) ((hs3_r .x25 (by decide)).trans h25)
        ((hs3_r .x26 (by decide)).trans h26)
        (hs2sk.of_memEqOutside hs3m2 (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega))
        (hs2digs.of_memEqOutside hs3m2 (fun c hc' r hr => by simp at hr; subst hr; left; have hc22 : c < 22 := lt_of_lt_of_le hc' (htL_le_22 ly); rw [hts_wotsDigs_toNat c hc22]; omega))
        (hs2a0.of_memEqOutside hs3m2 (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega))
      have hrunR := SimRun.steps_then hstMid hsubR
      have hbindR := hrunR.bind
        (ideal₂ := fun rr => do
          let out ← selectM ly tree lRes.1 rr.1.1 rr.2
          pure (freezeBody ly lf half wdigs lRes rr.1 out))
        (m₂ := 440 + lowerBudget ly)
        (P₂ := fun _ _ _ t res c => RegsPreserved hsBodyClob s t ∧
          MemEqOutside (hsBodyRange ly sp192) s t ∧ BodyResultAt ly sp192 t res ∧
          c.steps ≤ 440 + lowerBudget ly ∧ c.cycles ≤ 440 + lowerBudget ly)
        (fun s4 rr _ hP4 _ => by
          rcases rr with ⟨rRes,rows⟩
          obtain ⟨c4', ⟨hs4pc, hs4_10, hs4_11, hs4_12, hs4In, hs4Out, hs4pr3, hs4m3,
            rPos, recRows, _, _⟩, _, rfl⟩ := hP4
          have hs4pc' : s4.pc = base + 0x24c#64 := by rw [hs4pc, hs3_ra]; decide
          have hs4m_s : MemEqOutside (hsBodyRange ly sp192) s s4 :=
            (hs2m_s.sgWeaken (hw_hts _)).trans
            ((hs3m2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(sp192.toNat + 104, sp192.toNat + 152), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, by omega⟩)).trans
              (hs4m3.sgWeaken (hw_hts _)))
          have hs4_r : ∀ r, r ∉ hsBodyClob → s4.getReg r = s.getReg r := fun r hr => by
            have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
            rw [hs4pr3 r hcc, hs3_r r hr]
          have hs4_lTop : s4.getMem (sp192 + 104#64) = nodeLo0 lRes.1 ∧
              s4.getMem (sp192 + 112#64) = nodeLo1 lRes.1 ∧
              s4.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit lRes.1) := by
            have hcp : ∀ off : Nat, 104 ≤ off → off ≤ 120 → s4.getMem (sp192 + BitVec.ofNat 64 off) = s3.getMem (sp192 + BitVec.ofNat 64 off) :=
              fun off h1' h2' => hs4m3 _ (fun r hr => by
                rw [hspOff off (by omega)]
                cases hdec : decide (half ≤ lf ∧ lf < half + half) <;>
                  (rw [hdec] at hr; simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr)
                · rcases hr with rfl | rfl | rfl <;> omega
                · rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            exact ⟨(hcp 104 (by omega) (by omega)).trans hs3l0,
                   (hcp 112 (by omega) (by omega)).trans hs3l1,
                   (hcp 120 (by omega) (by omega)).trans hs3l2⟩
          set layerChs := (if lf < half then lRes.2.2 else rRes.2.2).getD []
          have hs4_auth_ch : NodeArrayAt s4 ADDR_SG_AUTH h1 (if lf < half then lRes.2.1 else rRes.2.1) ∧
              layerChs.length = htL ly ∧ SgChainsInMem s4 layerChs := by
            by_cases hlt : lf < half
            · rw [if_pos hlt]
              obtain ⟨hA2, chs, hchEq, hchsLen, hC2⟩ := hs2In ⟨Nat.zero_le lf, by omega⟩
              have hnotR : ¬ (half ≤ lf ∧ lf < half + half) := by omega
              have hs4m2 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (sp192.toNat - (64 * h1 + 144), sp192.toNat), (sp192.toNat + 104, sp192.toNat + 128)] s2 s4 := by
                have hdecF : decide (half ≤ lf ∧ lf < half + half) = false := decide_eq_false hnotR
                rw [hdecF] at hs4m3
                exact (hs3m2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, by simp, le_rfl, le_rfl⟩)).trans
                  (hs4m3.sgWeaken (fun r hr => by
                    simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩))
              refine ⟨hA2.of_memEqOutside hs4m2 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl <;> (simp only [ADDR_SG_AUTH, BitVec.toNat_ofNat]; omega)), ?_, ?_⟩
              · simp [layerChs, hlt, hchEq, hchsLen]
              · simp only [layerChs, hlt, ↓reduceIte, hchEq, Option.getD_some]
                intro j hj
                have hj22 : j < 22 := lt_of_lt_of_le (by omega : j < htL ly) (htL_le_22 ly)
                exact (hC2 j hj).of_memEqOutside hs4m2
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
            · rw [if_neg hlt]
              obtain ⟨hA4, chs, hchEq, hchsLen, hC4⟩ := hs4In ⟨by omega, by omega⟩
              refine ⟨hA4, by simp [layerChs, hlt, hchEq, hchsLen], ?_⟩
              simp only [layerChs, hlt, ↓reduceIte, hchEq, Option.getD_some]; exact hC4
          let xs := if lf<half then lRes.2.1 else rRes.2.1
          have hop := hts_j hc.hs 147 0x64c0006f#32 0x64c#21 rfl rfl s4 hs4pc'
          let sh := s4.setPC (s4.pc + signExtend21 0x64c#21)
          have pch : sh.pc=0x359c#64 := by change s4.pc+_=_; rw [hs4pc']; decide
          have sel := lower_search_spec eqs hc.lower hc.htl ly tree lf lRes.1 rRes.1 rows sp192
            ⟨hsp8,by omega,by omega⟩ hly hlf sh pch ((hs4_r _ (by decide)).trans hsp)
            ((hs4_r _ (by decide)).trans h20) ((hs4_r _ (by decide)).trans h21)
            ((hs4_r _ (by decide)).trans h22) ((hs4pr3 _ (by decide)).trans hs3_18)
            hs4_10 hs4_11 hs4_12 hs4_lTop.1 xs hs4_auth_ch.1
            (by dsimp only [xs]; split <;> first | exact lPos.2 | exact rPos.2)
            (by intro enabled
                have e : h1=9 := by interval_cases ly <;> decide
                rw [e] at recRows
                exact ⟨recRows.spine,fun k a b => (recRows k a (by omega)).2.2⟩)
          have fromHook := SimRun.steps_then hop sel
          have chosen := fromHook.bind
            (ideal₂ := fun out => pure (freezeBody ly lf half wdigs lRes rRes out))
            (m₂ := 430)
            (P₂ := fun _ _ _ t res c => RegsPreserved hsBodyClob s t ∧
              MemEqOutside (hsBodyRange ly sp192) s t ∧ BodyResultAt ly sp192 t res ∧ c.steps ≤ 430 ∧ c.cycles ≤ 430)
            (fun sm out _ hsel _ => by
              obtain ⟨c',⟨smpr,hsm,selOut,_,_,_,_,_⟩,_,rfl⟩ := hsel
              have hsm_s := hs4m_s.trans (show MemEqOutside (hsBodyRange ly sp192) s4 sm from
                fun a ha => (hsm.sgWeaken (lower_sub ly sp192)) a ha)
              have sm_r : RegsPreserved hsBodyClob s sm := fun r hr =>
                (smpr r (by revert hr; cases r <;> decide)).trans (hs4_r r hr)
              cases out with
              | exhausted =>
                apply (SimRun.of_steps_val (.exhausted : PadResult BodyOut) (Steps.refl sm)).conseq (by omega)
                rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
                exact ⟨sm_r,hsm_s,⟨selOut.1,selOut.2.1⟩,by decide,by decide⟩
              | found w =>
                obtain ⟨smpc,sm0,sm1,sm2,stored,smAuth,_⟩ := selOut
                let y := selectedRight rRes.1 w
                have sm8 := (smpr .x8 (by decide)).trans ((hs4pr3 _ (by decide)).trans hs3_8)
                have sm9 := (smpr .x9 (by decide)).trans ((hs4pr3 _ (by decide)).trans hs3_9)
                have sm18 := (smpr .x18 (by decide)).trans ((hs4pr3 _ (by decide)).trans hs3_18)
                have hlmem (off : Nat) (a : 104 ≤ off) (b : off ≤ 120) :
                    sm.getMem (sp192 + w64 off) = s4.getMem (sp192 + w64 off) := by
                  apply hsm; intro R hr; rw [hspOff off (by omega)]
                  simp only [lowerRange,scratch,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
                  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
                obtain ⟨stT,s5,hstT,hstTLe,hs5pc,hs5pr4,hs5m4,hs5Top,hs5Cur⟩ :=
                  hs_top_auth_store hc.hs ly lf lRes.1 y sp192 hly hlfPow hsp8 (by omega) hspHi sm smpc stored
                    ((sm_r _ (by decide)).trans hsp) sm9 sm0 sm1 sm2 sm18 ((sm_r _ (by decide)).trans h22)
                    ⟨(hlmem 104 (by decide) (by decide)).trans hs4_lTop.1,
                     (hlmem 112 (by decide) (by decide)).trans hs4_lTop.2.1,
                     (hlmem 120 (by decide) (by decide)).trans hs4_lTop.2.2⟩
                let layerAuth := selectedAuth lf xs w ++ [if lf<half then y else lRes.1]
                have smChains : SgChainsInMem sm layerChs := by
                  intro j hj; have hj22 : j < 22 := lt_of_lt_of_le hj (by rw [hs4_auth_ch.2.1]; exact htL_le_22 ly)
                  apply (hs4_auth_ch.2.2 j hj).of_memEqOutside hsm
                  all_goals intro R hr
                            simp only [lowerRange,scratch,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
                            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                              simp only [BitVec.toNat_add,BitVec.toNat_ofNat,ADDR_SG_CHAINS] <;> omega
                have hs5_auth : NodeArrayAt s5 ADDR_SG_AUTH h layerAuth := by
                  rw [← hh1.2.1]
                  exact nodeArrayAt_append
                    (smAuth.of_memEqOutside hs5m4 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl <;> (right; simp [ADDR_SG_AUTH]; omega)))
                    (nodeArrayAt_singleton hs5Top)
                have hchHi : htChainNarrOff ly + htL ly - 1 ≤ 134 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
                have hmkHi : htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 171 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
                have hs5_ro : RodataAt s5 :=
                  hro.of_memEqOutside (hsm_s.trans (hs5m4.sgWeaken (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact ⟨(0x5c600, 0x5cac0), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, by omega⟩
                    · exact ⟨(sp192.toNat + 104, sp192.toNat + 152), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, le_rfl⟩)))
                  (fun r hr => by
                    simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                obtain ⟨stC, cycC, s6, hstC, hstCLe, hcycCLe, hs6pc, hs6pr5, hs6m5, hs6Mk⟩ :=
                  hs_copy_auth_spec hc.hs ly layerAuth hly
                    (by rw [List.length_append, List.length_singleton, smAuth.1, hh1.2.1]) s5 hs5pc hs5_ro
                    ((hs5pr4 .x8 (by simp)).trans sm8)
                    ((hs5pr4 .x27 (by simp)).trans ((sm_r .x27 (by decide)).trans h27)) hs5_auth
                have hs6_s1i : s6.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) := by
                  have htn : (ADDR_WOTS_DIGS + 176#64).toNat = 0x1310 := by decide
                  rw [hs6m5 _ (fun r hr => by simp at hr; subst hr; left; rw [htn]; omega),
                      hs5m4 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; rw [htn]; omega)),
                      hsm_s _ (fun r hr => by
                        simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [htn]; omega))]
                  exact hs1i
                have hs6_chs : SgChainsInMem s6 layerChs := fun j hj =>
                  ((smChains j hj).of_memEqOutside hs5m4
                    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))).of_memEqOutside hs6m5
                    (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
                    (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
                    (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
                have hs6_ro : RodataAt s6 := hs5_ro.of_memEqOutside hs6m5 (fun r hr => by simp at hr; subst hr; simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi; omega)
                obtain ⟨stS, t, hstS, hstSLe, htpc, htpr6, htm6, htS1, htChs⟩ :=
                  hs_split_chains_spec hc.hs ly wdigs layerChs (by omega) hs4_auth_ch.2.1 s6 hs6pc hs6_ro hs6_s1i hs6_chs
                    ((hs6pr5 .x20 (by simp)).trans ((hs5pr4 .x20 (by simp)).trans ((sm_r .x20 (by decide)).trans h20)))
                    ((hs6pr5 .x25 (by simp)).trans ((hs5pr4 .x25 (by simp)).trans ((sm_r .x25 (by decide)).trans h25)))
                    ((hs6pr5 .x27 (by simp)).trans ((hs5pr4 .x27 (by simp)).trans ((sm_r .x27 (by decide)).trans h27)))
                have htm_s4 : MemEqOutside (hsBodyRange ly sp192) sm t := by
                  have hw5 : MemEqOutside (hsBodyRange ly sp192) sm s5 := hs5m4.sgWeaken (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact ⟨(0x5c600, 0x5cac0), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, by omega⟩
                    · exact ⟨(sp192.toNat + 104, sp192.toNat + 152), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, le_rfl⟩)
                  have hw6 : MemEqOutside (hsBodyRange ly sp192) s5 s6 := hs6m5.sgWeaken (fun r hr => by
                    simp at hr; subst hr
                    exact ⟨(0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
                      by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, by simp [hsLayerMerkleLen, hly]; omega⟩)
                  have hwt : MemEqOutside (hsBodyRange ly sp192) s6 t := htm6.sgWeaken (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact ⟨(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
                    · exact ⟨(0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩)
                  exact hw5.trans (hw6.trans hwt)
                have htMk : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) (layerAuth.drop 1) := by
                  simp only [hsLayerMerkleLen, hly, ↓reduceIte]
                  have hdisj : htChainNarrOff ly + htL ly - 1 ≤ htMerkleNarrOff ly := by
                    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
                  have hmkLo : 1 + ly + 1 ≤ htMerkleNarrOff ly := by
                    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
                  exact hs6Mk.of_memEqOutside htm6 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi; omega) (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi; omega))
                have htCur : hsCurPair t sp192 lRes.1 y := by
                  have hcp : ∀ off : Nat, 104 ≤ off → off ≤ 144 → t.getMem (sp192 + BitVec.ofNat 64 off) = s5.getMem (sp192 + BitVec.ofNat 64 off) :=
                    fun off h1' h2' => by
                      simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi
                      rw [htm6 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; rw [hspOff off (by omega)]; omega)),
                          hs6m5 _ (fun r hr => by simp at hr; subst hr; right; rw [hspOff off (by omega)]; omega)]
                  exact ⟨⟨(hcp 104 (by omega) (by omega)).trans hs5Cur.1.1, (hcp 112 (by omega) (by omega)).trans hs5Cur.1.2.1, (hcp 120 (by omega) (by omega)).trans hs5Cur.1.2.2⟩,
                         ⟨(hcp 128 (by omega) (by omega)).trans hs5Cur.2.1, (hcp 136 (by omega) (by omega)).trans hs5Cur.2.2.1, (hcp 144 (by omega) (by omega)).trans hs5Cur.2.2.2⟩⟩
                refine (SimRun.of_steps_val (PadResult.found ((splitStep1Chain ly wdigs layerChs).1, (splitStep1Chain ly wdigs layerChs).2, layerAuth.drop 1, lRes.1, y))
                  ((hstT.trans hstC).trans hstS)).conseq (by omega) ?_
                rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
                refine ⟨?_, hsm_s.trans htm_s4, ⟨htpc,htS1,htChs,htMk,htCur⟩, by dsimp only; omega, by dsimp only; omega⟩
                intro r hr
                have h6' : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] := by revert hr; cases r <;> decide
                have h5' : r ∉ [.x5, .x6, .x7, .x28, .x29, .x30] := by revert hr; cases r <;> decide
                have h4' : r ∉ [.x5, .x6, .x7, .x28, .x29] := by revert hr; cases r <;> decide
                rw [htpr6 r h6', hs6pr5 r h5', hs5pr4 r h4', sm_r r hr])
          apply chosen.conseq (by omega)
          rintro t res _ ⟨_,_,c₁,c₂,⟨c',⟨_,_,_,hs,_,hc',_,_⟩,_,rfl⟩,_,⟨pr,hm,ok,st,cy⟩,_,rfl⟩ _
          exact ⟨pr,hm,ok,by dsimp only [ExecCost.add]; omega,by dsimp only [ExecCost.add]; omega⟩)
      apply hbindR.conseq (by omega)
      rintro t res c ⟨_,_,c₁,c₂,⟨c',⟨_,_,_,_,_,_,_,_,_,_,st,cy⟩,_,rfl⟩,_,⟨pr,hm,ok,st',cy'⟩,_,rfl⟩ _
      exact ⟨pr,hm,ok,by dsimp only [ExecCost.add]; omega,by dsimp only [ExecCost.add]; omega⟩)
  rw [lowerBodyM_eq_walk caps _ _ _ _ _ _ hly]
  apply hbindL.conseq (by omega)
  rintro t res c ⟨_,_,c₁,c₂,⟨c',⟨_,_,_,_,_,_,_,_,_,st,cy⟩,_,rfl⟩,_,⟨pr,hm,ok,st',cy'⟩,_,rfl⟩ _
  exact ⟨pr,hm,ok,by dsimp only [ExecCost.add]; omega,by dsimp only [ExecCost.add]; omega⟩

/-! ### Body Specification for Layer `3` (`183..236`) -/

theorem hs_body_l3_spec {image : Image} (hc : HtSignCode image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (lf : Nat) (wdigs : WotsDigits) (sp192 : Word)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat wdigs c ≤ 42)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x2dc#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hdigs : WotsDigsInMem s wdigs 22)
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx 3 wdigs))
    (hsp : s.getReg .x2 = sp192) (h20 : s.getReg .x20 = 3#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h25 : s.getReg .x25 = 22#64)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * 3)) :
    SimRun image s
      (do
        let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
        let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
        pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))
      (hsBodyStepBound 3)
      (fun t res c =>
        t.pc = SG_PC_ht_sign + 0x3b4#64 ∧
        RegsPreserved hsBodyClob s t ∧
        MemEqOutside (hsBodyRange 3 sp192) s t ∧
        NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 4)) res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff 3)) 21 res.2.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 res.2.2.1 ∧
        c.steps ≤ hsBodyStepBound 3 ∧
        c.cycles ≤ hsBodyCycBound 3) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  have hstA := symRun_reloc hsDoL3ArgSym hsIndepDoL3Arg (CodeAt.sub hc.hs 183 1 (by decide)) s hpc (by trivial)
  set s0 := hsDoL3ArgSym.res.st.toState s (hsDoL3ArgSym.res.pc.eval s + ((base + 0x2dc#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x2e0#64 := by
    rw [SymState.toState_pc]; dsimp only [hsDoL3ArgSym.res, E.eval]
    exact bv_reloc_off base 0x2dc#64 0x1004#64 0x2e0#64 (by decide)
  have hs0pr : RegsPreserved [.x10] s s0 := regsPreserved_of_sym hsPresDoL3Arg s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil hsMemDoL3Arg s _
  have hjal := sg_jal hc.hs 184 0xb8dff0ef#32 0x1ffb8c#21 rfl rfl s0 hs0pc
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x1ffb8c#21)
  have hs1pc : s1.pc = SG_PC_ht_leaf_skip := by dsimp only [s1, MachineState.setPC]; rw [hs0pc]; decide
  have hs1_ra : s1.getReg .x1 = base + 0x2e4#64 := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0m a]
  have hhlsC : HtLeafSkipCode image := ⟨by simpa [SG_PC_hout_nodem, SG_PC_run_chain] using hc.htl.rc, hc.hls⟩
  have hhls := htLeafSkip_spec hhlsC skSeed lf wdigs hlf hdigB sp192 hsp8 (by omega) (by omega) s1 hs1pc
    (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x2 (by simp), hsp])
    (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
        dsimp only [hsDoL3ArgSym.res, RegFile.get, E.eval]; exact h22)
    ⟨(hs1m _).trans hsk.1, (hs1m _).trans hsk.2⟩ (fun c hc' => (hs1m _).trans (hdigs c hc'))
  have hrunL := SimRun.steps_then (hstA.trans hjal) hhls
  have hbind := hrunL.bind
    (ideal₂ := fun layerChs =>
      let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
      pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))
    (m₂ := 400)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = base + 0x3b4#64 ∧ RegsPreserved hsBodyClob s t ∧
      MemEqOutside (hsBodyRange 3 sp192) s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 4)) res.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff 3)) 21 res.2.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 res.2.2.1 ∧
      c2.steps ≤ 400 ∧ c2.cycles ≤ 400)
    (fun s2 layerChs _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hchLen, hs2chs, hs2pr1, hs2m1, _, _⟩, _, rfl⟩ := hP2
      have hs2pc' : s2.pc = base + 0x2e4#64 := by rw [hs2pc, hs1_ra]; decide
      have hs2m_s : MemEqOutside (hlsRange sp192) s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
      have hs2_r : ∀ r, r ∉ callerClob → s2.getReg r = s.getReg r := fun r hr => by
        have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
        have hne10 : r ≠ .x10 := fun h => hr (h ▸ by decide)
        rw [hs2pr1 r hr]; dsimp only [s1]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs0pr r (by simp [hne10])]
      have hl3_2 : L3HeapInMem s2 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
        ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs2m_s
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))⟩⟩
      obtain ⟨s3, hstA3, hs3pc, hs3pr2, hs3m2, hs3Mk⟩ :=
        hs_l3_auth_spec hc.hs l3Heap lf hlf s2 hs2pc' hl3_2 ((hs2_r .x22 (by decide)).trans h22)
      have hs3_ro : RodataAt s3 :=
        (hro.of_memEqOutside hs2m_s (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)).of_memEqOutside
          hs3m2 (fun r hr => by simp at hr; subst hr; omega)
      have hs3_s1i : s3.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx 3 wdigs) := by
        have htn : (ADDR_WOTS_DIGS + 176#64).toNat = 0x1310 := by decide
        rw [hs3m2 _ (fun r hr => by simp at hr; subst hr; left; rw [htn]; omega),
            hs2m_s _ (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (rw [htn]; omega))]
        exact hs1i
      have hs3_chs : SgChainsInMem s3 layerChs := fun j hj =>
        (hs2chs j hj).of_memEqOutside hs3m2
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
      obtain ⟨stS, t, hstS, hstSLe, htpc, htpr3, htm3, htS1, htChs⟩ :=
        hs_split_chains_spec hc.hs 3 wdigs layerChs (by decide) hchLen s3 hs3pc hs3_ro hs3_s1i hs3_chs
          ((hs3pr2 .x20 (by simp)).trans ((hs2_r .x20 (by decide)).trans h20))
          ((hs3pr2 .x25 (by simp)).trans ((hs2_r .x25 (by decide)).trans h25))
          ((hs3pr2 .x27 (by simp)).trans ((hs2_r .x27 (by decide)).trans h27))
      have htMk : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 (l3Heap.authMid lf) :=
        hs3Mk.of_memEqOutside htm3 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, htMerkleNarrOff]; omega) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, htChainNarrOff, htMerkleNarrOff, htL]; omega))
      have htm_s : MemEqOutside (hsBodyRange 3 sp192) s t :=
        (hs2m_s.sgWeaken (fun r hr => by
          simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact ⟨(0x1000, 0x1060), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
          · exact ⟨(0x5c600, 0x5cac0), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by decide, le_rfl⟩
          · exact ⟨(sp192.toNat - 768, sp192.toNat), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, le_rfl⟩)).trans
        ((hs3m2.sgWeaken (fun r hr => by
          simp at hr; subst hr
          exact ⟨(0x2000 + 32 * htMerkleNarrOff 3, 0x2000 + 32 * (htMerkleNarrOff 3 + hsLayerMerkleLen 3)),
            by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], by decide, by decide⟩)).trans
         (htm3.sgWeaken (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨(0x2000 + 32 * (1 + 3), 0x2000 + 32 * (1 + 3) + 24), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
          · exact ⟨(0x2000 + 32 * htChainNarrOff 3, 0x2000 + 32 * (htChainNarrOff 3 + htL 3 - 1)), by unfold hsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩)))
      refine (SimRun.of_steps_val ((splitStep1Chain 3 wdigs layerChs).1, (splitStep1Chain 3 wdigs layerChs).2, l3Heap.authMid lf, (0 : Node), (0 : Node))
        (hstA3.trans hstS)).conseq (by omega) ?_
      rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
      refine ⟨htpc, ?_, htm_s, htS1, htChs, htMk, by dsimp only; omega, by dsimp only; omega⟩
      intro r hr
      have h3' : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] := by revert hr; cases r <;> decide
      have h2' : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] := by revert hr; cases r <;> decide
      have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
      rw [htpr3 r h3', hs3pr2 r h2', hs2_r r hcc])
  apply hbind.conseq (by change (hsDoL3ArgSym.res.steps + 1 + 19400) + 400 ≤ 20000; dsimp only [hsDoL3ArgSym.res]; omega)
  rintro t res c ⟨_, layerChs, c1, c2, ⟨c1', ⟨_, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, htpr, htm, htS1, htChs, htMk, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpc, htpr, htm, htS1, htChs, htMk,
    by change _ ≤ 20000; dsimp only [ExecCost.add, hsDoL3ArgSym.res] at *; omega,
    by change _ ≤ 150000; dsimp only [ExecCost.add, hsDoL3ArgSym.res, ORACLE_QUERY_RISCV_CYCLES] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody
