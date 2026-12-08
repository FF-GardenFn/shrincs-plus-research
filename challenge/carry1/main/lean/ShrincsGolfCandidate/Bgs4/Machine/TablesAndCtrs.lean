import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots

/-!
# `S = 2,883 B` `init_tables` (`TablesAndCtrs.lean`)

Carry1 (2,874-byte entry): a copy of the accepted 2,881-byte leader's `Bgs4/Machine/TablesAndCtrs.lean` (the
organizer's repository, Apache License 2.0), unchanged up to the section "Carry1: `cinit`", which adds the
specification of the new routine `cinit` (word 1 of both programs, right after `init_tables`: the leader's
`bgs_build_dp`, the decoder group's rank fields of `HT_PARAMS`, both WOTS DP tables) and the invariant the later
phases use in place of `HtParamsTableAt`: `HtParamsCarryAt` (the leader's fields except `+32 .. +56`, which `cinit`
overwrites, and `UnrankWots.HtRankParamsAt`). This file imports `UnrankWots.lean` (for `wotsBuildDp_spec`); the
callee `bgs_build_dp` is a hypothesis of `cinit_spec_sign` / `cinit_spec_verify` because its specification
(`CodebookHelpers.bgsBuildDp_spec`) lives in a file that imports this one.

Port of `TablesAndCtrs.lean` onto the `9L5` (`S = 2,883 B`) images.
`initTables_spec`: `init_tables` (`204` insns, shared between `signImage` and `verifyImage`, `204` steps, `204` cycles)
writes `ADDR_CCAP[0..5] = [5, 6, 7, 6, 5, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`) for the
layers `(h, n, L, w, V) = (9,512,20,65,521), (9,512,20,65,521), (10,1024,22,43,402), (9,418,22,43,402)`:
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 (474·W1) mod 2^64`, `+40 LIMHI = ⌊474·W1 / 2^64⌋` (`34, 34, 23,
23`), `+48 W0 = w^L0`, `+56 W1 = w^L1`, `+64` PR counter radix (`htMaxCtr`), `+72 OB_l = 14 + htOthBase l`
(`59, 78, 97, 118`), `+80 N_l = htN l` (`512, 512, 1024, 418`), `+104 AB_l = 139 + htAuthBase l`
(`143, 152, 161, 171`). The `9L5` select-table frame lemmas (`SelTableAt.*`) live in `Base.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### `init_tables` (`204` insns) -/

/-- `ADDR_CCAP[0..5]` holds `bgsCap j` (`[5, 6, 7, 6, 5, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 6, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds the `12` layer parameters (`+32` is the low
    word of `474·W1`: `BitVec.ofNat 64` truncates). -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

set_option maxRecDepth 100000 in
private def itBlkCcapBase : List (BitVec 32) := (initTablesCode.drop 0).take 2
set_option maxRecDepth 100000 in
private def itBlkL0 : List (BitVec 32) := (initTablesCode.drop 14).take 48
set_option maxRecDepth 100000 in
private def itBlkL1 : List (BitVec 32) := (initTablesCode.drop 62).take 47
set_option maxRecDepth 100000 in
private def itBlkL2 : List (BitVec 32) := (initTablesCode.drop 109).take 47
set_option maxRecDepth 100000 in
private def itBlkL3 : List (BitVec 32) := (initTablesCode.drop 156).take 47

set_option maxRecDepth 100000 in
shrincs_block itSymCcapBase := symRun {} itBlkCcapBase 0x1000#64 8
set_option maxRecDepth 100000 in
shrincs_block itSymL0 := symRun {} itBlkL0 0x1000#64 56
set_option maxRecDepth 100000 in
shrincs_block itSymL1 := symRun {} itBlkL1 0x1000#64 56
set_option maxRecDepth 100000 in
shrincs_block itSymL2 := symRun {} itBlkL2 0x1000#64 56
set_option maxRecDepth 100000 in
shrincs_block itSymL3 := symRun {} itBlkL3 0x1000#64 56

set_option maxRecDepth 100000 in
private theorem itIndepCcapBase : allPcIndep itBlkCcapBase = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL0 : allPcIndep itBlkL0 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL1 : allPcIndep itBlkL1 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL2 : allPcIndep itBlkL2 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL3 : allPcIndep itBlkL3 = true := rfl

private theorem itPresCcapBase : regFilePreserved initTablesClob itSymCcapBase.res.st.regs = true := rfl
private theorem itMemNilCcapBase : itSymCcapBase.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
private theorem itPresL0 : regFilePreserved initTablesClob itSymL0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresL1 : regFilePreserved initTablesClob itSymL1.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresL2 : regFilePreserved initTablesClob itSymL2.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresL3 : regFilePreserved initTablesClob itSymL3.res.st.regs = true := rfl


/-- Single step for `addi x6, x0, imm` (`li t1, imm`). -/
private theorem Steps.of_li_x6 {image : Image} {s : MachineState} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI .x6 .x0 imm))) :
    Steps image s 1 1 ((s.setReg .x6 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI .x6 .x0 imm)) =
      some ((s.setReg .x6 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg]
  exact Steps.step hf hs (Steps.refl _)

/-- Helper: step a `li t1, val; sb t1, off(t0)` pair writing byte `val` at `ADDR_CCAP + off`. -/
private theorem step_ccap_pair {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (idx : Nat) (val : Nat) (off : BitVec 12) (wLi wSb : BitVec 32)
    (hwLi : initTablesCode[idx]? = some wLi)
    (hwSb : initTablesCode[idx + 1]? = some wSb)
    (hdLi : decodeInstruction wLi = some (.base (.ADDI .x6 .x0 (BitVec.ofNat 12 val))))
    (hdSb : decodeInstruction wSb = some (.base (.SB .x5 .x6 off)))
    (hval : val < 128) (hoff : off.toNat < 8)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (hx5 : s.getReg .x5 = ADDR_CCAP) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 2)) ∧
      t.getReg .x5 = ADDR_CCAP ∧
      RegsPreserved initTablesClob s t ∧
      t.getByte (ADDR_CCAP + signExtend12 off) = BitVec.ofNat 8 val ∧
      (∀ a : Word, a ≠ ADDR_CCAP + signExtend12 off → t.getByte a = s.getByte a) ∧
      MemEqOutside [(0x1320, 0x1328)] s t := by
  have hfLi : fetch image s = some (.base (.ADDI .x6 .x0 (BitVec.ofNat 12 val))) := by
    rw [CodeAt.fetch_at hcode idx wLi hwLi s hpc, hdLi]
  have hst1 := Steps.of_li_x6 hfLi
  set s1 := (s.setReg .x6 (signExtend12 (BitVec.ofNat 12 val))).setPC (s.pc + 4#64)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))
  have hfSb : fetch image s1 = some (.base (.SB .x5 .x6 off)) := by
    rw [CodeAt.fetch_at hcode (idx + 1) wSb hwSb s1 hpc1, hdSb]
  have hs1x5 : s1.getReg .x5 = ADDR_CCAP := by
    dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x6 .x5 _ (by decide), hx5]
  have hs1x6 : s1.getReg .x6 = signExtend12 (BitVec.ofNat 12 val) := by
    dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hse_off : (signExtend12 off).toNat = off.toNat := by
    unfold signExtend12
    rw [BitVec.toNat_signExtend]
    have hmsb : off.msb = false := by
      rw [BitVec.msb_eq_decide, decide_eq_false (by omega)]
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have haddr_nat : (ADDR_CCAP + signExtend12 off).toNat = 0x1320 + off.toNat := by
    rw [BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide, hse_off]
    exact Nat.mod_eq_of_lt (by omega)
  have hv : accessValid (s1.getReg .x5 + signExtend12 off) 1 = true := by
    rw [hs1x5]
    exact accessValid_of_nat _ 1 (by rw [haddr_nat]; simp [MEMORY_BYTES]; omega) (by omega)
  have hst2 := Steps.of_sb hfSb hv
  set t := (s1.setByte (s1.getReg .x5 + signExtend12 off) ((s1.getReg .x6).truncate 8)).setPC (s1.pc + 4#64)
  have htrunc : (signExtend12 (BitVec.ofNat 12 val)).truncate 8 = BitVec.ofNat 8 val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, signExtend12, BitVec.toNat_signExtend,
      BitVec.toNat_ofNat]
    have hmsb : (BitVec.ofNat 12 val).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : val < 2 ^ 12),
          decide_eq_false (by omega)]
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega : val < 2 ^ 12), Nat.mod_eq_of_lt (by omega : val < 2 ^ 64)]
  refine ⟨t, Steps.of_eq (hst1.trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.pc + 4#64 = _
    rw [hpc1, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · dsimp only [t]
    rw [MachineState.getReg_setPC]
    exact hs1x5
  · have hr1 : RegsPreserved initTablesClob s s1 :=
      (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hr2 : RegsPreserved initTablesClob s1 t :=
      (setByte_regsPreserved initTablesClob s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hr1.trans hr2 (fun _ h => h) (fun _ h => h)
  · dsimp only [t]
    have hgb : ((s1.setByte (s1.getReg .x5 + signExtend12 off) ((s1.getReg .x6).truncate 8)).setPC
        (s1.pc + 4#64)).getByte (ADDR_CCAP + signExtend12 off) =
        (s1.setByte (ADDR_CCAP + signExtend12 off) ((s1.getReg .x6).truncate 8)).getByte
          (ADDR_CCAP + signExtend12 off) := by
      unfold MachineState.getByte; rw [MachineState.getMem_setPC, hs1x5]
    rw [hgb, getByte_setByte_eq, hs1x6, htrunc]
  · intro a hne
    dsimp only [t]
    have hgb : ((s1.setByte (s1.getReg .x5 + signExtend12 off) ((s1.getReg .x6).truncate 8)).setPC
        (s1.pc + 4#64)).getByte a =
        (s1.setByte (ADDR_CCAP + signExtend12 off) ((s1.getReg .x6).truncate 8)).getByte a := by
      unfold MachineState.getByte; rw [MachineState.getMem_setPC, hs1x5]
    rw [hgb, getByte_setByte_ne _ _ _ _ hne]
    unfold MachineState.getByte
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro a ha
    have h1 := ha (0x1320, 0x1328) (by simp)
    dsimp only [t]
    rw [MachineState.getMem_setPC, hs1x5]
    rw [getMem_setByte_ne]
    · dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    · intro heq
      have htn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, haddr_nat] at htn
      simp at h1; omega


set_option maxRecDepth 100000 in
private theorem itOblL0 (s : MachineState) : itSymL0.res.obligs s := by
  simp [Result.obligs, itSymL0.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itOblL1 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c00#64) :
    itSymL1.res.obligs s := by
  simp only [Result.obligs, itSymL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5]
  decide

set_option maxRecDepth 100000 in
private theorem itOblL2 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c80#64) :
    itSymL2.res.obligs s := by
  simp only [Result.obligs, itSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5]
  decide

set_option maxRecDepth 100000 in
private theorem itOblL3 (s : MachineState) (hx5 : s.getReg .x5 = 0x2d00#64) :
    itSymL3.res.obligs s := by
  simp only [Result.obligs, itSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5]
  decide

set_option maxRecDepth 100000 in
private theorem itOutL0 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2c00, 0x2c80)] s (itSymL0.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c00, 0x2c80) (by simp)
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2c00 ≤ c.toNat → c.toNat < 0x2c80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c00#64 (by decide) (by decide), hne 0x2c08#64 (by decide) (by decide), hne 0x2c10#64 (by decide) (by decide), hne 0x2c18#64 (by decide) (by decide), hne 0x2c20#64 (by decide) (by decide), hne 0x2c28#64 (by decide) (by decide), hne 0x2c30#64 (by decide) (by decide), hne 0x2c38#64 (by decide) (by decide), hne 0x2c40#64 (by decide) (by decide), hne 0x2c48#64 (by decide) (by decide), hne 0x2c50#64 (by decide) (by decide), hne 0x2c68#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL1 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c00#64) (pc : Word) :
    MemEqOutside [(0x2c80, 0x2d00)] s (itSymL1.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c80, 0x2d00) (by simp)
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval, hx5]
  have hne : ∀ c : Word, 0x2c80 ≤ c.toNat → c.toNat < 0x2d00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c80#64 (by decide) (by decide), hne 0x2c88#64 (by decide) (by decide), hne 0x2c90#64 (by decide) (by decide), hne 0x2c98#64 (by decide) (by decide), hne 0x2ca0#64 (by decide) (by decide), hne 0x2ca8#64 (by decide) (by decide), hne 0x2cb0#64 (by decide) (by decide), hne 0x2cb8#64 (by decide) (by decide), hne 0x2cc0#64 (by decide) (by decide), hne 0x2cc8#64 (by decide) (by decide), hne 0x2cd0#64 (by decide) (by decide), hne 0x2ce8#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL2 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c80#64) (pc : Word) :
    MemEqOutside [(0x2d00, 0x2d80)] s (itSymL2.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d00, 0x2d80) (by simp)
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval, hx5]
  have hne : ∀ c : Word, 0x2d00 ≤ c.toNat → c.toNat < 0x2d80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d00#64 (by decide) (by decide), hne 0x2d08#64 (by decide) (by decide), hne 0x2d10#64 (by decide) (by decide), hne 0x2d18#64 (by decide) (by decide), hne 0x2d20#64 (by decide) (by decide), hne 0x2d28#64 (by decide) (by decide), hne 0x2d30#64 (by decide) (by decide), hne 0x2d38#64 (by decide) (by decide), hne 0x2d40#64 (by decide) (by decide), hne 0x2d48#64 (by decide) (by decide), hne 0x2d50#64 (by decide) (by decide), hne 0x2d68#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL3 (s : MachineState) (hx5 : s.getReg .x5 = 0x2d00#64) (pc : Word) :
    MemEqOutside [(0x2d80, 0x2e00)] s (itSymL3.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d80, 0x2e00) (by simp)
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval, hx5]
  have hne : ∀ c : Word, 0x2d80 ≤ c.toNat → c.toNat < 0x2e00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d80#64 (by decide) (by decide), hne 0x2d88#64 (by decide) (by decide), hne 0x2d90#64 (by decide) (by decide), hne 0x2d98#64 (by decide) (by decide), hne 0x2da0#64 (by decide) (by decide), hne 0x2da8#64 (by decide) (by decide), hne 0x2db0#64 (by decide) (by decide), hne 0x2db8#64 (by decide) (by decide), hne 0x2dc0#64 (by decide) (by decide), hne 0x2dc8#64 (by decide) (by decide), hne 0x2dd0#64 (by decide) (by decide), hne 0x2de8#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itValsL0 (s : MachineState) (pc : Word) :
    let t := itSymL0.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0)
    t.getMem b = BitVec.ofNat 64 (htHeight 0) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 0) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 0) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 0) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 0) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 0 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 0) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 0) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 0) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 0) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 0) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 0) := by
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL1 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c00#64) (pc : Word) :
    let t := itSymL1.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1)
    t.getMem b = BitVec.ofNat 64 (htHeight 1) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 1) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 1) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 1) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 1) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 1 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 1) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 1) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 1) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 1) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 1) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 1) := by
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS, hx5]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL2 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c80#64) (pc : Word) :
    let t := itSymL2.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2)
    t.getMem b = BitVec.ofNat 64 (htHeight 2) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 2) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 2) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 2) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 2) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 2 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 2) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 2) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 2) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 2) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 2) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 2) := by
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS, hx5]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL3 (s : MachineState) (hx5 : s.getReg .x5 = 0x2d00#64) (pc : Word) :
    let t := itSymL3.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3)
    t.getMem b = BitVec.ofNat 64 (htHeight 3) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 3) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 3) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 3) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 3) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 3 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 3) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 3) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 3) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 3) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 3) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 3) := by
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS, hx5]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 204 204 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubBase : CodeAt image base itBlkCcapBase := by
    simpa [itBlkCcapBase] using CodeAt.sub hcode 0 2 (by decide)
  have hsubL0 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) itBlkL0 := CodeAt.sub hcode 14 48 (by decide)
  have hsubL1 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) itBlkL1 := CodeAt.sub hcode 62 47 (by decide)
  have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 109)) itBlkL2 := CodeAt.sub hcode 109 47 (by decide)
  have hsubL3 : CodeAt image (base + BitVec.ofNat 64 (4 * 156)) itBlkL3 := CodeAt.sub hcode 156 47 (by decide)
  have hret_code : initTablesCode[203]? = some 0x00008067#32 := rfl
  -- Step 0: load ADDR_CCAP into x5
  have hstBase := symRun_reloc itSymCcapBase itIndepCcapBase hsubBase s hpc trivial
  set s0 := itSymCcapBase.res.st.toState s (itSymCcapBase.res.pc.eval s + (base - 0x1000#64))
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s0, SymState.toState_pc, itSymCcapBase.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hs0_x5 : s0.getReg .x5 = ADDR_CCAP := by
    simp [s0, itSymCcapBase.res, RegFile.get, E.eval, ADDR_CCAP]
  have hr0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved itPresCcapBase s _
  have hm0 : MemEqOutside initTablesMem s s0 := fun a _ => SymState.memEq_of_nil itMemNilCcapBase s _ a
  -- Steps 1..6: write C_CAP[0..5] = [5, 6, 7, 6, 5, 8]
  obtain ⟨s1, hst1, hs1_pc, hs1_x5, hr1, hb0, hbne1, hm1⟩ := step_ccap_pair hcode 2 5 0#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s0 hs0_pc hs0_x5
  obtain ⟨s2, hst2, hs2_pc, hs2_x5, hr2, hb1, hbne2, hm2⟩ := step_ccap_pair hcode 4 6 1#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s1 hs1_pc hs1_x5
  obtain ⟨s3, hst3, hs3_pc, hs3_x5, hr3, hb2, hbne3, hm3⟩ := step_ccap_pair hcode 6 7 2#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s2 hs2_pc hs2_x5
  obtain ⟨s4, hst4, hs4_pc, hs4_x5, hr4, hb3, hbne4, hm4⟩ := step_ccap_pair hcode 8 6 3#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s3 hs3_pc hs3_x5
  obtain ⟨s5, hst5, hs5_pc, hs5_x5, hr5, hb4, hbne5, hm5⟩ := step_ccap_pair hcode 10 5 4#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s4 hs4_pc hs4_x5
  obtain ⟨s6, hst6, hs6_pc, hs6_x5, hr6, hb5, hbne6, hm6⟩ := step_ccap_pair hcode 12 8 5#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s5 hs5_pc hs5_x5
  have hccap6 : CCapTableAt s6 := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide),
          hbne3 _ (by decide), hbne2 _ (by decide)]; exact hb0
    · rw [hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide),
          hbne3 _ (by decide)]; exact hb1
    · rw [hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide)]; exact hb2
    · rw [hbne6 _ (by decide), hbne5 _ (by decide)]; exact hb3
    · rw [hbne6 _ (by decide)]; exact hb4
    · exact hb5
  -- Steps 7..10: write HT_PARAMS[0..3]
  have hstL0 := symRun_reloc itSymL0 itIndepL0 hsubL0 s6 hs6_pc (itOblL0 s6)
  set s7 := itSymL0.res.st.toState s6 (itSymL0.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 62) := by
    simp only [s7, SymState.toState_pc, itSymL0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0xc0#64
  have hs7_x5 : s7.getReg .x5 = 0x2c00#64 := by
    simp [s7, itSymL0.res, RegFile.get, E.eval]
  have hstL1 := symRun_reloc itSymL1 itIndepL1 hsubL1 s7 hs7_pc (itOblL1 s7 hs7_x5)
  set s8 := itSymL1.res.st.toState s7 (itSymL1.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 109) := by
    simp only [s8, SymState.toState_pc, itSymL1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 62)) 0xbc#64
  have hs8_x5 : s8.getReg .x5 = 0x2c80#64 := by
    simp [s8, itSymL1.res, RegFile.get, E.eval, BinOp.eval, hs7_x5]
  have hstL2 := symRun_reloc itSymL2 itIndepL2 hsubL2 s8 hs8_pc (itOblL2 s8 hs8_x5)
  set s9 := itSymL2.res.st.toState s8 (itSymL2.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 156) := by
    simp only [s9, SymState.toState_pc, itSymL2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 109)) 0xbc#64
  have hs9_x5 : s9.getReg .x5 = 0x2d00#64 := by
    simp [s9, itSymL2.res, RegFile.get, E.eval, BinOp.eval, hs8_x5]
  have hstL3 := symRun_reloc itSymL3 itIndepL3 hsubL3 s9 hs9_pc (itOblL3 s9 hs9_x5)
  set s10 := itSymL3.res.st.toState s9 (itSymL3.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 203) := by
    simp only [s10, SymState.toState_pc, itSymL3.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 156)) 0xbc#64
  have hstRet := Steps.of_ret hcode 203 hret_code s10 hs10_pc
  set t := s10.setPC (s10.getReg .x1 &&& ~~~1#64)
  -- Compose steps, registers, memory frames
  have hsteps_all : Steps image s 204 204 t :=
    Steps.of_eq (((((((((((hstBase.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hstL0).trans hstL1).trans hstL2).trans hstL3).trans hstRet) rfl rfl
  have hregs_s10 : RegsPreserved initTablesClob s s10 :=
    (((((((((hr0.trans hr1 (fun _ h => h) (fun _ h => h)).trans hr2 (fun _ h => h) (fun _ h => h)).trans
      hr3 (fun _ h => h) (fun _ h => h)).trans hr4 (fun _ h => h) (fun _ h => h)).trans
      hr5 (fun _ h => h) (fun _ h => h)).trans hr6 (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL0 s6 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL1 s7 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL2 s8 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL3 s9 _) (fun _ h => h) (fun _ h => h)
  have hm_lift_ccap : ∀ {u v : MachineState}, MemEqOutside [(0x1320, 0x1328)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x1320, 0x1328) (by simp [initTablesMem]))
  have hm_lift_ht : ∀ {u v : MachineState}, MemEqOutside [(0x2c00, 0x2e00)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x2c00, 0x2e00) (by simp [initTablesMem]))
  have hm_s6_s10 : MemEqOutside [(0x2c00, 0x2e00)] s6 s10 :=
    fun a ha => by
      have h1 := ha (0x2c00, 0x2e00) (by simp)
      rw [itOutL3 s9 hs9_x5 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL2 s8 hs8_x5 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL1 s7 hs7_x5 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL0 s6 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega)]
  have hm_all : MemEqOutside initTablesMem s t :=
    (((((((hm0.trans (hm_lift_ccap hm1)).trans (hm_lift_ccap hm2)).trans (hm_lift_ccap hm3)).trans
      (hm_lift_ccap hm4)).trans (hm_lift_ccap hm5)).trans (hm_lift_ccap hm6)).trans
      (hm_lift_ht hm_s6_s10)).trans (setPC_memEqOutside initTablesMem s10 _)
  refine ⟨t, hsteps_all, ?_, ?_, ?_,
    hregs_s10.trans (setPC_regsPreserved [] s10 _) (fun _ h => h) (by simp), hm_all⟩
  · change s10.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s10 .x1 (by decide)]
  · intro j hj
    have hbyte_eq : t.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s6.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
      unfold MachineState.getByte
      rw [MachineState.getMem_setPC]
      congr 1
      apply hm_s6_s10
      intro r hr; simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hbyte_eq]; exact hccap6 j hj
  · intro l hl
    have hpreserve : ∀ (lo hi : Nat) (u v : MachineState), MemEqOutside [(lo, hi)] u v →
        ∀ (a : Word), (a.toNat < lo ∨ hi ≤ a.toNat) → v.getMem a = u.getMem a :=
      fun lo hi u v h a ha => h a (fun r hr => by simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩; exact ha)
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hkeep : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) =
          s7.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k).toNat = 0x2c00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s10.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s9 s10 (itOutL3 s9 hs9_x5 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s8 s9 (itOutL2 s8 hs8_x5 _) _ (by rw [hnat]; omega),
            hpreserve 0x2c80 0x2d00 s7 s8 (itOutL1 s7 hs7_x5 _) _ (by rw [hnat]; omega)]
      have hv := itValsL0 s6 (itSymL0.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv
      exact ⟨by simpa using (hkeep 0 (by decide)).trans v0,
        by simpa using (hkeep 8 (by decide)).trans v8,
        by simpa using (hkeep 16 (by decide)).trans v16,
        by simpa using (hkeep 24 (by decide)).trans v24,
        by simpa using (hkeep 32 (by decide)).trans v32,
        by simpa using (hkeep 40 (by decide)).trans v40,
        by simpa using (hkeep 48 (by decide)).trans v48,
        by simpa using (hkeep 56 (by decide)).trans v56,
        by simpa using (hkeep 64 (by decide)).trans v64,
        by simpa using (hkeep 72 (by decide)).trans v72,
        by simpa using (hkeep 80 (by decide)).trans v80,
        by simpa using (hkeep 104 (by decide)).trans v104⟩
    · have hkeep : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) =
          s8.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k).toNat = 0x2c80 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s10.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s9 s10 (itOutL3 s9 hs9_x5 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s8 s9 (itOutL2 s8 hs8_x5 _) _ (by rw [hnat]; omega)]
      have hv := itValsL1 s7 hs7_x5 (itSymL1.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv
      exact ⟨by simpa using (hkeep 0 (by decide)).trans v0,
        by simpa using (hkeep 8 (by decide)).trans v8,
        by simpa using (hkeep 16 (by decide)).trans v16,
        by simpa using (hkeep 24 (by decide)).trans v24,
        by simpa using (hkeep 32 (by decide)).trans v32,
        by simpa using (hkeep 40 (by decide)).trans v40,
        by simpa using (hkeep 48 (by decide)).trans v48,
        by simpa using (hkeep 56 (by decide)).trans v56,
        by simpa using (hkeep 64 (by decide)).trans v64,
        by simpa using (hkeep 72 (by decide)).trans v72,
        by simpa using (hkeep 80 (by decide)).trans v80,
        by simpa using (hkeep 104 (by decide)).trans v104⟩
    · have hkeep : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) =
          s9.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k).toNat = 0x2d00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s10.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s9 s10 (itOutL3 s9 hs9_x5 _) _ (by rw [hnat]; omega)]
      have hv := itValsL2 s8 hs8_x5 (itSymL2.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv
      exact ⟨by simpa using (hkeep 0 (by decide)).trans v0,
        by simpa using (hkeep 8 (by decide)).trans v8,
        by simpa using (hkeep 16 (by decide)).trans v16,
        by simpa using (hkeep 24 (by decide)).trans v24,
        by simpa using (hkeep 32 (by decide)).trans v32,
        by simpa using (hkeep 40 (by decide)).trans v40,
        by simpa using (hkeep 48 (by decide)).trans v48,
        by simpa using (hkeep 56 (by decide)).trans v56,
        by simpa using (hkeep 64 (by decide)).trans v64,
        by simpa using (hkeep 72 (by decide)).trans v72,
        by simpa using (hkeep 80 (by decide)).trans v80,
        by simpa using (hkeep 104 (by decide)).trans v104⟩
    · have hv := itValsL3 s9 hs9_x5 (itSymL3.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv


/-! ============================================================================
    Carry1: `cinit` (`70` words, word 1 of both programs) and `HtParamsCarryAt`
    ============================================================================

`cinit` (sign `0x2a4c`, verify `0x22c0`; `carry1/asm/flows.py`): `addi sp, sp, -16; sd ra, 0(sp)`,
`jal bgs_build_dp` (the leader's call it replaces), `61` straight-line words that write `HT_PARAMS[l]` `+32`
(`N_HTX l` low word), `+40` (high word), `+48` (`N_HTX l / 2^72`), `+56` (`474 · htDigitRadix l`), `+112`
(`htDigitRadix l`) for `l = 0..3` and set `a0 = 0`, `jal wots_build_dp`, `li a0, 1`, `jal wots_build_dp`,
`ld ra, 0(sp); addi sp, sp, 16; ret`. Only the three `jal` words differ between the two images. -/

section Carry1Cinit

open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
open ShrincsGolfCandidate.Carry1 (htDigitRadix)

/-- The leader's `HT_PARAMS[l]` fields that `cinit` leaves untouched (`+0 .. +24`, `+64`, `+72`, `+80`, `+104`). -/
def HtParamsKeepAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)

/-- `HT_PARAMS` after `cinit`: the leader's fields except `+32 .. +56` (`HtParamsKeepAt`) and the decoder
    group's rank fields (`UnrankWots.HtRankParamsAt`). The invariant every phase after `cinit` uses in place of
    `HtParamsTableAt` (whose `+32 .. +56` fields `cinit` overwrites). -/
def HtParamsCarryAt (s : MachineState) : Prop :=
  HtParamsKeepAt s ∧ HtRankParamsAt s

/-- Registers `cinit` may change (`t0 .. t6`, `a0 .. a7`; `ra`, `sp`, `s0 .. s11`, `gp`, `tp` are preserved). -/
def cinitClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- `bgs_build_dp`'s register contract as `cinit` uses it (`= CodebookHelpers.bgsBuildDpClob`). -/
def cinitBdpClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- `bgs_build_dp`'s memory contract as `cinit` uses it (`= CodebookHelpers.bgsBuildDpMem`). -/
def cinitBdpMem : List (Nat × Nat) := [(0x1400, 0x1600)]

/-- The rank-field dwords `cinit` writes: `HT_PARAMS[l]` `+32 .. +64` and `+112 .. +120`, `l = 0..3`. -/
def cinitRankMem : List (Nat × Nat) :=
  [(0x2c20, 0x2c40), (0x2c70, 0x2c78), (0x2ca0, 0x2cc0), (0x2cf0, 0x2cf8),
   (0x2d20, 0x2d40), (0x2d70, 0x2d78), (0x2da0, 0x2dc0), (0x2df0, 0x2df8)]

/-- Memory `cinit` (with its callees) may change: the BGS DP, `HT_PARAMS`, the two WOTS DP regions and
    `64` bytes of stack below the caller's `sp`. -/
def cinitMem (sp : Word) : List (Nat × Nat) :=
  [(0x1400, 0x1600), (0x2c00, 0x2e00), (0x40000, 0x4f060), (0x50000, 0x5ccb0), (sp.toNat - 64, sp.toNat)]

/-- Stack precondition of `cinit` (`16` own bytes, then `wots_build_dp`'s `SpWotsOk`). -/
def SpCinitOk (sp : Word) : Prop := 0x200010 ≤ sp.toNat ∧ sp.toNat ≤ SEL_LO ∧ sp.toNat % 8 = 0

/-- Steps and cycles of `cinit` besides `bgs_build_dp`: `70` own instructions (`76` cycles: two `mul`) and the
    two table builds. -/
def CINIT_STEPS : Nat := 70 + wotsBuildDpMaxSteps 0 + wotsBuildDpMaxSteps 1
def CINIT_CYCLES : Nat := 76 + wotsBuildDpMaxCycles 0 + wotsBuildDpMaxCycles 1

theorem CINIT_STEPS_eq : CINIT_STEPS = 57734 := by decide
theorem CINIT_CYCLES_eq : CINIT_CYCLES = 63042 := by decide

theorem HtParamsTableAt.keep {s : MachineState} (h : HtParamsTableAt s) : HtParamsKeepAt s := by
  intro l hl
  obtain ⟨h0, h8, h16, h24, _, _, _, _, h64, h72, h80, h104⟩ := h l hl
  exact ⟨h0, h8, h16, h24, h64, h72, h80, h104⟩

set_option maxRecDepth 100000 in
/-- `HtParamsKeepAt` depends only on `[0x2c00, 0x2e00)` outside the rank fields. -/
theorem HtParamsKeepAt.of_frame {u v : MachineState} (hu : HtParamsKeepAt u)
    (h : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 →
      (∀ r ∈ cinitRankMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    HtParamsKeepAt v := by
  intro l hl
  have hu' := hu l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
  ( dsimp only at hu' ⊢
    obtain ⟨h0, h8, h16, h24, h64, h72, h80, h104⟩ := hu'
    exact ⟨(h _ (by decide) (by decide) (by decide)).trans h0, (h _ (by decide) (by decide) (by decide)).trans h8,
      (h _ (by decide) (by decide) (by decide)).trans h16, (h _ (by decide) (by decide) (by decide)).trans h24,
      (h _ (by decide) (by decide) (by decide)).trans h64, (h _ (by decide) (by decide) (by decide)).trans h72,
      (h _ (by decide) (by decide) (by decide)).trans h80, (h _ (by decide) (by decide) (by decide)).trans h104⟩)

set_option maxRecDepth 100000 in
/-- `HtRankParamsAt` depends only on `[0x2c00, 0x2e00)` (declared in `UnrankWots`' namespace, so that
    `h.of_frame` works on `h : HtRankParamsAt s`). -/
theorem _root_.ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.HtRankParamsAt.of_frame {u v : MachineState} (hu : HtRankParamsAt u)
    (h : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → v.getMem a = u.getMem a) :
    HtRankParamsAt v := by
  intro l hl
  have hu' := hu l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
  ( dsimp only at hu' ⊢
    obtain ⟨h32, h40, h48, h56, h112⟩ := hu'
    exact ⟨(h _ (by decide) (by decide)).trans h32, (h _ (by decide) (by decide)).trans h40,
      (h _ (by decide) (by decide)).trans h48, (h _ (by decide) (by decide)).trans h56,
      (h _ (by decide) (by decide)).trans h112⟩)

/-- `HtParamsCarryAt` depends only on `[0x2c00, 0x2e00)`. -/
theorem HtParamsCarryAt.of_frame {u v : MachineState} (hu : HtParamsCarryAt u)
    (h : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → v.getMem a = u.getMem a) :
    HtParamsCarryAt v :=
  ⟨hu.1.of_frame (fun a h1 h2 _ => h a h1 h2), hu.2.of_frame h⟩

/-- `HtParamsCarryAt` across a run that writes only outside `[0x2c00, 0x2e00)`. -/
theorem HtParamsCarryAt.of_memEqOutside {rs : List (Nat × Nat)} {u v : MachineState}
    (hu : HtParamsCarryAt u) (hm : MemEqOutside rs u v)
    (hdisj : ∀ r ∈ rs, r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) : HtParamsCarryAt v :=
  hu.of_frame fun a h1 h2 => hm a (fun r hr => by have := hdisj r hr; omega)

/-- `CCapTableAt` depends only on the dword at `0x1320`. -/
theorem CCapTableAt.of_frame {u v : MachineState} (hu : CCapTableAt u)
    (h : ∀ a : Word, a.toNat = 0x1320 → v.getMem a = u.getMem a) : CCapTableAt v := by
  intro j hj
  rw [← hu j hj]
  unfold MachineState.getByte
  have ha : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
    rw [alignToDword_toNat]
    have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
      simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [this]; omega
  rw [h _ ha]

/-! ### Basic blocks of `cinit` (identical in both images) -/

set_option maxRecDepth 100000 in
private def cinBlkProl : List (BitVec 32) := (AutoLayout.SG_CODE_cinit.drop 0).take 2
set_option maxRecDepth 100000 in
private def cinBlkSt : List (BitVec 32) := (AutoLayout.SG_CODE_cinit.drop 3).take 61
set_option maxRecDepth 100000 in
private def cinBlkA1 : List (BitVec 32) := (AutoLayout.SG_CODE_cinit.drop 65).take 1
set_option maxRecDepth 100000 in
private def cinBlkEp : List (BitVec 32) := (AutoLayout.SG_CODE_cinit.drop 67).take 2
set_option maxRecDepth 100000 in
private def cinBlkRet : List (BitVec 32) := (AutoLayout.SG_CODE_cinit.drop 69).take 1

set_option maxRecDepth 100000 in
shrincs_block cinSymProl := symRun {} cinBlkProl 0x1000#64 4
set_option maxRecDepth 100000 in
shrincs_block cinSymSt := symRun {} cinBlkSt 0x1000#64 66
set_option maxRecDepth 100000 in
shrincs_block cinSymA1 := symRun {} cinBlkA1 0x1000#64 4
set_option maxRecDepth 100000 in
shrincs_block cinSymEp := symRun {} cinBlkEp 0x1000#64 4

set_option maxRecDepth 100000 in
private theorem cinIndepProl : allPcIndep cinBlkProl = true := rfl
set_option maxRecDepth 100000 in
private theorem cinIndepSt : allPcIndep cinBlkSt = true := rfl
set_option maxRecDepth 100000 in
private theorem cinIndepA1 : allPcIndep cinBlkA1 = true := rfl
set_option maxRecDepth 100000 in
private theorem cinIndepEp : allPcIndep cinBlkEp = true := rfl

set_option maxRecDepth 100000 in
private theorem cinPresProl : regFilePreserved [.x2] cinSymProl.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem cinPresSt : regFilePreserved [.x5, .x6, .x7, .x10] cinSymSt.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem cinPresA1 : regFilePreserved [.x10] cinSymA1.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem cinPresEp : regFilePreserved [.x1, .x2] cinSymEp.res.st.regs = true := rfl
private theorem cinMemNilA1 : cinSymA1.res.st.mem = [] := rfl
private theorem cinMemNilEp : cinSymEp.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
private theorem cinRetCode : cinBlkRet[0]? = some 0x00008067#32 := rfl

set_option maxRecDepth 100000 in
private theorem cinOblSt (s : MachineState) : cinSymSt.res.obligs s := by
  simp [Result.obligs, cinSymSt.res, Oblig.all]

set_option maxRecDepth 100000 in
/-- The store block writes the rank fields. -/
private theorem cinStRank (s : MachineState) (pc : Word) :
    HtRankParamsAt (cinSymSt.res.st.toState s pc) := by
  intro l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
  ( simp only [SymState.toState_getMem, cinSymSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HT_PARAMS]
    simp [N_HTX, N_HTX_0, N_HTX_2, N_HTX_3, htDigitRadix, WOTS_HIT_K])

set_option maxRecDepth 100000 in
/-- The store block writes nothing outside the rank fields. -/
private theorem cinStOut (s : MachineState) (pc : Word) :
    MemEqOutside cinitRankMem s (cinSymSt.res.st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hkv a ha heq
  simp only [cinSymSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  ( simp only [Addr.eval, E.eval, BinOp.eval] at heq
    subst heq
    simp [cinitRankMem] at ha)

private theorem jal_regsPreserved (u : MachineState) (v p : Word) :
    RegsPreserved [.x1] u ((u.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) u v).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

private theorem jal_getMem (u : MachineState) (v p a : Word) :
    ((u.setReg .x1 v).setPC p).getMem a = u.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem jal_getReg_x1 (u : MachineState) (v p : Word) :
    ((u.setReg .x1 v).setPC p).getReg .x1 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem jal_getReg_ne (u : MachineState) (v p : Word) (r : Reg) (hr : r ≠ .x1) :
    ((u.setReg .x1 v).setPC p).getReg r = u.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne u .x1 r v (fun h => hr h.symm)]

set_option maxRecDepth 100000 in
/-- `Steps.of_jal_ra_code` of the leader's `BgsTree.lean` (not imported here). -/
private theorem Steps.of_jal_ra_code' {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (next target : Word)
    (hnext : base + BitVec.ofNat 64 (4 * idx) + 4#64 = next)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 next).setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hst := Steps.of_jal_ra hf
  rwa [hpc, hnext, htgt] at hst

/-- `cinit` at any base, given its blocks and its three calls. -/
private theorem cinit_core {image : Image} {base bdpPc wbdPc : Word}
    (hProl : CodeAt image base cinBlkProl)
    (hSt : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) cinBlkSt)
    (hA1 : CodeAt image (base + BitVec.ofNat 64 (4 * 65)) cinBlkA1)
    (hEp : CodeAt image (base + BitVec.ofNat 64 (4 * 67)) cinBlkEp)
    (hRet : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) cinBlkRet)
    (hJ0 : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 2) →
      Steps image u 1 1 ((u.setReg .x1 (base + BitVec.ofNat 64 (4 * 3))).setPC bdpPc))
    (hJ1 : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 64) →
      Steps image u 1 1 ((u.setReg .x1 (base + BitVec.ofNat 64 (4 * 65))).setPC wbdPc))
    (hJ2 : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 66) →
      Steps image u 1 1 ((u.setReg .x1 (base + BitVec.ofNat 64 (4 * 67))).setPC wbdPc))
    (hal3 : (base + BitVec.ofNat 64 (4 * 3)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 3))
    (hal65 : (base + BitVec.ofNat 64 (4 * 65)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 65))
    (hal67 : (base + BitVec.ofNat 64 (4 * 67)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 67))
    (hWbd : CodeAt image wbdPc wotsBuildDpCode)
    (P : MachineState → Prop) (K C : Nat)
    (hbdp : ∀ s1 : MachineState, s1.pc = bdpPc → CCapTableAt s1 →
      ∃ (k c : Nat) (t : MachineState), k ≤ K ∧ c ≤ C ∧ Steps image s1 k c t ∧
        t.pc = s1.getReg .x1 &&& ~~~1#64 ∧ P t ∧
        RegsPreserved cinitBdpClob s1 t ∧ MemEqOutside cinitBdpMem s1 t)
    (hP : ∀ u v : MachineState, P u →
      (∀ a : Word, 0x1400 ≤ a.toNat → a.toNat < 0x1600 → v.getMem a = u.getMem a) → P v)
    (s : MachineState) (hpc : s.pc = base)
    (hccap : CCapTableAt s) (hht : HtParamsTableAt s) (hsp : SpCinitOk (s.getReg .x2))
    (hz0 : WotsDpZeroed 0 s) (hz1 : WotsDpZeroed 1 s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ K + CINIT_STEPS ∧ c ≤ C + CINIT_CYCLES ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      P t ∧ CCapTableAt t ∧ HtParamsCarryAt t ∧
      WotsDpTableAt 0 t ∧ WotsDpTableAt 1 t ∧
      RegsPreserved cinitClob s t ∧
      MemEqOutside (cinitMem (s.getReg .x2)) s t := by
  obtain ⟨hsp_lo, hsp_hi, hsp_al⟩ := hsp
  have hs16 : s.getReg .x2 + 18446744073709551600#64 = s.getReg .x2 - 16#64 := by
    rw [BitVec.sub_eq_add_neg]; congr 1
  have hsp16_nat : (s.getReg .x2 - 16#64).toNat = (s.getReg .x2).toNat - 16 := by
    rw [BitVec.toNat_sub, show (16#64 : Word).toNat = 16 by decide]; omega
  have hav16 : accessValid (s.getReg .x2 - 16#64) 8 = true := by
    apply accessValid_of_nat _ 8
    · rw [hsp16_nat]; unfold SEL_LO at hsp_hi; unfold MEMORY_BYTES; omega
    · rw [hsp16_nat]; omega
  -- 1. prologue (words 0, 1)
  have hobl0 : cinSymProl.res.obligs s := by
    simp only [Result.obligs, cinSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true, true_and, hs16]
    exact hav16
  have hst0 := symRun_reloc cinSymProl cinIndepProl hProl s hpc hobl0
  set s1 := cinSymProl.res.st.toState s (cinSymProl.res.pc.eval s + (base - 0x1000#64)) with hs1_def
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s1, SymState.toState_pc, cinSymProl.res, E.eval, BinOp.eval]
    exact bv_reloc_pc0 base 8#64
  have hs1_reg : RegsPreserved [.x2] s s1 := SymState.regsPreserved cinPresProl s _
  have hs1_sp : s1.getReg .x2 = s.getReg .x2 - 16#64 := by
    simp only [s1, SymState.toState_getReg, cinSymProl.res, RegFile.get, E.eval, BinOp.eval]
    exact hs16
  have hs1_fr : MemEqOutside [((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv b hb heq
    simp only [cinSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hs16] at heq
    have h1 := hb _ (List.mem_singleton_self _)
    subst heq; rw [hsp16_nat] at h1; dsimp only at h1; omega
  have hs1_mem : ∀ a : Word, (a.toNat < (s.getReg .x2).toNat - 16 ∨ (s.getReg .x2).toNat ≤ a.toNat) →
      s1.getMem a = s.getMem a := fun a ha =>
    hs1_fr a (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact ha)
  have hs1_ra : s1.getMem (s.getReg .x2 - 16#64) = s.getReg .x1 := by
    simp only [s1, SymState.toState_getMem, cinSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, hs16]
    simp
  -- 2. `jal bgs_build_dp` (word 2) and the call
  have hst1 := hJ0 s1 hs1_pc
  set s2 := (s1.setReg .x1 (base + BitVec.ofNat 64 (4 * 3))).setPC bdpPc with hs2_def
  have hs2_pc : s2.pc = bdpPc := by rw [hs2_def]; try rfl
  have hm12 : ∀ a : Word, s2.getMem a = s1.getMem a := fun a => by rw [hs2_def]; exact jal_getMem _ _ _ _
  have hs2_ra : s2.getReg .x1 = base + BitVec.ofNat 64 (4 * 3) := by rw [hs2_def]; exact jal_getReg_x1 _ _ _
  have j0 : RegsPreserved [.x1] s1 s2 := by rw [hs2_def]; exact jal_regsPreserved _ _ _
  have hccap2 : CCapTableAt s2 := hccap.of_frame (fun a ha => by
    rw [hm12]; apply hs1_mem; left; rw [ha]; omega)
  obtain ⟨kb, cb, s3, hkb, hcb, hst2, hs3_pc, hP3, hs3_reg, hs3_mem⟩ := hbdp s2 hs2_pc hccap2
  have hs3_pc' : s3.pc = base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc, hs2_ra, hal3]
  have hm23 : ∀ a : Word, (a.toNat < 0x1400 ∨ 0x1600 ≤ a.toNat) → s3.getMem a = s2.getMem a :=
    fun a ha => hs3_mem a (by intro r hr; simp only [cinitBdpMem, List.mem_singleton] at hr; subst hr; exact ha)
  -- 3. the rank fields (words 3 .. 63, `a0 = 0` at the end)
  have hst3 := symRun_reloc cinSymSt cinIndepSt hSt s3 hs3_pc' (cinOblSt s3)
  set s4 := cinSymSt.res.st.toState s3
    (cinSymSt.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64)) with hs4_def
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 64) := by
    simp only [s4, SymState.toState_pc, cinSymSt.res, E.eval, BinOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) 244#64
  have hs4_reg : RegsPreserved [.x5, .x6, .x7, .x10] s3 s4 := SymState.regsPreserved cinPresSt s3 _
  have hs4_a0 : s4.getReg .x10 = 0#64 := by
    simp [s4, SymState.toState_getReg, cinSymSt.res, RegFile.get, E.eval, BinOp.eval]
  have hs4_rank : HtRankParamsAt s4 := cinStRank s3 _
  have hm34 : ∀ a : Word, (∀ r ∈ cinitRankMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → s4.getMem a = s3.getMem a :=
    fun a ha => cinStOut s3 _ a ha
  have hrank_out : ∀ a : Word, (a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) →
      ∀ r ∈ cinitRankMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
    intro a ha r hr
    simp only [cinitRankMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  -- 4. `jal wots_build_dp` (word 64), `wots_build_dp(0)`
  have hst4 := hJ1 s4 hs4_pc
  set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 65))).setPC wbdPc with hs5_def
  have hs5_pc : s5.pc = wbdPc := by rw [hs5_def]; try rfl
  have hm45 : ∀ a : Word, s5.getMem a = s4.getMem a := fun a => by rw [hs5_def]; exact jal_getMem _ _ _ _
  have hs5_ra : s5.getReg .x1 = base + BitVec.ofNat 64 (4 * 65) := by rw [hs5_def]; exact jal_getReg_x1 _ _ _
  have j1 : RegsPreserved [.x1] s4 s5 := by rw [hs5_def]; exact jal_regsPreserved _ _ _
  have hs5_a0 : s5.getReg .x10 = BitVec.ofNat 64 0 := by
    rw [hs5_def, jal_getReg_ne _ _ _ .x10 (by decide)]; exact hs4_a0
  have hs5_sp : s5.getReg .x2 = s.getReg .x2 - 16#64 := by
    rw [hs5_def, jal_getReg_ne _ _ _ .x2 (by decide), hs4_reg .x2 (by decide), hs3_reg .x2 (by decide),
      hs2_def, jal_getReg_ne _ _ _ .x2 (by decide), hs1_sp]
  have hsp5 : SpWotsOk (s5.getReg .x2) := by
    unfold SpWotsOk; rw [hs5_sp, hsp16_nat]
    exact ⟨by omega, by omega, by omega⟩
  -- memory from `s` to `s5`
  have hm05 : ∀ a : Word, (a.toNat < (s.getReg .x2).toNat - 16 ∨ (s.getReg .x2).toNat ≤ a.toNat) →
      (a.toNat < 0x1400 ∨ 0x1600 ≤ a.toNat) → (∀ r ∈ cinitRankMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
      s5.getMem a = s.getMem a := by
    intro a h1 h2 h3
    rw [hm45, hm34 a h3, hm23 a h2, hm12, hs1_mem a h1]
  have hz0' : WotsDpZeroed 0 s5 := by
    intro a h1 h2 h3
    simp [wotsGrpDpBase, wotsGrpEnd] at h1 h2
    rw [hm05 a (by omega) (by omega) (hrank_out a (by omega))]
    exact hz0 a (by simp [wotsGrpDpBase]; omega) (by simp [wotsGrpEnd]; omega) h3
  obtain ⟨k0, c0, s6, hk0, hc0, hst5, hs6_pc, hdp6, hs6_reg, hs6_mem⟩ :=
    wotsBuildDp_spec hWbd 0 (by decide) s5 hs5_pc hs5_a0 hsp5 hz0'
  have hs6_pc' : s6.pc = base + BitVec.ofNat 64 (4 * 65) := by
    rw [hs6_pc, hs5_ra, hal65]
  have hl0 : wotsBuildDpMem 0 (s5.getReg .x2) =
      [(0x40000, 0x4f060), ((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat - 16)] := by
    rw [hs5_sp]; unfold wotsBuildDpMem; rw [hsp16_nat]
    simp [wotsGrpDpBase, wotsGrpEnd] <;> omega
  have hm56 : ∀ a : Word, (a.toNat < 0x40000 ∨ 0x4f060 ≤ a.toNat) →
      (a.toNat < (s.getReg .x2).toNat - 64 ∨ (s.getReg .x2).toNat - 16 ≤ a.toNat) →
      s6.getMem a = s5.getMem a := by
    intro a h1 h2
    rw [hl0] at hs6_mem
    apply hs6_mem a
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  -- 5. `li a0, 1` (word 65), `jal wots_build_dp` (word 66), `wots_build_dp(1)`
  have hst6 := symRun_reloc cinSymA1 cinIndepA1 hA1 s6 hs6_pc' trivial
  set s7 := cinSymA1.res.st.toState s6
    (cinSymA1.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 65) - 0x1000#64)) with hs7_def
  have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 66) := by
    simp only [s7, SymState.toState_pc, cinSymA1.res, E.eval, BinOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 65)) 4#64
  have hs7_reg : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved cinPresA1 s6 _
  have hs7_a0 : s7.getReg .x10 = 1#64 := by
    simp [s7, SymState.toState_getReg, cinSymA1.res, RegFile.get, E.eval, BinOp.eval]
  have hm67 : ∀ a : Word, s7.getMem a = s6.getMem a := SymState.memEq_of_nil cinMemNilA1 s6 _
  have hst7 := hJ2 s7 hs7_pc
  set s8 := (s7.setReg .x1 (base + BitVec.ofNat 64 (4 * 67))).setPC wbdPc with hs8_def
  have hs8_pc : s8.pc = wbdPc := by rw [hs8_def]; try rfl
  have hm78 : ∀ a : Word, s8.getMem a = s7.getMem a := fun a => by rw [hs8_def]; exact jal_getMem _ _ _ _
  have hs8_ra : s8.getReg .x1 = base + BitVec.ofNat 64 (4 * 67) := by rw [hs8_def]; exact jal_getReg_x1 _ _ _
  have j2 : RegsPreserved [.x1] s7 s8 := by rw [hs8_def]; exact jal_regsPreserved _ _ _
  have hs8_a0 : s8.getReg .x10 = BitVec.ofNat 64 1 := by
    rw [hs8_def, jal_getReg_ne _ _ _ .x10 (by decide)]; exact hs7_a0
  have hs8_sp : s8.getReg .x2 = s.getReg .x2 - 16#64 := by
    rw [hs8_def, jal_getReg_ne _ _ _ .x2 (by decide), hs7_reg .x2 (by decide), hs6_reg .x2 (by decide), hs5_sp]
  have hsp8 : SpWotsOk (s8.getReg .x2) := by rw [hs8_sp, ← hs5_sp]; exact hsp5
  have hz1' : WotsDpZeroed 1 s8 := by
    intro a h1 h2 h3
    simp [wotsGrpDpBase, wotsGrpEnd] at h1 h2
    rw [hm78, hm67, hm56 a (by omega) (by omega), hm05 a (by omega) (by omega) (hrank_out a (by omega))]
    exact hz1 a (by simp [wotsGrpDpBase]; omega) (by simp [wotsGrpEnd]; omega) h3
  obtain ⟨k1, c1, s9, hk1, hc1, hst8, hs9_pc, hdp9, hs9_reg, hs9_mem⟩ :=
    wotsBuildDp_spec hWbd 1 (by decide) s8 hs8_pc hs8_a0 hsp8 hz1'
  have hs9_pc' : s9.pc = base + BitVec.ofNat 64 (4 * 67) := by
    rw [hs9_pc, hs8_ra, hal67]
  have hl1 : wotsBuildDpMem 1 (s8.getReg .x2) =
      [(0x50000, 0x5ccb0), ((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat - 16)] := by
    rw [hs8_sp]; unfold wotsBuildDpMem; rw [hsp16_nat]
    simp [wotsGrpDpBase, wotsGrpEnd] <;> omega
  have hm89 : ∀ a : Word, (a.toNat < 0x50000 ∨ 0x5ccb0 ≤ a.toNat) →
      (a.toNat < (s.getReg .x2).toNat - 64 ∨ (s.getReg .x2).toNat - 16 ≤ a.toNat) →
      s9.getMem a = s8.getMem a := by
    intro a h1 h2
    rw [hl1] at hs9_mem
    apply hs9_mem a
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  have hs9_sp : s9.getReg .x2 = s.getReg .x2 - 16#64 := by
    rw [hs9_reg .x2 (by decide), hs8_sp]
  -- 6. epilogue (words 67, 68) and `ret` (word 69)
  have hobl9 : cinSymEp.res.obligs s9 := by
    simp only [Result.obligs, cinSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true, true_and, hs9_sp]
    exact hav16
  have hst9 := symRun_reloc cinSymEp cinIndepEp hEp s9 hs9_pc' hobl9
  set s10 := cinSymEp.res.st.toState s9
    (cinSymEp.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 67) - 0x1000#64)) with hs10_def
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 69) + BitVec.ofNat 64 (4 * 0) := by
    simp only [s10, SymState.toState_pc, cinSymEp.res, E.eval, BinOp.eval]
    rw [show BitVec.ofNat 64 (4 * 0) = (0#64 : Word) from rfl, BitVec.add_zero]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 67)) 8#64
  have hm910 : ∀ a : Word, s10.getMem a = s9.getMem a := SymState.memEq_of_nil cinMemNilEp s9 _
  have hs10_reg : RegsPreserved [.x1, .x2] s9 s10 := SymState.regsPreserved cinPresEp s9 _
  -- the saved `ra` survives to `s9`
  have hra9 : s9.getMem (s.getReg .x2 - 16#64) = s.getReg .x1 := by
    have hA := hsp16_nat
    rw [hm89 (s.getReg .x2 - 16#64) (by rw [hA]; omega) (by rw [hA]; omega), hm78, hm67,
      hm56 (s.getReg .x2 - 16#64) (by rw [hA]; omega) (by rw [hA]; omega), hm45,
      hm34 (s.getReg .x2 - 16#64) (hrank_out _ (by rw [hA]; omega)),
      hm23 (s.getReg .x2 - 16#64) (by rw [hA]; omega), hm12, hs1_ra]
  have hs10_ra : s10.getReg .x1 = s.getReg .x1 := by
    simp only [s10, SymState.toState_getReg, cinSymEp.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval,
      BitVec.add_zero, hs9_sp]
    simpa using hra9
  have hs10_sp : s10.getReg .x2 = s.getReg .x2 := by
    simp only [s10, SymState.toState_getReg, cinSymEp.res, RegFile.get, E.eval, BinOp.eval, hs9_sp]
    rw [BitVec.sub_add_cancel]
  have hstR := Steps.of_ret hRet 0 cinRetCode s10 hs10_pc
  set t := s10.setPC (s10.getReg .x1 &&& ~~~1#64) with ht_def
  have hmt : ∀ a : Word, t.getMem a = s9.getMem a := fun a => by
    rw [ht_def, MachineState.getMem_setPC, hm910]
  -- registers
  have r2 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s2 := hs1_reg.trans j0 (by decide) (by decide)
  have r3 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s3 := r2.trans hs3_reg (fun _ h => h) (by decide)
  have r4 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s4 := r3.trans hs4_reg (fun _ h => h) (by decide)
  have r5 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s5 := r4.trans j1 (fun _ h => h) (by decide)
  have r6 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s6 := r5.trans hs6_reg (fun _ h => h) (by decide)
  have r7 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s7 := r6.trans hs7_reg (fun _ h => h) (by decide)
  have r8 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s8 := r7.trans j2 (fun _ h => h) (by decide)
  have r9 : RegsPreserved (cinitClob ++ [.x1, .x2]) s s9 := r8.trans hs9_reg (fun _ h => h) (by decide)
  have hregT : RegsPreserved cinitClob s t := by
    intro r hr
    rw [ht_def, MachineState.getReg_setPC]
    by_cases h1 : r = .x1
    · subst h1; exact hs10_ra
    by_cases h2 : r = .x2
    · subst h2; exact hs10_sp
    rw [hs10_reg r (by simp [h1, h2])]
    exact r9 r (by simp [List.mem_append, hr, h1, h2])
  -- memory facts
  have hmemT : MemEqOutside (cinitMem (s.getReg .x2)) s t := by
    intro a ha
    have h1 := ha (0x1400, 0x1600) (by simp [cinitMem])
    have h2 := ha (0x2c00, 0x2e00) (by simp [cinitMem])
    have h3 := ha (0x40000, 0x4f060) (by simp [cinitMem])
    have h4 := ha (0x50000, 0x5ccb0) (by simp [cinitMem])
    have h5 := ha ((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat) (by simp [cinitMem])
    dsimp only at h1 h2 h3 h4 h5
    rw [hmt, hm89 a h4 (by omega), hm78, hm67, hm56 a h3 (by omega),
      hm05 a (by omega) h1 (hrank_out a h2)]
  have hframeT : ∀ a : Word, 0x1300 ≤ a.toNat → a.toNat < 0x2e00 →
      t.getMem a = s4.getMem a := by
    intro a h1 h2
    rw [hmt, hm89 a (by omega) (by omega), hm78, hm67, hm56 a (by omega) (by omega), hm45]
  have e0s : cinSymProl.res.steps = 2 := rfl
  have e1s : cinSymSt.res.steps = 61 := rfl
  have e2s : cinSymA1.res.steps = 1 := rfl
  have e3s : cinSymEp.res.steps = 2 := rfl
  have e0c : cinSymProl.res.cycles = 2 := rfl
  have e1c : cinSymSt.res.cycles = 67 := rfl
  have e2c : cinSymA1.res.cycles = 1 := rfl
  have e3c : cinSymEp.res.cycles = 2 := rfl
  refine ⟨_, _, t, ?_, ?_, Steps.of_eq ((((((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans
      hst5).trans hst6).trans hst7).trans hst8).trans hst9).trans hstR) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, hregT,
      hmemT⟩
  · rw [e0s, e1s, e2s, e3s]; unfold CINIT_STEPS; omega
  · rw [e0c, e1c, e2c, e3c]; unfold CINIT_CYCLES; omega
  · show s10.getReg .x1 &&& ~~~1#64 = _
    rw [hs10_ra]
  · -- `P` from `s3`
    apply hP s3 t hP3
    intro a h1 h2
    rw [hframeT a (by omega) (by omega), hm34 a (hrank_out a (by omega))]
  · -- `C_CAP`
    exact hccap.of_frame (fun a ha => by
      rw [hframeT a (by omega) (by omega), hm34 a (hrank_out a (by omega)), hm23 a (by omega), hm12,
        hs1_mem a (by left; rw [ha]; omega)])
  · refine ⟨?_, ?_⟩
    · exact (HtParamsTableAt.keep hht).of_frame (fun a h1 h2 h3 => by
        rw [hframeT a (by omega) h2, hm34 a h3, hm23 a (by omega), hm12, hs1_mem a (by left; omega)])
    · exact hs4_rank.of_frame (fun a h1 h2 => hframeT a (by omega) h2)
  · -- table 0 from `s6`
    exact hdp6.of_getMem_eq (fun a h1 h2 => by
      simp [wotsGrpDpBase, wotsGrpEnd] at h1 h2
      rw [hmt, hm89 a (by omega) (by omega), hm78, hm67])
  · -- table 1 from `s9`
    exact hdp9.of_getMem_eq (fun a _ _ => hmt a)

set_option maxRecDepth 100000 in
/-- `cinit` in `signImage`. The callee `bgs_build_dp` is the hypothesis `hbdp` (instantiate it with
    `CodebookHelpers.bgsBuildDp_spec codeAt_bgsBuildDp_sign`, `P := BgsDpTableAt`, `K = C = 11103`). -/
theorem cinit_spec_sign (P : MachineState → Prop) (K C : Nat)
    (hbdp : ∀ s1 : MachineState, s1.pc = AutoLayout.SG_PC_bgs_build_dp → CCapTableAt s1 →
      ∃ (k c : Nat) (t : MachineState), k ≤ K ∧ c ≤ C ∧ Steps signImage s1 k c t ∧
        t.pc = s1.getReg .x1 &&& ~~~1#64 ∧ P t ∧
        RegsPreserved cinitBdpClob s1 t ∧ MemEqOutside cinitBdpMem s1 t)
    (hP : ∀ u v : MachineState, P u →
      (∀ a : Word, 0x1400 ≤ a.toNat → a.toNat < 0x1600 → v.getMem a = u.getMem a) → P v)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_cinit)
    (hccap : CCapTableAt s) (hht : HtParamsTableAt s) (hsp : SpCinitOk (s.getReg .x2))
    (hz0 : WotsDpZeroed 0 s) (hz1 : WotsDpZeroed 1 s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ K + CINIT_STEPS ∧ c ≤ C + CINIT_CYCLES ∧
      Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      P t ∧ CCapTableAt t ∧ HtParamsCarryAt t ∧
      WotsDpTableAt 0 t ∧ WotsDpTableAt 1 t ∧
      RegsPreserved cinitClob s t ∧
      MemEqOutside (cinitMem (s.getReg .x2)) s t :=
  cinit_core (base := AutoLayout.SG_PC_cinit) (bdpPc := AutoLayout.SG_PC_bgs_build_dp)
    (wbdPc := AutoLayout.SG_PC_wots_build_dp)
    (by simpa [cinBlkProl] using CodeAt.sub AutoLayout.codeAt_SG_cinit 0 2 (by decide))
    (CodeAt.sub AutoLayout.codeAt_SG_cinit 3 61 (by decide))
    (CodeAt.sub AutoLayout.codeAt_SG_cinit 65 1 (by decide))
    (CodeAt.sub AutoLayout.codeAt_SG_cinit 67 2 (by decide))
    (CodeAt.sub AutoLayout.codeAt_SG_cinit 69 1 (by decide))
    (fun u hu => Steps.of_jal_ra_code' AutoLayout.codeAt_SG_cinit 2 0xdadfe0ef#32 _ rfl rfl _ _
      (by decide) (by decide) u hu)
    (fun u hu => Steps.of_jal_ra_code' AutoLayout.codeAt_SG_cinit 64 0x27c000ef#32 _ rfl rfl _ _
      (by decide) (by decide) u hu)
    (fun u hu => Steps.of_jal_ra_code' AutoLayout.codeAt_SG_cinit 66 0x274000ef#32 _ rfl rfl _ _
      (by decide) (by decide) u hu)
    (by decide) (by decide) (by decide)
    codeAt_wotsBuildDp_sign P K C hbdp hP s hpc hccap hht hsp hz0 hz1

set_option maxRecDepth 100000 in
/-- `cinit` in `verifyImage` (same contract as `cinit_spec_sign`; `hbdp` from
    `CodebookHelpers.bgsBuildDp_spec codeAt_bgsBuildDp_verify`). -/
theorem cinit_spec_verify (P : MachineState → Prop) (K C : Nat)
    (hbdp : ∀ s1 : MachineState, s1.pc = AutoLayout.VR_PC_bgs_build_dp → CCapTableAt s1 →
      ∃ (k c : Nat) (t : MachineState), k ≤ K ∧ c ≤ C ∧ Steps verifyImage s1 k c t ∧
        t.pc = s1.getReg .x1 &&& ~~~1#64 ∧ P t ∧
        RegsPreserved cinitBdpClob s1 t ∧ MemEqOutside cinitBdpMem s1 t)
    (hP : ∀ u v : MachineState, P u →
      (∀ a : Word, 0x1400 ≤ a.toNat → a.toNat < 0x1600 → v.getMem a = u.getMem a) → P v)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_cinit)
    (hccap : CCapTableAt s) (hht : HtParamsTableAt s) (hsp : SpCinitOk (s.getReg .x2))
    (hz0 : WotsDpZeroed 0 s) (hz1 : WotsDpZeroed 1 s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ K + CINIT_STEPS ∧ c ≤ C + CINIT_CYCLES ∧
      Steps verifyImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      P t ∧ CCapTableAt t ∧ HtParamsCarryAt t ∧
      WotsDpTableAt 0 t ∧ WotsDpTableAt 1 t ∧
      RegsPreserved cinitClob s t ∧
      MemEqOutside (cinitMem (s.getReg .x2)) s t := by
  have hprol : CodeAt verifyImage AutoLayout.VR_PC_cinit cinBlkProl := by
    have h := CodeAt.sub AutoLayout.codeAt_VR_cinit 0 2 (by decide)
    rw [show (AutoLayout.VR_CODE_cinit.drop 0).take 2 = cinBlkProl from rfl] at h
    simpa using h
  have hst : CodeAt verifyImage (AutoLayout.VR_PC_cinit + BitVec.ofNat 64 (4 * 3)) cinBlkSt := by
    have h := CodeAt.sub AutoLayout.codeAt_VR_cinit 3 61 (by decide)
    rwa [show (AutoLayout.VR_CODE_cinit.drop 3).take 61 = cinBlkSt from rfl] at h
  have ha1 : CodeAt verifyImage (AutoLayout.VR_PC_cinit + BitVec.ofNat 64 (4 * 65)) cinBlkA1 := by
    have h := CodeAt.sub AutoLayout.codeAt_VR_cinit 65 1 (by decide)
    rwa [show (AutoLayout.VR_CODE_cinit.drop 65).take 1 = cinBlkA1 from rfl] at h
  have hep : CodeAt verifyImage (AutoLayout.VR_PC_cinit + BitVec.ofNat 64 (4 * 67)) cinBlkEp := by
    have h := CodeAt.sub AutoLayout.codeAt_VR_cinit 67 2 (by decide)
    rwa [show (AutoLayout.VR_CODE_cinit.drop 67).take 2 = cinBlkEp from rfl] at h
  have hret : CodeAt verifyImage (AutoLayout.VR_PC_cinit + BitVec.ofNat 64 (4 * 69)) cinBlkRet := by
    have h := CodeAt.sub AutoLayout.codeAt_VR_cinit 69 1 (by decide)
    rwa [show (AutoLayout.VR_CODE_cinit.drop 69).take 1 = cinBlkRet from rfl] at h
  exact cinit_core (base := AutoLayout.VR_PC_cinit) (bdpPc := AutoLayout.VR_PC_bgs_build_dp)
    (wbdPc := AutoLayout.VR_PC_wots_build_dp) hprol hst ha1 hep hret
    (fun u hu => Steps.of_jal_ra_code' AutoLayout.codeAt_VR_cinit 2 0xdecff0ef#32 _ rfl rfl _ _
      (by decide) (by decide) u hu)
    (fun u hu => Steps.of_jal_ra_code' AutoLayout.codeAt_VR_cinit 64 0x210000ef#32 _ rfl rfl _ _
      (by decide) (by decide) u hu)
    (fun u hu => Steps.of_jal_ra_code' AutoLayout.codeAt_VR_cinit 66 0x208000ef#32 _ rfl rfl _ _
      (by decide) (by decide) u hu)
    (by decide) (by decide) (by decide)
    codeAt_wotsBuildDp_verify P K C hbdp hP s hpc hccap hht hsp hz0 hz1

end Carry1Cinit


/-! ### `Nat.testBit` helpers (shared with `CodebookHelpers` / `SigMem`) -/

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

#print axioms ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.checkHwotsCarry_spec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.wotsBuildDp_spec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.divmod128_64_spec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.unrankHalf0_spec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.unrankHalf1_spec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.wotsUnrank_spec_sign
#print axioms ShrincsGolfCandidate.Bgs4.Machine.UnrankWots.wotsUnrank_spec_verify
#print axioms ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs.initTables_spec
#print axioms ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs.cinit_spec_sign
#print axioms ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs.cinit_spec_verify
