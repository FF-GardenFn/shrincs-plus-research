-- New file of the 2,831-byte entry (Apache 2.0); see the submission note.
import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

/-!
# Pilot expansion of the compact signature (`PilotExpand.lean`)

Part of the 2,831-byte pilot. Machine proof of `expand` (`0x28b0`, appended to the verify image),
reached from `vf_start[0]` (`jal ra, expand`, so `ra = 0x1004`):

```
expand:      lui t0, 1 ; addi t0, t0, -1185 ; addi t1, t0, -266     -- t0 = 0xb5f, t1 = 0xa55
expand_byte: lbu t2, -1(t0) ; sb t2, 0(t0) ; addi t0, t0, -1 ; bne t0, t1, expand_byte
             sb zero, 0(t0) ; jal zero, unpack_sig
```

266 backward copies `[p] := [p - 1]` for `p = 0xb5f .. 0xa56`, then `[0xa55] := 0`: the 2,831 input bytes at
`0x50` become `expandCompact C` read as the accepted 2,832-byte Wide buffer (a zero at Wide byte 2565). Each load
reads a byte that is still original (the copy runs downwards). No hash, no stack, `t0..t2` only;
exactly `3 + 4 * 266 + 2 = 1069` steps and cycles. The byte at `0xb5f` is not read before it is written.
-/

namespace ShrincsGolfCandidate.M167_2831.Machine.PilotExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Byte image after `j` remaining copies: the bytes in `(0xa55 + j, 0xb5f]` hold their left neighbour's
    original value; every other byte is original. -/
def ExpandBytes (s0 u : MachineState) (j : Nat) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 →
    u.getByte (BitVec.ofNat 64 a) =
      if 0xa55 + j < a ∧ a ≤ 0xb5f then s0.getByte (BitVec.ofNat 64 (a - 1)) else s0.getByte (BitVec.ofNat 64 a)

/-! ### Symbolic blocks (register-only parts) -/

private def pxSetup : List (BitVec 32) := CODE_VF_expand
shrincs_block pxSymSetup := symRun {} pxSetup 0x1000#64 6
private theorem pxIndepSetup : allPcIndep pxSetup = true := rfl
private theorem pxMemSetup   : pxSymSetup.res.st.mem = [] := rfl
private theorem pxPresSetup  : regFilePreserved [.x5, .x6] pxSymSetup.res.st.regs = true := rfl

private def pxStep : List (BitVec 32) := sliceCode CODE_VF_expand_byte 2 2
shrincs_block pxSymStep := symRun {} pxStep 0x1000#64 4
private theorem pxIndepStep : allPcIndep pxStep = true := rfl
private theorem pxMemStep   : pxSymStep.res.st.mem = [] := rfl
private theorem pxPresStep  : regFilePreserved [.x5] pxSymStep.res.st.regs = true := rfl

/-! ### Small helpers -/

private theorem getByte_setPC' (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := rfl
private theorem getByte_setReg' (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]
private theorem getReg_setByte'' (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl
private theorem pc_setPC'' (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

private theorem trunc_zext (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have h := b.isLt
  rw [Nat.mod_eq_of_lt (lt_trans h (by norm_num)), Nat.mod_eq_of_lt h]

private theorem bv_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro heq; have := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

private theorem accessValid_byte' {n : Nat} (hn : n < 0x1000000) :
    accessValid (BitVec.ofNat 64 n) 1 = true :=
  accessValid_of_nat (BitVec.ofNat 64 n) 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)

private theorem getByte_of_mem {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

/-! ### The copy loop -/

private theorem px_loop : ∀ (j : Nat) (s0 u : MachineState), 1 ≤ j → j ≤ 266 →
    u.pc = 0x28bc#64 →
    u.getReg .x5 = BitVec.ofNat 64 (0xa55 + j) → u.getReg .x6 = BitVec.ofNat 64 0xa55 →
    ExpandBytes s0 u j → MemEqOutside [(0xa50, 0xb60)] s0 u →
    ∃ t, Steps verifyImage u (4 * j) (4 * j) t ∧ t.pc = 0x28cc#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 0xa55 ∧
      RegsPreserved [.x5, .x7] u t ∧
      ExpandBytes s0 t 0 ∧ MemEqOutside [(0xa50, 0xb60)] s0 t := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro s0 u _ hj hpc hx5 hx6 hb hw
    -- `lbu t2, -1(t0)`
    have hf1 : fetch verifyImage u = some (.base (.LBU .x7 .x5 (-1#12))) := by
      rw [CodeAt.fetch_at codeAt_VF_expand_byte 0 0xfff2c383#32 (by decide) u (by rw [hpc]; rfl)]; rfl
    have haddr1 : u.getReg .x5 + signExtend12 (-1#12) = BitVec.ofNat 64 (0xa55 + j) := by
      rw [hx5, show signExtend12 (-1#12) = 0xffffffffffffffff#64 from rfl,
        show 0xa55 + (j + 1) = (0xa55 + j) + 1 by omega]
      exact bv_add_neg_one (by omega)
    have hval1 : accessValid (u.getReg .x5 + signExtend12 (-1#12)) 1 = true := by
      rw [haddr1]; exact accessValid_byte' (by omega)
    have hst1 := Steps.of_lbu hf1 hval1
    set u1 := (u.setReg .x7 ((u.getByte (u.getReg .x5 + signExtend12 (-1#12))).zeroExtend 64)).setPC
      (u.pc + 4#64) with hu1
    have hu1pc : u1.pc = 0x28c0#64 := by rw [hu1, pc_setPC'', hpc]; rfl
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (0xa55 + (j + 1)) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 0xa55 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hu1_7 : u1.getReg .x7 = (s0.getByte (BitVec.ofNat 64 (0xa55 + j))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1,
        hb (0xa55 + j) (by omega), if_neg (by omega)]
    have hreg1 : RegsPreserved [.x7] u u1 := fun r hr => by
      have hne : Reg.x7 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hmem1 : ∀ a, u1.getMem a = u.getMem a := fun a => by
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- `sb t2, 0(t0)`
    have hf2 : fetch verifyImage u1 = some (.base (.SB .x5 .x7 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_expand_byte 1 0x00728023#32 (by decide) u1 (by rw [hu1pc]; rfl)]; rfl
    have haddr2 : u1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (0xa55 + (j + 1)) := by
      rw [hu1_5]; simp [signExtend12]
    have hval2 : accessValid (u1.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr2]; exact accessValid_byte' (by omega)
    have hst2 := Steps.of_sb hf2 hval2
    set u2 := (u1.setByte (u1.getReg .x5 + signExtend12 0#12) ((u1.getReg .x7).truncate 8)).setPC
      (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = 0x28c4#64 := by rw [hu2, pc_setPC'', hu1pc]; rfl
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (0xa55 + (j + 1)) := by
      rw [hu2, MachineState.getReg_setPC, getReg_setByte'', hu1_5]
    have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 0xa55 := by
      rw [hu2, MachineState.getReg_setPC, getReg_setByte'', hu1_6]
    have hreg2 : RegsPreserved [] u1 u2 := fun r _ => by
      rw [hu2, MachineState.getReg_setPC, getReg_setByte'']
    -- `addi t0, t0, -1 ; bne t0, t1, expand_byte`
    have hsubS : CodeAt verifyImage 0x28c4#64 pxStep := CodeAt.sub codeAt_VF_expand_byte 2 2 (by decide)
    have hst3 := symRun_reloc pxSymStep pxIndepStep hsubS u2 hu2pc
      (by simp [Result.obligs, pxSymStep.res, Oblig.all])
    set u3 := pxSymStep.res.st.toState u2 (pxSymStep.res.pc.eval u2 + (0x28c4#64 - 0x1000#64)) with hu3
    have hreg3 : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved pxPresStep u2 _
    have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil pxMemStep u2 _
    have hadd : BitVec.ofNat 64 (0xa55 + (j + 1)) + 18446744073709551615#64 = BitVec.ofNat 64 (0xa55 + j) := by
      rw [show 0xa55 + (j + 1) = (0xa55 + j) + 1 by omega]; exact bv_add_neg_one (by omega)
    have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (0xa55 + j) := by
      simp only [hu3, SymState.toState_getReg, pxSymStep.res, RegFile.get, E.eval, BinOp.eval, hu2_5, hadd]
    have hu3_6 : u3.getReg .x6 = BitVec.ofNat 64 0xa55 := by rw [hreg3 .x6 (by decide), hu2_6]
    have hregAll : RegsPreserved [.x5, .x7] u u3 :=
      ((hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hb3 : ExpandBytes s0 u3 j := by
      intro a ha
      rw [getByte_of_mem hmem3, hu2, getByte_setPC', haddr2]
      by_cases hA : a = 0xa55 + (j + 1)
      · subst hA
        rw [getByte_setByte_eq, hu1_7, trunc_zext, if_pos ⟨by omega, by omega⟩]
        congr 2
      · rw [getByte_setByte_ne _ _ _ _ (bv_ofNat_ne ha (by omega) hA), hu1, getByte_setPC', getByte_setReg',
          hb a ha]
        by_cases hc : 0xa55 + j < a ∧ a ≤ 0xb5f
        · rw [if_pos (by omega), if_pos hc]
        · rw [if_neg (by omega), if_neg hc]
    have hw3 : MemEqOutside [(0xa50, 0xb60)] s0 u3 := fun w hw' => by
      have h0 := hw' _ List.mem_cons_self
      simp only at h0
      rw [hmem3, hu2, MachineState.getMem_setPC, haddr2,
        getMem_setByte_ne _ _ _ _ (by
          intro heq; have := congrArg BitVec.toNat heq
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at this
          omega),
        hmem1]
      exact hw w hw'
    have hst123 : Steps verifyImage u 4 4 u3 :=
      Steps.of_eq ((hst1.trans hst2).trans hst3) (by simp [pxSymStep.res]) (by simp [pxSymStep.res])
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      have hu3pc : u3.pc = 0x28cc#64 := by
        simp only [hu3, SymState.toState_pc, pxSymStep.res, E.eval, BinOp.eval, CmpOp.eval, hu2_5, hu2_6, hadd]
        decide
      exact ⟨u3, by simpa using hst123, hu3pc, by simpa using hu3_5, hregAll, hb3, hw3⟩
    · have hne : (BitVec.ofNat 64 (0xa55 + j) != BitVec.ofNat 64 0xa55) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact bv_ofNat_ne (by omega) (by omega) (by omega)
      have hu3pc : u3.pc = 0x28bc#64 := by
        simp only [hu3, SymState.toState_pc, pxSymStep.res, E.eval, BinOp.eval, CmpOp.eval, hu2_5, hu2_6, hadd,
          hne, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht5, hregT, hbT, hwT⟩ :=
        ih s0 u3 hjpos (by omega) hu3pc hu3_5 hu3_6 hb3 hw3
      exact ⟨t, Steps.of_eq (hst123.trans hstT) (by omega) (by omega), htpc, ht5,
        hregAll.trans hregT (fun _ h => h) (fun _ h => h), hbT, hwT⟩

/-! ### Whole `expand` routine -/

/-- `expand` (`0x28b0`) turns the 2,831 compact input bytes at `0x50` into the Wide buffer
    `expandCompact C` (2,832 bytes) and jumps to `unpack_sig` (`0x1ccc`) with every register but
    `t0..t2` unchanged (in particular `ra = 0x1004`, `sp`). Memory changes only in the words
    `[0xa50, 0xb60)`. Exactly 1,069 steps and cycles, no hash. -/
theorem vf_expand_spec (C : CompactSig) (s : MachineState)
    (hpc : s.pc = 0x28b0#64) (hraw : readBuffer s 80 S_BYTES = C) :
    ∃ t, Steps verifyImage s 1069 1069 t ∧ t.pc = 0x1ccc#64 ∧
      readBuffer t 80 WIDE_BYTES = expandCompact C ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ MemEqOutside [(0xa50, 0xb60)] s t := by
  -- setup `t0 = 0xb5f`, `t1 = 0xa55`
  have hstS := symRun_reloc pxSymSetup pxIndepSetup codeAt_VF_expand s hpc
    (by simp [Result.obligs, pxSymSetup.res, Oblig.all])
  set u0 := pxSymSetup.res.st.toState s (pxSymSetup.res.pc.eval s + (0x28b0#64 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = 0x28bc#64 := by
    simp only [hu0, SymState.toState_pc, pxSymSetup.res, E.eval] <;> decide
  have hu0_5 : u0.getReg .x5 = BitVec.ofNat 64 (0xa55 + 266) := by
    simp only [hu0, SymState.toState_getReg, pxSymSetup.res, RegFile.get, E.eval] <;> decide
  have hu0_6 : u0.getReg .x6 = BitVec.ofNat 64 0xa55 := by
    simp only [hu0, SymState.toState_getReg, pxSymSetup.res, RegFile.get, E.eval] <;> decide
  have hreg0 : RegsPreserved [.x5, .x6] s u0 := SymState.regsPreserved pxPresSetup s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil pxMemSetup s _
  have hb0 : ExpandBytes s u0 266 := by
    intro a ha
    rw [getByte_of_mem hmem0, if_neg (by omega)]
  have hw0 : MemEqOutside [(0xa50, 0xb60)] s u0 := fun a _ => hmem0 a
  obtain ⟨uL, hstL, huLpc, huL5, hregL, hbL, hwL⟩ :=
    px_loop 266 s u0 (by decide) le_rfl hu0pc hu0_5 hu0_6 hb0 hw0
  -- `sb zero, 0(t0)` at `0xa55`
  have hf4 : fetch verifyImage uL = some (.base (.SB .x5 .x0 0#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_expand_byte 4 0x00028023#32 (by decide) uL (by rw [huLpc]; rfl)]; rfl
  have haddr4 : uL.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 0xa55 := by
    rw [huL5]; simp [signExtend12]
  have hval4 : accessValid (uL.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [haddr4]; exact accessValid_byte' (by omega)
  have hst4 := Steps.of_sb hf4 hval4
  set u4 := (uL.setByte (uL.getReg .x5 + signExtend12 0#12) ((uL.getReg .x0).truncate 8)).setPC
    (uL.pc + 4#64) with hu4
  have hu4pc : u4.pc = 0x28d0#64 := by rw [hu4, pc_setPC'', huLpc]; rfl
  -- `jal zero, unpack_sig`
  have hf5 : fetch verifyImage u4 = some (.base (.JAL .x0 (-3076#21))) := by
    rw [CodeAt.fetch_at codeAt_VF_expand_byte 5 0xbfcff06f#32 (by decide) u4 (by rw [hu4pc]; rfl)]; rfl
  have hst5 := Steps.of_j hf5
  set t := u4.setPC (u4.pc + signExtend21 (-3076#21)) with ht
  have htpc : t.pc = 0x1ccc#64 := by rw [ht, pc_setPC'', hu4pc]; decide
  have hzero8 : (uL.getReg .x0).truncate 8 = 0#8 := by
    have : uL.getReg .x0 = 0#64 := by
      simp [MachineState.getReg]
    rw [this]; rfl
  have hfinal : ∀ a : Nat, a < 2 ^ 64 →
      t.getByte (BitVec.ofNat 64 a) =
        if a = 0xa55 then 0#8
        else if 0xa55 < a ∧ a ≤ 0xb5f then s.getByte (BitVec.ofNat 64 (a - 1))
        else s.getByte (BitVec.ofNat 64 a) := by
    intro a ha
    rw [ht, getByte_setPC', hu4, getByte_setPC', haddr4, hzero8]
    by_cases hA : a = 0xa55
    · subst hA; rw [getByte_setByte_eq, if_pos rfl]
    · rw [getByte_setByte_ne _ _ _ _ (bv_ofNat_ne ha (by omega) hA), hbL a ha, if_neg hA]
  have hmemT : ∀ w : Word, (w.toNat < 0xa50 ∨ 0xb60 ≤ w.toNat) → t.getMem w = s.getMem w := by
    intro w hw'
    rw [ht, MachineState.getMem_setPC, hu4, MachineState.getMem_setPC, haddr4,
      getMem_setByte_ne _ _ _ _ (by
        intro heq; have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at this
        omega)]
    exact hwL w (fun r hr => by simp at hr; subst hr; exact hw')
  refine ⟨t, ?_, htpc, ?_, ?_, ?_⟩
  · exact Steps.of_eq (((hstS.trans hstL).trans hst4).trans hst5) (by simp [pxSymSetup.res]) (by simp [pxSymSetup.res])
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hiW : i < 22656 := hi
    have hC : ∀ k, k < 8 * S_BYTES →
        C.getLsbD k = (s.getByte (BitVec.ofNat 64 (80 + k / 8))).getLsbD (k % 8) := fun k hk => by
      rw [← hraw, readBuffer_getLsbD s 80 S_BYTES k hk]
    rw [readBuffer_getLsbD t 80 WIDE_BYTES i hi, expandCompact_getLsbD _ _ hi,
      hfinal _ (by omega), show BIT_OFF_R1 = 20520 from rfl]
    by_cases h1 : i < 20520
    · rw [if_neg (by omega), if_neg (by omega), if_pos h1, hC i (by change i < 22648; omega)]
    · by_cases h2 : i < 20520 + 8
      · rw [if_pos (by omega), if_neg h1, if_pos h2]
        simp
      · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_neg h2, hC (i - 8) (by change i - 8 < 22648; omega),
          show 80 + i / 8 - 1 = 80 + (i - 8) / 8 by omega, show i % 8 = (i - 8) % 8 by omega]
  · intro r hr
    have hr5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have hr6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have hr7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    rw [ht, MachineState.getReg_setPC, hu4, MachineState.getReg_setPC, getReg_setByte'',
      hregL r (by simp [hr5, hr7]), hreg0 r (by simp [hr5, hr6])]
  · intro w hw'
    have h0 := hw' _ List.mem_cons_self
    simp only at h0
    exact hmemT w h0

end ShrincsGolfCandidate.M167_2831.Machine.PilotExpand
