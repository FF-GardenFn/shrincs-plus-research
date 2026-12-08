-- New file of the 2,831-byte entry (Apache 2.0); see the submission note.
import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# Pilot (2,831 B): the signer's in-place compaction (`compact`, SG `0x355c`)

After the accepted Wide packer has written the 2,832-byte buffer at `0x50`, the appended loop

    lui t0, 1 ; addi t0, t0, -1451 ; addi t1, t0, 266          (t0 = 0xa55, t1 = 0xb5f)
    compact_byte: lbu t2, 1(t0) ; sb t2, 0(t0) ; addi t0, t0, 1 ; bne t0, t1, compact_byte

copies `[p] := [p+1]` for `p = 0xa55 .. 0xb5e` (266 bytes, forward, so every source byte is read
before it is overwritten). `compact_spec`: exactly `3 + 4 * 266` steps and cycles, only `t0..t2`
change, only bytes in `[0xa55, 0xb5f)` change (words in `[0xa50, 0xb60)`), and compact byte `j`
is Wide byte `j` below 2,565 and Wide byte `j + 1` from there. `readBuffer_compact` turns this into
`readBuffer t 80 2831 = compactWide (readBuffer s 80 2832)`.
-/

namespace ShrincsGolfCandidate.M167_2831.Machine.PilotCompact

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Base

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def CODE_compact : List (BitVec 32) :=
  [0x000012b7#32, 0xa5528293#32, 0x10a28313#32, 0x0012c383#32, 0x00728023#32, 0x00128293#32,
   0xfe629ae3#32]

private def cSetup : List (BitVec 32) := CODE_compact.take 3
private def cNext  : List (BitVec 32) := (CODE_compact.drop 5).take 2

shrincs_block cSetupSym := symRun {} cSetup 0x1000#64 5
shrincs_block cNextSym  := symRun {} cNext  0x1000#64 4

private theorem cIndepSetup : allPcIndep cSetup = true := rfl
private theorem cIndepNext  : allPcIndep cNext  = true := rfl
private theorem cPresSetup : regFilePreserved [.x5, .x6] cSetupSym.res.st.regs = true := rfl
private theorem cPresNext  : regFilePreserved [.x5] cNextSym.res.st.regs = true := rfl
private theorem cMemSetup : cSetupSym.res.st.mem = [] := rfl
private theorem cMemNext  : cNextSym.res.st.mem = [] := rfl

private theorem codeAt_congr {image : Image} {pc pc' : Word} {code code' : List (BitVec 32)}
    (h : CodeAt image pc code) (hpc : pc = pc') (hcode : code = code') : CodeAt image pc' code' :=
  hpc ▸ hcode ▸ h

private theorem byte_valid {n : Nat} (hn : n < 0x1000000) : accessValid (BitVec.ofNat 64 n) 1 = true :=
  accessValid_of_nat (BitVec.ofNat 64 n) 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)

private theorem zext_trunc (b : BitVec 8) : ((b.zeroExtend 64 : Word).truncate 8 : BitVec 8) = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := b.isLt
  omega

private theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => h (by
  have := congrArg BitVec.toNat he
  rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

private theorem getByte_setPC' (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setPC]

private theorem getByte_setReg' (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]

/-- One iteration of `compact_byte` at `t0 = cur`. -/
private theorem cbyte_step {image : Image} {base : Word} (hcode : CodeAt image base (CODE_compact.drop 3))
    (hi cur : Nat) (hhi : hi < 0x1000) (hcur : cur < hi)
    (s : MachineState) (hpc : s.pc = base) (hx5 : s.getReg .x5 = BitVec.ofNat 64 cur)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 hi) :
    ∃ u, Steps image s 4 4 u ∧
      u.pc = (if cur + 1 < hi then base else base + 16#64) ∧
      u.getReg .x5 = BitVec.ofNat 64 (cur + 1) ∧ u.getReg .x6 = BitVec.ofNat 64 hi ∧
      RegsPreserved [.x5, .x7] s u ∧
      u.getByte (BitVec.ofNat 64 cur) = s.getByte (BitVec.ofNat 64 (cur + 1)) ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 cur → u.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 cur) → u.getMem wa = s.getMem wa) := by
  -- `lbu t2, 1(t0)`
  have hf0 : fetch image s = some (.base (.LBU .x7 .x5 1#12)) := by
    rw [CodeAt.fetch_at hcode 0 0x0012c383#32 rfl s (by rw [hpc]; simp)]; rfl
  have ha1 : s.getReg .x5 + signExtend12 1#12 = BitVec.ofNat 64 (cur + 1) := by
    rw [hx5, show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hst0 := Steps.of_lbu hf0 (by rw [ha1]; exact byte_valid (by omega))
  set u1 := (s.setReg .x7 ((s.getByte (s.getReg .x5 + signExtend12 1#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + 4#64 = _; rw [hpc]
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 cur := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
  have hu1_7 : u1.getReg .x7 = (s.getByte (BitVec.ofNat 64 (cur + 1))).zeroExtend 64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha1]
  -- `sb t2, 0(t0)`
  have hf1 : fetch image u1 = some (.base (.SB .x5 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 1 0x00728023#32 rfl u1 hu1pc]; rfl
  have ha0 : u1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 cur := by
    rw [hu1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst1 := Steps.of_sb hf1 (by rw [ha0]; exact byte_valid (by omega))
  set u2 := (u1.setByte (u1.getReg .x5 + signExtend12 0#12) ((u1.getReg .x7).truncate 8)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = base + 8#64 := by
    show u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 cur := by
    rw [hu2, MachineState.getReg_setPC]; exact hu1_5
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 hi := by
    rw [hu2, MachineState.getReg_setPC]
    show u1.getReg .x6 = _
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
  have hu2_byte : ∀ a, u2.getByte a =
      if a = BitVec.ofNat 64 cur then s.getByte (BitVec.ofNat 64 (cur + 1)) else s.getByte a := by
    intro a
    rw [hu2, getByte_setPC', ha0, hu1_7, zext_trunc]
    split_ifs with h
    · subst h; exact getByte_setByte_eq _ _ _
    · rw [getByte_setByte_ne _ _ _ _ h, hu1, getByte_setPC', getByte_setReg']
  have hu2_mem : ∀ wa, wa ≠ alignToDword (BitVec.ofNat 64 cur) → u2.getMem wa = s.getMem wa := by
    intro wa hwa
    rw [hu2, MachineState.getMem_setPC, ha0, getMem_setByte_ne _ _ _ _ hwa, hu1,
      MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `addi t0, t0, 1` and `bne t0, t1, compact_byte`
  have hsubN : CodeAt image (base + 8#64) cNext :=
    codeAt_congr (CodeAt.sub hcode 2 2 (by decide)) rfl rfl
  have hstN := symRun_reloc cNextSym cIndepNext hsubN u2 hu2pc (by trivial)
  set u3 := cNextSym.res.st.toState u2 (cNextSym.res.pc.eval u2 + ((base + 8#64) - 0x1000#64)) with hu3
  have hadd : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (cur + 1) := by
    rw [hu3, SymState.toState_getReg]; dsimp only [cNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu2_5, hadd]
  have hreg3 : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved cPresNext u2 _
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil cMemNext u2 _
  have hu3pc : u3.pc = (if cur + 1 < hi then base else base + 16#64) := by
    rw [hu3, SymState.toState_pc]
    by_cases hlt : cur + 1 < hi
    · have hne : BitVec.ofNat 64 (cur + 1) ≠ BitVec.ofNat 64 hi := ofNat_ne (by omega) (by omega) (by omega)
      rw [if_pos hlt]
      simp only [cNextSym.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5, hadd, hu2_6, bne_iff_ne, ne_eq, hne,
        not_false_eq_true, ↓reduceIte]
      have h := bv_reloc_off base 8#64 0xff8#64 0#64 (by decide)
      rw [BitVec.add_zero] at h; exact h
    · have heq : cur + 1 = hi := by omega
      rw [if_neg hlt]
      simp only [cNextSym.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5, hadd, hu2_6, heq, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base 8#64 _ 16#64 (by decide)
  refine ⟨u3, Steps.of_eq (hst0.trans (hst1.trans hstN)) rfl rfl, hu3pc, hu3_5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg3 .x6 (by decide), hu2_6]
  · intro r hr
    have hr5 : r ∉ [Reg.x5] := fun h => hr (by simp only [List.mem_singleton] at h; subst h; decide)
    have hr7 : Reg.x7 ≠ r := fun h => hr (by subst h; decide)
    rw [hreg3 r hr5, hu2, MachineState.getReg_setPC]
    show u1.getReg r = _
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr7]
  · unfold MachineState.getByte; rw [hmem3]
    have h := hu2_byte (BitVec.ofNat 64 cur); rw [if_pos rfl] at h
    unfold MachineState.getByte at h; exact h
  · intro a ha
    unfold MachineState.getByte; rw [hmem3]
    have h := hu2_byte a; rw [if_neg ha] at h
    unfold MachineState.getByte at h; exact h
  · intro wa hwa; rw [hmem3]; exact hu2_mem wa hwa

private theorem cbyte_loop {image : Image} {base : Word} (hcode : CodeAt image base (CODE_compact.drop 3))
    (hi : Nat) (hhi : hi < 0x1000) :
    ∀ (rem cur : Nat) (s : MachineState), cur + rem + 1 = hi →
      s.pc = base → s.getReg .x5 = BitVec.ofNat 64 cur → s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t, Steps image s (4 * (rem + 1)) (4 * (rem + 1)) t ∧ t.pc = base + 16#64 ∧
        RegsPreserved [.x5, .x7] s t ∧
        (∀ p, cur ≤ p → p < hi → t.getByte (BitVec.ofNat 64 p) = s.getByte (BitVec.ofNat 64 (p + 1))) ∧
        (∀ a : Word, (∀ p, cur ≤ p → p < hi → a ≠ BitVec.ofNat 64 p) → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, (∀ p, cur ≤ p → p < hi → wa ≠ alignToDword (BitVec.ofNat 64 p)) →
          t.getMem wa = s.getMem wa) := by
  intro rem
  induction rem with
  | zero =>
    intro cur s hcr hpc hx5 hx6
    obtain ⟨u, hst, hupc, _, _, hreg, hb, hbo, hm⟩ := cbyte_step hcode hi cur hhi (by omega) s hpc hx5 hx6
    rw [if_neg (show ¬(cur + 1 < hi) by omega)] at hupc
    refine ⟨u, hst, hupc, hreg, ?_, ?_, ?_⟩
    · intro p hp1 hp2
      have hpc' : p = cur := by omega
      subst hpc'; exact hb
    · intro a ha; exact hbo a (ha cur le_rfl (by omega))
    · intro wa hwa; exact hm wa (hwa cur le_rfl (by omega))
  | succ rem ih =>
    intro cur s hcr hpc hx5 hx6
    obtain ⟨u, hst, hupc, hu5, hu6, hreg, hb, hbo, hm⟩ := cbyte_step hcode hi cur hhi (by omega) s hpc hx5 hx6
    rw [if_pos (show cur + 1 < hi by omega)] at hupc
    obtain ⟨t, hstT, htpc, hregT, hbT, hboT, hmT⟩ := ih (cur + 1) u (by omega) hupc hu5 hu6
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by omega) (by omega), htpc,
      RegsPreserved.trans hreg hregT (fun r h => h) (fun r h => h), ?_, ?_, ?_⟩
    · intro p hp1 hp2
      by_cases hpe : p = cur
      · subst hpe
        rw [hboT _ (fun p' hp1' hp2' => ofNat_ne (by omega) (by omega) (by omega))]
        exact hb
      · rw [hbT p (by omega) hp2, hbo _ (ofNat_ne (by omega) (by omega) (by omega))]
    · intro a ha
      rw [hboT a (fun p hp1 hp2 => ha p (by omega) hp2), hbo a (ha cur le_rfl (by omega))]
    · intro wa hwa
      rw [hmT wa (fun p hp1 hp2 => hwa p (by omega) hp2), hm wa (hwa cur le_rfl (by omega))]

theorem compact_spec {image : Image} {base : Word} (hcode : CodeAt image base CODE_compact)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t, Steps image s (3 + 4 * 266) (3 + 4 * 266) t ∧ t.pc = base + 28#64 ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧
      (∀ j < 2831, t.getByte (BitVec.ofNat 64 (80 + j)) =
        s.getByte (BitVec.ofNat 64 (80 + if j < 2565 then j else j + 1))) ∧
      MemEqOutside [(0xa50, 0xb60)] s t := by
  have hst0 := symRun_reloc cSetupSym cIndepSetup (codeAt_congr (CodeAt.sub hcode 0 3 (by decide)) (by simp) rfl)
    s hpc (by trivial)
  set u := cSetupSym.res.st.toState s (cSetupSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + 12#64 := by
    rw [hu, SymState.toState_pc]; dsimp only [cSetupSym.res, E.eval]
    exact bv_reloc_eq base _ 12#64 (by decide)
  have hu5 : u.getReg .x5 = BitVec.ofNat 64 0xa55 := by rw [hu, SymState.toState_getReg]; rfl
  have hu6 : u.getReg .x6 = BitVec.ofNat 64 0xb5f := by rw [hu, SymState.toState_getReg]; rfl
  have hregU : RegsPreserved [.x5, .x6] s u := SymState.regsPreserved cPresSetup s _
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil cMemSetup s _
  have hsubL : CodeAt image (base + 12#64) (CODE_compact.drop 3) :=
    codeAt_congr (CodeAt.sub hcode 3 4 (by decide)) rfl rfl
  obtain ⟨t, hstL, htpc, hregL, hbL, hboL, hmL⟩ :=
    cbyte_loop hsubL 0xb5f (by decide) 265 0xa55 u (by decide) hupc hu5 hu6
  have hbyteU : ∀ a, u.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmemU]
  refine ⟨t, Steps.of_eq (hst0.trans hstL) rfl rfl, ?_, ?_, ?_, ?_⟩
  · rw [htpc, BitVec.add_assoc]; rfl
  · exact RegsPreserved.trans hregU hregL (by decide) (by decide)
  · intro j hj
    split_ifs with hjl
    · rw [hboL _ (fun p hp1 hp2 => ofNat_ne (by omega) (by omega) (by omega)), hbyteU]
    · rw [hbL (80 + j) (by omega) (by omega), hbyteU, show 80 + j + 1 = 80 + (j + 1) by omega]
  · intro a ha
    have h1 := ha (0xa50, 0xb60) (by simp)
    rw [hmL a (fun p hp1 hp2 heq => by
      subst heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h1
      dsimp only at h1; omega), hmemU]

/-- The compact signature buffer is the Wide buffer with byte 2565 deleted. -/
theorem readBuffer_compact {s t : MachineState}
    (h : ∀ j < 2831, t.getByte (BitVec.ofNat 64 (80 + j)) =
      s.getByte (BitVec.ofNat 64 (80 + if j < 2565 then j else j + 1))) :
    readBuffer t 80 2831 = compactWide (readBuffer s 80 2832) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 80 2831 i hi, compactWide_getLsbD _ i hi, h (i / 8) (by omega)]
  by_cases hk : i < 20520
  · have hkb : i < BIT_OFF_R1 := hk
    rw [if_pos hkb, readBuffer_getLsbD s 80 2832 i (by omega), if_pos (by omega)]
  · have hkb : ¬ i < BIT_OFF_R1 := hk
    rw [if_neg hkb, readBuffer_getLsbD s 80 2832 (i + 8) (by omega), if_neg (by omega),
      show i / 8 + 1 = (i + 8) / 8 by omega, show (i + 8) % 8 = i % 8 by omega]

end ShrincsGolfCandidate.M167_2831.Machine.PilotCompact
