import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
import ShrincsGolfCandidate.M167_2832.Machine.SVVerifyCode

/-! Backward expansion at 28b0. Each survivor is loaded before its address can be
    overwritten. A segment is proved once for a variable number of remaining bytes. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.SVExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.SVVerifyCode
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def ExpandBytes (s0 u : MachineState) (lo hi shift j : Nat) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 →
    u.getByte (BitVec.ofNat 64 a) =
      if lo + j < a ∧ a ≤ hi then s0.getByte (BitVec.ofNat 64 (a - shift))
      else s0.getByte (BitVec.ofNat 64 a)

private def pxStep : List (BitVec 32) := [0xfff28293#32, 0xfe629ae3#32]
shrincs_block pxSymStep := symRun {} pxStep 0x1000#64 4
private theorem pxIndepStep : allPcIndep pxStep = true := rfl
private theorem pxMemStep : pxSymStep.res.st.mem = [] := rfl
private theorem pxPresStep : regFilePreserved [.x5] pxSymStep.res.st.regs = true := rfl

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
  have h64 : b.toNat < 2^64 := lt_trans b.isLt (by decide : 2^8 < 2^64)
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt b.isLt]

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

private theorem px_loop {pc : Word} {op : BitVec 32} {imm : BitVec 12}
    (hc : CodeAt verifyImage pc [op, 0x00728023#32, 0xfff28293#32, 0xfe629ae3#32])
    (hdec : decodeInstruction op = some (.base (.LBU .x7 .x5 imm)))
    (lo hi shift : Nat) (hoff : signExtend12 imm = -BitVec.ofNat 64 shift)
    (hlo : 0x8de ≤ lo) (hhi : hi ≤ 0xb58) (hsh : 0 < shift ∧ shift ≤ lo) :
    ∀ (j : Nat) (s0 u : MachineState), 1 ≤ j → lo + j ≤ hi →
    u.pc = pc →
    u.getReg .x5 = BitVec.ofNat 64 (lo + j) → u.getReg .x6 = BitVec.ofNat 64 lo →
    ExpandBytes s0 u lo hi shift j → MemEqOutside [(0x8d8, 0xb60)] s0 u →
    ∃ t, Steps verifyImage u (4 * j) (4 * j) t ∧ t.pc = pc + 16#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 lo ∧
      RegsPreserved [.x5, .x7] u t ∧
      ExpandBytes s0 t lo hi shift 0 ∧ MemEqOutside [(0x8d8, 0xb60)] s0 t := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro s0 u _ hj hpc hx5 hx6 hb hw
    have hf1 := (CodeAt.fetch_at hc 0 op rfl u (by simpa using hpc)).trans hdec
    have haddr1 : u.getReg .x5 + signExtend12 imm = BitVec.ofNat 64 (lo + (j+1) - shift) := by
      rw [hx5, hoff, ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
    have hval1 : accessValid (u.getReg .x5 + signExtend12 imm) 1 = true := by
      rw [haddr1]; exact accessValid_byte' (by omega)
    have hst1 := Steps.of_lbu hf1 hval1
    set u1 := (u.setReg .x7 ((u.getByte (u.getReg .x5 + signExtend12 imm)).zeroExtend 64)).setPC
      (u.pc + 4#64) with hu1
    have hu1pc : u1.pc = pc + 4#64 := by rw [hu1, pc_setPC'', hpc]
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (lo + (j + 1)) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 lo := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hu1_7 : u1.getReg .x7 = (s0.getByte (BitVec.ofNat 64 (lo + (j+1) - shift))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1,
        hb (lo + (j+1) - shift) (by omega), if_neg (by omega)]
    have hreg1 : RegsPreserved [.x7] u u1 := fun r hr => by
      have hne : Reg.x7 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hmem1 : ∀ a, u1.getMem a = u.getMem a := fun a => by
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- `sb t2, 0(t0)`
    have hf2 : fetch verifyImage u1 = some (.base (.SB .x5 .x7 0#12)) := by
      exact CodeAt.fetch_at hc 1 0x00728023#32 rfl u1 hu1pc
    have haddr2 : u1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (lo + (j + 1)) := by
      rw [hu1_5]; simp [signExtend12]
    have hval2 : accessValid (u1.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr2]; exact accessValid_byte' (by omega)
    have hst2 := Steps.of_sb hf2 hval2
    set u2 := (u1.setByte (u1.getReg .x5 + signExtend12 0#12) ((u1.getReg .x7).truncate 8)).setPC
      (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = pc + 8#64 := by rw [hu2, pc_setPC'', hu1pc, BitVec.add_assoc] <;> rfl
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (lo + (j + 1)) := by
      rw [hu2, MachineState.getReg_setPC, getReg_setByte'', hu1_5]
    have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 lo := by
      rw [hu2, MachineState.getReg_setPC, getReg_setByte'', hu1_6]
    have hreg2 : RegsPreserved [] u1 u2 := fun r _ => by
      rw [hu2, MachineState.getReg_setPC, getReg_setByte'']
    -- `addi t0, t0, -1 ; bne t0, t1, expand_byte`
    have hsubS : CodeAt verifyImage (pc + 8#64) pxStep := CodeAt.sub hc 2 2 (by simp)
    have hst3 := symRun_reloc pxSymStep pxIndepStep hsubS u2 hu2pc
      (by simp [Result.obligs, pxSymStep.res, Oblig.all])
    set u3 := pxSymStep.res.st.toState u2 (pxSymStep.res.pc.eval u2 + (pc + 8#64 - 0x1000#64)) with hu3
    have hreg3 : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved pxPresStep u2 _
    have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil pxMemStep u2 _
    have hadd : BitVec.ofNat 64 (lo + (j + 1)) + 18446744073709551615#64 = BitVec.ofNat 64 (lo + j) := by
      rw [show lo + (j + 1) = (lo + j) + 1 by omega]; exact bv_add_neg_one (by omega)
    have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (lo + j) := by
      simp only [hu3, SymState.toState_getReg, pxSymStep.res, RegFile.get, E.eval, BinOp.eval, hu2_5, hadd]
    have hu3_6 : u3.getReg .x6 = BitVec.ofNat 64 lo := by rw [hreg3 .x6 (by decide), hu2_6]
    have hregAll : RegsPreserved [.x5, .x7] u u3 :=
      ((hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hb3 : ExpandBytes s0 u3 lo hi shift j := by
      intro a ha
      rw [getByte_of_mem hmem3, hu2, getByte_setPC', haddr2]
      by_cases hA : a = lo + (j + 1)
      · subst hA
        rw [getByte_setByte_eq, hu1_7, trunc_zext, if_pos ⟨by omega, by omega⟩]
      · rw [getByte_setByte_ne _ _ _ _ (bv_ofNat_ne ha (by omega) hA), hu1, getByte_setPC', getByte_setReg',
          hb a ha]
        by_cases hc : lo + j < a ∧ a ≤ hi
        · rw [if_pos (by omega), if_pos hc]
        · rw [if_neg (by omega), if_neg hc]
    have hw3 : MemEqOutside [(0x8d8, 0xb60)] s0 u3 := fun w hw' => by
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
      have hu3pc : u3.pc = pc + 16#64 := by
        simp only [hu3, SymState.toState_pc, pxSymStep.res, E.eval, BinOp.eval, CmpOp.eval, hu2_5, hu2_6, hadd]
        simp only [Nat.add_zero, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
      exact ⟨u3, by simpa using hst123, hu3pc, by simpa using hu3_5, hregAll, hb3, hw3⟩
    · have hne : (BitVec.ofNat 64 (lo + j) != BitVec.ofNat 64 lo) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact bv_ofNat_ne (by omega) (by omega) (by omega)
      have hu3pc : u3.pc = pc := by
        simp only [hu3, SymState.toState_pc, pxSymStep.res, E.eval, BinOp.eval, CmpOp.eval, hu2_5, hu2_6, hadd,
          hne, ↓reduceIte]
        simpa using (bv_reloc_off pc 8#64 0xff8#64 0#64 rfl)
      obtain ⟨t, hstT, htpc, ht5, hregT, hbT, hwT⟩ :=
        ih s0 u3 hjpos (by omega) hu3pc hu3_5 hu3_6 hb3 hw3
      exact ⟨t, Steps.of_eq (hst123.trans hstT) (by omega) (by omega), htpc, ht5,
        hregAll.trans hregT (fun _ h => h) (fun _ h => h), hbT, hwT⟩


private abbrev Frame : List (Nat × Nat) := [(0x8d8,0xb60)]
private abbrev Tmp : List Reg := [.x5,.x6,.x7]

private def SegmentBytes (s t : MachineState) (lo n shift : Nat) : Prop :=
  ∀ a : Nat, a < 2^64 → t.getByte (BitVec.ofNat 64 a) =
    if a = lo then 0#8 else if lo < a ∧ a ≤ lo+n then s.getByte (BitVec.ofNat 64 (a-shift))
    else s.getByte (BitVec.ofNat 64 a)

/-- Loop and terminating zero store. Bytes outside [lo,hi] are unchanged. -/
private theorem segment {pc : Word} {op : BitVec 32} {imm : BitVec 12}
    (code : CodeAt verifyImage pc [op,0x00728023#32,0xfff28293#32,0xfe629ae3#32,0x00028023#32])
    (dec : decodeInstruction op = some (.base (.LBU .x7 .x5 imm)))
    (lo n shift : Nat) (off : signExtend12 imm = -BitVec.ofNat 64 shift)
    (hl : 0x8de ≤ lo) (hh : lo+n ≤ 0xb58) (hs : 0 < shift ∧ shift ≤ lo) (hn : 0 < n)
    (s : MachineState) (hpc : s.pc = pc) (h5 : s.getReg .x5 = BitVec.ofNat 64 (lo+n))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 lo) :
    ∃ t, Steps verifyImage s (4*n+1) (4*n+1) t ∧ t.pc = pc+20#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 lo ∧ RegsPreserved Tmp s t ∧ MemEqOutside Frame s t ∧
      SegmentBytes s t lo n shift := by
  have hc : CodeAt verifyImage pc [op,0x00728023#32,0xfff28293#32,0xfe629ae3#32] := by
    simpa using CodeAt.sub code 0 4 (by simp)
  obtain ⟨u, st, upc, u5, reg, bytes', frame⟩ :=
    px_loop hc dec lo (lo+n) shift off hl hh hs n s s hn le_rfl hpc h5 h6
      (fun a ha => by rw [if_neg (by omega)]) (MemEqOutside.refl _ _)
  have hf : fetch verifyImage u = some (.base (.SB .x5 .x0 0#12)) := by
    rw [CodeAt.fetch_at code 4 0x00028023#32 rfl u upc] <;> rfl
  have addr : u.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 lo := by rw [u5]; simp [signExtend12]
  have stZ := Steps.of_sb hf (by rw [addr]; exact accessValid_byte' (by omega))
  let t := (u.setByte (u.getReg .x5 + signExtend12 0#12) ((u.getReg .x0).truncate 8)).setPC (u.pc+4#64)
  have zero : (u.getReg .x0).truncate 8 = 0#8 := by simp [MachineState.getReg]
  refine ⟨t, st.trans stZ, by change u.pc+4#64 = _; rw [upc, BitVec.add_assoc] <;> rfl,
    u5, (show RegsPreserved Tmp s u from reg.mono (by decide)), ?_, ?_⟩
  · intro a ha
    rw [show t.getMem a = (u.setByte _ _).getMem a from rfl, addr, getMem_setByte_ne]
    · exact frame a ha
    · intro he; have e := congrArg BitVec.toNat he
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at e
      have := ha _ List.mem_cons_self; dsimp only at this; omega
  · intro a ha
    change (u.setByte _ _).getByte _ = _
    rw [addr,zero]
    by_cases he : a = lo
    · subst a; rw [getByte_setByte_eq, if_pos rfl]
    · rw [getByte_setByte_ne _ _ _ _ (bv_ofNat_ne ha (by omega) he), bytes' a ha, if_neg he, Nat.add_zero]

private def setupStart : List (BitVec 32) := (CODE_expand.drop 0).take 3
shrincs_block blockStart := symRun {} setupStart 0x1000#64 5
private theorem setupStart_spec (s : MachineState) (hpc : s.pc = 0x28b0#64) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = 0x28bc#64 ∧
      t.getReg .x5 = 0xb58#64 ∧ t.getReg .x6 = 0xa55#64 ∧
      RegsPreserved Tmp s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hc : CodeAt verifyImage 0x28b0#64 setupStart := codeAt_VF_expand
  have st := symRun_reloc blockStart (by decide) hc s hpc (by simp [Result.obligs, blockStart.res, Oblig.all])
  exact ⟨_, Steps.of_eq st rfl rfl, by simp [blockStart.res, E.eval],
    by simp [blockStart.res, RegFile.get, E.eval, BinOp.eval],
    by simp [blockStart.res, RegFile.get, E.eval, BinOp.eval],
    SymState.regsPreserved (show regFilePreserved Tmp blockStart.res.st.regs = true from rfl) s _,
    SymState.memEq_of_nil (show blockStart.res.st.mem = [] from rfl) s _⟩

private def setupMid : List (BitVec 32) := (CODE_expand3.drop 5).take 2
shrincs_block blockMid := symRun {} setupMid 0x1000#64 5
private theorem setupMid_spec (s : MachineState) (hpc : s.pc = 0x28d0#64)
    (h5 : s.getReg .x5 = 0xa55#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = 0x28d8#64 ∧
      t.getReg .x5 = 0xa54#64 ∧ t.getReg .x6 = 0x965#64 ∧
      RegsPreserved Tmp s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hc : CodeAt verifyImage 0x28d0#64 setupMid := CodeAt.sub codeAt_VF_expand3 5 2 (by decide)
  have st := symRun_reloc blockMid (by decide) hc s hpc (by simp [Result.obligs, blockMid.res, Oblig.all])
  exact ⟨_, Steps.of_eq st rfl rfl, by simp [blockMid.res, E.eval],
    by simp [blockMid.res, RegFile.get, E.eval, BinOp.eval, h5],
    by simp [blockMid.res, RegFile.get, E.eval, BinOp.eval, h5],
    SymState.regsPreserved (show regFilePreserved Tmp blockMid.res.st.regs = true from rfl) s _,
    SymState.memEq_of_nil (show blockMid.res.st.mem = [] from rfl) s _⟩

private def setupLast : List (BitVec 32) := (CODE_expand2.drop 5).take 2
shrincs_block blockLast := symRun {} setupLast 0x1000#64 5
private theorem setupLast_spec (s : MachineState) (hpc : s.pc = 0x28ec#64)
    (h5 : s.getReg .x5 = 0x965#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = 0x28f4#64 ∧
      t.getReg .x5 = 0x964#64 ∧ t.getReg .x6 = 0x8de#64 ∧
      RegsPreserved Tmp s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hc : CodeAt verifyImage 0x28ec#64 setupLast := CodeAt.sub codeAt_VF_expand2 5 2 (by decide)
  have st := symRun_reloc blockLast (by decide) hc s hpc (by simp [Result.obligs, blockLast.res, Oblig.all])
  exact ⟨_, Steps.of_eq st rfl rfl, by simp [blockLast.res, E.eval],
    by simp [blockLast.res, RegFile.get, E.eval, BinOp.eval, h5],
    by simp [blockLast.res, RegFile.get, E.eval, BinOp.eval, h5],
    SymState.regsPreserved (show regFilePreserved Tmp blockLast.res.st.regs = true from rfl) s _,
    SymState.memEq_of_nil (show blockLast.res.st.mem = [] from rfl) s _⟩

private theorem jump_unpack_spec (f : MachineState) (fp : f.pc = 0x2908#64) :
    ∃ t, Steps verifyImage f 1 1 t ∧ t.pc = 0x1ccc#64 ∧
      RegsPreserved Tmp f t ∧ (∀ a, t.getMem a = f.getMem a) := by
  have hf : fetch verifyImage f = some (.base (.JAL .x0 (-3132#21))) :=
    (CodeAt.fetch_at codeAt_VF_expand1 5 0xbc4ff06f#32 rfl f fp).trans rfl
  have dest : (0x2908#64 : Word) + signExtend21 (-3132#21) = 0x1ccc#64 := by decide
  exact ⟨f.setPC (f.pc + signExtend21 (-3132#21)), Steps.of_j hf,
    by rw [pc_setPC'', fp, dest], setPC_regsPreserved Tmp f _, fun _ => MachineState.getMem_setPC⟩

-- A setup block or the final jump may change the PC and registers between two copies.
private theorem segment_transport {s u v t : MachineState} {lo n shift : Nat}
    (bytes : SegmentBytes u v lo n shift)
    (src : ∀ a, u.getMem a = s.getMem a) (dst : ∀ a, t.getMem a = v.getMem a) :
    SegmentBytes s t lo n shift := by
  intro a ha
  rw [getByte_of_mem dst, bytes a ha]
  simp only [getByte_of_mem src]

private theorem segment_hole {s t : MachineState} {lo n shift : Nat}
    (bytes : SegmentBytes s t lo n shift) (a : Nat) (ha : a < 2^64) (he : a = lo) :
    t.getByte (BitVec.ofNat 64 a) = 0#8 :=
  (bytes a ha).trans (if_pos he)

private theorem segment_copy {s t : MachineState} {lo n shift : Nat}
    (bytes : SegmentBytes s t lo n shift) (a : Nat) (ha : a < 2^64)
    (hl : lo < a) (hh : a ≤ lo+n) :
    t.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 (a-shift)) := by
  rw [bytes a ha, if_neg (ne_of_gt hl), if_pos ⟨hl, hh⟩]

private theorem segment_keep {s t : MachineState} {lo n shift : Nat}
    (bytes : SegmentBytes s t lo n shift) (a : Nat) (ha : a < 2^64)
    (outside : a < lo ∨ lo+n < a) :
    t.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 a) := by
  have ne : a ≠ lo := by omega
  have out : ¬ (lo < a ∧ a ≤ lo+n) := by omega
  rw [bytes a ha, if_neg ne, if_neg out]

private def holesBelow (j : Nat) : Nat :=
  if 2565 < j then 3 else if 2325 < j then 2 else if 2190 < j then 1 else 0

private theorem expanded_byte {s b d t : MachineState}
    (h3 : SegmentBytes s b 0xa55 259 3) (h2 : SegmentBytes b d 0x965 239 2)
    (h1 : SegmentBytes d t 0x8de 134 1) (j : Nat) (hj : j < 2825) :
    t.getByte (BitVec.ofNat 64 (80+j)) =
      if j = 2190 ∨ j = 2325 ∨ j = 2565 then 0#8
      else s.getByte (BitVec.ofNat 64 (80+j-holesBelow j)) := by
  have ha : 80+j < 2^64 := by omega
  by_cases hole : j = 2190 ∨ j = 2325 ∨ j = 2565
  · rw [if_pos hole]
    rcases hole with rfl | rfl | rfl
    · exact segment_hole h1 _ ha rfl
    · exact (segment_keep h1 _ ha (by omega)).trans (segment_hole h2 _ ha rfl)
    · exact (segment_keep h1 _ ha (by omega)).trans
        ((segment_keep h2 _ ha (by omega)).trans (segment_hole h3 _ ha rfl))
  · rw [if_neg hole]
    unfold holesBelow
    by_cases gt3 : 2565 < j
    · rw [if_pos gt3, segment_keep h1 _ ha (by omega), segment_keep h2 _ ha (by omega)]
      exact segment_copy h3 _ ha (by omega) (by omega)
    · rw [if_neg gt3]
      by_cases gt2 : 2325 < j
      · rw [if_pos gt2, segment_keep h1 _ ha (by omega), segment_copy h2 _ ha (by omega) (by omega)]
        exact segment_keep h3 (80+j-2) (by omega) (by omega)
      · rw [if_neg gt2]
        by_cases gt1 : 2190 < j
        · rw [if_pos gt1, segment_copy h1 _ ha (by omega) (by omega),
            segment_keep h2 (80+j-1) (by omega) (by omega)]
          exact segment_keep h3 (80+j-1) (by omega) (by omega)
        · rw [if_neg gt1, Nat.sub_zero, segment_keep h1 _ ha (by omega), segment_keep h2 _ ha (by omega)]
          exact segment_keep h3 _ ha (by omega)

-- Removing whole bytes preserves the bit within a byte and stays inside the compact buffer.
private theorem compact_index (i : Nat) (hi : i < 22600) :
    i-8*holesBelow (i/8) < 8*S_BYTES ∧
    80+(i-8*holesBelow (i/8))/8 = 80+i/8-holesBelow (i/8) ∧
    (i-8*holesBelow (i/8))%8 = i%8 := by
  have size : S_BYTES = 2822 := signature_bytes
  rw [size]
  unfold holesBelow
  split_ifs <;> exact ⟨by omega, by omega, by omega⟩

attribute [local irreducible] readBuffer expandWide

private theorem expanded_buffer (wire : VerifyWireLaws) {C : CompactSig} {s b d t : MachineState}
    (raw : readBuffer s 80 S_BYTES = C)
    (h3 : SegmentBytes s b 0xa55 259 3) (h2 : SegmentBytes b d 0x965 239 2)
    (h1 : SegmentBytes d t 0x8de 134 1) :
    readBuffer t 80 WIDE_BYTES = expandWide C := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bound : i < 22600 := hi
  have byte := expanded_byte h3 h2 h1 (i/8) (by omega)
  rw [readBuffer_getLsbD t 80 WIDE_BYTES i hi, wire.expandBit C i hi, byte]
  by_cases hole : i/8 = 2190 ∨ i/8 = 2325 ∨ i/8 = 2565
  · simp only [if_pos hole, BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false]
  · simp only [if_neg hole]
    obtain ⟨hk, addr, bit⟩ := compact_index i bound
    have src := (congrArg (fun c : CompactSig => c.getLsbD (i-8*holesBelow (i/8))) raw.symm).trans
      (readBuffer_getLsbD s 80 S_BYTES (i-8*holesBelow (i/8)) hk)
    rw [addr, bit] at src
    exact src.symm

theorem vf_expand_spec (wire : VerifyWireLaws) (C : CompactSig) (s : MachineState)
    (hpc : s.pc = 0x28b0#64) (hraw : readBuffer s 80 S_BYTES = C) :
    ∃ t, Steps verifyImage s 2539 2539 t ∧ t.pc = 0x1ccc#64 ∧
      readBuffer t 80 WIDE_BYTES = expandWide C ∧ RegsPreserved [.x5,.x6,.x7] s t ∧
      MemEqOutside [(0x8d8,0xb60)] s t := by
  obtain ⟨a, sa, ap, a5, a6, ra, ma⟩ := setupStart_spec s hpc
  have code3 : CodeAt verifyImage 0x28bc#64
      [0xffd2c383#32,0x00728023#32,0xfff28293#32,0xfe629ae3#32,0x00028023#32] :=
    CodeAt.sub codeAt_VF_expand3 0 5 (by decide)
  obtain ⟨b, sb, bp, b5, rb, mb, bytes3⟩ :=
    segment (imm := -3#12) code3 rfl 0xa55 259 3 rfl (by decide) (by decide) (by decide) (by decide)
      a ap a5 a6
  obtain ⟨c, sc, cp, c5, c6, rc, mc⟩ := setupMid_spec b bp b5
  have code2 : CodeAt verifyImage 0x28d8#64
      [0xffe2c383#32,0x00728023#32,0xfff28293#32,0xfe629ae3#32,0x00028023#32] :=
    CodeAt.sub codeAt_VF_expand2 0 5 (by decide)
  obtain ⟨d, sd, dp, d5, rd, md, bytes2⟩ :=
    segment (imm := -2#12) code2 rfl 0x965 239 2 rfl (by decide) (by decide) (by decide) (by decide)
      c cp c5 c6
  obtain ⟨e, se, ep, e5, e6, re, me⟩ := setupLast_spec d dp d5
  have code1 : CodeAt verifyImage 0x28f4#64
      [0xfff2c383#32,0x00728023#32,0xfff28293#32,0xfe629ae3#32,0x00028023#32] :=
    CodeAt.sub codeAt_VF_expand1 0 5 (by decide)
  obtain ⟨f, sf, fp, f5, rf, mf, bytes1⟩ :=
    segment (imm := -1#12) code1 rfl 0x8de 134 1 rfl (by decide) (by decide) (by decide) (by decide)
      e ep e5 e6

  obtain ⟨t, sj, tp, rj, mj⟩ := jump_unpack_spec f fp
  have h3 : SegmentBytes s b 0xa55 259 3 := segment_transport bytes3 ma (fun _ => rfl)
  have h2 : SegmentBytes b d 0x965 239 2 := segment_transport bytes2 mc (fun _ => rfl)
  have h1 : SegmentBytes d t 0x8de 134 1 := segment_transport bytes1 me mj
  refine ⟨t, Steps.of_eq ((((((sa.trans sb).trans sc).trans sd).trans se).trans sf).trans sj) rfl rfl,
    tp, expanded_buffer wire hraw h3 h2 h1, ?_, ?_⟩
  · intro r hr
    rw [rj r hr, rf r hr, re r hr, rd r hr, rc r hr, rb r hr, ra r hr]
  · intro w hw
    rw [mj w, mf w hw, me w, md w hw, mc w, mb w hw, ma w]

end ShrincsGolfCandidate.M167_2832.Machine.SVExpand
