import ShrincsGolfCandidate.M167_2832.Machine.PackSigProof
import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
import ShrincsGolfCandidate.M167_2832.Machine.SVSignCode

/-! Stage the semantic quotient, run the unchanged Wide packer, then splice its three holes.
    The source offset changes only after the preceding forward loop has reached its end. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SVCompact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine
open Rv Base AutoLayout MemPreds Rodata SgPackSigCommon PackSigProof LeafMathSpecs SVSignCode

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def copyWords (w : BitVec 32) : List (BitVec 32) :=
  [w,0x00728023#32,0x00128293#32,0xfe629ae3#32]
private def cNext : List (BitVec 32) := [0x00128293#32,0xfe629ae3#32]
shrincs_block cNextSym := symRun {} cNext 0x1000#64 4
private theorem cIndepNext : allPcIndep cNext = true := rfl
private theorem cPresNext : regFilePreserved [.x5] cNextSym.res.st.regs = true := rfl
private theorem cMemNext : cNextSym.res.st.mem = [] := rfl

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
private theorem cbyte_step {image : Image} {base : Word} {word : BitVec 32} {imm : BitVec 12} {δ : Nat}
    (hcode : CodeAt image base (copyWords word))
    (hdec : decodeInstruction word = some (.base (.LBU .x7 .x5 imm)))
    (hoff : signExtend12 imm = BitVec.ofNat 64 δ) (hd : 1 ≤ δ ∧ δ ≤ 3)
    (hi cur : Nat) (hhi : hi < 0x1000) (hcur : cur < hi)
    (s : MachineState) (hpc : s.pc = base) (hx5 : s.getReg .x5 = BitVec.ofNat 64 cur)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 hi) :
    ∃ u, Steps image s 4 4 u ∧
      u.pc = (if cur + 1 < hi then base else base + 16#64) ∧
      u.getReg .x5 = BitVec.ofNat 64 (cur + 1) ∧ u.getReg .x6 = BitVec.ofNat 64 hi ∧
      RegsPreserved [.x5, .x7] s u ∧
      u.getByte (BitVec.ofNat 64 cur) = s.getByte (BitVec.ofNat 64 (cur + δ)) ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 cur → u.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 cur) → u.getMem wa = s.getMem wa) := by
  -- `lbu t2, δ(t0)`
  have hf0 : fetch image s = some (.base (.LBU .x7 .x5 imm)) := by
    have hpc0 : s.pc = base + BitVec.ofNat 64 (4 * 0) := hpc.trans (BitVec.add_zero base).symm
    exact (CodeAt.fetch_at hcode 0 word rfl s hpc0).trans hdec
  have ha1 : s.getReg .x5 + signExtend12 imm = BitVec.ofNat 64 (cur + δ) := by
    rw [hx5, hoff, bv_ofNat_add]
  have hst0 := Steps.of_lbu hf0 (by rw [ha1]; exact byte_valid (by omega))
  set u1 := (s.setReg .x7 ((s.getByte (s.getReg .x5 + signExtend12 imm)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    show s.pc + 4#64 = _; rw [hpc]
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 cur := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
  have hu1_7 : u1.getReg .x7 = (s.getByte (BitVec.ofNat 64 (cur + δ))).zeroExtend 64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha1]
  -- `sb t2, 0(t0)`
  have hf1 : fetch image u1 = some (.base (.SB .x5 .x7 0#12)) := by
    exact (CodeAt.fetch_at hcode 1 0x00728023#32 rfl u1 hu1pc).trans rfl
  have ha0 : u1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 cur := by
    rw [hu1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst1 := Steps.of_sb hf1 (by rw [ha0]; exact byte_valid (by omega))
  set u2 := (u1.setByte (u1.getReg .x5 + signExtend12 0#12) ((u1.getReg .x7).truncate 8)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = base + 8#64 := by
    show u1.pc + 4#64 = _
    exact (congrArg (· + 4#64) hu1pc).trans (BitVec.add_assoc base 4#64 4#64)
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 cur := by
    rw [hu2, MachineState.getReg_setPC]; exact hu1_5
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 hi := by
    rw [hu2, MachineState.getReg_setPC]
    show u1.getReg .x6 = _
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
  have hu2_byte : ∀ a, u2.getByte a =
      if a = BitVec.ofNat 64 cur then s.getByte (BitVec.ofNat 64 (cur + δ)) else s.getByte a := by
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
  have hfits : 2 + 2 ≤ (copyWords word).length := Nat.le_refl 4
  have hsubN : CodeAt image (base + 8#64) cNext :=
    codeAt_congr (CodeAt.sub hcode 2 2 hfits) rfl rfl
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

private theorem cbyte_loop {image : Image} {base : Word} {word : BitVec 32} {imm : BitVec 12} {δ : Nat}
    (hcode : CodeAt image base (copyWords word))
    (hdec : decodeInstruction word = some (.base (.LBU .x7 .x5 imm)))
    (hoff : signExtend12 imm = BitVec.ofNat 64 δ) (hd : 1 ≤ δ ∧ δ ≤ 3)
    (hi : Nat) (hhi : hi < 0x1000) :
    ∀ (rem cur : Nat) (s : MachineState), cur + rem + 1 = hi →
      s.pc = base → s.getReg .x5 = BitVec.ofNat 64 cur → s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t, Steps image s (4 * (rem + 1)) (4 * (rem + 1)) t ∧ t.pc = base + 16#64 ∧
        t.getReg .x5 = BitVec.ofNat 64 hi ∧ RegsPreserved [.x5, .x7] s t ∧
        (∀ p, cur ≤ p → p < hi → t.getByte (BitVec.ofNat 64 p) = s.getByte (BitVec.ofNat 64 (p + δ))) ∧
        (∀ a : Word, (∀ p, cur ≤ p → p < hi → a ≠ BitVec.ofNat 64 p) → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, (∀ p, cur ≤ p → p < hi → wa ≠ alignToDword (BitVec.ofNat 64 p)) →
          t.getMem wa = s.getMem wa) := by
  intro rem
  induction rem with
  | zero =>
    intro cur s hcr hpc hx5 hx6
    obtain ⟨u, hst, hupc, hu5, _, hreg, hb, hbo, hm⟩ := cbyte_step hcode hdec hoff hd hi cur hhi (by omega) s hpc hx5 hx6
    rw [if_neg (show ¬(cur + 1 < hi) by omega)] at hupc
    have hnext : cur + 1 = hi := by omega
    refine ⟨u, hst, hupc, hu5.trans (congrArg (BitVec.ofNat 64) hnext), hreg, ?_, ?_, ?_⟩
    · intro p hp1 hp2
      have hpc' : p = cur := by omega
      subst hpc'; exact hb
    · intro a ha; exact hbo a (ha cur le_rfl (by omega))
    · intro wa hwa; exact hm wa (hwa cur le_rfl (by omega))
  | succ rem ih =>
    intro cur s hcr hpc hx5 hx6
    obtain ⟨u, hst, hupc, hu5, hu6, hreg, hb, hbo, hm⟩ := cbyte_step hcode hdec hoff hd hi cur hhi (by omega) s hpc hx5 hx6
    rw [if_pos (show cur + 1 < hi by omega)] at hupc
    obtain ⟨t, hstT, htpc, ht5, hregT, hbT, hboT, hmT⟩ := ih (cur + 1) u (by omega) hupc hu5 hu6
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by omega) (by omega), htpc, ht5,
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

/-- All addresses outside the half-open destination interval keep their old byte, including
    adjacent bytes in the same aligned word. -/
private def Copied (s t : MachineState) (lo hi δ : Nat) : Prop :=
  ∀ p < 2^64, t.getByte (BitVec.ofNat 64 p) =
    s.getByte (BitVec.ofNat 64 (if lo ≤ p ∧ p < hi then p+δ else p))

private theorem copy_segment {image : Image} {base : Word} {word : BitVec 32} {imm : BitVec 12} {δ : Nat}
    (hcode : CodeAt image base (copyWords word))
    (hdec : decodeInstruction word = some (.base (.LBU .x7 .x5 imm)))
    (hoff : signExtend12 imm = BitVec.ofNat 64 δ) (hd : 1 ≤ δ ∧ δ ≤ 3)
    (rem lo hi : Nat) (hlen : lo+rem+1 = hi) (hlo : 0x8de ≤ lo) (hhi : hi ≤ 0xb56)
    (s : MachineState) (hpc : s.pc = base) (h5 : s.getReg .x5 = BitVec.ofNat 64 lo)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 hi) :
    ∃ t, Steps image s (4*(rem+1)) (4*(rem+1)) t ∧ t.pc = base+16#64 ∧
      t.getReg .x5 = BitVec.ofNat 64 hi ∧ RegsPreserved [.x5,.x7] s t ∧ Copied s t lo hi δ ∧
      MemEqOutside [(0x8d8,0xb60)] s t := by
  obtain ⟨t,st,pc,t5,regs,copy,out,mem⟩ :=
    cbyte_loop hcode hdec hoff hd hi (by omega) rem lo s hlen hpc h5 h6
  refine ⟨t,st,pc,t5,regs,?_,?_⟩
  · intro p hp; split_ifs with h
    · exact copy _ h.1 h.2
    · exact out _ (fun j h1 h2 => ofNat_ne hp (by omega) (by omega))
  · intro a ha
    have hh := ha (0x8d8,0xb60) (by simp)
    apply mem; intro j hj1 hj2 he; subst he
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)] at hh
    dsimp only at hh; omega

def wideIndex (j : Nat) : Nat :=
  if j < 2190 then j else if j < 2324 then j+1 else if j < 2563 then j+2 else j+3

def CompactBits : Prop := ∀ (w : Sig) (i : Nat), i < 8*S_BYTES →
  (compactWide w).getLsbD i = w.getLsbD (8*wideIndex (i/8) + i%8)

private theorem readBuffer_reindex (s t : MachineState) (base n m : Nat) (idx : Nat → Nat)
    (out : BitVec (8 * n))
    (hbit : ∀ i < 8 * n, out.getLsbD i = (readBuffer s base m).getLsbD (8 * idx (i / 8) + i % 8))
    (hidx : ∀ j < n, idx j < m)
    (hb : ∀ j < n, t.getByte (BitVec.ofNat 64 (base + j)) = s.getByte (BitVec.ofNat 64 (base + idx j))) :
    readBuffer t base n = out := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have hw := hidx (i / 8) hj
  have hk : 8 * idx (i / 8) + i % 8 < 8 * m := by omega
  have hdiv : (8 * idx (i / 8) + i % 8) / 8 = idx (i / 8) := by omega
  have hmod : (8 * idx (i / 8) + i % 8) % 8 = i % 8 := by omega
  have src := readBuffer_getLsbD s base m _ hk
  rw [hdiv, hmod] at src
  exact (readBuffer_getLsbD t base n i hi).trans
    ((congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hb (i / 8) hj)).trans
      (src.symm.trans (hbit i hi).symm))

theorem readBuffer_compact (bits : CompactBits) {s t : MachineState}
    (hb : ∀ j < 2822, t.getByte (BitVec.ofNat 64 (80+j)) =
      s.getByte (BitVec.ofNat 64 (80+wideIndex j))) :
    readBuffer t 80 2822 = compactWide (readBuffer s 80 2825) := by
  change readBuffer t 80 S_BYTES = compactWide (readBuffer s 80 WIDE_BYTES)
  have hsize : S_BYTES = 2822 := rfl
  have hidx (j : Nat) (hj : j < S_BYTES) : wideIndex j < WIDE_BYTES := by
    rw [hsize] at hj
    change wideIndex j < 2825
    unfold wideIndex; split_ifs <;> omega
  exact readBuffer_reindex s t 80 S_BYTES WIDE_BYTES wideIndex (compactWide (readBuffer s 80 WIDE_BYTES))
    (bits _) hidx (fun j hj => hb j (hsize ▸ hj))

private def initCopy := (spliceCode.drop 0).take 3
shrincs_block initCopySym := symRun {} initCopy 0x1000#64 5
private def endTwo := (spliceCode.drop 7).take 1
shrincs_block endTwoSym := symRun {} endTwo 0x1000#64 3
private def endThree := (spliceCode.drop 12).take 1
shrincs_block endThreeSym := symRun {} endThree 0x1000#64 3

private theorem rejoin_step {image : Image} (hc : CodeAt image 0x36cc#64 spliceCode)
    (s : MachineState) (hpc : s.pc = 0x3710#64) : Steps image s 1 1 (s.setPC 0x12cc#64) := by
  have hf : fetch image s = some (.base (.JAL .x0 0x1fdbbc#21)) :=
    (CodeAt.fetch_at hc 17 0xbbdfd06f#32 rfl s hpc).trans rfl
  have target : 0x3710#64 + signExtend21 0x1fdbbc#21 = 0x12cc#64 := by decide
  have dest := (congrArg (· + signExtend21 0x1fdbbc#21) hpc).trans target
  have st := Steps.of_j hf
  rw [dest] at st
  exact st

theorem compact_spec {image : Image} (hc : CodeAt image 0x36cc#64 spliceCode)
    (s : MachineState) (hpc : s.pc = 0x36cc#64) :
    ∃ t, Steps image s 2534 2534 t ∧ t.pc = 0x12cc#64 ∧
      RegsPreserved [.x5,.x6,.x7] s t ∧
      (∀ j < 2822, t.getByte (BitVec.ofNat 64 (80+j)) = s.getByte (BitVec.ofNat 64 (80+wideIndex j))) ∧
      MemEqOutside [(0x8d8,0xb60)] s t ∧
      (∀ p < 2^64, p < 0x8de ∨ 0xb56 ≤ p →
        t.getByte (BitVec.ofNat 64 p) = s.getByte (BitVec.ofNat 64 p)) := by
  have setup1 := symRun_reloc initCopySym rfl (CodeAt.sub hc 0 3 (by decide)) s
    (hpc.trans (by decide)) (by trivial)
  let u1 := initCopySym.res.st.toState s (initCopySym.res.pc.eval s + (0x36cc#64-0x1000#64))
  have um1 : ∀ a, u1.getMem a = s.getMem a :=
    SymState.memEq_of_nil (show initCopySym.res.st.mem = [] from rfl) s _
  have ub1 (a : Word) : u1.getByte a = s.getByte a := by unfold MachineState.getByte; rw [um1]
  have ur1 : RegsPreserved [.x5,.x6,.x7] s u1 :=
    SymState.regsPreserved (show regFilePreserved [.x5,.x6,.x7] initCopySym.res.st.regs = true from rfl) s _
  have up1 : u1.pc = 0x36d8#64 := by rfl
  have u51 : u1.getReg .x5 = BitVec.ofNat 64 2270 := by rfl
  have u61 : u1.getReg .x6 = BitVec.ofNat 64 2404 := by
    rfl
  obtain ⟨v1,run1,vp1,v51,vr1,c1,vm1⟩ :=
    copy_segment (base := 0x36d8#64) (word := 0x0012c383#32) (imm := 1#12) (δ := 1)
      (CodeAt.sub hc 3 4 (by decide)) rfl rfl (by decide) 133 2270 2404 (by decide)
      (by decide) (by decide) u1 up1 u51 u61
  have setup2 := symRun_reloc endTwoSym rfl (CodeAt.sub hc 7 1 (by decide)) v1
    (vp1.trans (by decide)) (by trivial)
  let u2 := endTwoSym.res.st.toState v1 (endTwoSym.res.pc.eval v1 + (0x36e8#64-0x1000#64))
  have um2 : ∀ a, u2.getMem a = v1.getMem a :=
    SymState.memEq_of_nil (show endTwoSym.res.st.mem = [] from rfl) v1 _
  have ub2 (a : Word) : u2.getByte a = v1.getByte a := by unfold MachineState.getByte; rw [um2]
  have ur2 : RegsPreserved [.x5,.x6,.x7] v1 u2 :=
    SymState.regsPreserved (show regFilePreserved [.x5,.x6,.x7] endTwoSym.res.st.regs = true from rfl) v1 _
  have up2 : u2.pc = 0x36ec#64 := by rfl
  have u52 : u2.getReg .x5 = BitVec.ofNat 64 2404 := v51
  have u62 : u2.getReg .x6 = BitVec.ofNat 64 2643 := by
    exact (congrArg (· + 239#64) v51).trans (by decide)
  obtain ⟨v2,run2,vp2,v52,vr2,c2,vm2⟩ :=
    copy_segment (base := 0x36ec#64) (word := 0x0022c383#32) (imm := 2#12) (δ := 2)
      (CodeAt.sub hc 8 4 (by decide)) rfl rfl (by decide) 238 2404 2643 (by decide)
      (by decide) (by decide) u2 up2 u52 u62
  have setup3 := symRun_reloc endThreeSym rfl (CodeAt.sub hc 12 1 (by decide)) v2
    (vp2.trans (by decide)) (by trivial)
  let u3 := endThreeSym.res.st.toState v2 (endThreeSym.res.pc.eval v2 + (0x36fc#64-0x1000#64))
  have um3 : ∀ a, u3.getMem a = v2.getMem a :=
    SymState.memEq_of_nil (show endThreeSym.res.st.mem = [] from rfl) v2 _
  have ub3 (a : Word) : u3.getByte a = v2.getByte a := by unfold MachineState.getByte; rw [um3]
  have ur3 : RegsPreserved [.x5,.x6,.x7] v2 u3 :=
    SymState.regsPreserved (show regFilePreserved [.x5,.x6,.x7] endThreeSym.res.st.regs = true from rfl) v2 _
  have up3 : u3.pc = 0x3700#64 := by rfl
  have u53 : u3.getReg .x5 = BitVec.ofNat 64 2643 := v52
  have u63 : u3.getReg .x6 = BitVec.ofNat 64 2902 := by
    exact (congrArg (· + 259#64) v52).trans (by decide)
  obtain ⟨v3,run3,vp3,v53,vr3,c3,vm3⟩ :=
    copy_segment (base := 0x3700#64) (word := 0x0032c383#32) (imm := 3#12) (δ := 3)
      (CodeAt.sub hc 13 4 (by decide)) rfl rfl (by decide) 258 2643 2902 (by decide)
      (by decide) (by decide) u3 up3 u53 u63
  have ret := rejoin_step hc v3 vp3
  let t := v3.setPC 0x12cc#64
  have tm (a : Word) : t.getMem a = v3.getMem a := MachineState.getMem_setPC
  have tr : RegsPreserved [.x5,.x6,.x7] v3 t := setPC_regsPreserved _ _ _
  have tb (a : Word) : t.getByte a = v3.getByte a := getByte_setPC' v3 0x12cc#64 a
  refine ⟨t, Steps.of_eq ((((((setup1.trans run1).trans setup2).trans run2).trans setup3).trans run3).trans ret) rfl rfl,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hr' : r ∉ [Reg.x5,.x7] := fun h => hr (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢; tauto)
    rw [tr _ hr,vr3 _ hr',ur3 _ hr,vr2 _ hr',ur2 _ hr,vr1 _ hr',ur1 _ hr]
  · intro j hj
    rw [tb,c3 _ (by omega),ub3,c2 _ (by split_ifs <;> omega),ub2,
      c1 _ (by split_ifs <;> omega),ub1]
    apply congrArg (fun n : Nat => s.getByte (BitVec.ofNat 64 n))
    unfold wideIndex; split_ifs <;> omega
  · intro a ha; rw [tm,vm3 a ha,um3,vm2 a ha,um2,vm1 a ha,um1]
  · intro p hp h
    rw [tb, c3 p hp, if_neg (by omega), ub3, c2 p hp, if_neg (by omega), ub2,
      c1 p hp, if_neg (by omega), ub1]

private def loadQ := packCode.take 4
private def storeZ := (packCode.drop 5).take 6
shrincs_block loadQSym := symRun {} loadQ 0x1000#64 6
shrincs_block storeZSym := symRun {} storeZ 0x1000#64 8

/-- Multiplication by 256 in two u64s, including truncation for an arbitrary divider result. -/
theorem shift_words (n : Nat) :
    (BitVec.ofNat 64 (n % 2^64) <<< 8) = BitVec.ofNat 64 ((256*n) % 2^64) ∧
    ((BitVec.ofNat 64 (n / 2^64) <<< 8) ||| (BitVec.ofNat 64 (n % 2^64) >>> 56)) =
      BitVec.ofNat 64 ((256*n) / 2^64) := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
  · have hhi : BitVec.ofNat 64 (n/2^64) <<< 8 = BitVec.ofNat 64 ((n/2^64)%2^56) <<< 8 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    have hlo : BitVec.ofNat 64 (n%2^64) >>> 56 = BitVec.ofNat 64 ((n%2^64)/2^56) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]; omega
    rw [hhi,hlo,BitVec.or_comm,bv_or_shift_eq_add (a := (n%2^64)/2^56) (b := (n/2^64)%2^56) (k := 8)
      (by omega) (by decide) (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega

def staged (p : ParsedSig) : ParsedSig := {p with authTopRem := 256*((p.authTopRem % 2^128)/161)}

theorem staged_eq_wide {p : ParsedSig} (hp : Encodable (wideForPack p)) : staged p = wideForPack p := by
  have hz := hp.2.1
  change 256*(p.authTopRem/161) < 111*2^104 at hz
  have hq : p.authTopRem < 2^128 := by omega
  simp only [staged, wideForPack, Nat.mod_eq_of_lt hq]

private theorem stage_memory {s t : MachineState} {p : ParsedSig} (pm : ParsedSigInMem s p)
    (hm : MemEqOutside [(0x1090,0x10a0)] s t)
    (hlo : t.getMem 0x1090#64 = BitVec.ofNat 64 ((staged p).authTopRem % 2^64))
    (hhi : t.getMem 0x1098#64 = BitVec.ofNat 64 ((staged p).authTopRem / 2^64)) :
    ParsedSigInMem t (staged p) := by
  refine ⟨(hm _ (by decide)).trans pm.1,(hm _ (by decide)).trans pm.2.1,?_,?_,?_,?_⟩
  · intro l; have hl := l.isLt
    exact (hm _ (fun r hr => by simp at hr; subst hr; left; simp only [ADDR_CTRS,BitVec.toNat_add,BitVec.toNat_ofNat]; omega)).trans (pm.2.2.1 l)
  · intro c
    by_cases h : c.val = 0
    · have hc : c = 0 := Fin.ext h
      subst c; exact ⟨hlo,hhi⟩
    · have hc : c.val < 5 := c.isLt
      have hsame : (staged p).carryRem c = p.carryRem c := by simp [staged,ParsedSig.carryRem,h]
      rw [hsame]
      exact ⟨(hm _ (fun r hr => by simp at hr; subst hr; right; simp only [ADDR_CARRY_REM,BitVec.toNat_add,BitVec.toNat_ofNat]; omega)).trans (pm.2.2.2.1 c).1,
        (hm _ (fun r hr => by simp at hr; subst hr; right; simp only [ADDR_CARRY_REM,BitVec.toNat_add,BitVec.toNat_ofNat]; omega)).trans (pm.2.2.2.1 c).2⟩
  · intro i; have hi : i.val < 134 := i.isLt
    apply (pm.2.2.2.2.1 i).of_memEqOutside hm <;> intro r hr <;> simp at hr <;> subst hr <;>
      right <;> simp only [ADDR_NARR,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
  · intro j; have hj : j.val < 37 := j.isLt
    apply (pm.2.2.2.2.2 j).of_memEqOutside hm <;> intro r hr <;> simp at hr <;> subst hr <;>
      right <;> simp only [N_CHAIN_LIKE,ADDR_NARR,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

-- Resolve the JAL using the source PC before constructing the next state.
private theorem stage_jal {image : Image} {base : Word} {code : List (BitVec 32)}
    (hc : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) {pc : Word} (hp : s.pc = pc) (target link : Word)
    (hidx : pc = base + BitVec.ofNat 64 (4 * idx))
    (ht : pc + signExtend21 off = target) (hl : pc + 4#64 = link) :
    Steps image s 1 1 ((s.setReg .x1 link).setPC target) := by
  have st := SgHtLeafSkipProof.sg_jal hc idx w off hw hd s (hp.trans hidx)
  have dest := (congrArg (· + signExtend21 off) hp).trans ht
  have ra := (congrArg (· + 4#64) hp).trans hl
  rw [dest, ra] at st
  exact st

private theorem stage_link (s : MachineState) (link target : Word) :
    ((s.setReg .x1 link).setPC target).getReg .x1 = link := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

theorem stage_spec {image : Image} (code : CodeAt image 0x369c#64 packCode)
    (div : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (p : ParsedSig) (s : MachineState) (pc : s.pc = 0x369c#64) (pm : ParsedSigInMem s p) :
    ∃ k c t, Steps image s k c t ∧ k ≤ 660 ∧ c ≤ 666 ∧
      t.pc = SG_PC_pack_sig ∧ t.getReg .x1 = 0x36cc#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1090,0x10a0)] s t ∧ ParsedSigInMem t (staged p) := by
  have pre := symRun_reloc loadQSym rfl (CodeAt.sub code 0 4 (by decide)) s (pc.trans (by decide)) (by trivial)
  let a := loadQSym.res.st.toState s (loadQSym.res.pc.eval s + (0x369c#64-0x1000#64))
  have ap : a.pc = 0x36ac#64 := rfl
  have ar : RegsPreserved [.x10,.x11,.x12,.x30] s a :=
    SymState.regsPreserved (show regFilePreserved [.x10,.x11,.x12,.x30] loadQSym.res.st.regs = true from rfl) s _
  have am : ∀ w, a.getMem w = s.getMem w := SymState.memEq_of_nil (show loadQSym.res.st.mem = [] from rfl) s _
  let b := (a.setReg .x1 0x36b0#64).setPC SG_PC_divmod_128_64
  have call : Steps image a 1 1 b :=
    stage_jal code 4 0xb4cfe0ef#32 0x1fe34c#21 rfl rfl a ap SG_PC_divmod_128_64 0x36b0#64
      (by decide) (by decide) (by decide)
  have bra : b.getReg .x1 = 0x36b0#64 := stage_link a 0x36b0#64 SG_PC_divmod_128_64
  have br : RegsPreserved [.x1] a b := fun r hr => by
    dsimp only [b]; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr (by simp [e]))]
  have bm : ∀ w, b.getMem w = a.getMem w := fun _ => rfl
  let lo := BitVec.ofNat 64 (p.authTopRem % 2^64)
  let hi := BitVec.ofNat 64 (p.authTopRem / 2^64)
  have hr := pm.2.2.2.1 (0 : Fin N_CARRY_TOTAL)
  have a10 : a.getReg .x10 = lo := by change s.getMem 0x1090#64 = lo; exact hr.1
  have a11 : a.getReg .x11 = hi := by change s.getMem 0x1098#64 = hi; exact hr.2
  have a12 : a.getReg .x12 = BitVec.ofNat 64 161 := rfl
  have a30 : a.getReg .x30 = 0x1000#64 := rfl
  obtain ⟨d,k,c,hk,hc,run,dp,d10,d11,_,dr,dm⟩ := divmod128_64_spec div b rfl
    lo hi 161 (by decide) (by decide) ((br .x10 (by decide)).trans a10) ((br .x11 (by decide)).trans a11)
    ((br .x12 (by decide)).trans a12)
  have aligned : 0x36b0#64 &&& ~~~1#64 = 0x36b0#64 := bv_ret_align code 5
  have dpc : d.pc = 0x36b0#64 := dp.trans ((congrArg (fun w : Word => w &&& ~~~1#64) bra).trans aligned)
  have d30 : d.getReg .x30 = 0x1000#64 := (dr .x30 (by decide)).trans ((br .x30 (by decide)).trans a30)
  have hv : lo.toNat + hi.toNat * 2^64 = p.authTopRem % 2^128 := by
    simp only [lo,hi,BitVec.toNat_ofNat]; omega
  rw [hv] at d10 d11
  obtain ⟨sl,sh⟩ := shift_words ((p.authTopRem % 2^128)/161)
  have mid := symRun_reloc storeZSym rfl (CodeAt.sub code 5 6 (by decide)) d (dpc.trans (by decide)) (by
    dsimp only [Result.obligs,storeZSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]; rw [d30] <;> decide)
  let e := storeZSym.res.st.toState d (storeZSym.res.pc.eval d + (0x36b0#64-0x1000#64))
  have ep : e.pc = 0x36c8#64 := rfl
  have er : RegsPreserved [.x5,.x10,.x11] d e :=
    SymState.regsPreserved (show regFilePreserved [.x5,.x10,.x11] storeZSym.res.st.regs = true from rfl) d _
  have em : MemEqOutside [(0x1090,0x10a0)] d e := by
    apply SymState.memEqOutside
    intro kv hkv w hdis
    have hh := hdis (0x1090,0x10a0) (by simp)
    dsimp only [storeZSym.res] at hkv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl <;> (dsimp only [Addr.eval,E.eval]; rw [d30]; intro h; subst h; simp at hh)
  let t := (e.setReg .x1 0x36cc#64).setPC SG_PC_pack_sig
  have pack : Steps image e 1 1 t :=
    stage_jal code 11 0xa3dff0ef#32 0x1ffa3c#21 rfl rfl e ep SG_PC_pack_sig 0x36cc#64
      (by decide) (by decide) (by decide)
  have tra : t.getReg .x1 = 0x36cc#64 := stage_link e 0x36cc#64 SG_PC_pack_sig
  have tr : RegsPreserved [.x1] e t := fun r hr => by
    dsimp only [t]; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  have tm : ∀ w, t.getMem w = e.getMem w := fun _ => rfl
  have allMem : MemEqOutside [(0x1090,0x10a0)] s t := fun w hw =>
    (tm w).trans ((em w hw).trans ((dm w).trans ((bm w).trans (am w))))
  have er' : RegsPreserved callerClob s b := RegsPreserved.trans ar br (by decide) (by decide)
  have dt : RegsPreserved callerClob b e := RegsPreserved.trans dr er (by decide) (by decide)
  refine ⟨_,_,t,((((pre.trans call).trans run).trans mid).trans pack),
    by dsimp only [loadQSym.res,storeZSym.res]; omega,
    by dsimp only [loadQSym.res,storeZSym.res]; omega,rfl,tra,
    RegsPreserved.trans (RegsPreserved.trans er' dt (fun _ h => h) (fun _ h => h)) tr (fun _ h => h) (by decide),
    allMem,stage_memory pm allMem ?_ ?_⟩
  · rw [tm]; change memEval d storeZSym.res.st.mem 0x1090#64 = _
    simp only [storeZSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d30,BitVec.reduceAdd,
      BitVec.reduceEq,↓reduceIte,d10,d11]; exact sl
  · rw [tm]; change memEval d storeZSym.res.st.mem 0x1098#64 = _
    simp only [storeZSym.res,memEval,Addr.eval,E.eval,BinOp.eval,d30,BitVec.reduceAdd,
      BitVec.reduceEq,↓reduceIte,d10,d11]; exact sh

def packCompactRange (sp : Word) := (0x1090,0x10a0) :: packSigRange sp

attribute [local irreducible] readBuffer compactWide encodeSig wideForPack

-- Compose the two byte equalities with a variable for the Wide word. Rewriting
-- under compactWide can otherwise expose its fold over the full output.
private theorem splice_output (p : ParsedSig) (s t : MachineState) (wide : Sig)
    (splice : readBuffer t 80 S_BYTES = compactWide (readBuffer s 80 WIDE_BYTES))
    (packed : readBuffer s 80 WIDE_BYTES = wide)
    (encoded : wide = encodeWide (wideForPack p)) :
    readBuffer t 80 S_BYTES = encodeCompactSig p := by
  unfold encodeCompactSig
  exact splice.trans (congrArg compactWide (packed.trans encoded))

/-- Both the runtime and its frame are unconditional. Byte correctness is conditional only on the
    Wide staging bound, which the signing invariant establishes on semantic success. -/
theorem pack_compact_spec (bits : CompactBits) {image : Image} (ps : PackSigCode image)
    (code : CodeAt image 0x369c#64 packCode) (splice : CodeAt image 0x36cc#64 spliceCode)
    (div : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64) (p : ParsedSig)
    (sp : Word) (h8 : sp.toNat % 8 = 0) (hlo : 0x100080 ≤ sp.toNat) (hhi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (pc : s.pc = 0x369c#64) (hsp : s.getReg .x2 = sp)
    (ro : RodataAt s) (pm : ParsedSigInMem s p) :
    ∃ k c t, Steps image s k c t ∧ k ≤ 48194 ∧ c ≤ 58200 ∧ t.pc = 0x12cc#64 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (packCompactRange sp) s t ∧
      (Encodable (wideForPack p) → readBuffer t 80 S_BYTES = encodeCompactSig p) := by
  obtain ⟨ks,cs,u,st,hks,hcs,up,ura,ur,um,upm⟩ := stage_spec code div p s pc pm
  obtain ⟨kp,cp,v,pack,hkp,hcp,vpc,vr,vm,buf⟩ :=
    packSig_spec_cond ps (staged p) sp h8 hlo hhi u up ((ur _ (by decide)).trans hsp)
      (ro.of_memEqOutside um (fun r hr => by simp at hr; subst hr; decide)) upm
  have aligned : 0x36cc#64 &&& ~~~1#64 = 0x36cc#64 := by decide
  have vp : v.pc = 0x36cc#64 := vpc.trans ((congrArg (fun w : Word => w &&& ~~~1#64) ura).trans aligned)
  obtain ⟨t,sc,tp,tr,bytes,m,_⟩ := compact_spec splice v vp
  refine ⟨_,_,t,(st.trans pack).trans sc,by omega,by omega,tp,
    RegsPreserved.trans (RegsPreserved.trans ur vr (fun _ h => h) (fun _ h => h)) tr (fun _ h => h) (by decide),?_,?_⟩
  · intro a ha
    rw [m a (fun r hr => by
      simp at hr; subst hr
      rcases ha (0x50,0xb60) (by simp [packCompactRange,packSigRange]) with h | h
      · left; exact lt_trans h (by decide)
      · right; exact h),
      vm a (fun r hr => ha r (List.mem_cons_of_mem _ hr)),
      um a (fun r hr => by simp at hr; subst hr; exact ha _ (List.mem_cons_self ..))]
  · intro hp
    have he := staged_eq_wide hp
    have enc : Encodable (staged p) := (congrArg Encodable he).mpr hp
    exact splice_output p v t (encodeWide (staged p))
      (readBuffer_compact bits bytes) (buf enc) (congrArg encodeWide he)

end ShrincsGolfCandidate.M167_2832.Machine.SVCompact
