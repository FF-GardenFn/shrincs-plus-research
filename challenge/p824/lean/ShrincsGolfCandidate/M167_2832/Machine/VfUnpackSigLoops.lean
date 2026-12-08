-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

/-!
# `M167_2832` `CODE_unpack_sig` `SMALL174` Loop Specifications (`VfUnpackSigLoops.lean`)

1. `us_load_limbs_loop` (`[16..22]`): loads 41 × 4 B LE limbs into `ADDR_SMALL_LIMBS[0..40]`.
2. `us_head_loop` (`[33..42]`): extracts 10 head digits via `RO_SMALL_HEAD[0..9]` at `n = 42`.
3. `us_167_loop` (`[69..97]`): extracts `41 × 4 = 164` base-136 digits (`15..178`) with 5-tier
   limb shrinkage (`39 → 30 → 20 → 11 → 2 → 1`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def usLoadPre  : List (BitVec 32) := sliceCode CODE_unpack_sig 16 2
private def usLoadPost : List (BitVec 32) := sliceCode CODE_unpack_sig 19 4
private def usHeadPre  : List (BitVec 32) := sliceCode CODE_unpack_sig 33 4
private def usHeadPost : List (BitVec 32) := sliceCode CODE_unpack_sig 38 5
private def us167Chk0  : List (BitVec 32) := sliceCode CODE_unpack_sig 69 3
private def us167Chk1  : List (BitVec 32) := sliceCode CODE_unpack_sig 72 3
private def us167Chk2  : List (BitVec 32) := sliceCode CODE_unpack_sig 75 3
private def us167Chk3  : List (BitVec 32) := sliceCode CODE_unpack_sig 78 3
private def us167Chk4  : List (BitVec 32) := sliceCode CODE_unpack_sig 81 1
private def us167SetA0 : List (BitVec 32) := sliceCode CODE_unpack_sig 82 1
private def us167Post  : List (BitVec 32) := sliceCode CODE_unpack_sig 84 14

shrincs_block usSymLoadPre  := symRun {} usLoadPre  0x1000#64 4
shrincs_block usSymLoadPost := symRun {} usLoadPost 0x1000#64 6
shrincs_block usSymHeadPre  := symRun {} usHeadPre  0x1000#64 6
shrincs_block usSymHeadPost := symRun {} usHeadPost 0x1000#64 8
shrincs_block usSym167Chk0  := symRun {} us167Chk0  0x1000#64 5
shrincs_block usSym167Chk1  := symRun {} us167Chk1  0x1000#64 5
shrincs_block usSym167Chk2  := symRun {} us167Chk2  0x1000#64 5
shrincs_block usSym167Chk3  := symRun {} us167Chk3  0x1000#64 5
shrincs_block usSym167Chk4  := symRun {} us167Chk4  0x1000#64 3
shrincs_block usSym167SetA0 := symRun {} us167SetA0 0x1000#64 3
shrincs_block usSym167Post  := symRun {} us167Post  0x1000#64 18

private theorem usIndepLoadPre  : allPcIndep usLoadPre  = true := rfl
private theorem usIndepLoadPost : allPcIndep usLoadPost = true := rfl
private theorem usIndepHeadPre  : allPcIndep usHeadPre  = true := rfl
private theorem usIndepHeadPost : allPcIndep usHeadPost = true := rfl
private theorem usIndep167Chk0  : allPcIndep us167Chk0  = true := rfl
private theorem usIndep167Chk1  : allPcIndep us167Chk1  = true := rfl
private theorem usIndep167Chk2  : allPcIndep us167Chk2  = true := rfl
private theorem usIndep167Chk3  : allPcIndep us167Chk3  = true := rfl
private theorem usIndep167Chk4  : allPcIndep us167Chk4  = true := rfl
private theorem usIndep167SetA0 : allPcIndep us167SetA0 = true := rfl
private theorem usIndep167Post  : allPcIndep us167Post  = true := rfl

private theorem usMemLoadPre  : usSymLoadPre.res.st.mem  = [] := rfl
private theorem usMemHeadPre  : usSymHeadPre.res.st.mem  = [] := rfl
private theorem usMem167Chk0  : usSym167Chk0.res.st.mem  = [] := rfl
private theorem usMem167Chk1  : usSym167Chk1.res.st.mem  = [] := rfl
private theorem usMem167Chk2  : usSym167Chk2.res.st.mem  = [] := rfl
private theorem usMem167Chk3  : usSym167Chk3.res.st.mem  = [] := rfl
private theorem usMem167Chk4  : usSym167Chk4.res.st.mem  = [] := rfl
private theorem usMem167SetA0 : usSym167SetA0.res.st.mem = [] := rfl

private theorem us_jal_18 : CODE_unpack_sig[18]? = some 0xea1ff0ef#32 := by decide
private theorem us_jal_37 : CODE_unpack_sig[37]? = some 0xf2dff0ef#32 := by decide
private theorem us_jal_83 : CODE_unpack_sig[83]? = some 0xe75ff0ef#32 := by decide

private theorem dec_jal_18 : decodeInstruction 0xea1ff0ef#32 = some (.base (.JAL .x1 0x1ffea0#21)) := rfl
private theorem dec_jal_37 : decodeInstruction 0xf2dff0ef#32 = some (.base (.JAL .x1 0x1fff2c#21)) := rfl
private theorem dec_jal_83 : decodeInstruction 0xe75ff0ef#32 = some (.base (.JAL .x1 0x1ffe74#21)) := rfl

/-- Loop `[16..22]` loading limbs `0..40` (41 × 4 B LE via `load_le_bytes`). -/
theorem us_load_limbs_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig) :
<<<<<<< ours
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 43) (s : MachineState),
      readBuffer s 80 WIDE_BYTES = raw →
||||||| base
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 43) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
=======
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 41) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
>>>>>>> theirs
      s.pc = base + BitVec.ofNat 64 (4 * 16) →
      s.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * k) →
      s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x18 = BitVec.ofNat 64 0x1948 →
      (∀ i < k, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps image s (36 * (rem + 1)) (36 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 23) ∧
        t.getReg .x8 = BitVec.ofNat 64 0xb56 ∧
        t.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 41) ∧
        (∀ i < 41, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x28] s t ∧
<<<<<<< ours
        MemEqOutside [(0x1800 + 8 * k, 0x1958)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 43) (s : MachineState)
      (hraw : readBuffer s 80 WIDE_BYTES = raw)
||||||| base
        MemEqOutside [(0x1800 + 8 * k, 0x1958)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 43) (s : MachineState)
      (hraw : readBuffer s 80 S_BYTES = raw)
=======
        MemEqOutside [(0x1800 + 8 * k, 0x1948)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 41) (s : MachineState)
      (hraw : readBuffer s 80 S_BYTES = raw)
>>>>>>> theirs
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 16))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * k))
      (hx9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k))
      (hx18 : s.getReg .x18 = BitVec.ofNat 64 0x1948)
      (hpre : ∀ i < k, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)),
      ∃ u : MachineState,
        Steps image s 36 36 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 41 then 16 else 23)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * (k + 1)) ∧
        u.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) ∧
        (∀ i < k + 1, u.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x28] s u ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * (k + 1))] s u := by
    intro k hk s hraw hpc hx8 hx9 hx18 hpre
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) usLoadPre := by
      simpa [usLoadPre, sliceCode] using CodeAt.sub hcode 16 2 (by decide)
    have hstP := symRun_reloc usSymLoadPre usIndepLoadPre hsubP s hpc
      (by simp [Result.obligs, usSymLoadPre.res, Oblig.all])
    set u1 := usSymLoadPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemLoadPre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hu1, SymState.toState_pc, usSymLoadPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1ffea0#21)) := by
      rw [CodeAt.fetch_at hcode 18 _ us_jal_18 u1 hu1pc, dec_jal_18]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffea0#21) with hu2
    have hu2pc : u2.pc = base - 0x118#64 := by
      change u1.pc + signExtend21 0x1ffea0#21 = base - 0x118#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 18) + signExtend21 0x1ffea0#21 = -0x118#64 by decide,
        ← sub_eq_add_neg]
    obtain ⟨u3, hstL, hu3pc, hu3_10, hregL, hmemL⟩ :=
      loadLeBytes_spec hllb u2 hu2pc (BitVec.ofNat 64 (0xab2 + 4 * k)) 4 (by decide) (by decide)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymLoadPre.res, RegFile.get, E.eval, BinOp.eval, hx8, BitVec.add_zero])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSymLoadPre.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 19) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 18 (by decide)
    have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by
      rw [hmemL, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hraw2 : readBuffer u2 80 WIDE_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD u2 80 WIDE_BYTES b hb, readBuffer_getLsbD s 80 WIDE_BYTES b hb]
      unfold MachineState.getByte; rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hu3_10' : u3.getReg .x10 =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * k)) % 2 ^ 32) := by
      rw [hu3_10, bv_ofNat_toNat_of_lt (by omega), small_limb4_of_readBuffer hraw2 k hk]
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * k) := by
      rw [hregL .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) := by
      rw [hregL .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_18 : u3.getReg .x18 = BitVec.ofNat 64 0x1948 := by
      rw [hregL .x18 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x18 (by decide), hx18]
    have haddrK_toNat : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) usLoadPost := by
      simpa [usLoadPost, sliceCode] using CodeAt.sub hcode 19 4 (by decide)
    have hoblQ : usSymLoadPost.res.obligs u3 := by
      simp only [Result.obligs, usSymLoadPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_9, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddrK_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrK_toNat]; omega)
    have hstQ := symRun_reloc usSymLoadPost usIndepLoadPost hsubQ u3 hu3pc' hoblQ
    set u4 := usSymLoadPost.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x8, .x9] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hnext9 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_LIMBS + BitVec.ofNat 64 ·) (by omega)
    have hult_eq : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1))).ult (BitVec.ofNat 64 0x1948) = decide (k + 1 < 41) := by
      have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1))).toNat = 0x1800 + 8 * (k + 1) := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, bv_ofNat_toNat_of_lt (by decide : 0x1948 < 2 ^ 64)]
      by_cases h : k + 1 < 41
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    have hmem_s4 : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * (k + 1))] s u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymLoadPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu3_9, BitVec.add_zero] at h1
        rw [haddrK_toNat] at h1; omega), hmem3]
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstL.trans hstQ)))
        (by rw [show usSymLoadPre.res.steps = 2 from rfl, show usSymLoadPost.res.steps = 4 from rfl])
        (by rw [show usSymLoadPre.res.cycles = 2 from rfl, show usSymLoadPost.res.cycles = 4 from rfl]),
      by simp only [hu4, SymState.toState_pc, usSymLoadPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_9, hu3_18, hnext9, hult_eq]
         by_cases h : k + 1 < 41
         · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSymLoadPost.res, RegFile.get, E.eval, BinOp.eval, hu3_8,
           show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
         exact congrArg (BitVec.ofNat 64) (by omega),
      by simp only [hu4, SymState.toState_getReg, usSymLoadPost.res, RegFile.get, E.eval, BinOp.eval, hu3_9, hnext9],
      fun i hi => by
        by_cases hik : i = k
        · subst hik
          simp only [hu4, SymState.toState_getMem, usSymLoadPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu3_9, hu3_10', BitVec.add_zero, ↓reduceIte]
        · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; subst hr; omega)]
          exact hpre i (by omega),
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregL r (by intro h; apply hr; simp [loadLeBytesClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hraw hpc hx8 hx9 hx18 hpre
    have hk40 : k = 40 := by omega
    subst hk40
    obtain ⟨u, hst, hupc, hu8, hu9, hlim, hreg, hmem⟩ := hstep1 40 (by decide) s hraw hpc hx8 hx9 hx18 hpre
    exact ⟨u, hst, by simpa using hupc, by simpa using hu8, hu9, hlim, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hraw hpc hx8 hx9 hx18 hpre
    obtain ⟨u, hst1, hupc, hu8, hu9, hlim1, hreg1, hmem1⟩ := hstep1 k (by omega) s hraw hpc hx8 hx9 hx18 hpre
    have hrawU : readBuffer u 80 WIDE_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD u 80 WIDE_BYTES b hb, readBuffer_getLsbD s 80 WIDE_BYTES b hb]
      unfold MachineState.getByte
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold WIDE_BYTES at hb; omega)]
                      unfold WIDE_BYTES at hb; omega)]
    obtain ⟨t, hstT, htpc, ht8, ht9, htLim, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hrawU (by simpa [show k + 1 < 41 by omega] using hupc) hu8 hu9
        (by rw [hreg1 .x18 (by decide), hx18]) hlim1
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ht8, ht9, htLim,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
            hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-- Loop `[33..42]` extracting the 10 head digits via `RO_SMALL_HEAD[0..9]` at `n = 42`. -/
theorem us_head_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 10) (s : MachineState),
      RodataAt s →
      LimbsInMem s 42 (v0 / (smallHeadList.take k).prod) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) k →
      s.pc = base + BitVec.ofNat 64 (4 * 33) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 10#64 →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ t : MachineState,
        Steps image s (354 * (rem + 1)) (606 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
        LimbsInMem t 42 (v0 / smallHeadList.prod) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 10 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a50)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 10) (s : MachineState)
      (hro : RodataAt s)
      (hlimbs : LimbsInMem s 42 (v0 / (smallHeadList.take k).prod))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) k)
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 33))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 10#64)
      (hx18 : s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD)
      (hx19 : s.getReg .x19 = ADDR_SMALL_DIGS),
      ∃ u : MachineState,
        Steps image s 354 606 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 10 then 33 else 43)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        LimbsInMem u 42 (v0 / (smallHeadList.take (k + 1)).prod) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (k + 1) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] s u := by
    intro k hk s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hk8 : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
      rw [bv_shl_ofNat_eq k 3 (by decide) (by omega), show k * 2 ^ 3 = 8 * k by omega]
    have hro_addr_toNat : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k)).toNat = 0xffffb0 + 8 * k := by
      rw [BitVec.toNat_add, show (DATA_BASE + RO_SMALL_HEAD).toNat = 0xffffb0 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) usHeadPre := by
      simpa [usHeadPre, sliceCode] using CodeAt.sub hcode 33 4 (by decide)
    have hoblP : usSymHeadPre.res.obligs s := by
      simp only [Result.obligs, usSymHeadPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hro_addr_toNat]; unfold MEMORY_BYTES; omega) (by rw [hro_addr_toNat]; omega)
    have hstP := symRun_reloc usSymHeadPre usIndepHeadPre hsubP s hpc hoblP
    set u1 := usSymHeadPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x5, .x6, .x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemHeadPre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 37) := by
      simp only [hu1, SymState.toState_pc, usSymHeadPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1fff2c#21)) := by
      rw [CodeAt.fetch_at hcode 37 _ us_jal_37 u1 hu1pc, dec_jal_37]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fff2c#21) with hu2
    have hu2pc : u2.pc = base - 0x40#64 := by
      change u1.pc + signExtend21 0x1fff2c#21 = base - 0x40#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 37) + signExtend21 0x1fff2c#21 = -0x40#64 by decide,
        ← sub_eq_add_neg]
    have hradB := smallHeadRad_bounds k hk
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml 42 (v0 / (smallHeadList.take k).prod) (smallHeadRad k) (by decide) (by decide)
        hradB.1 hradB.2 u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymHeadPre.res, RegFile.get, E.eval, BinOp.eval,
              hx8, hx18, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, hro.smallHead k hk])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSymHeadPre.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 38) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 37 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 10#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_19 : u3.getReg .x19 = ADDR_SMALL_DIGS := by
      rw [hregD .x19 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x19 (by decide), hx19]
    have hdigAddr_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) usHeadPost := by
      simpa [usHeadPost, sliceCode] using CodeAt.sub hcode 38 5 (by decide)
    have hoblQ : usSymHeadPost.res.obligs u3 := by
      simp only [Result.obligs, usSymHeadPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_8, hu3_19, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdigAddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdigAddr_toNat]; omega)
    have hstQ := symRun_reloc usSymHeadPost usIndepHeadPost hsubQ u3 hu3pc' hoblQ
    set u4 := usSymHeadPost.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymHeadPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu3_8, hu3_19, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hk8, BitVec.add_zero] at h1
        rw [hdigAddr_toNat] at h1; omega)]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hprod_step : (smallHeadList.take k).prod * smallHeadRad k = (smallHeadList.take (k + 1)).prod := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.toList_some,
        List.prod_append, List.prod_singleton, smallHeadRad_eq k hk,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.getD_some]
    have hdig_k : (v0 / (smallHeadList.take k).prod) % smallHeadRad k =
        (FracCodec.decode smallRadList v0).getD k 0 := by
      have hdrop : smallHeadList.drop k = smallHeadList[k]'(by rw [smallHeadList_len]; exact hk) :: smallHeadList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by rw [smallHeadList_len]; exact hk)
      have hrad_k : smallHeadRad k = smallHeadList[k]'(by rw [smallHeadList_len]; exact hk) := by
        rw [smallHeadRad_eq k hk, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.getD_some]
      have hsplit : smallHeadList = smallHeadList.take k ++ (smallHeadRad k :: smallHeadList.drop (k + 1)) := by
        rw [hrad_k, ← hdrop, List.take_append_drop]
      have hrad_split : smallRadList = smallHeadList.take k ++
          (smallHeadRad k :: (smallHeadList.drop (k + 1) ++ List.replicate 5 146 ++ List.replicate 166 136)) := by
        conv_lhs => rw [smallRadList_eq_split, hsplit]
        simp only [List.append_assoc, List.cons_append]
      have hlen : (FracCodec.decode (smallHeadList.take k) v0).length = k := by
        rw [FracCodec.length_decode, List.length_take]; simp [smallHeadList_len]; omega
      conv_rhs => rw [hrad_split, decode_append, FracCodec.decode_cons]
      have hget := decode_getD_append_right (FracCodec.decode (smallHeadList.take k) v0)
        ((v0 / (smallHeadList.take k).prod) % smallHeadRad k ::
          FracCodec.decode (smallHeadList.drop (k + 1) ++ List.replicate 5 146 ++ List.replicate 166 136)
            (v0 / (smallHeadList.take k).prod / smallHeadRad k)) 0
      rw [hlen, Nat.add_zero] at hget
      exact hget.symm
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 10#64 = decide (k + 1 < 10) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (10#64 : Word).toNat = 10 from rfl]
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSymHeadPre.res.steps = 4 from rfl, show usSymHeadPost.res.steps = 5 from rfl])
        (by rw [show usSymHeadPre.res.cycles = 4 from rfl, show usSymHeadPost.res.cycles = 5 from rfl]),
      by simp only [hu4, SymState.toState_pc, usSymHeadPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases h : k + 1 < 10
         · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSymHeadPost.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by rw [Nat.div_div_eq_div_mul, hprod_step] at hlimbs3
         exact hlimbs3.of_memEqOutside (by decide) hmemQ (by intro r hr; simp at hr; subst hr; omega),
      fun i hi => by
        by_cases hik : i = k
        · subst hik
          simp only [hu4, SymState.toState_getMem, usSymHeadPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu3_8, hu3_19, hu3_10, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, ↓reduceIte, hdig_k]
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i (by omega),
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hk9 : k = 9 := by omega
    subst hk9
    obtain ⟨u, hst, hupc, _, hlim, hdg, hreg, hmem⟩ := hstep1 9 (by decide) s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    exact ⟨u, hst, by simpa using hupc, by simpa [show smallHeadList.take 10 = smallHeadList from rfl] using hlim,
      hdg, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    obtain ⟨u, hst1, hupc, hu8, hlim1, hdg1, hreg1, hmem1⟩ :=
      hstep1 k (by omega) s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hroU : RodataAt u := hro.of_memEqOutside hmem1
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO <;> omega)
    obtain ⟨t, hstT, htpc, htLim, htDg, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hroU hlim1 hdg1 (by simpa [show k + 1 < 10 by omega] using hupc) hu8
        (by rw [hreg1 .x9 (by decide), hx9]) (by rw [hreg1 .x18 (by decide), hx18])
        (by rw [hreg1 .x19 (by decide), hx19])
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, htLim, htDg,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmem1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

/-- Limb-count schedule `nl(k)` for `us_167_loop` (`k = 0..40`). -/
def nl167 (k : Nat) : Nat :=
  if k < 10 then 39 else if k < 20 then 30 else if k < 30 then 20 else if k < 40 then 11 else 2

/-- Branch cascade `[69..82]` setting `a1 = nl167 k` and `a0 = 136^4`. -/
private theorem us167_select_nl {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig) (k : Nat) (hk : k < 41) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 69))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (136 ^ 4)) :
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 14 ∧
      Steps image s st st t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 83) ∧
      t.getReg .x10 = BitVec.ofNat 64 (136 ^ 4) ∧
      t.getReg .x11 = BitVec.ofNat 64 (nl167 k) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) us167Chk0 := by
    simpa [us167Chk0, sliceCode] using CodeAt.sub hcode 69 3 (by decide)
  have hst0 := symRun_reloc usSym167Chk0 usIndep167Chk0 hsub0 s hpc
    (by simp [Result.obligs, usSym167Chk0.res, Oblig.all])
  set u0 := usSym167Chk0.res.st.toState s _ with hu0
  have hreg0 : RegsPreserved [.x5, .x11] s u0 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil usMem167Chk0 s _
  have finish : ∀ (u : MachineState) (stPre : Nat), stPre ≤ 13 →
      Steps image s stPre stPre u →
      u.pc = base + BitVec.ofNat 64 (4 * 82) →
      u.getReg .x11 = BitVec.ofNat 64 (nl167 k) →
      RegsPreserved [.x5, .x11] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, ∃ st : Nat, st ≤ 14 ∧ Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 83) ∧ t.getReg .x10 = BitVec.ofNat 64 (136 ^ 4) ∧
        t.getReg .x11 = BitVec.ofNat 64 (nl167 k) ∧ RegsPreserved [.x5, .x10, .x11] s t ∧
        (∀ a, t.getMem a = s.getMem a) := fun u stPre hle hstU hupc hu11 hregU hmemU => by
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 82)) us167SetA0 := by
      simpa [us167SetA0, sliceCode] using CodeAt.sub hcode 82 1 (by decide)
    have hstA := symRun_reloc usSym167SetA0 usIndep167SetA0 hsubA u hupc
      (by simp [Result.obligs, usSym167SetA0.res, Oblig.all])
    set t := usSym167SetA0.res.st.toState u _ with ht
    have hregA : RegsPreserved [.x10] u t := SymState.regsPreserved (by decide) u _
    exact ⟨t, stPre + 1, by omega,
      Steps.of_eq (hstU.trans hstA) (by rw [show usSym167SetA0.res.steps = 1 from rfl])
        (by rw [show usSym167SetA0.res.cycles = 1 from rfl]),
      by simp only [ht, SymState.toState_pc, usSym167SetA0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, usSym167SetA0.res, RegFile.get, E.eval, BinOp.eval,
           hregU .x20 (by decide), hx20, BitVec.add_zero],
      by rw [hregA .x11 (by decide), hu11],
      (hregU.mono (by decide)).trans (hregA.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil usMem167SetA0, hmemU]⟩
  by_cases h10 : k < 10
  · have hlt : (BitVec.ofNat 64 k).ult 10#64 = true := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (10#64 : Word).toNat = 10 from rfl, decide_eq_true h10]
    exact finish u0 3 (by decide)
      (Steps.of_eq hst0 (by rw [show usSym167Chk0.res.steps = 3 from rfl]) (by rw [show usSym167Chk0.res.cycles = 3 from rfl]))
      (by simp only [hu0, SymState.toState_pc, usSym167Chk0.res, E.eval, CmpOp.eval, hx8, hlt, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu0, SymState.toState_getReg, usSym167Chk0.res, RegFile.get, E.eval, nl167, h10, ↓reduceIte])
      hreg0 hmem0
  · have hlt0 : (BitVec.ofNat 64 k).ult 10#64 = false := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (10#64 : Word).toNat = 10 from rfl, decide_eq_false h10]
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 72) := by
      simp only [hu0, SymState.toState_pc, usSym167Chk0.res, E.eval, CmpOp.eval, hx8, hlt0, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 72)) us167Chk1 := by
      simpa [us167Chk1, sliceCode] using CodeAt.sub hcode 72 3 (by decide)
    have hst1 := symRun_reloc usSym167Chk1 usIndep167Chk1 hsub1 u0 hu0pc
      (by simp [Result.obligs, usSym167Chk1.res, Oblig.all])
    set u1 := usSym167Chk1.res.st.toState u0 _ with hu1
    have hreg1 : RegsPreserved [.x5, .x11] s u1 := hreg0.trans (SymState.regsPreserved (by decide) u0 _) (fun _ h => h) (fun _ h => h)
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil usMem167Chk1, hmem0]
    have hu0_8 : u0.getReg .x8 = BitVec.ofNat 64 k := by rw [hreg0 .x8 (by decide), hx8]
    by_cases h20 : k < 20
    · have hlt : (BitVec.ofNat 64 k).ult 20#64 = true := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (20#64 : Word).toNat = 20 from rfl, decide_eq_true h20]
      exact finish u1 6 (by decide)
        (Steps.of_eq (hst0.trans hst1) (by rw [show usSym167Chk0.res.steps = 3 from rfl, show usSym167Chk1.res.steps = 3 from rfl])
          (by rw [show usSym167Chk0.res.cycles = 3 from rfl, show usSym167Chk1.res.cycles = 3 from rfl]))
        (by simp only [hu1, SymState.toState_pc, usSym167Chk1.res, E.eval, CmpOp.eval, hu0_8, hlt, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu1, SymState.toState_getReg, usSym167Chk1.res, RegFile.get, E.eval, nl167, h10, h20, ↓reduceIte])
        hreg1 hmem1
    · have hlt1 : (BitVec.ofNat 64 k).ult 20#64 = false := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (20#64 : Word).toNat = 20 from rfl, decide_eq_false h20]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 75) := by
        simp only [hu1, SymState.toState_pc, usSym167Chk1.res, E.eval, CmpOp.eval, hu0_8, hlt1, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 75)) us167Chk2 := by
        simpa [us167Chk2, sliceCode] using CodeAt.sub hcode 75 3 (by decide)
      have hst2 := symRun_reloc usSym167Chk2 usIndep167Chk2 hsub2 u1 hu1pc
        (by simp [Result.obligs, usSym167Chk2.res, Oblig.all])
      set u2 := usSym167Chk2.res.st.toState u1 _ with hu2
      have hreg2 : RegsPreserved [.x5, .x11] s u2 := hreg1.trans (SymState.regsPreserved (by decide) u1 _) (fun _ h => h) (fun _ h => h)
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil usMem167Chk2, hmem1]
      have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 k := by rw [hreg1 .x8 (by decide), hx8]
      by_cases h30 : k < 30
      · have hlt : (BitVec.ofNat 64 k).ult 30#64 = true := by
          simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (30#64 : Word).toNat = 30 from rfl, decide_eq_true h30]
        exact finish u2 9 (by decide)
          (Steps.of_eq (hst0.trans (hst1.trans hst2))
            (by rw [show usSym167Chk0.res.steps = 3 from rfl, show usSym167Chk1.res.steps = 3 from rfl, show usSym167Chk2.res.steps = 3 from rfl])
            (by rw [show usSym167Chk0.res.cycles = 3 from rfl, show usSym167Chk1.res.cycles = 3 from rfl, show usSym167Chk2.res.cycles = 3 from rfl]))
          (by simp only [hu2, SymState.toState_pc, usSym167Chk2.res, E.eval, CmpOp.eval, hu1_8, hlt, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl)
          (by simp only [hu2, SymState.toState_getReg, usSym167Chk2.res, RegFile.get, E.eval, nl167, h10, h20, h30, ↓reduceIte])
          hreg2 hmem2
      · have hlt2 : (BitVec.ofNat 64 k).ult 30#64 = false := by
          simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (30#64 : Word).toNat = 30 from rfl, decide_eq_false h30]
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 78) := by
          simp only [hu2, SymState.toState_pc, usSym167Chk2.res, E.eval, CmpOp.eval, hu1_8, hlt2, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 78)) us167Chk3 := by
          simpa [us167Chk3, sliceCode] using CodeAt.sub hcode 78 3 (by decide)
        have hst3 := symRun_reloc usSym167Chk3 usIndep167Chk3 hsub3 u2 hu2pc
          (by simp [Result.obligs, usSym167Chk3.res, Oblig.all])
        set u3 := usSym167Chk3.res.st.toState u2 _ with hu3
        have hreg3 : RegsPreserved [.x5, .x11] s u3 := hreg2.trans (SymState.regsPreserved (by decide) u2 _) (fun _ h => h) (fun _ h => h)
        have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil usMem167Chk3, hmem2]
        have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 k := by rw [hreg2 .x8 (by decide), hx8]
        by_cases h40 : k < 40
        · have hlt : (BitVec.ofNat 64 k).ult 40#64 = true := by
            simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (40#64 : Word).toNat = 40 from rfl, decide_eq_true h40]
          exact finish u3 12 (by decide)
            (Steps.of_eq (hst0.trans (hst1.trans (hst2.trans hst3)))
              (by rw [show usSym167Chk0.res.steps = 3 from rfl, show usSym167Chk1.res.steps = 3 from rfl,
                      show usSym167Chk2.res.steps = 3 from rfl, show usSym167Chk3.res.steps = 3 from rfl])
              (by rw [show usSym167Chk0.res.cycles = 3 from rfl, show usSym167Chk1.res.cycles = 3 from rfl,
                      show usSym167Chk2.res.cycles = 3 from rfl, show usSym167Chk3.res.cycles = 3 from rfl]))
            (by simp only [hu3, SymState.toState_pc, usSym167Chk3.res, E.eval, CmpOp.eval, hu2_8, hlt, ↓reduceIte]
                exact bv_reloc_off base _ _ _ rfl)
            (by simp only [hu3, SymState.toState_getReg, usSym167Chk3.res, RegFile.get, E.eval, nl167, h10, h20, h30, h40, ↓reduceIte])
            hreg3 hmem3
        · have hlt3 : (BitVec.ofNat 64 k).ult 40#64 = false := by
            simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (40#64 : Word).toNat = 40 from rfl, decide_eq_false h40]
          have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 81) := by
            simp only [hu3, SymState.toState_pc, usSym167Chk3.res, E.eval, CmpOp.eval, hu2_8, hlt3, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsub4 : CodeAt image (base + BitVec.ofNat 64 (4 * 81)) us167Chk4 := by
            simpa [us167Chk4, sliceCode] using CodeAt.sub hcode 81 1 (by decide)
          have hst4 := symRun_reloc usSym167Chk4 usIndep167Chk4 hsub4 u3 hu3pc
            (by simp [Result.obligs, usSym167Chk4.res, Oblig.all])
          set u4 := usSym167Chk4.res.st.toState u3 _ with hu4
          have hreg4 : RegsPreserved [.x5, .x11] s u4 :=
            hreg3.trans ((SymState.regsPreserved (clob := [.x11]) (by decide) u3 _).mono (by decide)) (fun _ h => h) (fun _ h => h)
          have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil usMem167Chk4, hmem3]
          exact finish u4 13 le_rfl
            (Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hst3.trans hst4))))
              (by rw [show usSym167Chk0.res.steps = 3 from rfl, show usSym167Chk1.res.steps = 3 from rfl,
                      show usSym167Chk2.res.steps = 3 from rfl, show usSym167Chk3.res.steps = 3 from rfl,
                      show usSym167Chk4.res.steps = 1 from rfl])
              (by rw [show usSym167Chk0.res.cycles = 3 from rfl, show usSym167Chk1.res.cycles = 3 from rfl,
                      show usSym167Chk2.res.cycles = 3 from rfl, show usSym167Chk3.res.cycles = 3 from rfl,
                      show usSym167Chk4.res.cycles = 1 from rfl]))
            (by simp only [hu4, SymState.toState_pc, usSym167Chk4.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (by simp only [hu4, SymState.toState_getReg, usSym167Chk4.res, RegFile.get, E.eval, nl167, h10, h20, h30, h40, ↓reduceIte])
            hreg4 hmem4

/-- Loop `[69..97]` extracting `41 × 4 = 164` base-136 digits (`15..178`) with 5-tier limb shrinkage. -/
theorem us_167_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) (hv0 : v0 < 2 ^ 1336) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 41) (s : MachineState),
      LimbsInMem s (nl167 k) (v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * k))) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (15 + 4 * k) →
      s.pc = base + BitVec.ofNat 64 (4 * 69) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 41#64 →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k)) →
      s.getReg .x20 = BitVec.ofNat 64 (136 ^ 4) →
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 350 * (rem + 1) ∧ cyc ≤ 620 * (rem + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 98) ∧
        LimbsInMem t 1 (v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ 164)) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 179 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (15 + 4 * k), 0x1a00 + 8 * 179)] s t := by
  have h167_4_lt : (136 : Nat) ^ 4 < 2 ^ 32 := by decide
  have h167_4_pos : (0 : Nat) < 136 ^ 4 := by decide
  have hnl_bounds : ∀ k < 41, 1 ≤ nl167 k ∧ nl167 k ≤ 39 := fun k _ => by unfold nl167; split_ifs <;> omega
  have hshrink_next : ∀ k < 40,
      v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * (k + 1))) < 2 ^ (32 * nl167 (k + 1)) := fun k hk => by
    have hPpos : 0 < smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * (k + 1)) := by
      rw [smallHead_prod_val]; positivity
    have hmono : ∀ a b, a ≤ b →
        smallHeadList.prod * 146 ^ 5 * 136 ^ a ≤ smallHeadList.prod * 146 ^ 5 * 136 ^ b := fun a b hab =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hab)
    unfold nl167
    split_ifs with h1 h2 h3 h4
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_15 (Nat.mul_le_mul_right _ (by
        have := Nat.mul_le_mul_left (smallHeadList.prod * 146 ^ 5) (Nat.one_le_pow (4 * (k + 1)) 136 (by decide))
        simpa using this)))
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_167_10 (Nat.mul_le_mul_right _ (hmono 40 _ (by omega))))
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_167_20 (Nat.mul_le_mul_right _ (hmono 80 _ (by omega))))
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_167_30 (Nat.mul_le_mul_right _ (hmono 120 _ (by omega))))
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_167_40 (Nat.mul_le_mul_right _ (hmono 160 _ (by omega))))
  have hstep1 : ∀ (k : Nat) (hk : k < 41) (s : MachineState)
      (hlimbs : LimbsInMem s (nl167 k) (v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * k))))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) (15 + 4 * k))
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 69))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 41#64)
      (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k)))
      (hx20 : s.getReg .x20 = BitVec.ofNat 64 (136 ^ 4)),
      ∃ u : MachineState, ∃ st1 cyc1 : Nat,
        st1 ≤ 350 ∧ cyc1 ≤ 620 ∧
        Steps image s st1 cyc1 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 41 then 69 else 98)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        u.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * (k + 1))) ∧
        LimbsInMem u (nl167 k) (v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * (k + 1)))) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (15 + 4 * (k + 1)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (15 + 4 * k), 0x1a00 + 8 * (15 + 4 * (k + 1)))] s u := by
    intro k hk s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨u1, stSel, hstSel_le, hstSel, hu1pc, hu1_10, hu1_11, hregSel, hmemSel⟩ :=
      us167_select_nl hcode k hk s hpc hx8 hx20
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1ffe74#21)) := by
      rw [CodeAt.fetch_at hcode 83 _ us_jal_83 u1 hu1pc, dec_jal_83]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffe74#21) with hu2
    have hu2pc : u2.pc = base - 0x40#64 := by
      change u1.pc + signExtend21 0x1ffe74#21 = base - 0x40#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 83) + signExtend21 0x1ffe74#21 = -0x40#64 by decide,
        ← sub_eq_add_neg]
    have hnlB := hnl_bounds k hk
    set curV := v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * k))
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml (nl167 k) curV (136 ^ 4) hnlB.1 (by omega) h167_4_pos h167_4_lt u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSel]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_10])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_11])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 84) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 83 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregSel .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 41#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregSel .x9 (by decide), hx9]
    have hu3_18 : u3.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k)) := by
      rw [hregD .x18 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregSel .x18 (by decide), hx18]
    have hda_off : ∀ j < 4, ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k)) + BitVec.ofNat 64 (8 * j) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k + j)) := fun j _ => by
      rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have hda_toNat : ∀ j < 4, (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k + j))).toNat =
        0x1a00 + 8 * (15 + 4 * k + j) := fun j hj => by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hda_ne : ∀ j1 j2, j1 < 4 → j2 < 4 → j1 ≠ j2 →
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k + j1)) ≠
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k + j2)) := fun j1 j2 h1 h2 hne heq => by
      have h := congrArg BitVec.toNat heq; rw [hda_toNat j1 h1, hda_toNat j2 h2] at h; omega
    have hda_valid : ∀ j < 4, accessValid (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k + j))) 8 = true := fun j hj =>
      accessValid_of_nat _ 8 (by rw [hda_toNat j hj]; unfold MEMORY_BYTES; omega) (by rw [hda_toNat j hj]; omega)
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) us167Post := by
      simpa [us167Post, sliceCode] using CodeAt.sub hcode 84 14 (by decide)
    have hoblQ : usSym167Post.res.obligs u3 := by
      simp only [Result.obligs, usSym167Post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_18, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
        hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), and_true]
      exact ⟨hda_valid 3 (by decide), hda_valid 2 (by decide), hda_valid 1 (by decide),
             by simpa only [Nat.add_zero] using hda_valid 0 (by decide)⟩
    have hstQ := symRun_reloc usSym167Post usIndep167Post hsubQ u3 hu3pc' hoblQ
    set u4 := usSym167Post.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8, .x10, .x18] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * (15 + 4 * k), 0x1a00 + 8 * (15 + 4 * (k + 1)))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSym167Post.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu3_18, BitVec.add_zero,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
            hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)] at h1
          try rw [show 8 * (15 + 4 * k) = 8 * (15 + 4 * k + 0) by omega] at h1
          rw [hda_toNat _ (by decide)] at h1; omega))]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (15 + 4 * k), 0x1a00 + 8 * (15 + 4 * (k + 1)))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSel]
    have hq_lt64 : curV % 136 ^ 4 < 2 ^ 64 := lt_trans (Nat.mod_lt _ h167_4_pos) (by decide)
    have hq1_lt64 : (curV % 136 ^ 4) / 136 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt64
    have hq2_lt64 : ((curV % 136 ^ 4) / 136) / 136 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq1_lt64
    have hdm4 := div_mod_pow4 curV 136 (by decide)
    have hrad_split : smallRadList = (smallHeadList ++ List.replicate 5 146 ++ List.replicate (4 * k) 136) ++
        (136 :: 136 :: 136 :: 136 :: List.replicate (166 - 4 * (k + 1)) 136) := by
      rw [smallRadList_eq_split]
      have hrep : List.replicate 166 136 =
          List.replicate (4 * k) 136 ++ (136 :: 136 :: 136 :: 136 :: List.replicate (166 - 4 * (k + 1)) 136) := by
        conv_lhs => rw [show (166 : Nat) = 4 * k + (4 + (166 - 4 * (k + 1))) by omega, List.replicate_add, List.replicate_add]
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      rw [hrep]; simp only [List.append_assoc]
    have hpref_len : (smallHeadList ++ List.replicate 5 146 ++ List.replicate (4 * k) 136).length = 15 + 4 * k := by
      simp only [List.length_append, List.length_replicate, smallHeadList_len]
    have hpref_prod : (smallHeadList ++ List.replicate 5 146 ++ List.replicate (4 * k) 136).prod =
        smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * k) := by
      simp only [List.prod_append, List.prod_replicate]
    have hdig_at : ∀ j < 4, (FracCodec.decode smallRadList v0).getD (15 + 4 * k + j) 0 =
        match j with
        | 0 => curV % 136
        | 1 => (curV / 136) % 136
        | 2 => (curV / 136 ^ 2) % 136
        | _ => (curV / 136 ^ 3) % 136 := fun j hj => by
      conv_lhs => rw [hrad_split, decode_append, hpref_prod]
      have hlen : (FracCodec.decode (smallHeadList ++ List.replicate 5 146 ++ List.replicate (4 * k) 136) v0).length = 15 + 4 * k := by
        rw [FracCodec.length_decode]; exact hpref_len
      conv_lhs => arg 2; rw [← hlen]
      rw [decode_getD_append_right]
      simp only [FracCodec.decode_cons]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · change ((curV / 136) / 136) % 136 = (curV / 136 ^ 2) % 136
        rw [Nat.div_div_eq_div_mul]; rfl
      · change (((curV / 136) / 136) / 136) % 136 = (curV / 136 ^ 3) % 136
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k)) + 32#64 =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * (k + 1))) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
    have hlimbs_eq : curV / 136 ^ 4 = v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * (k + 1))) := by
      dsimp only [curV]; rw [Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hlimbs4 : LimbsInMem u4 (nl167 k) (v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * (k + 1)))) := by
      rw [hlimbs_eq] at hlimbs3
      exact hlimbs3.of_memEqOutside (by omega) hmemQ (by intro r hr; simp at hr; subst hr; omega)
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 41#64 = decide (k + 1 < 41) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (41#64 : Word).toNat = 41 from rfl]
    have h167_bv : (136#64 : Word) = BitVec.ofNat 64 136 := rfl
    have hda0 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (15 + 4 * k + 0)) := by simp
    refine ⟨u4, stSel + 1 + (8 + 8 * nl167 k) + 14, stSel + 1 + (8 + 14 * nl167 k) + 32,
      by omega, by omega,
      Steps.of_eq (hstSel.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSym167Post.res.steps = 14 from rfl]; omega)
        (by rw [show usSym167Post.res.cycles = 32 from rfl]; omega),
      by simp only [hu4, SymState.toState_pc, usSym167Post.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases hkn : k + 1 < 41
         · simp only [hkn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSym167Post.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by simp only [hu4, SymState.toState_getReg, usSym167Post.res, RegFile.get, E.eval, BinOp.eval, hu3_18, hnext18],
      hlimbs4,
      fun i hi => by
        by_cases hiold : i < 15 + 4 * k
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i hiold
        · rcases (show i = 15 + 4 * k + 0 ∨ i = 15 + 4 * k + 1 ∨ i = 15 + 4 * k + 2 ∨ i = 15 + 4 * k + 3 by omega) with
            rfl | rfl | rfl | rfl
          · rw [hdig_at 0 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym167Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [hda0, if_neg (hda_ne 0 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 2 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 1 (by decide) (by decide) (by decide)), if_pos rfl,
                h167_bv, rv64_remu_ofNat _ 136 hq_lt64 (by decide) (by decide), hdm4.1]
          · rw [hdig_at 1 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym167Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 1 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 1 2 (by decide) (by decide) (by decide)), if_pos trivial,
                h167_bv, rv64_divu_ofNat _ 136 hq_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 136 hq1_lt64 (by decide) (by decide), hdm4.2.1]
          · rw [hdig_at 2 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym167Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 2 3 (by decide) (by decide) (by decide)), if_pos trivial,
                h167_bv, rv64_divu_ofNat _ 136 hq_lt64 (by decide) (by decide),
                rv64_divu_ofNat _ 136 hq1_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 136 hq2_lt64 (by decide) (by decide), hdm4.2.2.1]
          · rw [hdig_at 3 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym167Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), ↓reduceIte,
              h167_bv, rv64_divu_ofNat _ 136 hq_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 136 hq1_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 136 hq2_lt64 (by decide) (by decide), hdm4.2.2.2.1],
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregSel r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hk40 : k = 40 := by omega
    subst hk40
    obtain ⟨u, st1, cyc1, hst1_le, hcyc1_le, hst1, hupc, _, _, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 40 (by decide) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hlimbs1 : LimbsInMem u 1 (v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ 164)) :=
      hlimbsU.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_167_41)
    exact ⟨u, st1, cyc1, by omega, by omega, hst1, by simpa using hupc, hlimbs1, hdigsU, hregU, hmemU⟩
  | succ rem ih =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨u, st1, cyc1, hst1_le, hcyc1_le, hst1, hupc, hu8, hu18, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 k (by omega) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hnl_le : nl167 (k + 1) ≤ nl167 k := by unfold nl167; split_ifs <;> omega
    have hlimbsN : LimbsInMem u (nl167 (k + 1)) (v0 / (smallHeadList.prod * 146 ^ 5 * 136 ^ (4 * (k + 1)))) :=
      hlimbsU.shrink hnl_le (hshrink_next k (by omega))
    obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, htLimbs, htDigs, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hlimbsN hdigsU (by simpa [show k + 1 < 41 by omega] using hupc)
        hu8 (by rw [hregU .x9 (by decide), hx9]) hu18 (by rw [hregU .x20 (by decide), hx20])
    exact ⟨t, st1 + stT, cyc1 + cycT, by omega, by omega, hst1.trans hstT, htpc, htLimbs, htDigs,
      hregU.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemU a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
