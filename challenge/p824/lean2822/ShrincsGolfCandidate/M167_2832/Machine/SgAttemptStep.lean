import ShrincsGolfCandidate.M167_2832.Machine.SgFastCheck

/-!
# `M167_2832` Sign Full Attempt Step Proof (`SgAttemptStep.lean`)

Proves `sg_attempt_spec` (`CODE_sg_start[115..172]`):
- Stores `rAt r0 trial` and `authTopRem`
- Calls `decode_hmsg_fields`, `bgs_sign`, `ht_sign`
- On `.exhausted`: the negative status −2 branches directly to `0x12bc` with no memo update.
- On `.found (.inr ps)`: the negative status −1 branches to `0x369c` with `ParsedSigInMem t ps`.
- On `.found (.inl fl)`: updates `badL3` / `badL2` bitmaps, increments `rejCnt`, and either exits
  at `0x12bc` (`sg_fail`) or runs `sg_prep_hbuf` back to `0x1134`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgAttemptStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMerkle
open ShrincsGolfCandidate.M167_2832.Machine.BgsSignProof
open ShrincsGolfCandidate.M167_2832.Machine.HtSignProof
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgFastCheck

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def sgAttP1Blk   : List (BitVec 32) := (CODE_sg_start.drop 115).take 13
private def sgAttR0Blk   : List (BitVec 32) := (CODE_sg_start.drop 128).take 3
private def sgAttR1Blk   : List (BitVec 32) := (CODE_sg_start.drop 131).take 2
private def sgAttP2Blk   : List (BitVec 32) := (CODE_sg_start.drop 133).take 5
private def sgPostHtBlk  : List (BitVec 32) := (CODE_sg_start.drop 141).take 1
private def sgChkFl3Blk  : List (BitVec 32) := (CODE_sg_start.drop 142).take 2
private def sgSetBL3Blk  : List (BitVec 32) := (CODE_sg_start.drop 144).take 10
private def sgChkFl2Blk  : List (BitVec 32) := (CODE_sg_start.drop 154).take 2
private def sgSetBL2Blk  : List (BitVec 32) := (CODE_sg_start.drop 156).take 11
private def sgRejIncBlk  : List (BitVec 32) := (CODE_sg_start.drop 167).take 3
private def sgRejLoopBlk : List (BitVec 32) := (CODE_sg_start.drop 170).take 2
private def sgRejFailBlk : List (BitVec 32) := (CODE_sg_start.drop 172).take 1

shrincs_block sgAttP1Sym   := symRun {} sgAttP1Blk   0x1000#64 16
shrincs_block sgAttR0Sym   := symRun {} sgAttR0Blk   0x1000#64 6
shrincs_block sgAttR1Sym   := symRun {} sgAttR1Blk   0x1000#64 4
shrincs_block sgAttP2Sym   := symRun {} sgAttP2Blk   0x1000#64 8
shrincs_block sgPostHtSym  := symRun {} sgPostHtBlk  0x1000#64 4
shrincs_block sgChkFl3Sym  := symRun {} sgChkFl3Blk  0x1000#64 4
shrincs_block sgSetBL3Sym  := symRun {} sgSetBL3Blk  0x1000#64 14
shrincs_block sgChkFl2Sym  := symRun {} sgChkFl2Blk  0x1000#64 4
shrincs_block sgSetBL2Sym  := symRun {} sgSetBL2Blk  0x1000#64 14
shrincs_block sgRejIncSym  := symRun {} sgRejIncBlk  0x1000#64 6
shrincs_block sgRejLoopSym := symRun {} sgRejLoopBlk 0x1000#64 4
shrincs_block sgRejFailSym := symRun {} sgRejFailBlk 0x1000#64 4

private theorem sgIndepAttP1   : allPcIndep sgAttP1Blk   = true := rfl
private theorem sgIndepAttR0   : allPcIndep sgAttR0Blk   = true := rfl
private theorem sgIndepAttR1   : allPcIndep sgAttR1Blk   = true := rfl
private theorem sgIndepAttP2   : allPcIndep sgAttP2Blk   = true := rfl
private theorem sgIndepPostHt  : allPcIndep sgPostHtBlk  = true := rfl
private theorem sgIndepChkFl3  : allPcIndep sgChkFl3Blk  = true := rfl
private theorem sgIndepSetBL3  : allPcIndep sgSetBL3Blk  = true := rfl
private theorem sgIndepChkFl2  : allPcIndep sgChkFl2Blk  = true := rfl
private theorem sgIndepSetBL2  : allPcIndep sgSetBL2Blk  = true := rfl
private theorem sgIndepRejInc  : allPcIndep sgRejIncBlk  = true := rfl
private theorem sgIndepRejLoop : allPcIndep sgRejLoopBlk = true := rfl
private theorem sgIndepRejFail : allPcIndep sgRejFailBlk = true := rfl

private theorem sgPresAttP1   : regFilePreserved [.x5, .x6, .x7, .x24, .x25] sgAttP1Sym.res.st.regs = true := rfl
private theorem sgPresAttR0   : regFilePreserved [.x6, .x7] sgAttR0Sym.res.st.regs = true := rfl
private theorem sgPresAttR1   : regFilePreserved [.x6, .x7] sgAttR1Sym.res.st.regs = true := rfl
private theorem sgPresAttP2   : regFilePreserved [.x5, .x10] sgAttP2Sym.res.st.regs = true := rfl
private theorem sgPresPostHt  : regFilePreserved [] sgPostHtSym.res.st.regs = true := rfl
private theorem sgPresChkFl3  : regFilePreserved [.x5] sgChkFl3Sym.res.st.regs = true := rfl
private theorem sgPresSetBL3  : regFilePreserved [.x6, .x7, .x28, .x29] sgSetBL3Sym.res.st.regs = true := rfl
private theorem sgPresChkFl2  : regFilePreserved [.x5] sgChkFl2Sym.res.st.regs = true := rfl
private theorem sgPresSetBL2  : regFilePreserved [.x6, .x7, .x28, .x29, .x30] sgSetBL2Sym.res.st.regs = true := rfl
private theorem sgPresRejInc  : regFilePreserved [.x5, .x20] sgRejIncSym.res.st.regs = true := rfl
private theorem sgPresRejLoop : regFilePreserved [.x18] sgRejLoopSym.res.st.regs = true := rfl
private theorem sgPresRejFail : regFilePreserved [] sgRejFailSym.res.st.regs = true := rfl

private theorem sgMemAttR0   : sgAttR0Sym.res.st.mem   = [] := rfl
private theorem sgMemAttR1   : sgAttR1Sym.res.st.mem   = [] := rfl
private theorem sgMemPostHt  : sgPostHtSym.res.st.mem  = [] := rfl
private theorem sgMemChkFl3  : sgChkFl3Sym.res.st.mem  = [] := rfl
private theorem sgMemChkFl2  : sgChkFl2Sym.res.st.mem  = [] := rfl
private theorem sgMemRejInc  : sgRejIncSym.res.st.mem  = [] := rfl
private theorem sgMemRejLoop : sgRejLoopSym.res.st.mem = [] := rfl
private theorem sgMemRejFail : sgRejFailSym.res.st.mem = [] := rfl

private def finishTest := SVSignCode.dispatchCode.take 2
private def finishFail := SVSignCode.dispatchCode.drop 2
shrincs_block hookSym := symRun {} SVSignCode.finishJump 0x1000#64 2
shrincs_block testSym := symRun {} finishTest 0x1000#64 3
shrincs_block abortSym := symRun {} finishFail 0x1000#64 2

private theorem finishHook_pc (s : MachineState) :
    hookSym.res.pc.eval s + (0x12c8#64 - 0x1000#64) = 0x3690#64 := by
  change 0x33c8#64 + (0x12c8#64 - 0x1000#64) = 0x3690#64
  decide

private theorem finishTest_pc (x : Word) (ok : Bool)
    (hx : x = if ok then -1#64 else -2#64) :
    (if x + 1#64 == 0#64 then 0x100c#64 else 0x1008#64) + (0x3690#64 - 0x1000#64) =
      (if ok then 0x369c#64 else 0x3698#64) := by
  subst x
  cases ok <;> decide

private theorem finishAbort_pc (s : MachineState) :
    abortSym.res.pc.eval s + (0x3698#64 - 0x1000#64) = 0x12bc#64 := by
  change 0xffffffffffffec24#64 + (0x3698#64 - 0x1000#64) = 0x12bc#64
  decide

/-- Both negative statuses arrive here. A WOTS retry never executes these instructions. -/
private theorem sg_finish_dispatch {image : Image} (hc : SignCode image) (ok : Bool)
    (s : MachineState) (hpc : s.pc = 0x12c8#64)
    (hstatus : s.getReg .x10 = if ok then -1#64 else -2#64) :
    ∃ t, Steps image s (if ok then 3 else 4) (if ok then 3 else 4) t ∧
      t.pc = (if ok then 0x369c#64 else 0x12bc#64) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hj := symRun_reloc hookSym rfl hc.finishJump s hpc (by trivial)
  let u := hookSym.res.st.toState s (hookSym.res.pc.eval s + (0x12c8#64 - 0x1000#64))
  have hu : u.pc = 0x3690#64 := finishHook_pc s
  have ur : RegsPreserved [] s u := SymState.regsPreserved (show regFilePreserved [] hookSym.res.st.regs = true from rfl) s _
  have um := SymState.memEq_of_nil (show hookSym.res.st.mem = [] from rfl) s (hookSym.res.pc.eval s + (0x12c8#64 - 0x1000#64))
  have testCode : CodeAt image 0x3690#64 finishTest := CodeAt.sub hc.dispatch 0 2 (by decide)
  have ht := symRun_reloc testSym rfl testCode u hu (by trivial)
  let v := testSym.res.st.toState u (testSym.res.pc.eval u + (0x3690#64 - 0x1000#64))
  have vr : RegsPreserved [.x5] u v := SymState.regsPreserved (show regFilePreserved [.x5] testSym.res.st.regs = true from rfl) u _
  have vm := SymState.memEq_of_nil (show testSym.res.st.mem = [] from rfl) u (testSym.res.pc.eval u + (0x3690#64 - 0x1000#64))
  have vu : v.pc = (if ok then 0x369c#64 else 0x3698#64) :=
    finishTest_pc (u.getReg .x10) ok ((ur .x10 (by decide)).trans hstatus)
  cases ok with
  | true =>
    exact ⟨v, Steps.of_eq (hj.trans ht) rfl rfl, vu, RegsPreserved.trans ur vr (by decide) (by decide),
      fun a => (vm a).trans (um a)⟩
  | false =>
    have failCode : CodeAt image 0x3698#64 finishFail := CodeAt.sub hc.dispatch 2 1 (by decide)
    have hf := symRun_reloc abortSym rfl failCode v vu (by trivial)
    exact ⟨_, Steps.of_eq ((hj.trans ht).trans hf) rfl rfl, finishAbort_pc v,
      RegsPreserved.trans (RegsPreserved.trans ur vr (by decide) (fun _ h => h))
        (SymState.regsPreserved (show regFilePreserved [] abortSym.res.st.regs = true from rfl) v _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil (show abortSym.res.st.mem = [] from rfl) v _ a).trans ((vm a).trans (um a))⟩

attribute [local irreducible] bgsSignFtsM signHtAllM signAttemptParsedM

theorem sg_attempt_spec {image : Image} (hc : SignCode image)
    (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (r0 : RVal) (trial rejCnt : Nat) (ht : trial < M_FTS) (hrej : rejCnt ≤ REJ_CAP)
    (badL3 : List Nat) (badL2 : List (Nat × Nat)) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = 0x11cc#64)
    (env : SgLoopEnv s skSeed msg l3Heap r0 trial rejCnt badL3 badL2)
    (hout : HOutAt s ans)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (mkGoodDigestOfAns ans).lf3.val)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (mkGoodDigestOfAns ans).lf2.val) :
    let gd := mkGoodDigestOfAns ans
    SimRun image s (signAttemptParsedM skSeed l3Heap (rAt r0 trial) gd) 1740000000
      (fun t res c =>
        c.steps ≤ 1740000000 ∧ c.cycles ≤ 1740000000 ∧
        match res with
        | .exhausted => t.pc = 0x12bc#64 ∧ t.getReg .x18 = BitVec.ofNat 64 trial ∧
            t.getReg .x20 = BitVec.ofNat 64 rejCnt ∧ BadL3InMem t badL3 ∧ BadL2InMem t badL2
        | .found (.inr ps) =>
          t.pc = 0x369c#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧ RodataAt t ∧ ParsedSigInMem t ps
        | .found (.inl fl) =>
          let badL3' := if fl = 3 then gd.lf3.val :: badL3 else badL3
          let badL2' := if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
          if rejCnt + 1 > REJ_CAP then t.pc = 0x12bc#64
          else if trial + 1 < M_FTS then
            t.pc = 0x1134#64 ∧
            SgLoopEnv t skSeed msg l3Heap r0 (trial + 1) (rejCnt + 1) badL3' badL2' ∧
            HMsgBufReady t msg
          else t.pc = 0x12bc#64) := by
  intro gd
  have hlf3_lt : gd.lf3.val < 416 := gd.lf3.isLt
  have hlf2_lt : gd.lf2.val < 512 := gd.lf2.isLt
  set carryW : Word := BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG)
  set authTopRem := (authTopStrip (l3Heap.topSib gd.lf3.val)).1
  -- 1. Prep `ADDR_R97` (`115..127`) + `ADDR_CARRY_REM[0]` (`128..137`) + `decode_hmsg_fields` (`138`)
  have hstP1 := symRun_reloc sgAttP1Sym sgIndepAttP1 (CodeAt.sub hc.sg 115 13 (by decide)) s (by rw [hpc]; decide) (by trivial)
  set s1 := sgAttP1Sym.res.st.toState s (sgAttP1Sym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 115)) - 0x1000#64))
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x24, .x25] s s1 := regsPreserved_of_sym sgPresAttP1 s _
  have hs1m : MemEqOutside [(0x1060, 0x1070)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgAttP1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (dsimp only [Addr.eval, E.eval]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hrW := rAt_add_words r0 trial (by unfold M_FTS at *; omega)
  have hs1_r0 : s1.getMem ADDR_R97 = BitVec.ofNat 64 ((rAt r0 trial).toNat % 2 ^ 64) := by
    rw [SymState.toState_getMem]; dsimp only [sgAttP1Sym.res, memEval, Addr.eval, ADDR_R97]
    simp only [BitVec.reduceEq, ↓reduceIte, E.eval, BinOp.eval, env.s0, env.s2]; exact hrW.2.1
  have hs1_r1 : s1.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 ((rAt r0 trial).toNat / 2 ^ 64) := by
    rw [SymState.toState_getMem]; dsimp only [sgAttP1Sym.res, memEval, Addr.eval, ADDR_R97]
    simp only [BitVec.reduceEq, ↓reduceIte, E.eval, BinOp.eval, CmpOp.eval, env.s0, env.s1, env.s2]; exact hrW.2.2.2
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 gd.lf3.val := by
    rw [SymState.toState_getReg]; dsimp only [sgAttP1Sym.res, RegFile.get, E.eval]; exact ha2
  have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 gd.lf2.val := by
    rw [SymState.toState_getReg]; dsimp only [sgAttP1Sym.res, RegFile.get, E.eval]; exact ha3
  have hs1_env : SgLoopEnv s1 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
    env.preserve hs1pr (by decide) hs1m (fun r hr => by simp at hr; subst hr; decide)
      (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
  have hshr8 : BitVec.ofNat 64 gd.lf3.val >>> ((8#64 : Word).toNat % 64) = BitVec.ofNat 64 (gd.lf3.val / 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (8#64 : Word).toNat % 64 = 8 from rfl, BitVec.toNat_ushiftRight,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hLoadRem : ∃ stR s2, Steps image s1 stR stR s2 ∧ stR ≤ 3 ∧ s2.pc = 0x1214#64 ∧
      s2.getReg .x6 = BitVec.ofNat 64 (authTopRem % 2 ^ 64) ∧
      s2.getReg .x7 = BitVec.ofNat 64 (authTopRem / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7] s1 s2 ∧ ∀ a, s2.getMem a = s1.getMem a := by
    by_cases hhi : gd.lf3.val / 256 = 0
    · have hs1pc : s1.pc = 0x1200#64 := by
        rw [SymState.toState_pc]; dsimp only [sgAttP1Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [ha2, hshr8, hhi]; decide)]
        dsimp only [E.eval]; decide
      have hstR := symRun_reloc sgAttR0Sym sgIndepAttR0 (CodeAt.sub hc.sg 128 3 (by decide)) s1 (by rw [hs1pc]; decide)
        (by dsimp only [Result.obligs, Oblig.all, sgAttR0Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs1_env.s5]; decide)
      set s2 := sgAttR0Sym.res.st.toState s1 (sgAttR0Sym.res.pc.eval s1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 128)) - 0x1000#64))
      have hts : authTopRem = (authTopStrip l3Heap.topRight).1 := by dsimp only [authTopRem]; unfold L3Heap.topSib; rw [if_pos hhi]
      exact ⟨_, s2, hstR, by dsimp only [sgAttR0Sym.res]; decide,
        by rw [SymState.toState_pc]; dsimp only [sgAttR0Sym.res, E.eval]; decide,
        by rw [SymState.toState_getReg]; dsimp only [sgAttR0Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_env.s5, hts]; exact hs1_env.topT.2.2.2.2.1,
        by rw [SymState.toState_getReg]; dsimp only [sgAttR0Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_env.s5, hts]; exact hs1_env.topT.2.2.2.2.2,
        regsPreserved_of_sym sgPresAttR0 s1 _, SymState.memEq_of_nil sgMemAttR0 s1 _⟩
    · have hs1pc : s1.pc = 0x120c#64 := by
        rw [SymState.toState_pc]; dsimp only [sgAttP1Sym.res]
        have hne0 : (BitVec.ofNat 64 (gd.lf3.val / 256) != 0#64) = true := by
          rw [bne_iff_ne]; intro heq; have htn := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega)] at htn; exact hhi htn
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [ha2, hshr8, hne0])]
        dsimp only [E.eval]; decide
      have hstR := symRun_reloc sgAttR1Sym sgIndepAttR1 (CodeAt.sub hc.sg 131 2 (by decide)) s1 (by rw [hs1pc]; decide)
        (by dsimp only [Result.obligs, Oblig.all, sgAttR1Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs1_env.s5]; decide)
      set s2 := sgAttR1Sym.res.st.toState s1 (sgAttR1Sym.res.pc.eval s1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 131)) - 0x1000#64))
      have hts : authTopRem = (authTopStrip l3Heap.topLeft).1 := by dsimp only [authTopRem]; unfold L3Heap.topSib; rw [if_neg hhi]
      exact ⟨_, s2, hstR, by dsimp only [sgAttR1Sym.res]; decide,
        by rw [SymState.toState_pc]; dsimp only [sgAttR1Sym.res, E.eval]; decide,
        by rw [SymState.toState_getReg]; dsimp only [sgAttR1Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_env.s5, hts]; exact hs1_env.topT.2.2.1,
        by rw [SymState.toState_getReg]; dsimp only [sgAttR1Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hs1_env.s5, hts]; exact hs1_env.topT.2.2.2.1,
        regsPreserved_of_sym sgPresAttR1 s1 _, SymState.memEq_of_nil sgMemAttR1 s1 _⟩
  obtain ⟨stR, s2, hstR, hstRLe, hs2pc, hs2_6, hs2_7, hs2pr1, hs2m1⟩ := hLoadRem
  have hstP2 := symRun_reloc sgAttP2Sym sgIndepAttP2 (CodeAt.sub hc.sg 133 5 (by decide)) s2 (by rw [hs2pc]; decide) (by trivial)
  set s3 := sgAttP2Sym.res.st.toState s2 (sgAttP2Sym.res.pc.eval s2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 133)) - 0x1000#64))
  have hs3pc : s3.pc = 0x1228#64 := by rw [SymState.toState_pc]; dsimp only [sgAttP2Sym.res, E.eval]; decide
  have hs3pr2 : RegsPreserved [.x5, .x10] s2 s3 := regsPreserved_of_sym sgPresAttP2 s2 _
  have hs3m2 : MemEqOutside [(0x1090, 0x10a0)] s2 s3 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgAttP2Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (dsimp only [Addr.eval, E.eval]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hs3_at0 : s3.getMem ADDR_CARRY_REM = BitVec.ofNat 64 (authTopRem % 2 ^ 64) := by
    rw [SymState.toState_getMem]; dsimp only [sgAttP2Sym.res, memEval, Addr.eval, ADDR_CARRY_REM]
    simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs2_6
  have hs3_at8 : s3.getMem (ADDR_CARRY_REM + 8#64) = BitVec.ofNat 64 (authTopRem / 2 ^ 64) := by
    rw [SymState.toState_getMem]; dsimp only [sgAttP2Sym.res, memEval, Addr.eval, ADDR_CARRY_REM]
    simp only [BitVec.reduceEq, ↓reduceIte, E.eval]; exact hs2_7
  have hs3_r0 : s3.getMem ADDR_R97 = BitVec.ofNat 64 ((rAt r0 trial).toNat % 2 ^ 64) :=
    (hs3m2 _ (fun r hr => by simp at hr; subst hr; left; decide)).trans ((hs2m1 _).trans hs1_r0)
  have hs3_r1 : s3.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 ((rAt r0 trial).toNat / 2 ^ 64) :=
    (hs3m2 _ (fun r hr => by simp at hr; subst hr; left; decide)).trans ((hs2m1 _).trans hs1_r1)
  have hs3m : MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0)] s s3 :=
    (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
      (fun a ha => (hs3m2 a (fun r hr => by simp at hr; subst hr; exact ha (0x1090, 0x10a0) (by simp))).trans (hs2m1 a))
  have hs3pr1 : RegsPreserved [.x5, .x6, .x7, .x10] s1 s3 :=
    (hs2pr1.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  have hs3_env : SgLoopEnv s3 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
    hs1_env.preserve hs3pr1 (by decide)
      (fun a ha => (hs3m2 a ha).trans (hs2m1 a))
      (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide)
  have hs3_out : HOutAt s3 ans :=
    ⟨(hs3m 0x1040#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; decide))).trans hout.1,
     (hs3m 0x1048#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; decide))).trans hout.2.1,
     (hs3m 0x1050#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; decide))).trans hout.2.2.1,
     (hs3m 0x1058#64 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (left; decide))).trans hout.2.2.2⟩
  -- 2. Call `decode_hmsg_fields` (`138`)
  have hjalD := sg_jal hc.sg 138 0x139000ef#32 0x938#21 rfl rfl s3 (by rw [hs3pc]; decide)
  set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x938#21)
  have hs4pc : s4.pc = SG_PC_decode_hmsg_fields := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
  have hs4m : ∀ a, s4.getMem a = s3.getMem a := fun a => by dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs4r : RegsPreserved [.x1] s3 s4 := fun r hr => by
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stD, cycD, s5, hstD, hcycD, hs5pc, hs5pr4, hs5m4, hs5dm⟩ :=
    decodeHMsgFields_spec hc.dhf ans carryW s4 hs4pc
      (hs3_env.ro.of_memEqOutside (ranges := []) (fun a _ => hs4m a) (by simp))
      ⟨(hs4m _).trans hs3_out.1, (hs4m _).trans hs3_out.2.1, (hs4m _).trans hs3_out.2.2.1, (hs4m _).trans hs3_out.2.2.2⟩
      (by rw [hs4r .x10 (by simp), SymState.toState_getReg]; dsimp only [sgAttP2Sym.res, RegFile.get, E.eval]
          rw [hs2pr1 .x11 (by simp), hs1pr .x11 (by simp), ha1])
  have hstD_le : stD ≤ cycD := steps_le_cycles hstD
  have hs5pc' : s5.pc = 0x122c#64 := by
    rw [hs5pc]; dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide
  have hs5m3 : MemEqOutside [hmsgFieldsRange] s3 s5 := fun a ha => (hs5m4 a ha).trans (hs4m a)
  have hs5pr3 : RegsPreserved callerClob s3 s5 :=
    (hs4r.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (fun r hr => decodeHMsgFieldsClob_sub_callerClob r hr))
  have hs5_env : SgLoopEnv s5 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
    hs3_env.preserve hs5pr3 (by decide) hs5m3
      (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; decide)
      (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
      (fun r hr => by simp at hr; subst hr; right; decide)
  have hs5_24 : s5.getReg .x24 = BitVec.ofNat 64 gd.lf3.val :=
    (hs5pr3 .x24 (by decide)).trans ((hs3pr2 .x24 (by simp)).trans ((hs2pr1 .x24 (by simp)).trans hs1_24))
  have hs5_25 : s5.getReg .x25 = BitVec.ofNat 64 gd.lf2.val :=
    (hs5pr3 .x25 (by decide)).trans ((hs3pr2 .x25 (by simp)).trans ((hs2pr1 .x25 (by simp)).trans hs1_25))
  have hs5_r0 : s5.getMem ADDR_R97 = BitVec.ofNat 64 ((rAt r0 trial).toNat % 2 ^ 64) :=
    (hs5m3 _ (fun r hr => by simp at hr; subst hr; left; decide)).trans hs3_r0
  have hs5_r1 : s5.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 ((rAt r0 trial).toNat / 2 ^ 64) :=
    (hs5m3 _ (fun r hr => by simp at hr; subst hr; left; decide)).trans hs3_r1
  have hs5_at0 : s5.getMem ADDR_CARRY_REM = BitVec.ofNat 64 (authTopRem % 2 ^ 64) :=
    (hs5m3 _ (fun r hr => by simp at hr; subst hr; left; decide)).trans hs3_at0
  have hs5_at8 : s5.getMem (ADDR_CARRY_REM + 8#64) = BitVec.ofNat 64 (authTopRem / 2 ^ 64) :=
    (hs5m3 _ (fun r hr => by simp at hr; subst hr; left; decide)).trans hs3_at8
  -- 3. Call `bgs_sign` (`139`)
  have hjalB := sg_jal hc.sg 139 0x51c010ef#32 0x151c#21 rfl rfl s5 (by rw [hs5pc']; decide)
  set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 0x151c#21)
  have hs6pc : s6.pc = SG_PC_bgs_sign := by dsimp only [s6, MachineState.setPC]; rw [hs5pc']; decide
  have hs6m : ∀ a, s6.getMem a = s5.getMem a := fun a => by dsimp only [s6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs6r : RegsPreserved [.x1] s5 s6 := fun r hr => by
    dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  have hbgs := bgsSign_spec hc.bgs skSeed gd carryW 0xfffbf0#64 (by decide) (by decide) (by decide) s6 hs6pc
    (hs5_env.ro.of_memEqOutside (ranges := []) (fun a _ => hs6m a) (by simp))
    (hs5_env.sk.of_memEqOutside (ranges := []) (fun a _ => hs6m a) (by simp) (by simp))
    (hs5dm.of_memEqOutside (ranges := []) (fun a _ => hs6m a) (by simp))
    ((hs6r .x2 (by simp)).trans hs5_env.sp)
  have hpreSteps := ((((hstP1.trans hstR).trans hstP2).trans hjalD).trans hstD).trans hjalB
  have hrunB := SimRun.steps_then hpreSteps hbgs
  -- 4. Bind `bgsSignFtsM` -> `ht_sign` (`140`) + post-HT tail (`141..172`)
  let afterHT (bgs : (Node × Node) × Node × List Node × List Node) :
      HtSignResult → OracleComp HashSpec (PadResult (Nat ⊕ ParsedSig)) := fun res =>
    match res with
    | .abort => pure .exhausted
    | .retry fl => pure (.found (.inl fl))
    | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
      pure (.found (.inr (mkParsedSig (rAt r0 trial) rHts authTopRem a0Rems
        (bgs.2.1 :: s1s) (bgs.2.2.1 ++ htChs) (bgs.2.2.2 ++ htMks))))
  let afterBgs (bgs : (Node × Node) × Node × List Node × List Node) :=
    signHtAllM skSeed l3Heap gd bgs.1.1 bgs.1.2 >>= afterHT bgs
  have program : signAttemptParsedM skSeed l3Heap (rAt r0 trial) gd =
      (bgsSignFtsM skSeed gd >>= afterBgs) := by
    refine (signAttemptParsedM_eq_bind_signHtAllM skSeed l3Heap (rAt r0 trial) gd).trans ?_
    apply congrArg (Bind.bind _); funext ⟨⟨l,r⟩,guard,edges,merkle⟩
    apply congrArg (Bind.bind _); funext res
    cases res with
    | abort => rfl
    | retry fl => rfl
    | ok fields => obtain ⟨_,_,_,_,_⟩ := fields; rfl
  rw [program]
  have hbind1 := hrunB.bind (β := PadResult (Nat ⊕ ParsedSig)) (ideal₂ := afterBgs)
    (m₂ := 1620000045)
    (P₂ := fun _ _ _ t res c2 =>
      c2.steps ≤ 1620000045 ∧ c2.cycles ≤ 1620000045 ∧
      match res with
      | .exhausted => t.pc = 0x12bc#64 ∧ t.getReg .x18 = BitVec.ofNat 64 trial ∧
          t.getReg .x20 = BitVec.ofNat 64 rejCnt ∧ BadL3InMem t badL3 ∧ BadL2InMem t badL2
      | .found (.inr ps) =>
        t.pc = 0x369c#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧ RodataAt t ∧ ParsedSigInMem t ps
      | .found (.inl fl) =>
        let badL3' := if fl = 3 then gd.lf3.val :: badL3 else badL3
        let badL2' := if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
        if rejCnt + 1 > REJ_CAP then t.pc = 0x12bc#64
        else if trial + 1 < M_FTS then
          t.pc = 0x1134#64 ∧
          SgLoopEnv t skSeed msg l3Heap r0 (trial + 1) (rejCnt + 1) badL3' badL2' ∧
          HMsgBufReady t msg
        else t.pc = 0x12bc#64)
    (fun s7 bgsRes _ hP7 _ => by
      obtain ⟨c7', ⟨hs7pc, hs7pr6, hs7sp, hs7_10, hs7_11, hs7_12, hs7_13, hs7_14, hs7_15,
        hs7_s1G, hs7_bE, hs7_bM, hs7m6, _, _⟩, _, rfl⟩ := hP7
      have hs7pc' : s7.pc = 0x1230#64 := by
        rw [hs7pc]; dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs5pc']; decide
      have hs7m5 : MemEqOutside (bgsSignRange 0xfffbf0#64) s5 s7 := fun a ha => (hs7m6 a ha).trans (hs6m a)
      have hs7pr5 : RegsPreserved callerClob s5 s7 := (hs6r.sgWeaken (by decide)).sgComp hs7pr6
      have hs7_env : SgLoopEnv s7 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
        hs5_env.preserve hs7pr5 (by decide) hs7m5
          (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))
          (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))
          (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))
      have hs7_dm : DecodedHMsgAt s7 gd carryW :=
        hs5dm.of_memEqOutside hs7m5 (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))
      have hs7_24 : s7.getReg .x24 = BitVec.ofNat 64 gd.lf3.val := (hs7pr5 .x24 (by decide)).trans hs5_24
      have hs7_25 : s7.getReg .x25 = BitVec.ofNat 64 gd.lf2.val := (hs7pr5 .x25 (by decide)).trans hs5_25
      have hs7_r0 : s7.getMem ADDR_R97 = BitVec.ofNat 64 ((rAt r0 trial).toNat % 2 ^ 64) :=
        (hs7m5 _ (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))).trans hs5_r0
      have hs7_r1 : s7.getMem (ADDR_R97 + 8#64) = BitVec.ofNat 64 ((rAt r0 trial).toNat / 2 ^ 64) :=
        (hs7m5 _ (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))).trans hs5_r1
      have hs7_at0 : s7.getMem ADDR_CARRY_REM = BitVec.ofNat 64 (authTopRem % 2 ^ 64) :=
        (hs7m5 _ (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))).trans hs5_at0
      have hs7_at8 : s7.getMem (ADDR_CARRY_REM + 8#64) = BitVec.ofNat 64 (authTopRem / 2 ^ 64) :=
        (hs7m5 _ (fun r hr => by unfold bgsSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))).trans hs5_at8
      -- Call `ht_sign` (`140`)
      have hjalH := sg_jal hc.sg 140 0x2d5010ef#32 0x1ad4#21 rfl rfl s7 (by rw [hs7pc']; decide)
      set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x1ad4#21)
      have hs8pc : s8.pc = SG_PC_ht_sign := by dsimp only [s8, MachineState.setPC]; rw [hs7pc']; decide
      have hs8m : ∀ a, s8.getMem a = s7.getMem a := fun a => by dsimp only [s8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs8r : RegsPreserved [.x1] s7 s8 := fun r hr => by
        dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
      have hht := htSign_spec hc.hts LowerBridge.padEquations LowerBridge.layerEquation
        skSeed l3Heap gd carryW bgsRes.1.1 bgsRes.1.2 0xfffbf0#64
        hl3M.level0_lt128 (by decide) (by decide) (by decide) s8 hs8pc
        (hs7_env.ro.of_memEqOutside (ranges := []) (fun a _ => hs8m a) (by simp))
        (hs7_env.sk.of_memEqOutside (ranges := []) (fun a _ => hs8m a) (by simp) (by simp))
        (l3HeapInMem_of_memEqOutside hs7_env.l3 (rs := []) (fun a _ => hs8m a) (by simp))
        (hs7_dm.of_memEqOutside (ranges := []) (fun a _ => hs8m a) (by simp))
        (hs7_env.dpA.of_memEqOutside (ranges := []) (fun a _ => hs8m a) le_rfl (by decide) (by decide) (by simp))
        (hs7_env.dpB.of_memEqOutside (ranges := []) (fun a _ => hs8m a) le_rfl (by decide) (by decide) (by simp))
        (hs7_env.cum.of_memEqOutside (ranges := []) (fun a _ => hs8m a) (by simp))
        ((hs8r .x2 (by simp)).trans hs7sp)
        ((hs8r .x10 (by simp)).trans hs7_10) ((hs8r .x11 (by simp)).trans hs7_11) ((hs8r .x12 (by simp)).trans hs7_12)
        ((hs8r .x13 (by simp)).trans hs7_13) ((hs8r .x14 (by simp)).trans hs7_14) ((hs8r .x15 (by simp)).trans hs7_15)
      have hrunH := SimRun.steps_then hjalH hht
      -- Bind `signHtAllM` -> post-HT branch (`141..172`)
      have hbind2 := hrunH.bind (β := PadResult (Nat ⊕ ParsedSig)) (ideal₂ := afterHT bgsRes)
        (m₂ := 40)
        (P₂ := fun _ _ _ t res c3 =>
          c3.steps ≤ 40 ∧ c3.cycles ≤ 40 ∧
          match res with
          | .exhausted => t.pc = 0x12bc#64 ∧ t.getReg .x18 = BitVec.ofNat 64 trial ∧
              t.getReg .x20 = BitVec.ofNat 64 rejCnt ∧ BadL3InMem t badL3 ∧ BadL2InMem t badL2
          | .found (.inr ps) => t.pc = 0x369c#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧ RodataAt t ∧ ParsedSigInMem t ps
          | .found (.inl fl) =>
            let badL3' := if fl = 3 then gd.lf3.val :: badL3 else badL3
            let badL2' := if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
            if rejCnt + 1 > REJ_CAP then t.pc = 0x12bc#64
            else if trial + 1 < M_FTS then
              t.pc = 0x1134#64 ∧
              SgLoopEnv t skSeed msg l3Heap r0 (trial + 1) (rejCnt + 1) badL3' badL2' ∧
              HMsgBufReady t msg
            else t.pc = 0x12bc#64)
        (fun s9 htRes _ hP9 _ => by
          obtain ⟨c9', ⟨hs9pc, hs9pr8, hs9m8, hs9res, _, _⟩, _, rfl⟩ := hP9
          have hs9pc' : s9.pc = 0x1234#64 := by
            rw [hs9pc]; dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs7pc']; decide
          have hs9m7 : MemEqOutside (htSignRange 0xfffbf0#64) s7 s9 := fun a ha => (hs9m8 a ha).trans (hs8m a)
          have hs9pr7 : RegsPreserved callerClob s7 s9 := (hs8r.sgWeaken (by decide)).sgComp hs9pr8
          have hs9_env : SgLoopEnv s9 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
            hs7_env.preserve hs9pr7 (by decide) hs9m7
              (fun r hr => by unfold htSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
              (fun r hr => by unfold htSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
              (fun r hr => by unfold htSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))
              (fun r hr => by unfold htSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))
              (fun r hr => by unfold htSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try right; decide) <;> (left; decide))
          have hstPost := symRun_reloc sgPostHtSym sgIndepPostHt (CodeAt.sub hc.sg 141 1 (by decide)) s9 (by rw [hs9pc']; decide) (by trivial)
          set s10 := sgPostHtSym.res.st.toState s9 (sgPostHtSym.res.pc.eval s9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 141)) - 0x1000#64))
          have hs10m : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil sgMemPostHt s9 _
          have hs10pr : RegsPreserved [] s9 s10 := regsPreserved_of_sym sgPresPostHt s9 _
          cases htRes with
          | abort =>
            have hs10pc : s10.pc = 0x12c8#64 := by
              rw [SymState.toState_pc]; dsimp only [sgPostHtSym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs9res]; decide)]
              dsimp only [E.eval]; decide
            obtain ⟨u, hu, hpcu, ur, um⟩ := sg_finish_dispatch hc false s10 hs10pc
              ((hs10pr .x10 (by decide)).trans hs9res)
            have hm : MemEqOutside [] s9 u := fun a _ => (um a).trans (hs10m a)
            have hL3 : BadL3InMem u badL3 :=
              badL3InMem_of_memEqOutside (rs := []) hs9_env.bL3 hm
                (fun _ hr => by cases hr)
            have hL2 : BadL2InMem u badL2 :=
              badL2InMem_of_memEqOutside (rs := []) hs9_env.bL2 hm
                (fun _ hr => by cases hr)
            have htail : Steps image s9 5 5 u := hstPost.trans hu
            have hbound : 5 ≤ 40 := by decide
            refine (SimRun.of_steps_val (PadResult.exhausted : PadResult (Nat ⊕ ParsedSig))
              htail).conseq hbound ?_
            rintro t res cost ⟨htEnd, hres, hcost⟩ _
            subst t res cost
            exact ⟨hbound, hbound, hpcu,
              (ur .x18 (by decide)).trans ((hs10pr .x18 (by decide)).trans hs9_env.s2),
              (ur .x20 (by decide)).trans ((hs10pr .x20 (by decide)).trans hs9_env.s4),
              hL3, hL2⟩
          | ok v =>
            rcases v with ⟨rHts, a0Rems, s1s, htChs, htMks⟩
            obtain ⟨hs9_a0, hs9_ok⟩ := hs9res
            have hs10pc : s10.pc = 0x12c8#64 := by
              rw [SymState.toState_pc]; dsimp only [sgPostHtSym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs9_a0]; decide)]
              dsimp only [E.eval]; decide
            have hs9_htDisj : ∀ a : Word, (a.toNat < 0x1070 ∧ 0x1060 ≤ a.toNat ∨ a.toNat < 0x10a0 ∧ 0x1090 ≤ a.toNat ∨
                a.toNat < 0x2020 ∧ 0x2000 ≤ a.toNat ∨ a.toNat < 0x2660 ∧ 0x20a0 ≤ a.toNat ∨
                a.toNat < 0x3140 ∧ 0x30c0 ≤ a.toNat) → s9.getMem a = s7.getMem a := fun a ha =>
              hs9m7 a (fun r hr => by unfold htSignRange at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            have hs10_pm : ParsedSigInMem s10 (mkParsedSig (rAt r0 trial) rHts authTopRem a0Rems
                (bgsRes.2.1 :: s1s) (bgsRes.2.2.1 ++ htChs) (bgsRes.2.2.2 ++ htMks)) := by
              refine parsedSigInMem_of_bgs_ht
                ((hs10m _).trans ((hs9_htDisj _ (by left; decide)).trans hs7_r0))
                ((hs10m _).trans ((hs9_htDisj _ (by left; decide)).trans hs7_r1))
                ((hs10m _).trans ((hs9_htDisj _ (by right; left; decide)).trans hs7_at0))
                ((hs10m _).trans ((hs9_htDisj _ (by right; left; decide)).trans hs7_at8))
                ⟨(hs10m _).trans ((hs9_htDisj _ (by right; right; left; decide)).trans hs7_s1G.1),
                 (hs10m _).trans ((hs9_htDisj _ (by right; right; left; decide)).trans hs7_s1G.2.1),
                 (hs10m _).trans ((hs9_htDisj _ (by right; right; left; decide)).trans hs7_s1G.2.2)⟩
                ⟨hs7_bE.1, fun j hj => by
                  have h0 : (ADDR_NARR + BitVec.ofNat 64 (32 * 5) + BitVec.ofNat 64 (32 * j)).toNat = 0x20a0 + 32 * j := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
                  have h8 : (ADDR_NARR + BitVec.ofNat 64 (32 * 5) + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x20a0 + 32 * j + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
                  have h16 : (ADDR_NARR + BitVec.ofNat 64 (32 * 5) + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x20a0 + 32 * j + 16 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
                  exact ⟨(hs10m _).trans ((hs9_htDisj _ (by right; right; right; left; rw [h0]; omega)).trans (hs7_bE.2 j hj).1),
                         (hs10m _).trans ((hs9_htDisj _ (by right; right; right; left; rw [h8]; omega)).trans (hs7_bE.2 j hj).2.1),
                         (hs10m _).trans ((hs9_htDisj _ (by right; right; right; left; rw [h16]; omega)).trans (hs7_bE.2 j hj).2.2)⟩⟩
                ⟨hs7_bM.1, fun j hj => by
                  have h0 : (ADDR_NARR + BitVec.ofNat 64 (32 * 134) + BitVec.ofNat 64 (32 * j)).toNat = 0x30c0 + 32 * j := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
                  have h8 : (ADDR_NARR + BitVec.ofNat 64 (32 * 134) + BitVec.ofNat 64 (32 * j) + 8#64).toNat = 0x30c0 + 32 * j + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
                  have h16 : (ADDR_NARR + BitVec.ofNat 64 (32 * 134) + BitVec.ofNat 64 (32 * j) + 16#64).toNat = 0x30c0 + 32 * j + 16 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
                  exact ⟨(hs10m _).trans ((hs9_htDisj _ (by right; right; right; right; rw [h0]; omega)).trans (hs7_bM.2 j hj).1),
                         (hs10m _).trans ((hs9_htDisj _ (by right; right; right; right; rw [h8]; omega)).trans (hs7_bM.2 j hj).2.1),
                         (hs10m _).trans ((hs9_htDisj _ (by right; right; right; right; rw [h16]; omega)).trans (hs7_bM.2 j hj).2.2)⟩⟩
                ⟨hs9_ok.1, hs9_ok.2.1, hs9_ok.2.2.1, hs9_ok.2.2.2.1, hs9_ok.2.2.2.2.1,
                 fun l hl => ⟨(hs9_ok.2.2.2.2.2.1 l hl).1, (hs10m _).trans (hs9_ok.2.2.2.2.2.1 l hl).2⟩,
                 fun l hl => ⟨(hs10m _).trans (hs9_ok.2.2.2.2.2.2.1 l hl).1, (hs10m _).trans (hs9_ok.2.2.2.2.2.2.1 l hl).2⟩,
                 ⟨hs9_ok.2.2.2.2.2.2.2.1.1, fun j hj => ⟨(hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.1.2 j hj).1, (hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.1.2 j hj).2.1, (hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.1.2 j hj).2.2⟩⟩,
                 ⟨hs9_ok.2.2.2.2.2.2.2.2.1.1, fun j hj => ⟨(hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.2.1.2 j hj).1, (hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.2.1.2 j hj).2.1, (hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.2.1.2 j hj).2.2⟩⟩,
                 ⟨hs9_ok.2.2.2.2.2.2.2.2.2.1, fun j hj => ⟨(hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.2.2.2 j hj).1, (hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.2.2.2 j hj).2.1, (hs10m _).trans (hs9_ok.2.2.2.2.2.2.2.2.2.2 j hj).2.2⟩⟩⟩
            obtain ⟨u, hu, hpcu, hur, hum⟩ := sg_finish_dispatch hc true s10 hs10pc
              ((hs10pr .x10 (by decide)).trans hs9_a0)
            refine (SimRun.of_steps_val _ (hstPost.trans hu)).conseq (by decide) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            exact ⟨by decide, by decide, hpcu,
              (hur .x2 (by decide)).trans ((hs10pr .x2 (by simp)).trans hs9_env.sp),
              hs9_env.ro.of_memEqOutside (ranges := []) (fun a _ => (hum a).trans (hs10m a)) (by simp),
              hs10_pm.of_memEqOutside (rs := []) (fun a _ => hum a) (by simp) (by simp) (by simp) (by simp)⟩
          | retry fl =>
            obtain ⟨hfl4, hs9_a0⟩ := hs9res
            have hs10pc : s10.pc = 0x1238#64 := by
              rw [SymState.toState_pc]; dsimp only [sgPostHtSym.res]
              rw [sgEval_ite_false (by
                dsimp only [CmpOp.eval, E.eval]; rw [hs9_a0]
                rcases fl with _ | _ | _ | _ | fl' <;> first | decide | omega)]
              dsimp only [E.eval]; decide
            have hs10_env : SgLoopEnv s10 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
              hs9_env.preserve hs10pr (by simp) (rs := []) (fun a _ => hs10m a) (by simp) (by simp) (by simp) (by simp) (by simp)
            have hs10_10 : s10.getReg .x10 = BitVec.ofNat 64 fl := (hs10pr .x10 (by simp)).trans hs9_a0
            have hs10_24 : s10.getReg .x24 = BitVec.ofNat 64 gd.lf3.val := (hs10pr .x24 (by simp)).trans ((hs9pr7 .x24 (by decide)).trans hs7_24)
            have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 gd.lf2.val := (hs10pr .x25 (by simp)).trans ((hs9pr7 .x25 (by decide)).trans hs7_25)
            set badL3' := if fl = 3 then gd.lf3.val :: badL3 else badL3
            set badL2' := if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
            have hMemoUpd : ∃ stM s11, Steps image s10 stM stM s11 ∧ stM ≤ 16 ∧ s11.pc = 0x129c#64 ∧
                SgLoopEnv s11 skSeed msg l3Heap r0 trial rejCnt badL3' badL2' := by
              have hstF3 := symRun_reloc sgChkFl3Sym sgIndepChkFl3 (CodeAt.sub hc.sg 142 2 (by decide)) s10 (by rw [hs10pc]; decide) (by trivial)
              set u1 := sgChkFl3Sym.res.st.toState s10 (sgChkFl3Sym.res.pc.eval s10 + ((0x1000#64 + BitVec.ofNat 64 (4 * 142)) - 0x1000#64))
              have hu1m : ∀ a, u1.getMem a = s10.getMem a := SymState.memEq_of_nil sgMemChkFl3 s10 _
              have hu1pr : RegsPreserved [.x5] s10 u1 := regsPreserved_of_sym sgPresChkFl3 s10 _
              have hu1_env : SgLoopEnv u1 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
                hs10_env.preserve hu1pr (by decide) (rs := []) (fun a _ => hu1m a) (by simp) (by simp) (by simp) (by simp) (by simp)
              by_cases hfl3 : fl = 3
              · subst hfl3
                have hu1pc : u1.pc = 0x1240#64 := by
                  rw [SymState.toState_pc]; dsimp only [sgChkFl3Sym.res]
                  rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs10_10]; decide)]
                  dsimp only [E.eval]; decide
                have hbl3Addr : ((BitVec.ofNat 64 gd.lf3.val >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64)) + 0x60000#64 =
                    0x60000#64 + BitVec.ofNat 64 (8 * (gd.lf3.val / 64)) := by
                  rw [BitVec.add_comm]; apply congrArg (0x60000#64 + ·); apply BitVec.eq_of_toNat_eq
                  rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
                  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
                have hbl3N : (0x60000#64 + BitVec.ofNat 64 (8 * (gd.lf3.val / 64))).toNat = 0x60000 + 8 * (gd.lf3.val / 64) := by
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hu1_24 : u1.getReg .x24 = BitVec.ofNat 64 gd.lf3.val := (hu1pr .x24 (by simp)).trans hs10_24
                have hstS3 := symRun_reloc sgSetBL3Sym sgIndepSetBL3 (CodeAt.sub hc.sg 144 10 (by decide)) u1 (by rw [hu1pc]; decide)
                  (by dsimp only [Result.obligs, Oblig.all, sgSetBL3Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
                      rw [hu1_24, hbl3Addr]
                      exact bgsAccessValid8 (by rw [hbl3N]; unfold MEMORY_BYTES; omega) (by rw [hbl3N]; omega))
                set u2 := sgSetBL3Sym.res.st.toState u1 (sgSetBL3Sym.res.pc.eval u1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 144)) - 0x1000#64))
                have hu2pr : RegsPreserved [.x6, .x7, .x28, .x29] u1 u2 := regsPreserved_of_sym sgPresSetBL3 u1 _
                have hu2m : MemEqOutside [(0x60000, 0x60040)] u1 u2 := by
                  apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSetBL3Sym.res] at hkv
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
                  dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu1_24, hbl3Addr]; intro heq; subst heq
                  rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hbl3N] at h; omega)
                have hu2_bl3 : BadL3InMem u2 (gd.lf3.val :: badL3) := fun i hi => by
                  rw [SymState.toState_getMem]; dsimp only [sgSetBL3Sym.res]
                  by_cases hq : i / 64 = gd.lf3.val / 64
                  · rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu1_24, hbl3Addr, hq])]
                    dsimp only [E.eval, BinOp.eval, Addr.eval]; rw [hu1_24, hbl3Addr]
                    rw [bitmap_or_bit _ gd.lf3.val (i % 64) (Nat.mod_lt i (by decide)), ← hq, hu1_env.bL3 i hi, List.contains_cons, Bool.or_comm]
                    congr 1; by_cases heq : i = gd.lf3.val
                    · subst heq; simp
                    · have hne : i % 64 ≠ gd.lf3.val % 64 := by omega
                      rw [decide_eq_false hne, beq_eq_false_iff_ne.mpr heq]
                  · rw [sgMemEval_cons_ne (by
                      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu1_24, hbl3Addr]
                      intro heq; have htn := congrArg BitVec.toNat heq
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega)]
                    dsimp only [memEval]
                    rw [hu1_env.bL3 i hi, List.contains_cons, show (i == gd.lf3.val) = false by rw [beq_eq_false_iff_ne]; omega, Bool.false_or]
                have hu2_env : SgLoopEnv u2 skSeed msg l3Heap r0 trial rejCnt badL3' badL2' :=
                  { ro   := hu1_env.ro.of_memEqOutside hu2m (fun r hr => by simp at hr; subst hr; decide)
                    sk   := hu1_env.sk.of_memEqOutside hu2m (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
                    msgM := msgInMem_of_memEqOutside hu1_env.msgM hu2m (fun r hr => by simp at hr; subst hr; left; decide)
                    l3   := l3HeapInMem_of_memEqOutside hu1_env.l3 hu2m (fun r hr => by simp at hr; subst hr; left; decide)
                    topT := topTargetInMem_of_memEqOutside hu1_env.topT hu2m (fun r hr => by simp at hr; subst hr; left; decide)
                    dpA  := hu1_env.dpA.of_memEqOutside hu2m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; left; decide)
                    dpB  := hu1_env.dpB.of_memEqOutside hu2m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; left; decide)
                    cum  := hu1_env.cum.of_memEqOutside hu2m (fun r hr => by simp at hr; subst hr; left; decide)
                    bL3  := by simpa [badL3'] using hu2_bl3
                    bL2  := by simpa [badL2'] using badL2InMem_of_memEqOutside hu1_env.bL2 hu2m (fun r hr => by simp at hr; subst hr; right; decide)
                    sp   := (hu2pr .x2 (by decide)).trans hu1_env.sp
                    s0   := (hu2pr .x8 (by decide)).trans hu1_env.s0
                    s1   := (hu2pr .x9 (by decide)).trans hu1_env.s1
                    s2   := (hu2pr .x18 (by decide)).trans hu1_env.s2
                    s3   := (hu2pr .x19 (by decide)).trans hu1_env.s3
                    s4   := (hu2pr .x20 (by decide)).trans hu1_env.s4
                    s5   := (hu2pr .x21 (by decide)).trans hu1_env.s5
                    s6   := (hu2pr .x22 (by decide)).trans hu1_env.s6
                    s7   := (hu2pr .x23 (by decide)).trans hu1_env.s7 }
                exact ⟨_, u2, hstF3.trans hstS3, by dsimp only [sgChkFl3Sym.res, sgSetBL3Sym.res]; decide,
                  by rw [SymState.toState_pc]; dsimp only [sgSetBL3Sym.res, E.eval]; decide, hu2_env⟩
              · have hu1pc : u1.pc = 0x1268#64 := by
                  rw [SymState.toState_pc]; dsimp only [sgChkFl3Sym.res]
                  rw [sgEval_ite_true (by
                    dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs10_10]
                    rcases fl with _ | _ | _ | _ | fl' <;> first | decide | omega)]
                  dsimp only [E.eval]; decide
                have hstF2 := symRun_reloc sgChkFl2Sym sgIndepChkFl2 (CodeAt.sub hc.sg 154 2 (by decide)) u1 (by rw [hu1pc]; decide) (by trivial)
                set u2 := sgChkFl2Sym.res.st.toState u1 (sgChkFl2Sym.res.pc.eval u1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 154)) - 0x1000#64))
                have hu2m : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil sgMemChkFl2 u1 _
                have hu2pr : RegsPreserved [.x5] u1 u2 := regsPreserved_of_sym sgPresChkFl2 u1 _
                have hu2_env : SgLoopEnv u2 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
                  hu1_env.preserve hu2pr (by decide) (rs := []) (fun a _ => hu2m a) (by simp) (by simp) (by simp) (by simp) (by simp)
                by_cases hfl2 : fl = 2
                · subst hfl2
                  have hu2pc : u2.pc = 0x1270#64 := by
                    rw [SymState.toState_pc]; dsimp only [sgChkFl2Sym.res]
                    rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hu1pr .x10 (by simp), hs10_10]; decide)]
                    dsimp only [E.eval]; decide
                  set idx2 := 512 * gd.lf3.val + gd.lf2.val
                  have hidx2_eq : (BitVec.ofNat 64 gd.lf3.val <<< ((9#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 gd.lf2.val = BitVec.ofNat 64 idx2 :=
                    sg_idx2_or_eq gd.lf3.val gd.lf2.val hlf2_lt
                  have hbl2Addr : ((BitVec.ofNat 64 idx2 >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64)) + 0x61000#64 =
                      0x61000#64 + BitVec.ofNat 64 (8 * (idx2 / 64)) := by
                    rw [BitVec.add_comm]; apply congrArg (0x61000#64 + ·); apply BitVec.eq_of_toNat_eq
                    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
                    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
                  have hbl2N : (0x61000#64 + BitVec.ofNat 64 (8 * (idx2 / 64))).toNat = 0x61000 + 8 * (idx2 / 64) := by
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  have hu2_24 : u2.getReg .x24 = BitVec.ofNat 64 gd.lf3.val := (hu2pr .x24 (by simp)).trans ((hu1pr .x24 (by simp)).trans hs10_24)
                  have hu2_25 : u2.getReg .x25 = BitVec.ofNat 64 gd.lf2.val := (hu2pr .x25 (by simp)).trans ((hu1pr .x25 (by simp)).trans hs10_25)
                  have hstS2 := symRun_reloc sgSetBL2Sym sgIndepSetBL2 (CodeAt.sub hc.sg 156 11 (by decide)) u2 (by rw [hu2pc]; decide)
                    (by dsimp only [Result.obligs, Oblig.all, sgSetBL2Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
                        rw [hu2_24, hu2_25, hidx2_eq, hbl2Addr]
                        exact bgsAccessValid8 (by rw [hbl2N]; unfold MEMORY_BYTES; omega) (by rw [hbl2N]; omega))
                  set u3 := sgSetBL2Sym.res.st.toState u2 (sgSetBL2Sym.res.pc.eval u2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 156)) - 0x1000#64))
                  have hu3pr : RegsPreserved [.x6, .x7, .x28, .x29, .x30] u2 u3 := regsPreserved_of_sym sgPresSetBL2 u2 _
                  have hu3m : MemEqOutside [(0x61000, 0x69000)] u2 u3 := by
                    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSetBL2Sym.res] at hkv
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
                    dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu2_24, hu2_25, hidx2_eq, hbl2Addr]; intro heq; subst heq
                    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hbl2N] at h; omega)
                  have hu3_bl2 : BadL2InMem u3 ((gd.lf3.val, gd.lf2.val) :: badL2) := fun l3' h3' l2' h2' => by
                    rw [SymState.toState_getMem]; dsimp only [sgSetBL2Sym.res]
                    set i2 := 512 * l3' + l2'
                    by_cases hq : i2 / 64 = idx2 / 64
                    · rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu2_24, hu2_25, hidx2_eq, hbl2Addr, hq])]
                      dsimp only [E.eval, BinOp.eval, Addr.eval]; rw [hu2_24, hu2_25, hidx2_eq, hbl2Addr]
                      rw [bitmap_or_bit _ idx2 (i2 % 64) (Nat.mod_lt i2 (by decide)), ← hq, hu2_env.bL2 l3' h3' l2' h2', List.contains_cons, Bool.or_comm]
                      congr 1; by_cases heq : (l3', l2') = (gd.lf3.val, gd.lf2.val)
                      · cases heq; simp [i2, idx2]
                      · have hne : i2 % 64 ≠ idx2 % 64 := by intro hmod; apply heq; ext <;> (dsimp only [i2, idx2] at hq hmod; omega)
                        rw [decide_eq_false hne, beq_eq_false_iff_ne.mpr heq]
                    · rw [sgMemEval_cons_ne (by
                        dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hu2_24, hu2_25, hidx2_eq, hbl2Addr]
                        intro heq; have htn := congrArg BitVec.toNat heq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn; omega)]
                      dsimp only [memEval]
                      rw [hu2_env.bL2 l3' h3' l2' h2', List.contains_cons,
                        show ((l3', l2') == (gd.lf3.val, gd.lf2.val)) = false by rw [beq_eq_false_iff_ne]; intro heq; cases heq; exact hq rfl,
                        Bool.false_or]
                  have hu3_env : SgLoopEnv u3 skSeed msg l3Heap r0 trial rejCnt badL3' badL2' :=
                    { ro   := hu2_env.ro.of_memEqOutside hu3m (fun r hr => by simp at hr; subst hr; decide)
                      sk   := hu2_env.sk.of_memEqOutside hu3m (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
                      msgM := msgInMem_of_memEqOutside hu2_env.msgM hu3m (fun r hr => by simp at hr; subst hr; left; decide)
                      l3   := l3HeapInMem_of_memEqOutside hu2_env.l3 hu3m (fun r hr => by simp at hr; subst hr; left; decide)
                      topT := topTargetInMem_of_memEqOutside hu2_env.topT hu3m (fun r hr => by simp at hr; subst hr; left; decide)
                      dpA  := hu2_env.dpA.of_memEqOutside hu3m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; left; decide)
                      dpB  := hu2_env.dpB.of_memEqOutside hu3m le_rfl (by decide) (by decide) (fun r hr => by simp at hr; subst hr; left; decide)
                      cum  := hu2_env.cum.of_memEqOutside hu3m (fun r hr => by simp at hr; subst hr; left; decide)
                      bL3  := by simpa [badL3'] using badL3InMem_of_memEqOutside hu2_env.bL3 hu3m (fun r hr => by simp at hr; subst hr; left; decide)
                      bL2  := by simpa [badL2'] using hu3_bl2
                      sp   := (hu3pr .x2 (by decide)).trans hu2_env.sp
                      s0   := (hu3pr .x8 (by decide)).trans hu2_env.s0
                      s1   := (hu3pr .x9 (by decide)).trans hu2_env.s1
                      s2   := (hu3pr .x18 (by decide)).trans hu2_env.s2
                      s3   := (hu3pr .x19 (by decide)).trans hu2_env.s3
                      s4   := (hu3pr .x20 (by decide)).trans hu2_env.s4
                      s5   := (hu3pr .x21 (by decide)).trans hu2_env.s5
                      s6   := (hu3pr .x22 (by decide)).trans hu2_env.s6
                      s7   := (hu3pr .x23 (by decide)).trans hu2_env.s7 }
                  exact ⟨_, u3, (hstF3.trans hstF2).trans hstS2, by dsimp only [sgChkFl3Sym.res, sgChkFl2Sym.res, sgSetBL2Sym.res]; decide,
                    by rw [SymState.toState_pc]; dsimp only [sgSetBL2Sym.res, E.eval]; decide, hu3_env⟩
                · have hu2pc : u2.pc = 0x129c#64 := by
                    rw [SymState.toState_pc]; dsimp only [sgChkFl2Sym.res]
                    rw [sgEval_ite_true (by
                      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hu1pr .x10 (by simp), hs10_10]
                      rcases fl with _ | _ | _ | _ | fl' <;> first | decide | omega)]
                    dsimp only [E.eval]; decide
                  exact ⟨_, u2, hstF3.trans hstF2, by dsimp only [sgChkFl3Sym.res, sgChkFl2Sym.res]; decide,
                    hu2pc, by simpa [badL3', badL2', hfl3, hfl2] using hu2_env⟩
            obtain ⟨stM, s11, hstM, hstMLe, hs11pc, hs11_env⟩ := hMemoUpd
            -- Rejection counter check (`167..169`)
            have hstRI := symRun_reloc sgRejIncSym sgIndepRejInc (CodeAt.sub hc.sg 167 3 (by decide)) s11 (by rw [hs11pc]; decide) (by trivial)
            set s12 := sgRejIncSym.res.st.toState s11 (sgRejIncSym.res.pc.eval s11 + ((0x1000#64 + BitVec.ofNat 64 (4 * 167)) - 0x1000#64))
            have hs12m : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil sgMemRejInc s11 _
            have hs12pr : RegsPreserved [.x5, .x20] s11 s12 := regsPreserved_of_sym sgPresRejInc s11 _
            have hs12_20 : s12.getReg .x20 = BitVec.ofNat 64 (rejCnt + 1) := by
              rw [SymState.toState_getReg]; dsimp only [sgRejIncSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hs11_env.s4, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
            have hult19 : (19#64 : Word).ult (BitVec.ofNat 64 rejCnt + 1#64) = decide (rejCnt + 1 > REJ_CAP) := by
              rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, BitVec.ult,
                show (19#64 : Word).toNat = REJ_CAP from rfl, bv_ofNat_toNat_of_lt (by unfold REJ_CAP at *; omega)]
            by_cases hcap : rejCnt + 1 > REJ_CAP
            · have hs12pc : s12.pc = 0x12bc#64 := by
                rw [SymState.toState_pc]; dsimp only [sgRejIncSym.res]
                rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs11_env.s4, hult19, decide_eq_true hcap])]
                dsimp only [E.eval]; decide
              refine (SimRun.of_steps_val _ ((hstPost.trans hstM).trans hstRI)).conseq
                (by dsimp only [sgPostHtSym.res, sgRejIncSym.res]; omega) ?_
              rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
              exact ⟨by dsimp only [sgPostHtSym.res, sgRejIncSym.res]; omega,
                by dsimp only [sgPostHtSym.res, sgRejIncSym.res]; omega, by dsimp only; rw [if_pos hcap]; exact hs12pc⟩
            · have hs12pc : s12.pc = 0x12a8#64 := by
                rw [SymState.toState_pc]; dsimp only [sgRejIncSym.res]
                rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs11_env.s4, hult19, decide_eq_false hcap])]
                dsimp only [E.eval]; decide
              have hstRL := symRun_reloc sgRejLoopSym sgIndepRejLoop (CodeAt.sub hc.sg 170 2 (by decide)) s12 (by rw [hs12pc]; decide) (by trivial)
              set s13 := sgRejLoopSym.res.st.toState s12 (sgRejLoopSym.res.pc.eval s12 + ((0x1000#64 + BitVec.ofNat 64 (4 * 170)) - 0x1000#64))
              have hs13m : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil sgMemRejLoop s12 _
              have hs13pr : RegsPreserved [.x18] s12 s13 := regsPreserved_of_sym sgPresRejLoop s12 _
              have hs13_18 : s13.getReg .x18 = BitVec.ofNat 64 (trial + 1) := by
                rw [SymState.toState_getReg]; dsimp only [sgRejLoopSym.res, RegFile.get, E.eval, BinOp.eval]
                rw [hs12pr .x18 (by simp), hs11_env.s2, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
              have hultT : (BitVec.ofNat 64 trial + 1#64).ult (BitVec.ofNat 64 M_FTS) = decide (trial + 1 < M_FTS) := by
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, BitVec.ult,
                  bv_ofNat_toNat_of_lt (by unfold M_FTS at *; omega), bv_ofNat_toNat_of_lt (by decide)]
              by_cases hlt : trial + 1 < M_FTS
              · have hs13pc : s13.pc = 0x1104#64 := by
                  rw [SymState.toState_pc]; dsimp only [sgRejLoopSym.res]
                  rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs12pr .x18 (by simp), hs12pr .x19 (by simp), hs11_env.s2, hs11_env.s3, hultT, decide_eq_true hlt])]
                  dsimp only [E.eval]; decide
                have hs13_env : SgLoopEnv s13 skSeed msg l3Heap r0 (trial + 1) (rejCnt + 1) badL3' badL2' :=
                  { ro   := hs11_env.ro.of_memEqOutside (ranges := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp)
                    sk   := hs11_env.sk.of_memEqOutside (ranges := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp) (by simp)
                    msgM := msgInMem_of_memEqOutside hs11_env.msgM (rs := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp)
                    l3   := l3HeapInMem_of_memEqOutside hs11_env.l3 (rs := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp)
                    topT := topTargetInMem_of_memEqOutside hs11_env.topT (rs := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp)
                    dpA  := hs11_env.dpA.of_memEqOutside (ranges := []) (fun a _ => (hs13m a).trans (hs12m a)) le_rfl (by decide) (by decide) (by simp)
                    dpB  := hs11_env.dpB.of_memEqOutside (ranges := []) (fun a _ => (hs13m a).trans (hs12m a)) le_rfl (by decide) (by decide) (by simp)
                    cum  := hs11_env.cum.of_memEqOutside (ranges := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp)
                    bL3  := badL3InMem_of_memEqOutside hs11_env.bL3 (rs := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp)
                    bL2  := badL2InMem_of_memEqOutside hs11_env.bL2 (rs := []) (fun a _ => (hs13m a).trans (hs12m a)) (by simp)
                    sp   := (hs13pr .x2 (by simp)).trans ((hs12pr .x2 (by simp)).trans hs11_env.sp)
                    s0   := (hs13pr .x8 (by simp)).trans ((hs12pr .x8 (by simp)).trans hs11_env.s0)
                    s1   := (hs13pr .x9 (by simp)).trans ((hs12pr .x9 (by simp)).trans hs11_env.s1)
                    s2   := hs13_18
                    s3   := (hs13pr .x19 (by simp)).trans ((hs12pr .x19 (by simp)).trans hs11_env.s3)
                    s4   := (hs13pr .x20 (by simp)).trans hs12_20
                    s5   := (hs13pr .x21 (by simp)).trans ((hs12pr .x21 (by simp)).trans hs11_env.s5)
                    s6   := (hs13pr .x22 (by simp)).trans ((hs12pr .x22 (by simp)).trans hs11_env.s6)
                    s7   := (hs13pr .x23 (by simp)).trans ((hs12pr .x23 (by simp)).trans hs11_env.s7) }
                obtain ⟨s14, hstPH, hs14pc, hs14pr, hs14m, hs14buf⟩ := sg_prep_hbuf_spec hc.sg msg s13 hs13pc hs13_env.msgM
                have hs14_env : SgLoopEnv s14 skSeed msg l3Heap r0 (trial + 1) (rejCnt + 1) badL3' badL2' :=
                  hs13_env.preserve hs14pr (by decide) hs14m (fun r hr => by simp at hr; subst hr; decide)
                    (fun r hr => by simp at hr; subst hr; decide) (fun r hr => by simp at hr; subst hr; right; decide)
                    (fun r hr => by simp at hr; subst hr; right; decide) (fun r hr => by simp at hr; subst hr; right; decide)
                refine (SimRun.of_steps_val _ ((((hstPost.trans hstM).trans hstRI).trans hstRL).trans hstPH)).conseq
                  (by dsimp only [sgPostHtSym.res, sgRejIncSym.res, sgRejLoopSym.res]; omega) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨by dsimp only [sgPostHtSym.res, sgRejIncSym.res, sgRejLoopSym.res]; omega,
                  by dsimp only [sgPostHtSym.res, sgRejIncSym.res, sgRejLoopSym.res]; omega,
                  by dsimp only; rw [if_neg hcap, if_pos hlt]; exact ⟨hs14pc, hs14_env, hs14buf⟩⟩
              · have hs13pc : s13.pc = 0x12b0#64 := by
                  rw [SymState.toState_pc]; dsimp only [sgRejLoopSym.res]
                  rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs12pr .x18 (by simp), hs12pr .x19 (by simp), hs11_env.s2, hs11_env.s3, hultT, decide_eq_false hlt])]
                  dsimp only [E.eval]; decide
                have hstRF := symRun_reloc sgRejFailSym sgIndepRejFail (CodeAt.sub hc.sg 172 1 (by decide)) s13 (by rw [hs13pc]; decide) (by trivial)
                set s14 := sgRejFailSym.res.st.toState s13 (sgRejFailSym.res.pc.eval s13 + ((0x1000#64 + BitVec.ofNat 64 (4 * 172)) - 0x1000#64))
                have hs14pc : s14.pc = 0x12bc#64 := by rw [SymState.toState_pc]; dsimp only [sgRejFailSym.res, E.eval]; decide
                refine (SimRun.of_steps_val _ ((((hstPost.trans hstM).trans hstRI).trans hstRL).trans hstRF)).conseq
                  (by dsimp only [sgPostHtSym.res, sgRejIncSym.res, sgRejLoopSym.res, sgRejFailSym.res]; omega) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨by dsimp only [sgPostHtSym.res, sgRejIncSym.res, sgRejLoopSym.res, sgRejFailSym.res]; omega,
                  by dsimp only [sgPostHtSym.res, sgRejIncSym.res, sgRejLoopSym.res, sgRejFailSym.res]; omega,
                  by dsimp only; rw [if_neg hcap, if_neg hlt]; exact hs14pc⟩)
      refine hbind2.conseq (by omega) ?_
      rintro t res c ⟨_, _, _, _, ⟨_, ⟨_, _, _, _, hstH, hcycH⟩, _, rfl⟩, _, ⟨hst3, hcyc3, hpost⟩, _, rfl⟩ _
      exact ⟨by dsimp only [ExecCost.add]; omega, by dsimp only [ExecCost.add]; omega, hpost⟩)
  refine hbind1.conseq (by dsimp only [sgAttP1Sym.res, sgAttP2Sym.res]; omega) ?_
  rintro t res c ⟨_, _, _, _, ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstB, hcycB⟩, _, rfl⟩, _, ⟨hst2, hcyc2, hpost⟩, _, rfl⟩ _
  exact ⟨by dsimp only [ExecCost.add, sgAttP1Sym.res, sgAttP2Sym.res]; omega,
    by dsimp only [ExecCost.add, sgAttP1Sym.res, sgAttP2Sym.res]; omega, hpost⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgAttemptStep
