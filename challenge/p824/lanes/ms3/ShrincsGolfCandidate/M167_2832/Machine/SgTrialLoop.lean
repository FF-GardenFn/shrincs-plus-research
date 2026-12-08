import ShrincsGolfCandidate.M167_2832.Machine.SgAttemptStep

/-!
# `M167_2832` Sign Trial-Loop Induction Proof (`SgTrialLoop.lean`)

Proves `sg_trial_loop_spec` (`CODE_sg_start[77..174]` matching `SgIdealInv.signTryLoopParsed`)
by induction on `rem` (`fuel = rem + 1`, `trial + (rem + 1) = M_FTS`, `rejCnt ≤ REJ_CAP = 19`).
`SignProof.Entry` supplies the boot, setup and first-draw facts needed to start that induction.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop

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
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgFastCheck
open ShrincsGolfCandidate.M167_2832.Machine.SgAttemptStep

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

attribute [local irreducible] SimRun signAttemptParsedM

def SG_LOOP_MAX_STEPS (fuel rejCnt : Nat) : Nat :=
  fuel * 110 + (20 - rejCnt) * 1740000000

def SG_LOOP_MAX_CYCLES (fuel rejCnt : Nat) : Nat :=
  fuel * 250 + (20 - rejCnt) * 1740000000

private def sgLoopPost (t : MachineState) (opt : Option ParsedSig) : Prop :=
  match opt with
  | none => t.pc = 0x12bc#64
  | some ps => t.pc = 0x369c#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧ RodataAt t ∧ ParsedSigInMem t ps

private theorem sg_trial_loop_step {image : Image} (hc : SignCode image)
    (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (r0 : RVal) (rem : Nat)
    (ih : 0 < rem → ∀ trial rejCnt badL3 badL2 s,
      trial + rem = M_FTS → rejCnt ≤ REJ_CAP → s.pc = 0x1134#64 →
      SgLoopEnv s skSeed msg l3Heap r0 trial rejCnt badL3 badL2 → HMsgBufReady s msg →
      SimRun image s (signTryLoopParsed skSeed msg l3Heap r0 rem trial rejCnt badL3 badL2)
        (SG_LOOP_MAX_STEPS rem rejCnt)
        (fun t opt c => c.steps ≤ SG_LOOP_MAX_STEPS rem rejCnt ∧
          c.cycles ≤ SG_LOOP_MAX_CYCLES rem rejCnt ∧ sgLoopPost t opt))
    (trial rejCnt : Nat) (badL3 : List Nat) (badL2 : List (Nat × Nat))
    (s : MachineState) (hsum : trial + (rem + 1) = M_FTS) (hrej : rejCnt ≤ REJ_CAP)
    (hpc : s.pc = 0x1134#64)
    (env : SgLoopEnv s skSeed msg l3Heap r0 trial rejCnt badL3 badL2)
    (hbuf : HMsgBufReady s msg) :
    SimRun image s (signTryLoopParsed skSeed msg l3Heap r0 (rem + 1) trial rejCnt badL3 badL2)
      (SG_LOOP_MAX_STEPS (rem + 1) rejCnt)
      (fun t opt c => c.steps ≤ SG_LOOP_MAX_STEPS (rem + 1) rejCnt ∧
        c.cycles ≤ SG_LOOP_MAX_CYCLES (rem + 1) rejCnt ∧ sgLoopPost t opt) := by
  have ht : trial < M_FTS := by omega
  have hrej19 : rejCnt ≤ 19 := hrej
  unfold signTryLoopParsed
  dsimp only
  have hfc := sg_fast_check_spec hc skSeed msg l3Heap r0 trial rejCnt ht badL3 badL2 s hpc env hbuf
  set m2 := 2 + SG_LOOP_MAX_STEPS rem rejCnt
  have hm2_ge : 1740000000 + SG_LOOP_MAX_STEPS rem (rejCnt + 1) ≤ m2 := by
    dsimp only [m2, SG_LOOP_MAX_STEPS]; omega
  -- Helper for fast-reject exit at `0x12b4`
  have hSkip : ∀ u : MachineState, u.pc = 0x12b4#64 →
      SgLoopEnv u skSeed msg l3Heap r0 trial rejCnt badL3 badL2 → HMsgBufReady u msg →
      SimRun image u (signTryLoopParsed skSeed msg l3Heap r0 rem (trial + 1) rejCnt badL3 badL2) m2
        (fun t opt c2 => c2.steps ≤ m2 ∧ c2.cycles ≤ 2 + SG_LOOP_MAX_CYCLES rem rejCnt ∧ sgLoopPost t opt) := by
    intro u hupc uenv ubuf
    obtain ⟨u1, hstN, hu1pc, hu1_18, hu1pr, hu1m⟩ := sg_trial_next_spec hc.sg trial ht u hupc uenv.s2 uenv.s3
    cases rem with
    | zero =>
      have hnotlt : ¬ (trial + 1 < M_FTS) := by omega
      rw [if_neg hnotlt] at hu1pc
      unfold signTryLoopParsed
      refine (SimRun.of_steps_val none hstN).conseq (by dsimp only [m2, SG_LOOP_MAX_STEPS]; omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by dsimp only [m2, SG_LOOP_MAX_STEPS]; omega, by dsimp only [SG_LOOP_MAX_CYCLES]; omega, hu1pc⟩
    | succ rem' =>
      have hlt : trial + 1 < M_FTS := by omega
      rw [if_pos hlt] at hu1pc
      have hu1_env : SgLoopEnv u1 skSeed msg l3Heap r0 (trial + 1) rejCnt badL3 badL2 :=
        { ro   := uenv.ro.of_memEqOutside (ranges := []) (fun a _ => hu1m a) (by simp)
          sk   := uenv.sk.of_memEqOutside (ranges := []) (fun a _ => hu1m a) (by simp) (by simp)
          msgM := msgInMem_of_memEqOutside uenv.msgM (rs := []) (fun a _ => hu1m a) (by simp)
          l3   := l3HeapInMem_of_memEqOutside uenv.l3 (rs := []) (fun a _ => hu1m a) (by simp)
          topT := topTargetInMem_of_memEqOutside uenv.topT (rs := []) (fun a _ => hu1m a) (by simp)
          dpA  := uenv.dpA.of_memEqOutside (ranges := []) (fun a _ => hu1m a) le_rfl (by decide) (by decide) (by simp)
          dpB  := uenv.dpB.of_memEqOutside (ranges := []) (fun a _ => hu1m a) le_rfl (by decide) (by decide) (by simp)
          cum  := uenv.cum.of_memEqOutside (ranges := []) (fun a _ => hu1m a) (by simp)
          bL3  := badL3InMem_of_memEqOutside uenv.bL3 (rs := []) (fun a _ => hu1m a) (by simp)
          bL2  := badL2InMem_of_memEqOutside uenv.bL2 (rs := []) (fun a _ => hu1m a) (by simp)
          sp   := (hu1pr .x2 (by simp)).trans uenv.sp
          s0   := (hu1pr .x8 (by simp)).trans uenv.s0
          s1   := (hu1pr .x9 (by simp)).trans uenv.s1
          s2   := hu1_18
          s3   := (hu1pr .x19 (by simp)).trans uenv.s3
          s4   := (hu1pr .x20 (by simp)).trans uenv.s4
          s5   := (hu1pr .x21 (by simp)).trans uenv.s5
          s6   := (hu1pr .x22 (by simp)).trans uenv.s6
          s7   := (hu1pr .x23 (by simp)).trans uenv.s7 }
      have hu1_buf : HMsgBufReady u1 msg :=
        ⟨(hu1m _).trans ubuf.1, (hu1m _).trans ubuf.2.1, (hu1m _).trans ubuf.2.2.1,
         (hu1m _).trans ubuf.2.2.2.1, (hu1m _).trans ubuf.2.2.2.2.1, (hu1m _).trans ubuf.2.2.2.2.2⟩
      have hrec := ih (Nat.succ_pos rem') (trial + 1) rejCnt badL3 badL2 u1 (by omega) hrej hu1pc hu1_env hu1_buf
      refine (SimRun.steps_then hstN hrec).conseq (by dsimp only [m2]; omega) ?_
      rintro t opt c2 ⟨c', ⟨hs', hc', hpost⟩, _, rfl⟩ _
      exact ⟨by dsimp only [ExecCost.add, m2]; omega, by dsimp only [ExecCost.add]; omega, hpost⟩
  -- Bind fast-check result
  let afterAttempt (gd : GoodDigest) (res : PadResult (Nat ⊕ ParsedSig)) : OracleComp HashSpec (Option ParsedSig) :=
    match res with
    | .exhausted => pure none
    | .found (.inr ps) => pure (some ps)
    | .found (.inl fl) =>
      let l3 := if fl = 3 then gd.lf3.val :: badL3 else badL3
      let l2 := if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
      if rejCnt + 1 > REJ_CAP then pure none
      else signTryLoopParsed skSeed msg l3Heap r0 rem (trial + 1) (rejCnt + 1) l3 l2
  have hbind := hfc.bind
    (ideal₂ := fun ans =>
      let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
      match decodeHMsgTarget targetFn ans with
      | none => signTryLoopParsed skSeed msg l3Heap r0 rem (trial + 1) rejCnt badL3 badL2
      | some gd =>
          let lf3 := gd.lf3.val
          let lf2 := gd.lf2.val
          if badL3.contains lf3 || badL2.contains (lf3, lf2) then
            signTryLoopParsed skSeed msg l3Heap r0 rem (trial + 1) rejCnt badL3 badL2
          else signAttemptParsedM skSeed l3Heap (rAt r0 trial) gd >>= afterAttempt gd)
    (m₂ := m2)
    (P₂ := fun _ _ _ t opt c2 =>
      c2.steps ≤ m2 ∧ c2.cycles ≤ 2 + SG_LOOP_MAX_CYCLES rem rejCnt ∧ sgLoopPost t opt)
    (fun u ans _ hPu _ => by
      obtain ⟨uenv, ubuf, _, _, _, _, hmatch⟩ := hPu
      dsimp only
      cases hdec : decodeHMsgTarget (fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2) ans with
      | none =>
        rw [hdec] at hmatch
        exact hSkip u hmatch uenv ubuf
      | some gd =>
        rw [hdec] at hmatch
        dsimp only at hmatch ⊢
        by_cases hbad : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
        · rw [if_pos hbad] at hmatch ⊢
          exact hSkip u hmatch uenv ubuf
        · rw [if_neg hbad] at hmatch ⊢
          obtain ⟨hupc, huout, hu11, hu12, hu13⟩ := hmatch
          have hgd_eq : gd = mkGoodDigestOfAns ans := by
            unfold decodeHMsgTarget decodeHMsgCarry at hdec
            by_cases hc0 : hMsgCond ans
            · rw [if_pos hc0] at hdec; dsimp only at hdec
              by_cases hc1 : hMsgGateVal ans % HMSG_T_MSG = (authTopStrip (l3Heap.topSib (mkGoodDigestOfAns ans).lf3.val)).2
              · rw [if_pos hc1] at hdec; exact (Option.some.inj hdec).symm
              · rw [if_neg hc1] at hdec; cases hdec
            · rw [if_neg hc0] at hdec; cases hdec
          subst hgd_eq
          have hatt := sg_attempt_spec hc skSeed msg l3Heap hl3M r0 trial rejCnt ht hrej badL3 badL2 ans
            u hupc uenv huout hu11 hu12 hu13
          have hbindA := hatt.bind
            (ideal₂ := afterAttempt (mkGoodDigestOfAns ans))
            (m₂ := SG_LOOP_MAX_STEPS rem (rejCnt + 1))
            (P₂ := fun _ _ _ t opt c3 =>
              c3.steps ≤ SG_LOOP_MAX_STEPS rem (rejCnt + 1) ∧
              c3.cycles ≤ SG_LOOP_MAX_CYCLES rem (rejCnt + 1) ∧
              sgLoopPost t opt)
            (fun v res _ hPv _ => by
              obtain ⟨_, _, hres⟩ := hPv
              rcases res with _ | (fl | ps)
              · refine (SimRun.of_steps_val none (Steps.refl v)).conseq (Nat.zero_le _) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨Nat.zero_le _, Nat.zero_le _, hres.1⟩
              ·
                dsimp only [afterAttempt] at hres ⊢
                by_cases hcap : rejCnt + 1 > REJ_CAP
                · rw [if_pos hcap] at hres ⊢
                  refine (SimRun.of_steps_val none (Steps.refl v)).conseq (Nat.zero_le _) ?_
                  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                  exact ⟨Nat.zero_le _, Nat.zero_le _, hres⟩
                · rw [if_neg hcap] at hres ⊢
                  cases rem with
                  | zero =>
                    have hnotlt : ¬ (trial + 1 < M_FTS) := by omega
                    rw [if_neg hnotlt] at hres
                    unfold signTryLoopParsed
                    refine (SimRun.of_steps_val none (Steps.refl v)).conseq (Nat.zero_le _) ?_
                    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                    exact ⟨Nat.zero_le _, Nat.zero_le _, hres⟩
                  | succ rem' =>
                    have hlt : trial + 1 < M_FTS := by omega
                    rw [if_pos hlt] at hres
                    obtain ⟨hvpc, hvenv, hvbuf⟩ := hres
                    exact ih (Nat.succ_pos rem') (trial + 1) (rejCnt + 1) _ _ v (by omega) (by omega) hvpc hvenv hvbuf
              · refine (SimRun.of_steps_val (some ps) (Steps.refl v)).conseq (Nat.zero_le _) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                exact ⟨Nat.zero_le _, Nat.zero_le _, hres⟩)
          refine hbindA.conseq hm2_ge ?_
          rintro t opt c2 ⟨_, _, _, _, ⟨hstA, hcycA, _⟩, _, ⟨hst3, hcyc3, hpost⟩, _, rfl⟩ _
          exact ⟨by dsimp only [ExecCost.add, m2, SG_LOOP_MAX_STEPS] at hst3 ⊢; omega,
            by dsimp only [ExecCost.add, SG_LOOP_MAX_CYCLES] at hcyc3 ⊢; omega, hpost⟩)
  exact hbind.conseq (by dsimp only [m2, SG_LOOP_MAX_STEPS]; omega) (by
    rintro t opt c ⟨_, _, _, _, ⟨_, _, hst1, hcyc1, _, _, _⟩, _, ⟨hst2, hcyc2, hpost⟩, _, rfl⟩ _
    exact ⟨by dsimp only [ExecCost.add, m2, SG_LOOP_MAX_STEPS] at hst2 ⊢; omega,
      by dsimp only [ExecCost.add, SG_LOOP_MAX_CYCLES] at hcyc2 ⊢; omega, hpost⟩)

theorem sg_trial_loop_spec {image : Image} (hc : SignCode image)
    (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (r0 : RVal) (rem : Nat) :
    ∀ trial rejCnt badL3 badL2 s,
      trial + (rem + 1) = M_FTS → rejCnt ≤ REJ_CAP → s.pc = 0x1134#64 →
      SgLoopEnv s skSeed msg l3Heap r0 trial rejCnt badL3 badL2 → HMsgBufReady s msg →
      SimRun image s (signTryLoopParsed skSeed msg l3Heap r0 (rem + 1) trial rejCnt badL3 badL2)
        (SG_LOOP_MAX_STEPS (rem + 1) rejCnt)
        (fun t opt c => c.steps ≤ SG_LOOP_MAX_STEPS (rem + 1) rejCnt ∧
          c.cycles ≤ SG_LOOP_MAX_CYCLES (rem + 1) rejCnt ∧
          match opt with
          | none => t.pc = 0x12bc#64
          | some ps => t.pc = 0x369c#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧ RodataAt t ∧ ParsedSigInMem t ps) := by
  induction rem with
  | zero =>
    intro trial rejCnt badL3 badL2 s hsum hrej hpc env hbuf
    exact sg_trial_loop_step hc skSeed msg l3Heap hl3M r0 0 (fun h => by omega) trial rejCnt badL3 badL2 s hsum hrej hpc env hbuf
  | succ rem' ih =>
    intro trial rejCnt badL3 badL2 s hsum hrej hpc env hbuf
    exact sg_trial_loop_step hc skSeed msg l3Heap hl3M r0 (rem' + 1) (fun _ => ih) trial rejCnt badL3 badL2 s hsum hrej hpc env hbuf

end ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop

/-! Preparation of the first trial. Each phase hands its endpoint to the next as a state
    variable, together with its frame and its cost. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SignProof.Entry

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
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.PackSigProof
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop

open ShrincsGolfCandidate.M167_2832.Machine.SVSignCode

set_option Elab.async false
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

/-! Initial input and scratch memory. -/

def SkPrfInMem (s : MachineState) (skPrf : BitVec 128) : Prop :=
  s.getMem 0x0#64 = skPrf.extractLsb' 0 64 ∧
  s.getMem 0x8#64 = skPrf.extractLsb' 64 64

theorem skPrfInMem_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {skPrf : BitVec 128}
    (h : SkPrfInMem s skPrf) (hm : MemEqOutside rs s t) (hdisj : ∀ r ∈ rs, 0x10 ≤ r.1) :
    SkPrfInMem t skPrf :=
  ⟨(hm 0#64 (fun r hr => Or.inl (lt_of_lt_of_le (by decide : (0#64 : Word).toNat < 16) (hdisj r hr)))).trans h.1,
   (hm 8#64 (fun r hr => Or.inl (lt_of_lt_of_le (by decide : (8#64 : Word).toNat < 16) (hdisj r hr)))).trans h.2⟩

theorem dp0Zeroed_of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState} {dpBase : Word}
    (h : Dp0Zeroed s dpBase) (hm : MemEqOutside rs s t) (hhi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ rs, dpBase.toNat + 0x18000 ≤ r.1 ∨ r.2 ≤ dpBase.toNat) :
    Dp0Zeroed t dpBase := fun off hoff => by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have small : 8 * off < 2 ^ 64 := by omega
  have nowrap : dpBase.toNat + 8 * off < 2 ^ 64 := by omega
  have ha : (dpBase + BitVec.ofNat 64 (8 * off)).toNat = dpBase.toNat + 8 * off := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt small, Nat.mod_eq_of_lt nowrap]
  refine (hm (dpBase + BitVec.ofNat 64 (8 * off)) ?_).trans (h off hoff)
  intro r hr
  rw [ha]
  rcases hdisj r hr with hlo | hhi'
  · left; omega
  · right; omega

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen] <;> rfl

private theorem signImage_data : signImage.data = ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata := rfl

attribute [local irreducible] signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata
  Riscv.dataBase

private def loadInputs (pre : MachineState) (sp : Word) (sk : SecretKey) (msg : Message) : MachineState :=
  ((pre.writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2 sp

private abbrev signBoot (sk : SecretKey) (msg : Message) (base : Word) (data : List (BitVec 8)) : MachineState :=
  loadInputs (initialMachine.writeBytesAsWords base data) base sk msg

theorem submission_sign_image : submission.image .sign = signImage := rfl

-- Reduce only the two-element input-buffer list. Neither an image nor a list
-- of data bytes is known when we check this equation.
private theorem init_sign_form (images : Program → Image) (sk : SecretKey) (msg : Message) :
    initialState ⟨m167Sizes, m167Layout, images⟩ .sign (sk, msg) =
      signBoot sk msg (BitVec.ofNat 64 (Riscv.dataBase (images .sign))) (images .sign).data := by
  unfold initialState inputBuffers <;> rfl

private theorem sign_load (sk : SecretKey) (msg : Message) :
    initialState submission .sign (sk, msg) =
      signBoot sk msg DATA_BASE ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata := by
  have base : BitVec.ofNat 64 (Riscv.dataBase signImage) = DATA_BASE := congrArg (BitVec.ofNat 64) dataBase_sign
  calc
    _ = signBoot sk msg (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign)))
        (submission.image .sign).data := init_sign_form m167Images sk msg
    _ = signBoot sk msg (BitVec.ofNat 64 (Riscv.dataBase signImage)) signImage.data :=
      congrArg (fun img : Image => signBoot sk msg (BitVec.ofNat 64 (Riscv.dataBase img)) img.data) submission_sign_image
    _ = signBoot sk msg DATA_BASE signImage.data := congrArg (fun b => signBoot sk msg b signImage.data) base
    _ = _ := congrArg (signBoot sk msg DATA_BASE) signImage_data

attribute [local irreducible] initialState RodataAt

structure BootFacts (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  pc : s.pc = 0x1000#64
  sp : s.getReg .x2 = 0xfffbf0#64
  ro : RodataAt s
  prf : SkPrfInMem s (skPrfOf sk)
  seed : SkSeedInMem s (skSeedOf sk)
  message : MsgInMem s msg
  zero : ∀ a : Word, 0x50 ≤ a.toNat → a.toNat < RODATA_LO → s.getMem a = 0#64

-- These word proofs never receive an expression for initialized RAM.
private theorem key_prf_words (s0 : MachineState) (sk : SecretKey)
    (hb : ∀ i < 32, s0.getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8) :
    SkPrfInMem s0 (skPrfOf sk) := by
  have hw0 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 0 (by decide)
  have hw1 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 1 (by decide)
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x0#64 from by decide] at hw0
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x8#64 from by decide] at hw1
  refine ⟨hw0.trans ?_, hw1.trans ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]

private theorem key_seed_words (s0 : MachineState) (sk : SecretKey)
    (hb : ∀ i < 32, s0.getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8) :
    SkSeedInMem s0 (skSeedOf sk) := by
  have hw2 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 2 (by decide)
  have hw3 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hb 3 (by decide)
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x10#64 from by decide] at hw2
  rw [show (0x0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x18#64 from by decide] at hw3
  refine ⟨hw2.trans ?_, hw3.trans ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]

private theorem msg_words (s0 : MachineState) (msg : Message)
    (hb : ∀ i < 32, s0.getByte (0x30#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8) :
    MsgInMem s0 msg := by
  have hw0 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 0 (by decide)
  have hw1 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 1 (by decide)
  have hw2 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 2 (by decide)
  have hw3 := getMem_of_getByte s0 0x30#64 msg (by decide) (by decide) hb 3 (by decide)
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x30#64 from by decide] at hw0
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x38#64 from by decide] at hw1
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x40#64 from by decide] at hw2
  rw [show (0x30#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x48#64 from by decide] at hw3
  exact ⟨hw0, hw1, hw2, hw3⟩

private theorem input_length {n : Nat} (v : Bytes n) : (bytes v).length = n := by simp [bytes]

-- An aligned word beyond the two 32-byte inputs survives the corresponding
-- write. Prove the address inequality without a state or a byte list in scope.
private theorem after_input (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (len : bs.length = 32) (lo : base.toNat + 32 ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  apply getMem_writeBytesAsWords_ne
  intro k hk heq
  rw [len] at hk
  have h := congrArg BitVec.toNat heq
  have ha := a.isLt
  have small : 8 * k < 2 ^ 64 := by omega
  have nowrap : base.toNat + 8 * k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt small, Nat.mod_eq_of_lt nowrap] at h
  omega

private theorem key_word_ne_message (i k : Nat) (hi : i < 32) (hk : 8 * k < 32) :
    alignToDword (0#64 + BitVec.ofNat 64 i) ≠ 48#64 + BitVec.ofNat 64 (8 * k) := by
  intro eq
  have h := congrArg BitVec.toNat eq
  have low : (0#64 + BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.zero_add, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]
  have high : (48#64 + BitVec.ofNat 64 (8 * k)).toNat = 48 + 8 * k := by
    have nowrap : 48 + 8 * k < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (48#64 : Word).toNat = 48 from rfl,
      bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt nowrap]
  rw [alignToDword_toNat, low, high] at h
  omega

private theorem inputs_sk_bytes (pre : MachineState) (sk : SecretKey) (msg : Message)
    (i : Nat) (hi : i < 32) :
    (loadInputs pre DATA_BASE sk msg).getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
  have keep := getMem_writeBytesAsWords_ne (pre.writeBytesAsWords 0#64 (bytes sk)) 48#64 (bytes msg)
    (alignToDword (0#64 + BitVec.ofNat 64 i)) (fun k hk =>
      key_word_ne_message i k hi (lt_of_lt_of_eq hk (input_length msg)))
  unfold loadInputs MachineState.getByte
  rw [MachineState.getMem_setReg, keep]
  exact getByte_writeBytesAsWords_bytes pre 0#64 sk (by decide) (by decide) i hi

private theorem load_inputs_spec (pre : MachineState) (sk : SecretKey) (msg : Message)
    (pc : pre.pc = 0x1000#64) (ro : RodataAt pre)
    (zero : ∀ a : Word, a.toNat < RODATA_LO → pre.getMem a = 0#64) :
    BootFacts sk msg (loadInputs pre DATA_BASE sk msg) := by
  let mid := pre.writeBytesAsWords 0#64 (bytes sk)
  have hb := inputs_sk_bytes pre sk msg
  have ro1 := ro.writeBytesAsWords_below 0#64 (bytes sk) (by rw [input_length]; decide)
  have ro2 := ro1.writeBytesAsWords_below 48#64 (bytes msg) (by rw [input_length]; decide)
  refine ⟨?_, ?_, ro2.setReg .x2 DATA_BASE, key_prf_words _ sk hb, key_seed_words _ sk hb,
    msg_words _ msg ?_, ?_⟩
  · unfold loadInputs
    rw [MachineState.pc_setReg, pc_writeBytesAsWords, pc_writeBytesAsWords]
    exact pc
  · unfold loadInputs
    rw [MachineState.getReg_setReg_eq (by decide)]
  · intro i hi
    unfold loadInputs MachineState.getByte
    rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes mid 48#64 msg (by decide) (by decide) i hi
  · intro a lo hi
    unfold loadInputs
    rw [MachineState.getMem_setReg, after_input mid 48#64 (bytes msg) a (input_length msg) lo,
      after_input pre 0#64 (bytes sk) a (input_length sk) (by change 32 ≤ a.toNat; omega)]
    exact zero a hi

private theorem below_data (data : List (BitVec 8)) (hlen : data.length = 1040)
    (a : Word) (hi : a.toNat < RODATA_LO) :
    (initialMachine.writeBytesAsWords DATA_BASE data).getMem a = 0#64 := by
  have unchanged := getMem_writeBytesAsWords_ne initialMachine DATA_BASE data a (fun k hk heq => by
    rw [hlen] at hk
    have h := congrArg BitVec.toNat heq
    have small : 8 * k < 2 ^ 64 := by omega
    have nowrap : RODATA_LO + 8 * k < 2 ^ 64 := by unfold RODATA_LO; omega
    rw [BitVec.toNat_add, DATA_BASE_toNat, bv_ofNat_toNat_of_lt small, Nat.mod_eq_of_lt nowrap] at h
    omega)
  exact unchanged.trans (by rfl)

theorem boot_facts (sk : SecretKey) (msg : Message) : BootFacts sk msg (initialState submission .sign (sk, msg)) :=
  (congrArg (BootFacts sk msg) (sign_load sk msg)).mpr
    (load_inputs_spec
      (initialMachine.writeBytesAsWords DATA_BASE ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata) sk msg
      (pc_writeBytesAsWords initialMachine DATA_BASE ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata)
      (RodataAt.of_writeBytesAsWords initialMachine) (below_data _ rodataBytes_length))

theorem scratch_zero {s : MachineState}
    (zero : ∀ a : Word, 0x50 ≤ a.toNat → a.toNat < RODATA_LO → s.getMem a = 0#64) :
    Dp0Zeroed s ADDR_DP0_A ∧ Dp0Zeroed s ADDR_DP0_B ∧ BadL3InMem s [] ∧ BadL2InMem s [] := by
  have word (base off : Nat) (lo : 0x50 ≤ base) (hi : base + 8 * off < RODATA_LO) :
      s.getMem (BitVec.ofNat 64 base + BitVec.ofNat 64 (8 * off)) = 0#64 := by
    have lim : RODATA_LO < 2 ^ 64 := by decide
    have nowrap : base + 8 * off < 2 ^ 64 := lt_trans hi lim
    have addr : (BitVec.ofNat 64 base + BitVec.ofNat 64 (8 * off)).toNat = base + 8 * off := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : base < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 8 * off < 2 ^ 64), Nat.mod_eq_of_lt nowrap]
    exact zero _ (by rw [addr]; omega) (addr.symm ▸ hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off hoff
    exact word 0x10000 off (by decide) (by unfold RODATA_LO; omega)
  · intro off hoff
    exact word 0x28000 off (by decide) (by unfold RODATA_LO; omega)
  · intro i hi
    have h := word 0x60000 (i / 64) (by decide) (by unfold RODATA_LO; omega)
    rw [h] <;> simp
  · intro l3 h3 l2 h2
    have h := word 0x61000 ((512 * l3 + l2) / 64) (by decide) (by unfold RODATA_LO; omega)
    rw [h] <;> simp

private theorem node_lo_hi_toNat {nd : Node} (h128 : nd.toNat < 2 ^ 128) :
    (nd.extractLsb' 0 64).toNat + (nd.extractLsb' 64 64).toNat * 2 ^ 64 = nd.toNat := by
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : nd.toNat / 2 ^ 64 < 2 ^ 64)]
  omega

private theorem rOfAns_words (ans : BitVec 256) :
    ans.extractLsb' 0 64 = BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) ∧
    (((ans.extractLsb' 64 64) <<< ((32#64 : Word).toNat % 64)) >>> ((32#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) := by
  have hrN : (rOfAns ans).toNat = ans.toNat % 2 ^ 96 := by
    unfold rOfAns R_BITS; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have split96 : (rOfAns ans).toNat / 2 ^ 64 = ans.toNat / 2 ^ 64 % 2 ^ 32 := by
    rw [hrN, show (2 : Nat) ^ 96 = 2 ^ 32 * 2 ^ 64 from Nat.pow_add 2 32 64,
      Nat.mod_mul_left_div_self]
  have hi : (rOfAns ans).toNat / 2 ^ 64 < 2 ^ 64 := by
    have lim : (rOfAns ans).toNat < 2 ^ 96 := (rOfAns ans).isLt
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    calc
      _ = ans.toNat % 2 ^ 64 := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
      _ = (rOfAns ans).toNat % 2 ^ 64 := by
        rw [hrN, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ 96))]
      _ = _ := (bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))).symm
  · apply BitVec.eq_of_toNat_eq
    calc
      _ = (ans.extractLsb' 64 64).toNat % 2 ^ 32 :=
        bv_shl_shr_toNat (ans.extractLsb' 64 64) 32 (by decide)
      _ = ans.toNat / 2 ^ 64 % 2 ^ 32 := by
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 32 ≤ 64))]
      _ = (rOfAns ans).toNat / 2 ^ 64 := split96.symm
      _ = _ := (bv_ofNat_toNat_of_lt hi).symm

/-! Target division, DP tables, and the salt query frame. -/

-- Setup only transports the table specifications; computing a DP entry here
-- would expand its recursive sum over WOTS digits.
attribute [local irreducible] Dp0TableAt CumATableAt

private theorem returned_pc {t s : MachineState} {ra : Word}
    (ret : t.pc = s.getReg .x1 &&& ~~~1#64) (link : s.getReg .x1 = ra)
    (aligned : ra &&& ~~~1#64 = ra) : t.pc = ra :=
  ret.trans ((congrArg (fun x : Word => x &&& ~~~1#64) link).trans aligned)

theorem outside_subrange {a lo hi subLo subHi : Nat}
    (outside : a < lo ∨ hi ≤ a) (lower : lo ≤ subLo) (upper : subHi ≤ hi) :
    a < subLo ∨ subHi ≤ a :=
  outside.elim (fun h => Or.inl (lt_of_lt_of_le h lower)) (fun h => Or.inr (le_trans upper h))

-- Compare costs while the only inputs are the two divider costs.
private theorem target_cost {l r : Nat} (hl : l ≤ 654) (hr : r ≤ 654) :
    9 + 1 + l + (3 + 3) + 1 + r + 7 ≤ 1400 := by omega

private theorem setup_targets {image : Image} (hc : SignCode image)
    (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap) (s : MachineState)
    (hpc : s.pc = 0x1008#64) (hsp : s.getReg .x2 = 0xfffbf0#64)
    (hro : RodataAt s) (hl3 : L3HeapInMem s l3Heap) :
    ∃ k c t, Steps image s k c t ∧ c ≤ 1400 ∧ t.pc = 0x1068#64 ∧
      t.getReg .x2 = 0xfffbf0#64 ∧ MemEqOutside [(0x1380, 0x13b0)] s t ∧
      TopTargetInMem t l3Heap ∧ t.getReg .x10 = ADDR_DP0_A ∧ t.getReg .x11 = 11#64 ∧
      t.getReg .x12 = 43#64 ∧ t.getReg .x13 = 418#64 := by
  have hL : NodeAt s 0x50040#64 l3Heap.topLeft := (hl3.2 8 (by decide)).2 0 (by decide)
  have hR : NodeAt s 0x50060#64 l3Heap.topRight := (hl3.2 8 (by decide)).2 1 (by decide)
  have hTmRo : s.getMem 0xfffe20#64 = BitVec.ofNat 64 HMSG_T_MSG := hro.hmsgConsts.2.2.2.2.2.2.1
  -- 1. `sgSet1` (`2..10`) + `jal divmod_128_64` (`11`, topLeft)
  have hst1 := sgSet1_run hc.sg s hpc
  set s1 := sgSet1Sym.res.st.toState s (sgSet1Sym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemSet1 s _
  have hs1pr : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x18, .x19] s s1 := regsPreserved_of_sym sgPresSet1 s _
  have hs1pc : s1.pc = 0x102c#64 :=
    sgSet1_pc s
  obtain ⟨s2, hjal1, hs2pc, link1, hs2r, keep1⟩ := SVSignCode.call_at
    (pc := 0x102c#64) (target := SG_PC_divmod_128_64) (ra := 0x1030#64)
    11 hc.sg 0x1cd000ef#32 0x9cc#21 rfl rfl (by decide) (by decide) (by decide) s1 hs1pc
  have hs2m (a : Word) : s2.getMem a = s.getMem a := (keep1 a).trans (hs1m a)
  obtain ⟨s3, stD1, cycD1, hstD1Le, hcycD1Le, hstD1, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr2, hs3m2⟩ :=
    divmod128_64_spec hc.dm128 s2 hs2pc
      (l3Heap.topLeft.extractLsb' 0 64) (l3Heap.topLeft.extractLsb' 64 64) HMSG_T_MSG (by decide) (by decide)
      (by rw [hs2r .x10 (by simp), SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hL.1)
      (by rw [hs2r .x11 (by simp), SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hL.2.1)
      (by rw [hs2r .x12 (by simp), SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hTmRo)
  rw [node_lo_hi_toNat (inMerkle_lt128 hl3M.topLeft_inMerkle)] at hs3_10 hs3_11 hs3_12
  have hs3pc' : s3.pc = 0x1030#64 := returned_pc hs3pc link1 (by decide)
  have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => (hs3m2 a).trans (hs2m a)
  have hs3_8 : s3.getReg .x8 = 0x50000#64 := (hs3pr2 .x8 (by decide)).trans ((hs2r .x8 (by simp)).trans (by rw [SymState.toState_getReg] <;> rfl))
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 HMSG_T_MSG :=
    (hs3pr2 .x18 (by decide)).trans ((hs2r .x18 (by simp)).trans (by rw [SymState.toState_getReg]; dsimp only [sgSet1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hTmRo))
  have hs3_19 : s3.getReg .x19 = 0x1380#64 := (hs3pr2 .x19 (by decide)).trans ((hs2r .x19 (by simp)).trans (by rw [SymState.toState_getReg] <;> rfl))
  -- 2. `sgSet2a` (`12..14`) + `sgSet2b` (`15..17`) + `jal divmod_128_64` (`18`, topRight)
  have hst2a := sgSet2a_run hc.sg s3 hs3pc'
    hs3_19
  set s4a := sgSet2aSym.res.st.toState s3 (sgSet2aSym.res.pc.eval s3 + ((0x1000#64 + BitVec.ofNat 64 (4 * 12)) - 0x1000#64))
  have hs4apc : s4a.pc = 0x103c#64 :=
    sgSet2a_pc s3
  have hs4apr : RegsPreserved [] s3 s4a := regsPreserved_of_sym sgPresSet2a s3 _
  have hs4am3 : MemEqOutside [(0x1380, 0x13a0)] s3 s4a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSet2aSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (dsimp only [Addr.eval, E.eval]; rw [hs3_19]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hs4a_8 : s4a.getReg .x8 = 0x50000#64 := (hs4apr .x8 (by simp)).trans hs3_8
  have hst2b := sgSet2b_run hc.sg s4a hs4apc
    hs4a_8
  set s4 := sgSet2bSym.res.st.toState s4a (sgSet2bSym.res.pc.eval s4a + ((0x1000#64 + BitVec.ofNat 64 (4 * 15)) - 0x1000#64))
  have hst2 := hst2a.trans hst2b
  have hs4pc : s4.pc = 0x1048#64 :=
    sgSet2b_pc s4a
  have hs4pr3 : RegsPreserved [.x10, .x11, .x12] s3 s4 :=
    (hs4apr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym sgPresSet2b s4a _)
  have hs4m4a : ∀ a, s4.getMem a = s4a.getMem a := SymState.memEq_of_nil sgMemSet2b s4a _
  have hs4m3 : MemEqOutside [(0x1380, 0x13a0)] s3 s4 := fun a ha => (hs4m4a a).trans (hs4am3 a ha)
  have hs4_t1 : s4.getMem 0x1380#64 = BitVec.ofNat 64 (authTopStrip l3Heap.topLeft).2 ∧
      s4.getMem 0x1390#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 % 2 ^ 64) ∧
      s4.getMem 0x1398#64 = BitVec.ofNat 64 ((authTopStrip l3Heap.topLeft).1 / 2 ^ 64) := by
    refine ⟨(hs4m4a _).trans ?_, (hs4m4a _).trans ?_, (hs4m4a _).trans ?_⟩
    · rw [SymState.toState_getMem]; simp only [sgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_12
    · rw [SymState.toState_getMem]; simp only [sgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_10
    · rw [SymState.toState_getMem]; simp only [sgSet2aSym.res, memEval, Addr.eval, E.eval, hs3_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs3_11
  obtain ⟨s5, hjal2, hs5pc, link2, hs5r, hs5m4⟩ := SVSignCode.call_at
    (pc := 0x1048#64) (target := SG_PC_divmod_128_64) (ra := 0x104c#64)
    18 hc.sg 0x1b1000ef#32 0x9b0#21 rfl rfl (by decide) (by decide) (by decide) s4 hs4pc
  obtain ⟨s6, stD2, cycD2, hstD2Le, hcycD2Le, hstD2, hs6pc, hs6_10, hs6_11, hs6_12, hs6pr5, hs6m5⟩ :=
    divmod128_64_spec hc.dm128 s5 hs5pc
      (l3Heap.topRight.extractLsb' 0 64) (l3Heap.topRight.extractLsb' 64 64) HMSG_T_MSG (by decide) (by decide)
      (by rw [hs5r .x10 (by simp), SymState.toState_getReg]; dsimp only [sgSet2bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_8, hs4am3 _ (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide), hs3m]; exact hR.1)
      (by rw [hs5r .x11 (by simp), SymState.toState_getReg]; dsimp only [sgSet2bSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4a_8, hs4am3 _ (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide), hs3m]; exact hR.2.1)
      (by rw [hs5r .x12 (by simp), SymState.toState_getReg]; dsimp only [sgSet2bSym.res, RegFile.get, E.eval]
          exact (hs4apr .x18 (by simp)).trans hs3_18)
  rw [node_lo_hi_toNat (inMerkle_lt128 hl3M.topRight_inMerkle)] at hs6_10 hs6_11 hs6_12
  have hs6pc' : s6.pc = 0x104c#64 := returned_pc hs6pc link2 (by decide)
  have hs6m4 : ∀ a, s6.getMem a = s4.getMem a := fun a => (hs6m5 a).trans (hs5m4 a)
  have hs6_19 : s6.getReg .x19 = 0x1380#64 := (hs6pr5 .x19 (by decide)).trans ((hs5r .x19 (by simp)).trans ((hs4pr3 .x19 (by simp)).trans hs3_19))
  -- Store the right target and set the arguments for the first DP table.
  have hst3 := sgSet3_run hc.sg s6 hs6pc'
    hs6_19
  set s7 := sgSet3Sym.res.st.toState s6 (sgSet3Sym.res.pc.eval s6 + ((0x1000#64 + BitVec.ofNat 64 (4 * 19)) - 0x1000#64))
  have hs7pc : s7.pc = 0x1068#64 :=
    sgSet3_pc s6
  have hs7pr6 : RegsPreserved [.x10, .x11, .x12, .x13] s6 s7 := regsPreserved_of_sym sgPresSet3 s6 _
  have hs7m6 : MemEqOutside [(0x1388, 0x1390), (0x13a0, 0x13b0)] s6 s7 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSet3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x13a0, 0x13b0) (by simp) with h | h <;> (dsimp only at h; simp at h)
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x13a0, 0x13b0) (by simp) with h | h <;> (dsimp only at h; simp at h)
    · dsimp only [Addr.eval, E.eval]; rw [hs6_19]; intro heq; subst heq; rcases ha (0x1388, 0x1390) (by simp) with h | h <;> (dsimp only at h; simp at h)
  have hs7m : MemEqOutside [(0x1380, 0x13b0)] s s7 := fun a ha => by
    have ha' := ha (0x1380, 0x13b0) (by simp)
    rw [hs7m6 a (fun r hr => by
      rw [List.mem_cons, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact outside_subrange ha' (by decide) (by decide)),
      hs6m4 a, hs4m3 a (fun r hr => by
        rcases List.mem_singleton.mp hr with rfl
        exact outside_subrange ha' (by decide) (by decide)), hs3m a]
  have hs7_top : TopTargetInMem s7 l3Heap := by
    refine ⟨(hs7m6 0x1380#64 (fun r hr => by rw [List.mem_cons, List.mem_singleton] at hr; rcases hr with rfl | rfl <;> (left; decide))).trans ((hs6m4 _).trans hs4_t1.1), ?_,
      (hs7m6 0x1390#64 (fun r hr => by rw [List.mem_cons, List.mem_singleton] at hr; rcases hr with rfl | rfl <;> decide)).trans ((hs6m4 _).trans hs4_t1.2.1),
      (hs7m6 0x1398#64 (fun r hr => by rw [List.mem_cons, List.mem_singleton] at hr; rcases hr with rfl | rfl <;> decide)).trans ((hs6m4 _).trans hs4_t1.2.2), ?_, ?_⟩
    · rw [SymState.toState_getMem]; simp only [sgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_12
    · rw [SymState.toState_getMem]; simp only [sgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_10
    · rw [SymState.toState_getMem]; simp only [sgSet3Sym.res, memEval, Addr.eval, E.eval, hs6_19, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]; exact hs6_11
  have hs7_sp : s7.getReg .x2 = 0xfffbf0#64 :=
    (hs7pr6 .x2 (by simp)).trans ((hs6pr5 .x2 (by decide)).trans ((hs5r .x2 (by simp)).trans ((hs4pr3 .x2 (by simp)).trans ((hs3pr2 .x2 (by decide)).trans ((hs2r .x2 (by simp)).trans ((hs1pr .x2 (by simp)).trans hsp))))))
  have run := ((((((hst1.trans hjal1).trans hstD1).trans hst2).trans hjal2).trans hstD2).trans hst3)
  exact ⟨_, _, s7, run, target_cost hcycD1Le hcycD2Le, hs7pc, hs7_sp, hs7m, hs7_top,
    by rw [SymState.toState_getReg] <;> rfl, by rw [SymState.toState_getReg] <;> rfl,
    by rw [SymState.toState_getReg] <;> rfl, by rw [SymState.toState_getReg] <;> rfl⟩

private theorem table_cost {a b : Nat} (ha : a ≤ 50000) (hb : b ≤ 50000) :
    1 + a + 4 + 1 + b + 1 + 20128 ≤ 121000 := by omega

private theorem setup_tables {image : Image} (hc : SignCode image) (s7 : MachineState)
    (hs7pc : s7.pc = 0x1068#64) (sp : s7.getReg .x2 = 0xfffbf0#64)
    (a0 : s7.getReg .x10 = ADDR_DP0_A) (a1 : s7.getReg .x11 = 11#64)
    (a2 : s7.getReg .x12 = 43#64) (a3 : s7.getReg .x13 = 418#64)
    (hzA : Dp0Zeroed s7 ADDR_DP0_A) (hzB : Dp0Zeroed s7 ADDR_DP0_B) :
    ∃ k c t, Steps image s7 k c t ∧ c ≤ 121000 ∧ t.pc = 0x1084#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧
      MemEqOutside [dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s7 t ∧
      Dp0TableAt t ADDR_DP0_A 11 43 418 ∧ Dp0TableAt t ADDR_DP0_B 11 53 471 ∧ CumATableAt t := by
  obtain ⟨s8, hjalA, hs8pc, linkA, hs8r, hs8m7⟩ := SVSignCode.call_at
    (pc := 0x1068#64) (target := SG_PC_build_dp0_only) (ra := 0x106c#64)
    26 hc.sg 0x4ad000ef#32 0xcac#21 rfl rfl (by decide) (by decide) (by decide) s7 hs7pc
  obtain ⟨stA, cycA, s9, hstA, hcycA, hs9pc, hs9pr8, hs9m8, hs9_dpA⟩ :=
    buildDp0Only_spec (dpBase := ADDR_DP0_A) hc.dp0 11 43 418 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s8 hs8pc
      (dp0Zeroed_of_memEqOutside (rs := []) hzA (fun a _ => hs8m7 a) (by decide) (fun _ hr => by cases hr))
      ((hs8r .x10 (by decide)).trans a0) ((hs8r .x11 (by decide)).trans a1)
      ((hs8r .x12 (by decide)).trans a2) ((hs8r .x13 (by decide)).trans a3)
  have hs9pc' : s9.pc = 0x106c#64 := returned_pc hs9pc linkA (by decide)
  have hs9m7 : MemEqOutside [dp0Range ADDR_DP0_A] s7 s9 := fun a ha => (hs9m8 a ha).trans (hs8m7 a)
  -- 4. `sgSet4` (`27..30`) + `jal build_dp0_only` B (`31`) + `jal build_cum_a` (`32`)
  have hst4 := sgSet4_run hc.sg s9 hs9pc'
  set s10 := sgSet4Sym.res.st.toState s9 (sgSet4Sym.res.pc.eval s9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
  have hs10pc : s10.pc = 0x107c#64 :=
    sgSet4_pc s9
  have hs10m9 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil sgMemSet4 s9 _
  have hs10pr9 : RegsPreserved [.x10, .x11, .x12, .x13] s9 s10 := regsPreserved_of_sym sgPresSet4 s9 _
  obtain ⟨s11, hjalB, hs11pc, linkB, hs11r, keepB⟩ := SVSignCode.call_at
    (pc := 0x107c#64) (target := SG_PC_build_dp0_only) (ra := 0x1080#64)
    31 hc.sg 0x499000ef#32 0xc98#21 rfl rfl (by decide) (by decide) (by decide) s10 hs10pc
  have hs11m9 (a : Word) : s11.getMem a = s9.getMem a := (keepB a).trans (hs10m9 a)
  obtain ⟨stB, cycB, s12, hstB, hcycB, hs12pc, hs12pr11, hs12m11, hs12_dpB⟩ :=
    buildDp0Only_spec (dpBase := ADDR_DP0_B) hc.dp0 11 53 471 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s11 hs11pc
      (dp0Zeroed_of_memEqOutside (rs := [dp0Range ADDR_DP0_A]) hzB
        (fun a ha => (hs11m9 a).trans (hs9m7 a ha)) (by decide)
        (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide))
      (by rw [hs11r .x10 (by simp), SymState.toState_getReg] <;> rfl)
      (by rw [hs11r .x11 (by simp), SymState.toState_getReg] <;> rfl)
      (by rw [hs11r .x12 (by simp), SymState.toState_getReg] <;> rfl)
      (by rw [hs11r .x13 (by simp), SymState.toState_getReg] <;> rfl)
  have hs12pc' : s12.pc = 0x1080#64 := returned_pc hs12pc linkB (by decide)
  have hs12m9 : MemEqOutside [dp0Range ADDR_DP0_B] s9 s12 := fun a ha => (hs12m11 a ha).trans (hs11m9 a)
  have hs12_dpA : Dp0TableAt s12 ADDR_DP0_A 11 43 418 :=
    hs9_dpA.of_memEqOutside hs12m9 le_rfl (by decide) (by decide) (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; decide)
  obtain ⟨s13, hjalC, hs13pc, linkC, hs13r, hs13m12⟩ := SVSignCode.call_at
    (pc := 0x1080#64) (target := SG_PC_build_cum_a) (ra := 0x1084#64)
    32 hc.sg 0x571000ef#32 0xd70#21 rfl rfl (by decide) (by decide) (by decide) s12 hs12pc'
  obtain ⟨s14, hstC, hs14pc, hs14pr13, hs14m13, hs14_cum⟩ :=
    buildCumA_spec_exact hc.cuma s13 hs13pc
      (hs12_dpA.of_memEqOutside (ranges := []) (fun a _ => hs13m12 a) le_rfl (by decide) (by decide) (by simp))
  have hs14pc' : s14.pc = 0x1084#64 := returned_pc hs14pc linkC (by decide)
  have hs14m12 : MemEqOutside [cumARange] s12 s14 := fun a ha => (hs14m13 a ha).trans (hs13m12 a)
  have hs14m7 : MemEqOutside [dp0Range ADDR_DP0_A, dp0Range ADDR_DP0_B, cumARange] s7 s14 := fun a ha => by
    rw [hs14m12 a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha cumARange (by simp)),
      hs12m9 a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha (dp0Range ADDR_DP0_B) (by simp)),
      hs9m7 a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ha (dp0Range ADDR_DP0_A) (by simp))]
  have run := ((((((hjalA.trans hstA).trans hst4).trans hjalB).trans hstB).trans hjalC).trans hstC)
  have sp14 := (hs14pr13 .x2 (by decide)).trans ((hs13r .x2 (by decide)).trans
    ((hs12pr11 .x2 (by decide)).trans ((hs11r .x2 (by decide)).trans ((hs10pr9 .x2 (by decide)).trans
      ((hs9pr8 .x2 (by decide)).trans ((hs8r .x2 (by decide)).trans sp))))))
  exact ⟨_, _, s14, run, table_cost hcycA hcycB, hs14pc', sp14, hs14m7,
    hs12_dpA.of_memEqOutside hs14m12 le_rfl (by decide) (by decide)
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; decide),
    hs12_dpB.of_memEqOutside hs14m12 le_rfl (by decide) (by decide)
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; decide), hs14_cum⟩

private theorem setup_prf {image : Image} (hc : SignCode image) (s14 : MachineState)
    (skPrf : BitVec 128) (msg : Message) (hs14pc' : s14.pc = 0x1084#64)
    (hs14_prf : SkPrfInMem s14 skPrf) (hs14_msg : MsgInMem s14 msg) :
    ∃ t, Steps image s14 20 20 t ∧ t.pc = 0x10d4#64 ∧ t.getReg .x2 = s14.getReg .x2 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = 0x1040#64 ∧ hashInput t = wirePrfMsg skPrf msg ∧
      MemEqOutside [(0x1000, 0x1040)] s14 t := by
  have hst5 := sgSet5_run hc.sg s14 hs14pc'
  set s15 := sgSet5Sym.res.st.toState s14 (sgSet5Sym.res.pc.eval s14 + ((0x1000#64 + BitVec.ofNat 64 (4 * 33)) - 0x1000#64))
  have hs15pc : s15.pc = 0x10d4#64 :=
    sgSet5_pc s14
  have hs15pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s14 s15 := regsPreserved_of_sym sgPresSet5 s14 _
  have hs15m14 : MemEqOutside [(0x1000, 0x1040)] s14 s15 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgSet5Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hs15_10 : s15.getReg .x10 = 0x1000#64 := by rw [SymState.toState_getReg] <;> rfl
  have hs15_11 : s15.getReg .x11 = 64#64 := by rw [SymState.toState_getReg] <;> rfl
  have hq : hashInput s15 = wirePrfMsg skPrf msg := by
    unfold wirePrfMsg
    refine hashInput_eq_mkQuery s15 0x1000#64 1 le_rfl _ hs15_10 hs15_11 (by decide) (by decide) (fun j hj => ?_)
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    · change s15.getMem 0x1000#64 = BitVec.ofNat 64 TAG_PRF_MSG
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> rfl
    · change s15.getMem 0x1008#64 = skPrf.extractLsb' 0 64
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> exact hs14_prf.1
    · change s15.getMem 0x1010#64 = skPrf.extractLsb' 64 64
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> exact hs14_prf.2
    · change s15.getMem 0x1018#64 = msg.extractLsb' 0 64
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> exact hs14_msg.1
    · change s15.getMem 0x1020#64 = msg.extractLsb' 64 64
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> exact hs14_msg.2.1
    · change s15.getMem 0x1028#64 = msg.extractLsb' 128 64
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> exact hs14_msg.2.2.1
    · change s15.getMem 0x1030#64 = msg.extractLsb' 192 64
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> exact hs14_msg.2.2.2
    · change s15.getMem 0x1038#64 = 0#64
      rw [SymState.toState_getMem] <;>
        simp only [sgSet5Sym.res, memEval, Addr.eval, E.eval, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte] <;> rfl
    · omega
  exact ⟨s15, hst5, hs15pc, hs15pr .x2 (by decide),
    by rw [SymState.toState_getReg] <;> rfl, hs15_10, hs15_11,
    by rw [SymState.toState_getReg] <;> rfl, hq, hs15m14⟩

-- A phase's final state is a variable in the next phase. Concatenate their
-- written ranges without unfolding any of the states, tables or heap labels.
private theorem frame_cons {s t u : MachineState} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : MemEqOutside [r] s t) (g : MemEqOutside rs t u) : MemEqOutside (r :: rs) s u :=
  fun a ha => (g a (fun p hp => ha p (List.mem_cons_of_mem _ hp))).trans
    (h a (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ha _ (List.mem_cons_self ..)))

private theorem frame_last {s t u : MachineState} {r : Nat × Nat} {rs : List (Nat × Nat)}
    (h : MemEqOutside rs s t) (g : MemEqOutside [r] t u) : MemEqOutside (r :: rs) s u :=
  fun a ha => (g a (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ha _ (List.mem_cons_self ..))).trans
    (h a (fun p hp => ha p (List.mem_cons_of_mem _ hp)))

private theorem setup_cost {a b : Nat} (ha : a ≤ 1400) (hb : b ≤ 121000) :
    a + b + 20 ≤ 130000 := by omega

theorem sg_setup_mid {image : Image} (hc : SignCode image)
    (skPrf skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (s : MachineState) (hpc : s.pc = 0x1008#64) (hsp : s.getReg .x2 = 0xfffbf0#64)
    (hro : RodataAt s) (hprf : SkPrfInMem s skPrf) (hsk : SkSeedInMem s skSeed) (hmsg : MsgInMem s msg)
    (hl3 : L3HeapInMem s l3Heap) (hzA : Dp0Zeroed s ADDR_DP0_A) (hzB : Dp0Zeroed s ADDR_DP0_B)
    (hb3 : BadL3InMem s []) (hb2 : BadL2InMem s []) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 130000 ∧ cyc ≤ 130000 ∧
      t.pc = 0x10d4#64 ∧ t.getReg .x2 = 0xfffbf0#64 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      hashInput t = wirePrfMsg skPrf msg ∧
      RodataAt t ∧ SkSeedInMem t skSeed ∧ MsgInMem t msg ∧ L3HeapInMem t l3Heap ∧ TopTargetInMem t l3Heap ∧
      Dp0TableAt t ADDR_DP0_A 11 43 418 ∧ Dp0TableAt t ADDR_DP0_B 11 53 471 ∧ CumATableAt t ∧
      BadL3InMem t [] ∧ BadL2InMem t [] := by
  obtain ⟨k1, c1, u, first, h1, up, usp, f1, top, a0, a1, a2, a3⟩ :=
    setup_targets hc l3Heap hl3M s hpc hsp hro hl3
  obtain ⟨k2, c2, v, tables, h2, vp, vsp, f2, dpA, dpB, cum⟩ :=
    setup_tables hc u up usp a0 a1 a2 a3
      (dp0Zeroed_of_memEqOutside hzA f1 (by decide)
        (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide))
      (dp0Zeroed_of_memEqOutside hzB f1 (by decide)
        (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide))
  have f12 := frame_cons f1 f2
  obtain ⟨t, prf, tp, tsp, t5, t10, t11, t12, query, f3⟩ :=
    setup_prf hc v skPrf msg vp
      (skPrfInMem_of_memEqOutside hprf f12 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> decide))
      (msgInMem_of_memEqOutside hmsg f12 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> left <;> decide))
  have allMem := frame_last f12 f3
  have afterTargets := frame_last f2 f3
  have path := (first.trans tables).trans prf
  have bound := setup_cost h1 h2
  refine ⟨_, _, t, path, (steps_le_cycles path).trans bound, bound, tp, tsp.trans vsp,
    t5, t10, t11, t12, query, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hro.of_memEqOutside allMem (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  · apply hsk.of_memEqOutside allMem <;> intro r hr <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> left <;> decide
  · exact msgInMem_of_memEqOutside hmsg allMem (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> left <;> decide)
  · exact l3HeapInMem_of_memEqOutside hl3 allMem (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> right <;> decide)
  · exact topTargetInMem_of_memEqOutside top afterTargets (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide)
  · exact dpA.of_memEqOutside f3 le_rfl (by decide) (by decide)
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
  · exact dpB.of_memEqOutside f3 le_rfl (by decide) (by decide)
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
  · exact cum.of_memEqOutside f3 (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
  · exact badL3InMem_of_memEqOutside hb3 allMem (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> right <;> decide)
  · exact badL2InMem_of_memEqOutside hb2 allMem (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> right <;> decide)

-- Install the salt and set up the first digest frame before the trial
-- simulation is introduced. The result state of these 23 steps is abstract.
theorem prepare_draw {image : Image} (hc : SignCode image) (seed : BitVec 128) (msg : Message)
    (l3Heap : L3Heap) (u3 : MachineState) (hu3pc : u3.pc = 0x10d4#64)
    (hu3sp : u3.getReg .x2 = 0xfffbf0#64) (hu3_12 : u3.getReg .x12 = 0x1040#64)
    (hu3_ro : RodataAt u3) (hu3_sk : SkSeedInMem u3 seed) (hu3_msg : MsgInMem u3 msg)
    (hu3_l3 : L3HeapInMem u3 l3Heap) (hu3_top : TopTargetInMem u3 l3Heap)
    (hu3_dpA : Dp0TableAt u3 ADDR_DP0_A 11 43 418) (hu3_dpB : Dp0TableAt u3 ADDR_DP0_B 11 53 471)
    (hu3_cum : CumATableAt u3) (hu3_b3 : BadL3InMem u3 []) (hu3_b2 : BadL2InMem u3 [])
    (prfR : BitVec 256) :
    ∃ t, Steps image (writeHash u3 prfR) 23 23 t ∧ t.pc = 0x1134#64 ∧
      SgLoopEnv t seed msg l3Heap (rOfAns prfR) 0 0 [] [] ∧ HMsgBufReady t msg := by
  set u4' := writeHash u3 prfR
  have hu4pc : u4'.pc = 0x10d8#64 := by dsimp only [u4']; rw [writeHash_pc, hu3pc] <;> decide
  have hu4m : MemEqOutside [(0x1040, 0x1060)] u3 u4' := fun a ha => by
    have hne := ha (0x1040, 0x1060) (by simp)
    exact writeHash_getMem_ne u3 prfR a
      (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
      (by rw [hu3_12]; intro h; subst h; simp at hne) (by rw [hu3_12]; intro h; subst h; simp at hne)
  have hu4_12 : u4'.getReg .x12 = 0x1040#64 := (writeHash_getReg u3 prfR .x12).trans hu3_12
  have hu4_out : u4'.getMem 0x1040#64 = prfR.extractLsb' 0 64 ∧ u4'.getMem 0x1048#64 = prfR.extractLsb' 64 64 := by
    have hw := writeHash_getMem_words u3 prfR; rw [hu3_12] at hw; exact ⟨hw.1, hw.2.1⟩
  have hu4_top : TopTargetInMem u4' l3Heap :=
    topTargetInMem_of_memEqOutside hu3_top hu4m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
  have hst6 := sgSet6_run hc.sg u4' hu4pc
    hu4_12
  set u5 := sgSet6Sym.res.st.toState u4' (sgSet6Sym.res.pc.eval u4' + ((0x1000#64 + BitVec.ofNat 64 (4 * 54)) - 0x1000#64))
  have hu5pc : u5.pc = 0x1104#64 :=
    sgSet6_pc u4'
  have hu5m4 : ∀ a, u5.getMem a = u4'.getMem a := SymState.memEq_of_nil sgMemSet6 u4' _
  have hu5m : MemEqOutside [(0x1040, 0x1060)] u3 u5 := fun a ha => (hu5m4 a).trans (hu4m a ha)
  have hu5pr : RegsPreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u4' u5 := regsPreserved_of_sym sgPresSet6 u4' _
  have hrW := rOfAns_words prfR
  have hu5_env : SgLoopEnv u5 seed msg l3Heap (rOfAns prfR) 0 0 [] [] :=
    { ro   := hu3_ro.of_memEqOutside hu5m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; decide)
      sk   := hu3_sk.of_memEqOutside hu5m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; decide) (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; decide)
      msgM := msgInMem_of_memEqOutside hu3_msg hu5m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; decide)
      l3   := l3HeapInMem_of_memEqOutside hu3_l3 hu5m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
      topT := topTargetInMem_of_memEqOutside hu4_top (rs := []) (fun a _ => hu5m4 a) (by simp)
      dpA  := hu3_dpA.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
      dpB  := hu3_dpB.of_memEqOutside hu5m le_rfl (by decide) (by decide) (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
      cum  := hu3_cum.of_memEqOutside hu5m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
      bL3  := badL3InMem_of_memEqOutside hu3_b3 hu5m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
      bL2  := badL2InMem_of_memEqOutside hu3_b2 hu5m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
      sp   := (hu5pr .x2 (by simp)).trans ((writeHash_getReg u3 prfR .x2).trans hu3sp)
      s0   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hu4_12, hu4_out.1]; exact hrW.1
      s1   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [hu4_12, show (0x1040#64 : Word) + 8#64 = 0x1048#64 from rfl, hu4_out.2]; exact hrW.2
      s2   := by rw [SymState.toState_getReg] <;> rfl
      s3   := by rw [SymState.toState_getReg] <;> rfl
      s4   := by rw [SymState.toState_getReg] <;> rfl
      s5   := by rw [SymState.toState_getReg] <;> rfl
      s6   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.1
      s7   := by rw [SymState.toState_getReg]; dsimp only [sgSet6Sym.res, RegFile.get, E.eval, Addr.eval]; exact hu4_top.2.1 }
  obtain ⟨u6, hstPH, hu6pc, hu6pr, hu6m, hu6buf⟩ := sg_prep_hbuf_spec hc.sg msg u5 hu5pc hu5_env.msgM
  have hu6_env : SgLoopEnv u6 seed msg l3Heap (rOfAns prfR) 0 0 [] [] :=
    hu5_env.preserve hu6pr (by decide) hu6m (fun r hr => by rcases List.mem_singleton.mp hr with rfl; decide)
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; decide) (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
      (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide) (fun r hr => by rcases List.mem_singleton.mp hr with rfl; right; decide)
  exact ⟨u6, hst6.trans hstPH, hu6pc, hu6_env, hu6buf⟩

end ShrincsGolfCandidate.M167_2832.Machine.SignProof.Entry
