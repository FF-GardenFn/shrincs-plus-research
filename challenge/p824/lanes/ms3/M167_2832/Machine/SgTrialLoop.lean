import ShrincsGolfCandidate.M167_2832.Machine.SgAttemptStep

/-!
# `M167_2832` Sign Trial-Loop Induction Proof (`SgTrialLoop.lean`)

Proves `sg_trial_loop_spec` (`CODE_sg_start[77..174]` matching `SgIdealInv.signTryLoopParsed`)
by induction on `rem` (`fuel = rem + 1`, `trial + (rem + 1) = M_FTS`, `rejCnt ≤ REJ_CAP = 19`).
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
          else
            do match ← signAttemptParsedM skSeed l3Heap (rAt r0 trial) gd with
            | .exhausted => pure none
            | .found (.inr ps) => pure (some ps)
            | .found (.inl failedLayer) =>
                let badL3' := if failedLayer = 3 then lf3 :: badL3 else badL3
                let badL2' := if failedLayer = 2 then (lf3, lf2) :: badL2 else badL2
                let rejCnt' := rejCnt + 1
                if rejCnt' > REJ_CAP then pure none
                else signTryLoopParsed skSeed msg l3Heap r0 rem (trial + 1) rejCnt' badL3' badL2')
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
            (ideal₂ := fun res =>
              match res with
              | .exhausted => pure none
              | .found (.inr ps) => pure (some ps)
              | .found (.inl failedLayer) =>
                  let badL3' := if failedLayer = 3 then (mkGoodDigestOfAns ans).lf3.val :: badL3 else badL3
                  let badL2' := if failedLayer = 2 then ((mkGoodDigestOfAns ans).lf3.val, (mkGoodDigestOfAns ans).lf2.val) :: badL2 else badL2
                  if rejCnt + 1 > REJ_CAP then pure none
                  else signTryLoopParsed skSeed msg l3Heap r0 rem (trial + 1) (rejCnt + 1) badL3' badL2')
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
                dsimp only at hres ⊢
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
