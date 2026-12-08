import ShrincsGolfCandidate.Bgs4.Machine.SignBgs
import ShrincsGolfCandidate.Bgs4.Machine.SignLoop
import ShrincsGolfCandidate.Bgs4.Machine.GcGate

/-!
# `S = 2,883 B` signer: the memoized trial loop against `signTryLoopMemo` (`SignTrial.lean`)

`loop_core`: from `sign_hmsg_loop` (or `sign_fail` once the trials are exhausted), the machine lockstep-simulates
`Scheme.signTryLoopMemo skSeed r0 msg fuel i m` and ends at `sign_fail` (`none`) or at the `call pack_sig` word
(`some …`, with every signature node in `NARR` and the counters in `CTRS`).

The hypertree phase enters as the hypothesis `HtSpecHyp` (discharged in `SignHt`). The step bound is
`ATT * fuel`: every trial is charged a full attempt (forest + hypertree), which is what the program allows when
every accepted trial is rejected.

Carry1 (`S = 2,874 B`): patched copy of the accepted 2,881-byte leader's file (the organizer's repository, Apache
License 2.0): the hypertree phase runs `signHtLoopEG … (layerTgt tbl pos)` and needs the top-half digits `TgAt`
(`TG`, kept by every phase: `KeepRegion` includes it); `SignStatic` carries the decoder group's state (`G`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignTrial

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignBgs
open ShrincsGolfCandidate.Bgs4.Machine.SignLoop
open ShrincsGolfCandidate.Bgs4.Machine.GcTable (TblAt TblAt.of_frame TblAt.of_memEqOutside)
open ShrincsGolfCandidate.Bgs4.Machine.GcGate (gxAns)
open ShrincsGolfCandidate.Bgs4.Machine.SignTargets

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

variable {G : GrpSpecs}

/-! ### 1. The hypertree interface -/

/-- Memory every later phase still needs: `RSTATE`, the memo bitmaps + `REJ_CNT`, `NARR` slots `0..8`, `13..58`,
    `139..142`, `TBL`, Carry1: `TG`. -/
def KeepRegion (a : Word) : Prop :=
  (0x2b00 ≤ a.toNat ∧ a.toNat < 0x2b20) ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x1E040) ∨
  (0x3000 ≤ a.toNat ∧ a.toNat < 0x3120) ∨ (0x31a0 ≤ a.toNat ∧ a.toNat < 0x3760) ∨
  (0x4160 ≤ a.toNat ∧ a.toNat < 0x41e0) ∨ (0x20000 ≤ a.toNat ∧ a.toNat < 0x28000) ∨
  (0x2e00 ≤ a.toNat ∧ a.toNat < 0x2e50)

/-- The hypertree part of the signature in `NARR` / `CTRS`. -/
structure HtOut (s1s oths auths : List Node) (ctrs : List Nat) (t : MachineState) : Prop where
  len : s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4
  s1 : ∀ l, l < 4 → NarrAt t (9 + l) (s1s.getD l 0)
  oth : ∀ j, j < 80 → NarrAt t (59 + j) (oths.getD j 0)
  auth : ∀ j, j < 37 → NarrAt t (143 + j) (auths.getD j 0)
  ctr : ∀ l, l < 4 → t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l))) =
      BitVec.ofNat 64 (ctrs.getD l 0 % htWireRadix l) ∧
    ctrs.getD l 0 < htMaxCtr l

def HtGood (G : GrpSpecs) (sk : SecretKey) (msg : Message) (pos HS HC HCF : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) (c : ExecCost) : Prop :=
  (match res with
    | Sum.inl l => t.pc = AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
        t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
    | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x14c0#64 ∧ HtOut s1s oths auths ctrs t) ∧
  SignStatic G sk msg t ∧ (∀ a, KeepRegion a → t.getMem a = s.getMem a) ∧ c.steps ≤ HS ∧
  c.cycles ≤ (match res with | Sum.inl _ => HCF | Sum.inr _ => HC)

/-- What `SignHt.ht_specG` provides (Carry1: the layer targets `layerTgt tbl pos`, read from `TG`). -/
def HtSpecHyp (G : GrpSpecs) (sk : SecretKey) (msg : Message) (HS HC HCF : Nat) : Prop :=
  ∀ (s : MachineState) (pos : Nat) (cur : Node × Node) (tbl : Nat → Nat → BitVec 256),
    s.pc = 0x138c#64 → SignStatic G sk msg s → TblAt s tbl → TgAt s tbl → s.getReg .x4 = BitVec.ofNat 64 pos →
    pos < POS_LIMIT → BgsMerkleReduce.ChildAt s cur.1 cur.2 →
    SimRun signImage s (signHtLoopEG (skSeedOf sk) tbl (layerTgt tbl pos) D_LAYERS pos cur [] [] [] []) HS
      (HtGood G sk msg pos HS HC HCF s)

/-! ### 2. The loop -/

/-- Final state of the trial loop. -/
def LoopGood (G : GrpSpecs) (sk : SecretKey) (msg : Message) (t : MachineState) : Option SignRes → Prop
  | none => t.pc = AutoLayout.SG_PC_sign_fail
  | some (r, fts, (s1s, oths, auths, ctrs)) =>
      t.pc = 0x14c0#64 ∧ SignStatic G sk msg t ∧ NarrAt t 13 (r.setWidth 129) ∧ fts.length = 58 ∧
      (∀ k, k < 58 → NarrAt t (BgsTree.narrOfBgs k) (fts.getD k 0)) ∧ HtOut s1s oths auths ctrs t

/-! SIGN-CAP budget: a cheap trial costs `TRS` steps (`TRC` cycles); at most `REJ_CAP + 1` trials run the
expensive part (forest + hypertree + reject tail, `EXS` / `EXC`), so the loop from `(fuel, k)` costs at most
`TRS · fuel + EXS · (REJ_CAP + 1 - k)`. -/
def TRS : Nat := TRIAL_STEPS + 7
def TRC : Nat := TRIAL_STEPS + ORACLE_QUERY_RISCV_CYCLES + 7
def EXS (HS : Nat) : Nat := 202 + FTS_STEPS + HS + 48
def EXC (HC : Nat) : Nat := 262 + FTS_CYCLES + HC
def EXCF (HCF : Nat) : Nat := 262 + FTS_CYCLES + HCF + 48
def LB (HS fuel k : Nat) : Nat := TRS * fuel + EXS HS * (REJ_CAP + 1 - k)
def LBC (HC HCF fuel k : Nat) : Nat := TRC * fuel + EXCF HCF * (REJ_CAP - k) + max (EXC HC) (EXCF HCF)

theorem lb_fuel (HS fuel k : Nat) : LB HS (fuel + 1) k = LB HS fuel k + TRIAL_STEPS + 7 := by
  unfold LB TRS; ring
theorem lbc_fuel (HC HCF fuel k : Nat) :
    LBC HC HCF (fuel + 1) k = LBC HC HCF fuel k + TRIAL_STEPS + ORACLE_QUERY_RISCV_CYCLES + 7 := by
  unfold LBC TRC; ring
theorem lb_k (HS fuel k : Nat) (hk : k ≤ REJ_CAP) :
    LB HS fuel k = LB HS fuel (k + 1) + (202 + FTS_STEPS + HS + 48) := by
  unfold LB EXS
  rw [show REJ_CAP + 1 - k = (REJ_CAP + 1 - (k + 1)) + 1 by omega]; ring
theorem lbc_k (HC HCF fuel k : Nat) (hk : k < REJ_CAP) :
    LBC HC HCF fuel k = LBC HC HCF fuel (k + 1) + (262 + FTS_CYCLES + HCF + 48) := by
  unfold LBC EXCF
  rw [show REJ_CAP - k = (REJ_CAP - (k + 1)) + 1 by omega]; ring

/-- The state after one trial step: the next trial (with `k` rejections counted so far), or `sign_fail` after
    the last one. -/
def Next (G : GrpSpecs) (sk : SecretKey) (msg : Message) (r0 : RVal) (i : Nat) (m : MemoPR) (tbl : Nat → Nat → BitVec 256) (k : Nat)
    (u : MachineState) : Prop :=
  if i < M_FTS then LoopInv G sk msg r0 i m tbl u ∧ u.getMem REJ_CNT = BitVec.ofNat 64 k
  else u.pc = AutoLayout.SG_PC_sign_fail

theorem keep_static_ranges : ∀ r ∈ ftsMem, StaticFree r := by
  intro r hr
  simp only [ftsMem, layerMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp [StaticFree, SEL_LO]

theorem narr_keep_region {s t : MachineState} {j : Nat} {nd : Node}
    (hk : ∀ a, KeepRegion a → t.getMem a = s.getMem a)
    (hj : j < 9 ∨ (13 ≤ j ∧ j ≤ 58) ∨ (139 ≤ j ∧ j ≤ 142)) (h : NarrAt s j nd) : NarrAt t j nd := by
  have hjN : j < N_NARR := by unfold N_NARR; omega
  have key : ∀ k, k ≤ 16 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk' =>
    hk _ (by unfold KeepRegion; rw [narrW_toNat hjN (by omega)]; omega)
  exact ⟨(key 0 (by omega)).trans h.1, (key 8 (by omega)).trans h.2.1, (key 16 (by omega)).trans h.2.2⟩

theorem narrOfBgs_range (k : Nat) (hk : k < 58) :
    BgsTree.narrOfBgs k < 9 ∨ (13 ≤ BgsTree.narrOfBgs k ∧ BgsTree.narrOfBgs k ≤ 58) ∨
      (139 ≤ BgsTree.narrOfBgs k ∧ BgsTree.narrOfBgs k ≤ 142) := by
  unfold BgsTree.narrOfBgs BgsTree.narrEdge BgsTree.narrLeafGuard BgsTree.narrForestAuth
  split_ifs <;> omega

/-- Addresses that the forest phase does not write. -/
theorem fts_keep {s t : MachineState} (hm : MemEqOutside ftsMem s t) (a : Word)
    (ha : (0x2b00 ≤ a.toNat ∧ a.toNat < 0x2b20) ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x1E040) ∨
      (0x31a0 ≤ a.toNat ∧ a.toNat < 0x31b8)) : t.getMem a = s.getMem a := by
  apply hm; intro r hr
  simp only [ftsMem, layerMem, SEL_LO, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> (dsimp only) <;> omega

theorem trial_step (sk : SecretKey) (msg : Message) (r0 : RVal) (tbl : Nat → Nat → BitVec 256) (HS HC HCF : Nat)
    (hHt : HtSpecHyp G sk msg HS HC HCF)
    (fuel i : Nat) (m : MemoPR) (k : Nat) (u : MachineState) (hfi : fuel + 1 + i = M_FTS) (hk : k ≤ REJ_CAP)
    (ih : ∀ (i' : Nat) (m' : MemoPR) (k' : Nat) (u' : MachineState), fuel + i' = M_FTS → k' ≤ REJ_CAP →
      Next G sk msg r0 i' m' tbl k' u' →
      SimRun signImage u' (signTryLoopMemo (skSeedOf sk) tbl r0 msg fuel i' m' k') (LB HS fuel k')
        (fun t res c => LoopGood G sk msg t res ∧ c.steps ≤ LB HS fuel k' ∧ c.cycles ≤ LBC HC HCF fuel k'))
    (hinv : LoopInv G sk msg r0 i m tbl u) (hcnt : u.getMem REJ_CNT = BitVec.ofNat 64 k) :
    SimRun signImage u (signTryLoopMemo (skSeedOf sk) tbl r0 msg (fuel + 1) i m k) (LB HS (fuel + 1) k)
      (fun t res c => LoopGood G sk msg t res ∧ c.steps ≤ LB HS (fuel + 1) k ∧ c.cycles ≤ LBC HC HCF (fuel + 1) k) := by
  have hi : i < M_FTS := by omega
  obtain ⟨hpc, hstat, hmemo, hr, hx19, hx18, hx20, hx21, hbuf, htbl, htg⟩ := hinv
  have hT := hmsgTrial_spec (rAt r0 i) msg m tbl u hpc hx18 hr hbuf hmemo htbl
  have hm1 := lb_fuel HS fuel k
  have hm2 := lbc_fuel HC HCF fuel k
  have hk1 := lb_k HS fuel k hk
  rw [signTryLoopMemo]
  refine (SimRun.bind hT (m₂ := LB HS fuel k + 7)
    (P₂ := fun _ _ _ (t : MachineState) (res : Option SignRes) (c : ExecCost) =>
      LoopGood G sk msg t res ∧ c.steps ≤ LB HS fuel k + 7 ∧ c.cycles ≤ LBC HC HCF fuel k + 7)
    (fun t ans c₁ hP _ => ?_)).conseq (by omega) ?_
  rotate_left
  · rintro t res c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, hcs, hcc, _, _⟩, _, ⟨hg, hs2, hc2⟩, _, rfl⟩ _
    refine ⟨hg, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega
  obtain ⟨hpcT, hdig, hregsT, hmemT, _, _, _, _⟩ := hP
  rw [show decodeHMsgT tbl ans = decodeHMsg (gxAns tbl ans) from rfl]
  have htblT : TblAt t tbl := htbl.of_memEqOutside hmemT
    (by intro r hr; simp [trialMem] at hr; rcases hr with rfl | rfl <;> (left; decide))
  have htgT : TgAt t tbl := htg.of_memEqOutside hmemT
    (by intro r hr; simp [trialMem] at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  -- facts at `t` (after the trial)
  have hstatT : SignStatic G sk msg t :=
    hstat.of_memEqOutside (hregsT .x2 (by decide)) hmemT
      (by intro r hr; simp [trialMem] at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  have hmemoT : MemoAt t m :=
    hmemo.of_memEqOutside hmemT (by intro r hr; simp [trialMem] at hr; rcases hr with rfl | rfl <;> simp)
  have hrT : RRegs t (rAt r0 i) := by
    obtain ⟨lo, hi', hlo, hhi, hrp, h8, h9⟩ := hr
    exact ⟨lo, hi', hlo, hhi, hrp, (hregsT .x8 (by decide)).trans h8, (hregsT .x9 (by decide)).trans h9⟩
  have hbufT : HBufMsg t msg := by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbuf
    have k : ∀ a : Word, 0x1018 ≤ a.toNat → a.toNat < 0x1040 → t.getMem a = u.getMem a := fun a h1 h2 =>
      hmemT a (by intro r hr; simp [trialMem] at hr; rcases hr with rfl | rfl <;> (dsimp only) <;> omega)
    exact ⟨(k _ (by decide) (by decide)).trans b1, (k _ (by decide) (by decide)).trans b2,
      (k _ (by decide) (by decide)).trans b3, (k _ (by decide) (by decide)).trans b4,
      (k _ (by decide) (by decide)).trans b5⟩
  have hx19T := (hregsT .x19 (by decide)).trans hx19
  have hx18T := (hregsT .x18 (by decide)).trans hx18
  have hx20T := (hregsT .x20 (by decide)).trans hx20
  have hx21T := (hregsT .x21 (by decide)).trans hx21
  have hcntT : t.getMem REJ_CNT = BitVec.ofNat 64 k :=
    (hmemT _ (by intro r hr; simp [trialMem] at hr; rcases hr with rfl | rfl <;> (right; decide))).trans hcnt
  by_cases hacc : trialAccept m (gxAns tbl ans)
  swap
  · -- not accepted (rejected digest or memo skip): `sign_hmsg_next`
    rw [if_neg hacc] at hpcT
    obtain ⟨t', hst, hmem', hnext⟩ :=
      next_chain sk msg r0 i m tbl t hpcT hstatT hmemoT hrT hx19T hx18T hx20T hx21T hbufT htblT htgT hi
    have hnext' : Next G sk msg r0 (i + 1) m tbl k t' := by
      unfold Next
      by_cases h : i + 1 < M_FTS
      · rw [if_pos h] at hnext ⊢; exact ⟨hnext, (hmem' _).trans hcntT⟩
      · rw [if_neg h] at hnext ⊢; exact hnext
    have hrec := SimRun.steps_then hst (ih (i + 1) m k t' (by omega) hk hnext')
    have hgoal : SimRun signImage t (signTryLoopMemo (skSeedOf sk) tbl r0 msg fuel (i + 1) m k)
        (LB HS fuel k + 7)
        (fun t res c => LoopGood G sk msg t res ∧ c.steps ≤ LB HS fuel k + 7 ∧
          c.cycles ≤ LBC HC HCF fuel k + 7) :=
      hrec.conseq (by omega) (fun t res c ⟨c', ⟨hg, hcs, hcc⟩, _, hc⟩ _ => by
        subst hc; exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)
    cases hd : decodeHMsg (gxAns tbl ans) with
    | none => exact hgoal
    | some gd =>
      have hskip : memoSkip m gd.pos.toNat = true := by
        by_contra h
        exact hacc ((trialAccept_iff m (gxAns tbl ans)).mpr ⟨gd, hd, by simpa using h⟩)
      simp only [hskip, ↓reduceIte]
      exact hgoal
  · -- accepted: forest, hypertree, then reject (next trial) or done
    rw [if_pos hacc] at hpcT
    obtain ⟨gd, hd, hskip⟩ := (trialAccept_iff m (gxAns tbl ans)).mp hacc
    simp only [hd, hskip, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, hstOk, hpc1, hstat1, hmemo1, hdig1, hranks1, hrs1, h2b1, hnR1, hx4_1, hx27_1, hx8_1, hx18_1,
      hx21_1, hx20_1, hmem1⟩ := hmsgOk_spec sk msg (rAt r0 i) i (gxAns tbl ans) m t hpcT hstatT hmemoT hdig hrT
        hx21T hx19T
    obtain ⟨hgpos, _, _, _⟩ := gd_fields hd
    have hx4' : s1.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by rw [hx4_1, hgpos]
    have htbl1 : TblAt s1 tbl := htblT.of_memEqOutside hmem1
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (left; decide))
    have htg1 : TgAt s1 tbl := htgT.of_memEqOutside hmem1
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [StaticFree, SEL_LO])
    have hF := fts_spec (skSeedOf sk) (gxAns tbl ans) gd hd s1 hpc1 hstat1.sp hstat1.seed hstat1.ccap hstat1.dp hranks1 hx4'
      hx8_1 hx18_1 hx20_1 hx21_1 hx27_1
    have hcnt1 : s1.getMem REJ_CNT = BitVec.ofNat 64 k :=
      (hmem1 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (right; decide))).trans hcntT
    refine (SimRun.steps_then hstOk (SimRun.bind hF (m₂ := HS + 48 + LB HS fuel (k + 1))
      (P₂ := fun _ _ _ (t : MachineState) (res : Option SignRes) (c : ExecCost) =>
        LoopGood G sk msg t res ∧ c.steps ≤ HS + 48 + LB HS fuel (k + 1) ∧
          262 + FTS_CYCLES + c.cycles ≤ LBC HC HCF fuel k)
      (fun t₂ p c₂ hP2 _ => ?_))).conseq (by omega) ?_
    rotate_left
    · rintro t' res c ⟨c', ⟨t₂, p, c₂, c₃, ⟨_, _, _, _, _, _, _, _, hcs, hcc⟩, _, ⟨hg, hs3, hc3⟩, _, rfl⟩, _, rfl⟩ _
      refine ⟨hg, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega
    obtain ⟨children, fts⟩ := p
    obtain ⟨hpc2, hchild, hfl, hfn, hx2_2, hx4_2, _, hmem2, _, _⟩ := hP2
    dsimp only at hchild hfl hfn
    have hstat2 : SignStatic G sk msg t₂ :=
      hstat1.of_memEqOutside (by rw [hx2_2, hstat1.sp]) hmem2 keep_static_ranges
    have hk12 : ∀ a : Word, ((0x2b00 ≤ a.toNat ∧ a.toNat < 0x2b20) ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x1E040) ∨
        (0x31a0 ≤ a.toNat ∧ a.toNat < 0x31b8)) → t₂.getMem a = s1.getMem a := fts_keep hmem2
    have hmemo2 : MemoAt t₂ m := hmemo1.of_getMem_eq fun a h1 h2 => hk12 a (by right; left; omega)
    have htbl2 : TblAt t₂ tbl := htbl1.of_memEqOutside hmem2 (by
      intro r hr
      simp only [ftsMem, layerMem, SEL_LO, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> (dsimp only) <;> omega)
    have htg2 : TgAt t₂ tbl := htg1.of_memEqOutside hmem2 keep_static_ranges
    have hH := hHt t₂ gd.pos.toNat (children) tbl hpc2 hstat2 htbl2 htg2 hx4_2 gd.inRange hchild
    have hcnt2 : t₂.getMem REJ_CNT = BitVec.ofNat 64 k :=
      (hk12 _ (by right; left; constructor <;> decide)).trans hcnt1
    refine (SimRun.bind hH (m₂ := 48 + LB HS fuel (k + 1))
      (P₂ := fun _ a _ (t : MachineState) (res : Option SignRes) (c : ExecCost) =>
        LoopGood G sk msg t res ∧ c.steps ≤ 48 + LB HS fuel (k + 1) ∧
        262 + FTS_CYCLES + (match a with | Sum.inl _ => HCF | Sum.inr _ => HC) + c.cycles ≤ LBC HC HCF fuel k)
      (fun t₃ htRes c₃ hP3 _ => ?_)).conseq (by omega) ?_
    rotate_left
    · rintro t' res c ⟨t₃, a, c₃, c₄, ⟨_, _, _, hcs, hcc⟩, _, ⟨hg, hs4, hc4⟩, _, rfl⟩ _
      refine ⟨hg, ?_, ?_⟩ <;> simp only [ExecCost.add] at hcc hc4 ⊢ <;> omega
    obtain ⟨hres3, hstat3, hkeep3, _, _⟩ := hP3
    have htbl3 : TblAt t₃ tbl := htbl2.of_frame fun a h1 h2 => hkeep3 a (by unfold KeepRegion; omega)
    have htg3 : TgAt t₃ tbl := htg2.of_frame fun a h1 h2 => hkeep3 a (by unfold KeepRegion; omega)
    have hmemo3 : MemoAt t₃ m := hmemo2.of_getMem_eq fun a h1 h2 => hkeep3 a (by unfold KeepRegion; omega)
    have hcnt3 : t₃.getMem REJ_CNT = BitVec.ofNat 64 k := (hkeep3 _ (by unfold KeepRegion; decide)).trans hcnt2
    cases htRes with
    | inl l =>
      obtain ⟨hpc3, hl, hx3, hx4⟩ := hres3
      have hrs3 : RStateAt t₃ (rAt r0 i) i := by
        obtain ⟨lo, hi', hlo, hhi, hrp, e0, e8, e24⟩ := hrs1
        have k : ∀ a : Word, 0x2b00 ≤ a.toNat → a.toNat < 0x2b20 → t₃.getMem a = s1.getMem a := fun a h1 h2 =>
          (hkeep3 a (by unfold KeepRegion; omega)).trans (hk12 a (by left; omega))
        exact ⟨lo, hi', hlo, hhi, hrp, (k _ (by decide) (by decide)).trans e0, (k _ (by decide) (by decide)).trans e8,
          (k _ (by decide) (by decide)).trans e24⟩
      have h2b3 : t₃.getMem 0x2b10#64 = 0#64 :=
        ((hkeep3 _ (by unfold KeepRegion; decide)).trans (hk12 _ (by left; decide))).trans h2b1
      obtain ⟨n, u', hn, hst, hcase⟩ := reject_chain sk msg r0 i m tbl l gd.pos.toNat k t₃ hpc3 hl gd.inRange hx3
        hx4 hstat3 hmemo3 hrs3 h2b3 hi hk hcnt3 htbl3 htg3
      show SimRun signImage t₃ (if k = REJ_CAP then pure none
          else signTryLoopMemo (skSeedOf sk) tbl r0 msg fuel (i + 1) (memoAdd m l gd.pos.toNat) (k + 1)) _ _
      by_cases hkc : k = REJ_CAP
      · rw [if_pos hkc]
        rw [if_pos hkc] at hcase
        exact (SimRun.steps_then hst (SimRun.of_steps_val none (Steps.refl u'))).conseq (by omega)
          (fun t res c ⟨c', ⟨ht, ha, hc'⟩, _, hc⟩ _ => by
            subst ht ha hc' hc
            exact ⟨hcase, by simp only [ExecCost.add]; omega,
              by simp only [ExecCost.add]; unfold LBC EXCF
                 have hmx := Nat.le_max_right (EXC HC) (262 + FTS_CYCLES + HCF + 48); omega⟩)
      · rw [if_neg hkc]
        rw [if_neg hkc] at hcase
        obtain ⟨hcntU, hnext⟩ := hcase
        have hnext' : Next G sk msg r0 (i + 1) (memoAdd m l gd.pos.toNat) tbl (k + 1) u' := by
          unfold Next
          by_cases h : i + 1 < M_FTS
          · rw [if_pos h] at hnext ⊢; exact ⟨hnext, hcntU⟩
          · rw [if_neg h] at hnext ⊢; exact hnext
        have hk2 := lbc_k HC HCF fuel k (by omega)
        exact (SimRun.steps_then hst (ih (i + 1) (memoAdd m l gd.pos.toNat) (k + 1) u' (by omega) (by omega)
          hnext')).conseq (by omega)
          (fun t res c ⟨c', ⟨hg, hcs, hcc⟩, _, hc⟩ _ => by
            subst hc; exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)
    | inr res =>
      obtain ⟨s1s, oths, auths, ctrs⟩ := res
      obtain ⟨hpc3, hout⟩ := hres3
      refine (SimRun.of_steps_val (some (rAt r0 i, fts, (s1s, oths, auths, ctrs))) (Steps.refl t₃)).conseq
        (by omega) (fun t a c ⟨ht, ha, hc⟩ _ => ?_)
      subst ht ha hc
      refine ⟨⟨hpc3, hstat3, ?_, hfl, ?_, hout⟩, by simp, ?_⟩
      · exact narr_keep_region hkeep3 (by omega)
          ⟨(hk12 _ (by right; right; rw [narrW_toNat (by decide) (by decide)]; omega)).trans hnR1.1,
           (hk12 _ (by right; right; rw [narrW_toNat (by decide) (by decide)]; omega)).trans hnR1.2.1,
           (hk12 _ (by right; right; rw [narrW_toNat (by decide) (by decide)]; omega)).trans hnR1.2.2⟩
      · intro k hk
        exact narr_keep_region hkeep3 (narrOfBgs_range k hk) (hfn k hk)
      · unfold LBC
        have h1 : (match (Sum.inr (s1s, oths, auths, ctrs) :
            Sum Nat (List Node × List Node × List Node × List Nat)) with
          | Sum.inl _ => HCF | Sum.inr _ => HC) = HC := rfl
        have h2 : ({ steps := 0, cycles := 0, blocks := 0, calls := 0 } : ExecCost).cycles = 0 := rfl
        rw [h1, h2]
        have hmx : 262 + FTS_CYCLES + HC + 0 ≤ LBC HC HCF fuel k :=
          calc 262 + FTS_CYCLES + HC + 0 = EXC HC := by unfold EXC; omega
            _ ≤ max (EXC HC) (EXCF HCF) := Nat.le_max_left _ _
            _ ≤ LBC HC HCF fuel k := Nat.le_add_left _ _
        exact hmx

theorem loop_core (sk : SecretKey) (msg : Message) (r0 : RVal) (tbl : Nat → Nat → BitVec 256) (HS HC HCF : Nat)
    (hHt : HtSpecHyp G sk msg HS HC HCF) :
    ∀ (fuel i : Nat) (m : MemoPR) (k : Nat) (u : MachineState), fuel + i = M_FTS → k ≤ REJ_CAP →
      Next G sk msg r0 i m tbl k u →
      SimRun signImage u (signTryLoopMemo (skSeedOf sk) tbl r0 msg fuel i m k) (LB HS fuel k)
        (fun t res c => LoopGood G sk msg t res ∧ c.steps ≤ LB HS fuel k ∧ c.cycles ≤ LBC HC HCF fuel k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i m k u hfi hk hn
    have hi : ¬ i < M_FTS := by omega
    unfold Next at hn; rw [if_neg hi] at hn
    unfold signTryLoopMemo
    exact (SimRun.of_steps_val none (Steps.refl u)).conseq (by omega)
      (fun t a c ⟨ht, ha, hc⟩ _ => by subst ht ha hc; exact ⟨hn, by simp, by simp⟩)
  | succ fuel ih =>
    intro i m k u hfi hk hn
    have hi : i < M_FTS := by omega
    unfold Next at hn; rw [if_pos hi] at hn
    exact trial_step sk msg r0 tbl HS HC HCF hHt fuel i m k u (by omega) hk
      (fun i' m' k' u' h1 h2 h3 => ih i' m' k' u' h1 h2 h3) hn.1 hn.2

end ShrincsGolfCandidate.Bgs4.Machine.SignTrial
