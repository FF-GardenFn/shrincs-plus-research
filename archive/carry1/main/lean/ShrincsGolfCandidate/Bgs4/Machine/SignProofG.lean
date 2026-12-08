import ShrincsGolfCandidate.Bgs4.Machine.SignTrial
import ShrincsGolfCandidate.Bgs4.Machine.GcTable
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-!
# Gate-carry signer (`S = 2,881 B`): top-level lockstep simulation, parametric core (`SignProofG.lean`)

Port of ercument's (c681a42f) `SignProofG.lean` onto the `9L5` machine.

**Gate carry.** `signIdealRes` builds the top table (`topTableM`) right after `PRF_msg`; the machine does it with the
`ttab` stub (sign word `30`, `GcTable.TableBuildHyp`). This file is parametric in

* the table-build constants `TS` / `TC` (`GcTable.TableBuildHyp`),
* the hypertree constants `HS` / `HC` / `HCF` (`SignTrial.HtSpecHyp`, against `signHtLoopEG`),
* the pack + halt constants `FK` / `FC` (`FinalGen`: `call pack_sig` on any `NARR` contents, the transmitted buffer
  being `PublicWire.compact (encodeSig (topStripSig p))` whenever the full view `p` is `EncodableFull`),
* `EncHyp`: every honest output's full view is `EncodableFull`.

`SignProof.lean` closes the four `Certificate` theorems with the concrete specs. The signature buffer is
`encodeSig (topStripSig (mkOfRes x))`: `NARR[179]` holds the full slot-`40` node (`auth[3][8]`, read from `TBL`), which
`pack_sig` strips to `auth[3][8] >> 16`.

`sign_execSim_fuel`: for every machine fuel `F ≥ SIGN_STEPS TS HS FK + 1`, `Riscv.execute signImage F (initialState …)`
lockstep-simulates `signIdealRes sk msg` (the memoized `signIdeal` before its final `encodeSig ∘ topStripSig` map):
equal compressions and calls on every oracle path, failure iff the ideal returns `none`, and on `some x` the
transmitted signature buffer equals `PublicWire.compact (encodeSig (topStripSig (mkOfRes x)))` whenever `mkOfRes x`
is `EncodableFull`.

SIGN-CAP: the program fails on the `REJ_CAP + 1 = 15`-th non-skipped rejection and runs `M_FTS = 2^25` trials, so the
budget is `TS + 14 + LB HS M_FTS 0` after the entry (`SignTrial.loop_core`).

Carry1 (`S = 2,874 B`): patched copy of the accepted 2,881-byte leader's file (the organizer's repository, Apache
License 2.0). Sign word `1` is `jal cinit` (hypothesis `SignStart.CinitSpec G.Tab`), word `30` is `jal tsetup`
(`SignTargets.tsetup_spec`: `ttab` through `TableBuildHyp`, then the digits of both top halves in `TG`, using
`G.divmod`); the output map is `encodeSig ∘ topStripSig` (slot `40` stripped to its `42` raw bits and quotient digit);
`FinalGen` takes the eight `HT_PARAMS` fields `cinit` keeps (`HtKeepAt`). The budget counts `tsetup` as
`TSETUP_STEPS TS` / `TSETUP_CYCLES TC`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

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
open ShrincsGolfCandidate.Bgs4.Machine.SignLoop
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial
open ShrincsGolfCandidate.Bgs4.Machine.SignTargets

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

variable {G : GrpSpecs}

/-- `signIdeal` before the final `encodeSig ∘ topStripSig` map. -/
def signIdealRes (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option SignRes) := do
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let tbl ← topTableM (skSeedOf sk)
  signTryLoopMemo (skSeedOf sk) tbl (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0

def mkOfRes : SignRes → ParsedSig
  | (r, fts, (s1s, oths, auths, ctrs)) => mkParsedSig r fts s1s oths auths ctrs

def outOf : Option SignRes → Option (Bytes S_BYTES)
  | none => none
  | some x => some (encodeSig (topStripSig (mkOfRes x)))

theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) = (signIdealRes sk msg >>= fun res => pure (outOf res)) := by
  unfold signIdeal signIdealRes
  simp only [bind_assoc]
  refine bind_congr fun rAns => bind_congr fun tbl => bind_congr fun res => ?_
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrs⟩ <;> rfl

/-- The `EncodableFull`-independent end of the signer (`call pack_sig` and exit), for the counters (in full: they are
    below `htWireRadix l = htMaxCtr l`, so the reduction is the identity) and ANY nodes
    in `NARR` (given slot by slot, as `SignFinal.narrSigAt_mkParsedSig` takes them; slot `40` = `NARR[179]` holding
    the full node): the halting `ecall` is reached after exactly `FK` steps,
    and the transmitted buffer is `PublicWire.compact (encodeSig (topStripSig …))` when the full view is
    `EncodableFull`. The counter cells are spelled `0x1358 + 8 l` (= `SigCodec.ctrW l` by `rfl`), so this file does
    not import the codec. Discharged in `SignProof` (codec's `SignFinal.final_spec` / `SignPackGen.final_halts`). -/
def FinalGen (FK FC : Nat) : Prop :=
  ∀ (s : MachineState) (ctrs : List Nat) (r : RVal) (fts s1s oths auths : List Node), s.pc = 0x14c0#64 →
    HtKeepAt s → s.getReg .x2 = SEL_BASE →
    (∀ l : Fin D_LAYERS, s.getMem (BitVec.ofNat 64 (0x1358 + 8 * l.val)) =
      BitVec.ofNat 64 (ctrs.getD l.val 0 % htWireRadix l.val)) →
    NarrAt s 13 (r.setWidth 129) → (∀ k < 58, NarrAt s (BgsTree.narrOfBgs k) (fts.getD k 0)) →
    (∀ l < 4, NarrAt s (9 + l) (s1s.getD l 0)) → (∀ j < 80, NarrAt s (59 + j) (oths.getD j 0)) →
    (∀ j < 37, NarrAt s (143 + j) (auths.getD j 0)) →
    ∃ t k c, Steps signImage s k c t ∧ k ≤ FK ∧ c ≤ FC ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      (EncodableFull (mkParsedSig r fts s1s oths auths ctrs) →
        readBuffer t 80 PUB_BYTES =
          PublicWire.compact (encodeSig (topStripSig (mkParsedSig r fts s1s oths auths ctrs))))

/-- Every honest output's full view is `EncodableFull` (discharged in `SignProof` from `topTable_canon`). -/
def EncHyp : Prop :=
  ∀ (h : Hash) (sk : SecretKey) (msg : Message) (x : SignRes),
    evalWithAnswerFn h (signIdealRes sk msg) = some x → EncodableFull (mkOfRes x)

/-- The relation the machine run satisfies against `signIdealRes`. -/
def SignRel (B : Nat) (e : Execution) (res : Option SignRes) (blks _calls : Nat) : Prop :=
  e.compressions = blks ∧ e.cycles ≤ B ∧
  (res = none → e.exit = .failure) ∧
  (∀ x, res = some x → e.exit = .success ∧
    (EncodableFull (mkOfRes x) →
      readBuffer e.state 80 PUB_BYTES = PublicWire.compact (encodeSig (topStripSig (mkOfRes x)))))

/-- SIGN-CAP budget (gate carry): entry (words `0..29`), the top-table build (`TS`), the start tail (`14`, words
    `31..44`), `M_FTS` cheap trials and at most `REJ_CAP + 1` expensive attempts (`LB`), pack + halt. -/
def SIGN_STEPS (TS HS FK : Nat) : Nat := START_STEPS + (TSETUP_STEPS TS + (14 + LB HS M_FTS 0)) + (FK + 2)
def SIGN_CYCLES (TC HC HCF FC : Nat) : Nat :=
  START_CYCLES + (TSETUP_CYCLES TC + (14 + LBC HC HCF M_FTS 0)) + (FC + 2) + 1

theorem tsetup_static_free : ∀ r ∈ tsetupMem, StaticFreeT r := by
  intro r hr
  simp only [tsetupMem, GcTable.ttabMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;>
    simp [StaticFreeT, SEL_LO, GcTable.TT_LO]

theorem tsetup_memo_free : ∀ r ∈ tsetupMem, r.2 ≤ 0x10000 ∨ 0x1E038 ≤ r.1 := by
  intro r hr
  simp only [tsetupMem, GcTable.ttabMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [SEL_LO, GcTable.TT_LO]

theorem tsetup_rejcnt_free :
    ∀ r ∈ tsetupMem, (0x1E038#64 : Word).toNat < r.1 ∨ r.2 ≤ (0x1E038#64 : Word).toNat := by
  intro r hr
  simp only [tsetupMem, GcTable.ttabMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [SEL_LO, GcTable.TT_LO]

theorem sign_execSim_fuel (sk : SecretKey) (msg : Message) (TS TC HS HC HCF FK FC : Nat)
    (hci : CinitSpec G.Tab)
    (hTab : GcTable.TableBuildHyp (skSeedOf sk) TS TC) (hHt : HtSpecHyp G sk msg HS HC HCF) (hFin : FinalGen FK FC)
    (F : Nat) (hF : SIGN_STEPS TS HS FK + 1 ≤ F) :
    ExecSim (SignRel (SIGN_CYCLES TC HC HCF FC))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealRes sk msg) := by
  have hS := start_spec hci sk msg
  have hL : SimRun signImage (initialState submission .sign (sk, msg)) (signIdealRes sk msg)
      (START_STEPS + (TSETUP_STEPS TS + (14 + LB HS M_FTS 0)))
      (fun t res c => LoopGood G sk msg t res ∧ c.steps ≤ START_STEPS + (TSETUP_STEPS TS + (14 + LB HS M_FTS 0)) ∧
        c.cycles ≤ START_CYCLES + (TSETUP_CYCLES TC + (14 + LBC HC HCF M_FTS 0))) := by
    unfold signIdealRes
    refine (SimRun.bind hS (m₂ := TSETUP_STEPS TS + (14 + LB HS M_FTS 0))
      (P₂ := fun _ _ _ (t : MachineState) (res : Option SignRes) (c : ExecCost) =>
        LoopGood G sk msg t res ∧ c.steps ≤ TSETUP_STEPS TS + (14 + LB HS M_FTS 0) ∧
          c.cycles ≤ TSETUP_CYCLES TC + (14 + LBC HC HCF M_FTS 0))
      (fun t ans c hP _ => ?_)).conseq le_rfl ?_
    · obtain ⟨hpc, hstat, hmemo, hcnt, hr, _, _, _, _⟩ := hP
      refine (SimRun.bind (tsetup_spec G.divmod (skSeedOf sk) TS TC hTab t hpc hstat.sp hstat.seed hstat.ht.ttParams)
        (m₂ := 14 + LB HS M_FTS 0)
        (P₂ := fun _ _ _ (u : MachineState) (res : Option SignRes) (c : ExecCost) =>
          LoopGood G sk msg u res ∧ c.steps ≤ 14 + LB HS M_FTS 0 ∧ c.cycles ≤ 14 + LBC HC HCF M_FTS 0)
        (fun t2 tbl c2 hP2 _ => ?_)).conseq le_rfl ?_
      · obtain ⟨hpc2, htbl2, htg2, hx2, hx8, hx9, hx21, hmem2, _, _⟩ := hP2
        have hstat2 : SignStatic G sk msg t2 := hstat.of_memEqOutsideT hx2 hmem2 tsetup_static_free
        have hmemo2 : MemoAt t2 MemoPR.empty := MemoAt.of_memEqOutside hmem2 tsetup_memo_free hmemo
        have hcnt2 : t2.getMem 0x1E038#64 = 0#64 := by rw [hmem2 _ tsetup_rejcnt_free]; exact hcnt
        have hr2 : RRegs t2 (rAt (rOfAns ans) 0) := by
          obtain ⟨lo, hi, h1, h2, h3, h8, h9⟩ := hr
          exact ⟨lo, hi, h1, h2, h3, hx8.trans h8, hx9.trans h9⟩
        obtain ⟨u, hst, hpcu, hstatu, hmemou, hcntu, hru, hx19u, hx18u, hx20u, hx21u, hbufu, htblu, htgu⟩ :=
          start2_spec sk msg _ tbl t2 hpc2 hstat2 hmemo2 hcnt2 hr2 hx21 htbl2 htg2
        refine (SimRun.steps_then hst (loop_core sk msg (rOfAns ans) tbl HS HC HCF hHt M_FTS 0 MemoPR.empty 0 u
          (by simp) (Nat.zero_le _) (by
            unfold Next; rw [if_pos (by decide)]
            exact ⟨⟨hpcu, hstatu, hmemou, hru, hx19u, hx18u, hx20u, hx21u, hbufu, htblu, htgu⟩, hcntu⟩))).conseq
          le_rfl ?_
        rintro v res c ⟨c', ⟨hg, hs', hc'⟩, _, rfl⟩ _
        exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
      · rintro v res c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, _, _, _, _, hcs1, hcc1⟩, _, ⟨hg, hs2, hc2⟩, _, rfl⟩ _
        exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, _, hcs, hcc, _, _⟩, _, ⟨hg, hs2, hc2⟩, _, rfl⟩ _
      exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  have hT := SimRun.then_steps_var (M := FK + 2)
    (Q := fun (u : MachineState) (res : Option SignRes) (c : ExecCost) =>
      fetch signImage u = some (.base .ECALL) ∧ u.getReg .x5 = 1#64 ∧
      (res = none → u.getReg .x10 = 1#64) ∧
      (∀ x, res = some x → u.getReg .x10 = 0#64 ∧
        (EncodableFull (mkOfRes x) →
          readBuffer u 80 PUB_BYTES = PublicWire.compact (encodeSig (topStripSig (mkOfRes x))))) ∧
      c.cycles ≤ START_CYCLES + (TSETUP_CYCLES TC + (14 + LBC HC HCF M_FTS 0)) + (FC + 2)) hL ?_
  · refine SimRun.halt hT (by unfold SIGN_STEPS at hF; exact hF) ?_
    rintro t res c ⟨hf, hx5, hnone, hsome, hcy⟩ _
    refine ⟨hf, hx5, rfl, by show c.cycles + 1 ≤ SIGN_CYCLES TC HC HCF FC; unfold SIGN_CYCLES; omega, ?_, ?_⟩
    · intro h0; rw [hnone h0]; simp
    · intro x hx; obtain ⟨h10, henc⟩ := hsome x hx; exact ⟨by rw [h10]; simp, henc⟩
  · rintro t res c ⟨hg, hcs, hcc⟩ _
    cases res with
    | none =>
      obtain ⟨u, hst, hf, h5, h10⟩ := signFail_spec t hg
      refine ⟨2, 2, u, by omega, hst, ⟨hf, h5, fun _ => h10, fun x hx => (by cases hx), ?_⟩⟩
      simp only [ExecCost.add]; omega
    | some x =>
      obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
      obtain ⟨hpc, hstat, hR, hfl, hfts, hout⟩ := hg
      have hctr : ∀ l : Fin D_LAYERS, t.getMem (BitVec.ofNat 64 (0x1358 + 8 * l.val)) =
          BitVec.ofNat 64 (ctrs.getD l.val 0 % htWireRadix l.val) := by
        intro l
        have h := (hout.ctr l.val l.isLt).1
        have ha : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l.val)) = BitVec.ofNat 64 (0x1358 + 8 * l.val) := by
          have := l.isLt; unfold D_LAYERS at this
          rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 by omega) with h | h | h | h <;>
            rw [h] <;> decide
        rw [← ha]; exact h
      obtain ⟨u, kf, cf, hst, hkf, hcf, hf, h5, h10, hbuf⟩ := hFin t ctrs r fts s1s oths auths hpc hstat.ht
        hstat.sp hctr hR hfts hout.s1 hout.oth hout.auth
      refine ⟨kf, cf, u, by omega, hst, ⟨hf, h5, fun h => (by cases h), fun x' hx' => ?_, ?_⟩⟩
      · cases hx'
        exact ⟨h10, hbuf⟩
      · simp only [ExecCost.add]; omega

theorem eval_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal (sk, msg)) = outOf (evalWithAnswerFn h (signIdealRes sk msg)) := by
  rw [signIdeal_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem qBlocks_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    qBlocks h (signIdeal (sk, msg)) = qBlocks h (signIdealRes sk msg) := by
  rw [signIdeal_eq, qBlocks_bind, qBlocks_pure, Nat.add_zero]

theorem hashCalls_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    hashCalls h (signIdeal (sk, msg)) = hashCalls h (signIdealRes sk msg) := by
  rw [signIdeal_eq, hashCalls_bind, hashCalls_pure, Nat.add_zero]

/-- **Fuel-parametric sign refinement, per oracle.** For every hash `h` and every machine fuel
    `F ≥ SIGN_STEPS TS HS FK + 1` (table-build, hypertree, pack and encodability facts assumed): the run's
    compressions and hash calls equal `signIdeal`'s exactly, its cycles are `≤ SIGN_CYCLES`, it fails iff
    `signIdeal` returns `none`, and on `some out` it succeeds with `PublicWire.compact out` in the signature buffer. -/
theorem sign_eval_fuel (sk : SecretKey) (msg : Message) (TS TC HS HC HCF FK FC : Nat) (hci : CinitSpec G.Tab)
    (hTab : GcTable.TableBuildHyp (skSeedOf sk) TS TC) (hHt : HtSpecHyp G sk msg HS HC HCF) (hFin : FinalGen FK FC)
    (hEnc : EncHyp) (F : Nat) (hF : SIGN_STEPS TS HS FK + 1 ≤ F) (h : Hash) :
    (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).compressions =
        qBlocks h (signIdeal (sk, msg)) ∧
      hashCalls h (Riscv.execute signImage F (initialState submission .sign (sk, msg))) =
        hashCalls h (signIdeal (sk, msg)) ∧
      (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).cycles ≤
        SIGN_CYCLES TC HC HCF FC ∧
      (evalWithAnswerFn h (signIdeal (sk, msg)) = none →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .failure) ∧
      (∀ out, evalWithAnswerFn h (signIdeal (sk, msg)) = some out →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .success ∧
        readBuffer (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).state
          80 PUB_BYTES = PublicWire.compact out) := by
  have hsim := sign_execSim_fuel sk msg TS TC HS HC HCF FK FC hci hTab hHt hFin F hF
  obtain ⟨hcomp, hcyc, hnone, hsome⟩ := hsim.eval h
  refine ⟨by rw [hcomp, qBlocks_signIdeal], by rw [hsim.hashCalls_eq h, hashCalls_signIdeal], hcyc, ?_, ?_⟩
  · intro h0
    rw [eval_signIdeal] at h0
    apply hnone
    cases hr : evalWithAnswerFn h (signIdealRes sk msg) with
    | none => rfl
    | some x => rw [hr] at h0; cases h0
  · intro out hout
    rw [eval_signIdeal] at hout
    cases hr : evalWithAnswerFn h (signIdealRes sk msg) with
    | none => rw [hr] at hout; cases hout
    | some x =>
      rw [hr] at hout
      cases hout
      obtain ⟨hexit, hbuf⟩ := hsome x hr
      exact ⟨hexit, hbuf (hEnc h sk msg x hr)⟩

/-! ### SIGN-CAP: the budget fits `CYCLE_LIMIT = 2^36` -/

theorem sign_steps_mono {TS HS FK TS' HS' FK' : Nat} (h1 : TS ≤ TS') (h2 : HS ≤ HS') (h3 : FK ≤ FK') :
    SIGN_STEPS TS HS FK ≤ SIGN_STEPS TS' HS' FK' := by
  have he : EXS HS ≤ EXS HS' := by unfold EXS; omega
  have hl : LB HS M_FTS 0 ≤ LB HS' M_FTS 0 := by
    unfold LB; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
  unfold SIGN_STEPS TSETUP_STEPS; omega

theorem sign_cycles_mono {TC HC HCF FC TC' HC' HCF' FC' : Nat} (h1 : TC ≤ TC') (h2 : HC ≤ HC') (h3 : HCF ≤ HCF')
    (h4 : FC ≤ FC') : SIGN_CYCLES TC HC HCF FC ≤ SIGN_CYCLES TC' HC' HCF' FC' := by
  have he : EXC HC ≤ EXC HC' := by unfold EXC; omega
  have hf : EXCF HCF ≤ EXCF HCF' := by unfold EXCF; omega
  have hm : max (EXC HC) (EXCF HCF) ≤ max (EXC HC') (EXCF HCF') := max_le_max he hf
  have hl : LBC HC HCF M_FTS 0 ≤ LBC HC' HCF' M_FTS 0 := by
    unfold LBC
    have := Nat.mul_le_mul_right (REJ_CAP - 0) hf
    omega
  unfold SIGN_CYCLES TSETUP_CYCLES; omega

/-- Reference budget: table build `≤ 23,200,000` steps / `132,000,000` cycles, hypertree `≤ 3,890,000,000` steps and
    cycles (success and failure), pack + halt `≤ 200,000`. -/
theorem sign_steps_fit_ref : SIGN_STEPS 23200000 3890000000 200000 + 1 ≤ CYCLE_LIMIT := by decide

theorem sign_cycles_fit_ref : SIGN_CYCLES 132000000 3890000000 3890000000 200000 < CYCLE_LIMIT := by decide

theorem sign_steps_lt_of {TS HS FK : Nat} (h1 : TS ≤ 23200000) (h2 : HS ≤ 3890000000) (h3 : FK ≤ 200000) :
    SIGN_STEPS TS HS FK + 1 ≤ CYCLE_LIMIT :=
  le_trans (Nat.add_le_add_right (sign_steps_mono h1 h2 h3) 1) sign_steps_fit_ref

theorem sign_cycles_lt_of {TC HC HCF FC : Nat} (h1 : TC ≤ 132000000) (h2 : HC ≤ 3890000000) (h3 : HCF ≤ 3890000000)
    (h4 : FC ≤ 200000) : SIGN_CYCLES TC HC HCF FC < CYCLE_LIMIT :=
  lt_of_le_of_lt (sign_cycles_mono h1 h2 h3 h4) sign_cycles_fit_ref

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
