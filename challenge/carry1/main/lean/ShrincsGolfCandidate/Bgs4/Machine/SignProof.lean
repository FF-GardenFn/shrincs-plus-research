import ShrincsGolfCandidate.Bgs4.Machine.SignProofG
import ShrincsGolfCandidate.Bgs4.Machine.GcTableProof
import ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
import ShrincsGolfCandidate.Bgs4.Machine.GcHtIface

/-!
# Gate-carry signer (`S = 2,881 B`): the four `Certificate` sign theorems (`SignProof.lean`)

`SignProofG` is the parametric lockstep simulation of `signIdealRes` (PRF_msg, the top table `topTableM`, the
memoized trial loop with the `gx` gate test, the hypertree with the layer-`3` table reads, pack). This file derives the
four `Certificate` sign theorems against the transmitted-format program `PublicScheme.publicProgram .sign` from

* `SignSpecs TS TC HS HC HCF FK FC`: the table-build spec (`GcTable.TableBuildHyp`), the hypertree spec
  (`SignTrial.HtSpecHyp`, on `signHtLoopEG`), the pack spec (`FinalGen`), honest encodability (`EncHyp`) and the
  budget `SIGN_STEPS + 1 ≤ CYCLE_LIMIT`, `SIGN_CYCLES < CYCLE_LIMIT`;
* the table-build spec is discharged here by `GcTableProof.tableBuild_spec` (`TTAB_STEPS` / `TTAB_CYCLES`), and the
  budget by `sign_steps_lt_of` / `sign_cycles_lt_of` from the reference bounds (`SignSpecs.ofBounds`).

Exact cycle model (box `#eval` of the real constants): base `SIGN_CYCLES` `67,792,342,725`; gate carry
(`TRIAL_STEPS 99`, `TTAB_CYCLES 131,570,000`, layer-`3` tree replaced by one `leafSkipM` leaf, so
`max (EXC HC) (EXCF HCF)` drops by `160.6 M`): `SIGN_CYCLES = 68,367,254,706 < 2^36 = 68,719,476,736` (`sign_cycles_eq`).

Carry1 (`S = 2,874 B`): patched copy of the accepted 2,881-byte leader's file (the organizer's repository, Apache
License 2.0). `SignSpecs` also carries the decoder group (`G : GrpSpecs`, worker M1's `UnrankWots`) and `cinit`'s
contract (`CinitSpec G.Tab`, M1's `TablesAndCtrs`); the pack phase (`finalGen`) and honest encodability (`encHyp`)
come from worker M2's `SignFinal` / `SignPackGen`. With the layer search's new per-counter cost (`SignHt.SEARCH_CYCLES`) the budget is
`SIGN_CYCLES ≤ 35,234,330,000 < 2^36` for any pack cost `FC ≤ 200,000` (`sign_cycles_le`). The decoder group and
`cinit` are discharged here from M1's specs (`SignTargets.grpSpecs`, `SignStart.cinitSpec`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignTargets

variable {G : GrpSpecs}

/-! ### The specs the sign refinement consumes -/

/-- Everything `sign_eval_fuel` needs at fuel `CYCLE_LIMIT`, for all inputs. -/
structure SignSpecs (G : GrpSpecs) (TS TC HS HC HCF FK FC : Nat) : Prop where
  cinit : CinitSpec G.Tab
  tab : ∀ skSeed, GcTable.TableBuildHyp skSeed TS TC
  ht : ∀ sk msg, HtSpecHyp G sk msg HS HC HCF
  fin : FinalGen FK FC
  enc : EncHyp
  steps : SIGN_STEPS TS HS FK + 1 ≤ CYCLE_LIMIT
  cycles : SIGN_CYCLES TC HC HCF FC < CYCLE_LIMIT

/-- The table build is `GcTableProof.tableBuild_spec`. -/
theorem tab_spec : ∀ skSeed, GcTable.TableBuildHyp skSeed GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES :=
  GcTableProof.tableBuild_spec

theorem ttab_steps_le : GcTableProof.TTAB_STEPS ≤ 23200000 := by decide
theorem ttab_cycles_le : GcTableProof.TTAB_CYCLES ≤ 132000000 := by decide

/-- `SignSpecs` with the table build discharged and the budget from the reference bounds of `SignProofG`. -/
theorem SignSpecs.ofBounds {HS HC HCF FK FC : Nat} (hci : CinitSpec G.Tab)
    (hHt : ∀ sk msg, HtSpecHyp G sk msg HS HC HCF)
    (hFin : FinalGen FK FC) (hEnc : EncHyp) (hHS : HS ≤ 3890000000) (hHC : HC ≤ 3890000000)
    (hHCF : HCF ≤ 3890000000) (hFK : FK ≤ 200000) (hFC : FC ≤ 200000) :
    SignSpecs G GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES HS HC HCF FK FC where
  cinit := hci
  tab := tab_spec
  ht := hHt
  fin := hFin
  enc := hEnc
  steps := sign_steps_lt_of ttab_steps_le hHS hFK
  cycles := sign_cycles_lt_of ttab_cycles_le hHC hHCF hFC

/-- `SignSpecs` with everything but the pack phase and honest encodability discharged: the table build
    (`GcTableProof.tableBuild_spec`), the hypertree (`GcHtIface.htSpecHyp`), the budget; `cinit`, the decoder group,
    `FinalGen` and `EncHyp` as given. -/
theorem signSpecs_of {FK FC : Nat} (hci : CinitSpec G.Tab) (hFin : FinalGen FK FC) (hEnc : EncHyp)
    (hFK : FK ≤ 200000) (hFC : FC ≤ 200000) :
    SignSpecs G GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES SignHt.HT_STEPS_G SignHt.HT_CYCLES_G
      SignHt.HT_FAIL_CYCLES_G FK FC :=
  SignSpecs.ofBounds hci (GcHtIface.htSpecHyp G) hFin hEnc GcHtIface.ht_steps_le GcHtIface.ht_cycles_le
    GcHtIface.ht_fail_cycles_le hFK hFC

/-! ### The pack phase and honest encodability (worker M2's `SignFinal` / `SignPackGen`) -/

/-- **`FinalGen` holds** with the final-phase maxima: `SignPackGen.final_halts` gives the halting run on any `NARR`
    contents (in `finalSteps x ≤ FINAL_STEPS` steps), and by determinism it is `SignFinal.final_spec`'s run whenever the
    full view is `EncodableFull`. -/
theorem finalGen : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES := by
  intro s ctrs r fts s1s oths auths hpc ht hsp hctr hR hfts hs1 hoth hauth
  have hnarr := SignFinal.narrSigAt_mkParsedSig (ctrs := ctrs) hR hfts hs1 hoth hauth
  have hctr' : ∀ l : Fin D_LAYERS, s.getMem (SigCodec.ctrW l.val) =
      BitVec.ofNat 64 ((mkParsedSig r fts s1s oths auths ctrs).ctrsHt l) := fun l => hctr l
  have hc : SignPackGen.CtrsOK (mkParsedSig r fts s1s oths auths ctrs) := fun l =>
    lt_of_lt_of_le (Nat.mod_lt _ (htWireRadix_pos l.val)) (htWireRadix_le l.val)
  have hrad : SigCodec.CtrRadixAt s := fun l hl => by
    have h := ht l hl
    simp only at h
    exact h.2.2.2.2.1
  obtain ⟨t, hst, hf, h5, h10⟩ := SignPackGen.final_halts s hpc _ hc hnarr hctr' hrad hsp
  refine ⟨t, _, _, hst, SignFinal.finalSteps_le _, SignFinal.finalCycles_le _, hf, h5, h10, fun henc => ?_⟩
  obtain ⟨t', hst', _, _, _, hbuf⟩ := SignFinal.final_spec s hpc _ henc hnarr hctr' hrad hsp
  rw [SignPackGen.Steps.det hst hst']; exact hbuf

/-- **`EncHyp` holds**: every honest output's full view is `EncodableFull` (the table is canonical,
    `topTable_canon`). -/
theorem encHyp : EncHyp := by
  intro h sk msg x hx
  unfold signIdealRes at hx
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hx
  obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
  exact SignFinal.encodable_of_signTryLoopMemo h (skSeedOf sk) _ (topTable_canon h (skSeedOf sk)) _ msg _ _ _ _ hx

theorem final_steps_le : SignFinal.FINAL_STEPS ≤ 200000 := by decide
theorem final_cycles_le : SignFinal.FINAL_CYCLES ≤ 200000 := by decide

/-! ### `Submission.run` field lemmas (abstract `sub`, so no defeq check unfolds the RISC-V execution) -/

private theorem calls_eq_hashCalls' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    Security.FiniteTable.calls h p = hashCalls h p := rfl

private theorem qBlocks_eq_compBlocks' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p = compBlocks h p := rfl

private theorem run_sign_compressions (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_sign_cycles (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_sign_output (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).output =
      if (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).exit =
          .success then
        some (readOutput sub.sizes sub.layout .sign
          (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).state)
      else none := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem calls_run_sign (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    Security.FiniteTable.calls h (sub.run .sign input) =
      hashCalls h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  exact calls_eq_hashCalls' h _

/-! ### The four `Certificate` sign theorems, given `SignSpecs` -/

section
variable {TS TC HS HC HCF FK FC : Nat}

theorem sign_output_of (hs : SignSpecs G TS TC HS HC HCF FK FC) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, _, hnone, hsome⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC hs.cinit (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
  have hpub : evalWithAnswerFn h (PublicScheme.publicProgram .sign (sk, msg)) =
      Option.map PublicWire.compact (evalWithAnswerFn h (signIdeal (sk, msg))) :=
    PublicScheme.eval_public_sign h (sk, msg)
  rw [run_sign_output h submission (sk, msg), show submission.image .sign = signImage from rfl]
  cases hI : evalWithAnswerFn h (signIdeal (sk, msg)) with
  | none =>
    rw [hnone hI, if_neg (by decide)]
    exact (hpub.trans (congrArg (Option.map PublicWire.compact) hI)).symm
  | some out =>
    obtain ⟨hex, hbuf⟩ := hsome out hI
    rw [hex, if_pos rfl]
    exact (congrArg some hbuf).trans (hpub.trans (congrArg (Option.map PublicWire.compact) hI)).symm

theorem sign_compressions_of (hs : SignSpecs G TS TC HS HC HCF FK FC) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨hcomp, _, _, _, _⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC hs.cinit (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
  rw [run_sign_compressions h submission (sk, msg), show submission.image .sign = signImage from rfl, hcomp,
    PublicScheme.compBlocks_public_sign]
  exact qBlocks_eq_compBlocks' h _

theorem sign_calls_of (hs : SignSpecs G TS TC HS HC HCF FK FC) (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, hcalls, _, _, _⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC hs.cinit (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
  have e : Security.FiniteTable.calls h (PublicScheme.publicProgram .sign (sk, msg)) =
      Security.FiniteTable.calls h (signIdeal (sk, msg)) :=
    Security.FiniteTable.calls_map h (Option.map PublicWire.compact) (signIdeal (sk, msg))
  rw [e, calls_eq_hashCalls', calls_run_sign h submission (sk, msg),
    show submission.image .sign = signImage from rfl, hcalls]

theorem sign_termination_of (hs : SignSpecs G TS TC HS HC HCF FK FC) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, hcyc, _, _⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC hs.cinit (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
  rw [run_sign_cycles h submission (sk, msg), show submission.image .sign = signImage from rfl]
  exact lt_of_le_of_lt hcyc hs.cycles

end

/-! ### The concrete specs and the four `Certificate` sign theorems

At the concrete table-build, hypertree and pack constants; the decoder group `grpSpecs` and `cinitSpec` (worker M1),
`finalGen` and `encHyp` (worker M2). -/

section
variable {FK FC : Nat}

theorem sign_steps_lt (hFK : FK ≤ 200000) :
    SIGN_STEPS GcTableProof.TTAB_STEPS SignHt.HT_STEPS_G FK + 1 ≤ CYCLE_LIMIT :=
  sign_steps_lt_of ttab_steps_le GcHtIface.ht_steps_le hFK

theorem sign_cycles_lt (hFC : FC ≤ 200000) :
    SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G FC < CYCLE_LIMIT :=
  sign_cycles_lt_of ttab_cycles_le GcHtIface.ht_cycles_le GcHtIface.ht_fail_cycles_le hFC

/-- The sign cycle budget: `≤ 35,234,330,000 < 2^36 = 68,719,476,736` for any pack cost `FC ≤ 200,000`. -/
theorem sign_cycles_le (hFC : FC ≤ 200000) :
    SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G FC ≤ 35234330000 := by
  have h1 := sign_cycles_mono (TC := GcTableProof.TTAB_CYCLES) (HC := SignHt.HT_CYCLES_G)
    (HCF := SignHt.HT_FAIL_CYCLES_G) le_rfl le_rfl le_rfl hFC
  have h2 : SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G 200000 ≤ 35234330000 := by
    decide
  omega

end

/-- All sign specs at the concrete constants: the decoder group and `cinit` (M1), the table build, the hypertree,
    the pack phase and encodability (M2), the budget. -/
theorem signSpecs : SignSpecs grpSpecs GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES SignHt.HT_STEPS_G
    SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES :=
  signSpecs_of cinitSpec finalGen encHyp final_steps_le final_cycles_le

/-- The exact budget at the concrete constants: `SIGN_CYCLES ≤ 35,234,330,000 < 2^36`. -/
theorem sign_cycles_le' :
    SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G SignFinal.FINAL_CYCLES ≤
      35234330000 :=
  sign_cycles_le final_cycles_le

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) :=
  sign_output_of signSpecs h input

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) :=
  sign_compressions_of signSpecs h input

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) :=
  sign_calls_of signSpecs h input

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of signSpecs h input

end ShrincsGolfCandidate.Bgs4.Machine.SignProof

#print axioms ShrincsGolfCandidate.Bgs4.Machine.SignProof.sign_cycles_le'
#print axioms ShrincsGolfCandidate.Bgs4.Machine.SignProof.sign_termination
#print axioms ShrincsGolfCandidate.Bgs4.Machine.SignProof.sign_calls
#print axioms ShrincsGolfCandidate.Bgs4.Machine.SignProof.sign_compressions
#print axioms ShrincsGolfCandidate.Bgs4.Machine.SignProof.sign_output
