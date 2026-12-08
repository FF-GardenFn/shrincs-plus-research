import ShrincsGolfCandidate.M167_2832.SchemePadFacts
import ShrincsGolfCandidate.M167_2832.Machine.SgTrialLoop
import ShrincsGolfCandidate.M167_2832.Machine.SVTopSearch
import ShrincsGolfCandidate.M167_2832.Machine.SVCompact

/-!
The signer at 0x1000. Run the ordinary heap builder first, test the top residue, then sample the
salt only on success. A retry consumes an admitted attempt; a pad failure goes directly to HALT.
The final success path stages the top quotient and writes 2,822 compact bytes.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SignProof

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
open ShrincsGolfCandidate.M167_2832.Machine.SVTopSearch
open ShrincsGolfCandidate.M167_2832.Machine.SVCompact

open ShrincsGolfCandidate.M167_2832.Machine.SVSignCode

set_option Elab.async false
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

open Entry

attribute [local irreducible] initialState Riscv.dataBase
  signImage RodataAt Dp0TableAt CumATableAt

/-! ### Signing simulation and its observations -/

private theorem execSim_map_right {α β : Type} (f : α → β)
    {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec α}
    (h : ExecSim (fun e a blks calls => R e (f a) blks calls) exec ideal) :
    ExecSim R exec (f <$> ideal) := by
  have aux : ∀ (R' : Execution → α → Nat → Nat → Prop) (ex : OracleComp HashSpec Execution) (id : OracleComp HashSpec α),
      ExecSim R' ex id → ∀ (R0 : Execution → β → Nat → Nat → Prop),
        (∀ e a blks calls, R' e a blks calls → R0 e (f a) blks calls) →
        ExecSim R0 ex (f <$> id) := by
    intro R' ex id hsim
    induction hsim with
    | pure hr => intro R0 himp; simpa using ExecSim.pure (himp _ _ _ _ hr)
    | query_bind _ ih =>
      intro R0 himp
      rw [map_bind]
      exact ExecSim.query_bind fun a => ih a _ fun e x blks calls h' => himp e x _ _ h'
  exact aux _ _ _ h R (fun _ _ _ _ h' => h')

/-- Structural bridges to the version of Scheme and the compact codec described in SPEC §8. -/
structure SignLaws : Prop where
  top : TopEquations
  build : TopBuildEquation
  layers : LayerEquations
  bits : CompactBits

def SIGN_MAX_CYCLES : Nat := 51663890233

-- An irreducible_def has a propositional equation even for the kernel.
-- The simulation only uses the fuel's positivity and equation; a failed
-- conversion cannot start the recursion on its 67,108,864 constructors.
irreducible_def signingFuel : Nat := M_FTS

private theorem signingFuel_count : signingFuel = 2 ^ 26 := signingFuel_def

private def SG_REST_STEPS (fuel : Nat) : Nat := 130025 + SG_LOOP_MAX_STEPS fuel 0 + 48500
private def SG_REST_CYCLES (fuel : Nat) : Nat := 130160 + SG_LOOP_MAX_CYCLES fuel 0 + 58500

-- Composition uses the specifications of these programs. In particular neither
-- side of a bind comparison should reduce through the production search fuel.
attribute [local irreducible] buildL3HeapOrdM buildL3HeapM searchPadM padNonzeroM
  L3Heap.freeze signIdeal Riscv.execute readBuffer wideForPack Encodable encodeCompactSig SimRun

private theorem read_sign (sizes : Sizes) (t : MachineState) :
    readOutput sizes m167Layout .sign t = readBuffer t 80 sizes.signature := rfl

attribute [local irreducible] readOutput

-- The loop ledger adds 20 * 1740000000 to a multiple of the fuel. Keep
-- that addition closed when computing it: transport the finished bound
-- to the opaque fuel without unfolding the ledger at signingFuel.
private theorem budget_at_signingFuel (P : Nat → Prop) (h : P (2 ^ 26)) : P signingFuel :=
  (congrArg P signingFuel_count).mpr h

private theorem total_cycles :
    3 + BL3_MAX_CYCLES + ((373 * 32767 + 56) + (1 + SG_REST_CYCLES signingFuel)) + 1 ≤ SIGN_MAX_CYCLES := by
  apply budget_at_signingFuel (fun fuel =>
    3 + BL3_MAX_CYCLES + ((373 * 32767 + 56) + (1 + SG_REST_CYCLES fuel)) + 1 ≤ SIGN_MAX_CYCLES)
  norm_num only [SG_REST_CYCLES, SG_LOOP_MAX_CYCLES, BL3_MAX_CYCLES, BL3_LEAF_CYCLES,
    oracle_cycles, SIGN_MAX_CYCLES]

private theorem sign_below_limit : SIGN_MAX_CYCLES < CYCLE_LIMIT := by
  unfold SIGN_MAX_CYCLES CYCLE_LIMIT
  omega

-- Both loop budgets charge the same retry allowance. Monotonicity adds it
-- to each side without reducing an addition by 20 * 1740000000 at open fuel.
private theorem rest_steps_le_cycles (fuel : Nat) : SG_REST_STEPS fuel ≤ SG_REST_CYCLES fuel := by
  have setup : (130025 : Nat) ≤ 130160 := by omega
  have finish : (48500 : Nat) ≤ 58500 := by omega
  have draws : fuel * 110 ≤ fuel * 250 := Nat.mul_le_mul_left fuel (by omega : 110 ≤ 250)
  have loop : SG_LOOP_MAX_STEPS fuel 0 ≤ SG_LOOP_MAX_CYCLES fuel 0 := by
    unfold SG_LOOP_MAX_STEPS SG_LOOP_MAX_CYCLES
    exact Nat.add_le_add_right draws _
  unfold SG_REST_STEPS SG_REST_CYCLES
  exact Nat.add_le_add (Nat.add_le_add setup loop) finish

private theorem total_steps_le_cycles_of_rest {steps cycles : Nat} (rest : steps ≤ cycles) :
    3 + BL3_MAX_STEPS + (SEARCH_MAX_STEPS + (1 + steps)) + 1 ≤
      3 + BL3_MAX_CYCLES + ((373 * 32767 + 56) + (1 + cycles)) + 1 := by
  have heap : BL3_MAX_STEPS ≤ BL3_MAX_CYCLES := by
    unfold BL3_MAX_STEPS BL3_MAX_CYCLES BL3_LEAF_STEPS BL3_LEAF_CYCLES
    rw [oracle_cycles]
    omega
  have search : SEARCH_MAX_STEPS ≤ 373 * 32767 + 56 := by
    unfold SEARCH_MAX_STEPS
    omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left heap 3)
    (Nat.add_le_add search (Nat.add_le_add_left rest 1))) 1

private theorem total_steps :
    3 + BL3_MAX_STEPS + (SEARCH_MAX_STEPS + (1 + SG_REST_STEPS signingFuel)) + 1 ≤ CYCLE_LIMIT :=
  Nat.le_trans (total_steps_le_cycles_of_rest (rest_steps_le_cycles signingFuel))
    (Nat.le_trans total_cycles (Nat.le_of_lt sign_below_limit))

private theorem signing_fuel_pos : 0 < signingFuel :=
  signingFuel_def.symm ▸ (Nat.pow_pos (by decide : 0 < 2) : 0 < M_FTS)

attribute [local irreducible] SG_LOOP_MAX_STEPS SG_LOOP_MAX_CYCLES

private theorem rest_steps {fuel setup tail : Nat} (hs : setup ≤ 130000)
    (ht : tail ≤ 24 + SG_LOOP_MAX_STEPS fuel 0 + 48500) : setup + 1 + tail ≤ SG_REST_STEPS fuel := by
  unfold SG_REST_STEPS
  omega

private theorem rest_cycles {fuel setup tail : Nat} (hs : setup ≤ 130000)
    (ht : tail ≤ 24 + SG_LOOP_MAX_CYCLES fuel 0 + 58500) : setup + 130 + tail ≤ SG_REST_CYCLES fuel := by
  unfold SG_REST_CYCLES
  omega

private def afterPick {α β : Type} (next : α → OracleComp HashSpec (Option β)) :
    PadResult α → OracleComp HashSpec (Option β)
  | .exhausted => pure none
  | .found w => next w

private abbrev HeapPair := L3Heap × Option (BitVec 256)

private def stages (build : OracleComp HashSpec HeapPair)
    (search : L3Heap → OracleComp HashSpec (PadResult (PadSpine 3)))
    (next : L3Heap → OracleComp HashSpec (Option ParsedSig)) : OracleComp HashSpec (Option ParsedSig) :=
  build >>= fun res => search res.1 >>= afterPick (fun w => next (res.1.freeze w))

private theorem signing_pair (hp : L3Heap) :
    (selectedRoot hp false >>= fun raw => pure (.found (hp, raw) : PadResult (L3Heap × Unit))) =
      pure (.found (hp, ())) := by
  change ((Pure.pure () : OracleComp HashSpec Unit) >>= fun raw : Unit =>
    pure (.found (hp, raw) : PadResult (L3Heap × Unit))) = _
  rw [pure_bind]

-- Associativity and the two pure returns are proved with variables for all
-- three programs. No bind law is applied to the actual heap builder or loop.
private theorem factor_stages (build : OracleComp HashSpec HeapPair)
    (search : L3Heap → OracleComp HashSpec (PadResult (PadSpine 3)))
    (next : L3Heap → OracleComp HashSpec (Option ParsedSig)) :
    afterSigningBuild (do
      let res ← build
      match ← search res.1 with
      | .exhausted => pure (.exhausted : PadResult (L3Heap × Unit))
      | .found w =>
        let hp := res.1.freeze w
        let raw ← selectedRoot hp false
        pure (.found (hp, raw))) next = stages build search next := by
  unfold afterSigningBuild stages
  rw [bind_assoc]
  apply congrArg (Bind.bind build)
  funext res
  rw [bind_assoc]
  apply congrArg (Bind.bind (search res.1))
  funext r
  cases r with
  | exhausted => simp only [afterPick, pure_bind]
  | found w =>
    let hp := res.1.freeze w
    have finish : afterSigningBuild (pure (.found (hp, ()))) next = next hp := by
      unfold afterSigningBuild
      rw [pure_bind]
    exact (congrArg (fun p => afterSigningBuild p next) (signing_pair hp)).trans finish

private theorem parsed_stages (binding : TopBuildEquation) (sk : SecretKey) (msg : Message) :
    signIdealParsed sk msg = stages (buildL3HeapOrdM (skSeedOf sk) false)
      (fun hp => searchPadM 3 0 (topInputs hp)) (parsedSalted sk msg M_FTS) := by
  unfold signIdealParsed
  exact (congrArg (fun p => afterSigningBuild p (parsedSalted sk msg M_FTS))
    (buildL3HeapM_eq_ord_of_binding binding (skSeedOf sk) false)).trans
    (factor_stages (buildL3HeapOrdM (skSeedOf sk) false) (fun hp => searchPadM 3 0 (topInputs hp))
      (parsedSalted sk msg M_FTS))

private theorem stages_eq_do (build : OracleComp HashSpec HeapPair)
    (search : L3Heap → OracleComp HashSpec (PadResult (PadSpine 3)))
    (sk : SecretKey) (msg : Message) (fuel : Nat) :
    stages build search (parsedSalted sk msg fuel) = (do
      let res ← build
      match ← search res.1 with
      | .exhausted => pure none
      | .found w =>
        let raw ← hQuery (wirePrfMsg (skPrfOf sk) msg)
        signTryLoopParsed (skSeedOf sk) msg (res.1.freeze w) (rOfAns raw) fuel 0 0 [] []) := by
  unfold stages
  apply congrArg (Bind.bind build)
  funext res
  apply congrArg (Bind.bind (search res.1))
  funext r
  cases r <;> simp only [afterPick, parsedSalted]

/-- The parsed signer as the machine runs it: ordinary build, stopped search, then (only on
    success) the accepted salt query and trial loop on the frozen heap. -/
theorem signIdealParsed_eq (binding : TopBuildEquation) (sk : SecretKey) (msg : Message) : signIdealParsed sk msg = (do
    let res ← buildL3HeapOrdM (skSeedOf sk) false
    let r ← searchPadM 3 0 (topInputs res.1)
    match r with
    | .exhausted => pure none
    | .found w =>
        let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
        signTryLoopParsed (skSeedOf sk) msg (res.1.freeze w) (rOfAns prfR) M_FTS 0 0 [] []) :=
  (parsed_stages binding sk msg).trans (stages_eq_do (buildL3HeapOrdM (skSeedOf sk) false)
    (fun hp => searchPadM 3 0 (topInputs hp)) sk msg M_FTS)

noncomputable irreducible_def signHeapProgram (seed : BitVec 128) : OracleComp HashSpec HeapPair :=
  buildL3HeapOrdM seed false

noncomputable irreducible_def signTopProgram (hp : L3Heap) : OracleComp HashSpec (PadResult (PadSpine 3)) :=
  searchPadM 3 0 (topInputs hp)

private theorem parsed_program (binding : TopBuildEquation) (sk : SecretKey) (msg : Message) :
    signIdealParsed sk msg = stages (signHeapProgram (skSeedOf sk)) signTopProgram (parsedSalted sk msg signingFuel) := by
  have searchEq : (fun hp => searchPadM 3 0 (topInputs hp)) = signTopProgram :=
    funext fun hp => (signTopProgram_def hp).symm
  calc
    signIdealParsed sk msg = stages (buildL3HeapOrdM (skSeedOf sk) false)
        (fun hp => searchPadM 3 0 (topInputs hp)) (parsedSalted sk msg M_FTS) := parsed_stages binding sk msg
    _ = stages (signHeapProgram (skSeedOf sk)) (fun hp => searchPadM 3 0 (topInputs hp)) (parsedSalted sk msg M_FTS) :=
      congrArg (fun p => stages p (fun hp => searchPadM 3 0 (topInputs hp)) (parsedSalted sk msg M_FTS))
        (signHeapProgram_def (skSeedOf sk)).symm
    _ = stages (signHeapProgram (skSeedOf sk)) signTopProgram (parsedSalted sk msg M_FTS) :=
      congrArg (fun f => stages (signHeapProgram (skSeedOf sk)) f (parsedSalted sk msg M_FTS)) searchEq
    _ = _ := congrArg (fun n => stages (signHeapProgram (skSeedOf sk)) signTopProgram (parsedSalted sk msg n))
      signingFuel_def.symm

private theorem sim_program {α : Type} {p q : OracleComp HashSpec α} {image : Image} {s : MachineState}
    {m : Nat} {post : MachineState → α → ExecCost → Prop}
    (eq : p = q) (h : SimRun image s p m post) : SimRun image s q m post :=
  (congrArg (fun x => SimRun image s x m post) eq).mp h

private theorem exec_program {α : Type} {p q : OracleComp HashSpec α} {ex : OracleComp HashSpec Execution}
    {post : Execution → α → Nat → Nat → Prop}
    (eq : p = q) (h : ExecSim post ex p) : ExecSim post ex q := (congrArg (ExecSim post ex) eq).mp h

attribute [local irreducible] parsedSalted

/-- The search's writes lie inside `build_l3_heap`'s own frame. -/
private theorem memEq_bl3_search {s u v : MachineState} (h1 : MemEqOutside (bl3Range 0xfffbf0#64) s u)
    (h2 : MemEqOutside searchRange u v) : MemEqOutside (bl3Range 0xfffbf0#64) s v := fun a ha => by
  have hb := ha (0x1000, 0x1060) (by simp [bl3Range])
  have hh := ha (0x50000, 0x58000) (by simp [bl3Range])
  rw [h2 a (fun rng hr => by
    simp only [searchRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hb
    · exact outside_subrange hh (by decide) (by decide)
    · exact outside_subrange hh (by decide) (by decide)
    · exact outside_subrange hh (by decide) (by decide)), h1 a ha]

private abbrev LoopExit (s : MachineState) (opt : Option ParsedSig) : Prop :=
  match opt with
  | none => s.pc = 0x12bc#64
  | some ps => s.pc = 0x369c#64 ∧ s.getReg .x2 = 0xfffbf0#64 ∧ RodataAt s ∧ ParsedSigInMem s ps

private structure EntryCode (image : Image) : Prop where
  main : SignCode image
  search : SearchCode image 0x34bc#64 0x133c#64 0x1308#64 0x3550#64
  tail : CodeAt image 0x34b8#64 topCode
  pack : CodeAt image 0x369c#64 packCode
  splice : CodeAt image 0x36cc#64 spliceCode

private theorem linkedEntry : EntryCode signImage :=
  ⟨signCode_SG, searchCode_SG, onLinkedImage codeAt_topCode,
    onLinkedImage codeAt_packCode, onLinkedImage codeAt_spliceCode⟩

private abbrev HaltReady (image : Image) (t : MachineState) (opt : Option ParsedSig) : Prop :=
  fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  match opt with
  | none => t.getReg .x10 = 1#64
  | some ps => t.getReg .x10 = 0#64 ∧
      (Encodable (wideForPack ps) → readOutput submission.sizes submission.layout .sign t = encodeCompactSig ps)

-- Eliminate the successor in the already-proved loop induction while the fuel
-- is a variable. The caller supplies M_FTS without rewriting a program at 2^26.
private theorem loop_from_start {image : Image} (hc : SignCode image) (seed : BitVec 128) (msg : Message)
    (hp : L3Heap) (hm : L3HeapInMerkle hp) (r : RVal) (fuel : Nat)
    (hf : 0 < fuel) (hfull : fuel = M_FTS) (s : MachineState) (hpc : s.pc = 0x1134#64)
    (env : SgLoopEnv s seed msg hp r 0 0 [] []) (buf : HMsgBufReady s msg) :
    SimRun image s (signTryLoopParsed seed msg hp r fuel 0 0 [] []) (SG_LOOP_MAX_STEPS fuel 0)
      (fun t opt c => c.steps ≤ SG_LOOP_MAX_STEPS fuel 0 ∧
        c.cycles ≤ SG_LOOP_MAX_CYCLES fuel 0 ∧ LoopExit t opt) := by
  cases fuel with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hf)
  | succ n =>
    exact sg_trial_loop_spec hc seed msg hp hm r n 0 0 [] [] s
      ((Nat.zero_add _).trans hfull) (Nat.zero_le _) hpc env buf

private theorem buffer_eq_of_mem {s t : MachineState} (base n : Nat)
    (hm : ∀ a, t.getMem a = s.getMem a) : readBuffer t base n = readBuffer s base n := by
  have hb (a : Word) : t.getByte a = s.getByte a := by unfold MachineState.getByte; rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (readBuffer_getLsbD t base n i hi).trans
    ((congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hb _)).trans
      (readBuffer_getLsbD s base n i hi).symm)

private theorem failure_halt {image : Image} (hc : SignCode image) (s : MachineState) (pc : s.pc = 0x12bc#64) :
    ∃ t, Steps image s 2 2 t ∧ fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64 := by
  have run := sgFail_run hc.sg s pc
  let t := sgFailSym.res.st.toState s (sgFailSym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 175)) - 0x1000#64))
  have tp : t.pc = 0x12c4#64 := sgFail_pc s
  exact ⟨t, run, (CodeAt.fetch_at hc.sg 177 0x00000073#32 rfl t (tp.trans (by decide))).trans decode_ecall,
    by rw [SymState.toState_getReg] <;> rfl, by rw [SymState.toState_getReg] <;> rfl⟩

private theorem finish_bound {k cyc : Nat} (hk : k ≤ 48194) (hc : cyc ≤ 58200) :
    k + 2 ≤ 48500 ∧ cyc + 2 ≤ 58500 := by constructor <;> omega

private theorem finish_steps {image : Image} (bits : CompactBits) (code : EntryCode image) (s : MachineState) (opt : Option ParsedSig)
    (hp : LoopExit s opt) : ∃ k cyc t, k ≤ 48500 ∧ cyc ≤ 58500 ∧ Steps image s k cyc t ∧ HaltReady image t opt := by
  have hc := code.main
  cases opt with
  | none =>
    obtain ⟨t, st, halt⟩ := failure_halt hc s hp
    exact ⟨2, 2, t, by decide, by decide, st, halt⟩
  | some ps =>
    obtain ⟨hpc, hsp, hro, hpm⟩ := hp
    obtain ⟨k, cyc, u, packed, hk, hc', upc, _, _, bytes⟩ :=
      pack_compact_spec bits hc.ps code.pack code.splice hc.dm128
        ps 0xfffbf0#64 (by decide) (by decide) (by decide) s hpc hsp hro hpm
    have run := sgSucc_run hc.sg u upc
    let t := sgSuccSym.res.st.toState u (sgSuccSym.res.pc.eval u + ((0x1000#64 + BitVec.ofNat 64 (4 * 179)) - 0x1000#64))
    have tp : t.pc = 0x12d4#64 := sgSucc_pc u
    have last : Steps image u 2 2 t := run
    have hm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil sgMemSucc u _
    have bounds := finish_bound hk hc'
    refine ⟨k + 2, cyc + 2, t, bounds.1, bounds.2, packed.trans last,
      (CodeAt.fetch_at hc.sg 181 0x00000073#32 rfl t (tp.trans (by decide))).trans decode_ecall,
      by rw [SymState.toState_getReg] <;> rfl, by rw [SymState.toState_getReg] <;> rfl, ?_⟩
    intro henc
    exact (read_sign submission.sizes t).trans ((buffer_eq_of_mem 80 S_BYTES hm).trans (bytes henc))

private theorem draw_cost {used bound k tail : Nat} (hu : used ≤ bound) (hk : k ≤ tail) :
    23 + used + k ≤ 24 + bound + tail :=
  Nat.add_le_add (Nat.add_le_add (by decide : 23 ≤ 24) hu) hk

private theorem draw_and_finish {image : Image} (bits : CompactBits) (code : EntryCode image)
    {s u : MachineState} {p : OracleComp HashSpec (Option ParsedSig)} {m cycles : Nat}
    (prep : Steps image s 23 23 u)
    (loop : SimRun image u p m
      (fun v opt c => c.steps ≤ m ∧ c.cycles ≤ cycles ∧ LoopExit v opt)) :
    SimRun image s p (24 + m + 48500)
      (fun t opt c => c.steps ≤ 24 + m + 48500 ∧ c.cycles ≤ 24 + cycles + 58500 ∧ HaltReady image t opt) := by
  have finished := (SimRun.steps_then prep loop).then_steps_var (M := 48500)
    (Q := fun t opt c => c.steps ≤ 24 + m + 48500 ∧ c.cycles ≤ 24 + cycles + 58500 ∧ HaltReady image t opt)
    (fun v opt _ h _ => by
      obtain ⟨cl, ⟨hs, hcy, exit⟩, _, rfl⟩ := h
      obtain ⟨k, n, t, hk, hn, path, halt⟩ := finish_steps bits code v opt exit
      exact ⟨k, n, t, hk, path, draw_cost hs hk, draw_cost hcy hn, halt⟩)
  exact finished.conseq (draw_cost (Nat.le_refl m) (Nat.le_refl 48500)) (fun _ _ _ post _ => post)

private theorem on_build_range {P : Nat × Nat → Prop}
    (buf : P (0x1000, 0x1060)) (tmp : P (0x1600, 0x1780))
    (heap : P (0x50000, 0x58000)) (stack : P (0xfffaf0, 0xfffbf0)) :
    ∀ r ∈ bl3Range 0xfffbf0#64, P r := by
  intro r hr
  simp only [bl3Range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact buf
  · exact tmp
  · exact heap
  · exact stack

private theorem sign_rest {image : Image} (code : EntryCode image) (fuel : Nat) (hf : 0 < fuel) (full : fuel = M_FTS)
    (bits : CompactBits) (sk : SecretKey) (msg : Message) (s0 : MachineState)
    (hs0_ro : RodataAt s0) (hs0_prf : Entry.SkPrfInMem s0 (skPrfOf sk)) (hs0_sk : SkSeedInMem s0 (skSeedOf sk))
    (hs0_msg : MsgInMem s0 msg) (hs0_zA : Dp0Zeroed s0 ADDR_DP0_A) (hs0_zB : Dp0Zeroed s0 ADDR_DP0_B)
    (hs0_b3 : BadL3InMem s0 []) (hs0_b2 : BadL2InMem s0 [])
    (l3Heap : L3Heap) (hl3M : L3HeapInMerkle l3Heap)
    (u2 : MachineState) (hu2pc' : u2.pc = 0x1008#64) (hu2sp : u2.getReg .x2 = 0xfffbf0#64)
    (hu2_l3 : L3HeapInMem u2 l3Heap) (hu2m : MemEqOutside (bl3Range 0xfffbf0#64) s0 u2) :
    SimRun image u2 (parsedSalted sk msg fuel l3Heap)
      (SG_REST_STEPS fuel)
      (fun t opt c2 => c2.steps ≤ SG_REST_STEPS fuel ∧ c2.cycles ≤ SG_REST_CYCLES fuel ∧ HaltReady image t opt) := by
  unfold parsedSalted
  have hc := code.main
  obtain ⟨stM, cycM, u3, hstM, hstMLe, hcycMLe, hu3pc, hu3sp, hu3_5, hu3_10, hu3_11, hu3_12, hu3q,
    hu3_ro, hu3_sk, hu3_msg, hu3_l3, hu3_top, hu3_dpA, hu3_dpB, hu3_cum, hu3_b3, hu3_b2⟩ :=
    sg_setup_mid hc (skPrfOf sk) (skSeedOf sk) msg l3Heap hl3M u2 hu2pc' hu2sp
      (hs0_ro.of_memEqOutside hu2m (by apply on_build_range (P := fun r => r.2 ≤ RODATA_LO) <;> decide))
      (Entry.skPrfInMem_of_memEqOutside hs0_prf hu2m (by apply on_build_range (P := fun r => 0x10 ≤ r.1) <;> decide))
      (hs0_sk.of_memEqOutside hu2m (by apply on_build_range (P := fun r => 0x10 < r.1 ∨ r.2 ≤ 0x10) <;> decide)
        (by apply on_build_range (P := fun r => 0x18 < r.1 ∨ r.2 ≤ 0x18) <;> decide))
      (msgInMem_of_memEqOutside hs0_msg hu2m (by apply on_build_range (P := fun r => 0x50 ≤ r.1 ∨ r.2 ≤ 0x30) <;> decide))
      hu2_l3
      (dp0Zeroed_of_memEqOutside hs0_zA hu2m (by decide) (by apply on_build_range (P := fun r => ADDR_DP0_A.toNat + 0x18000 ≤ r.1 ∨ r.2 ≤ ADDR_DP0_A.toNat) <;> decide))
      (dp0Zeroed_of_memEqOutside hs0_zB hu2m (by decide) (by apply on_build_range (P := fun r => ADDR_DP0_B.toNat + 0x18000 ≤ r.1 ∨ r.2 ≤ ADDR_DP0_B.toNat) <;> decide))
      (badL3InMem_of_memEqOutside hs0_b3 hu2m (by apply on_build_range (P := fun r => 0x60040 ≤ r.1 ∨ r.2 ≤ 0x60000) <;> decide))
      (badL2InMem_of_memEqOutside hs0_b2 hu2m (by apply on_build_range (P := fun r => 0x69000 ≤ r.1 ∨ r.2 ≤ 0x61000) <;> decide))
  have hf_prf : fetch image u3 = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.sg 53 0x00000073#32 rfl u3 (hu3pc.trans (by decide))).trans decode_ecall
  have hval_prf : hashArgumentsValid u3 = true :=
    hashArgumentsValid_of u3 0x1000#64 0x1040#64 1 hu3_10 hu3_11 hu3_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hrunP := SimRun.steps_then hstM (SimRun.of_hash hf_prf hu3_5 hval_prf hu3q)
  have hblksP : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := blocks_wirePrfMsg _ _
  -- Bind `prfR` -> `sgSet6` (`54..64`) + `sg_prep_hbuf` (`65..76`) + `sg_trial_loop` + terminal exit
  have hbindP := hrunP.bind
    (ideal₂ := fun prfR => signTryLoopParsed (skSeedOf sk) msg l3Heap (rOfAns prfR) fuel 0 0 [] [])
    (m₂ := 24 + SG_LOOP_MAX_STEPS fuel 0 + 48500)
    (P₂ := fun _ _ _ t opt c3 =>
      c3.steps ≤ 24 + SG_LOOP_MAX_STEPS fuel 0 + 48500 ∧
      c3.cycles ≤ 24 + SG_LOOP_MAX_CYCLES fuel 0 + 58500 ∧ HaltReady image t opt)
    (fun u4 prfR _ hPu4 _ => by
      obtain ⟨_, ⟨hu, _⟩, _, _⟩ := hPu4
      subst u4
      obtain ⟨u, prep, pc, env, buf⟩ := prepare_draw hc (skSeedOf sk) msg l3Heap u3 hu3pc hu3sp hu3_12
        hu3_ro hu3_sk hu3_msg hu3_l3 hu3_top hu3_dpA hu3_dpB hu3_cum hu3_b3 hu3_b2 prfR
      exact draw_and_finish bits code prep (loop_from_start hc (skSeedOf sk) msg l3Heap hl3M (rOfAns prfR)
        fuel hf full u pc env buf))
  have hprfCycles : ORACLE_QUERY_RISCV_CYCLES * (wirePrfMsg (skPrfOf sk) msg).blocks = 130 := by
    rw [oracle_cycles, hblksP, Nat.mul_one]
  refine hbindP.conseq (rest_steps (fuel := fuel) hstMLe le_rfl) ?_
  rintro t opt c2 ⟨_, _, cp, c3, ⟨cq, ⟨_, hq⟩, _, hp⟩, _, ⟨hst3, hcyc3, halt⟩, _, hc2⟩ _
  subst c2 cp cq
  refine ⟨rest_steps (fuel := fuel) hstMLe hst3, ?_, halt⟩
  change (cycM + ORACLE_QUERY_RISCV_CYCLES * (wirePrfMsg (skPrfOf sk) msg).blocks) + c3.cycles ≤ _
  rw [hprfCycles]
  exact rest_cycles (fuel := fuel) hcycMLe hcyc3

-- The entry theorem takes an arbitrary state with the boot registers. In
-- particular the symbolic blocks never see the computation of initialState.
private theorem start_heap {image : Image} (code : EntryCode image) (seed : BitVec 128) (s : MachineState)
    (sp : s.getReg .x2 = 0xfffbf0#64) (pc : s.pc = 0x1000#64) (sk : SkSeedInMem s seed) :
    SimRun image s (signHeapProgram seed) (3 + BL3_MAX_STEPS)
      (fun u res c => u.pc = 0x34bc#64 ∧ L3HeapInMem u res.1 ∧ L3HeapInMerkle res.1 ∧
        u.getReg .x2 = 0xfffbf0#64 ∧ MemEqOutside (bl3Range 0xfffbf0#64) s u ∧
        c.cycles ≤ 3 + BL3_MAX_CYCLES) := by
  apply sim_program (signHeapProgram_def seed).symm
  have hc := code.main
  have tail := code.tail
  have st := sgSet0_run hc.sg s pc
  let u := sgSet0Sym.res.st.toState s (sgSet0Sym.res.pc.eval s + (0x1000#64 - 0x1000#64))
  have up : u.pc = 0x34b8#64 := sgSet0_pc s
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil sgMemSet0 s _
  have ur : RegsPreserved [.x10] s u := regsPreserved_of_sym sgPresSet0 s _
  have u10 : u.getReg .x10 = 0#64 := by rw [SymState.toState_getReg] <;> rfl
  obtain ⟨v, call, vp, link, vr, vm⟩ := SVTopSearch.call_step
    (pc := 0x34b8#64) (target := 0x1308#64 + 0x520#64) (ra := 0x34bc#64)
    0 tail 0xb70fe0ef#32 0x1fe370#21 rfl rfl (by decide) (by decide) (by decide) u up
  have mem (a : Word) : v.getMem a = s.getMem a := (vm a).trans (um a)
  have vsp := (vr .x2 (by decide)).trans ((ur .x2 (by decide)).trans sp)
  have build := buildL3Heap_spec hc.htl seed false 0xfffbf0#64 (by decide) (by decide) (by decide)
    v vp vsp ((vr .x10 (by decide)).trans u10) ⟨(mem _).trans sk.1, (mem _).trans sk.2⟩
  have pre : Steps image s 3 3 v := st.trans call
  refine (SimRun.steps_then pre build).conseq le_rfl ?_
  rintro t res _ ⟨cb, ⟨tp, ⟨heap, hm⟩, _, pr, frame, _, hcy, _, _⟩, _, rfl⟩ _
  exact ⟨tp.trans ((congrArg (fun a : Word => a &&& ~~~1#64) link).trans (by decide)),
    heap, hm, (pr .x2 (by decide)).trans vsp, fun a ha => (frame a ha).trans (mem a),
    Nat.add_le_add_left hcy 3⟩

private theorem jump_at {image : Image} {base target : Word} {code : List (BitVec 32)}
    (hc : CodeAt image base code) (i : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (dest : base + BitVec.ofNat 64 (4 * i) + signExtend21 off = target) :
    Steps image s 1 1 (s.setPC target) := by
  have step := Steps.of_j ((CodeAt.fetch_at hc i w hw s hpc).trans hd)
  have addr := (congrArg (· + signExtend21 off) hpc).trans dest
  rw [addr] at step
  exact step

private theorem winner_cycles (n : Nat) (hn : n < 32768) :
    (if n = 0 then 51 else 373 * n + 56) ≤ 373 * 32767 + 56 := by
  split <;> omega

private theorem missed_cycles : 53 + 373 * 32767 ≤ 373 * 32767 + 56 := by omega

private theorem stop_room (fuel : Nat) : 3 ≤ 1 + SG_REST_STEPS fuel ∧ 3 ≤ 1 + SG_REST_CYCLES fuel := by
  constructor
  · unfold SG_REST_STEPS; omega
  · unfold SG_REST_CYCLES; omega

-- Compose the search with a continuation on its witness. The entire proof
-- below is independent of the salt, the signing loop and the initialized RAM.
private theorem search_then {image : Image} (code : EntryCode image) (fuel : Nat) (laws : TopEquations) (hp : L3Heap) (hm : L3HeapInMerkle hp)
    (s : MachineState) (pc : s.pc = 0x34bc#64) (heap : L3HeapInMem s hp)
    (next : PadSpine 3 → OracleComp HashSpec (Option ParsedSig))
    (rest : ∀ w (u : MachineState), u.pc = 0x1008#64 → L3HeapInMem u (hp.freeze w) →
      L3HeapInMerkle (hp.freeze w) → u.getReg .x2 = s.getReg .x2 → MemEqOutside searchRange s u →
      SimRun image u (next w) (SG_REST_STEPS fuel)
        (fun t opt c => c.steps ≤ SG_REST_STEPS fuel ∧ c.cycles ≤ SG_REST_CYCLES fuel ∧ HaltReady image t opt)) :
    SimRun image s (signTopProgram hp >>= afterPick next) (SEARCH_MAX_STEPS + (1 + SG_REST_STEPS fuel))
      (fun t opt c => c.cycles ≤ (373 * 32767 + 56) + (1 + SG_REST_CYCLES fuel) ∧ HaltReady image t opt) := by
  have tail := code.tail
  have search := sim_program (signTopProgram_def hp).symm (search_spec laws code.search hp hm s pc heap)
  have run := search.bind
    (ideal₂ := afterPick next)
    (m₂ := 1 + SG_REST_STEPS fuel)
    (P₂ := fun _ _ cs t opt c => cs.cycles ≤ 373 * 32767 + 56 ∧ c.cycles ≤ 1 + SG_REST_CYCLES fuel ∧ HaltReady image t opt)
    (fun u r cs post _ => by
      obtain ⟨regs, _, _, _, frame, miss, hit⟩ := post
      cases r with
      | exhausted =>
        obtain ⟨up, _, _, _, cost⟩ := miss rfl
        have jump : Steps image u 1 1 (u.setPC 0x12bc#64) :=
          jump_at tail 37 0xd71fd06f#32 0x1fdd70#21 rfl rfl u (up.trans (by decide)) (by decide)
        obtain ⟨t, last, halt⟩ := failure_halt code.main (u.setPC 0x12bc#64) rfl
        have hcs : cs.cycles ≤ 373 * 32767 + 56 :=
          le_of_eq_of_le (congrArg ExecCost.cycles cost) missed_cycles
        refine (SimRun.of_steps_val (none : Option ParsedSig) (jump.trans last)).conseq (stop_room fuel).1 ?_
        rintro v opt c ⟨hv, ho, hc⟩ _
        subst v opt c
        exact ⟨hcs, (stop_room fuel).2, halt⟩
      | found w =>
        obtain ⟨up, frozen, inRange, ht, _, _, cost⟩ := hit w rfl
        have jump : Steps image u 1 1 (u.setPC 0x1008#64) :=
          jump_at tail 44 0xaa1fd06f#32 0x1fdaa0#21 rfl rfl u (up.trans (by decide)) (by decide)
        have keep (a : Word) : (u.setPC 0x1008#64).getMem a = u.getMem a := MachineState.getMem_setPC
        have keepHeap := l3HeapInMem_of_memEq frozen (rs := []) (t := u.setPC 0x1008#64)
          (fun a _ => keep a) (fun _ hr => by cases hr)
        have follow := rest w (u.setPC 0x1008#64) rfl keepHeap inRange
          (by rw [MachineState.getReg_setPC]; exact regs .x2 (by decide))
          (fun a ha => (keep a).trans (frame a ha))
        have hcs : cs.cycles ≤ 373 * 32767 + 56 :=
          le_of_eq_of_le (congrArg ExecCost.cycles cost) (winner_cycles w.tweak ht)
        refine (SimRun.steps_then jump follow).conseq le_rfl ?_
        rintro t opt _ ⟨c, ⟨_, hcy, halt⟩, _, rfl⟩ _
        exact ⟨hcs, Nat.add_le_add_left hcy 1, halt⟩)
  refine run.conseq le_rfl ?_
  rintro t opt _ ⟨_, _, cs, c, _, _, ⟨hs, hc, halt⟩, _, rfl⟩ _
  exact ⟨Nat.add_le_add hs hc, halt⟩

private abbrev ParsedPost (e : Execution) (opt : Option ParsedSig) (blks _calls : Nat) : Prop :=
  e.cycles ≤ SIGN_MAX_CYCLES ∧ e.compressions = blks ∧
  match opt with
  | none => e.exit = .failure
  | some ps => e.exit = .success ∧
      (Encodable (wideForPack ps) → readOutput submission.sizes submission.layout .sign e.state = encodeCompactSig ps)

private abbrev SignedPost (e : Execution) (opt : Option CompactSig) (blks _calls : Nat) : Prop :=
  e.cycles < CYCLE_LIMIT ∧ e.compressions = blks ∧
  match opt with
  | none => e.exit = .failure
  | some sig => e.exit = .success ∧ readOutput submission.sizes submission.layout .sign e.state = sig

private theorem simulate_stages {image : Image} (code : EntryCode image) (fuel : Nat) (hf : 0 < fuel) (full : fuel = M_FTS)
    (sk : SecretKey) (msg : Message) (laws : SignLaws)
    (s0 : MachineState) (boot : BootFacts sk msg s0) (gas : Nat)
    (room : 3 + BL3_MAX_STEPS + (SEARCH_MAX_STEPS + (1 + SG_REST_STEPS fuel)) + 1 ≤ gas)
    (budget : 3 + BL3_MAX_CYCLES + ((373 * 32767 + 56) + (1 + SG_REST_CYCLES fuel)) + 1 ≤ SIGN_MAX_CYCLES) :
    ExecSim ParsedPost (Riscv.execute image gas s0)
      (stages (signHeapProgram (skSeedOf sk)) signTopProgram (parsedSalted sk msg fuel)) := by
  obtain ⟨hs0_zA, hs0_zB, hs0_b3, hs0_b2⟩ := scratch_zero boot.zero
  have build := start_heap code (skSeedOf sk) s0 boot.sp boot.pc boot.seed
  have run := build.bind
    (ideal₂ := fun res => signTopProgram res.1 >>= afterPick (fun w => parsedSalted sk msg fuel (res.1.freeze w)))
    (m₂ := SEARCH_MAX_STEPS + (1 + SG_REST_STEPS fuel))
    (P₂ := fun _ _ _ t opt c => c.cycles ≤ (373 * 32767 + 56) + (1 + SG_REST_CYCLES fuel) ∧ HaltReady image t opt)
    (fun u res _ ⟨pc, heap, inRange, sp, frame, _⟩ _ =>
      search_then code fuel laws.top res.1 inRange u pc heap (fun w => parsedSalted sk msg fuel (res.1.freeze w))
        (fun w v vp vh vm vsp vf =>
          sign_rest code fuel hf full laws.bits sk msg s0 boot.ro boot.prf boot.seed boot.message hs0_zA hs0_zB hs0_b3 hs0_b2
            (res.1.freeze w) vm v vp (vsp.trans sp) vh (memEq_bl3_search frame vf)))
  refine run.halt room ?_
  rintro t opt _ ⟨_, _, cb, cs, ⟨_, _, _, _, _, hb⟩, _, ⟨hs, hf, ht5, out⟩, _, rfl⟩ _
  refine ⟨hf, ht5, (Nat.add_le_add_right (Nat.add_le_add hb hs) 1).trans budget, rfl, ?_⟩
  cases opt with
  | none =>
    have h10 : t.getReg .x10 = 1#64 := out
    exact if_neg (fun e => (by decide : (1#64 : Word) ≠ 0#64) (h10.symm.trans e))
  | some ps => exact ⟨if_pos out.1, out.2⟩

theorem sign_execSim_parsed (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    ExecSim
      (fun e opt blks _ =>
        e.cycles ≤ SIGN_MAX_CYCLES ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some ps => e.exit = .success ∧
            (Encodable (wideForPack ps) → readOutput submission.sizes submission.layout .sign e.state = encodeCompactSig ps))
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdealParsed sk msg) :=
  exec_program (post := ParsedPost) (parsed_program laws.build sk msg).symm
    (simulate_stages linkedEntry signingFuel signing_fuel_pos signingFuel_def sk msg laws _
      (boot_facts sk msg) CYCLE_LIMIT total_steps total_cycles)

-- Map the result of an arbitrary simulation. In particular, the option we
-- inspect here is a variable, even when the caller has a fixed key and hash.
private theorem encode_sim {ex : OracleComp HashSpec Execution} {p : OracleComp HashSpec (Option ParsedSig)}
    (run : ExecSim ParsedPost ex p)
    (inv : IdealInv (fun opt => ∀ ps, opt = some ps → Encodable (wideForPack ps)) p) :
    ExecSim SignedPost ex (Option.map encodeCompactSig <$> p) := by
  apply execSim_map_right (Option.map encodeCompactSig)
  exact (SgIdealInv.ExecSim.with_idealInv run inv).conseq fun e opt blks calls post => by
    obtain ⟨⟨cycles, blocks, result⟩, ok⟩ := post
    refine ⟨lt_of_le_of_lt cycles sign_below_limit, blocks, ?_⟩
    cases opt with
    | none => exact result
    | some ps => exact ⟨result.1, result.2 (ok ps rfl)⟩

theorem sign_execSim (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some sig => e.exit = .success ∧
            readOutput submission.sizes submission.layout .sign e.state = sig)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdeal sk msg) :=
  exec_program (post := SignedPost) (signIdeal_eq_map_parsed sk msg) (encode_sim (sign_execSim_parsed sk msg laws)
    (idealInv_signIdealParsed laws.top laws.build laws.layers sk msg))

-- Seal the executor *as a function*. Replacing this single constant in
-- Submission.run never matches on an execution at CYCLE_LIMIT.
private structure Interpreter where
  run : Image → Nat → MachineState → OracleComp HashSpec Execution

noncomputable irreducible_def observedInterpreter : Interpreter := ⟨Riscv.execute⟩

private noncomputable abbrev observedMachine := observedInterpreter.run

private theorem observedMachine_def : observedMachine = Riscv.execute :=
  congrArg Interpreter.run observedInterpreter_def

private theorem observedMachine_eq (img : Image) (gas : Nat) (s : MachineState) :
    observedMachine img gas s = Riscv.execute img gas s :=
  congrFun (congrFun (congrFun observedMachine_def img) gas) s

private theorem observe_machine {α : Type} {R : Execution → α → Nat → Nat → Prop}
    {p : OracleComp HashSpec α} {img linked : Image} {gas : Nat} {s : MachineState}
    (imageEq : img = linked) (sim : ExecSim R (Riscv.execute linked gas s) p) :
    ExecSim R (observedMachine img gas s) p :=
  (congrArg (fun ex => ExecSim R ex p)
    ((congrArg (fun i => observedMachine i gas s) imageEq).trans (observedMachine_eq linked gas s))).mpr sim

private theorem observed_sign (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    ExecSim SignedPost (observedMachine (submission.image .sign) CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdeal sk msg) :=
  observe_machine submission_sign_image (sign_execSim sk msg laws)

private theorem observed_parsed (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    ExecSim ParsedPost (observedMachine (submission.image .sign) CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdealParsed sk msg) :=
  observe_machine submission_sign_image (sign_execSim_parsed sk msg laws)

private theorem run_fields (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    let report := evalWithAnswerFn h (sub.run prog inp)
    let e := evalWithAnswerFn h (observedMachine (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
    report.output = (if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none) ∧
      report.compressions = e.compressions ∧ report.cycles = e.cycles := by
  unfold Submission.run
  rw [← observedMachine_def]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem allQueriesBounded_bind_local {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β} (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih => rw [bind_assoc]; exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

-- Case analysis belongs on an arbitrary option and execution. Invoking these
-- lemmas on fixed-oracle observations does not ask what either program returned.
private abbrev ReadAtStop {α : Type} (read : MachineState → α) (e : Execution) (opt : Option α) : Prop :=
  match opt with
  | none => e.exit = .failure
  | some a => e.exit = .success ∧ read e.state = a

private theorem output_at_stop {α : Type} {read : MachineState → α} {e : Execution} {opt : Option α}
    (post : ReadAtStop read e opt) :
    (if e.exit = .success then some (read e.state) else none) = opt := by
  cases opt with
  | none =>
    have he : e.exit = .failure := post
    exact if_neg (fun hs => by have bad := he.symm.trans hs; cases bad)
  | some a =>
    obtain ⟨he, hr⟩ := post
    rw [if_pos he, hr]

private theorem termination_at_stop {α : Type} {read : MachineState → α} {e : Execution} {opt : Option α}
    (post : ReadAtStop read e opt) : e.exit ≠ .unfinished ∧ (e.exit = .success ↔ opt.isSome) := by
  cases opt with
  | none =>
    have he : e.exit = .failure := post
    simp [he]
  | some a =>
    have he : e.exit = .success := post.1
    simp [he]

private theorem trace_return {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    queryTrace h (p >>= fun a => pure (f a)) = queryTrace h p := by
  rw [queryTrace_bind, queryTrace_pure, List.append_nil]

private theorem calls_return {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    hashCalls h (p >>= fun a => pure (f a)) = hashCalls h p := by
  rw [hashCalls_bind, hashCalls_pure, Nat.add_zero]

private theorem run_trace (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    queryTrace h (sub.run prog inp) =
      queryTrace h (observedMachine (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run
  rw [← observedMachine_def]
  exact trace_return h (observedMachine (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) _

private theorem run_calls (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    hashCalls h (sub.run prog inp) =
      hashCalls h (observedMachine (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run
  rw [← observedMachine_def]
  exact calls_return h (observedMachine (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) _

private theorem bounded_return {α : Type} (x : α) : AllQueriesBounded (pure x : OracleComp HashSpec α) :=
  trivial

private theorem machine_bounded (img : Image) (fuel : Nat) (s : MachineState) :
    AllQueriesBounded (observedMachine img fuel s) :=
  (congrArg (fun p : OracleComp HashSpec Execution => AllQueriesBounded p)
    (observedMachine_eq img fuel s)).mpr (allQueriesBounded_execute img fuel s)

private theorem run_bounded (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run
  rw [← observedMachine_def]
  exact allQueriesBounded_bind_local
    (p := observedMachine (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
    (machine_bounded _ _ _) (fun _ => bounded_return _)

attribute [local irreducible] evalWithAnswerFn Submission.run

private abbrev stoppedRead := readOutput submission.sizes submission.layout .sign

private theorem reads_result {e : Execution} {opt : Option CompactSig} {blks calls : Nat}
    (post : SignedPost e opt blks calls) : ReadAtStop stoppedRead e opt := by
  cases opt with
  | none => exact post.2.2
  | some sig => exact post.2.2

-- First eliminate the match from the simulation relation on variable results;
-- only then apply eval. No projection or case split has a fixed run as scrutinee.
private theorem observed_output {ex : OracleComp HashSpec Execution} {p : OracleComp HashSpec (Option CompactSig)}
    (sim : ExecSim SignedPost ex p) (h : Hash) :
    (let e := evalWithAnswerFn h ex; if e.exit = .success then some (stoppedRead e.state) else none) =
      evalWithAnswerFn h p := by
  have obs := sim.conseq
    (R' := fun e opt _ _ => (if e.exit = .success then some (stoppedRead e.state) else none) = opt)
    (fun e opt _ _ post => output_at_stop (read := stoppedRead) (e := e) (opt := opt) (reads_result post))
  exact obs.eval h

private theorem observed_exit {ex : OracleComp HashSpec Execution} {p : OracleComp HashSpec (Option CompactSig)}
    (sim : ExecSim SignedPost ex p) (h : Hash) :
    let e := evalWithAnswerFn h ex
    e.exit ≠ .unfinished ∧ (e.exit = .success ↔ (evalWithAnswerFn h p).isSome) := by
  have obs := sim.conseq (R' := fun e opt _ _ => e.exit ≠ .unfinished ∧ (e.exit = .success ↔ opt.isSome))
    (fun e opt _ _ post => termination_at_stop (read := stoppedRead) (e := e) (opt := opt) (reads_result post))
  exact obs.eval h

private theorem observed_cost {ex : OracleComp HashSpec Execution} {p : OracleComp HashSpec (Option CompactSig)}
    (sim : ExecSim SignedPost ex p) (h : Hash) :
    (evalWithAnswerFn h ex).cycles < CYCLE_LIMIT ∧ (evalWithAnswerFn h ex).compressions = compBlocks h p :=
  (sim.conseq (R' := fun e _ blks _ => e.cycles < CYCLE_LIMIT ∧ e.compressions = blks)
    (fun _ _ _ _ post => ⟨post.1, post.2.1⟩)).eval h

private theorem observed_bound {ex : OracleComp HashSpec Execution} {p : OracleComp HashSpec (Option ParsedSig)}
    (sim : ExecSim ParsedPost ex p) (h : Hash) : (evalWithAnswerFn h ex).cycles ≤ SIGN_MAX_CYCLES :=
  (sim.conseq (R' := fun e _ _ _ => e.cycles ≤ SIGN_MAX_CYCLES) (fun _ _ _ _ post => post.1)).eval h

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal sk msg) :=
  (run_fields submission .sign (sk, msg) h).1.trans (observed_output (observed_sign sk msg laws) h)

private theorem trace_of_sim {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) : queryTrace h exec = queryTrace h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: queryTrace h (f (h q)) = q :: queryTrace h (g (h q))
    exact congrArg (List.cons q) (ih (h q))

theorem sign_fixedQueries (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    fixedQueries h (submission.run .sign (sk, msg)) = fixedQueries h (signIdeal sk msg) :=
  (run_trace submission .sign (sk, msg) h).trans (trace_of_sim (observed_sign sk msg laws) h)

theorem sign_hashCalls (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    hashCalls h (submission.run .sign (sk, msg)) = hashCalls h (signIdeal sk msg) :=
  (run_calls submission .sign (sk, msg) h).trans ((observed_sign sk msg laws).hashCalls_eq h)

theorem sign_compBlocks (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions =
      compBlocks h (signIdeal sk msg) :=
  (run_fields submission .sign (sk, msg) h).2.1.trans (observed_cost (observed_sign sk msg laws) h).2

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT := calc
  _ = _ := (run_fields submission .sign (sk, msg) h).2.2
  _ < _ := (observed_cost (observed_sign sk msg laws) h).1

theorem sign_cycles_le (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles ≤ SIGN_MAX_CYCLES := calc
  _ = _ := (run_fields submission .sign (sk, msg) h).2.2
  _ ≤ _ := observed_bound (observed_parsed sk msg laws) h

theorem sign_bounded (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.run .sign (sk, msg)) :=
  run_bounded submission .sign (sk, msg)

theorem sign_termination (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    let e := evalWithAnswerFn h (Riscv.execute (submission.image .sign) CYCLE_LIMIT
      (initialState submission .sign (sk, msg)))
    e.exit ≠ .unfinished ∧
    (e.exit = .success ↔ (evalWithAnswerFn h (signIdeal sk msg)).isSome) := by
  rw [← observedMachine_def]
  exact observed_exit (observed_sign sk msg laws) h

end ShrincsGolfCandidate.M167_2832.Machine.SignProof
