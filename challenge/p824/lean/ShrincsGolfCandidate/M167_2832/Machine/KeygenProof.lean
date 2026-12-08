-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
import ShrincsGolfCandidate.M167_2831.Machine.PilotSearch

/-!
<<<<<<< ours
# `M167_2832` RV64IM Keygen Bisimulation Proof, 2,831-byte pilot (`KeygenProof.lean`)

Proves exact RV64IM refinement of the pilot `keygenImage` (`1,920 B`) to the pilot
`M167_2832.Scheme.keygenIdeal : SecretKey → OracleComp HashSpec (Option PublicKey)`:
- `keygen_execSim`: lockstep `ExecSim`; `none` (search exhausted) halts with failure, `some pk` halts with
  success and `pk` at `0x20`; exact stopped ledger `392,638 + 2n + b` blocks, `390,078 + 2n + b` calls
  (`n` nonzero trials, `n = 32,767` on exhaustion, `b = 1` iff a key is returned); `≤ 85,830,354` cycles.
- `keygen_output`, `keygen_compressions`, `keygen_compBlocks`, `keygen_calls`, `keygen_ledger`,
  `keygen_cycles`, `keygen_bounded`, `keygen_termination`.
||||||| base
# `M167_2832` RV64IM Keygen Bisimulation Proof (`KeygenProof.lean`)

Proves exact RV64IM refinement of `keygenImage` (`1,716 B`) to `M167_2832.Scheme.keygenIdeal`:
- `keygen_execSim` (exact lockstep `ExecSim`, `392,639` blocks = `KEYGEN_COMPS`, `390,079` calls, `< CYCLE_LIMIT`)
- `keygen_output`, `keygen_compressions`, `keygen_calls`, `keygen_cycles`, `keygen_bounded`, `keygen_termination`.
=======
# `M167_2832` RV64IM Keygen Bisimulation Proof (`KeygenProof.lean`)

Proves exact RV64IM refinement of `keygenImage` (`1,768 B`) to `M167_2832.Scheme.keygenIdeal`:
- `keygen_execSim` (exact lockstep `ExecSim`, `392,639` blocks = `KEYGEN_COMPS`, `390,079` calls, `< CYCLE_LIMIT`)
- `keygen_output`, `keygen_compressions`, `keygen_calls`, `keygen_cycles`, `keygen_bounded`, `keygen_termination`.
>>>>>>> theirs
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.KeygenProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
open ShrincsGolfCandidate.M167_2831.Machine.PilotSearch

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

<<<<<<< ours
/-! ### Basic blocks (`CODE_kg_start` at `0x1000`, `CODE_kg_tail` at `0x16b4`) -/

private def kgPre    : List (BitVec 32) := CODE_kg_start.take 2          -- `li a0,1; j build_search`
private def kgEp     : List (BitVec 32) := (CODE_kg_start.drop 2).take 7 -- copy HOUT to PK, `t0=1, a0=0`
private def kgBs     : List (BitVec 32) := CODE_kg_tail.take 1           -- `li a0,0` (ordinary build)
private def kgExh    : List (BitVec 32) := (CODE_kg_tail.drop 33).take 2 -- `li a0,1; j kg_halt`
private def kgSelect : List (BitVec 32) := (CODE_kg_tail.drop 41).take 8 -- final header, L, Y
private def kgJmp    : List (BitVec 32) := (CODE_kg_tail.drop 50).take 1 -- `j after_build`

shrincs_block kgPreSym    := symRun {} kgPre    0x1000#64 5
shrincs_block kgEpSym     := symRun {} kgEp     0x1000#64 15
shrincs_block kgBsSym     := symRun {} kgBs     0x1000#64 4
shrincs_block kgExhSym    := symRun {} kgExh    0x1000#64 5
shrincs_block kgSelectSym := symRun {} kgSelect 0x1000#64 12
shrincs_block kgJmpSym    := symRun {} kgJmp    0x1000#64 3

private theorem kgIndepPre    : allPcIndep kgPre    = true := rfl
private theorem kgIndepEp     : allPcIndep kgEp     = true := rfl
private theorem kgIndepBs     : allPcIndep kgBs     = true := rfl
private theorem kgIndepExh    : allPcIndep kgExh    = true := rfl
private theorem kgIndepSelect : allPcIndep kgSelect = true := rfl
private theorem kgIndepJmp    : allPcIndep kgJmp    = true := rfl

private theorem kgPresPre    : regFilePreserved [.x10] kgPreSym.res.st.regs = true := rfl
private theorem kgPresBs     : regFilePreserved [.x10] kgBsSym.res.st.regs = true := rfl
private theorem kgPresExh    : regFilePreserved [.x10] kgExhSym.res.st.regs = true := rfl
private theorem kgPresSelect : regFilePreserved [.x10, .x11, .x12, .x13, .x15, .x16] kgSelectSym.res.st.regs = true := rfl
private theorem kgPresJmp    : regFilePreserved [] kgJmpSym.res.st.regs = true := rfl
private theorem kgMemPre    : kgPreSym.res.st.mem = [] := rfl
private theorem kgMemBs     : kgBsSym.res.st.mem = [] := rfl
private theorem kgMemExh    : kgExhSym.res.st.mem = [] := rfl
private theorem kgMemSelect : kgSelectSym.res.st.mem = [] := rfl
private theorem kgMemJmp    : kgJmpSym.res.st.mem = [] := rfl
||||||| base
def KEYGEN_CALLS : Nat := 390079

/-! ### Basic Blocks of `CODE_kg_start` (10 insns at `0x1000#64`) -/

private def kgPre : List (BitVec 32) := CODE_kg_start.take 1
private def kgEp  : List (BitVec 32) := (CODE_kg_start.drop 2).take 7

shrincs_block kgPreSym := symRun {} kgPre 0x1000#64 5
shrincs_block kgEpSym  := symRun {} kgEp  0x1000#64 15

private theorem kgIndepPre : allPcIndep kgPre = true := rfl
private theorem kgIndepEp  : allPcIndep kgEp  = true := rfl

private theorem kgPresPre : regFilePreserved [.x10] kgPreSym.res.st.regs = true := rfl
private theorem kgMemPre  : kgPreSym.res.st.mem = [] := rfl
=======
def KEYGEN_CALLS : Nat := 390079

/-! ### Basic Blocks of `CODE_kg_start` (11 insns at `0x1000#64`) -/

private def kgPre : List (BitVec 32) := CODE_kg_start.take 1
private def kgEp  : List (BitVec 32) := (CODE_kg_start.drop 2).take 8

shrincs_block kgPreSym := symRun {} kgPre 0x1000#64 5
shrincs_block kgEpSym  := symRun {} kgEp  0x1000#64 15

private theorem kgIndepPre : allPcIndep kgPre = true := rfl
private theorem kgIndepEp  : allPcIndep kgEp  = true := rfl

private theorem kgPresPre : regFilePreserved [.x10] kgPreSym.res.st.regs = true := rfl
private theorem kgMemPre  : kgPreSym.res.st.mem = [] := rfl
>>>>>>> theirs

/-! ### `initialState` Loading & `AllQueriesBounded` for `keygenIdeal` -/

private theorem initialState_keygen_skSeed (sk : SecretKey) :
    SkSeedInMem (initialState submission .keygen sk) (skSeedOf sk) := by
  set s0 := initialState submission .keygen sk
  have hbytes : ∀ i < 32, s0.getByte (0x0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold s0 initialState inputBuffers
    dsimp only [submission, m167Layout, m167Images, List.foldl]
    unfold MachineState.getByte; rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi
  have hw2 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hbytes 2 (by decide)
  have hw3 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hbytes 3 (by decide)
  have h10 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x10#64 := by decide
  have h18 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x18#64 := by decide
  rw [h10] at hw2; rw [h18] at hw3
  refine ⟨hw2.trans ?_, hw3.trans ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : i < 128 := by omega
    simp [skSeedOf, hi, h128]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : 64 + i < 128 := by omega
    have h192 : 128 + (64 + i) = 192 + i := by omega
    simp [skSeedOf, hi, h128, h192]

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem allQueriesBounded_bind' {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem allQueriesBounded_hQuery (q : Query) (hq : q.blocks ≤ MEMORY_BYTES / 64) :
    AllQueriesBounded (hQuery q) := ⟨hq, fun _ => trivial⟩

private theorem allQueriesBounded_htChainM (layer tree lf ch : Nat) :
    ∀ steps start nd, AllQueriesBounded (htChainM layer tree lf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; trivial
  | succ steps ih =>
    intro start nd
    rw [htChainM]
    exact allQueriesBounded_bind'
      (allQueriesBounded_hQuery _ (by rw [blocks_wireF]; decide))
      (fun ans => ih (start + 1) (chainRed start ans))

private theorem allQueriesBounded_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    AllQueriesBounded (htLeafOneChainM layer tree lf ch digs sd) := by
  unfold htLeafOneChainM
  cases digs with
  | none => exact allQueriesBounded_bind' (allQueriesBounded_htChainM _ _ _ _ _ _ _) (fun _ => trivial)
  | some v =>
    exact allQueriesBounded_bind' (allQueriesBounded_htChainM _ _ _ _ _ _ _)
      (fun _ => allQueriesBounded_bind' (allQueriesBounded_htChainM _ _ _ _ _ _ _) (fun _ => trivial))

private theorem allQueriesBounded_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digs : Option WotsDigits) :
    ∀ rem endsAcc midsAcc, AllQueriesBounded (htLeafPairsM skSeed layer tree lf nPairs digs rem endsAcc midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _; trivial
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM]
    refine allQueriesBounded_bind'
      (allQueriesBounded_hQuery _ (by rw [blocks_wirePrfHt]; decide)) (fun prf => ?_)
    dsimp only
    by_cases h0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
      by_cases h1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer <;>
      simp only [h0, h1, ↓reduceIte, pure_bind]
    · exact allQueriesBounded_bind' (allQueriesBounded_htLeafOneChainM _ _ _ _ _ _)
        (fun _ => allQueriesBounded_bind' (allQueriesBounded_htLeafOneChainM _ _ _ _ _ _) (fun _ => ih _ _))
    · exact allQueriesBounded_bind' (allQueriesBounded_htLeafOneChainM _ _ _ _ _ _) (fun _ => ih _ _)
    · exact allQueriesBounded_bind' (allQueriesBounded_htLeafOneChainM _ _ _ _ _ _) (fun _ => ih _ _)
    · exact ih _ _

theorem allQueriesBounded_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    AllQueriesBounded (htLeafM skSeed layer tree lf digs) := by
  unfold htLeafM
  exact allQueriesBounded_bind' (allQueriesBounded_htLeafPairsM _ _ _ _ _ _ _ _ _)
    (fun _ => allQueriesBounded_bind'
      (allQueriesBounded_hQuery _ (by rw [blocks_wireWotsLeaf]; decide)) (fun _ => trivial))

theorem allQueriesBounded_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    AllQueriesBounded (htPadLeafM skSeed layer tree lf) := by
  unfold htPadLeafM
  exact allQueriesBounded_bind'
    (allQueriesBounded_hQuery _ (by rw [blocks_wirePrfHt]; decide))
    (fun _ => allQueriesBounded_hQuery _ (by rw [blocks_wireWotsLeaf]; decide))

private theorem allQueriesBounded_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, AllQueriesBounded (buildL3LeavesM skSeed rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; trivial
  | succ rem ih =>
    intro acc
    rw [buildL3LeavesM]
    dsimp only
    split_ifs
    · exact allQueriesBounded_bind' (allQueriesBounded_htLeafM _ _ _ _ _)
        (fun _ => allQueriesBounded_bind' trivial (fun _ => ih _))
    · exact allQueriesBounded_bind' (allQueriesBounded_htPadLeafM _ _ _ _) (fun _ => ih _)

private theorem allQueriesBounded_htMerklePairL3M (h : Nat) :
    ∀ cur idx acc, AllQueriesBounded (htMerklePairL3M h idx cur acc) := by
  intro cur
  induction cur using List.twoStepInduction with
  | nil => intro _ _; trivial
  | singleton _ => intro _ _; trivial
  | cons_cons l r rest ih =>
    intro idx acc
    rw [htMerklePairL3M]
    exact allQueriesBounded_bind'
      (allQueriesBounded_hQuery _ (by rw [blocks_wireH]; decide))
      (fun ans => ih (idx + 1) _)

private theorem allQueriesBounded_buildL3LevelsM :
    ∀ rem h cur acc, AllQueriesBounded (buildL3LevelsM rem h cur acc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; trivial
  | succ rem ih =>
    intro h cur acc
    rw [buildL3LevelsM]
    exact allQueriesBounded_bind' (allQueriesBounded_htMerklePairL3M _ _ _ _) (fun nxt => ih (h + 1) nxt _)

theorem allQueriesBounded_buildL3HeapOrdM (skSeed : BitVec 128) (computeRoot : Bool) :
    AllQueriesBounded (buildL3HeapOrdM skSeed computeRoot) := by
  unfold buildL3HeapOrdM
  apply allQueriesBounded_bind' (allQueriesBounded_buildL3LeavesM _ _ _)
  intro lvl0
  apply allQueriesBounded_bind' (allQueriesBounded_buildL3LevelsM _ _ _ _)
  intro lvls
  cases computeRoot
  · trivial
  · exact allQueriesBounded_bind'
      (allQueriesBounded_hQuery _ (by rw [blocks_wireH]; decide)) (fun _ => trivial)

private theorem allQueriesBounded_searchL3NonzeroM (d l6 l7 : Node) (wanted : Nat) :
    ∀ fuel t, AllQueriesBounded (searchL3NonzeroM d l6 l7 wanted fuel t) := by
  intro fuel; induction fuel with
  | zero => intro _; rw [searchL3NonzeroM]; trivial
  | succ fuel ih =>
    intro t; rw [searchL3NonzeroM]
    refine allQueriesBounded_bind' (allQueriesBounded_hQuery _ (by rw [blocks_wireH]; decide)) (fun a1 => ?_)
    refine allQueriesBounded_bind' (allQueriesBounded_hQuery _ (by rw [blocks_wireH]; decide)) (fun a2 => ?_)
    dsimp only
    split_ifs
    · trivial
    · exact ih (t + 1)

theorem allQueriesBounded_searchL3SpineM (hp : L3Heap) : AllQueriesBounded (searchL3SpineM hp) := by
  unfold searchL3SpineM; dsimp only
  split_ifs
  · trivial
  · exact allQueriesBounded_searchL3NonzeroM _ _ _ _ _ _

theorem allQueriesBounded_buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    AllQueriesBounded (buildL3HeapM skSeed computeRoot) := by
  rw [buildL3HeapM_eq_ord]
  refine allQueriesBounded_bind' (allQueriesBounded_buildL3HeapOrdM _ _) (fun res => ?_)
  refine allQueriesBounded_bind' (allQueriesBounded_searchL3SpineM _) (fun r => ?_)
  cases r with
  | exhausted => trivial
  | found w =>
    cases computeRoot
    · trivial
    · exact allQueriesBounded_bind' (allQueriesBounded_hQuery _ (by rw [blocks_wireH]; decide)) (fun _ => trivial)

theorem keygenIdeal_bounded (sk : SecretKey) : AllQueriesBounded (keygenIdeal sk) := by
  unfold keygenIdeal
  exact allQueriesBounded_bind' (allQueriesBounded_buildL3HeapM _ true) (fun r => by cases r <;> trivial)

/-- The pilot key generation as the machine runs it: ordinary build (no root), stopped search,
    and only on success the final query on the frozen halves. -/
theorem keygenIdeal_eq (sk : SecretKey) : keygenIdeal sk = (do
    let res ← buildL3HeapOrdM (skSeedOf sk) false
    let r ← searchL3SpineM res.1
    match r with
    | .exhausted => pure none
    | .found w =>
        let raw ← hQuery (wireH 3 0 0 8 (res.1.freeze w).topLeft (res.1.freeze w).topRight)
        pure (some (pkRootOf raw))) := by
  unfold keygenIdeal
  rw [buildL3HeapM_eq_ord]
  simp only [bind_assoc]
  apply congrArg (Bind.bind _); funext res
  apply congrArg (Bind.bind _); funext r
  cases r with
  | exhausted => simp
  | found w =>
    simp only [l3RootM, bind_assoc, pure_bind]
    try rfl

/-! ### Top-level `keygen_execSim` -/

def KG_MAX_CYCLES : Nat := 85830354

/-- What the pilot key generation has done when it reaches the terminal `ecall` at `0x1024`. -/
abbrev KgFinal (t : MachineState) (pk : Option PublicKey) (c : ExecCost) : Prop :=
  t.pc = 0x1024#64 ∧ t.getReg .x5 = 1#64 ∧
  c.cycles ≤ 4 + BL3_MAX_CYCLES + (353 * 32767 + 11) + 166 ∧
  (∃ n, n ≤ 32767 ∧ (pk = none → n = 32767) ∧
    c.blocks = 392638 + 2 * n + (if pk.isSome then 1 else 0) ∧
    c.calls = 390078 + 2 * n + (if pk.isSome then 1 else 0)) ∧
  (pk = none → t.getReg .x10 = 1#64) ∧
  (∀ p, pk = some p → t.getReg .x10 = 0#64 ∧
    readOutput submission.sizes submission.layout .keygen t = p)

/-- After the search: the tail (`exhausted` or `selected` + final hash + PK copy) and its costs. -/
abbrev KgTail (cs : ExecCost) (t : MachineState) (pk : Option PublicKey) (c3 : ExecCost) : Prop :=
  t.pc = 0x1024#64 ∧ t.getReg .x5 = 1#64 ∧
  (pk = none → t.getReg .x10 = 1#64 ∧
    cs = ⟨8 + 89 * 32767, 8 + 353 * 32767, 2 * 32767, 2 * 32767⟩ ∧ c3 = ⟨2, 2, 0, 0⟩) ∧
  (∀ p, pk = some p → t.getReg .x10 = 0#64 ∧
    readOutput submission.sizes submission.layout .keygen t = p ∧
    ∃ n, n ≤ 32767 ∧
      cs = ⟨if n = 0 then 6 else 89 * n + 11, if n = 0 then 6 else 353 * n + 11, 2 * n, 2 * n⟩ ∧
      c3 = ⟨37, 166, 1, 1⟩)

theorem keygen_execSim (sk : SecretKey) :
    ExecSim
      (fun e pk blks calls =>
        e.cycles ≤ KG_MAX_CYCLES ∧ e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        (∃ n, n ≤ 32767 ∧ (pk = none → n = 32767) ∧
          blks = 392638 + 2 * n + (if pk.isSome then 1 else 0) ∧
          calls = 390078 + 2 * n + (if pk.isSome then 1 else 0)) ∧
        (pk = none → e.exit = .failure) ∧
        (∀ p, pk = some p →
          e.exit = .success ∧ readOutput submission.sizes submission.layout .keygen e.state = p))
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (keygenIdeal sk) := by
  set s0 := initialState submission .keygen sk with hs0
  have hcode : CodeAt keygenImage 0x1000#64 CODE_kg_start := codeAt_KG_kg_start
  have htail : CodeAt keygenImage 0x16b4#64 CODE_kg_tail := codeAt_KG_kg_tail
  have hdb : Riscv.dataBase keygenImage = 0x1000000 := by decide +kernel
  have hO := oracle_cycles
  have hs0_pc : s0.pc = 0x1000#64 := by
    unfold s0 initialState inputBuffers
    dsimp only [submission, m167Layout, m167Images, List.foldl]
    rw [MachineState.pc_setReg, pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  have hs0_sp : s0.getReg .x2 = 0x1000000#64 := by
    unfold s0 initialState
    dsimp only [submission, m167Images]
    rw [hdb, MachineState.getReg_setReg_eq (by decide)]
  have hsk : SkSeedInMem s0 (skSeedOf sk) := initialState_keygen_skSeed sk
  -- 1. `li a0, 1` + `j build_search` (`0x1000..0x1004`)
  have hstPre := symRun_reloc kgPreSym kgIndepPre
    (CodeAt.congr' (CodeAt.sub hcode 0 2 (by decide)) (by decide) rfl) s0 hs0_pc (by trivial)
  set u0 := kgPreSym.res.st.toState s0 (kgPreSym.res.pc.eval s0 + (0x1000#64 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = 0x16b4#64 := by
    rw [hu0, SymState.toState_pc]; dsimp only [kgPreSym.res, E.eval]; decide
  have hregPre : RegsPreserved [.x10] s0 u0 := SymState.regsPreserved kgPresPre s0 _
  have hmemPre : ∀ a, u0.getMem a = s0.getMem a := SymState.memEq_of_nil kgMemPre s0 _
<<<<<<< ours
  -- 2. `build_search`: `li a0, 0` + `jal ra, build_l3_heap` (`0x16b4..0x16b8`)
  have hstBs := symRun_reloc kgBsSym kgIndepBs
    (CodeAt.congr' (CodeAt.sub htail 0 1 (by decide)) (by decide) rfl) u0 hu0pc (by trivial)
  set u1 := kgBsSym.res.st.toState u0 (kgBsSym.res.pc.eval u0 + (0x16b4#64 - 0x1000#64)) with hu1
  have hu1pc : u1.pc = 0x16b8#64 := by
    rw [hu1, SymState.toState_pc]; dsimp only [kgBsSym.res, E.eval]; decide
  have hregBs : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved kgPresBs u0 _
  have hmemBs : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil kgMemBs u0 _
  have hu1_10 : u1.getReg .x10 = 0#64 := by rw [hu1, SymState.toState_getReg]; rfl
  have hf_call : fetch keygenImage u1 = some (.base (.JAL .x1 0x1ffe90#21)) := by
    rw [CodeAt.fetch_at htail 1 0xe91ff0ef#32 rfl u1 (by rw [hu1pc]; decide)]; rfl
||||||| base
  have hf_call : fetch keygenImage u0 = some (.base (.JAL .x1 0x000544#21)) := by
    rw [CodeAt.fetch_at hcode 1 0x544000ef#32 rfl u0 hu0pc]; rfl
=======
  have hf_call : fetch keygenImage u0 = some (.base (.JAL .x1 0x000578#21)) := by
    rw [CodeAt.fetch_at hcode 1 0x578000ef#32 rfl u0 hu0pc]; rfl
>>>>>>> theirs
  have hcall := Steps.of_jal_ra hf_call
<<<<<<< ours
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffe90#21) with hu2
  have hu2pc : u2.pc = 0x1028#64 + 0x520#64 := by
    show u1.pc + signExtend21 0x1ffe90#21 = _
    rw [hu1pc]; decide
  have hu2_1 : u2.getReg .x1 = 0x16bc#64 := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
  have hmem02 : ∀ a, u2.getMem a = s0.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemBs, hmemPre]
  -- 3. the ordinary `build_l3_heap(computeRoot = false)`
  have hbl3 := buildL3Heap_spec htLeafCode_KG (skSeedOf sk) false 0x1000000#64
    (by decide) (by decide) (by decide) u2 hu2pc
    (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregBs .x2 (by decide), hregPre .x2 (by decide), hs0_sp])
    (by show u2.getReg .x10 = 0#64
        rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        exact hu1_10)
    ⟨(hmem02 _).trans hsk.1, (hmem02 _).trans hsk.2⟩
  have hrun1 := SimRun.steps_then
    (Steps.of_eq (k' := 4) (c' := 4) ((hstPre.trans hstBs).trans hcall) rfl rfl) hbl3
  rw [keygenIdeal_eq]
||||||| base
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x000544#21) with hu1
  have hu1pc : u1.pc = 0x1028#64 + 0x520#64 := by
    change u0.pc + signExtend21 0x000544#21 = 0x1028#64 + 0x520#64
    rw [hu0pc]; decide
  -- 2. `build_l3_heap(computeRoot = true)`
  have hbl3 := buildL3Heap_spec htLeafCode_KG (skSeedOf sk) true 0x1000000#64
    (by decide) (by decide) (by decide) u1 hu1pc
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregPre .x2 (by decide), hs0_sp])
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; rfl)
    ⟨by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPre]; exact hsk.1,
     by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPre]; exact hsk.2⟩
  have hrun1 := SimRun.steps_then (hstPre.trans hcall) hbl3
  -- 3. Bind `(hp, pkOpt)` -> `kgEp` (`2..8`, copy 16B `HOUT` to `0x20..0x2f`, set `t0=1, a0=0`)
  unfold keygenIdeal
  have hsubEp : CodeAt keygenImage (0x1000#64 + BitVec.ofNat 64 (4 * 2)) kgEp := by
    simpa [kgEp] using CodeAt.sub hcode 2 7 (by decide)
=======
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x000578#21) with hu1
  have hu1pc : u1.pc = 0x105c#64 + 0x520#64 := by
    change u0.pc + signExtend21 0x000578#21 = 0x105c#64 + 0x520#64
    rw [hu0pc]; decide
  -- 2. `build_l3_heap(computeRoot = true)`
  have hbl3 := buildL3Heap_spec htLeafCode_KG (skSeedOf sk) true 0x1000000#64
    (by decide) (by decide) (by decide) u1 hu1pc
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregPre .x2 (by decide), hs0_sp])
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; rfl)
    ⟨by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPre]; exact hsk.1,
     by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPre]; exact hsk.2⟩
  have hrun1 := SimRun.steps_then (hstPre.trans hcall) hbl3
  -- 3. Bind `(hp, pkOpt)` -> `kgEp` (`2..9`, copy 16B `HOUT` to `0x20..0x2f`, set `t0=1, a0=0`)
  unfold keygenIdeal
  have hsubEp : CodeAt keygenImage (0x1000#64 + BitVec.ofNat 64 (4 * 2)) kgEp := by
    simpa [kgEp] using CodeAt.sub hcode 2 8 (by decide)
>>>>>>> theirs
  have hrun2 := hrun1.bind
<<<<<<< ours
    (ideal₂ := fun res => do
      let r ← searchL3SpineM res.1
      match r with
      | .exhausted => pure none
      | .found w =>
          let raw ← hQuery (wireH 3 0 0 8 (res.1.freeze w).topLeft (res.1.freeze w).topRight)
          pure (some (pkRootOf raw)))
    (m₂ := SEARCH_MAX_STEPS + 37)
    (P₂ := fun _ _ c1 t pk c2 => KgFinal t pk (c1.add c2))
    (fun u3 res c1 hP1 _ => by
      obtain ⟨c1', ⟨hu3pc, ⟨hhp, hhpM⟩, _, _, _, _, hcyc3, hblk3, hcal3⟩, _, rfl⟩ := hP1
      have hu3pc' : u3.pc = 0x16bc#64 := by rw [hu3pc, hu2_1]; decide
      have hs := search_spec searchCode_KG res.1 hhpM u3 hu3pc' hhp
      have hb := hs.bind
        (ideal₂ := fun r => match r with
          | .exhausted => pure none
          | .found w => do
              let raw ← hQuery (wireH 3 0 0 8 (res.1.freeze w).topLeft (res.1.freeze w).topRight)
              pure (some (pkRootOf raw)))
        (m₂ := 37)
        (P₂ := fun _ _ cs t pk c3 => KgTail cs t pk c3)
        (fun u4 r cs hP2 _ => by
          obtain ⟨_, h14, h17, h28, _, hex, hfd⟩ := hP2
          cases r with
          | exhausted =>
            obtain ⟨hpc4, h5, _, hcs⟩ := hex rfl
            show SimRun keygenImage u4 (pure none) 37 _
            have hstE := symRun_reloc kgExhSym kgIndepExh
              (CodeAt.congr' (CodeAt.sub htail 33 2 (by decide)) (by decide) rfl) u4 hpc4 (by trivial)
            refine (SimRun.of_steps_val none (Steps.of_eq (k' := 2) (c' := 2) hstE rfl rfl)).conseq
              (by decide) ?_
            rintro t pk c3 ⟨rfl, rfl, rfl⟩ _
            refine ⟨?_, ?_, fun _ => ⟨?_, hcs, rfl⟩, (fun p h => by cases h)⟩
            · rw [SymState.toState_pc]; dsimp only [kgExhSym.res, E.eval]; decide
            · rw [SymState.regsPreserved kgPresExh u4 _ .x5 (by decide), h5]
            · rw [SymState.toState_getReg]; rfl
          | found w =>
            obtain ⟨hpc4, hheap, hheapM, htw, hcs⟩ := hfd w rfl
            show SimRun keygenImage u4 (do
                let raw ← hQuery (wireH 3 0 0 8 (res.1.freeze w).topLeft (res.1.freeze w).topRight)
                pure (some (pkRootOf raw))) 37 _
            have hLn : NodeAt u4 0x50040#64 (res.1.freeze w).topLeft :=
              nodeAt_slot hheap 8 0 (by decide) (by decide) _ (by decide)
            have hYn : NodeAt u4 0x50060#64 (res.1.freeze w).topRight :=
              nodeAt_slot hheap 8 1 (by decide) (by decide) _ (by decide)
            have hLn8 : u4.getMem 0x50048#64 = nodeLo1 (res.1.freeze w).topLeft := by
              have h := hLn.2.1; rwa [show (0x50040#64 + 8#64 : Word) = 0x50048#64 from by decide] at h
            have hYn8 : u4.getMem 0x50068#64 = nodeLo1 (res.1.freeze w).topRight := by
              have h := hYn.2.1; rwa [show (0x50060#64 + 8#64 : Word) = 0x50068#64 from by decide] at h
            -- `selected`: header `0x80003200`, tree word 0, L in a2..a4, Y in a5..a7
            have hoblS : kgSelectSym.res.obligs u4 := by
              dsimp only [Result.obligs, kgSelectSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
              rw [h28]; decide
            have hstS := symRun_reloc kgSelectSym kgIndepSelect
              (CodeAt.congr' (CodeAt.sub htail 41 8 (by decide)) (by decide) rfl) u4 hpc4 hoblS
            set u5 := kgSelectSym.res.st.toState u4
              (kgSelectSym.res.pc.eval u4 + ((0x1740#64 + 24#64) - 0x1000#64)) with hu5
            have hu5pc : u5.pc = 0x1778#64 := by
              rw [hu5, SymState.toState_pc]; dsimp only [kgSelectSym.res, E.eval]; decide
            have hreg5 : RegsPreserved [.x10, .x11, .x12, .x13, .x15, .x16] u4 u5 :=
              SymState.regsPreserved kgPresSelect u4 _
            have hmem5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil kgMemSelect u4 _
            have hf_m : fetch keygenImage u5 = some (.base (.JAL .x1 0x1ff8e4#21)) := by
              rw [CodeAt.fetch_at htail 49 0x8e5ff0ef#32 rfl u5 (by rw [hu5pc]; decide)]; rfl
            have hcallM := Steps.of_jal_ra hf_m
            set u6 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 0x1ff8e4#21) with hu6
            have hu6pc : u6.pc = 0x1028#64 + 0x34#64 := by
              show u5.pc + signExtend21 0x1ff8e4#21 = _
              rw [hu5pc]; decide
            have hr6 : ∀ r : Reg, r ≠ .x1 → u6.getReg r = u5.getReg r := fun r hr => by
              rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
            have hmerge := hashMergeM_spec htLeafCode_KG.hmm u6 hu6pc KIND_H_HT 3 0 0 8
              (res.1.freeze w).topLeft (res.1.freeze w).topRight
              (by rw [hr6 .x10 (by decide), hu5, SymState.toState_getReg]
                  dsimp only [kgSelectSym.res, RegFile.get, E.eval]; decide)
              (by rw [hr6 .x11 (by decide), hu5, SymState.toState_getReg]; rfl)
              (by rw [hr6 .x12 (by decide), hu5, SymState.toState_getReg]
                  dsimp only [kgSelectSym.res, RegFile.get, E.eval, BinOp.eval]
                  simp only [h28, BitVec.reduceAdd]; exact hLn.1)
              (by rw [hr6 .x13 (by decide), hu5, SymState.toState_getReg]
                  dsimp only [kgSelectSym.res, RegFile.get, E.eval, BinOp.eval]
                  simp only [h28, BitVec.reduceAdd]; exact hLn8)
              (by rw [hr6 .x14 (by decide), hreg5 .x14 (by decide), h14,
                    merkle_hiBit_zero hheapM.topLeft_inMerkle])
              (by rw [hr6 .x15 (by decide), hu5, SymState.toState_getReg]
                  dsimp only [kgSelectSym.res, RegFile.get, E.eval, BinOp.eval]
                  simp only [h28, BitVec.reduceAdd]; exact hYn.1)
              (by rw [hr6 .x16 (by decide), hu5, SymState.toState_getReg]
                  dsimp only [kgSelectSym.res, RegFile.get, E.eval, BinOp.eval]
                  simp only [h28, BitVec.reduceAdd]; exact hYn8)
              (by rw [hr6 .x17 (by decide), hreg5 .x17 (by decide), h17,
                    merkle_hiBit_zero hheapM.topRight_inMerkle])
            have hrunM := SimRun.steps_then
              (Steps.of_eq (k' := 9) (c' := 9) (hstS.trans hcallM) rfl rfl) hmerge
            -- return to `0x177c`: `j after_build`, then the accepted PK copy (`0x1008..0x1020`)
            have hb3 := hrunM.bind (ideal₂ := fun raw => pure (some (pkRootOf raw))) (m₂ := 8)
              (P₂ := fun _ raw _ t pk c4 =>
                t.pc = 0x1024#64 ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
                pk = some (pkRootOf raw) ∧
                readOutput submission.sizes submission.layout .keygen t = pkRootOf raw ∧
                c4 = ⟨8, 8, 0, 0⟩)
              (fun u7 raw c7 hP7 _ => by
                obtain ⟨c7', ⟨hu7pc, ho0, ho8, _, _, _, _, rfl⟩, _, rfl⟩ := hP7
                have hu7pc' : u7.pc = 0x177c#64 := by
                  rw [hu7pc, hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu5pc]
                  decide
                have hstJ := symRun_reloc kgJmpSym kgIndepJmp
                  (CodeAt.congr' (CodeAt.sub htail 50 1 (by decide)) (by decide) rfl) u7 hu7pc' (by trivial)
                set u8 := kgJmpSym.res.st.toState u7 (kgJmpSym.res.pc.eval u7 + (0x177c#64 - 0x1000#64)) with hu8
                have hu8pc : u8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
                  rw [hu8, SymState.toState_pc]; dsimp only [kgJmpSym.res, E.eval]; decide
                have hmem8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil kgMemJmp u7 _
                have hsubEp : CodeAt keygenImage (0x1000#64 + BitVec.ofNat 64 (4 * 2)) kgEp :=
                  CodeAt.congr' (CodeAt.sub hcode 2 7 (by decide)) rfl rfl
                have hstEp := symRun_reloc kgEpSym kgIndepEp hsubEp u8 hu8pc (by trivial)
                set t := kgEpSym.res.st.toState u8
                  (kgEpSym.res.pc.eval u8 + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with ht
                have htpc : t.pc = 0x1024#64 := by
                  rw [ht, SymState.toState_pc]; dsimp only [kgEpSym.res, E.eval]; decide
                have ht5 : t.getReg .x5 = 1#64 := by rw [ht, SymState.toState_getReg]; rfl
                have ht10 : t.getReg .x10 = 0#64 := by rw [ht, SymState.toState_getReg]; rfl
                have ht_pk0 : t.getMem 0x20#64 = raw.extractLsb' 0 64 := by
                  rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
                  simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]
                  exact (hmem8 _).trans ho0
                have ht_pk8 : t.getMem 0x28#64 = raw.extractLsb' 64 64 := by
                  rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
                  simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]
                  exact (hmem8 _).trans ho8
                have hread : readOutput submission.sizes submission.layout .keygen t = pkRootOf raw := by
                  change readBuffer t (0x20#64).toNat (8 * 2) = pkRootOf raw
                  rw [readBuffer_eq_packWords t 0x20#64 2 (by decide) (by decide)]
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  rw [BitVec.getLsbD_cast]
                  by_cases h64 : i < 64
                  · have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 0 < 2)
                    have hbit := congrArg (fun w : Word => w.getLsbD i) hw
                    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and,
                      Nat.mul_zero, Nat.zero_add, show (0x20#64 : Word) + BitVec.ofNat 64 0 = 0x20#64 from by decide, ht_pk0] at hbit
                    simpa [pkRootOf, hi, h64] using hbit
                  · have hlt64 : i - 64 < 64 := by omega
                    have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 1 < 2)
                    have hbit := congrArg (fun w : Word => w.getLsbD (i - 64)) hw
                    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and,
                      show 64 * 1 + (i - 64) = i by omega,
                      show (0x20#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x28#64 from by decide, ht_pk8] at hbit
                    simpa [pkRootOf, hi, h64, show 64 + (i - 64) = i by omega] using hbit
                refine (SimRun.of_steps_val (some (pkRootOf raw))
                  (Steps.of_eq (k' := 8) (c' := 8) (hstJ.trans hstEp) rfl rfl)).conseq le_rfl ?_
                rintro v pk c4 ⟨rfl, rfl, rfl⟩ _
                exact ⟨htpc, ht5, ht10, rfl, hread, rfl⟩)
            refine hb3.conseq (by decide) ?_
            rintro t pk c3 ⟨u7, raw, c7, c8, ⟨c7', ⟨_, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
              ⟨htpc, ht5, ht10, rfl, hread, rfl⟩, _, rfl⟩ _
            refine ⟨htpc, ht5, (fun h => by cases h), fun p hp => ?_⟩
            cases hp
            refine ⟨ht10, hread, w.tweak, by omega, hcs, ?_⟩
            simp only [ExecCost.add_mk]
            try exact ExecCost.mk_eq_mk (by omega) (by omega) (by omega) (by omega))
      refine hb.conseq (by unfold SEARCH_MAX_STEPS; omega) ?_
      rintro t pk c2 ⟨u4, r, cs, c3, _, _, ⟨htpc, ht5, hnone, hsome⟩, _, rfl⟩ _
      have hblk : c1'.blocks = 392638 := by simpa using hblk3
      have hcal : c1'.calls = 390078 := by simpa using hcal3
      cases pk with
      | none =>
        obtain ⟨h10, hcs, hc3⟩ := hnone rfl
        subst hcs hc3
        refine ⟨htpc, ht5, ?_, ⟨32767, le_rfl, fun _ => rfl, ?_, ?_⟩, fun _ => h10, (fun p h => by cases h)⟩
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [ExecCost.add, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
      | some p =>
        obtain ⟨h10, hread, n, hn, hcs, hc3⟩ := hsome p rfl
        subst hcs hc3
        refine ⟨htpc, ht5, ?_, ⟨n, hn, (fun h => by cases h), ?_, ?_⟩, (fun h => by cases h),
          (fun p' h => by cases h; exact ⟨h10, hread⟩)⟩
        · simp only [ExecCost.add]; split_ifs <;> omega
        · simp only [ExecCost.add, Option.isSome_some, ↓reduceIte]; omega
        · simp only [ExecCost.add, Option.isSome_some, ↓reduceIte]; omega)
  -- 4. halt at `0x1024`
||||||| base
    (ideal₂ := fun res => pure (pkRootOf (res.2.getD 0)))
    (m₂ := 7)
    (P₂ := fun _ res _ t pk c2 =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 9) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      readOutput submission.sizes submission.layout .keygen t = pk ∧
      c2 = ⟨7, 7, 0, 0⟩)
    (fun u2 res _ hP1 _ => by
      obtain ⟨c1', ⟨hu2pc, _, hout, _, _, _, _, _, _⟩, _, rfl⟩ := hP1
      have hu2pc' : u2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
        rw [hu2pc, hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc]; decide
      have hstEp := symRun_reloc kgEpSym kgIndepEp hsubEp u2 hu2pc'
        (by dsimp only [Result.obligs, kgEpSym.res, Oblig.all])
      set t := kgEpSym.res.st.toState u2 (kgEpSym.res.pc.eval u2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with ht
      have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 9) := by
        rw [ht, SymState.toState_pc]; dsimp only [kgEpSym.res, E.eval]; decide
      have ht5 : t.getReg .x5 = 1#64 := by rw [ht, SymState.toState_getReg]; rfl
      have ht10 : t.getReg .x10 = 0#64 := by rw [ht, SymState.toState_getReg]; rfl
      obtain ⟨pk, hpk, ho0, ho8, _, _⟩ := hout rfl
      have ht_pk0 : t.getMem 0x20#64 = pk.extractLsb' 0 64 := by
        rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]; exact ho0
      have ht_pk8 : t.getMem 0x28#64 = pk.extractLsb' 64 64 := by
        rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]; exact ho8
      have hread : readOutput submission.sizes submission.layout .keygen t = pkRootOf (res.2.getD 0) := by
        rw [hpk]; dsimp only [Option.getD]
        change readBuffer t (0x20#64).toNat (8 * 2) = pkRootOf pk
        rw [readBuffer_eq_packWords t 0x20#64 2 (by decide) (by decide)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_cast]
        by_cases h64 : i < 64
        · have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 0 < 2)
          have hbit := congrArg (fun w : Word => w.getLsbD i) hw
          simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and,
            Nat.mul_zero, Nat.zero_add, show (0x20#64 : Word) + BitVec.ofNat 64 0 = 0x20#64 from by decide, ht_pk0] at hbit
          simpa [pkRootOf, hi, h64] using hbit
        · have hlt64 : i - 64 < 64 := by omega
          have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 1 < 2)
          have hbit := congrArg (fun w : Word => w.getLsbD (i - 64)) hw
          simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and,
            show 64 * 1 + (i - 64) = i by omega,
            show (0x20#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x28#64 from by decide, ht_pk8] at hbit
          simpa [pkRootOf, hi, h64, show 64 + (i - 64) = i by omega] using hbit
      refine (SimRun.of_steps_val (pkRootOf (res.2.getD 0)) (Steps.of_eq hstEp rfl rfl)).conseq le_rfl ?_
      rintro v out c2 ⟨rfl, rfl, rfl⟩ _
      exact ⟨htpc, ht5, ht10, hread, rfl⟩)
  -- 4. Halt at `0x1024` (`ecall` with `t0 = 1, a0 = 0`)
=======
    (ideal₂ := fun res => pure (pkRootOf (res.2.getD 0)))
    (m₂ := 8)
    (P₂ := fun _ res _ t pk c2 =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      readOutput submission.sizes submission.layout .keygen t = pk ∧
      c2 = ⟨8, 8, 0, 0⟩)
    (fun u2 res _ hP1 _ => by
      obtain ⟨c1', ⟨hu2pc, _, hout, _, _, _, _, _, _⟩, _, rfl⟩ := hP1
      have hu2pc' : u2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
        rw [hu2pc, hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc]; decide
      have hstEp := symRun_reloc kgEpSym kgIndepEp hsubEp u2 hu2pc'
        (by dsimp only [Result.obligs, kgEpSym.res, Oblig.all])
      set t := kgEpSym.res.st.toState u2 (kgEpSym.res.pc.eval u2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with ht
      have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 10) := by
        rw [ht, SymState.toState_pc]; dsimp only [kgEpSym.res, E.eval]; decide
      have ht5 : t.getReg .x5 = 1#64 := by rw [ht, SymState.toState_getReg]; rfl
      have ht10 : t.getReg .x10 = 0#64 := by rw [ht, SymState.toState_getReg]; rfl
      obtain ⟨pk, hpk, ho0, ho8, _, _⟩ := hout rfl
      have ht_pk0 : t.getMem 0x20#64 = pk.extractLsb' 0 64 := by
        rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]; exact ho0
      have ht_pk8 : t.getMem 0x28#64 = pk.extractLsb' 64 64 := by
        rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]; exact ho8
      have hread : readOutput submission.sizes submission.layout .keygen t = pkRootOf (res.2.getD 0) := by
        rw [hpk]; dsimp only [Option.getD]
        change readBuffer t (0x20#64).toNat (8 * 2) = pkRootOf pk
        rw [readBuffer_eq_packWords t 0x20#64 2 (by decide) (by decide)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_cast]
        by_cases h64 : i < 64
        · have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 0 < 2)
          have hbit := congrArg (fun w : Word => w.getLsbD i) hw
          simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and,
            Nat.mul_zero, Nat.zero_add, show (0x20#64 : Word) + BitVec.ofNat 64 0 = 0x20#64 from by decide, ht_pk0] at hbit
          simpa [pkRootOf, hi, h64] using hbit
        · have hlt64 : i - 64 < 64 := by omega
          have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 1 < 2)
          have hbit := congrArg (fun w : Word => w.getLsbD (i - 64)) hw
          simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and,
            show 64 * 1 + (i - 64) = i by omega,
            show (0x20#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x28#64 from by decide, ht_pk8] at hbit
          simpa [pkRootOf, hi, h64, show 64 + (i - 64) = i by omega] using hbit
      refine (SimRun.of_steps_val (pkRootOf (res.2.getD 0)) (Steps.of_eq hstEp rfl rfl)).conseq le_rfl ?_
      rintro v out c2 ⟨rfl, rfl, rfl⟩ _
      exact ⟨htpc, ht5, ht10, hread, rfl⟩)
  -- 4. Halt at `0x1028` (`ecall` with `t0 = 1, a0 = 0`)
>>>>>>> theirs
  exact hrun2.halt
    (by unfold SEARCH_MAX_STEPS BL3_MAX_STEPS BL3_LEAF_STEPS CYCLE_LIMIT; omega)
    (by
      rintro t pk c ⟨u3, res, c1, c2, _, _, ⟨htpc, ht5, hcyc, ⟨n, hn, hnone, hblk, hcal⟩, h10n, h10s⟩, _, rfl⟩ _
      have hf : fetch keygenImage t = some (.base .ECALL) := by
<<<<<<< ours
        rw [CodeAt.fetch_at hcode 9 0x00000073#32 rfl t htpc, decode_ecall]
      have hcyc' : (c1.add c2).cycles + 1 ≤ KG_MAX_CYCLES := by
        unfold KG_MAX_CYCLES; unfold BL3_MAX_CYCLES BL3_LEAF_CYCLES at hcyc; rw [hO] at hcyc; omega
      refine ⟨hf, ht5, hcyc', lt_of_le_of_lt hcyc' (by unfold KG_MAX_CYCLES CYCLE_LIMIT; decide), rfl,
        ⟨n, hn, hnone, hblk, hcal⟩, fun hpk => by simp [h10n hpk], fun p hpk => ?_⟩
      obtain ⟨h10, hread⟩ := h10s p hpk
      exact ⟨by simp [h10], hread⟩)
||||||| base
        rw [CodeAt.fetch_at hcode 9 0x00000073#32 rfl t htpc, decode_ecall]
      refine ⟨hf, ht5, ?_, hread, ?_, ?_, ?_, ?_⟩
      · simp [ht10]
      · simp [ExecCost.add, hblk1, KEYGEN_COMPS]
      · dsimp only [ExecCost.add, kgPreSym.res, BL3_MAX_CYCLES, BL3_LEAF_CYCLES,
          ORACLE_QUERY_RISCV_CYCLES, CYCLE_LIMIT] at hcyc1 ⊢
        omega
      · simp [ExecCost.add, hblk1, KEYGEN_COMPS]
      · simp [ExecCost.add, hcal1, KEYGEN_CALLS])
=======
        rw [CodeAt.fetch_at hcode 10 0x00000073#32 rfl t htpc, decode_ecall]
      refine ⟨hf, ht5, ?_, hread, ?_, ?_, ?_, ?_⟩
      · simp [ht10]
      · simp [ExecCost.add, hblk1, KEYGEN_COMPS]
      · dsimp only [ExecCost.add, kgPreSym.res, BL3_MAX_CYCLES, BL3_LEAF_CYCLES,
          ORACLE_QUERY_RISCV_CYCLES, CYCLE_LIMIT] at hcyc1 ⊢
        omega
      · simp [ExecCost.add, hblk1, KEYGEN_COMPS]
      · simp [ExecCost.add, hcal1, KEYGEN_CALLS])
>>>>>>> theirs

/-! ### Exported keygen wrapper lemmas -/

private theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    hashCalls h (sub.run prog inp) =
      hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

private theorem allQueriesBounded_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog)
    (hb : AllQueriesBounded (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run; exact allQueriesBounded_bind' hb (fun _ => trivial)

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).output = evalWithAnswerFn h (keygenIdeal sk) := by
  have h1 := eval_run_output submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  have hsim := (keygen_execSim sk).eval h
  have hnone := hsim.2.2.2.2.1
  have hsome := hsim.2.2.2.2.2
  clear hsim
  rw [h1]
  clear h1
  rcases Option.eq_none_or_eq_some (evalWithAnswerFn h (keygenIdeal sk)) with hk | ⟨p, hk⟩
  · have hex := hnone hk
    clear hnone hsome
    simp [hk, hex]
    rfl
  · obtain ⟨hex, hread⟩ := hsome p hk
    clear hnone hsome
    simp [hk, hex, hread]
    rfl

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions = compBlocks h (keygenIdeal sk) := by
  have h1 := eval_run_compressions submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1.trans ((keygen_execSim sk).eval h).2.2.1

theorem keygen_compBlocks (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions = compBlocks h (keygenIdeal sk) :=
  keygen_compressions h sk

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    hashCalls h (submission.run .keygen sk) = hashCalls h (keygenIdeal sk) := by
  have h1 := hashCalls_run submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1.trans ((keygen_execSim sk).hashCalls_eq h)

/-- The stopped ledger: `n` nonzero search trials (`n = 32,767` iff the search was exhausted). -/
theorem keygen_ledger (h : Hash) (sk : SecretKey) :
    ∃ n, n ≤ 32767 ∧ (evalWithAnswerFn h (keygenIdeal sk) = none → n = 32767) ∧
      compBlocks h (keygenIdeal sk) =
        392638 + 2 * n + (if (evalWithAnswerFn h (keygenIdeal sk)).isSome then 1 else 0) ∧
      hashCalls h (keygenIdeal sk) =
        390078 + 2 * n + (if (evalWithAnswerFn h (keygenIdeal sk)).isSome then 1 else 0) :=
  ((keygen_execSim sk).eval h).2.2.2.1

theorem keygen_cycles (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  have h1 := eval_run_cycles submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((keygen_execSim sk).eval h).2.1

theorem keygen_cycles_le (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles ≤ KG_MAX_CYCLES := by
  have h1 := eval_run_cycles submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((keygen_execSim sk).eval h).1

theorem keygen_bounded (sk : SecretKey) : AllQueriesBounded (submission.run .keygen sk) := by
  apply allQueriesBounded_run submission .keygen sk
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg]
  exact (keygen_execSim sk).allQueriesBounded (keygenIdeal_bounded sk)

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    let e := evalWithAnswerFn h (Riscv.execute (submission.image .keygen) CYCLE_LIMIT
      (initialState submission .keygen sk))
    e.exit ≠ .unfinished ∧
    (e.exit = .success ↔ (evalWithAnswerFn h (keygenIdeal sk)).isSome) := by
  have himg : submission.image .keygen = keygenImage := rfl
  dsimp only; rw [himg]
  obtain ⟨_, _, _, _, hnone, hsome⟩ := (keygen_execSim sk).eval h
  rcases Option.eq_none_or_eq_some (evalWithAnswerFn h (keygenIdeal sk)) with hk | ⟨p, hk⟩
  · rw [hk, hnone hk]; simp
  · rw [hk, (hsome p hk).1]; simp

end ShrincsGolfCandidate.M167_2832.Machine.KeygenProof
