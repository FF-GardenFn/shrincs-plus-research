import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
import ShrincsGolfCandidate.F5_2871.Wire

/-!
# F5_2871 RV64IM Verification Framework and Core Leaf Subroutine Library (`Base.lean`)

Provides:
1. `qBlocks`, `ExecCost`, `ExecSim`, `SimRun` exact query-for-query lockstep bisimulation
   (including `ExecSim.allQueriesBounded`, `ExecSim.hashCalls_eq`, `SimRun.halt`, `SimRun.then_steps_var`).
2. PC-independent code relocation (`CodeAt`, `pcIndep`, `symRun_reloc`, `pathRun_reloc`,
   `Steps.of_ret`, `Steps.of_jal_ra`, direct sub-word steppers).
3. Frame predicates (`RegsPreserved`, `MemEqOutside`), `writeHash` frame, `readBuffer` ↔ `Requests.packWords`
   ↔ `qBlock1`/`qBlock6`, and `writeBytesAsWords` ↔ `initialState` loading bridges.
4. `RodataAt` invariant for the 1200-byte legacy data at `DATA_BASE = 0xfffb50` (`HT_PARAMS`,
   `BGS_CONSTS`, `SHAPE_META`, `SW_BASE`).
5. Core shared leaf subroutine specifications (proved once via `CodeAt` and reused across
   `keygenImage`, `signImage`, and `verifyImage`):
   - `houtNodeC_spec`, `houtNodeM_spec`
   - `hashMergeC_spec`, `hashMergeM_spec`
   - `runChainC_spec` (unified for `bgsGuardChainF`, `bgsEdgeChainF`, `wotsChainF`)
   - `loadLeBytes_spec`, `storeLeBytes_spec`.

Derived from submission ecf9306b's file of the same name (Apache 2.0), with FF-GardenFn's dense-label change
(submissions 8e750bc8 and c25fe452). Changed for the dense layer labels:
`htParamField` names the new words of each `HT_PARAMS` row (fields 4 to 9: `T*C` low and high, count base, split
base, count descriptor stride, `u0 | m << 32`; field 11 `htP`), with `denseCountBase`, `denseSplitBase` read off the
generated layout (`AutoLayout.DENSE_COUNT_BASE_l`, `DENSE_SPLIT_BASE_l`); new loader facts for the images' data
(data = tables ++ zero bytes ++ the 1200 original data bytes, still at `DATA_BASE = 0xfffb50`; the loader's `sp` is the
image data base `IMAGE_DATA_BASE`; the entry shims set `sp = DATA_BASE` before the original code runs). Every layout
number comes from the generated names (`DENSE_LO`, `DENSE_HI`, `DENSE_TABLES_BYTES`, `DENSE_GAP_BYTES` below).

Changed from submission ecd2db1d: set field 8 to the 32-byte descriptor stride and place the folded tables below the 256-byte stack room.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Hash Counting, Exact Lockstep Simulation, and `SimRun`
    ============================================================================ -/

abbrev qQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

def qBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.blocks + next (h q)) p

@[simp] theorem qBlocks_pure {α : Type} (h : Hash) (a : α) : qBlocks h (pure a) = 0 := rfl

theorem qBlocks_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    qBlocks h (p >>= k) = qBlocks h p + qBlocks h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [qBlocks]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change q.blocks + qBlocks h (f (h q) >>= k) =
      (q.blocks + qBlocks h (f (h q))) + qBlocks h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

@[simp] theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    Spec.hashCalls h (pure a) = 0 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    Spec.hashCalls h (p >>= k) = Spec.hashCalls h p + Spec.hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [Spec.hashCalls]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + Spec.hashCalls h (f (h q) >>= k) =
      (1 + Spec.hashCalls h (f (h q))) + Spec.hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

@[simp] theorem hashCalls_qQuery (h : Hash) (q : Query) : Spec.hashCalls h (qQuery q) = 1 := rfl
@[simp] theorem qBlocks_qQuery (h : Hash) (q : Query) : qBlocks h (qQuery q) = q.blocks := rfl

@[simp] theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    Spec.hashCalls h (f <$> p) = Spec.hashCalls h p := by
  rw [map_eq_bind_pure_comp, hashCalls_bind]; simp

@[simp] theorem qBlocks_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    qBlocks h (f <$> p) = qBlocks h p := by
  rw [map_eq_bind_pure_comp, qBlocks_bind]; simp

structure ExecCost where
  steps  : Nat
  cycles : Nat
  blocks : Nat
  calls  : Nat
  deriving DecidableEq, Repr

def ExecCost.zero : ExecCost := ⟨0, 0, 0, 0⟩

def ExecCost.add (a b : ExecCost) : ExecCost :=
  ⟨a.steps + b.steps, a.cycles + b.cycles, a.blocks + b.blocks, a.calls + b.calls⟩

@[simp] theorem ExecCost.add_zero (a : ExecCost) : a.add .zero = a := by
  cases a; simp [ExecCost.add, ExecCost.zero]

@[simp] theorem ExecCost.zero_add (a : ExecCost) : ExecCost.zero.add a = a := by
  cases a; simp [ExecCost.add, ExecCost.zero]

theorem ExecCost.add_assoc (a b c : ExecCost) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp [ExecCost.add, Nat.add_assoc]

inductive ExecSim {β : Type} :
    (Execution → β → Nat → Nat → Prop) →
    OracleComp HashSpec Execution → OracleComp HashSpec β → Prop where
  | pure {R} {e : Execution} {b : β} (h : R e b 0 0) :
      ExecSim R (pure e) (pure b)
  | query_bind {R} {q : Query}
      {f : BitVec 256 → OracleComp HashSpec Execution}
      {g : BitVec 256 → OracleComp HashSpec β}
      (h : ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a)) :
      ExecSim R (HashSpec.query q >>= f) (HashSpec.query q >>= g)

theorem ExecSim.conseq {β : Type} {R R' : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (h : ExecSim R exec ideal)
    (himp : ∀ e b blks calls, R e b blks calls → R' e b blks calls) :
    ExecSim R' exec ideal := by
  induction h generalizing R' with
  | pure hab => exact .pure (himp _ _ _ _ hab)
  | query_bind _ ih =>
    exact .query_bind fun a => ih a (fun e b blks calls hr => himp e b _ _ hr)

theorem ExecSim.map_left {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (f : Execution → Execution)
    (h : ExecSim (fun e b blks calls => R (f e) b blks calls) exec ideal) :
    ExecSim R (f <$> exec) ideal := by
  have aux : ∀ {S : Execution → β → Nat → Nat → Prop} {p₁ p₂},
      ExecSim S p₁ p₂ →
      ∀ (R' : Execution → β → Nat → Nat → Prop),
        (∀ e b blks calls, S e b blks calls → R' (f e) b blks calls) →
        ExecSim R' (f <$> p₁) p₂ := by
    intro S p₁ p₂ hsim
    induction hsim with
    | pure hab =>
      intro R' himp
      simpa [map_pure] using ExecSim.pure (himp _ _ _ _ hab)
    | @query_bind S' q k₁ k₂ _ ih =>
      intro R' himp
      rw [map_bind]
      exact .query_bind fun a => ih a _ (fun e b blks calls hr => himp e b _ _ hr)
  exact aux h R (fun _ _ _ _ hr => hr)

theorem ExecSim.eval {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) :
    R (evalWithAnswerFn h exec) (evalWithAnswerFn h ideal)
      (qBlocks h ideal) (Spec.hashCalls h ideal) := by
  induction hsim with
  | pure hab => simpa [qBlocks, Spec.hashCalls] using hab
  | @query_bind R' q f g _ ih =>
    have hq := ih (h q)
    simp only [evalWithAnswerFn_bind]
    have hb : qBlocks h (HashSpec.query q >>= g) = q.blocks + qBlocks h (g (h q)) := rfl
    have hc : Spec.hashCalls h (HashSpec.query q >>= g) = 1 + Spec.hashCalls h (g (h q)) := rfl
    rw [hb, hc]
    exact hq

theorem ExecSim.qBlocks_eq {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) :
    qBlocks h exec = qBlocks h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind R' q f g _ ih =>
    change q.blocks + qBlocks h (f (h q)) = q.blocks + qBlocks h (g (h q))
    rw [ih (h q)]

theorem ExecSim.hashCalls_eq {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) :
    Spec.hashCalls h exec = Spec.hashCalls h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind R' q f g _ ih =>
    change 1 + Spec.hashCalls h (f (h q)) = 1 + Spec.hashCalls h (g (h q))
    rw [ih (h q)]

theorem ExecSim.allQueriesBounded {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (hb : AllQueriesBounded ideal) :
    AllQueriesBounded exec := by
  induction hsim with
  | pure _ => exact trivial
  | @query_bind _ q _ _ _ ih => exact ⟨hb.1, fun v => ih v (hb.2 v)⟩

theorem execute_halt {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := if s.getReg .x10 = 0 then .success else .failure,
             state := s, cycles := 1, compressions := 0 } := by
  simp [Riscv.execute, hf, ht0]

def SimRun (image : Image) (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α)
    (maxSteps : Nat) (Post : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ (fuel : Nat), maxSteps ≤ fuel →
    ∀ {β : Type} (cont : α → OracleComp HashSpec β) (R : Execution → β → Nat → Nat → Prop),
      (∀ t a c, Post t a c → c.steps ≤ maxSteps →
        ExecSim (fun e b tailBlks tailCalls =>
          R (e.charge c.cycles c.blocks) b (c.blocks + tailBlks) (c.calls + tailCalls))
          (Riscv.execute image (fuel - c.steps) t) (cont a)) →
      ExecSim R (Riscv.execute image fuel s) (ideal >>= cont)

theorem SimRun.conseq {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
    {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (h : SimRun image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
    SimRun image s ideal m₂ P₂ := by
  intro fuel hfuel β cont R hcont
  apply h fuel (Nat.le_trans hm hfuel) cont R
  intro t a c hp hst
  exact hcont t a c (himp t a c hp hst) (Nat.le_trans hst hm)

theorem SimRun.of_steps {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : Steps image s k cyc t) :
    SimRun image s (pure ()) k (fun t' _ c => t' = t ∧ c = ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  have hfk : fuel - k + k = fuel := Nat.sub_add_cancel hfuel
  rw [← hfk, h.execute (fuel - k), pure_bind]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont t () ⟨k, cyc, 0, 0⟩ ⟨rfl, rfl⟩ le_rfl
  simpa using hc

theorem SimRun.of_steps_val {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (h : Steps image s k cyc t) :
    SimRun image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  have hfk : fuel - k + k = fuel := Nat.sub_add_cancel hfuel
  rw [← hfk, h.execute (fuel - k), pure_bind]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont t val ⟨k, cyc, 0, 0⟩ ⟨rfl, rfl, rfl⟩ le_rfl
  simpa using hc

theorem SimRun.of_hash {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = q) :
    SimRun image s (qQuery q) 1
      (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) := by
  intro fuel hfuel β cont R hcont
  have hfk : fuel - 1 + 1 = fuel := Nat.sub_add_cancel hfuel
  rw [← hfk, execute_hash (fuel - 1) hf ht0 hv, hq]
  apply ExecSim.query_bind
  intro a
  apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)
  exact hcont (writeHash s a) a ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩
    ⟨rfl, rfl⟩ le_rfl

theorem SimRun.bind {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro t a c₁ hp₁ hst₁
  apply h₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro u b c₂ hp₂ hst₂
  have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g tailBlks tailCalls hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

theorem SimRun.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t) (hr : SimRun image t ideal m P) :
    SimRun image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') := by
  intro fuel hfuel β cont R hcont
  have hfk : (fuel - k) + k = fuel := by omega
  rw [← hfk, hs.execute (fuel - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  apply hr (fuel - k) (by omega) cont (fun e b blks calls => R (e.charge cyc 0) b blks calls)
  intro u a c' hp' hst'
  have hc := hcont u a ((ExecCost.mk k cyc 0 0).add c') ⟨c', hp', hst', rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.zero_add] using h

theorem SimRun.then_steps {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {f : MachineState → MachineState}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → Steps image t k cyc (f t)) :
    SimRun image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  have hst := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont (f t) a (c₁.add ⟨k, cyc, 0, 0⟩) ⟨t, c₁, hp₁, hst₁, rfl, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

theorem SimRun.then_steps_var {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ Steps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SimRun image s ideal (m + M) Q := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  obtain ⟨k, cyc, u, hk, hst, hq⟩ := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont u a (c₁.add ⟨k, cyc, 0, 0⟩) hq (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

theorem SimRun.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  intro fuel hfuel γ cont R hcont
  rw [map_eq_bind_pure_comp, bind_assoc]
  apply h fuel hfuel (fun a => cont (f a)) R
  intro t a c hp hst
  exact hcont t (f a) c ⟨a, hp, rfl⟩ hst

theorem SimRun.halt {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hhalt : ∀ t a c, P t a c → c.steps ≤ m →
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      R { exit := if t.getReg .x10 = 0 then .success else .failure,
          state := t,
          cycles := c.cycles + 1,
          compressions := c.blocks } a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  have hb : ideal >>= pure = ideal := bind_pure ideal
  rw [← hb]
  apply hrun fuel (by omega) pure R
  intro t a c hp hst
  obtain ⟨hf, ht0, hr⟩ := hhalt t a c hp hst
  have hfk : (fuel - c.steps - 1) + 1 = fuel - c.steps := by omega
  rw [← hfk, execute_halt (fuel - c.steps - 1) hf ht0]
  apply ExecSim.pure
  simpa [Execution.charge, Nat.add_zero] using hr

/-! ============================================================================
    SECTION 2: PC-Independent Relocation and Single-Instruction Steppers
    ============================================================================ -/

theorem CodeAt.of_take {image : Image} {pc : Word} {code : List (BitVec 32)}
    (h1 : 0x1000 ≤ pc.toNat) (h2 : pc.toNat % 4 = 0)
    (h3 : pc.toNat + 4 * code.length < 2 ^ 64)
    (h4 : (image.code.drop ((pc.toNat - 0x1000) / 4)).take code.length = code) :
    CodeAt image pc code :=
  ⟨h1, h2, h3, h4 ▸ List.take_prefix _ _⟩

theorem CodeAt.self (code : List (BitVec 32)) (h : 0x1000 + 4 * code.length < 2 ^ 64) :
    CodeAt ⟨code, []⟩ 0x1000#64 code :=
  ⟨by decide, by decide, by simpa using h, by simp⟩

theorem CodeAt.sub {image : Image} {base : Word} {code : List (BitVec 32)}
    (h : CodeAt image base code) (idx len : Nat) (hlen : idx + len ≤ code.length) :
    CodeAt image (base + BitVec.ofNat 64 (4 * idx)) ((code.drop idx).take len) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsubLen : ((code.drop idx).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  have hpc : (base + BitVec.ofNat 64 (4 * idx)).toNat = base.toNat + 4 * idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h4i : 4 * idx < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h4i]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, by omega, by rw [hsubLen]; omega, ?_⟩
  rw [hpc, show (base.toNat + 4 * idx - 0x1000) / 4 = (base.toNat - 0x1000) / 4 + idx by omega,
    ← List.drop_drop]
  obtain ⟨tail, htail⟩ := h4
  rw [← htail, List.drop_append_of_le_length (by omega)]
  exact (List.take_prefix len (code.drop idx)).trans (List.prefix_append _ _)

theorem CodeAt.fetch_at {image : Image} {base : Word} {code : List (BitVec 32)}
    (h : CodeAt image base code) (idx : Nat) (w : BitVec 32)
    (hw : code[idx]? = some w) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    fetch image s = decodeInstruction w := by
  have hidx : idx < code.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hw
    cases hw
  have hsub := CodeAt.sub h idx 1 (by omega)
  have htake : (code.drop idx).take 1 = [w] := by
    have hget : code[idx] = w := by
      rw [List.getElem?_eq_getElem hidx] at hw; exact Option.some.inj hw
    rw [List.take_one_drop_eq_of_lt_length hidx]
    simpa using hget
  rw [htake] at hsub
  exact CodeAt.fetch hsub s hpc

private theorem bv_add_right_comm (a b c : Word) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

def pcIndep : Instruction → Bool
  | .base (.AUIPC ..) => false
  | .base (.JAL rd _) => rd == .x0
  | .base (.JALR ..) => false
  | .base .ECALL | .base .EBREAK | .base (.CSRS _ _) => false
  | .base (.LI _ _) | .base (.MV _ _) | .base .NOP => false
  | _ => true

def allPcIndep (code : List (BitVec 32)) : Bool :=
  code.all fun w => match decodeInstruction w with
    | some i => pcIndep i
    | none => false

private theorem setPC_setReg (s : MachineState) (r : Reg) (v pc : Word) :
    (s.setPC pc).setReg r v = (s.setReg r v).setPC pc := by cases r <;> rfl
private theorem setPC_setMem (s : MachineState) (a v pc : Word) :
    (s.setPC pc).setMem a v = (s.setMem a v).setPC pc := rfl
private theorem setPC_setByte (s : MachineState) (a : Word) (b : BitVec 8) (pc : Word) :
    (s.setPC pc).setByte a b = (s.setByte a b).setPC pc := rfl
private theorem setPC_setHalfword (s : MachineState) (a : Word) (h : BitVec 16) (pc : Word) :
    (s.setPC pc).setHalfword a h = (s.setHalfword a h).setPC pc := rfl
private theorem setPC_setWord32 (s : MachineState) (a : Word) (w : BitVec 32) (pc : Word) :
    (s.setPC pc).setWord32 a w = (s.setWord32 a w).setPC pc := rfl
private theorem setPC_setPC (s : MachineState) (p1 p2 : Word) :
    (s.setPC p1).setPC p2 = s.setPC p2 := rfl
private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem memoryArgumentsValid_setPC (s : MachineState) (i : Instr) (pc : Word) :
    memoryArgumentsValid (s.setPC pc) i = memoryArgumentsValid s i := by cases i <;> rfl

private theorem execInstrBr_reloc (s : MachineState) (i : Instr) (δ : Word)
    (hi : pcIndep (.base i) = true) :
    execInstrBr (s.setPC (s.pc + δ)) i =
      (execInstrBr s i).setPC ((execInstrBr s i).pc + δ) := by
  cases i <;> simp only [pcIndep] at hi
  case JAL rd off =>
    have hrd : rd = .x0 := eq_of_beq hi
    subst hrd
    simp [execInstrBr, MachineState.setReg, setPC_setPC, pc_setPC, bv_add_right_comm]
  all_goals
    first
      | exact absurd hi (by decide)
      | (simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getMem_setPC,
          MachineState.getByte, MachineState.getHalfword, MachineState.getWord32,
          setPC_setReg, setPC_setMem, setPC_setByte, setPC_setHalfword, setPC_setWord32,
          setPC_setPC, pc_setPC]
         try split_ifs <;> simp [setPC_setPC, pc_setPC, bv_add_right_comm]
         try simp [bv_add_right_comm])

theorem ordinaryStep_reloc {s t : MachineState} {i : Instruction} (δ : Word)
    (hi : pcIndep i = true) (hs : ordinaryStep s i = some t) :
    ordinaryStep (s.setPC (s.pc + δ)) i = some (t.setPC (t.pc + δ)) := by
  cases i with
  | base i =>
    cases i <;> simp only [pcIndep] at hi
    case JAL rd off =>
      have hrd : rd = .x0 := eq_of_beq hi
      subst hrd
      simp only [ordinaryStep, memoryArgumentsValid_setPC] at hs ⊢
      split_ifs at hs ⊢ with h
      injection hs with ht; subst ht
      congr 1; exact execInstrBr_reloc s (.JAL .x0 off) δ (by rfl)
    all_goals
      first
        | exact absurd hi (by decide)
        | (simp only [ordinaryStep, memoryArgumentsValid_setPC] at hs ⊢
           split_ifs at hs ⊢ with h
           injection hs with ht; subst ht
           congr 1; exact execInstrBr_reloc s _ δ rfl)
  | word op rd rs1 rs2 =>
    simp only [ordinaryStep, Option.some.injEq] at hs ⊢
    subst hs
    simp [MachineState.getReg_setPC, setPC_setReg, setPC_setPC, pc_setPC, bv_add_right_comm]
  | sraiw rd rs sh =>
    simp only [ordinaryStep, Option.some.injEq] at hs ⊢
    subst hs
    simp [MachineState.getReg_setPC, setPC_setReg, setPC_setPC, pc_setPC, bv_add_right_comm]

theorem Steps.relocate {code : List (BitVec 32)} {image : Image} {base : Word}
    (hcode : CodeAt image base code) (hindep : allPcIndep code = true)
    {s t : MachineState} {k c : Nat}
    (h : Steps ⟨code, []⟩ s k c t) :
    Steps image (s.setPC (s.pc + (base - 0x1000#64))) k c
      (t.setPC (t.pc + (base - 0x1000#64))) := by
  induction h with
  | refl u => exact Steps.refl _
  | @step u v w i k c hf hs _ ih =>
    unfold Riscv.fetch at hf
    split_ifs at hf with hpc
    cases hget : code[(u.pc.toNat - 0x1000) / 4]? with
    | none => rw [hget] at hf; cases hf
    | some word =>
      rw [hget] at hf; dsimp only at hf
      have hmem : word ∈ code := List.mem_of_getElem? hget
      have hind : pcIndep i = true := by
        have hall := List.all_eq_true.mp hindep word hmem
        simpa [hf] using hall
      set idx := (u.pc.toNat - 0x1000) / 4
      have hupc : u.pc.toNat = 0x1000 + 4 * idx := by omega
      have hidx_lt : idx < code.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
      have hpc_eq : u.pc + (base - 0x1000#64) = base + BitVec.ofNat 64 (4 * idx) := by
        have hb1 := hcode.1; have hb3 := hcode.2.2.1
        have hsub_toNat : (base - 0x1000#64).toNat = base.toNat - 0x1000 := by
          rw [BitVec.toNat_sub]
          have h1000 : (0x1000#64).toNat = 0x1000 := rfl
          have hblt := base.isLt; rw [h1000]; omega
        have h4i : 4 * idx < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsub_toNat, hupc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h4i]
        have heq : 0x1000 + 4 * idx + (base.toNat - 0x1000) = base.toNat + 4 * idx := by omega
        rw [heq]
      have hf' : fetch image (u.setPC (u.pc + (base - 0x1000#64))) = some i := by
        rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq, hf]
      exact Steps.step hf' (ordinaryStep_reloc (base - 0x1000#64) hind hs) ih

theorem E.eval_setPC (s : MachineState) (pc : Word) (e : E) :
    e.eval (s.setPC pc) = e.eval s := by
  induction e with
  | c _ => rfl
  | reg r => exact MachineState.getReg_setPC
  | ld a ih => simp [E.eval, ih]
  | un _ a ih => simp [E.eval, ih]
  | bin _ a b iha ihb => simp [E.eval, iha, ihb]
  | ite _ x y a b ihx ihy iha ihb => simp [E.eval, ihx, ihy, iha, ihb]

theorem Addr.eval_setPC (s : MachineState) (pc : Word) (a : Addr) :
    a.eval (s.setPC pc) = a.eval s := by
  rcases a with ⟨_ | b, off⟩
  · rfl
  · simp [Addr.eval, E.eval_setPC]

theorem memEval_setPC (s : MachineState) (pc : Word) (ws : SymMem) (a : Word) :
    memEval (s.setPC pc) ws a = memEval s ws a := by
  induction ws with
  | nil => rfl
  | cons p ws ih => rcases p with ⟨k, v⟩; simp [memEval, Addr.eval_setPC, E.eval_setPC, ih]

theorem Oblig.holds_setPC (s : MachineState) (pc : Word) (o : Oblig) :
    o.holds (s.setPC pc) ↔ o.holds s := by
  cases o <;> simp [Oblig.holds, Addr.eval_setPC, E.eval_setPC]

theorem Oblig.all_setPC (s : MachineState) (pc : Word) (os : List Oblig) :
    Oblig.all (s.setPC pc) os ↔ Oblig.all s os := by
  simp [Oblig.all_iff, Oblig.holds_setPC]

theorem SymState.toState_setPC_base (σ : SymState) (s : MachineState) (pc₀ pc₁ : Word) :
    σ.toState (s.setPC pc₀) pc₁ = σ.toState s pc₁ := by
  apply MachineState.ext' <;> try rfl
  · funext r; simp only [SymState.toState, E.eval_setPC]; split_ifs <;> rfl
  · funext a; exact memEval_setPC s pc₀ σ.mem a

theorem symRun_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligs s) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hbound : 0x1000 + 4 * sub.length < 2 ^ 64 := by
    have := hcode.1; have := hcode.2.2.1; omega
  have hsteps := symRun_sound hrun (CodeAt.self sub hbound) (s.setPC 0x1000#64) rfl
    ((Oblig.all_setPC s 0x1000#64 r.st.obl).mpr hobl)
  have hrel := Steps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

theorem pathRun_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc stop : Word}
    {fuel : Nat} {r : Result}
    (hrun : pathRun cfg ⟨sub, []⟩ stop fuel 0x1000#64 SymState.init = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligs s) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hsteps := (pathRun_sound cfg ⟨sub, []⟩ stop (s.setPC 0x1000#64) fuel 0x1000#64
    SymState.init r hrun ((Oblig.all_iff _ _).mp ((Oblig.all_setPC s 0x1000#64 r.st.obl).mpr hobl))).1
  have hinit : SymState.init.toState (s.setPC 0x1000#64) 0x1000#64 = s.setPC 0x1000#64 :=
    SymState.init_toState (s.setPC 0x1000#64)
  rw [hinit] at hsteps
  have hrel := Steps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

theorem decode_ret : decodeInstruction 0x00008067#32 = some (.base (.JALR .x0 .x1 0#12)) := rfl
theorem decode_ecall : decodeInstruction 0x00000073#32 = some (.base .ECALL) := rfl

theorem Steps.of_ret {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jal_ra {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem accessValid_of_nat (a : Word) (w : Nat) (h1 : a.toNat + w ≤ MEMORY_BYTES)
    (h2 : a.toNat % w = 0) : accessValid a w = true := by
  unfold accessValid rangeValid; simp [h1, h2]

theorem Steps.of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_lhu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LHU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_sb {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SB rs1 rs2 off)) =
      some ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-! ============================================================================
    SECTION 3: Frame, BitVec, Memory, `writeHash`, `readBuffer`, `initialState`
    ============================================================================ -/

theorem nat_lor_eq_add_of_shift {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  have h1 : ∀ n, Nat.testBit (a ||| b * 2 ^ k) n = Nat.testBit (a + b * 2 ^ k) n := by
    intro n; rw [Nat.testBit_or]
    by_cases hn : n < k
    · have hpow : 2 ^ k = 2 ^ (k - n) * 2 ^ n := by rw [← pow_add, show k - n + n = k by omega]
      obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (k - n) := dvd_pow_self 2 (by omega)
      have hbmul : Nat.testBit (b * 2 ^ k) n = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by positivity), hq, Nat.one_and_eq_mod_two,
          show b * (2 * q) = 2 * (b * q) by ring, Nat.mul_mod_right]; rfl
      have hadd : Nat.testBit (a + b * 2 ^ k) n = Nat.testBit a n := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity), hq,
          Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two,
          show b * (2 * q) = 2 * (b * q) by ring, Nat.add_mul_mod_self_left]
      rw [hbmul, Bool.or_false, hadd]
    · have ha0 : Nat.testBit a n = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hadd : Nat.testBit (a + b * 2 ^ k) n = Nat.testBit (b * 2 ^ k) n := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, show k + (n - k) = n by omega]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add,
          Nat.mul_div_cancel _ (by positivity)]
      rw [ha0, Bool.false_or, hadd]
  exact Nat.eq_of_testBit_eq h1

theorem bv_or_shift_eq_add {a b k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 64)
    (hb : b * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a) ||| ((BitVec.ofNat 64 b) <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  have halt : a < 2 ^ 64 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk)
  have hblt : b < 2 ^ 64 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right b (by omega)) hb
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift ha]
  have hsum : a + b * 2 ^ k < 2 ^ 64 := by
    obtain ⟨q, hq⟩ : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
    rw [hq] at hb ⊢
    have : b < q := by nlinarith [Nat.one_le_pow k 2 (by decide)]
    nlinarith [Nat.one_le_pow k 2 (by decide)]
  rw [Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt hsum).symm

theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem bv_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_add_neg_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  have hneg : (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) hn]
  simp

theorem bv_ofNat_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem bv_shl_shr_toNat (x : Word) (k : Nat) (hk : k < 64) :
    ((x <<< k) >>> k).toNat = x.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by positivity)]

theorem bv_shl_shr_eq_zext {k : Nat} (hk : k < 64) (x : Word) :
    (x <<< k) >>> k = (x.extractLsb' 0 (64 - k)).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat x k hk, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem bv_reloc_pc (base off₁ off₂ : Word) :
    (0x1000#64 + off₂) + ((base + off₁) - 0x1000#64) = base + (off₁ + off₂) := by
  rw [BitVec.add_comm 0x1000#64 off₂, BitVec.add_assoc, BitVec.add_comm 0x1000#64,
    BitVec.sub_add_cancel, BitVec.add_comm off₂, BitVec.add_assoc]

theorem bv_reloc_pc0 (base off₂ : Word) :
    (0x1000#64 + off₂) + (base - 0x1000#64) = base + off₂ := by
  simpa using bv_reloc_pc base 0#64 off₂

theorem bv_reloc_eq (base x d : Word) (h : x = 0x1000#64 + d) :
    x + (base - 0x1000#64) = base + d := by
  rw [h]; exact bv_reloc_pc0 base d

theorem bv_reloc_off (base off₁ x d : Word) (h : off₁ + (x - 0x1000#64) = d) :
    x + ((base + off₁) - 0x1000#64) = base + d := by
  have hx : x = 0x1000#64 + (x - 0x1000#64) := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  conv_lhs => rw [hx]
  rw [bv_reloc_pc base off₁ (x - 0x1000#64), h]

theorem rv64_remu_35_toNat (w : Word) : (rv64_remu w 35#64).toNat = w.toNat % 35 := by
  unfold rv64_remu
  have hne : (35#64 == 0#64) = false := by decide
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod]; rfl

theorem quintOf_rv64 (a : BitVec 256) :
    rv64_remu (rv64_remu (a.extractLsb' 128 64) 35#64 + (rv64_remu (a.extractLsb' 192 64) 35#64 <<< 4)) 35#64 =
      quint64 (quintOf a) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_35_toNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, rv64_remu_35_toNat,
    rv64_remu_35_toNat, quint64_toNat]
  have h1 : (a.extractLsb' 128 64).toNat % 35 < 35 := Nat.mod_lt _ (by decide)
  have h2 : (a.extractLsb' 192 64).toNat % 35 < 35 := Nat.mod_lt _ (by decide)
  have hsh : (((a.extractLsb' 192 64).toNat % 35) <<< 4) % 2 ^ 64 = 16 * ((a.extractLsb' 192 64).toNat % 35) := by
    rw [Nat.shiftLeft_eq]; omega
  rw [hsh, Nat.mod_eq_of_lt (by omega : (a.extractLsb' 128 64).toNat % 35 + 16 * ((a.extractLsb' 192 64).toNat % 35) < 2 ^ 64)]
  rfl

theorem loNodeC_hi_rv64 (a : BitVec 256) :
    ((a.extractLsb' 64 64) <<< 5) >>> 5 = (loNodeC a).2.1.zeroExtend 64 := by
  rw [bv_shl_shr_eq_zext (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [loNodeC, BitVec.getLsbD_extractLsb', hi, show i < 64 by omega]

theorem loNodeM_hi_rv64 (a : BitVec 256) :
    ((a.extractLsb' 64 64) <<< 6) >>> 6 = (loNodeM a).2.1.zeroExtend 64 := by
  rw [bv_shl_shr_eq_zext (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [loNodeM, BitVec.getLsbD_extractLsb', hi, show i < 64 by omega]

theorem extractByte_getLsbD (w : Word) (pos i : Nat) :
    (extractByte w pos).getLsbD i = (decide (i < 8) && w.getLsbD (pos * 8 + i)) := by
  unfold extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

private theorem getLsbD_mask8 (j : Nat) (hj : j < 64) : (0xFF#64).getLsbD j = decide (j < 8) := by
  have : 0xFF#64 = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

theorem replaceByte_getLsbD (w : Word) (pos : Nat) (b : BitVec 8) (hpos : pos < 8)
    (j : Nat) (hj : j < 64) :
    (replaceByte w pos b).getLsbD j =
      if pos * 8 ≤ j ∧ j < pos * 8 + 8 then b.getLsbD (j - pos * 8) else w.getLsbD j := by
  unfold replaceByte
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 8 ≤ j
  · have hsublt : j - pos * 8 < 64 := by omega
    have hnotlt : ¬ (j < pos * 8) := by omega
    rw [getLsbD_mask8 (j - pos * 8) hsublt]
    by_cases h2 : j < pos * 8 + 8
    · simp [h1, h2, hnotlt, hsublt, show j - pos * 8 < 8 by omega]
    · have hb0 : b.getLsbD (j - pos * 8) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h1, h2, hnotlt, show ¬ (j - pos * 8 < 8) by omega, hb0]
  · simp [h1, show j < pos * 8 by omega]

theorem extractByte_replaceByte_eq (w : Word) (pos : Nat) (b : BitVec 8) (hpos : pos < 8) :
    extractByte (replaceByte w pos b) pos = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, replaceByte_getLsbD w pos b hpos (pos * 8 + i) (by omega)]; simp [hi]

theorem extractByte_replaceByte_ne (w : Word) (pos₁ pos₂ : Nat) (b : BitVec 8)
    (h1 : pos₁ < 8) (h2 : pos₂ < 8) (hne : pos₁ ≠ pos₂) :
    extractByte (replaceByte w pos₁ b) pos₂ = extractByte w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, extractByte_getLsbD, replaceByte_getLsbD w pos₁ b h1 (pos₂ * 8 + i) (by omega)]
  have hnot : ¬ (pos₁ * 8 ≤ pos₂ * 8 + i ∧ pos₂ * 8 + i < pos₁ * 8 + 8) := by omega
  simp [hi, hnot]

theorem byteOffset_lt_8 (a : Word) : byteOffset a < 8 := by
  rw [byteOffset_eq]; exact Nat.mod_lt _ (by decide)

theorem alignToDword_add_byteOffset (a : Word) :
    (alignToDword a).toNat + byteOffset a = a.toNat := by
  rw [alignToDword_toNat, byteOffset_eq]; omega

theorem getByte_setByte_eq (s : MachineState) (a : Word) (b : BitVec 8) :
    (s.setByte a b).getByte a = b := by
  simp only [MachineState.getByte, MachineState.setByte, MachineState.getMem_setMem_eq]
  exact extractByte_replaceByte_eq _ _ _ (byteOffset_lt_8 a)

theorem getByte_setByte_ne (s : MachineState) (a a' : Word) (b : BitVec 8) (hne : a' ≠ a) :
    (s.setByte a b).getByte a' = s.getByte a' := by
  simp only [MachineState.getByte, MachineState.setByte]
  by_cases hal : alignToDword a' = alignToDword a
  · rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a ≠ byteOffset a' := by
      intro hbo; apply hne; apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a; have h2 := alignToDword_add_byteOffset a'
      rw [hal] at h2; omega
    rw [extractByte_replaceByte_ne _ _ _ _ (byteOffset_lt_8 a) (byteOffset_lt_8 a') hbo]
  · rw [MachineState.getMem_setMem_ne hal]

theorem getMem_setByte_ne (s : MachineState) (a : Word) (b : BitVec 8) (wa : Word)
    (hne : wa ≠ alignToDword a) : (s.setByte a b).getMem wa = s.getMem wa := by
  simp [MachineState.setByte, MachineState.getMem_setMem_ne hne]

/-! ### `RegsPreserved` and `MemEqOutside` -/

def RegsPreserved (clobbered : List Reg) (s t : MachineState) : Prop :=
  ∀ r : Reg, r ∉ clobbered → t.getReg r = s.getReg r

theorem RegsPreserved.refl (clob : List Reg) (s : MachineState) : RegsPreserved clob s s := fun _ _ => rfl

theorem RegsPreserved.trans {c₁ c₂ c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u)
    (hc₁ : ∀ r ∈ c₁, r ∈ c) (hc₂ : ∀ r ∈ c₂, r ∈ c) : RegsPreserved c s u := fun r hr =>
  (h₂ r (fun hm => hr (hc₂ r hm))).trans (h₁ r (fun hm => hr (hc₁ r hm)))

theorem RegsPreserved.mono {c₁ c₂ : List Reg} {s t : MachineState}
    (h : RegsPreserved c₁ s t) (hsub : ∀ r ∈ c₁, r ∈ c₂) : RegsPreserved c₂ s t :=
  fun r hr => h r (fun hm => hr (hsub r hm))

private def allNonZeroRegs : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
   .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private theorem mem_allNonZeroRegs {r : Reg} (h : r ≠ .x0) : r ∈ allNonZeroRegs := by
  cases r <;> first | exact absurd rfl h | decide

def regFilePreserved (clob : List Reg) (rf : RegFile) : Bool :=
  allNonZeroRegs.all fun r => decide (r ∈ clob) || E.beq (rf.get r) (.reg r)

theorem SymState.regsPreserved {clob : List Reg} {st : SymState}
    (h : regFilePreserved clob st.regs = true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc) := by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0; simp [MachineState.getReg]
  · have hall := (List.all_eq_true.mp h) r (mem_allNonZeroRegs h0)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with hin | heq
    · exact absurd hin hr
    · rw [SymState.toState_getReg, E.beq_eq heq]; rfl

theorem setPC_regsPreserved (clob : List Reg) (s : MachineState) (p : Word) :
    RegsPreserved clob s (s.setPC p) := fun _ _ => MachineState.getReg_setPC

theorem writeHash_regsPreserved (clob : List Reg) (s : MachineState) (a : BitVec 256) :
    RegsPreserved clob s (writeHash s a) := fun r _ => by cases r <;> rfl

theorem setReg_regsPreserved {clob : List Reg} {rd : Reg} (hrd : rd ∈ clob)
    (s : MachineState) (v : Word) : RegsPreserved clob s (s.setReg rd v) := fun r hr => by
  rw [MachineState.getReg_setReg_ne s rd r v (fun h => hr (h ▸ hrd))]

def MemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

theorem MemEqOutside.refl (ranges : List (Nat × Nat)) (s : MachineState) :
    MemEqOutside ranges s s := fun _ _ => rfl

theorem MemEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h₁ : MemEqOutside ranges s t) (h₂ : MemEqOutside ranges t u) :
    MemEqOutside ranges s u := fun a ha => (h₂ a ha).trans (h₁ a ha)

theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ a : Word, (∀ rng ∈ r₂, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      ∀ rng ∈ r₁, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    MemEqOutside r₂ s t := fun a ha => h a (hsub a ha)

theorem memEval_eq_of_ne (s : MachineState) (ws : SymMem) (a : Word)
    (h : ∀ kv ∈ ws, a ≠ kv.1.eval s) : memEval s ws a = s.getMem a := by
  induction ws with
  | nil => rfl
  | cons kv ws ih =>
    simp only [memEval]
    rw [if_neg (h kv (by simp))]
    exact ih (fun kv' hkv' => h kv' (by simp [hkv']))

theorem SymState.memEqOutside {ranges : List (Nat × Nat)} {st : SymState}
    (s : MachineState) (pc : Word)
    (h : ∀ kv ∈ st.mem, ∀ a : Word,
      (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → a ≠ kv.1.eval s) :
    MemEqOutside ranges s (st.toState s pc) := fun a ha => by
  rw [SymState.toState_getMem]
  exact memEval_eq_of_ne s st.mem a (fun kv hkv => h kv hkv a ha)

theorem SymState.memEq_of_nil {st : SymState} (h : st.mem = []) (s : MachineState) (pc : Word) :
    ∀ a, (st.toState s pc).getMem a = s.getMem a := fun a => by
  rw [SymState.toState_getMem, h]; rfl

theorem MemEqOutside.getByte {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng; have h2 := hal rng hrng
  rw [alignToDword_toNat]; omega

/-! ### `writeHash`, `readBuffer`, `hashInput`, and `initialState` bridges -/

@[simp] theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := rfl

@[simp] theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by cases r <;> rfl

theorem getMem_writeWords_ne (s : MachineState) (base : Word) (ws : List Word) (a : Word)
    (h : ∀ i < ws.length, a ≠ base + BitVec.ofNat 64 (8 * i)) :
    (s.writeWords base ws).getMem a = s.getMem a := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih =>
    simp only [MachineState.writeWords]
    rw [ih]
    · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
    · intro i hi
      have hne := h (i + 1) (by simp; omega)
      intro heq; apply hne
      rw [heq, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8 : (8 : Word).toNat = 8 := rfl; rw [h8]; omega

theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
    (h0 : a ≠ s.getReg .x12) (h1 : a ≠ s.getReg .x12 + 8#64)
    (h2 : a ≠ s.getReg .x12 + 16#64) (h3 : a ≠ s.getReg .x12 + 24#64) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold writeHash; rw [MachineState.getMem_setPC]
  apply getMem_writeWords_ne; intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using h0
  · exact h1
  · exact h2
  · exact h3

theorem writeHash_getMem_words (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).getMem (s.getReg .x12) = ans.extractLsb' 0 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 8#64) = ans.extractLsb' 64 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 16#64) = ans.extractLsb' 128 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 24#64) = ans.extractLsb' 192 64 := by
  unfold writeHash
  simp only [MachineState.getMem_setPC, MachineState.writeWords]
  generalize s.getReg .x12 = d
  have hne8  : d ≠ d + 8#64  := by intro h; have := congrArg (· - d) h; simp at this
  have hne16 : d ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne24 : d ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne8_16 : d + 8#64 ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne8_24 : d + 8#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne16_24 : d + 16#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have h8 : (d + 8 : Word) = d + 8#64 := rfl
  have ha1 : d + 8#64 + 8 = d + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : d + 16#64 + 8 = d + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h8, ha1, ha2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne hne24, MachineState.getMem_setMem_ne hne16,
      MachineState.getMem_setMem_ne hne8, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hne8_24, MachineState.getMem_setMem_ne hne8_16,
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hne16_24, MachineState.getMem_setMem_eq]
  · exact MachineState.getMem_setMem_eq

private theorem byte_sum_lt (n : Nat) (f : Nat → BitVec 8) :
    (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hf : (f n).toNat + 1 ≤ 2 ^ 8 := (f n).isLt
    calc
      (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) + (f n).toNat * 2 ^ (8 * n)
        < 2 ^ (8 * n) + (f n).toNat * 2 ^ (8 * n) := Nat.add_lt_add_right ih _
      _ = ((f n).toNat + 1) * 2 ^ (8 * n) := by ring
      _ ≤ 2 ^ 8 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ hf
      _ = 2 ^ (8 * n) * 2 ^ 8 := Nat.mul_comm _ _

theorem readBuffer_toNat (s : MachineState) (base n : Nat) :
    (readBuffer s base n).toNat =
      ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) := by
  unfold readBuffer; rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (byte_sum_lt n _)

theorem readBuffer_extractByte (s : MachineState) (base n j : Nat) (hj : j < n) :
    (readBuffer s base n).extractLsb' (8 * j) 8 = s.getByte (BitVec.ofNat 64 (base + j)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, readBuffer_toNat, Nat.shiftRight_eq_div_pow]
  set f : Nat → BitVec 8 := fun i => s.getByte (BitVec.ofNat 64 (base + i))
  have hsplit : (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) =
      (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      (f j).toNat * 2 ^ (8 * j) +
      (∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))) := by
    have h1 : n = (j + 1) + (n - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * j) := byte_sum_lt j f
  have hhi : ∃ q, (∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))) =
      q * 2 ^ 8 * 2 ^ (8 * j) := by
    refine ⟨∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * i), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [show 8 * (j + 1 + i) = 8 * i + 8 + 8 * j by omega, pow_add, pow_add]; ring
  rcases hhi with ⟨q, hq⟩; rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      (f j).toNat * 2 ^ (8 * j) + q * 2 ^ 8 * 2 ^ (8 * j) =
      (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      ((f j).toNat + q * 2 ^ 8) * 2 ^ (8 * j) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (8 * j)),
    Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (f j).isLt

theorem readBuffer_getLsbD (s : MachineState) (base n i : Nat) (hi : i < 8 * n) :
    (readBuffer s base n).getLsbD i =
      (s.getByte (BitVec.ofNat 64 (base + i / 8))).getLsbD (i % 8) := by
  have hbyte := readBuffer_extractByte s base n (i / 8) (by omega)
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbyte
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdivmod : 8 * (i / 8) + i % 8 = i := by omega
  simpa [BitVec.getLsbD_extractLsb', hlt8, hdivmod] using hbit

theorem getByte_aligned_eq (s : MachineState) (src : Word) (hal : src.toNat % 8 = 0)
    (m b : Nat) (hb : b < 8) (hbound : src.toNat + 8 * m + b < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
      extractByte (s.getMem (src + BitVec.ofNat 64 (8 * m))) b := by
  have haddr : BitVec.ofNat 64 (src.toNat + (8 * m + b)) = src + BitVec.ofNat 64 (8 * m + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr]; unfold MachineState.getByte
  obtain ⟨h1, h2⟩ := aligned_add src (BitVec.ofNat 64 (8 * m + b)) hal
  rw [h1, h2, byteOffset_eq]
  have hlt : (BitVec.ofNat 64 (8 * m + b)).toNat = 8 * m + b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  congr 2
  · congr 1; apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hlt, BitVec.toNat_ofNat]; omega
  · rw [hlt]; omega

theorem readBuffer_eq_packWords (s : MachineState) (src : Word) (k : Nat)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 8 * k < 2 ^ 64) :
    readBuffer s src.toNat (8 * k) =
      Requests.packWords k (fun j : Fin k => s.getMem (src + BitVec.ofNat 64 (8 * j.val))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s src.toNat (8 * k) i hi]
  set wIdx := i / 64
  set bIdx := (i / 8) % 8
  set bitIdx := i % 8
  have hwIdx : wIdx < k := by omega
  have hbIdx : bIdx < 8 := Nat.mod_lt _ (by decide)
  have hbitIdx : bitIdx < 8 := Nat.mod_lt _ (by decide)
  have hdiv : i / 8 = 8 * wIdx + bIdx := by omega
  rw [hdiv, getByte_aligned_eq s src hal wIdx bIdx hbIdx (by omega), extractByte_getLsbD]
  simp only [hbitIdx, decide_true, Bool.true_and]
  have hunp := Requests.unpackWord_packWords
    (fun j : Fin k => s.getMem (src + BitVec.ofNat 64 (8 * j.val))) ⟨wIdx, hwIdx⟩
  have hbit := congrArg (fun w : Word => w.getLsbD (bIdx * 8 + bitIdx)) hunp
  have hlt64 : bIdx * 8 + bitIdx < 64 := by omega
  have heq_i : 64 * wIdx + (bIdx * 8 + bitIdx) = i := by omega
  rw [← hbit]
  simp [Requests.unpackWord, hlt64, heq_i]

theorem hashArgumentsValid_of (s : MachineState) (src dst : Word) (b : Nat)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (h12 : s.getReg .x12 = dst) (hb : 1 ≤ b)
    (hsrc_al : src.toNat % 8 = 0) (hsrc_rng : src.toNat + 64 * b ≤ MEMORY_BYTES)
    (hdst_al : dst.toNat % 8 = 0) (hdst_rng : dst.toNat + 32 ≤ MEMORY_BYTES) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid rangeValid
  have h64b : 64 * b < 2 ^ 64 := lt_of_le_of_lt (by omega : 64 * b ≤ MEMORY_BYTES) (by decide)
  rw [h10, h11, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hsrc_al, by omega, by omega⟩, hsrc_rng⟩, hdst_al⟩, hdst_rng⟩

theorem hashInput_eq_qBlock1 (s : MachineState) (src : Word)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = 64#64)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 < 2 ^ 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 : Word)
    (m0 : s.getMem src = w0) (m1 : s.getMem (src + 8#64) = w1)
    (m2 : s.getMem (src + 16#64) = w2) (m3 : s.getMem (src + 24#64) = w3)
    (m4 : s.getMem (src + 32#64) = w4) (m5 : s.getMem (src + 40#64) = w5)
    (m6 : s.getMem (src + 48#64) = w6) (m7 : s.getMem (src + 56#64) = w7) :
    hashInput s = qBlock1 w0 w1 w2 w3 w4 w5 w6 w7 := by
  unfold hashInput qBlock1
  have hn : (s.getReg .x11).toNat / 64 - 1 = 0 := by rw [h11]; decide
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hrb := readBuffer_eq_packWords s src 8 hal (by omega)
  change readBuffer s src.toNat (8 * 8) = _
  rw [hrb]
  congr 1; funext j; fin_cases j
  · simpa using m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7

theorem hashInput_eq_qBlock6 (s : MachineState) (src : Word) (l : Nat) (hl : l ≤ 23)
    (w0 : Word) (ends : Fin l → NodeC)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = 384#64)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 384 < 2 ^ 64)
    (hm : ∀ i : Fin 48, s.getMem (src + BitVec.ofNat 64 (8 * i.val)) =
      if _h0 : i.val = 0 then w0
      else if h : i.val < 1 + 2 * l then
        let c : Fin l := ⟨(i.val - 1) / 2, by omega⟩
        let sw := wotsSlotWords (ends c)
        if (i.val - 1) % 2 = 0 then sw.1 else sw.2
      else if i.val = 47 then wotsOverflowMask ends
      else 0#64) :
    hashInput s = qBlock6 l hl w0 ends := by
  unfold hashInput qBlock6
  have hn : (s.getReg .x11).toNat / 64 - 1 = 5 := by rw [h11]; decide
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hrb := readBuffer_eq_packWords s src 48 hal (by omega)
  change readBuffer s src.toNat (8 * 48) = _
  rw [hrb]
  congr 1; funext i; exact hm i

theorem extractByte_bytesToWordLE (bs : List (BitVec 8)) (j : Nat) (hj : j < 8) :
    extractByte (bytesToWordLE bs) j = bs[j]?.getD 0 := by
  unfold bytesToWordLE
  have hsh_lt : ∀ (b : BitVec 8) (c : Word) (k : Nat), c.toNat < 64 → k < 64 →
      ((b.zeroExtend 64) <<< c).getLsbD k =
        if c.toNat ≤ k ∧ k < c.toNat + 8 then b.getLsbD (k - c.toNat) else false := by
    intro b c k hc hk
    simp only [BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h1 : c.toNat ≤ k
    · by_cases h2 : k < c.toNat + 8
      · simp [h1, h2, show ¬ (k < c.toNat) by omega, show k - c.toNat < 64 by omega]
      · simp [h1, h2, show ¬ (k < c.toNat) by omega, BitVec.getLsbD_of_ge b (k - c.toNat) (by omega)]
    · simp [h1, show k < c.toNat by omega]
  have h0 : ∀ (b : BitVec 8) (k : Nat), k < 64 →
      (b.zeroExtend 64).getLsbD k = if k < 8 then b.getLsbD k else false := by
    intro b k hk
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h : k < 8
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge b k (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD]; simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_or]
  have hk : j * 8 + i < 64 := by omega
  rw [h0 _ _ hk, hsh_lt _ (8 : Word) _ (by decide) hk, hsh_lt _ (16 : Word) _ (by decide) hk,
    hsh_lt _ (24 : Word) _ (by decide) hk, hsh_lt _ (32 : Word) _ (by decide) hk,
    hsh_lt _ (40 : Word) _ (by decide) hk, hsh_lt _ (48 : Word) _ (by decide) hk,
    hsh_lt _ (56 : Word) _ (by decide) hk]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show (8 : Word).toNat = 8 from rfl, show (16 : Word).toNat = 16 from rfl,
      show (24 : Word).toNat = 24 from rfl, show (32 : Word).toNat = 32 from rfl,
      show (40 : Word).toNat = 40 from rfl, show (48 : Word).toNat = 48 from rfl,
      show (56 : Word).toNat = 56 from rfl]; interval_cases i <;> simp)

theorem getMem_writeBytesAsWords_ne (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (h : ∀ k, 8 * k < bs.length → a ≠ base + BitVec.ofNat 64 (8 * k)) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
      · intro k hk; simp only [List.length_drop, List.length_cons] at hk
        have hne := h (k + 1) (by simp; omega)
        intro heq; apply hne; rw [heq, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h8 : (8 : Word).toNat = 8 := rfl; rw [h8]; omega

theorem getByte_writeBytesAsWords_eq (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + bs.length + 8 < 2 ^ 64)
    (i : Nat) (hi : i < bs.length) :
    (s.writeBytesAsWords base bs).getByte (base + BitVec.ofNat 64 i) = bs[i] := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base i with
  | h bs ih =>
    cases bs with
    | nil => cases hi
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      by_cases hi8 : i < 8
      · have haddr : base + BitVec.ofNat 64 i = BitVec.ofNat 64 (base.toNat + (8 * 0 + i)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [haddr, getByte_aligned_eq _ base hal 0 i hi8 (by omega),
          show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [getMem_writeBytesAsWords_ne]
        · rw [MachineState.getMem_setMem_eq, extractByte_bytesToWordLE _ i hi8]
          cases i with
          | zero => rfl
          | succ i' =>
            simp only [List.length_cons] at hi
            simp [List.getElem?_take_of_lt (by omega : i' < 7),
              List.getElem?_eq_getElem (by omega : i' < bs'.length)]
        · intro k hk; simp only [List.length_drop, List.length_cons] at hk hbound
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
      · simp only [List.length_cons] at hbound hi
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have haddr : base + BitVec.ofNat 64 i = (base + 8) + BitVec.ofNat 64 (i - 8) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + (i - 8) < 2 ^ 64)]; omega
        rw [haddr, ih _ hlen _ (base + 8) (by rw [hbase8]; omega)
          (by rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega) (i - 8) (by simp; omega)]
        cases i with
        | zero => omega
        | succ i' => simp only [List.drop_succ_cons, List.getElem_drop, List.getElem_cons_succ]; congr 1; omega

theorem getByte_writeBytesAsWords_bytes {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n + 8 < 2 ^ 64)
    (i : Nat) (hi : i < n) :
    (s.writeBytesAsWords base (bytes v)).getByte (base + BitVec.ofNat 64 i) =
      v.extractLsb' (8 * i) 8 := by
  have hlen : (bytes v).length = n := by simp [bytes]
  simpa [bytes] using getByte_writeBytesAsWords_eq s base (bytes v) hal (by omega) i (by omega)

theorem getMem_of_getByte {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n < 2 ^ 64)
    (hbytes : ∀ i < n, s.getByte (base + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    (k : Nat) (hk : 8 * k + 8 ≤ n) :
    s.getMem (base + BitVec.ofNat 64 (8 * k)) = v.extractLsb' (64 * k) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8; set r := j % 8
  have hb : b < 8 := by omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s base hal k b hb (by omega)
  have haddr : BitVec.ofNat 64 (base.toNat + (8 * k + b)) = base + BitVec.ofNat 64 (8 * k + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr, hbytes (8 * k + b) (by omega)] at h1
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) h1
  rw [extractByte_getLsbD] at hbit
  simp only [hr, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
    show b * 8 + r = j by omega, show 8 * (8 * k + b) + r = 64 * k + j by omega, hj] at hbit ⊢
  exact hbit.symm

/-! ============================================================================
    SECTION 4: `RodataAt` (1200-byte static data table at `DATA_BASE = 0xfffb50`)
    ============================================================================ -/

abbrev RODATA_LO : Nat := 0xfffb50

theorem DATA_BASE_toNat : DATA_BASE.toNat = RODATA_LO := rfl

def RodataAt (s : MachineState) : Prop :=
  ∀ i < 1200, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8

theorem rodata_addr_toNat (i : Nat) (hi : i < 1200) :
    (DATA_BASE + BitVec.ofNat 64 i).toNat = RODATA_LO + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega

theorem RodataAt.of_writeBytesAsWords (s : MachineState) :
    RodataAt (s.writeBytesAsWords DATA_BASE rodataBytes) := by
  intro i hi
  have hlen := rodataBytes_length
  rw [getByte_writeBytesAsWords_eq s DATA_BASE rodataBytes (by rw [DATA_BASE_toNat]; decide)
    (by rw [DATA_BASE_toNat, hlen]; decide) i (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem RodataAt.of_getMem_eq {s t : MachineState} (h : RodataAt s)
    (heq : ∀ a : Word, RODATA_LO ≤ a.toNat → t.getMem a = s.getMem a) : RodataAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, rodata_addr_toNat i hi, RODATA_LO]; omega

theorem RodataAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : RodataAt s) (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ RODATA_LO) :
    RodataAt t :=
  h.of_getMem_eq fun a ha => hm a fun rng hrng => Or.inr (by have := hr rng hrng; omega)

theorem RodataAt.setReg {s : MachineState} (h : RodataAt s) (r : Reg) (v : Word) :
    RodataAt (s.setReg r v) := h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem RodataAt.setPC {s : MachineState} (h : RodataAt s) (p : Word) :
    RodataAt (s.setPC p) := h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

theorem RodataAt.writeBytesAsWords_below {s : MachineState} (h : RodataAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ RODATA_LO) :
    RodataAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega)] at h1; omega

/-- Helper: reconstruct an aligned 64-bit word from 8 consecutive bytes in `rodataBytes`. -/
def rodataWord (k : Nat) : Word :=
  bytesToWordLE ((rodataBytes.drop (8 * k)).take 8)

theorem RodataAt.getMem_word {s : MachineState} (h : RodataAt s) (k : Nat) (hk : 8 * k + 8 ≤ 1200) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (8 * k)) = rodataWord k := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8; set r := j % 8
  have hb : b < 8 := by omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s DATA_BASE (by rw [DATA_BASE_toNat]; decide) k b hb
    (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
  have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * k + b)) = DATA_BASE + BitVec.ofNat 64 (8 * k + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr, h (8 * k + b) (by omega)] at h1
  have h2 := extractByte_bytesToWordLE ((rodataBytes.drop (8 * k)).take 8) b hb
  have hlen := rodataBytes_length
  have hget : ((rodataBytes.drop (8 * k)).take 8)[b]?.getD 0 = rodataBytes.getD (8 * k + b) 0#8 := by
    rw [List.getElem?_take_of_lt hb, List.getElem?_drop, List.getD_eq_getElem?_getD]; rfl
  rw [hget] at h2
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) (h1.symm.trans h2.symm)
  rw [extractByte_getLsbD, extractByte_getLsbD] at hbit
  simp only [hr, decide_true, Bool.true_and, show b * 8 + r = j by omega] at hbit
  exact hbit

theorem RodataAt.bgsConsts {s : MachineState} (h : RodataAt s) :
    s.getMem (DATA_BASE + 512#64) = BitVec.ofNat 64 BGS_LIM2 ∧
    s.getMem (DATA_BASE + 520#64) = BitVec.ofNat 64 BGS_M2 ∧
    s.getMem (DATA_BASE + 528#64) = BitVec.ofNat 64 BGS_LIM3 ∧
    s.getMem (DATA_BASE + 536#64) = BitVec.ofNat 64 BGS_M3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [show rodataWord 64 = BitVec.ofNat 64 BGS_LIM2 by decide +kernel] using h.getMem_word 64 (by decide)
  · simpa only [show rodataWord 65 = BitVec.ofNat 64 BGS_M2 by decide +kernel] using h.getMem_word 65 (by decide)
  · simpa only [show rodataWord 66 = BitVec.ofNat 64 BGS_LIM3 by decide +kernel] using h.getMem_word 66 (by decide)
  · simpa only [show rodataWord 67 = BitVec.ofNat 64 BGS_M3 by decide +kernel] using h.getMem_word 67 (by decide)

/-! ### Dense images: the loader

The sign and verify images carry `denseData = denseTables ++ zero bytes ++ rodataBytes`, so the loader writes it at
`IMAGE_DATA_BASE` (the first table byte) and starts `sp` there; the legacy 1200 bytes land at their old address
`DATA_BASE = 0xfffb50`. The numbers of the layout are read off the generated names (`AutoLayout`): `DENSE_LO`,
`DENSE_HI` (the tables' first byte and the first byte past them), `DENSE_TABLES_BYTES`, `DENSE_GAP_BYTES` (the pad
and the stack room between the tables and `DATA_BASE`); `dense_layout_facts` relates them by one decision.

The loader lemmas project the image fields or take variable lists `T`, `Z` with length hypotheses, so layout
proofs do not evaluate rank table entries. -/

/-- First byte of the tables (the image data base). -/
def DENSE_LO : Nat := DENSE_TABLES_LO.toNat
/-- First byte past the tables. -/
def DENSE_HI : Nat := DENSE_TABLES_HI.toNat
/-- Number of table bytes (Images' `denseTables_length`). -/
def DENSE_TABLES_BYTES : Nat := DENSE_HI - DENSE_LO
/-- Zero bytes between the tables and the legacy bytes: the pad and the stack room. -/
def DENSE_GAP_BYTES : Nat := DATA_BASE.toNat - DENSE_HI

/-- The layout's relations, by one decision on the generated constants (no table term). -/
theorem dense_layout_facts :
    IMAGE_DATA_BASE.toNat = DENSE_LO ∧ DENSE_LO + DENSE_TABLES_BYTES = DENSE_HI ∧
      DENSE_HI + DENSE_GAP_BYTES = RODATA_LO ∧ RODATA_LO + 1200 = 2 ^ 24 ∧
      DENSE_LO % 8 = 0 ∧ DENSE_TABLES_BYTES % 8 = 0 ∧ DENSE_LO ≤ DENSE_HI ∧ DENSE_HI ≤ RODATA_LO := by
  decide

theorem denseTables_length_eq : denseTables.length = DENSE_TABLES_BYTES :=
  denseTables_length.trans (by decide)

theorem IMAGE_DATA_BASE_toNat : IMAGE_DATA_BASE.toNat = DENSE_LO := dense_layout_facts.1

/-- The two table bounds as numerals of this layout (`simp only [dense_bounds_val]` before a `decide` on concrete
ranges). Re-proved by `decide` from the generated names; only the two numerals here follow the layout. -/
theorem dense_bounds_val : DENSE_LO = 0xfec200 ∧ DENSE_HI = 0xfffa50 := by decide

theorem DENSE_LO_val : DENSE_LO = 0xfec200 := dense_bounds_val.1
theorem DENSE_HI_val : DENSE_HI = 0xfffa50 := dense_bounds_val.2

/-- The aligned word at `base + 8 k` of a byte list written by the loader is the little-endian word of bytes
`8 k .. 8 k + 7` of the list. -/
theorem getMem_writeBytesAsWords_word (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length + 8 < 2 ^ 64) (k : Nat) (hk : 8 * k < bs.length) :
    (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k)) =
      bytesToWordLE ((bs.drop (8 * k)).take 8) := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base k with
  | h bs ih =>
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      simp only [List.length_cons] at hk hbound
      cases k with
      | zero =>
        have h0 : base + BitVec.ofNat 64 (8 * 0) = base := by simp
        rw [h0, Nat.mul_zero, List.drop_zero]
        rw [getMem_writeBytesAsWords_ne]
        · exact MachineState.getMem_setMem_eq
        · intro k' hk' heq
          simp only [List.length_drop, List.length_cons] at hk'
          have h1 := congrArg BitVec.toNat heq
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : 8 * k' < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + 8 * k' < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1
          omega
      | succ k' =>
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have haddr : base + BitVec.ofNat 64 (8 * (k' + 1)) = (base + 8) + BitVec.ofNat 64 (8 * k') := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_add, hbase8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 8 * (k' + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k' < 2 ^ 64)]
          congr 1; omega
        have hd : (b :: bs').drop (8 * (k' + 1)) = ((b :: bs').drop 8).drop (8 * k') := by
          rw [List.drop_drop]; congr 1; omega
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        rw [haddr, hd]
        exact ih _ hlen _ (base + 8)
          (by rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega) k'
          (by simp only [List.length_drop, List.length_cons]; omega)

/-- The loader's write of `T ++ Z ++ rodataBytes`, for any `T` of the tables' length and any `Z` of the gap's,
puts the legacy bytes at `DATA_BASE`. Stated over variable lists: proved for `denseData` itself, the kernel settled
a comparison by evaluating the data. -/
theorem RodataAt.of_writeBytesAsWords_legacy (s : MachineState) (T Z : List Byte)
    (hT : T.length = DENSE_TABLES_BYTES) (hZ : Z.length = DENSE_GAP_BYTES) :
    RodataAt (s.writeBytesAsWords IMAGE_DATA_BASE (T ++ Z ++ rodataBytes)) := by
  intro i hi
  obtain ⟨hI, hTB, hGAP, hTOP, hLO8, -, -, -⟩ := dense_layout_facts
  have hA : (T ++ Z).length = DENSE_TABLES_BYTES + DENSE_GAP_BYTES := by
    rw [List.length_append, hT, hZ]
  have hlen : (T ++ Z ++ rodataBytes).length = DENSE_TABLES_BYTES + DENSE_GAP_BYTES + 1200 := by
    rw [List.length_append, hA, rodataBytes_length]
  have haddr : DATA_BASE + BitVec.ofNat 64 i =
      IMAGE_DATA_BASE + BitVec.ofNat 64 (DENSE_TABLES_BYTES + DENSE_GAP_BYTES + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hI, DATA_BASE_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hget : (T ++ Z ++ rodataBytes)[DENSE_TABLES_BYTES + DENSE_GAP_BYTES + i]? = rodataBytes[i]? := by
    rw [List.getElem?_append_right (by rw [hA]; exact Nat.le_add_right _ _), hA, Nat.add_sub_cancel_left]
  rw [haddr, getByte_writeBytesAsWords_eq s IMAGE_DATA_BASE _ (by rw [hI]; exact hLO8)
    (by rw [hI, hlen]; omega) (DENSE_TABLES_BYTES + DENSE_GAP_BYTES + i)
    (by rw [hlen]; omega)]
  rw [List.getD_eq_getElem?_getD, ← hget, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some]

/-- The loader's write of the image data puts the legacy bytes at `DATA_BASE`. -/
theorem RodataAt.of_writeBytesAsWords_denseData (s : MachineState) :
    RodataAt (s.writeBytesAsWords IMAGE_DATA_BASE denseData) := by
  unfold denseData
  exact RodataAt.of_writeBytesAsWords_legacy s _ _ denseTables_length_eq
    (by rw [List.length_replicate]; decide)

/-- The sign image's initial state, restated for the dense data (the original held `DATA_BASE` and
`rodataBytes`). -/
theorem initialState_sign_eq (sk : SecretKey) (msg : Message) :
    initialState submission .sign (sk, msg) =
      (((Riscv.initialMachine.writeBytesAsWords IMAGE_DATA_BASE denseData).writeBytesAsWords
        0#64 (bytes sk)).writeBytesAsWords 48#64 (bytes msg)).setReg .x2 IMAGE_DATA_BASE := by
  change (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign)))
        (submission.image .sign).data).writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords 48#64
          (bytes msg)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign))) = _
  simp only [image_sign, signImage_data, dataBase_sign]

/-- The verify image's initial state, restated for the dense data. -/
theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    initialState submission .verify (msg, pk, raw) =
      ((((Riscv.initialMachine.writeBytesAsWords IMAGE_DATA_BASE denseData).writeBytesAsWords
        48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
        80#64 (bytes raw)).setReg .x2 IMAGE_DATA_BASE := by
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify)))
        (submission.image .verify).data).writeBytesAsWords 48#64 (bytes msg)).writeBytesAsWords 32#64
          (bytes pk)).writeBytesAsWords 80#64 (bytes raw)).setReg .x2
            (BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify))) = _
  simp only [image_verify, verifyImage_data, dataBase_verify]

/-- Keygen is the original's (no data, `sp = 2^24`). -/
theorem initialState_keygen_eq (sk : SecretKey) :
    initialState submission .keygen sk =
      ((Riscv.initialMachine.writeBytesAsWords 0x1000000#64 []).writeBytesAsWords
        0#64 (bytes sk)).setReg .x2 0x1000000#64 := by
  have h : initialState submission .keygen sk =
      ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase keygenImage)) []).writeBytesAsWords
        0#64 (bytes sk)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

/-- The loader's `sp` in the sign image is the image data base (the original's was `DATA_BASE`). -/
theorem initialState_sign_sp (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getReg .x2 = IMAGE_DATA_BASE := by
  simp only [initialState_sign_eq, MachineState.getReg_setReg_eq (r := .x2) (by decide)]

/-- The loader's `sp` in the verify image is the image data base (the original's was `DATA_BASE`). -/
theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    (initialState submission .verify (msg, pk, raw)).getReg .x2 = IMAGE_DATA_BASE := by
  simp only [initialState_verify_eq, MachineState.getReg_setReg_eq (r := .x2) (by decide)]

private theorem rodataAt_writeBytesAsWords_below' {s : MachineState} (hro : RodataAt s)
    (base : Word) (bs : List Byte) (hbelow : base.toNat + bs.length + 8 ≤ RODATA_LO) :
    RodataAt (s.writeBytesAsWords base bs) :=
  hro.writeBytesAsWords_below base bs (by omega)

/-- `RodataAt` in the sign image's initial state (the original `CommonSub.rodataAt_initial_sign`, restated). -/
theorem rodataAt_initialState_sign (sk : SecretKey) (msg : Message) :
    RodataAt (initialState submission .sign (sk, msg)) := by
  simp only [initialState_sign_eq]
  have h1 := RodataAt.of_writeBytesAsWords_denseData Riscv.initialMachine
  have h2 := rodataAt_writeBytesAsWords_below' h1 0#64 (bytes sk) (by simp [bytes, RODATA_LO])
  have h3 := rodataAt_writeBytesAsWords_below' h2 48#64 (bytes msg) (by simp [bytes, RODATA_LO])
  exact h3.setReg .x2 IMAGE_DATA_BASE

/-- `RodataAt` in the verify image's initial state (the original `CommonSub.rodataAt_initial_verify`,
restated). -/
theorem rodataAt_initialState_verify (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    RodataAt (initialState submission .verify (msg, pk, raw)) := by
  simp only [initialState_verify_eq]
  have h1 := RodataAt.of_writeBytesAsWords_denseData Riscv.initialMachine
  have h2 := rodataAt_writeBytesAsWords_below' h1 48#64 (bytes msg) (by simp [bytes, RODATA_LO])
  have h3 := rodataAt_writeBytesAsWords_below' h2 32#64 (bytes pk) (by simp [bytes, RODATA_LO])
  have h4 := rodataAt_writeBytesAsWords_below' h3 80#64 (bytes raw) (by simp [bytes, RODATA_LO, SIG_BYTES])
  exact h4.setReg .x2 IMAGE_DATA_BASE

/-! ============================================================================
    SECTION 5: Core Shared Leaf Subroutine Specifications
    ============================================================================ -/

/-! ### 5.1 `hout_nodec` (15 insns: 14 body + 1 `ret`) -/

private def hncBlk : List (BitVec 32) := CODE_hout_nodec.take 14
shrincs_block hncSym := symRun {} hncBlk 0x1000#64 20
private theorem hncIndep : allPcIndep hncBlk = true := rfl
def houtNodeClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12]
private theorem hncPres : regFilePreserved houtNodeClob hncSym.res.st.regs = true := rfl
private theorem hncMemNil : hncSym.res.st.mem = [] := rfl

theorem houtNodeC_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodec) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ t : MachineState,
      Steps image s 15 24 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (loNodeC ans).1 ∧
      t.getReg .x11 = (loNodeC ans).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (loNodeC ans).2.2 ∧
      RegsPreserved houtNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hncBlk := by
    simpa [hncBlk] using CodeAt.sub hcode 0 14 (by decide)
  have hobl : hncSym.res.obligs s := by simp [Result.obligs, hncSym.res, Oblig.all]
  have hst := symRun_reloc hncSym hncIndep hsub s hpc hobl
  set u := hncSym.res.st.toState s (hncSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, hncSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 14 rfl u hupc
  have hregs : RegsPreserved houtNodeClob s u := SymState.regsPreserved hncPres s _
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hncSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, loNodeC]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hncSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change ((s.getMem (ADDR_HOUT + 8#64) <<< 5) >>> 5) = _
    rw [hm8, loNodeC_hi_rv64]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hncSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change rv64_remu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 35#64 +
      (rv64_remu (s.getMem (ADDR_HOUT + 24#64)) 35#64 <<< 4)) 35#64 = _
    rw [hm16, hm24, quintOf_rv64]; rfl
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hncMemNil s _ a

/-! ### 5.2 `hout_nodem` (15 insns: 14 body + 1 `ret`) -/

private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 14
shrincs_block hnmSym := symRun {} hnmBlk 0x1000#64 20
private theorem hnmIndep : allPcIndep hnmBlk = true := rfl
private theorem hnmPres : regFilePreserved houtNodeClob hnmSym.res.st.regs = true := rfl
private theorem hnmMemNil : hnmSym.res.st.mem = [] := rfl

theorem houtNodeM_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ t : MachineState,
      Steps image s 15 24 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (loNodeM ans).1 ∧
      t.getReg .x11 = (loNodeM ans).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (loNodeM ans).2.2 ∧
      RegsPreserved houtNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnmBlk := by
    simpa [hnmBlk] using CodeAt.sub hcode 0 14 (by decide)
  have hobl : hnmSym.res.obligs s := by simp [Result.obligs, hnmSym.res, Oblig.all]
  have hst := symRun_reloc hnmSym hnmIndep hsub s hpc hobl
  set u := hnmSym.res.st.toState s (hnmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, hnmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 14 rfl u hupc
  have hregs : RegsPreserved houtNodeClob s u := SymState.regsPreserved hnmPres s _
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnmSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, loNodeM]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change ((s.getMem (ADDR_HOUT + 8#64) <<< 6) >>> 6) = _
    rw [hm8, loNodeM_hi_rv64]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change rv64_remu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 35#64 +
      (rv64_remu (s.getMem (ADDR_HOUT + 24#64)) 35#64 <<< 4)) 35#64 = _
    rw [hm16, hm24, quintOf_rv64]; rfl
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnmMemNil s _ a

/-! ### 5.3 `hash_merge_c` (16 insns: 14 setup + 1 `ecall` + 1 `ret`) -/

private def hmcBlk : List (BitVec 32) := CODE_hash_merge_c.take 14
shrincs_block hmcSym := symRun {} hmcBlk 0x1000#64 20
private theorem hmcIndep : allPcIndep hmcBlk = true := rfl
def hashMergeCClob : List Reg := [.x5, .x6, .x10, .x11, .x12]
private theorem hmcPres : regFilePreserved hashMergeCClob hmcSym.res.st.regs = true := rfl
def hashBufRange : List (Nat × Nat) := [(0x1000, 0x1060)]

theorem hashMergeC_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_c) (s : MachineState) (hpc : s.pc = base)
    (w0 tree : Word) (l r : NodeC)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = tree)
    (ha2 : s.getReg .x12 = l.1) (ha3 : s.getReg .x13 = l.2.1.zeroExtend 64)
    (ha4 : s.getReg .x14 = quint64 l.2.2)
    (ha5 : s.getReg .x15 = r.1) (ha6 : s.getReg .x16 = r.2.1.zeroExtend 64)
    (ha7 : s.getReg .x17 = quint64 r.2.2) :
    let q := qBlock1 w0 tree l.1 (l.2.1.zeroExtend 64) r.1 (r.2.1.zeroExtend 64) (quint64 l.2.2) (quint64 r.2.2)
    SimRun image s (qQuery q) 16
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeCClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨16, 15 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmcBlk := by
    simpa [hmcBlk] using CodeAt.sub hcode 0 14 (by decide)
  have hobl : hmcSym.res.obligs s := by simp [Result.obligs, hmcSym.res, Oblig.all]
  have hst1 := symRun_reloc hmcSym hmcIndep hsub s hpc hobl
  set u := hmcSym.res.st.toState s (hmcSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, hmcSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeCClob s u := SymState.regsPreserved hmcPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmcSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 14 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmcSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmcSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmcSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmcSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    apply hashInput_eq_qBlock1 u ADDR_HBUF hu10 hu11 (by decide) (by decide) <;>
      simp [hu, SymState.toState_getMem, hmcSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 15) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 15 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg
    rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, q, qBlock1, Query.blocks]; decide

/-! ### 5.4 `hash_merge_m` (20 insns: 18 setup + 1 `ecall` + 1 `ret`) -/

private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
def hashMergeMClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x28]
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl

theorem hashMergeM_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (w0 tree : Word) (l r : NodeM)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = tree)
    (ha2 : s.getReg .x12 = l.1) (ha3 : s.getReg .x13 = l.2.1.zeroExtend 64)
    (ha4 : s.getReg .x14 = quint64 l.2.2)
    (ha5 : s.getReg .x15 = r.1) (ha6 : s.getReg .x16 = r.2.1.zeroExtend 64)
    (ha7 : s.getReg .x17 = quint64 r.2.2) :
    let q := qBlock1 w0 tree (packNodeM l).1 (packNodeM l).2 (packNodeM r).1 (packNodeM r).2 0#64 0#64
    SimRun image s (qQuery q) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlk := by
    simpa [hmmBlk] using CodeAt.sub hcode 0 18 (by decide)
  have hobl : hmmSym.res.obligs s := by simp [Result.obligs, hmmSym.res, Oblig.all]
  have hst1 := symRun_reloc hmmSym hmmIndep hsub s hpc hobl
  set u := hmmSym.res.st.toState s (hmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, hmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    apply hashInput_eq_qBlock1 u ADDR_HBUF hu10 hu11 (by decide) (by decide) <;>
      simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
        ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, packNodeM, quint64]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, q, qBlock1, Query.blocks]; decide

/-! ### 5.5 `run_chain_c` (40 insns): unified Radix-35 `NodeC` chain runner -/

/-- Generic monadic `NodeC` chain matching `bgsGuardChainF`, `bgsEdgeChainF`, and `wotsChainF`. -/
def chainIdealC (w0Base tree : Word) (sh : Nat) : Nat → NodeC → Nat → OracleComp HashSpec NodeC
  | _, node, 0 => pure node
  | start, node, steps + 1 => do
    let w0 := w0Base ||| (BitVec.ofNat 64 start <<< sh)
    let ans ← qQuery (qBlock1 w0 tree node.1 (node.2.1.zeroExtend 64) 0#64 0#64 (quint64 node.2.2) 0#64)
    chainIdealC w0Base tree sh (start + 1) (loNodeC ans) steps

theorem chainIdealC_bounded (w0Base tree : Word) (sh start steps : Nat) (node : NodeC) :
    AllQueriesBounded (chainIdealC w0Base tree sh start node steps) := by
  induction steps generalizing start node with
  | zero => exact trivial
  | succ k ih => exact ⟨by simp [qBlock1, Query.blocks], fun ans => ih (start + 1) (loNodeC ans)⟩

private def rcBlk0 : List (BitVec 32) := CODE_run_chain_c.take 1
private def rcBlkSetup : List (BitVec 32) := (CODE_run_chain_c.drop 1).take 8
private def rcBlkPre : List (BitVec 32) := (CODE_run_chain_c.drop 9).take 11
private def rcBlkPost : List (BitVec 32) := (CODE_run_chain_c.drop 21).take 15
private def rcBlkFin : List (BitVec 32) := (CODE_run_chain_c.drop 36).take 3

shrincs_block rcSym0 := symRun {} rcBlk0 0x1000#64 4
shrincs_block rcSymSetup := symRun {} rcBlkSetup 0x1000#64 12
shrincs_block rcSymPre := symRun {} rcBlkPre 0x1000#64 16
shrincs_block rcSymPost := symRun {} rcBlkPost 0x1000#64 20
shrincs_block rcSymFin := symRun {} rcBlkFin 0x1000#64 8

private theorem rcIndep0 : allPcIndep rcBlk0 = true := rfl
private theorem rcIndepSetup : allPcIndep rcBlkSetup = true := rfl
private theorem rcIndepPre : allPcIndep rcBlkPre = true := rfl
private theorem rcIndepPost : allPcIndep rcBlkPost = true := rfl
private theorem rcIndepFin : allPcIndep rcBlkFin = true := rfl

def runChainCClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x17, .x28, .x29, .x30, .x31]
private theorem rcPres0 : regFilePreserved runChainCClob rcSym0.res.st.regs = true := rfl
private theorem rcPresSetup : regFilePreserved runChainCClob rcSymSetup.res.st.regs = true := rfl
private theorem rcPresPre : regFilePreserved runChainCClob rcSymPre.res.st.regs = true := rfl
private theorem rcPresPost : regFilePreserved runChainCClob rcSymPost.res.st.regs = true := rfl
private theorem rcPresFin : regFilePreserved runChainCClob rcSymFin.res.st.regs = true := rfl
private theorem rcMemNil0 : rcSym0.res.st.mem = [] := rfl
private theorem rcMemNilPost : rcSymPost.res.st.mem = [] := rfl
private theorem rcMemNilFin : rcSymFin.res.st.mem = [] := rfl

private theorem runChainC_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain_c)
    (w0Base tree : Word) (sh : Nat) (hsh : sh < 64) :
    ∀ (steps : Nat) (start : Nat) (hbound : start + (steps + 1) < 2 ^ 64) (node : NodeC) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x28 = node.1 →
      s.getReg .x29 = node.2.1.zeroExtend 64 →
      s.getReg .x30 = quint64 node.2.2 →
      s.getReg .x31 = ADDR_HBUF →
      s.getReg .x13 = w0Base →
      s.getReg .x15 = BitVec.ofNat 64 sh →
      s.getReg .x16 = BitVec.ofNat 64 start →
      s.getReg .x17 = BitVec.ofNat 64 (steps + 1) →
      s.getMem (ADDR_HBUF + 8#64) = tree →
      s.getMem (ADDR_HBUF + 32#64) = 0#64 →
      s.getMem (ADDR_HBUF + 40#64) = 0#64 →
      s.getMem (ADDR_HBUF + 56#64) = 0#64 →
      SimRun image s (chainIdealC w0Base tree sh start node (steps + 1)) (27 * (steps + 1))
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 36) ∧
          t.getReg .x28 = res.1 ∧
          t.getReg .x29 = res.2.1.zeroExtend 64 ∧
          t.getReg .x30 = quint64 res.2.2 ∧
          RegsPreserved runChainCClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨27 * (steps + 1), (35 + ORACLE_QUERY_RISCV_CYCLES) * (steps + 1), steps + 1, steps + 1⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start hbound node s hpc h28 h29 h30 h31 h13 h15 h16 h17 hm8 hm32 hm40 hm56
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) rcBlkPre := by
      simpa [rcBlkPre] using CodeAt.sub hcode 9 11 (by decide)
    have hoblPre : rcSymPre.res.obligs s := by
      simp [Result.obligs, rcSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31, ADDR_HBUF]; decide
    have hst1 := symRun_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
    set u := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hu
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu, SymState.toState_pc, rcSymPre.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hregs1 : RegsPreserved runChainCClob s u := SymState.regsPreserved rcPresPre s _
    have hmem1 : MemEqOutside hashBufRange s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, h31, ADDR_HBUF] at this; omega)
    have hf_ec : fetch image u = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hcode 20 0x00000073#32 rfl u hupc, decode_ecall]
    have hu5 : u.getReg .x5 = 0#64 := by simp [hu, rcSymPre.res, RegFile.get, E.eval]
    have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, rcSymPre.res, RegFile.get, E.eval, h31]
    have hu11 : u.getReg .x11 = 64#64 := by simp [hu, rcSymPre.res, RegFile.get, E.eval]
    have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, rcSymPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hv : hashArgumentsValid u = true :=
      hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [bv_ofNat_toNat_of_lt (lt_trans hsh (by decide)), Nat.mod_eq_of_lt hsh]
    have hq : hashInput u = qBlock1 (w0Base ||| (BitVec.ofNat 64 start <<< sh)) tree
        node.1 (node.2.1.zeroExtend 64) 0#64 0#64 (quint64 node.2.2) 0#64 := by
      apply hashInput_eq_qBlock1 u ADDR_HBUF hu10 hu11 (by decide) (by decide)
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h31, h13, h15, h16, hsh_mod, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), BitVec.or_comm]
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm8
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h28, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h29, ADDR_HBUF]
        rw [if_neg (by decide), if_pos (by decide)]
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm32
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm40
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h30, ADDR_HBUF]
        rw [if_pos (by decide)]
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm56
    have hhash := SimRun.of_hash hf_ec hu5 hv hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) rcBlkPost := by
      simpa [rcBlkPost] using CodeAt.sub hcode 21 15 (by decide)
    have hstep := (SimRun.steps_then hst1 hhash).bind (m₂ := 15)
        (ideal₂ := fun ans => pure (loNodeC ans))
        (P₂ := fun _ ans _ t res c2 =>
          res = loNodeC ans ∧ t.pc = base + BitVec.ofNat 64 (4 * 36) ∧
          t.getReg .x28 = (loNodeC ans).1 ∧
          t.getReg .x29 = (loNodeC ans).2.1.zeroExtend 64 ∧
          t.getReg .x30 = quint64 (loNodeC ans).2.2 ∧
          RegsPreserved runChainCClob (writeHash u ans) t ∧
          (∀ a, t.getMem a = (writeHash u ans).getMem a) ∧
          c2 = ⟨15, 24, 0, 0⟩) (fun t ans c1 hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 21) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      have h12w : (writeHash u ans).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg, hu12]
      have h17w : (writeHash u ans).getReg .x17 = 1#64 := by
        rw [writeHash_getReg]; simp [hu, rcSymPre.res, RegFile.get, E.eval, h17]
      have hoblPost : rcSymPost.res.obligs (writeHash u ans) := by
        simp [Result.obligs, rcSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12w, ADDR_HOUT]; decide
      have hst2 := symRun_reloc rcSymPost rcIndepPost hsubPost (writeHash u ans) hpc2 hoblPost
      have hw := writeHash_getMem_words u ans; rw [hu12] at hw
      refine (SimRun.of_steps_val (loNodeC ans) hst2).conseq le_rfl ?_
      rintro v res c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [SymState.toState_pc, rcSymPost.res, E.eval, BinOp.eval, CmpOp.eval, h17w]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, h12w, hw.1]; rfl
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h12w]
        change ((writeHash u ans).getMem (ADDR_HOUT + 8#64) <<< 5) >>> 5 = _
        rw [hw.2.1, loNodeC_hi_rv64]
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h12w]
        change rv64_remu (rv64_remu ((writeHash u ans).getMem (ADDR_HOUT + 16#64)) 35#64 +
          (rv64_remu ((writeHash u ans).getMem (ADDR_HOUT + 24#64)) 35#64 <<< 4)) 35#64 = _
        rw [hw.2.2.1, hw.2.2.2, quintOf_rv64]; rfl
      · exact SymState.regsPreserved rcPresPost (writeHash u ans) _
      · exact SymState.memEq_of_nil rcMemNilPost (writeHash u ans) _)
    simpa [chainIdealC] using hstep.conseq (by decide) (by
      rintro t res c ⟨v, ans, c1, c2, ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩, _,
        ⟨rfl, hpc', h28', h29', h30', hreg2, hmem2, rfl⟩, _, rfl⟩ _
      refine ⟨hpc', h28', h29', h30', ?_, ?_, ?_⟩
      · intro r hr
        rw [hreg2 r hr, writeHash_getReg, hregs1 r hr]
      · intro a ha
        have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        rw [hmem2 a, writeHash_getMem_ne u ans a]
        · exact hmem1 a ha
        all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      · simp [ExecCost.add, qBlock1, Query.blocks]; decide)
  | succ k ih =>
    intro start hbound node s hpc h28 h29 h30 h31 h13 h15 h16 h17 hm8 hm32 hm40 hm56
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) rcBlkPre := by
      simpa [rcBlkPre] using CodeAt.sub hcode 9 11 (by decide)
    have hoblPre : rcSymPre.res.obligs s := by
      simp [Result.obligs, rcSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31, ADDR_HBUF]; decide
    have hst1 := symRun_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
    set u := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hu
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu, SymState.toState_pc, rcSymPre.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hregs1 : RegsPreserved runChainCClob s u := SymState.regsPreserved rcPresPre s _
    have hmem1 : MemEqOutside hashBufRange s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, h31, ADDR_HBUF] at this; omega)
    have hf_ec : fetch image u = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hcode 20 0x00000073#32 rfl u hupc, decode_ecall]
    have hu5 : u.getReg .x5 = 0#64 := by simp [hu, rcSymPre.res, RegFile.get, E.eval]
    have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, rcSymPre.res, RegFile.get, E.eval, h31]
    have hu11 : u.getReg .x11 = 64#64 := by simp [hu, rcSymPre.res, RegFile.get, E.eval]
    have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, rcSymPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hv : hashArgumentsValid u = true :=
      hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [bv_ofNat_toNat_of_lt (lt_trans hsh (by decide)), Nat.mod_eq_of_lt hsh]
    have hm8u : u.getMem (ADDR_HBUF + 8#64) = tree := by
      simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm8
    have hm32u : u.getMem (ADDR_HBUF + 32#64) = 0#64 := by
      simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm32
    have hm40u : u.getMem (ADDR_HBUF + 40#64) = 0#64 := by
      simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm40
    have hm56u : u.getMem (ADDR_HBUF + 56#64) = 0#64 := by
      simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm56
    have hq : hashInput u = qBlock1 (w0Base ||| (BitVec.ofNat 64 start <<< sh)) tree
        node.1 (node.2.1.zeroExtend 64) 0#64 0#64 (quint64 node.2.2) 0#64 := by
      apply hashInput_eq_qBlock1 u ADDR_HBUF hu10 hu11 (by decide) (by decide)
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h31, h13, h15, h16, hsh_mod, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), BitVec.or_comm]
      · exact hm8u
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h28, ADDR_HBUF]
        rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h29, ADDR_HBUF]
        rw [if_neg (by decide), if_pos (by decide)]
      · exact hm32u
      · exact hm40u
      · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h30, ADDR_HBUF]
        rw [if_pos (by decide)]
      · exact hm56u
    have hhash := SimRun.of_hash hf_ec hu5 hv hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) rcBlkPost := by
      simpa [rcBlkPost] using CodeAt.sub hcode 21 15 (by decide)
    have h1 : SimRun image s
        (qQuery (qBlock1 (w0Base ||| (BitVec.ofNat 64 start <<< sh)) tree
          node.1 (node.2.1.zeroExtend 64) 0#64 0#64 (quint64 node.2.2) 0#64)) 27
        (fun w ans c1 =>
          w.pc = base + BitVec.ofNat 64 (4 * 9) ∧
          w.getReg .x28 = (loNodeC ans).1 ∧ w.getReg .x29 = (loNodeC ans).2.1.zeroExtend 64 ∧
          w.getReg .x30 = quint64 (loNodeC ans).2.2 ∧ w.getReg .x31 = ADDR_HBUF ∧
          w.getReg .x13 = w0Base ∧ w.getReg .x15 = BitVec.ofNat 64 sh ∧
          w.getReg .x16 = BitVec.ofNat 64 (start + 1) ∧ w.getReg .x17 = BitVec.ofNat 64 (k + 1) ∧
          w.getMem (ADDR_HBUF + 8#64) = tree ∧ w.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
          w.getMem (ADDR_HBUF + 40#64) = 0#64 ∧ w.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
          RegsPreserved runChainCClob s w ∧ MemEqOutside hashBufRange s w ∧
          c1 = ⟨27, 35 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
      refine ((SimRun.steps_then hst1 hhash).then_steps_var (M := 15) ?_).conseq (by decide) (fun _ _ _ h _ => h)
      rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 21) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      have h12w : (writeHash u ans).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg, hu12]
      have h16w : (writeHash u ans).getReg .x16 = BitVec.ofNat 64 start := by
        rw [writeHash_getReg]; simp [hu, rcSymPre.res, RegFile.get, E.eval, h16]
      have h17w : (writeHash u ans).getReg .x17 = BitVec.ofNat 64 (k + 2) := by
        rw [writeHash_getReg]; simp [hu, rcSymPre.res, RegFile.get, E.eval, h17]
      have h31w : (writeHash u ans).getReg .x31 = ADDR_HBUF := by
        rw [writeHash_getReg]; simp [hu, rcSymPre.res, RegFile.get, E.eval, h31]
      have hoblPost : rcSymPost.res.obligs (writeHash u ans) := by
        simp [Result.obligs, rcSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12w, ADDR_HOUT]; decide
      have hst2 := symRun_reloc rcSymPost rcIndepPost hsubPost (writeHash u ans) hpc2 hoblPost
      have hw := writeHash_getMem_words u ans; rw [hu12] at hw
      have hsub1 : BitVec.ofNat 64 (k + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k + 1) :=
        bv_add_neg_one (by omega)
      have hne0 : (BitVec.ofNat 64 (k + 1) != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      have hmem2 : ∀ pc a, (rcSymPost.res.st.toState (writeHash u ans) pc).getMem a = (writeHash u ans).getMem a :=
        fun pc a => SymState.memEq_of_nil rcMemNilPost (writeHash u ans) pc a
      have hreg2 := SymState.regsPreserved rcPresPost (writeHash u ans)
      refine ⟨15, 24, _, le_rfl, hst2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [SymState.toState_pc, rcSymPost.res, E.eval, BinOp.eval, CmpOp.eval, h17w, hsub1, hne0, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, h12w, hw.1]; rfl
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h12w]
        change ((writeHash u ans).getMem (ADDR_HOUT + 8#64) <<< 5) >>> 5 = _
        rw [hw.2.1, loNodeC_hi_rv64]
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h12w]
        change rv64_remu (rv64_remu ((writeHash u ans).getMem (ADDR_HOUT + 16#64)) 35#64 +
          (rv64_remu ((writeHash u ans).getMem (ADDR_HOUT + 24#64)) 35#64 <<< 4)) 35#64 = _
        rw [hw.2.2.1, hw.2.2.2, quintOf_rv64]; rfl
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, h31w]
      · rw [hreg2 _ .x13 (by decide), writeHash_getReg, hregs1 .x13 (by decide), h13]
      · rw [hreg2 _ .x15 (by decide), writeHash_getReg, hregs1 .x15 (by decide), h15]
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h16w]
        exact bv_ofNat_add start 1
      · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h17w, hsub1]
      · rw [hmem2 _ _, writeHash_getMem_ne u ans _]
        · exact hm8u
        all_goals (rw [hu12]; decide)
      · rw [hmem2 _ _, writeHash_getMem_ne u ans _]
        · exact hm32u
        all_goals (rw [hu12]; decide)
      · rw [hmem2 _ _, writeHash_getMem_ne u ans _]
        · exact hm40u
        all_goals (rw [hu12]; decide)
      · rw [hmem2 _ _, writeHash_getMem_ne u ans _]
        · exact hm56u
        all_goals (rw [hu12]; decide)
      · intro r hr; rw [hreg2 _ r hr, writeHash_getReg, hregs1 r hr]
      · intro a ha
        have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        rw [hmem2 _ a, writeHash_getMem_ne u ans a]
        · exact hmem1 a ha
        all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      · simp [ExecCost.add, qBlock1, Query.blocks]; decide
    have hcomb := h1.bind (fun w ans _ hP _ => by
      obtain ⟨wpc, w28, w29, w30, w31, w13, w15, w16, w17, wm8, wm32, wm40, wm56, _, _, _⟩ := hP
      exact ih (start + 1) (by omega) (loNodeC ans) w wpc w28 w29 w30 w31 w13 w15 w16 w17 wm8 wm32 wm40 wm56)
    refine hcomb.conseq (by omega) ?_
    rintro t res c ⟨w, ans, c1, c2, hP1, _, hP2, _, rfl⟩ _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hreg1, hmem1, rfl⟩ := hP1
    obtain ⟨hpc2, h28', h29', h30', hreg2, hmem2, rfl⟩ := hP2
    refine ⟨hpc2, h28', h29', h30',
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
      hmem1.trans hmem2, ?_⟩
    simp only [ExecCost.add]; congr 1 <;> ring

/-- Full specification of `run_chain_c` (`CODE_run_chain_c`, 40 insns), valid for ALL `steps` (`0` or `> 0`)! -/
theorem runChainC_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain_c) (s : MachineState) (hpc : s.pc = base)
    (w0Base tree : Word) (sh start steps : Nat) (hsh : sh < 64)
    (hbound : start + steps < 2 ^ 64) (node : NodeC)
    (ha0 : s.getReg .x10 = node.1) (ha1 : s.getReg .x11 = node.2.1.zeroExtend 64)
    (ha2 : s.getReg .x12 = quint64 node.2.2) (ha3 : s.getReg .x13 = w0Base)
    (ha4 : s.getReg .x14 = tree) (ha5 : s.getReg .x15 = BitVec.ofNat 64 sh)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 start) (ha7 : s.getReg .x17 = BitVec.ofNat 64 steps) :
    SimRun image s (chainIdealC w0Base tree sh start node steps) (13 + 27 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = res.1 ∧
        t.getReg .x11 = res.2.1.zeroExtend 64 ∧
        t.getReg .x12 = quint64 res.2.2 ∧
        RegsPreserved runChainCClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 13 + 27 * steps ∧
        c.cycles ≤ 13 + (35 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧ c.calls = steps) := by
  have hsub0 : CodeAt image base rcBlk0 := by simpa [rcBlk0] using CodeAt.sub hcode 0 1 (by decide)
  have hobl0 : rcSym0.res.obligs s := by simp [Result.obligs, rcSym0.res, Oblig.all]
  have hst0 := symRun_reloc rcSym0 rcIndep0 hsub0 s hpc hobl0
  set s0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hs0
  have hreg0 : RegsPreserved runChainCClob s s0 := SymState.regsPreserved rcPres0 s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rcMemNil0 s _
  cases steps with
  | zero =>
    have hpc0 : s0.pc = base + BitVec.ofNat 64 (4 * 39) := by
      simp only [hs0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha7]
      exact bv_reloc_eq base _ _ rfl
    have hret := Steps.of_ret hcode 39 rfl s0 hpc0
    refine (SimRun.of_steps_val node (hst0.trans hret)).conseq (by decide) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, rfl, rfl⟩
    · change s0.getReg .x1 &&& ~~~1#64 = _; rw [hreg0 .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; simp [hs0, rcSym0.res, RegFile.get, E.eval, ha0]
    · rw [MachineState.getReg_setPC]; simp [hs0, rcSym0.res, RegFile.get, E.eval, ha1]
    · rw [MachineState.getReg_setPC]; simp [hs0, rcSym0.res, RegFile.get, E.eval, ha2]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hreg0 r hr
    · intro a _; rw [MachineState.getMem_setPC]; exact hmem0 a
  | succ k =>
    have hne0 : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hpc0 : s0.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hs0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha7, hne0, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkSetup := by
      simpa [rcBlkSetup] using CodeAt.sub hcode 1 8 (by decide)
    have hoblS : rcSymSetup.res.obligs s0 := by
      simp [Result.obligs, rcSymSetup.res, Oblig.all]
    have hstS := symRun_reloc rcSymSetup rcIndepSetup hsubS s0 hpc0 hoblS
    set s1 := rcSymSetup.res.st.toState s0 (rcSymSetup.res.pc.eval s0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
      simp only [hs1, SymState.toState_pc, rcSymSetup.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hregS : RegsPreserved runChainCClob s0 s1 := SymState.regsPreserved rcPresSetup s0 _
    have hmemS : MemEqOutside hashBufRange s0 s1 := by
      apply SymState.memEqOutside s0 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
    have hs0_get : ∀ r : Reg, s0.getReg r = s.getReg r := fun r => by
      simp only [hs0, SymState.toState_getReg, rcSym0.res]; cases r <;> rfl
    have hloop := runChainC_loop hcode w0Base tree sh hsh k start hbound node s1 hpc1
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha0])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha1])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha2])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, ADDR_HBUF])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha3])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha5])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha6])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha7])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hs0_get, ha4, ADDR_HBUF])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
    have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) rcBlkFin := by
      simpa [rcBlkFin] using CodeAt.sub hcode 36 3 (by decide)
    have hrun := (SimRun.steps_then (hst0.trans hstS) hloop).then_steps_var (M := 4)
      (Q := fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = res.1 ∧
        t.getReg .x11 = res.2.1.zeroExtend 64 ∧
        t.getReg .x12 = quint64 res.2.2 ∧
        RegsPreserved runChainCClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 13 + 27 * (k + 1) ∧
        c.cycles ≤ 13 + (35 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1) ∧
        c.blocks = k + 1 ∧ c.calls = k + 1) (fun t res c hP _ => by
      obtain ⟨c', ⟨hpc', h28', h29', h30', hregL, hmemL, rfl⟩, _, rfl⟩ := hP
      have hoblF : rcSymFin.res.obligs t := by simp [Result.obligs, rcSymFin.res, Oblig.all]
      have hstF := symRun_reloc rcSymFin rcIndepFin hsubFin t hpc' hoblF
      set u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with hu
      have hupc : u.pc = base + BitVec.ofNat 64 (4 * 39) := by
        simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      have hret := Steps.of_ret hcode 39 rfl u hupc
      have hregF : RegsPreserved runChainCClob t u := SymState.regsPreserved rcPresFin t _
      have hmemF : ∀ a, u.getMem a = t.getMem a := SymState.memEq_of_nil rcMemNilFin t _
      refine ⟨4, 4, _, le_rfl, Steps.of_eq (hstF.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change u.getReg .x1 &&& ~~~1#64 = _
        rw [hregF .x1 (by decide), hregL .x1 (by decide), hregS .x1 (by decide), hreg0 .x1 (by decide)]
      · rw [MachineState.getReg_setPC]; simp [hu, rcSymFin.res, RegFile.get, E.eval, h28']
      · rw [MachineState.getReg_setPC]; simp [hu, rcSymFin.res, RegFile.get, E.eval, h29']
      · rw [MachineState.getReg_setPC]; simp [hu, rcSymFin.res, RegFile.get, E.eval, h30']
      · intro r hr
        rw [MachineState.getReg_setPC, hregF r hr, hregL r hr, hregS r hr, hreg0 r hr]
      · intro a ha
        rw [MachineState.getMem_setPC, hmemF a, hmemL a ha, hmemS a ha, hmem0 a]
      · simp only [ExecCost.add, rcSym0.res, rcSymSetup.res]; omega
      · simp only [ExecCost.add, rcSym0.res, rcSymSetup.res]; omega
      · simp [ExecCost.add]
      · simp [ExecCost.add])
    exact hrun.conseq (by simp only [rcSym0.res, rcSymSetup.res]; omega) (fun _ _ _ h _ => h)

/-! ============================================================================
    SECTION 6: `evalWithAnswerFn` Bridges, `chainIdealC` Specializations,
    `RodataAt` Table Getters, and `ADDR_NARR` Node Array Predicates
    ============================================================================ -/

@[simp] theorem evalWithAnswerFn_qQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (qQuery q) = h q := by
  simp [qQuery, evalWithAnswerFn]

theorem evalWithAnswerFn_chainIdealC_wots (h : Hash) (layer : Fin 4) (lf ch : Nat)
    (ta : Word) (start steps : Nat) (hst : start + steps ≤ 256) (node : NodeC) :
    evalWithAnswerFn h (chainIdealC (w0WotsStep layer.val lf ch 0) ta 32 start node steps) =
      wotsChainF h layer lf ch ta start node steps := by
  induction steps generalizing start node with
  | zero => simp [chainIdealC, wotsChainF]
  | succ k ih =>
    simp only [chainIdealC, wotsChainF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have hw0 : w0WotsStep layer.val lf ch 0 ||| (BitVec.ofNat 64 start <<< 32) =
        w0WotsStep layer.val lf ch start := by
      unfold w0WotsStep
      have h1 : 24 + 2 ^ 8 * (layer.val % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256) +
          2 ^ 32 * (0 % 256) < 2 ^ 32 := by omega
      rw [bv_or_shift_eq_add h1 (by decide) (by omega)]
      congr 1; rw [Nat.mod_eq_of_lt (by omega : start < 256)]; ring
    rw [hw0]
    exact ih (start + 1) (by omega) _

theorem evalWithAnswerFn_chainIdealC_bgsGuard (h : Hash) (ri ow lf : Nat)
    (tIdx : Word) (start steps : Nat) (hst : start + steps ≤ 32) (node : NodeC) :
    evalWithAnswerFn h (chainIdealC (w0BgsGuard ri ow lf 0) tIdx 24 start node steps) =
      bgsGuardChainF h ri ow lf tIdx start node steps := by
  induction steps generalizing start node with
  | zero => simp [chainIdealC, bgsGuardChainF]
  | succ k ih =>
    simp only [chainIdealC, bgsGuardChainF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have hw0 : w0BgsGuard ri ow lf 0 ||| (BitVec.ofNat 64 start <<< 24) =
        w0BgsGuard ri ow lf start := by
      unfold w0BgsGuard
      have h1 : 4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) +
          2 ^ 24 * (0 % 32) < 2 ^ 24 := by omega
      rw [bv_or_shift_eq_add h1 (by decide) (by omega)]
      congr 1; rw [Nat.mod_eq_of_lt (by omega : start < 32)]; ring
    rw [hw0]
    exact ih (start + 1) (by omega) _

theorem evalWithAnswerFn_chainIdealC_bgsEdge (h : Hash) (ri ow d idx : Nat)
    (tIdx : Word) (start steps : Nat) (hst : start + steps ≤ 32) (node : NodeC) :
    evalWithAnswerFn h (chainIdealC (w0BgsEdge ri ow d idx 0) tIdx 28 start node steps) =
      bgsEdgeChainF h ri ow d idx tIdx start node steps := by
  induction steps generalizing start node with
  | zero => simp [chainIdealC, bgsEdgeChainF]
  | succ k ih =>
    simp only [chainIdealC, bgsEdgeChainF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have hw0 : w0BgsEdge ri ow d idx 0 ||| (BitVec.ofNat 64 start <<< 28) =
        w0BgsEdge ri ow d idx start := by
      unfold w0BgsEdge
      have h1 : 12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (idx % 32) + 2 ^ 28 * (0 % 32) < 2 ^ 28 := by omega
      rw [bv_or_shift_eq_add h1 (by decide) (by omega)]
      congr 1; rw [Nat.mod_eq_of_lt (by omega : start < 32)]; ring
    rw [hw0]
    exact ih (start + 1) (by omega) _

/-- `HT_WOTS_BASE[l]`: starting chain-node index in `ADDR_NARR` for layer `l`'s WOTS chains. -/
def htWotsBase : Fin 4 → Nat
  | ⟨0, _⟩ => 49
  | ⟨1, _⟩ => 72
  | ⟨2, _⟩ => 94
  | ⟨3, _⟩ => 115

/-- `HT_AUTH_BASE[l]`: starting node index in `ADDR_NARR` (`136 + merkleIdx`) for layer `l`'s auth path. -/
def htAuthBase : Fin 4 → Nat
  | ⟨0, _⟩ => 140
  | ⟨1, _⟩ => 150
  | ⟨2, _⟩ => 160
  | ⟨3, _⟩ => 169

/-- Byte address of the first 32-byte count descriptor for this layer. -/
def denseCountBase : Fin 4 → Nat
  | ⟨0, _⟩ => DENSE_COUNT_BASE_0.toNat
  | ⟨1, _⟩ => DENSE_COUNT_BASE_1.toNat
  | ⟨2, _⟩ => DENSE_COUNT_BASE_2.toNat
  | ⟨3, _⟩ => DENSE_COUNT_BASE_3.toNat

/-- Byte address of layer `l`'s split table (entry `u` at `+ 16 * (u - F5d.splitLo l)`, low word first). -/
def denseSplitBase : Fin 4 → Nat
  | ⟨0, _⟩ => DENSE_SPLIT_BASE_0.toNat
  | ⟨1, _⟩ => DENSE_SPLIT_BASE_1.toNat
  | ⟨2, _⟩ => DENSE_SPLIT_BASE_2.toNat
  | ⟨3, _⟩ => DENSE_SPLIT_BASE_3.toNat

/-- All 16 u64 fields of `HT_PARAMS[l]` stored at `DATA_BASE + 128 * l`. Dense images: fields 4 to 9 hold
`T * C` (low, high word), the count and split table addresses, the 32-byte count descriptor stride and
`u0 | m << 32` (`m = u1 - u0 + 1`); field 11 is the new `htP`. -/
def htParamField (l : Fin 4) (f : Fin 16) : Nat :=
  match f.val with
  | 0 => htH l
  | 1 => htN l
  | 2 => htL l
  | 3 => htW l
  | 4 => (F5d.denseT l * layerCount l) % 2 ^ 64
  | 5 => (F5d.denseT l * layerCount l) / 2 ^ 64
  | 6 => denseCountBase l
  | 7 => denseSplitBase l
  | 8 => 32
  | 9 => F5d.splitLo l + 2 ^ 32 * (F5d.splitHi l + 1 - F5d.splitLo l)
  | 10 => htTargetSum l
  | 11 => htP l
  | 12 => htShift l
  | 13 => htCtrCap l
  | 14 => htWotsBase l
  | _ => htAuthBase l

private theorem checkHtParams :
    (List.finRange 4).all (fun l =>
      (List.finRange 16).all (fun f =>
        rodataWord (16 * l.val + f.val) == BitVec.ofNat 64 (htParamField l f))) = true := by
  decide +kernel

theorem rodataWord_htParam (l : Fin 4) (f : Fin 16) :
    rodataWord (16 * l.val + f.val) = BitVec.ofNat 64 (htParamField l f) := by
  have h1 := List.all_eq_true.mp checkHtParams l (List.mem_finRange l)
  have h2 := List.all_eq_true.mp h1 f (List.mem_finRange f)
  exact eq_of_beq h2

theorem RodataAt.htParam {s : MachineState} (h : RodataAt s) (l : Fin 4) (f : Fin 16) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val)) =
      BitVec.ofNat 64 (htParamField l f) := by
  have hk : 8 * (16 * l.val + f.val) + 8 ≤ 1200 := by have := l.isLt; have := f.isLt; omega
  have h1 := h.getMem_word (16 * l.val + f.val) hk
  rw [rodataWord_htParam l f] at h1
  simpa only [show 8 * (16 * l.val + f.val) = 128 * l.val + 8 * f.val by omega] using h1

/-- Expected bytes of `SHAPE_META[sh]` (`sh ∈ Fin 4`, 8 bytes each at `DATA_BASE + 544 + 8 * sh`). -/
def shapeCapByte (sh : Fin 4) (j : Fin 5) : Nat :=
  match sh.val with
  | 0 => if h : j.val < 4 then r0Caps ⟨j.val, h⟩ else 0
  | 1 => if h : j.val < 4 then rglCaps ⟨j.val, h⟩ else 0
  | 2 => rgCaps j
  | _ => if h : j.val < 4 then rlCaps ⟨j.val, h⟩ else 0

def shapeLen : Fin 4 → Nat
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 4

def shapeSum : Fin 4 → Nat
  | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 12 | ⟨3, _⟩ => 17

def shapeSwRow : Fin 4 → Nat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 13

def shapeSwFn (sh : Fin 4) : Nat → Nat → Nat :=
  match sh.val with
  | 0 => suffixWays0
  | 1 => suffixWaysGL
  | 2 => suffixWaysG
  | _ => suffixWaysL

private theorem checkShapeCaps :
    (List.finRange 4).all (fun sh =>
      (List.finRange 5).all (fun j =>
        rodataBytes.getD (544 + 8 * sh.val + j.val) 0#8 ==
          BitVec.ofNat 8 (shapeCapByte sh j))) = true := by
  decide +kernel

theorem RodataAt.shapeCap {s : MachineState} (h : RodataAt s) (sh : Fin 4) (j : Fin 5) :
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + j.val)) =
      BitVec.ofNat 8 (shapeCapByte sh j) := by
  rw [h (544 + 8 * sh.val + j.val) (by have := sh.isLt; have := j.isLt; omega)]
  have h1 := List.all_eq_true.mp checkShapeCaps sh (List.mem_finRange sh)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact eq_of_beq h2

private theorem checkShapeMeta :
    (List.finRange 4).all (fun sh =>
      (rodataBytes.getD (544 + 8 * sh.val + 5) 0#8 == BitVec.ofNat 8 (shapeLen sh)) &&
      (rodataBytes.getD (544 + 8 * sh.val + 6) 0#8 == BitVec.ofNat 8 (shapeSum sh)) &&
      (rodataBytes.getD (544 + 8 * sh.val + 7) 0#8 == BitVec.ofNat 8 (9 * shapeSwRow sh))) = true := by
  decide +kernel

theorem RodataAt.shapeMeta {s : MachineState} (h : RodataAt s) (sh : Fin 4) :
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + 5)) = BitVec.ofNat 8 (shapeLen sh) ∧
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + 6)) = BitVec.ofNat 8 (shapeSum sh) ∧
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + 7)) = BitVec.ofNat 8 (9 * shapeSwRow sh) := by
  have hm := List.all_eq_true.mp checkShapeMeta sh (List.mem_finRange sh)
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  refine ⟨?_, ?_, ?_⟩
  · rw [h _ (by have := sh.isLt; omega)]; exact hm.1.1
  · rw [h _ (by have := sh.isLt; omega)]; exact hm.1.2
  · rw [h _ (by have := sh.isLt; omega)]; exact hm.2

private theorem checkSwHalfs :
    (List.finRange 4).all (fun sh =>
      (List.range (shapeLen sh)).all (fun k =>
        (List.range (shapeSum sh + 1)).all (fun rem =>
          let hidx := 288 + 18 * (shapeSwRow sh + k) + rem
          extractHalfword (rodataWord (hidx / 4)) (hidx % 4) ==
            BitVec.ofNat 16 (shapeSwFn sh (k + 1) rem)))) = true := by
  decide +kernel

theorem RodataAt.getHalfword_eq {s : MachineState} (h : RodataAt s) (hidx : Nat) (hh : 2 * hidx + 2 ≤ 1200) :
    s.getHalfword (DATA_BASE + BitVec.ofNat 64 (2 * hidx)) =
      extractHalfword (rodataWord (hidx / 4)) (hidx % 4) := by
  have hk : 8 * (hidx / 4) + 8 ≤ 1200 := by omega
  have hw := h.getMem_word (hidx / 4) hk
  unfold MachineState.getHalfword
  have hal : alignToDword (DATA_BASE + BitVec.ofNat 64 (2 * hidx)) =
      DATA_BASE + BitVec.ofNat 64 (8 * (hidx / 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hbo : byteOffset (DATA_BASE + BitVec.ofNat 64 (2 * hidx)) / 2 = hidx % 4 := by
    simp only [byteOffset_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hal, hbo, hw]

theorem RodataAt.swHalf {s : MachineState} (h : RodataAt s) (sh : Fin 4)
    (k : Nat) (hk : k < shapeLen sh) (rem : Nat) (hrem : rem ≤ shapeSum sh) :
    s.getHalfword (DATA_BASE + BitVec.ofNat 64 (576 + 36 * (shapeSwRow sh + k) + 2 * rem)) =
      BitVec.ofNat 16 (shapeSwFn sh (k + 1) rem) := by
  set hidx := 288 + 18 * (shapeSwRow sh + k) + rem
  have h2 : 576 + 36 * (shapeSwRow sh + k) + 2 * rem = 2 * hidx := by omega
  have hh : 2 * hidx + 2 ≤ 1200 := by
    fin_cases sh <;> simp [hidx, shapeLen, shapeSum, shapeSwRow] at hk hrem ⊢ <;> omega
  rw [h2, h.getHalfword_eq hidx hh]
  have h1 := List.all_eq_true.mp checkSwHalfs sh (List.mem_finRange sh)
  have h2' := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  have h3 := List.all_eq_true.mp h2' rem (List.mem_range.mpr (by omega))
  exact eq_of_beq h3

/-- Node entry predicates in `ADDR_NARR` (stride 32 bytes: `+0 = lo`, `+8 = hi`, `+16 = q`). -/
def NarrNodeC (s : MachineState) (idx : Nat) (n : NodeC) : Prop :=
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = n.1 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8)) = n.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 16)) = quint64 n.2.2

def NarrNodeM (s : MachineState) (idx : Nat) (n : NodeM) : Prop :=
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = n.1 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8)) = n.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 16)) = quint64 n.2.2

/-- Full unpacked signature state in `ADDR_NARR`, `ADDR_SALT`, `ADDR_CTRS`. -/
def SigInMem (s : MachineState) (sig : Sig) : Prop :=
  (∀ i : Fin N_CHAIN, NarrNodeC s i.val (sigChainNode sig i)) ∧
  (∀ j : Fin N_MERKLE, NarrNodeM s (N_CHAIN + j.val) (sigMerkleNode sig j)) ∧
  s.getMem ADDR_SALT = saltLo sig.salt ∧
  s.getMem (ADDR_SALT + 8#64) = saltHi sig.salt ∧
  s.getMem (ADDR_SALT + 16#64) = 0#64 ∧
  (∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = (sig.ht l).ctr.zeroExtend 64)

/-! ### Zero padding of the last word written by `writeBytesAsWords` -/

theorem getByte_writeBytesAsWords_pad (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + bs.length + 8 < 2 ^ 64)
    (i : Nat) (hi1 : bs.length ≤ i) (hi2 : i < 8 * ((bs.length + 7) / 8)) :
    (s.writeBytesAsWords base bs).getByte (base + BitVec.ofNat 64 i) = 0#8 := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base i with
  | h bs ih =>
    cases bs with
    | nil => simp at hi2
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      by_cases hi8 : i < 8
      · have haddr : base + BitVec.ofNat 64 i = BitVec.ofNat 64 (base.toNat + (8 * 0 + i)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [haddr, getByte_aligned_eq _ base hal 0 i hi8 (by simp only [List.length_cons] at hbound; omega),
          show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [getMem_writeBytesAsWords_ne]
        · rw [MachineState.getMem_setMem_eq, extractByte_bytesToWordLE _ i hi8]
          have hnone : ((b :: bs').take 8)[i]? = none := by
            apply List.getElem?_eq_none
            simp only [List.length_take, List.length_cons] at hi1 ⊢; omega
          rw [hnone]; rfl
        · intro k hk; simp only [List.length_drop, List.length_cons] at hk hbound
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
      · simp only [List.length_cons] at hbound hi1 hi2
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have haddr : base + BitVec.ofNat 64 i = (base + 8) + BitVec.ofNat 64 (i - 8) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + (i - 8) < 2 ^ 64)]; omega
        rw [haddr]
        exact ih _ hlen _ (base + 8) (by rw [hbase8]; omega)
          (by rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega) (i - 8)
          (by simp only [List.length_drop, List.length_cons]; omega)
          (by simp only [List.length_drop, List.length_cons]; omega)

/-- The 4 bytes after a 2844-byte buffer written at 80 by `writeBytesAsWords` are 0. -/
theorem getByte_writeBytesAsWords_bytes_pad2844 (s : MachineState) (v : Bytes 2844) (i : Nat) (hi : i < 4) :
    (s.writeBytesAsWords 80#64 (bytes v)).getByte (80#64 + BitVec.ofNat 64 (2844 + i)) = 0#8 := by
  have hlen : (bytes v).length = 2844 := by simp [bytes]
  exact getByte_writeBytesAsWords_pad s 80#64 (bytes v) (by decide) (by rw [hlen]; decide) (2844 + i)
    (by rw [hlen]; omega) (by rw [hlen]; omega)

end ShrincsGolfCandidate.F5_2871.Machine.Base
