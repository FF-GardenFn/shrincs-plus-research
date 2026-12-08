import ShrincsGolfCandidate.Bgs4.Machine.RvTactic
import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
import ShrincsGolfCandidate.Bgs4.Wire

/-!
# `S = 2,883 B` (`9L5`) RV64IM verification framework and leaf subroutine library (`Base.lean`)

Carry1 (2,874-byte entry): a copy of the accepted 2,881-byte leader's `Bgs4/Machine/Base.lean` (the
organizer's repository, Apache License 2.0), unchanged except for the section "Carry1: the decoder group",
which adds the six code aliases of the dense decoder group and their `CodeAt` witnesses in both images, in the
form of the earlier accepted family's `Base.lean` (same repository, its lines 709-795), on the Carry1
`AutoLayout` names.

Port onto the `9L5` (`S = 2,883 B`, `A = 21,464 B`) images. No dependency on
`Codebook` or `Scheme`; it compiles on top of `Params` / `Wire` / `Images` / `AutoLayout`:
1. `hashCalls`, `ExecCost`, `ExecSim`, `SimRun`: exact query-lockstep simulation (unchanged).
2. PC-independent relocation (`Steps.relocate`, `symRun_reloc`, `pathRun_reloc`, `Steps.of_ret`,
   `Steps.of_jal_ra`) (unchanged).
3. Code slices of every leaf routine, defined from `AutoLayout`'s generated `*_CODE_*` slices, with
   `CodeAt` witnesses in every image that contains the routine.
4. Memory frame, sub-word, `writeHash`, `readBuffer` ↔ `Wire.packWords` / `Wire.mkQuery`,
   `writeBytesAsWords`, the `9L5` select table frame `SelTableAt`, and direct sub-word steppers.
5. `9L5` leaf specs: `run_chain` (`thr`-split reduction `step1NodeOf` (`w2 % 150`) / `chainNodeOf`
   (`w2 % 138`)), `hout_red` (`chainNodeOf` / `merkleNodeOf` of `HOUT`, radix `138`), `write_sig_node` /
   `read_sig_node` (`NARR[idx]`, `180` entries, 32-byte stride), the inline 7-instruction `chain_idx` map, and
   the raw 97-bit counter-mode `R` increment (`R_{i+1} = (R_i + 1) mod 2^97`, `rAt`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images

/-! ============================================================================
    SECTION 1: Hash Call Counting, Exact Lockstep Simulation, and `SimRun`
    ============================================================================ -/

/-- Direct alias for `HashSpec.query q` (definitionally equal to `Scheme.qQuery q`). -/
abbrev qQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

/-- Exact total 64-byte compressions (blocks) spent along a fixed-hash execution
    (definitionally equal to `Scheme.qBlocks`). -/
def qBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.blocks + next (h q)) p

@[simp] theorem qBlocks_pure {α : Type} (h : Hash) (a : α) :
    qBlocks h (pure a) = 0 := rfl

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

/-- Exact number of oracle queries made along a fixed-hash execution. -/
def hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

@[simp] theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    hashCalls h (pure a) = 0 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    hashCalls h (p >>= k) = hashCalls h p + hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [hashCalls]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + hashCalls h (f (h q) >>= k) =
      (1 + hashCalls h (f (h q))) + hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

@[simp] theorem hashCalls_qQuery (h : Hash) (q : Query) :
    hashCalls h (qQuery q) = 1 := rfl

@[simp] theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_bind_pure_comp, hashCalls_bind]
  simp

@[simp] theorem qBlocks_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    qBlocks h (f <$> p) = qBlocks h p := by
  rw [map_eq_bind_pure_comp, qBlocks_bind]
  simp

/-- Accumulated execution costs for a simulated RV64IM fragment. -/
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

/-- Exact query-for-query lockstep bisimulation between `exec : OracleComp HashSpec Execution`
    and an ideal `OracleComp HashSpec β`, tracking total compression blocks and hash calls
    along every oracle-answer branch. -/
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
      (qBlocks h ideal) (hashCalls h ideal) := by
  induction hsim with
  | pure hab => simpa [qBlocks, hashCalls] using hab
  | @query_bind R' q f g _ ih =>
    have hq := ih (h q)
    simp only [evalWithAnswerFn_bind]
    have hb : qBlocks h (HashSpec.query q >>= g) = q.blocks + qBlocks h (g (h q)) := rfl
    have hc : hashCalls h (HashSpec.query q >>= g) = 1 + hashCalls h (g (h q)) := rfl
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
    hashCalls h exec = hashCalls h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind R' q f g _ ih =>
    change 1 + hashCalls h (f (h q)) = 1 + hashCalls h (g (h q))
    rw [ih (h q)]

theorem ExecSim.simulateQ_map {β γ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (impl : QueryImpl HashSpec m)
    (f : Execution → γ) (g : β → γ)
    (hfg : ∀ e b blks calls, R e b blks calls → f e = g b) :
    f <$> simulateQ impl exec = g <$> simulateQ impl ideal := by
  induction hsim with
  | pure hab =>
    simp [hfg _ _ _ _ hab]
  | @query_bind R' q k₁ k₂ _ ih =>
    simp only [simulateQ_bind, simulateQ_query, map_bind]
    congr 1
    funext a
    exact ih a (fun e b blks calls hr => hfg e b _ _ hr)

theorem ExecSim.withRandomOracle_map {β γ : Type}
    {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (f : Execution → γ) (g : β → γ)
    (hfg : ∀ e b blks calls, R e b blks calls → f e = g b) :
    f <$> withRandomOracle exec = g <$> withRandomOracle ideal := by
  unfold withRandomOracle
  have hsim' := hsim.simulateQ_map HashSpec.randomOracle f g hfg
  have hrun := congrArg (fun x => StateT.run' x (∅ : QueryCache HashSpec)) hsim'
  have hrun_map : ∀ {α₁ α₂ : Type} (fn : α₁ → α₂)
      (m : StateT (QueryCache HashSpec) ProbComp α₁) (st : QueryCache HashSpec),
      StateT.run' (fn <$> m) st = fn <$> StateT.run' m st := by
    intro α₁ α₂ fn m st
    change Prod.fst <$> (do let (a, s') ← m st; Pure.pure (fn a, s')) =
           fn <$> (Prod.fst <$> m st)
    simp [map_eq_bind_pure_comp, bind_assoc]
  rwa [hrun_map, hrun_map] at hrun

/-- Execute a HALT `ecall` (`t0 = x5 = 1`). -/
theorem execute_halt {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := if s.getReg .x10 = 0 then .success else .failure,
             state := s, cycles := 1, compressions := 0 } := by
  simp [Riscv.execute, hf, ht0]

/-- Continuation-passing lockstep simulation of an RV64IM fragment `s` against `ideal`. -/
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

/-- Complete a `SimRun` at a HALT `ecall` (`x5 = 1`) into a full `ExecSim` theorem! -/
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
    SECTION 2: PC-Independent Relocation and Code Slicing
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

/-- Instructions whose behavior commutes with shifting `pc` by a constant offset `δ`. -/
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
    (s.setPC pc).setReg r v = (s.setReg r v).setPC pc := by
  cases r <;> rfl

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
    memoryArgumentsValid (s.setPC pc) i = memoryArgumentsValid s i := by
  cases i <;> rfl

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
      rw [hget] at hf
      dsimp only at hf
      have hmem : word ∈ code := List.mem_of_getElem? hget
      have hind : pcIndep i = true := by
        have hall := List.all_eq_true.mp hindep word hmem
        simpa [hf] using hall
      set idx := (u.pc.toNat - 0x1000) / 4
      have hupc : u.pc.toNat = 0x1000 + 4 * idx := by omega
      have hidx_lt : idx < code.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget
        cases hget
      have hpc_eq : u.pc + (base - 0x1000#64) = base + BitVec.ofNat 64 (4 * idx) := by
        have hb1 := hcode.1
        have hb3 := hcode.2.2.1
        have hsub_toNat : (base - 0x1000#64).toNat = base.toNat - 0x1000 := by
          rw [BitVec.toNat_sub]
          have h1000 : (0x1000#64).toNat = 0x1000 := rfl
          have hblt := base.isLt
          rw [h1000]; omega
        have h4i : 4 * idx < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsub_toNat, hupc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h4i]
        have heq : 0x1000 + 4 * idx + (base.toNat - 0x1000) = base.toNat + 4 * idx := by omega
        rw [heq]
      have hf' : fetch image (u.setPC (u.pc + (base - 0x1000#64))) = some i := by
        rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq, hf]
      have hs' := ordinaryStep_reloc (base - 0x1000#64) hind hs
      exact Steps.step hf' hs' ih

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
  | cons p ws ih =>
    rcases p with ⟨k, v⟩
    simp [memEval, Addr.eval_setPC, E.eval_setPC, ih]

theorem Oblig.holds_setPC (s : MachineState) (pc : Word) (o : Oblig) :
    o.holds (s.setPC pc) ↔ o.holds s := by
  cases o <;> simp [Oblig.holds, Addr.eval_setPC, E.eval_setPC]

theorem Oblig.all_setPC (s : MachineState) (pc : Word) (os : List Oblig) :
    Oblig.all (s.setPC pc) os ↔ Oblig.all s os := by
  simp [Oblig.all_iff, Oblig.holds_setPC]

theorem SymState.toState_setPC_base (σ : SymState) (s : MachineState) (pc₀ pc₁ : Word) :
    σ.toState (s.setPC pc₀) pc₁ = σ.toState s pc₁ := by
  apply MachineState.ext' <;> try rfl
  · funext r
    simp only [SymState.toState, E.eval_setPC]
    split_ifs <;> rfl
  · funext a
    exact memEval_setPC s pc₀ σ.mem a

/-- One-line relocated symbolic basic-block execution: run `symRun` once at `0x1000#64`
    and apply it at ANY base address `pc` in ANY `image` with `CodeAt image pc sub`! -/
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
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by
      rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

/-- One-line relocated `pathRun` execution. -/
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
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by
      rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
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

/-- Single step for `ret` (`jalr x0, ra, 0 = 0x00008067`). -/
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

/-- Single step for `jal ra, off` (`call target`). -/
theorem Steps.of_jal_ra {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)


/-! ### Shared Subroutine Code Slices and `CodeAt` Witnesses -/

/-! ### Shared subroutine code slices and `CodeAt` witnesses (from `AutoLayout`) -/

def initTablesCode       : List (BitVec 32) := AutoLayout.SG_CODE_init_tables
def bgsBuildDpCode       : List (BitVec 32) := AutoLayout.SG_CODE_bgs_build_dp
def bgsUnrankCode        : List (BitVec 32) := AutoLayout.SG_CODE_bgs_unrank
def bgsCheckHMsgCode     : List (BitVec 32) := AutoLayout.SG_CODE_bgs_check_hmsg
def bgsExtractRanksCode  : List (BitVec 32) := AutoLayout.SG_CODE_bgs_extract_ranks
def decodeWotsCode       : List (BitVec 32) := AutoLayout.SG_CODE_decode_wots
def runChainCode         : List (BitVec 32) := AutoLayout.KG_CODE_run_chain
def houtRedCode          : List (BitVec 32) := AutoLayout.KG_CODE_hout_red
def writeSigNodeCode     : List (BitVec 32) := AutoLayout.KG_CODE_write_sig_node
def readSigNodeCode      : List (BitVec 32) := AutoLayout.SG_CODE_read_sig_node
def bgsEdgeGuardCode     : List (BitVec 32) := AutoLayout.SG_CODE_bgs_edge_guard
def mulAddLimbsCode      : List (BitVec 32) := AutoLayout.SG_CODE_muladd_limbs
def putBitsCode          : List (BitVec 32) := AutoLayout.SG_CODE_put_bits
def packSigCode          : List (BitVec 32) := AutoLayout.SG_CODE_pack_sig
def getBitsCode          : List (BitVec 32) := AutoLayout.VR_CODE_get_bits
def divModLimbsCode      : List (BitVec 32) := AutoLayout.VR_CODE_divmod_limbs
def unpackSigCode        : List (BitVec 32) := AutoLayout.VR_CODE_unpack_sig

set_option maxRecDepth 100000 in
theorem codeAt_initTables_sign : CodeAt signImage AutoLayout.SG_PC_init_tables initTablesCode :=
  AutoLayout.codeAt_SG_init_tables
set_option maxRecDepth 100000 in
theorem codeAt_initTables_verify : CodeAt verifyImage AutoLayout.VR_PC_init_tables initTablesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_bgsBuildDp_sign : CodeAt signImage AutoLayout.SG_PC_bgs_build_dp bgsBuildDpCode :=
  AutoLayout.codeAt_SG_bgs_build_dp
set_option maxRecDepth 100000 in
theorem codeAt_bgsBuildDp_verify : CodeAt verifyImage AutoLayout.VR_PC_bgs_build_dp bgsBuildDpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_bgsUnrank_sign : CodeAt signImage AutoLayout.SG_PC_bgs_unrank bgsUnrankCode :=
  AutoLayout.codeAt_SG_bgs_unrank
set_option maxRecDepth 100000 in
theorem codeAt_bgsUnrank_verify : CodeAt verifyImage AutoLayout.VR_PC_bgs_unrank bgsUnrankCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_bgsCheckHMsg_sign : CodeAt signImage AutoLayout.SG_PC_bgs_check_hmsg bgsCheckHMsgCode :=
  AutoLayout.codeAt_SG_bgs_check_hmsg
set_option maxRecDepth 100000 in
theorem codeAt_bgsCheckHMsg_verify : CodeAt verifyImage AutoLayout.VR_PC_bgs_check_hmsg bgsCheckHMsgCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_bgsExtractRanks_sign : CodeAt signImage AutoLayout.SG_PC_bgs_extract_ranks bgsExtractRanksCode :=
  AutoLayout.codeAt_SG_bgs_extract_ranks
set_option maxRecDepth 100000 in
theorem codeAt_bgsExtractRanks_verify : CodeAt verifyImage AutoLayout.VR_PC_bgs_extract_ranks bgsExtractRanksCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_decodeWots_sign : CodeAt signImage AutoLayout.SG_PC_decode_wots decodeWotsCode :=
  AutoLayout.codeAt_SG_decode_wots
set_option maxRecDepth 100000 in
theorem codeAt_decodeWots_verify : CodeAt verifyImage AutoLayout.VR_PC_decode_wots decodeWotsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_runChain_keygen : CodeAt keygenImage AutoLayout.KG_PC_run_chain runChainCode :=
  AutoLayout.codeAt_KG_run_chain
set_option maxRecDepth 100000 in
theorem codeAt_runChain_sign : CodeAt signImage AutoLayout.SG_PC_run_chain runChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_runChain_verify : CodeAt verifyImage AutoLayout.VR_PC_run_chain runChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_houtRed_keygen : CodeAt keygenImage AutoLayout.KG_PC_hout_red houtRedCode :=
  AutoLayout.codeAt_KG_hout_red
set_option maxRecDepth 100000 in
theorem codeAt_houtRed_sign : CodeAt signImage AutoLayout.SG_PC_hout_red houtRedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_houtRed_verify : CodeAt verifyImage AutoLayout.VR_PC_hout_red houtRedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_writeSigNode_keygen : CodeAt keygenImage AutoLayout.KG_PC_write_sig_node writeSigNodeCode :=
  AutoLayout.codeAt_KG_write_sig_node
set_option maxRecDepth 100000 in
theorem codeAt_writeSigNode_sign : CodeAt signImage AutoLayout.SG_PC_write_sig_node writeSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_writeSigNode_verify : CodeAt verifyImage AutoLayout.VR_PC_write_sig_node writeSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_readSigNode_sign : CodeAt signImage AutoLayout.SG_PC_read_sig_node readSigNodeCode :=
  AutoLayout.codeAt_SG_read_sig_node
set_option maxRecDepth 100000 in
theorem codeAt_readSigNode_verify : CodeAt verifyImage AutoLayout.VR_PC_read_sig_node readSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_bgsEdgeGuard_sign : CodeAt signImage AutoLayout.SG_PC_bgs_edge_guard bgsEdgeGuardCode :=
  AutoLayout.codeAt_SG_bgs_edge_guard
set_option maxRecDepth 100000 in
theorem codeAt_mulAddLimbs_sign : CodeAt signImage AutoLayout.SG_PC_muladd_limbs mulAddLimbsCode :=
  AutoLayout.codeAt_SG_muladd_limbs
set_option maxRecDepth 100000 in
theorem codeAt_putBits_sign : CodeAt signImage AutoLayout.SG_PC_put_bits putBitsCode :=
  AutoLayout.codeAt_SG_put_bits
set_option maxRecDepth 100000 in
theorem codeAt_packSig_sign : CodeAt signImage AutoLayout.SG_PC_pack_sig packSigCode :=
  AutoLayout.codeAt_SG_pack_sig
set_option maxRecDepth 100000 in
theorem codeAt_getBits_verify : CodeAt verifyImage AutoLayout.VR_PC_get_bits getBitsCode :=
  AutoLayout.codeAt_VR_get_bits
set_option maxRecDepth 100000 in
theorem codeAt_divModLimbs_verify : CodeAt verifyImage AutoLayout.VR_PC_divmod_limbs divModLimbsCode :=
  AutoLayout.codeAt_VR_divmod_limbs
set_option maxRecDepth 100000 in
theorem codeAt_unpackSig_verify : CodeAt verifyImage AutoLayout.VR_PC_unpack_sig unpackSigCode :=
  AutoLayout.codeAt_VR_unpack_sig

/-! ### Carry1: the decoder group (`check_hwots_carry`, `wots_build_dp`, `divmod128_64`, `unrank_half0`,
`unrank_half1`, `wots_unrank`)

The six routines are appended to both images, position independent: the verify slices equal the sign slices
(`AutoLayout.VR_CODE_<r>_eq_SG`, `rfl`). Aliases as in the earlier accepted family's `Base.lean`. -/

def checkHwotsCarryCode : List (BitVec 32) := AutoLayout.SG_CODE_check_hwots_carry
def wotsBuildDpCode : List (BitVec 32) := AutoLayout.SG_CODE_wots_build_dp
def divmod128_64Code : List (BitVec 32) := AutoLayout.SG_CODE_divmod128_64
def unrankHalf0Code : List (BitVec 32) := AutoLayout.SG_CODE_unrank_half0
def unrankHalf1Code : List (BitVec 32) := AutoLayout.SG_CODE_unrank_half1
def wotsUnrankCode : List (BitVec 32) := AutoLayout.SG_CODE_wots_unrank

set_option maxRecDepth 100000 in
theorem codeAt_checkHwotsCarry_sign : CodeAt signImage AutoLayout.SG_PC_check_hwots_carry checkHwotsCarryCode :=
  AutoLayout.codeAt_SG_check_hwots_carry
set_option maxRecDepth 100000 in
theorem codeAt_checkHwotsCarry_verify : CodeAt verifyImage AutoLayout.VR_PC_check_hwots_carry checkHwotsCarryCode := by
  rw [show checkHwotsCarryCode = AutoLayout.VR_CODE_check_hwots_carry from AutoLayout.VR_CODE_check_hwots_carry_eq_SG.symm]
  exact AutoLayout.codeAt_VR_check_hwots_carry
set_option maxRecDepth 100000 in
theorem codeAt_wotsBuildDp_sign : CodeAt signImage AutoLayout.SG_PC_wots_build_dp wotsBuildDpCode :=
  AutoLayout.codeAt_SG_wots_build_dp
set_option maxRecDepth 100000 in
theorem codeAt_wotsBuildDp_verify : CodeAt verifyImage AutoLayout.VR_PC_wots_build_dp wotsBuildDpCode := by
  rw [show wotsBuildDpCode = AutoLayout.VR_CODE_wots_build_dp from AutoLayout.VR_CODE_wots_build_dp_eq_SG.symm]
  exact AutoLayout.codeAt_VR_wots_build_dp
set_option maxRecDepth 100000 in
theorem codeAt_divmod128_64_sign : CodeAt signImage AutoLayout.SG_PC_divmod128_64 divmod128_64Code :=
  AutoLayout.codeAt_SG_divmod128_64
set_option maxRecDepth 100000 in
theorem codeAt_divmod128_64_verify : CodeAt verifyImage AutoLayout.VR_PC_divmod128_64 divmod128_64Code := by
  rw [show divmod128_64Code = AutoLayout.VR_CODE_divmod128_64 from AutoLayout.VR_CODE_divmod128_64_eq_SG.symm]
  exact AutoLayout.codeAt_VR_divmod128_64
set_option maxRecDepth 100000 in
theorem codeAt_unrankHalf0_sign : CodeAt signImage AutoLayout.SG_PC_unrank_half0 unrankHalf0Code :=
  AutoLayout.codeAt_SG_unrank_half0
set_option maxRecDepth 100000 in
theorem codeAt_unrankHalf0_verify : CodeAt verifyImage AutoLayout.VR_PC_unrank_half0 unrankHalf0Code := by
  rw [show unrankHalf0Code = AutoLayout.VR_CODE_unrank_half0 from AutoLayout.VR_CODE_unrank_half0_eq_SG.symm]
  exact AutoLayout.codeAt_VR_unrank_half0
set_option maxRecDepth 100000 in
theorem codeAt_unrankHalf1_sign : CodeAt signImage AutoLayout.SG_PC_unrank_half1 unrankHalf1Code :=
  AutoLayout.codeAt_SG_unrank_half1
set_option maxRecDepth 100000 in
theorem codeAt_unrankHalf1_verify : CodeAt verifyImage AutoLayout.VR_PC_unrank_half1 unrankHalf1Code := by
  rw [show unrankHalf1Code = AutoLayout.VR_CODE_unrank_half1 from AutoLayout.VR_CODE_unrank_half1_eq_SG.symm]
  exact AutoLayout.codeAt_VR_unrank_half1
set_option maxRecDepth 100000 in
theorem codeAt_wotsUnrank_sign : CodeAt signImage AutoLayout.SG_PC_wots_unrank wotsUnrankCode :=
  AutoLayout.codeAt_SG_wots_unrank
set_option maxRecDepth 100000 in
theorem codeAt_wotsUnrank_verify : CodeAt verifyImage AutoLayout.VR_PC_wots_unrank wotsUnrankCode := by
  rw [show wotsUnrankCode = AutoLayout.VR_CODE_wots_unrank from AutoLayout.VR_CODE_wots_unrank_eq_SG.symm]
  exact AutoLayout.codeAt_VR_wots_unrank

/-! ### Bitwise OR of disjoint fields equals addition -/

theorem nat_lor_eq_add_of_shift {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  have h1 : ∀ n, Nat.testBit (a ||| b * 2 ^ k) n = Nat.testBit (a + b * 2 ^ k) n := by
    intro n
    rw [Nat.testBit_or]
    by_cases hn : n < k
    · have hpow : 2 ^ k = 2 ^ (k - n) * 2 ^ n := by
        rw [← pow_add, show k - n + n = k by omega]
      obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (k - n) := dvd_pow_self 2 (by omega)
      have hbmul : Nat.testBit (b * 2 ^ k) n = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by positivity), hq, Nat.one_and_eq_mod_two,
          show b * (2 * q) = 2 * (b * q) by ring, Nat.mul_mod_right]
        rfl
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
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
          rw [← pow_add, show k + (n - k) = n by omega]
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
    have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
    obtain ⟨q, hq⟩ := hdvd
    rw [hq] at hb ⊢
    have : b < q := by nlinarith [Nat.one_le_pow k 2 (by decide)]
    nlinarith [Nat.one_le_pow k 2 (by decide)]
  rw [Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt hsum).symm

theorem bv_or_eq_add_of_disjoint {w₁ w₂ : Word}
    (hdisj : ∀ i < 64, w₁.getLsbD i = true → w₂.getLsbD i = false) :
    w₁ ||| w₂ = w₁ + w₂ := by
  have hand : (w₁ &&& w₂) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases h1 : w₁.getLsbD i
    · simp
    · simp [hdisj i hi h1]
  exact (BitVec.add_eq_or_of_and_eq_zero w₁ w₂ hand).symm

/-! ### Sub-word extraction and replacement lemmas -/

theorem extractByte_getLsbD (w : Word) (pos i : Nat) :
    (extractByte w pos).getLsbD i = (decide (i < 8) && w.getLsbD (pos * 8 + i)) := by
  unfold extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

theorem extractHalfword_getLsbD (w : Word) (pos i : Nat) :
    (extractHalfword w pos).getLsbD i = (decide (i < 16) && w.getLsbD (pos * 16 + i)) := by
  unfold extractHalfword
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

theorem extractWord32_getLsbD (w : Word) (pos i : Nat) :
    (extractWord32 w pos).getLsbD i = (decide (i < 32) && w.getLsbD (pos * 32 + i)) := by
  unfold extractWord32
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

private theorem getLsbD_mask8 (j : Nat) (hj : j < 64) :
    (0xFF#64).getLsbD j = decide (j < 8) := by
  have : 0xFF#64 = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem getLsbD_mask16 (j : Nat) (hj : j < 64) :
    (0xFFFF#64).getLsbD j = decide (j < 16) := by
  have : 0xFFFF#64 = BitVec.ofNat 64 (2 ^ 16 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem getLsbD_mask32 (j : Nat) (hj : j < 64) :
    (0xFFFFFFFF#64).getLsbD j = decide (j < 32) := by
  have : 0xFFFFFFFF#64 = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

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
    · have hlt8 : j - pos * 8 < 8 := by omega
      simp [h1, h2, hnotlt, hsublt, hlt8]
    · have hge8 : 8 ≤ j - pos * 8 := by omega
      have hb0 : b.getLsbD (j - pos * 8) = false := BitVec.getLsbD_of_ge b (j - pos * 8) hge8
      simp [h1, h2, hnotlt, show ¬ (j - pos * 8 < 8) by omega, hb0]
  · have hlt : j < pos * 8 := by omega
    simp [h1, hlt]

theorem replaceHalfword_getLsbD (w : Word) (pos : Nat) (h : BitVec 16) (hpos : pos < 4)
    (j : Nat) (hj : j < 64) :
    (replaceHalfword w pos h).getLsbD j =
      if pos * 16 ≤ j ∧ j < pos * 16 + 16 then h.getLsbD (j - pos * 16) else w.getLsbD j := by
  unfold replaceHalfword
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 16 ≤ j
  · have hsublt : j - pos * 16 < 64 := by omega
    have hnotlt : ¬ (j < pos * 16) := by omega
    rw [getLsbD_mask16 (j - pos * 16) hsublt]
    by_cases h2 : j < pos * 16 + 16
    · have hlt16 : j - pos * 16 < 16 := by omega
      simp [h1, h2, hnotlt, hsublt, hlt16]
    · have hge16 : 16 ≤ j - pos * 16 := by omega
      have hh0 : h.getLsbD (j - pos * 16) = false := BitVec.getLsbD_of_ge h (j - pos * 16) hge16
      simp [h1, h2, hnotlt, show ¬ (j - pos * 16 < 16) by omega, hh0]
  · have hlt : j < pos * 16 := by omega
    simp [h1, hlt]

theorem replaceWord32_getLsbD (w : Word) (pos : Nat) (v : BitVec 32) (hpos : pos < 2)
    (j : Nat) (hj : j < 64) :
    (replaceWord32 w pos v).getLsbD j =
      if pos * 32 ≤ j ∧ j < pos * 32 + 32 then v.getLsbD (j - pos * 32) else w.getLsbD j := by
  unfold replaceWord32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 32 ≤ j
  · have hsublt : j - pos * 32 < 64 := by omega
    have hnotlt : ¬ (j < pos * 32) := by omega
    rw [getLsbD_mask32 (j - pos * 32) hsublt]
    by_cases h2 : j < pos * 32 + 32
    · have hlt32 : j - pos * 32 < 32 := by omega
      simp [h1, h2, hnotlt, hsublt, hlt32]
    · have hge32 : 32 ≤ j - pos * 32 := by omega
      have hv0 : v.getLsbD (j - pos * 32) = false := BitVec.getLsbD_of_ge v (j - pos * 32) hge32
      simp [h1, h2, hnotlt, show ¬ (j - pos * 32 < 32) by omega, hv0]
  · have hlt : j < pos * 32 := by omega
    simp [h1, hlt]

theorem extractByte_replaceByte_eq (w : Word) (pos : Nat) (b : BitVec 8) (hpos : pos < 8) :
    extractByte (replaceByte w pos b) pos = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, replaceByte_getLsbD w pos b hpos (pos * 8 + i) (by omega)]
  simp [hi]

theorem extractByte_replaceByte_ne (w : Word) (pos₁ pos₂ : Nat) (b : BitVec 8)
    (h1 : pos₁ < 8) (h2 : pos₂ < 8) (hne : pos₁ ≠ pos₂) :
    extractByte (replaceByte w pos₁ b) pos₂ = extractByte w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, extractByte_getLsbD,
    replaceByte_getLsbD w pos₁ b h1 (pos₂ * 8 + i) (by omega)]
  have hnot : ¬ (pos₁ * 8 ≤ pos₂ * 8 + i ∧ pos₂ * 8 + i < pos₁ * 8 + 8) := by omega
  simp [hi, hnot]

theorem extractHalfword_replaceHalfword_eq (w : Word) (pos : Nat) (h : BitVec 16) (hpos : pos < 4) :
    extractHalfword (replaceHalfword w pos h) pos = h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractHalfword_getLsbD, replaceHalfword_getLsbD w pos h hpos (pos * 16 + i) (by omega)]
  simp [hi]

theorem extractHalfword_replaceHalfword_ne (w : Word) (pos₁ pos₂ : Nat) (h : BitVec 16)
    (h1 : pos₁ < 4) (h2 : pos₂ < 4) (hne : pos₁ ≠ pos₂) :
    extractHalfword (replaceHalfword w pos₁ h) pos₂ = extractHalfword w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractHalfword_getLsbD, extractHalfword_getLsbD,
    replaceHalfword_getLsbD w pos₁ h h1 (pos₂ * 16 + i) (by omega)]
  have hnot : ¬ (pos₁ * 16 ≤ pos₂ * 16 + i ∧ pos₂ * 16 + i < pos₁ * 16 + 16) := by omega
  simp [hi, hnot]

theorem extractWord32_replaceWord32_eq (w : Word) (pos : Nat) (v : BitVec 32) (hpos : pos < 2) :
    extractWord32 (replaceWord32 w pos v) pos = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractWord32_getLsbD, replaceWord32_getLsbD w pos v hpos (pos * 32 + i) (by omega)]
  simp [hi]

theorem extractWord32_replaceWord32_ne (w : Word) (pos₁ pos₂ : Nat) (v : BitVec 32)
    (h1 : pos₁ < 2) (h2 : pos₂ < 2) (hne : pos₁ ≠ pos₂) :
    extractWord32 (replaceWord32 w pos₁ v) pos₂ = extractWord32 w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractWord32_getLsbD, extractWord32_getLsbD,
    replaceWord32_getLsbD w pos₁ v h1 (pos₂ * 32 + i) (by omega)]
  have hnot : ¬ (pos₁ * 32 ≤ pos₂ * 32 + i ∧ pos₂ * 32 + i < pos₁ * 32 + 32) := by omega
  simp [hi, hnot]

theorem byteOffset_lt_8 (a : Word) : byteOffset a < 8 := by
  rw [byteOffset_eq]; exact Nat.mod_lt _ (by decide)

theorem alignToDword_add_byteOffset (a : Word) :
    (alignToDword a).toNat + byteOffset a = a.toNat := by
  rw [alignToDword_toNat, byteOffset_eq]; omega

theorem alignToDword_of_aligned (a : Word) (h : a.toNat % 8 = 0) :
    alignToDword a = a := by
  apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega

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
      intro hbo
      apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a
      have h2 := alignToDword_add_byteOffset a'
      rw [hal] at h2; omega
    rw [extractByte_replaceByte_ne _ _ _ _ (byteOffset_lt_8 a) (byteOffset_lt_8 a') hbo]
  · rw [MachineState.getMem_setMem_ne hal]

theorem getHalfword_setHalfword_eq (s : MachineState) (a : Word) (h : BitVec 16) :
    (s.setHalfword a h).getHalfword a = h := by
  simp only [MachineState.getHalfword, MachineState.setHalfword, MachineState.getMem_setMem_eq]
  exact extractHalfword_replaceHalfword_eq _ _ _ (by have := byteOffset_lt_8 a; omega)

theorem getHalfword_setHalfword_ne (s : MachineState) (a a' : Word) (h : BitVec 16)
    (ha : a.toNat % 2 = 0) (ha' : a'.toNat % 2 = 0) (hne : a' ≠ a) :
    (s.setHalfword a h).getHalfword a' = s.getHalfword a' := by
  simp only [MachineState.getHalfword, MachineState.setHalfword]
  by_cases hal : alignToDword a' = alignToDword a
  · rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a / 2 ≠ byteOffset a' / 2 := by
      intro hdiv
      apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a
      have h2 := alignToDword_add_byteOffset a'
      have hb1 : byteOffset a % 2 = 0 := by rw [byteOffset_eq]; omega
      have hb2 : byteOffset a' % 2 = 0 := by rw [byteOffset_eq]; omega
      rw [hal] at h2; omega
    exact extractHalfword_replaceHalfword_ne _ _ _ _
      (by have := byteOffset_lt_8 a; omega) (by have := byteOffset_lt_8 a'; omega) hbo
  · rw [MachineState.getMem_setMem_ne hal]

theorem getByte_setMem_ne (s : MachineState) (wa v a : Word) (hne : alignToDword a ≠ wa) :
    (s.setMem wa v).getByte a = s.getByte a := by
  simp [MachineState.getByte, MachineState.getMem_setMem_ne hne]

theorem getHalfword_setMem_ne (s : MachineState) (wa v a : Word) (hne : alignToDword a ≠ wa) :
    (s.setHalfword a 0).getMem wa = s.getMem wa → (s.setMem wa v).getHalfword a = s.getHalfword a := by
  intro _
  simp [MachineState.getHalfword, MachineState.getMem_setMem_ne hne]

theorem getHalfword_setMem_ne' (s : MachineState) (wa v a : Word) (hne : alignToDword a ≠ wa) :
    (s.setMem wa v).getHalfword a = s.getHalfword a := by
  simp [MachineState.getHalfword, MachineState.getMem_setMem_ne hne]

theorem getMem_setByte_ne (s : MachineState) (a : Word) (b : BitVec 8) (wa : Word)
    (hne : wa ≠ alignToDword a) :
    (s.setByte a b).getMem wa = s.getMem wa := by
  simp [MachineState.setByte, MachineState.getMem_setMem_ne hne]

theorem getMem_setHalfword_ne (s : MachineState) (a : Word) (h : BitVec 16) (wa : Word)
    (hne : wa ≠ alignToDword a) :
    (s.setHalfword a h).getMem wa = s.getMem wa := by
  simp [MachineState.setHalfword, MachineState.getMem_setMem_ne hne]

theorem getByte_memEval_frame (s : MachineState) (ws : SymMem) (a : Word)
    (h : ∀ p ∈ ws, alignToDword a ≠ p.1.eval s) :
    extractByte (memEval s ws (alignToDword a)) (byteOffset a) = s.getByte a := by
  rw [memEval_frame s ws (alignToDword a) h]; rfl

/-! ### `writeHash` frame and output lemmas -/

@[simp] theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := rfl

@[simp] theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by
  cases r <;> rfl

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
      intro heq
      apply hne
      rw [heq, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8 : (8 : Word).toNat = 8 := rfl
      rw [h8]; omega

theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
    (h0 : a ≠ s.getReg .x12)
    (h1 : a ≠ s.getReg .x12 + 8#64)
    (h2 : a ≠ s.getReg .x12 + 16#64)
    (h3 : a ≠ s.getReg .x12 + 24#64) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold writeHash
  rw [MachineState.getMem_setPC]
  apply getMem_writeWords_ne
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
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

theorem writeHash_getByte_ne (s : MachineState) (ans : BitVec 256) (a : Word)
    (h0 : alignToDword a ≠ s.getReg .x12)
    (h1 : alignToDword a ≠ s.getReg .x12 + 8#64)
    (h2 : alignToDword a ≠ s.getReg .x12 + 16#64)
    (h3 : alignToDword a ≠ s.getReg .x12 + 24#64) :
    (writeHash s ans).getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [writeHash_getMem_ne s ans (alignToDword a) h0 h1 h2 h3]

/-! ### `readBuffer`, `hashInput`, and `Wire.packWords` / `Wire.mkQuery` bridges -/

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
  unfold readBuffer
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (byte_sum_lt n (fun i => s.getByte (BitVec.ofNat 64 (base + i))))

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
  rcases hhi with ⟨q, hq⟩
  rw [hq]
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

theorem readBuffer_eq_of_getByte (s₁ s₂ : MachineState) (base n : Nat)
    (h : ∀ j < n, s₁.getByte (BitVec.ofNat 64 (base + j)) =
                  s₂.getByte (BitVec.ofNat 64 (base + j))) :
    readBuffer s₁ base n = readBuffer s₂ base n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s₁ base n i hi, readBuffer_getLsbD s₂ base n i hi, h (i / 8) (by omega)]

theorem getByte_aligned_eq (s : MachineState) (src : Word) (hal : src.toNat % 8 = 0)
    (m b : Nat) (hb : b < 8) (hbound : src.toNat + 8 * m + b < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
      extractByte (s.getMem (src + BitVec.ofNat 64 (8 * m))) b := by
  have haddr : BitVec.ofNat 64 (src.toNat + (8 * m + b)) = src + BitVec.ofNat 64 (8 * m + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr]
  unfold MachineState.getByte
  obtain ⟨h1, h2⟩ := aligned_add src (BitVec.ofNat 64 (8 * m + b)) hal
  rw [h1, h2, byteOffset_eq]
  have hlt : (BitVec.ofNat 64 (8 * m + b)).toNat = 8 * m + b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  congr 2
  · congr 1
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hlt, BitVec.toNat_ofNat]
    omega
  · rw [hlt]; omega

theorem readBuffer_eq_packWords (s : MachineState) (src : Word) (k : Nat)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 8 * k < 2 ^ 64) :
    readBuffer s src.toNat (8 * k) =
      BitVec.cast (by ring) (Wire.packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j)))) := by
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
  have hunp := Wire.unpackWord_packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) hwIdx
  have hbit := congrArg (fun w : Word => w.getLsbD (bIdx * 8 + bitIdx)) hunp
  have hlt64 : bIdx * 8 + bitIdx < 64 := by omega
  have heq_i : 64 * wIdx + (bIdx * 8 + bitIdx) = i := by omega
  rw [← hbit]
  simp [Wire.unpackWord, BitVec.getLsbD_cast, hlt64, heq_i]

theorem hashInput_eq_mkQuery (s : MachineState) (src : Word) (b : Nat) (hb : 1 ≤ b)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 * b < 2 ^ 64) :
    hashInput s = Wire.mkQuery b hb (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) := by
  unfold hashInput Wire.mkQuery
  have h64b : 64 * b < 2 ^ 64 := by omega
  have hn : (s.getReg .x11).toNat / 64 - 1 = b - 1 := by
    rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]; omega
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  have hrb := readBuffer_eq_packWords s src (8 * b) hal (by omega)
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi_eq : 8 * (64 * (b - 1 + 1)) = 8 * (8 * (8 * b)) := by omega
  have hi' : i < 8 * (8 * (8 * b)) := hi_eq ▸ hi
  have hbit := congrArg (fun v : Bytes (8 * (8 * b)) => v.getLsbD i) hrb
  have hrb_cast : (readBuffer s src.toNat (64 * (b - 1 + 1))).getLsbD i =
      (readBuffer s src.toNat (8 * (8 * b))).getLsbD i := by
    rw [readBuffer_getLsbD s src.toNat _ i hi, readBuffer_getLsbD s src.toNat _ i hi']
  rw [hrb_cast, hbit]
  simp [BitVec.getLsbD_cast]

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

/-! ### `writeBytesAsWords` and `initialState` loading bridges -/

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
      · have hge : 8 ≤ k - c.toNat := by omega
        simp [h1, h2, show ¬ (k < c.toNat) by omega, BitVec.getLsbD_of_ge b (k - c.toNat) hge]
    · simp [h1, show k < c.toNat by omega]
  have h0 : ∀ (b : BitVec 8) (k : Nat), k < 64 →
      (b.zeroExtend 64).getLsbD k = if k < 8 then b.getLsbD k else false := by
    intro b k hk
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h : k < 8
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge b k (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_or]
  have hk : j * 8 + i < 64 := by omega
  rw [h0 _ _ hk,
    hsh_lt _ (8 : Word) _ (by decide) hk, hsh_lt _ (16 : Word) _ (by decide) hk,
    hsh_lt _ (24 : Word) _ (by decide) hk, hsh_lt _ (32 : Word) _ (by decide) hk,
    hsh_lt _ (40 : Word) _ (by decide) hk, hsh_lt _ (48 : Word) _ (by decide) hk,
    hsh_lt _ (56 : Word) _ (by decide) hk]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show (8 : Word).toNat = 8 from rfl, show (16 : Word).toNat = 16 from rfl,
      show (24 : Word).toNat = 24 from rfl, show (32 : Word).toNat = 32 from rfl,
      show (40 : Word).toNat = 40 from rfl, show (48 : Word).toNat = 48 from rfl,
      show (56 : Word).toNat = 56 from rfl]
     interval_cases i <;> simp)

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
      · intro k hk
        simp only [List.length_drop, List.length_cons] at hk
        have hne := h (k + 1) (by simp; omega)
        intro heq; apply hne
        rw [heq, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h8 : (8 : Word).toNat = 8 := rfl
        rw [h8]; omega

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
        rw [haddr, getByte_aligned_eq _ base hal 0 i hi8 (by omega)]
        rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [getMem_writeBytesAsWords_ne]
        · rw [MachineState.getMem_setMem_eq, extractByte_bytesToWordLE _ i hi8]
          cases i with
          | zero => rfl
          | succ i' =>
            simp only [List.length_cons] at hi
            simp [List.getElem?_take_of_lt (by omega : i' < 7),
              List.getElem?_eq_getElem (by omega : i' < bs'.length)]
        · intro k hk
          simp only [List.length_drop, List.length_cons] at hk hbound
          intro heq
          have h1 := congrArg BitVec.toNat heq
          have hklt : 8 + 8 * k < bs'.length + 1 + 8 := by omega
          have hsum : base.toNat + 8 + 8 * k < 2 ^ 64 := by omega
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl] at h1
          have h8k : 8 * k < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt h8k, Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1
          omega
      · simp only [List.length_cons] at hbound hi
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have hal8 : (base + 8).toNat % 8 = 0 := by rw [hbase8]; omega
        have hb8 : (base + 8).toNat + ((b :: bs').drop 8).length + 8 < 2 ^ 64 := by
          rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega
        have hi' : i - 8 < ((b :: bs').drop 8).length := by simp; omega
        have haddr : base + BitVec.ofNat 64 i = (base + 8) + BitVec.ofNat 64 (i - 8) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + (i - 8) < 2 ^ 64)]
          omega
        rw [haddr, ih _ hlen _ (base + 8) hal8 hb8 (i - 8) hi']
        cases i with
        | zero => omega
        | succ i' =>
          simp only [List.drop_succ_cons, List.getElem_drop, List.getElem_cons_succ]
          congr 1; omega

theorem getByte_writeBytesAsWords_bytes {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n + 8 < 2 ^ 64)
    (i : Nat) (hi : i < n) :
    (s.writeBytesAsWords base (bytes v)).getByte (base + BitVec.ofNat 64 i) =
      v.extractLsb' (8 * i) 8 := by
  have hlen : (bytes v).length = n := by simp [bytes]
  have h := getByte_writeBytesAsWords_eq s base (bytes v) hal (by omega) i (by omega)
  simpa [bytes] using h

theorem getMem_of_getByte {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n < 2 ^ 64)
    (hbytes : ∀ i < n, s.getByte (base + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    (k : Nat) (hk : 8 * k + 8 ≤ n) :
    s.getMem (base + BitVec.ofNat 64 (8 * k)) = v.extractLsb' (64 * k) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8
  set r := j % 8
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

theorem getWord32_of_getByte {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n < 2 ^ 64)
    (hbytes : ∀ i < n, s.getByte (base + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    (k : Nat) (hk : 4 * k + 4 ≤ n) :
    s.getWord32 (base + BitVec.ofNat 64 (4 * k)) = v.extractLsb' (32 * k) 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8
  set r := j % 8
  have hb : b < 4 := by omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s base hal (k / 2) (4 * (k % 2) + b) (by omega) (by omega)
  have haddr : BitVec.ofNat 64 (base.toNat + (8 * (k / 2) + (4 * (k % 2) + b))) =
      base + BitVec.ofNat 64 (4 * k + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; congr 1; omega
  rw [haddr, hbytes (4 * k + b) (by omega)] at h1
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) h1
  rw [extractByte_getLsbD] at hbit
  unfold MachineState.getWord32
  obtain ⟨ha1, ha2⟩ := aligned_add base (BitVec.ofNat 64 (4 * k)) hal
  rw [ha1, ha2, extractWord32_getLsbD]
  have h4klt : (BitVec.ofNat 64 (4 * k)).toNat = 4 * k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hal4 : alignToDword (BitVec.ofNat 64 (4 * k)) = BitVec.ofNat 64 (8 * (k / 2)) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, h4klt, BitVec.toNat_ofNat]; omega
  have hbo4 : byteOffset (BitVec.ofNat 64 (4 * k)) / 4 = k % 2 := by
    rw [byteOffset_eq, h4klt]; omega
  rw [hal4, hbo4]
  simp only [hr, hj, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
    show (k % 2) * 32 + j = (4 * (k % 2) + b) * 8 + r by omega,
    show 8 * (4 * k + b) + r = 32 * k + j by omega] at hbit ⊢
  exact hbit.symm


/-! ### Frame Predicates and Direct Sub-Word Instruction Steppers -/

/-- All registers outside `clobbered` are preserved from `s` to `t`. -/
def RegsPreserved (clobbered : List Reg) (s t : MachineState) : Prop :=
  ∀ r : Reg, r ∉ clobbered → t.getReg r = s.getReg r

theorem RegsPreserved.refl (clob : List Reg) (s : MachineState) :
    RegsPreserved clob s s := fun _ _ => rfl

theorem RegsPreserved.trans {c₁ c₂ c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u)
    (hc₁ : ∀ r ∈ c₁, r ∈ c) (hc₂ : ∀ r ∈ c₂, r ∈ c) :
    RegsPreserved c s u := fun r hr =>
  (h₂ r (fun hm => hr (hc₂ r hm))).trans (h₁ r (fun hm => hr (hc₁ r hm)))

theorem RegsPreserved.mono {c₁ c₂ : List Reg} {s t : MachineState}
    (h : RegsPreserved c₁ s t) (hsub : ∀ r ∈ c₁, r ∈ c₂) :
    RegsPreserved c₂ s t := fun r hr => h r (fun hm => hr (hsub r hm))

private def allNonZeroRegs : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
   .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private theorem mem_allNonZeroRegs {r : Reg} (h : r ≠ .x0) : r ∈ allNonZeroRegs := by
  cases r <;> first | exact absurd rfl h | decide

/-- Fast syntactic check that `rf` leaves every register outside `clob` unchanged. -/
def regFilePreserved (clob : List Reg) (rf : RegFile) : Bool :=
  allNonZeroRegs.all fun r => decide (r ∈ clob) || E.beq (rf.get r) (.reg r)

theorem SymState.regsPreserved {clob : List Reg} {st : SymState}
    (h : regFilePreserved clob st.regs = true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc) := by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0
    simp [MachineState.getReg]
  · have hall := (List.all_eq_true.mp h) r (mem_allNonZeroRegs h0)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with hin | heq
    · exact absurd hin hr
    · rw [SymState.toState_getReg, E.beq_eq heq]; rfl

theorem setPC_regsPreserved (clob : List Reg) (s : MachineState) (p : Word) :
    RegsPreserved clob s (s.setPC p) := fun _ _ => MachineState.getReg_setPC

theorem writeHash_regsPreserved (clob : List Reg) (s : MachineState) (a : BitVec 256) :
    RegsPreserved clob s (writeHash s a) := fun r _ => writeHash_getReg s a r

theorem setReg_regsPreserved {clob : List Reg} {rd : Reg} (hrd : rd ∈ clob)
    (s : MachineState) (v : Word) : RegsPreserved clob s (s.setReg rd v) := fun r hr => by
  rw [MachineState.getReg_setReg_ne s rd r v (fun h => hr (h ▸ hrd))]

theorem setByte_regsPreserved (clob : List Reg) (s : MachineState) (a : Word) (b : BitVec 8) :
    RegsPreserved clob s (s.setByte a b) := fun _ _ => rfl

theorem setHalfword_regsPreserved (clob : List Reg) (s : MachineState) (a : Word) (h : BitVec 16) :
    RegsPreserved clob s (s.setHalfword a h) := fun _ _ => rfl

theorem setWord32_regsPreserved (clob : List Reg) (s : MachineState) (a : Word) (w : BitVec 32) :
    RegsPreserved clob s (s.setWord32 a w) := fun _ _ => rfl

/-- All 64-bit memory words at addresses outside the listed `[lo, hi)` byte intervals are unchanged. -/
def MemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

theorem MemEqOutside.refl (ranges : List (Nat × Nat)) (s : MachineState) :
    MemEqOutside ranges s s := fun _ _ => rfl

theorem MemEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h₁ : MemEqOutside ranges s t) (h₂ : MemEqOutside ranges t u) :
    MemEqOutside ranges s u := fun a ha => (h₂ a ha).trans (h₁ a ha)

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

theorem setPC_memEqOutside (ranges : List (Nat × Nat)) (s : MachineState) (p : Word) :
    MemEqOutside ranges s (s.setPC p) := fun _ _ => MachineState.getMem_setPC

theorem setReg_memEqOutside (ranges : List (Nat × Nat)) (s : MachineState) (rd : Reg) (v : Word) :
    MemEqOutside ranges s (s.setReg rd v) := fun _ _ => MachineState.getMem_setReg

theorem writeHash_memEqOutside {ranges : List (Nat × Nat)} (s : MachineState) (a : BitVec 256)
    (h : ∀ k ∈ ([0#64, 8#64, 16#64, 24#64] : List Word),
      ∀ addr : Word, (∀ rng ∈ ranges, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat) →
        addr ≠ s.getReg .x12 + k) :
    MemEqOutside ranges s (writeHash s a) := fun addr haddr =>
  writeHash_getMem_ne s a addr
    (by simpa using h 0#64 (by simp) addr haddr)
    (h 8#64 (by simp) addr haddr)
    (h 16#64 (by simp) addr haddr)
    (h 24#64 (by simp) addr haddr)

theorem setByte_memEqOutside {ranges : List (Nat × Nat)} (s : MachineState) (a : Word) (b : BitVec 8)
    (h : ∀ addr : Word, (∀ rng ∈ ranges, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat) →
      addr ≠ alignToDword a) :
    MemEqOutside ranges s (s.setByte a b) := fun addr haddr =>
  getMem_setByte_ne s a b addr (h addr haddr)

theorem setHalfword_memEqOutside {ranges : List (Nat × Nat)} (s : MachineState) (a : Word) (v : BitVec 16)
    (h : ∀ addr : Word, (∀ rng ∈ ranges, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat) →
      addr ≠ alignToDword a) :
    MemEqOutside ranges s (s.setHalfword a v) := fun addr haddr =>
  getMem_setHalfword_ne s a v addr (h addr haddr)

theorem MemEqOutside.getByte {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

theorem MemEqOutside.getHalfword {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

theorem MemEqOutside.getWord32 {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getWord32 a = s.getWord32 a := by
  unfold MachineState.getWord32
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

/-! ### D180 select table frame (`SelTableAt`)

`initialState` loads `d180SelData` (`4,600` B, `d180Sel k` as LE `UInt16` at byte `2k`) at
`dataBase = SEL_BASE = 0xffee00` with `writeBytesAsWords`; no image stores into `[0xffee00, 2^24)` (the
stack grows down from `SEL_BASE`). `SelTableAt s` says the table bytes are intact in `s`. It is established by
`SelTableAt.of_writeBytesAsWords`, survives the input loads below it (`SelTableAt.writeBytesAsWords_below`)
and the `.x2` setup (`SelTableAt.setReg`), and is carried across any run whose memory frame lies below
`0xffee00` (`SelTableAt.of_getMem_eq`, `SelTableAt.of_memEqOutside`). -/

/-- First byte address of the D180 select table (`= SEL_BASE.toNat = dataBase signImage`). -/
def SEL_LO : Nat := 0xffee00

theorem SEL_BASE_toNat : SEL_BASE.toNat = SEL_LO := rfl

/-- The `4,600`-byte `9L5` select table is intact at `SEL_BASE`. -/
def SelTableAt (s : MachineState) : Prop :=
  ∀ i < 4600, s.getByte (SEL_BASE + BitVec.ofNat 64 i) = d180SelData.getD i 0#8

theorem sel_addr_toNat (i : Nat) (hi : i < 4600) :
    (SEL_BASE + BitVec.ofNat 64 i).toNat = SEL_LO + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, SEL_BASE_toNat, SEL_LO]; omega

theorem SelTableAt.of_writeBytesAsWords (s : MachineState) :
    SelTableAt (s.writeBytesAsWords SEL_BASE d180SelData) := by
  intro i hi
  have hlen := d180SelData_length
  rw [getByte_writeBytesAsWords_eq s SEL_BASE d180SelData (by rw [SEL_BASE_toNat]; decide)
    (by rw [SEL_BASE_toNat, hlen]; decide) i (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Any state transformation that leaves every dword at `≥ 0xffee00` alone preserves the table. -/
theorem SelTableAt.of_getMem_eq {s t : MachineState} (h : SelTableAt s)
    (heq : ∀ a : Word, SEL_LO ≤ a.toNat → t.getMem a = s.getMem a) : SelTableAt t := by
  intro i hi
  rw [← h i hi]
  unfold MachineState.getByte
  rw [heq]
  rw [alignToDword_toNat, sel_addr_toNat i hi, SEL_LO]; omega

theorem SelTableAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : SelTableAt s) (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ SEL_LO) :
    SelTableAt t :=
  h.of_getMem_eq fun a ha => hm a fun rng hrng => Or.inr (by have := hr rng hrng; omega)

theorem SelTableAt.setReg {s : MachineState} (h : SelTableAt s) (r : Reg) (v : Word) :
    SelTableAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem SelTableAt.setPC {s : MachineState} (h : SelTableAt s) (p : Word) :
    SelTableAt (s.setPC p) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

/-- Loading an input buffer that ends at or below `0xffd630` keeps the table. -/
theorem SelTableAt.writeBytesAsWords_below {s : MachineState} (h : SelTableAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ SEL_LO) :
    SelTableAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold SEL_LO at hb; omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by unfold SEL_LO at hb; omega)] at h1
  omega

theorem accessValid_of_nat (a : Word) (w : Nat) (h1 : a.toNat + w ≤ MEMORY_BYTES)
    (h2 : a.toNat % w = 0) : accessValid a w = true := by
  unfold accessValid rangeValid
  simp [h1, h2]

theorem Steps.of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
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

theorem Steps.of_lhu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LHU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_sh {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SH rs1 rs2 off)) =
      some ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_lwu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LWU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LWU rd rs1 off)) =
      some ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_sw {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SW rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    Steps image s 1 1
      ((s.setWord32 (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SW rs1 rs2 off)) =
      some ((s.setWord32 (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)



/-! ### Shared BitVec helpers (from Wave C-PCW) -/

theorem nodeHiBit_eq_and1 (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& 1#64) = BitVec.ofNat 64 (nodeHiBit (ansNode a)) := by
  rw [nodeHiBit, nodeHi_ansNode]
  have h1 : (a.extractLsb' 128 64 &&& 1#64) = 0#64 ∨ (a.extractLsb' 128 64 &&& 1#64) = 1#64 := by
    cases hb : a.getLsbD 128
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
  have h1eq : (1 : Word) = 1#64 := rfl
  rcases h1 with h0 | h1
  · rw [h1eq, h0]; rfl
  · rw [h1eq, h1]; rfl

theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem bv_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_ofNat_add_neg_nat {a k : Nat} (hka : k ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a - k < 2 ^ 64)]
    have h1 : a + (2 ^ 64 - k) = (a - k) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_ofNat_add_neg1 {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n :=
  bv_ofNat_add_neg_nat (a := n + 1) (k := 1) (by omega) hn

theorem bv_ofNat_add_neg8 {n : Nat} (hn : 8 ≤ n) (hhi : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (n - 8) :=
  bv_ofNat_add_neg_nat (a := n) (k := 8) hn hhi

theorem bv_ofNat_shl (a k : Nat) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]

theorem bv_ofNat_shr {a k : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a _) ha)]

theorem bv_ofNat_toInt {a : Nat} (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).toInt = (a : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  rw [if_pos (by omega)]

theorem bv_ofNat_slt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, bv_ofNat_toInt ha, bv_ofNat_toInt hb]
  simp

theorem bv_ofNat_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem bv_zeroExtend16_toNat (x : BitVec 16) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

theorem bv_zeroExtend8_toNat (x : BitVec 8) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

theorem bv_truncate16_ofNat_toNat {n : Nat} (hn : n < 2 ^ 16) :
    ((BitVec.ofNat 64 n).truncate 16).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv_truncate8_ofNat_toNat {n : Nat} (hn : n < 2 ^ 8) :
    ((BitVec.ofNat 64 n).truncate 8).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv_reloc_pc (base off₁ off₂ : Word) :
    (0x1000#64 + off₂) + ((base + off₁) - 0x1000#64) = base + (off₁ + off₂) := by
  rw [BitVec.add_comm 0x1000#64 off₂, BitVec.add_assoc, BitVec.add_comm 0x1000#64,
    BitVec.sub_add_cancel, BitVec.add_comm off₂, BitVec.add_assoc]

theorem bv_reloc_pc0 (base off₂ : Word) :
    (0x1000#64 + off₂) + (base - 0x1000#64) = base + off₂ := by
  simpa using bv_reloc_pc base 0#64 off₂

theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → BitVec 64}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) :
    Wire.mkQuery b hb w₁ = Wire.mkQuery b hb w₂ := by
  unfold Wire.mkQuery Wire.packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem packHdr0_step_hi_or (kind layer idx1 idx2 step : Nat) (nd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hst : step < 128) :
    ((packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0) |||
      (BitVec.ofNat 64 step <<< 33)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< 40) =
    packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf [nd]) := by
  have hbase_lt : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
      (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 < 2 ^ 33 := by
    have : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
        (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 ≤
        0 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 := by
      simp only [TAG_CIRCUIT, Nat.zero_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
        Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2]
      omega
    exact lt_of_le_of_lt this (by norm_num)
  have hbase_eq : packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 =
      BitVec.ofNat 64 ((TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
        (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28) := by
    simp [packHdr0]
  rw [hbase_eq, bv_or_shift_eq_add hbase_lt (by decide) (by omega)]
  have hmid_lt : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
      (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + step * 2 ^ 33 < 2 ^ 40 := by
    omega
  have hhi_lt : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide
  rw [bv_or_shift_eq_add hmid_lt (by decide) (by omega)]
  have hmask : hiMaskOf [nd] = nodeHiBit nd := by simp [hiMaskOf]
  rw [hmask]
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt (lt_trans hhi_lt (by decide : 2 < 2 ^ 24))]

/-! ============================================================================
    SECTION 4: Wave D node registers, `hout_red`, `run_chain`, `NARR` access
    ============================================================================ -/

/-! ### 4.0 Node register views and the FRAC reductions -/

theorem nodeLo0_toNat (x : Node) : (nodeLo0 x).toNat = x.toNat % 2 ^ 64 := by
  simp [nodeLo0, BitVec.extractLsb'_toNat]

theorem nodeLo1_toNat (x : Node) : (nodeLo1 x).toNat = x.toNat / 2 ^ 64 % 2 ^ 64 := by
  simp [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem nodeHiBit_eq_div (x : Node) : nodeHiBit x = x.toNat / 2 ^ 128 := by
  have hb : x.toNat / 2 ^ 128 < 2 := by have := x.isLt; omega
  have hc : x.toNat / 2 ^ 128 = 0 ∨ x.toNat / 2 ^ 128 = 1 := by omega
  have key : x.getLsbD 128 = decide (x.toNat / 2 ^ 128 = 1) := by
    rw [← BitVec.testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases hc with h | h <;> rw [h] <;> rfl
  unfold nodeHiBit nodeHi
  rw [key]
  rcases hc with h | h <;> rw [h] <;> rfl

/-- A node is determined by its three register words. -/
theorem node_regs_of_toNat (x : Node) (N : Nat) (h : x.toNat = N) :
    nodeLo0 x = BitVec.ofNat 64 N ∧ nodeLo1 x = BitVec.ofNat 64 (N / 2 ^ 64) ∧
      BitVec.ofNat 64 (nodeHiBit x) = BitVec.ofNat 64 (N / 2 ^ 128) := by
  refine ⟨?_, ?_, by rw [nodeHiBit_eq_div, h]⟩
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo0_toNat, h, BitVec.toNat_ofNat]
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo1_toNat, h, BitVec.toNat_ofNat]

theorem rv64_remu_138_toNat (w : Word) : (rv64_remu w 138#64).toNat = w.toNat % 138 := by
  unfold rv64_remu
  have hne : (138#64 == 0#64) = false := by decide
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_umod]; rfl

theorem rv64_remu_150_toNat (w : Word) : (rv64_remu w 150#64).toNat = w.toNat % 150 := by
  unfold rv64_remu
  have hne : (150#64 == 0#64) = false := by decide
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_umod]; rfl

theorem bv_shl_shr_toNat (x : Word) (k : Nat) (hk : k < 64) :
    ((x <<< k) >>> k).toNat = x.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by positivity)]

/-- Bit-disjoint `OR` of a low field and a shifted high field. -/
theorem bv_or_shl_toNat (x y : Word) (k : Nat) (hk : k < 64) (hx : x.toNat < 2 ^ k) :
    (x ||| (y <<< k)).toNat = x.toNat + (y.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h64, Nat.mul_mod_mul_right]
  have := nat_lor_eq_add_of_shift (b := y.toNat % 2 ^ (64 - k)) hx
  rwa [Nat.shiftLeft_eq] at this

private theorem chain_lo1_nat (A d : Nat) (hd : d < 138) :
    ((A % 2 ^ 121 + d * 2 ^ 121) / 2 ^ 64) % 2 ^ 64 =
      (A / 2 ^ 64 % 2 ^ 64) % 2 ^ 57 + (d % 2 ^ 7) * 2 ^ 57 := by omega

private theorem merkle_lo1_nat (A d : Nat) (hd : d < 138) :
    ((A % 2 ^ 120 + d * 2 ^ 120) / 2 ^ 64) % 2 ^ 64 =
      (A / 2 ^ 64 % 2 ^ 64) % 2 ^ 56 + (d % 2 ^ 8) * 2 ^ 56 := by omega

/-- `chainNodeOf` in the register form computed by `run_chain` / `hout_red` (`nb = 57`). -/
theorem chainNodeOf_regs (a : BitVec 256) :
    nodeLo0 (chainNodeOf a) = a.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf a) =
      ((a.extractLsb' 64 64 <<< 7) >>> 7) ||| (rv64_remu (a.extractLsb' 128 64) 138#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf a)) = rv64_remu (a.extractLsb' 128 64) 138#64 >>> 7 := by
  have hd := Nat.mod_lt (a.extractLsb' 128 64).toNat (show 0 < 138 by decide)
  have hA := a.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, chainNodeOf_toNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, chainNodeOf_toNat,
      bv_or_shl_toNat _ _ 57 (by decide) (by rw [bv_shl_shr_toNat _ 7 (by decide)]; exact Nat.mod_lt _ (by decide)),
      bv_shl_shr_toNat _ 7 (by decide), rv64_remu_138_toNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    generalize a.toNat = A at *
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeHiBit_eq_div, chainNodeOf_toNat, BitVec.toNat_ushiftRight, rv64_remu_138_toNat,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hlo := (a.extractLsb' 0 121).isLt
    generalize (a.extractLsb' 0 121).toNat = lo at *
    generalize (a.extractLsb' 128 64).toNat % 138 = d at *
    have h1 : (lo + d * 2 ^ 121) / 2 ^ 128 = d / 128 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h1]; omega

/-- `merkleNodeOf` in the register form computed by `hout_red` (`nb = 56`). -/
theorem merkleNodeOf_regs (a : BitVec 256) :
    nodeLo0 (merkleNodeOf a) = a.extractLsb' 0 64 ∧
    nodeLo1 (merkleNodeOf a) =
      ((a.extractLsb' 64 64 <<< 8) >>> 8) ||| (rv64_remu (a.extractLsb' 128 64) 138#64 <<< 56) ∧
    BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a)) = rv64_remu (a.extractLsb' 128 64) 138#64 >>> 8 := by
  have hd := Nat.mod_lt (a.extractLsb' 128 64).toNat (show 0 < 138 by decide)
  have hA := a.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, merkleNodeOf_toNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, merkleNodeOf_toNat,
      bv_or_shl_toNat _ _ 56 (by decide) (by rw [bv_shl_shr_toNat _ 8 (by decide)]; exact Nat.mod_lt _ (by decide)),
      bv_shl_shr_toNat _ 8 (by decide), rv64_remu_138_toNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    generalize a.toNat = A at *
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeHiBit_eq_div, merkleNodeOf_toNat, BitVec.toNat_ushiftRight, rv64_remu_138_toNat,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hlo := (a.extractLsb' 0 120).isLt
    generalize (a.extractLsb' 0 120).toNat = lo at *
    generalize (a.extractLsb' 128 64).toNat % 138 = d at *
    have h1 : (lo + d * 2 ^ 120) / 2 ^ 128 = d / 256 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h1]; omega

/-- `step1NodeOf` (`150·2^121`) in the register form computed by `run_chain` (`st < thr`). -/
theorem step1NodeOf_regs (a : BitVec 256) :
    nodeLo0 (step1NodeOf a) = a.extractLsb' 0 64 ∧
    nodeLo1 (step1NodeOf a) =
      ((a.extractLsb' 64 64 <<< 7) >>> 7) ||| (rv64_remu (a.extractLsb' 128 64) 150#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (step1NodeOf a)) = rv64_remu (a.extractLsb' 128 64) 150#64 >>> 7 := by
  have hd := Nat.mod_lt (a.extractLsb' 128 64).toNat (show 0 < 150 by decide)
  have hA := a.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, step1NodeOf_toNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, step1NodeOf_toNat,
      bv_or_shl_toNat _ _ 57 (by decide) (by rw [bv_shl_shr_toNat _ 7 (by decide)]; exact Nat.mod_lt _ (by decide)),
      bv_shl_shr_toNat _ 7 (by decide), rv64_remu_150_toNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    generalize a.toNat = A at *
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeHiBit_eq_div, step1NodeOf_toNat, BitVec.toNat_ushiftRight, rv64_remu_150_toNat,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hlo := (a.extractLsb' 0 121).isLt
    generalize (a.extractLsb' 0 121).toNat = lo at *
    generalize (a.extractLsb' 128 64).toNat % 150 = d at *
    have h1 : (lo + d * 2 ^ 121) / 2 ^ 128 = d / 128 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h1]; omega


/-! ### 4.1 `hout_red` (`15` insns): `a0 = 57` → `chainNodeOf HOUT`, `a0 = 56` → `merkleNodeOf HOUT` -/

private def hrBlk0 : List (BitVec 32) := (houtRedCode.drop 0).take 14
shrincs_block hrSym0 := symRun {} hrBlk0 0x1000#64 22
private theorem hrIndep0 : allPcIndep hrBlk0 = true := rfl

/-- Registers clobbered by `hout_red` (`a4..a6`, `t1..t4`). -/
def houtRedClob : List Reg := [.x6, .x7, .x14, .x15, .x16, .x28, .x29]

private theorem hrPres0 : regFilePreserved houtRedClob hrSym0.res.st.regs = true := rfl
private theorem hrMemNil0 : hrSym0.res.st.mem = [] := rfl

private theorem houtRed_core {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 15 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = s.getMem ADDR_HOUT ∧
      t.getReg .x15 = ((s.getMem (ADDR_HOUT + 8#64) <<< ((64#64 - s.getReg .x10).toNat % 64)) >>>
          ((64#64 - s.getReg .x10).toNat % 64)) |||
        (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 138#64 <<< ((s.getReg .x10).toNat % 64)) ∧
      t.getReg .x16 = rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 138#64 >>> ((64#64 - s.getReg .x10).toNat % 64) ∧
      RegsPreserved houtRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hrBlk0 := by
    have := CodeAt.sub hcode 0 14 (by decide)
    simpa [hrBlk0] using this
  have hobl : hrSym0.res.obligs s := by
    simp [Result.obligs, hrSym0.res, Oblig.all]
  have hst := symRun_reloc hrSym0 hrIndep0 hsub s hpc hobl
  set u := hrSym0.res.st.toState s (hrSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, hrSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 14))
  have hret := Steps.of_ret hcode 14 rfl u hupc
  have hregs : RegsPreserved houtRedClob s u := SymState.regsPreserved hrPres0 s _
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hrSym0.res, RegFile.get, E.eval, ADDR_HOUT]
  · simp [hu, hrSym0.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
  · simp [hu, hrSym0.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hrMemNil0 s _ a

/-- `hout_red` with `a0 = 57`: `a4..a6 ← chainNodeOf ans` for the answer `ans` stored at `HOUT`. -/
theorem houtRed_chain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) (a : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 57#64) :
    ∃ t : MachineState,
      Steps image s 15 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (chainNodeOf a) ∧
      t.getReg .x15 = nodeLo1 (chainNodeOf a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf a)) ∧
      RegsPreserved houtRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, hpc', h14, h15, h16, hregs, hmem⟩ := houtRed_core hcode s hpc
  obtain ⟨e0, e1, e2⟩ := chainNodeOf_regs a
  refine ⟨t, hst, hpc', ?_, ?_, ?_, hregs, hmem⟩
  · rw [h14, hm0, e0]
  · rw [h15, hm8, hm16, ha0, e1]; rfl
  · rw [h16, hm16, ha0, e2]; rfl

/-- `hout_red` with `a0 = 56`: `a4..a6 ← merkleNodeOf ans` for the answer `ans` stored at `HOUT`. -/
theorem houtRed_merkle_spec {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) (a : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 56#64) :
    ∃ t : MachineState,
      Steps image s 15 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a)) ∧
      RegsPreserved houtRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, hpc', h14, h15, h16, hregs, hmem⟩ := houtRed_core hcode s hpc
  obtain ⟨e0, e1, e2⟩ := merkleNodeOf_regs a
  refine ⟨t, hst, hpc', ?_, ?_, ?_, hregs, hmem⟩
  · rw [h14, hm0, e0]
  · rw [h15, hm8, hm16, ha0, e1]; rfl
  · rw [h16, hm16, ha0, e2]; rfl

/-! ### 4.2 `NARR` (`180 × 32 B` at `0x3000`, wire order) and `write_sig_node` / `read_sig_node` -/

/-- Byte address of dword `k` (`k ∈ {0, 8, 16}`: `lo0`, `lo1`, hi) of `NARR[idx]`. -/
def narrW (idx k : Nat) : Word := BitVec.ofNat 64 (0x3000 + 32 * idx + k)

/-- Number of wire nodes held in `NARR` (`13` slots + `R` + `125` chain-type + `41` Merkle-type). -/
def N_NARR : Nat := 180

/-- `NARR[idx]` holds `nd` (`lo0`, `lo1`, and the zero-extended hi bit). -/
def NarrAt (s : MachineState) (idx : Nat) (nd : Node) : Prop :=
  s.getMem (narrW idx 0) = nodeLo0 nd ∧
  s.getMem (narrW idx 8) = nodeLo1 nd ∧
  s.getMem (narrW idx 16) = BitVec.ofNat 64 (nodeHiBit nd)

theorem narrW_toNat {idx k : Nat} (h : idx < N_NARR) (hk : k < 32) :
    (narrW idx k).toNat = 0x3000 + 32 * idx + k := by
  unfold narrW N_NARR at *; rw [BitVec.toNat_ofNat]; omega

theorem narr_shl5_eq {idx : Nat} (h : idx < N_NARR) (k : Nat) (hk : k < 32) :
    BitVec.ofNat 64 idx <<< 5 + BitVec.ofNat 64 (0x3000 + k) = narrW idx k := by
  apply BitVec.eq_of_toNat_eq
  rw [narrW_toNat h hk, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  unfold N_NARR at h; omega

/-- Distinct `NARR` words never alias. -/
theorem narrW_ne {i j k₁ k₂ : Nat} (hi : i < N_NARR) (hj : j < N_NARR) (hk₁ : k₁ < 32) (hk₂ : k₂ < 32)
    (hne : i ≠ j ∨ k₁ ≠ k₂) : narrW i k₁ ≠ narrW j k₂ := by
  intro h
  have := congrArg BitVec.toNat h
  rw [narrW_toNat hi hk₁, narrW_toNat hj hk₂] at this
  omega

theorem narrW_valid {idx k : Nat} (h : idx < N_NARR) (hk : k < 32) (hk8 : k % 8 = 0) :
    accessValid (narrW idx k) 8 = true := by
  have h1 := narrW_toNat h hk
  unfold N_NARR at h
  exact accessValid_of_nat _ 8 (by rw [h1]; unfold MEMORY_BYTES; omega) (by rw [h1]; omega)

private def wsnBlk0 : List (BitVec 32) := (writeSigNodeCode.drop 0).take 6
shrincs_block wsnSym0 := symRun {} wsnBlk0 0x1000#64 14
private theorem wsnIndep0 : allPcIndep wsnBlk0 = true := rfl

/-- Registers clobbered by `write_sig_node` (`t0`, `t1`). -/
def writeSigNodeClob : List Reg := [.x5, .x6]
private theorem wsnPres0 : regFilePreserved writeSigNodeClob wsnSym0.res.st.regs = true := rfl

/-- `write_sig_node`: `NARR[a0] ← (a4, a5, a6)`; every other dword is unchanged. -/
theorem writeSigNode_spec {image : Image} {base : Word}
    (hcode : CodeAt image base writeSigNodeCode) (s : MachineState) (hpc : s.pc = base)
    (idx : Nat) (hidx : idx < N_NARR) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 7 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem (narrW idx 0) = s.getReg .x14 ∧
      t.getMem (narrW idx 8) = s.getReg .x15 ∧
      t.getMem (narrW idx 16) = s.getReg .x16 ∧
      (∀ a : Word, a ≠ narrW idx 0 → a ≠ narrW idx 8 → a ≠ narrW idx 16 → t.getMem a = s.getMem a) ∧
      RegsPreserved writeSigNodeClob s t := by
  have hsub : CodeAt image base wsnBlk0 := by
    have := CodeAt.sub hcode 0 6 (by decide)
    simpa [wsnBlk0] using this
  have e0 : BitVec.ofNat 64 idx <<< 5 + 12288#64 = narrW idx 0 := narr_shl5_eq hidx 0 (by decide)
  have e8 : BitVec.ofNat 64 idx <<< 5 + 12296#64 = narrW idx 8 := narr_shl5_eq hidx 8 (by decide)
  have e16 : BitVec.ofNat 64 idx <<< 5 + 12304#64 = narrW idx 16 := narr_shl5_eq hidx 16 (by decide)
  have h5 : (5#64).toNat % 64 = 5 := rfl
  have hobl : wsnSym0.res.obligs s := by
    simp only [Result.obligs, wsnSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h5,
      e0, e8, e16]
    exact ⟨narrW_valid hidx (by decide) (by decide), narrW_valid hidx (by decide) (by decide),
      narrW_valid hidx (by decide) (by decide)⟩
  have hst := symRun_reloc wsnSym0 wsnIndep0 hsub s hpc hobl
  set u := wsnSym0.res.st.toState s (wsnSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, wsnSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 6))
  have hret := Steps.of_ret hcode 6 rfl u hupc
  have hregs : RegsPreserved writeSigNodeClob s u := SymState.regsPreserved wsnPres0 s _
  have n08 := narrW_ne hidx hidx (k₁ := 0) (k₂ := 8) (by decide) (by decide) (Or.inr (by decide))
  have n016 := narrW_ne hidx hidx (k₁ := 0) (k₂ := 16) (by decide) (by decide) (Or.inr (by decide))
  have n816 := narrW_ne hidx hidx (k₁ := 8) (k₂ := 16) (by decide) (by decide) (Or.inr (by decide))
  have hmem_eval : ∀ a, u.getMem a =
      if a = narrW idx 16 then s.getReg .x16 else
      if a = narrW idx 8 then s.getReg .x15 else
      if a = narrW idx 0 then s.getReg .x14 else s.getMem a := by
    intro a
    rw [hu, SymState.toState_getMem]
    simp only [wsnSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0, h5, e0, e8, e16]
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getMem_setPC, hmem_eval, if_neg n016, if_neg n08, if_pos rfl]
  · rw [MachineState.getMem_setPC, hmem_eval, if_neg n816, if_pos rfl]
  · rw [MachineState.getMem_setPC, hmem_eval, if_pos rfl]
  · intro a h0 h8 h16
    rw [MachineState.getMem_setPC, hmem_eval, if_neg h16, if_neg h8, if_neg h0]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr

/-- `write_sig_node` in node form: `NARR[idx] ← nd`, every other `NARR[j]` and every dword outside
    `[0x3000 + 32 idx, + 24)` is kept. -/
theorem writeSigNode_narr {image : Image} {base : Word}
    (hcode : CodeAt image base writeSigNodeCode) (s : MachineState) (hpc : s.pc = base)
    (idx : Nat) (hidx : idx < N_NARR) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) (nd : Node)
    (h14 : s.getReg .x14 = nodeLo0 nd) (h15 : s.getReg .x15 = nodeLo1 nd)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps image s 7 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      NarrAt t idx nd ∧
      (∀ j nd', j < N_NARR → j ≠ idx → NarrAt s j nd' → NarrAt t j nd') ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * idx ∨ 0x3000 + 32 * idx + 24 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved writeSigNodeClob s t := by
  obtain ⟨t, hst, hpc', m0, m8, m16, hother, hregs⟩ := writeSigNode_spec hcode s hpc idx hidx ha0
  have hfar : ∀ a : Word, (a.toNat < 0x3000 + 32 * idx ∨ 0x3000 + 32 * idx + 24 ≤ a.toNat) →
      t.getMem a = s.getMem a := by
    intro a ha
    apply hother <;> intro h <;> rw [h] at ha
    · rw [narrW_toNat hidx (by decide)] at ha; omega
    · rw [narrW_toNat hidx (by decide)] at ha; omega
    · rw [narrW_toNat hidx (by decide)] at ha; omega
  refine ⟨t, hst, hpc', ⟨by rw [m0, h14], by rw [m8, h15], by rw [m16, h16]⟩, ?_, hfar, hregs⟩
  intro j nd' hj hne ⟨e0, e8, e16⟩
  have key : ∀ k, k < 32 → narrW j k ≠ narrW idx 0 ∧ narrW j k ≠ narrW idx 8 ∧ narrW j k ≠ narrW idx 16 :=
    fun k hk => ⟨narrW_ne hj hidx hk (by decide) (Or.inl hne), narrW_ne hj hidx hk (by decide) (Or.inl hne),
      narrW_ne hj hidx hk (by decide) (Or.inl hne)⟩
  obtain ⟨a1, a2, a3⟩ := key 0 (by decide)
  obtain ⟨b1, b2, b3⟩ := key 8 (by decide)
  obtain ⟨c1, c2, c3⟩ := key 16 (by decide)
  exact ⟨by rw [hother _ a1 a2 a3, e0], by rw [hother _ b1 b2 b3, e8], by rw [hother _ c1 c2 c3, e16]⟩

set_option maxRecDepth 100000 in
private def rsnBlk0 : List (BitVec 32) := (readSigNodeCode.drop 0).take 6
set_option maxRecDepth 100000 in
shrincs_block rsnSym0 := symRun {} rsnBlk0 0x1000#64 14
set_option maxRecDepth 100000 in
private theorem rsnIndep0 : allPcIndep rsnBlk0 = true := rfl

/-- Registers clobbered by `read_sig_node` (`t0`, `t1`, and the outputs `a4..a6`). -/
def readSigNodeClob : List Reg := [.x5, .x6, .x14, .x15, .x16]
set_option maxRecDepth 100000 in
private theorem rsnPres0 : regFilePreserved readSigNodeClob rsnSym0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem rsnMemNil0 : rsnSym0.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
/-- `read_sig_node`: `(a4, a5, a6) ← NARR[a0]`; memory is unchanged. -/
theorem readSigNode_spec {image : Image} {base : Word}
    (hcode : CodeAt image base readSigNodeCode) (s : MachineState) (hpc : s.pc = base)
    (idx : Nat) (hidx : idx < N_NARR) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 7 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = s.getMem (narrW idx 0) ∧
      t.getReg .x15 = s.getMem (narrW idx 8) ∧
      t.getReg .x16 = s.getMem (narrW idx 16) ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved readSigNodeClob s t := by
  have hsub : CodeAt image base rsnBlk0 := by
    have := CodeAt.sub hcode 0 6 (by decide)
    simpa [rsnBlk0] using this
  have e0 : BitVec.ofNat 64 idx <<< 5 + 12288#64 = narrW idx 0 := narr_shl5_eq hidx 0 (by decide)
  have e8 : BitVec.ofNat 64 idx <<< 5 + 12296#64 = narrW idx 8 := narr_shl5_eq hidx 8 (by decide)
  have e16 : BitVec.ofNat 64 idx <<< 5 + 12304#64 = narrW idx 16 := narr_shl5_eq hidx 16 (by decide)
  have h5 : (5#64).toNat % 64 = 5 := rfl
  have hobl : rsnSym0.res.obligs s := by
    simp only [Result.obligs, rsnSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h5,
      e0, e8, e16]
    exact ⟨narrW_valid hidx (by decide) (by decide), narrW_valid hidx (by decide) (by decide),
      narrW_valid hidx (by decide) (by decide)⟩
  have hst := symRun_reloc rsnSym0 rsnIndep0 hsub s hpc hobl
  set u := rsnSym0.res.st.toState s (rsnSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, rsnSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 6))
  have hret := Steps.of_ret hcode 6 rfl u hupc
  have hregs : RegsPreserved readSigNodeClob s u := SymState.regsPreserved rsnPres0 s _
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rsnSym0.res, RegFile.get, E.eval,
      BinOp.eval, ha0, h5, e0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rsnSym0.res, RegFile.get, E.eval,
      BinOp.eval, ha0, h5, e8]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rsnSym0.res, RegFile.get, E.eval,
      BinOp.eval, ha0, h5, e16]
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rsnMemNil0 s _ a
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr

/-- `read_sig_node` in node form. -/
theorem readSigNode_narr {image : Image} {base : Word}
    (hcode : CodeAt image base readSigNodeCode) (s : MachineState) (hpc : s.pc = base)
    (idx : Nat) (hidx : idx < N_NARR) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) (nd : Node)
    (hn : NarrAt s idx nd) :
    ∃ t : MachineState,
      Steps image s 7 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 nd ∧ t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved readSigNodeClob s t := by
  obtain ⟨t, hst, hpc', r14, r15, r16, hmem, hregs⟩ := readSigNode_spec hcode s hpc idx hidx ha0
  exact ⟨t, hst, hpc', r14.trans hn.1, r15.trans hn.2.1, r16.trans hn.2.2, hmem, hregs⟩


/-! ### 4.3 `run_chain` (`40` insns): `thr`-split chain reduction

`a0 = hdr0` base, `a1 = word1`, `a2 = start`, `a3 = steps`, `a4..a6 = node`, `a7 = thr` (preserved).
Step `st` hashes `wireCircuit 1 kind layer word1 idx1 idx2 st [nd]` and reduces the answer with
`rcRed thr st`: `step1NodeOf` (`w2 % 150`) if `st < thr`, else `chainNodeOf` (`w2 % 138`). Both reductions
share the `remu` tail (`li t6, 138; bgeu t4, a7, rc_red; li t6, 150; rc_red: remu …`). HT F chains use
`thr = 1` (`Scheme.chainRed`), BGS leaf guards `thr = 1` and edge guards `thr = 0` (`Scheme.guardRed`). -/

/-- `run_chain`'s per-step reduction. -/
def rcRed (thr st : Nat) (a : BitVec 256) : Node := if st < thr then step1NodeOf a else chainNodeOf a

/-- Generic 1-block circuit hash chain with the `thr`-split reduction. -/
def chainWireM (kind layer word1 idx1 idx2 thr : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, n + 1, nd => do
    let a ← qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 start [nd])
    chainWireM kind layer word1 idx1 idx2 thr (start + 1) n (rcRed thr start a)

theorem chainWireM_add (kind layer word1 idx1 idx2 thr : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← chainWireM kind layer word1 idx1 idx2 thr start s1 nd
          chainWireM kind layer word1 idx1 idx2 thr (start + s1) s2 mid) =
      chainWireM kind layer word1 idx1 idx2 thr start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [chainWireM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [chainWireM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (rcRed thr start ans)

/-- Exact cost of one `rc_loop` iteration: step-1 path `26` steps / `158` cycles, chain path `25` / `157`. -/
def rcIterCost (thr st : Nat) : ExecCost := if st < thr then ⟨26, 158, 1, 1⟩ else ⟨25, 157, 1, 1⟩

/-- Exact cost of `n` `rc_loop` iterations from step `st`. -/
def rcLoopCost (thr : Nat) : Nat → Nat → ExecCost
  | _, 0 => ExecCost.zero
  | st, n + 1 => (rcIterCost thr st).add (rcLoopCost thr (st + 1) n)

theorem rcLoopCost_bounds (thr : Nat) : ∀ (n st : Nat),
    (rcLoopCost thr st n).steps ≤ 26 * n ∧ (rcLoopCost thr st n).cycles ≤ 158 * n ∧
      (rcLoopCost thr st n).blocks = n ∧ (rcLoopCost thr st n).calls = n := by
  intro n
  induction n with
  | zero => intro st; simp [rcLoopCost, ExecCost.zero]
  | succ n ih =>
    intro st
    obtain ⟨h1, h2, h3, h4⟩ := ih (st + 1)
    simp only [rcLoopCost, ExecCost.add, rcIterCost]
    split_ifs <;> simp only at * <;> omega

set_option maxRecDepth 100000 in
private def rcBlk0 : List (BitVec 32) := (runChainCode.drop 0).take 1
private def rcBlkSetup : List (BitVec 32) := (runChainCode.drop 1).take 12
private def rcBlkPreHash : List (BitVec 32) := (runChainCode.drop 13).take 10
private def rcBlkLoad : List (BitVec 32) := (runChainCode.drop 24).take 5
private def rcBlkStep1 : List (BitVec 32) := (runChainCode.drop 29).take 1
private def rcBlkRed : List (BitVec 32) := (runChainCode.drop 30).take 6
private def rcBlkNext : List (BitVec 32) := (runChainCode.drop 36).take 3

shrincs_block rcSym0 := symRun {} rcBlk0 0x1000#64 8
shrincs_block rcSymSetup := symRun {} rcBlkSetup 0x1000#64 16
shrincs_block rcSymPreHash := symRun {} rcBlkPreHash 0x1000#64 16
shrincs_block rcSymLoad := symRun {} rcBlkLoad 0x1000#64 8
shrincs_block rcSymStep1 := symRun {} rcBlkStep1 0x1000#64 4
shrincs_block rcSymRed := symRun {} rcBlkRed 0x1000#64 10
shrincs_block rcSymNext := symRun {} rcBlkNext 0x1000#64 6

private theorem rcIndep0 : allPcIndep rcBlk0 = true := rfl
private theorem rcIndepSetup : allPcIndep rcBlkSetup = true := rfl
private theorem rcIndepPreHash : allPcIndep rcBlkPreHash = true := rfl
private theorem rcIndepLoad : allPcIndep rcBlkLoad = true := rfl
private theorem rcIndepStep1 : allPcIndep rcBlkStep1 = true := rfl
private theorem rcIndepRed : allPcIndep rcBlkRed = true := rfl
private theorem rcIndepNext : allPcIndep rcBlkNext = true := rfl

/-- Registers clobbered by `run_chain` (`t0..t6`, `a0..a6`; `a7` is preserved). -/
def runChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

/-- Memory ranges touched by `run_chain`: `HBUF[0..64)` and `HOUT[0..32)`. -/
def runChainMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220)]

private theorem rcPres0 : regFilePreserved [] rcSym0.res.st.regs = true := rfl
private theorem rcMemNil0 : rcSym0.res.st.mem = [] := rfl
private theorem rcPresSetup : regFilePreserved runChainClob rcSymSetup.res.st.regs = true := rfl
private theorem rcPresPre : regFilePreserved [.x5, .x10, .x12, .x31] rcSymPreHash.res.st.regs = true := rfl
private theorem rcPresLoad : regFilePreserved [.x14, .x15, .x16, .x31] rcSymLoad.res.st.regs = true := rfl
private theorem rcMemNilLoad : rcSymLoad.res.st.mem = [] := rfl
private theorem rcPresStep1 : regFilePreserved [.x31] rcSymStep1.res.st.regs = true := rfl
private theorem rcMemNilStep1 : rcSymStep1.res.st.mem = [] := rfl
private theorem rcPresRed : regFilePreserved [.x15, .x16, .x31] rcSymRed.res.st.regs = true := rfl
private theorem rcMemNilRed : rcSymRed.res.st.mem = [] := rfl
private theorem rcPresNext : regFilePreserved [.x29, .x30] rcSymNext.res.st.regs = true := rfl
private theorem rcMemNilNext : rcSymNext.res.st.mem = [] := rfl

private theorem rcBlk0_spec {image : Image} {base : Word}
    (hsub : CodeAt image base rcBlk0) (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x13 = 0#64 then base + BitVec.ofNat 64 (4 * 39) else base + 4#64) ∧
      RegsPreserved [] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc rcSym0 rcIndep0 hsub s hpc trivial
  refine ⟨_, hst, ?_, SymState.regsPreserved rcPres0 s _, SymState.memEq_of_nil rcMemNil0 s _⟩
  simp only [SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval]
  by_cases h0 : s.getReg .x13 = 0#64
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base 0x9c#64
  · have hbeq : (s.getReg .x13 == 0#64) = false := beq_false_of_ne h0
    simp only [h0, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base 4#64

private theorem rcBlkSetup_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 4#64) rcBlkSetup) (s : MachineState) (hpc : s.pc = base + 4#64) :
    ∃ t : MachineState,
      Steps image s 12 12 t ∧
      t.pc = base + 0x34#64 ∧
      t.getReg .x6 = ADDR_HBUF ∧
      t.getReg .x7 = ADDR_HOUT ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x28 = s.getReg .x10 ∧
      t.getReg .x29 = s.getReg .x12 ∧
      t.getReg .x30 = s.getReg .x13 ∧
      t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x15 = s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x16 ∧
      t.getMem (ADDR_HBUF + 8#64) = s.getReg .x11 ∧
      t.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
      t.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
      t.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      t.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
      RegsPreserved runChainClob s t ∧
      MemEqOutside runChainMem s t := by
  have hst := symRun_reloc rcSymSetup rcIndepSetup hsub s hpc trivial
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rcPresSetup s _, ?_⟩
  · simp only [SymState.toState_pc, rcSymSetup.res, E.eval]; exact bv_reloc_pc base 4#64 0x30#64
  · simp [rcSymSetup.res, RegFile.get, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, RegFile.get, E.eval, ADDR_HOUT]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · intro addr haddr
    have h1 := haddr (0x1000, 0x1040) (by simp [runChainMem])
    simp only [SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval]
    have hne : ∀ k ∈ ([8#64, 32#64, 40#64, 48#64, 56#64] : List Word), addr ≠ 0x1000#64 + k := by
      intro k hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at h1; simp at h1)
    have h8 : addr ≠ 0x1008#64 := hne 8#64 (by simp)
    have h32 : addr ≠ 0x1020#64 := hne 32#64 (by simp)
    have h40 : addr ≠ 0x1028#64 := hne 40#64 (by simp)
    have h48 : addr ≠ 0x1030#64 := hne 48#64 (by simp)
    have h56 : addr ≠ 0x1038#64 := hne 56#64 (by simp)
    simp [h8, h32, h40, h48, h56]

private theorem rcBlkPreHash_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (u : MachineState) (hupc : u.pc = base + 0x34#64)
    (hu6 : u.getReg .x6 = ADDR_HBUF) (hu7 : u.getReg .x7 = ADDR_HOUT) :
    ∃ uPre : MachineState,
      Steps image u 10 10 uPre ∧
      uPre.pc = base + BitVec.ofNat 64 (4 * 23) ∧
      uPre.getReg .x5 = 0#64 ∧
      uPre.getReg .x10 = ADDR_HBUF ∧
      uPre.getReg .x12 = ADDR_HOUT ∧
      RegsPreserved [.x5, .x10, .x12, .x31] u uPre ∧
      uPre.getMem ADDR_HBUF = ((u.getReg .x28 ||| (u.getReg .x29 <<< 33)) ||| (u.getReg .x16 <<< 40)) ∧
      uPre.getMem (ADDR_HBUF + 16#64) = u.getReg .x14 ∧
      uPre.getMem (ADDR_HBUF + 24#64) = u.getReg .x15 ∧
      (∀ a : Word, a ≠ ADDR_HBUF → a ≠ ADDR_HBUF + 16#64 → a ≠ ADDR_HBUF + 24#64 →
        uPre.getMem a = u.getMem a) := by
  have hobl : rcSymPreHash.res.obligs u := by
    simp [Result.obligs, rcSymPreHash.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6, ADDR_HBUF]
    decide
  have hst := symRun_reloc rcSymPreHash rcIndepPreHash hsub u hupc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.regsPreserved rcPresPre u _, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rcSymPreHash.res, E.eval]; exact bv_reloc_pc base 0x34#64 0x28#64
  · simp [rcSymPreHash.res, RegFile.get, E.eval]
  · simp [rcSymPreHash.res, RegFile.get, E.eval, hu6]
  · simp [rcSymPreHash.res, RegFile.get, E.eval, hu7]
  · simp only [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, BinOp.eval, hu6]
    have hne1 : ADDR_HBUF ≠ ADDR_HBUF + 24#64 := by decide
    have hne2 : ADDR_HBUF ≠ ADDR_HBUF + 16#64 := by decide
    simp [hne1, hne2]
  · simp only [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, hu6]
    have hne1 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 24#64 := by decide
    simp [hne1]
  · simp [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, hu6]
  · intro a h0 h16 h24
    simp only [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, hu6]
    simp [h0, h16, h24]

private theorem rcBlkLoad_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 0x60#64) rcBlkLoad)
    (v : MachineState) (hvpc : v.pc = base + 0x60#64) (hv7 : v.getReg .x7 = ADDR_HOUT) :
    ∃ w : MachineState,
      Steps image v 5 5 w ∧
      w.pc = (if BitVec.ult (v.getReg .x29) (v.getReg .x17) then base + 0x74#64 else base + 0x78#64) ∧
      w.getReg .x14 = v.getMem ADDR_HOUT ∧
      w.getReg .x15 = v.getMem (ADDR_HOUT + 8#64) ∧
      w.getReg .x16 = v.getMem (ADDR_HOUT + 16#64) ∧
      w.getReg .x31 = 138#64 ∧
      RegsPreserved [.x14, .x15, .x16, .x31] v w ∧
      (∀ addr, w.getMem addr = v.getMem addr) := by
  have hobl : rcSymLoad.res.obligs v := by
    simp [Result.obligs, rcSymLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv7, ADDR_HOUT]
    decide
  have hst := symRun_reloc rcSymLoad rcIndepLoad hsub v hvpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rcPresLoad v _,
    SymState.memEq_of_nil rcMemNilLoad v _⟩
  · by_cases h : (v.getReg .x29).ult (v.getReg .x17) = true
    · simp only [SymState.toState_pc, rcSymLoad.res, E.eval, CmpOp.eval, h, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true]
      exact bv_reloc_pc base 0x60#64 0x14#64
    · simp only [SymState.toState_pc, rcSymLoad.res, E.eval, CmpOp.eval, h, ↓reduceIte,
        Bool.false_eq_true]
      simp only [Bool.not_eq_true] at h
      simp only [h, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc base 0x60#64 0x18#64
  · simp [rcSymLoad.res, RegFile.get, E.eval, hv7]
  · simp [rcSymLoad.res, RegFile.get, E.eval, BinOp.eval, hv7, ADDR_HOUT]
  · simp [rcSymLoad.res, RegFile.get, E.eval, BinOp.eval, hv7, ADDR_HOUT]
  · simp [rcSymLoad.res, RegFile.get, E.eval]

private theorem rcBlkStep1_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 0x74#64) rcBlkStep1)
    (v : MachineState) (hvpc : v.pc = base + 0x74#64) :
    ∃ w : MachineState,
      Steps image v 1 1 w ∧
      w.pc = base + 0x78#64 ∧
      w.getReg .x31 = 150#64 ∧
      RegsPreserved [.x31] v w ∧
      (∀ addr, w.getMem addr = v.getMem addr) := by
  have hst := symRun_reloc rcSymStep1 rcIndepStep1 hsub v hvpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved rcPresStep1 v _, SymState.memEq_of_nil rcMemNilStep1 v _⟩
  · simp only [SymState.toState_pc, rcSymStep1.res, E.eval]; exact bv_reloc_pc base 0x74#64 4#64
  · simp [rcSymStep1.res, RegFile.get, E.eval]

private theorem rcBlkRed_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 0x78#64) rcBlkRed)
    (v : MachineState) (hvpc : v.pc = base + 0x78#64) :
    ∃ w : MachineState,
      Steps image v 6 9 w ∧
      w.pc = base + 0x90#64 ∧
      w.getReg .x15 = ((v.getReg .x15 <<< 7) >>> 7) ||| (rv64_remu (v.getReg .x16) (v.getReg .x31) <<< 57) ∧
      w.getReg .x16 = rv64_remu (v.getReg .x16) (v.getReg .x31) >>> 7 ∧
      RegsPreserved [.x15, .x16, .x31] v w ∧
      (∀ addr, w.getMem addr = v.getMem addr) := by
  have hst := symRun_reloc rcSymRed rcIndepRed hsub v hvpc trivial
  refine ⟨_, hst, ?_, ?_, ?_, SymState.regsPreserved rcPresRed v _,
    SymState.memEq_of_nil rcMemNilRed v _⟩
  · simp only [SymState.toState_pc, rcSymRed.res, E.eval]; exact bv_reloc_pc base 0x78#64 0x18#64
  · simp [rcSymRed.res, RegFile.get, E.eval, BinOp.eval]
  · simp [rcSymRed.res, RegFile.get, E.eval, BinOp.eval]

private theorem rcBlkNext_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 0x90#64) rcBlkNext)
    (v : MachineState) (hvpc : v.pc = base + 0x90#64) :
    ∃ w : MachineState,
      Steps image v 3 3 w ∧
      w.pc = (if v.getReg .x30 + 0xffffffffffffffff#64 = 0#64 then base + 0x9c#64 else base + 0x34#64) ∧
      w.getReg .x29 = v.getReg .x29 + 1#64 ∧
      w.getReg .x30 = v.getReg .x30 + 0xffffffffffffffff#64 ∧
      RegsPreserved [.x29, .x30] v w ∧
      (∀ addr, w.getMem addr = v.getMem addr) := by
  have hst := symRun_reloc rcSymNext rcIndepNext hsub v hvpc trivial
  refine ⟨_, hst, ?_, ?_, ?_, SymState.regsPreserved rcPresNext v _, SymState.memEq_of_nil rcMemNilNext v _⟩
  · simp only [SymState.toState_pc, rcSymNext.res, E.eval, CmpOp.eval, BinOp.eval]
    by_cases h0 : v.getReg .x30 + 0xffffffffffffffff#64 = 0#64
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 0x90#64 0xc#64
    · have hbne : (v.getReg .x30 + 0xffffffffffffffff#64 != 0#64) = true := bne_iff_ne.mpr h0
      simp only [h0, hbne, ↓reduceIte]
      simpa using bv_reloc_pc base 0x90#64 (0xffffffffffffffa4#64)
  · simp [rcSymNext.res, RegFile.get, E.eval, BinOp.eval]
  · simp [rcSymNext.res, RegFile.get, E.eval, BinOp.eval]

/-- Post-hash part of one `rc_loop` iteration (`ld ×3`, `li 134`, `bgeu`, [`li 141`], reduction, counters,
    `bnez`). -/
private theorem runChain_post {image : Image} {base : Word}
    (hsubLoad : CodeAt image (base + 0x60#64) rcBlkLoad)
    (hsubStep1 : CodeAt image (base + 0x74#64) rcBlkStep1)
    (hsubRed : CodeAt image (base + 0x78#64) rcBlkRed)
    (hsubNext : CodeAt image (base + 0x90#64) rcBlkNext)
    (thr curStep rem' : Nat) (hthr : thr < 2 ^ 64) (hcs : curStep + (rem' + 1) ≤ 128)
    (v : MachineState) (a : BitVec 256) (hvpc : v.pc = base + 0x60#64) (hv7 : v.getReg .x7 = ADDR_HOUT)
    (hm0 : v.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : v.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : v.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (h17 : v.getReg .x17 = BitVec.ofNat 64 thr)
    (h29 : v.getReg .x29 = BitVec.ofNat 64 curStep)
    (h30 : v.getReg .x30 = BitVec.ofNat 64 (rem' + 1)) :
    ∃ w : MachineState,
      Steps image v (if curStep < thr then 15 else 14) (if curStep < thr then 18 else 17) w ∧
      w.pc = (if rem' = 0 then base + 0x9c#64 else base + 0x34#64) ∧
      w.getReg .x14 = nodeLo0 (rcRed thr curStep a) ∧
      w.getReg .x15 = nodeLo1 (rcRed thr curStep a) ∧
      w.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (rcRed thr curStep a)) ∧
      w.getReg .x29 = BitVec.ofNat 64 (curStep + 1) ∧
      w.getReg .x30 = BitVec.ofNat 64 rem' ∧
      RegsPreserved [.x14, .x15, .x16, .x29, .x30, .x31] v w ∧
      (∀ addr, w.getMem addr = v.getMem addr) := by
  obtain ⟨w1, hst1, hpc1, r14, r15, r16, r31, hregs1, hmem1⟩ := rcBlkLoad_spec hsubLoad v hvpc hv7
  have hult : BitVec.ult (v.getReg .x29) (v.getReg .x17) = decide (curStep < thr) := by
    rw [h29, h17, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hthr]
  have hrem_eq : ∀ u : MachineState, u.getReg .x30 = BitVec.ofNat 64 (rem' + 1) →
      u.getReg .x30 + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' := fun u hu => by
    rw [hu]; exact bv_ofNat_add_neg1 (by omega)
  have hpc_fin : ∀ u : MachineState, u.getReg .x30 = BitVec.ofNat 64 (rem' + 1) →
      (if u.getReg .x30 + 0xffffffffffffffff#64 = 0#64 then base + 0x9c#64 else base + 0x34#64) =
        (if rem' = 0 then base + 0x9c#64 else base + 0x34#64) := fun u hu => by
    rw [hrem_eq u hu]
    cases rem' with
    | zero => simp
    | succ r =>
      have hne : BitVec.ofNat 64 (r + 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r + 1 < 2 ^ 64)] at this; simp at this
      simp [hne]
  have hstep1 : (BitVec.ofNat 64 curStep) + 1#64 = BitVec.ofNat 64 (curStep + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases hlt : curStep < thr
  · have hpc1' : w1.pc = base + 0x74#64 := by rw [hpc1, hult]; simp [hlt]
    obtain ⟨w2, hst2, hpc2, r31', hregs2, hmem2⟩ := rcBlkStep1_spec hsubStep1 w1 hpc1'
    obtain ⟨w3, hst3, hpc3, r15', r16', hregs3, hmem3⟩ := rcBlkRed_spec hsubRed w2 hpc2
    obtain ⟨w4, hst4, hpc4, r29, r30, hregs4, hmem4⟩ := rcBlkNext_spec hsubNext w3 hpc3
    have g30 : w3.getReg .x30 = BitVec.ofNat 64 (rem' + 1) := by
      rw [hregs3 .x30 (by decide), hregs2 .x30 (by decide), hregs1 .x30 (by decide), h30]
    have g15 : w2.getReg .x15 = a.extractLsb' 64 64 := by rw [hregs2 .x15 (by decide), r15, hm8]
    have g16 : w2.getReg .x16 = a.extractLsb' 128 64 := by rw [hregs2 .x16 (by decide), r16, hm16]
    obtain ⟨e0, e1, e2⟩ := step1NodeOf_regs a
    refine ⟨w4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hlt, ↓reduceIte]; exact Steps.of_eq (hst1.trans (hst2.trans (hst3.trans hst4))) rfl rfl
    · rw [hpc4, hpc_fin w3 g30]
    · rw [hregs4 .x14 (by decide), hregs3 .x14 (by decide), hregs2 .x14 (by decide), r14, hm0, rcRed,
        if_pos hlt, e0]
    · rw [hregs4 .x15 (by decide), r15', g15, g16, r31', rcRed, if_pos hlt, e1]
    · rw [hregs4 .x16 (by decide), r16', g16, r31', rcRed, if_pos hlt, e2]
    · rw [r29, hregs3 .x29 (by decide), hregs2 .x29 (by decide), hregs1 .x29 (by decide), h29, hstep1]
    · rw [r30, hrem_eq w3 g30]
    · exact (((hregs1.trans hregs2 (by decide) (by decide)).trans hregs3 (fun _ h => h) (by decide)).trans
        hregs4 (fun _ h => h) (by decide))
    · intro addr; rw [hmem4, hmem3, hmem2, hmem1]
  · have hpc1' : w1.pc = base + 0x78#64 := by rw [hpc1, hult]; simp [hlt]
    obtain ⟨w3, hst3, hpc3, r15', r16', hregs3, hmem3⟩ := rcBlkRed_spec hsubRed w1 hpc1'
    obtain ⟨w4, hst4, hpc4, r29, r30, hregs4, hmem4⟩ := rcBlkNext_spec hsubNext w3 hpc3
    have g30 : w3.getReg .x30 = BitVec.ofNat 64 (rem' + 1) := by
      rw [hregs3 .x30 (by decide), hregs1 .x30 (by decide), h30]
    have g15 : w1.getReg .x15 = a.extractLsb' 64 64 := by rw [r15, hm8]
    have g16 : w1.getReg .x16 = a.extractLsb' 128 64 := by rw [r16, hm16]
    obtain ⟨e0, e1, e2⟩ := chainNodeOf_regs a
    refine ⟨w4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hlt, ↓reduceIte]; exact Steps.of_eq (hst1.trans (hst3.trans hst4)) rfl rfl
    · rw [hpc4, hpc_fin w3 g30]
    · rw [hregs4 .x14 (by decide), hregs3 .x14 (by decide), r14, hm0, rcRed, if_neg hlt, e0]
    · rw [hregs4 .x15 (by decide), r15', g15, g16, r31, rcRed, if_neg hlt, e1]
    · rw [hregs4 .x16 (by decide), r16', g16, r31, rcRed, if_neg hlt, e2]
    · rw [r29, hregs3 .x29 (by decide), hregs1 .x29 (by decide), h29, hstep1]
    · rw [r30, hrem_eq w3 g30]
    · exact (hregs1.trans hregs3 (by decide) (by decide)).trans hregs4 (fun _ h => h) (by decide)
    · intro addr; rw [hmem4, hmem3, hmem1]

/-- Loop invariant of `rc_loop` (`base + 0x34`). -/
def RcInv (base : Word) (kind layer word1 idx1 idx2 thr curStep rem : Nat) (curNd : Node)
    (u : MachineState) : Prop :=
  u.pc = base + 0x34#64 ∧
  u.getReg .x6 = ADDR_HBUF ∧ u.getReg .x7 = ADDR_HOUT ∧ u.getReg .x11 = 64#64 ∧
  u.getReg .x17 = BitVec.ofNat 64 thr ∧
  u.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 ∧
  u.getReg .x29 = BitVec.ofNat 64 curStep ∧
  u.getReg .x30 = BitVec.ofNat 64 rem ∧
  u.getReg .x14 = nodeLo0 curNd ∧ u.getReg .x15 = nodeLo1 curNd ∧
  u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit curNd) ∧
  u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
  u.getMem (ADDR_HBUF + 32#64) = 0#64 ∧ u.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
  u.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ u.getMem (ADDR_HBUF + 56#64) = 0#64

private theorem runChain_iter {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode)
    (hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (hsubLoad : CodeAt image (base + 0x60#64) rcBlkLoad)
    (hsubStep1 : CodeAt image (base + 0x74#64) rcBlkStep1)
    (hsubRed : CodeAt image (base + 0x78#64) rcBlkRed)
    (hsubNext : CodeAt image (base + 0x90#64) rcBlkNext)
    (hecall_code : runChainCode[23]? = some 0x00000073#32)
    (kind layer word1 idx1 idx2 thr curStep rem' : Nat) (curNd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hthr : thr < 2 ^ 64)
    (hcs : curStep + (rem' + 1) ≤ 128)
    (u : MachineState) (hinv : RcInv base kind layer word1 idx1 idx2 thr curStep (rem' + 1) curNd u) :
    SimRun image u (qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd])) 26
      (fun uNext a cost =>
        (if rem' = 0 then uNext.pc = base + 0x9c#64 ∧ uNext.getReg .x14 = nodeLo0 (rcRed thr curStep a) ∧
            uNext.getReg .x15 = nodeLo1 (rcRed thr curStep a) ∧
            uNext.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (rcRed thr curStep a))
          else RcInv base kind layer word1 idx1 idx2 thr (curStep + 1) rem' (rcRed thr curStep a) uNext) ∧
        RegsPreserved runChainClob u uNext ∧
        MemEqOutside runChainMem u uNext ∧
        cost = rcIterCost thr curStep) := by
  obtain ⟨hupc, hu6, hu7, hu11, hu17, hu28, hu29, hu30, hu14, hu15, hu16, hm8, hm32, hm40, hm48, hm56⟩ := hinv
  obtain ⟨uPre, hstPre, huPre_pc, huPre_x5, huPre_x10, huPre_x12, hregsPre,
    huPre_mem0, huPre_mem16, huPre_mem24, huPre_mem_ne⟩ :=
    rcBlkPreHash_spec hsubPre u hupc hu6 hu7
  have hfEcall : fetch image uPre = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 23 _ hecall_code uPre huPre_pc, decode_ecall]
  have huPre_x11 : uPre.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    rw [hregsPre .x11 (by decide), hu11]
  have hvalid : hashArgumentsValid uPre = true :=
    hashArgumentsValid_of uPre ADDR_HBUF ADDR_HOUT 1 huPre_x10 huPre_x11 huPre_x12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput uPre = wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd] := by
    rw [hashInput_eq_mkQuery uPre ADDR_HBUF 1 le_rfl huPre_x10 huPre_x11 (by decide) (by decide)]
    unfold wireCircuit
    apply mkQuery_congr
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = ADDR_HBUF by decide, huPre_mem0, hu28, hu29, hu16]
      exact packHdr0_step_hi_or kind layer idx1 idx2 curStep curNd hk hl hi1 hi2 (by omega)
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm8]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = ADDR_HBUF + 16#64 by decide, huPre_mem16, hu14]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = ADDR_HBUF + 24#64 by decide, huPre_mem24, hu15]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm32]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm40]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm48]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm56]; rfl
  have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall huPre_x5 hvalid hquery)
  rw [← bind_pure (qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd]))]
  refine (SimRun.bind
    (ideal₂ := fun a => pure a)
    (m₂ := 15)
    (P₂ := fun _ a _ uNext a' c₂ =>
      a' = a ∧
      (if rem' = 0 then uNext.pc = base + 0x9c#64 ∧ uNext.getReg .x14 = nodeLo0 (rcRed thr curStep a) ∧
            uNext.getReg .x15 = nodeLo1 (rcRed thr curStep a) ∧
            uNext.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (rcRed thr curStep a))
          else RcInv base kind layer word1 idx1 idx2 thr (curStep + 1) rem' (rcRed thr curStep a) uNext) ∧
      RegsPreserved runChainClob u uNext ∧
      MemEqOutside runChainMem u uNext ∧
      c₂ = ⟨if curStep < thr then 15 else 14, if curStep < thr then 18 else 17, 0, 0⟩)
    hPreHash (fun uHash a c₁ ⟨_, ⟨huHash_eq, _⟩, _, _⟩ _ => by
      subst huHash_eq
      have hvpc : (writeHash uPre a).pc = base + 0x60#64 := by
        rw [writeHash_pc, huPre_pc, BitVec.add_assoc]; rfl
      have hv7 : (writeHash uPre a).getReg .x7 = ADDR_HOUT := by
        rw [writeHash_getReg, hregsPre .x7 (by decide), hu7]
      have hwWords := writeHash_getMem_words uPre a
      rw [huPre_x12] at hwWords
      obtain ⟨vNext, hstPost, hvN_pc, hvN_14, hvN_15, hvN_16, hvN_29, hvN_30, hregsPost, hmemPost⟩ :=
        runChain_post hsubLoad hsubStep1 hsubRed hsubNext thr curStep rem' hthr hcs (writeHash uPre a) a
          hvpc hv7 hwWords.1 hwWords.2.1 hwWords.2.2.1
          (by rw [writeHash_getReg, hregsPre .x17 (by decide), hu17])
          (by rw [writeHash_getReg, hregsPre .x29 (by decide), hu29])
          (by rw [writeHash_getReg, hregsPre .x30 (by decide), hu30])
      have hHbuf_keep : ∀ off : Word, off ∈ ([8#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
          vNext.getMem (ADDR_HBUF + off) = u.getMem (ADDR_HBUF + off) := by
        intro off hoff
        rw [hmemPost (ADDR_HBUF + off)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
          (rw [writeHash_getMem_ne uPre a _ (by rw [huPre_x12]; decide) (by rw [huPre_x12]; decide)
             (by rw [huPre_x12]; decide) (by rw [huPre_x12]; decide)]
           exact huPre_mem_ne _ (by decide) (by decide) (by decide))
      have hregsAll : RegsPreserved runChainClob u vNext :=
        (hregsPre.trans (writeHash_regsPreserved [] uPre a) (fun _ h => h) (by simp)).trans
          hregsPost (by decide) (by decide)
      have hkeep : ∀ r : Reg, r ∈ ([.x6, .x7, .x11, .x17, .x28] : List Reg) → vNext.getReg r = u.getReg r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          rw [hregsPost _ (by decide), writeHash_getReg, hregsPre _ (by decide)]
      refine (SimRun.of_steps_val a hstPost).conseq (by split_ifs <;> omega) ?_
      rintro t _ c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', ?_, hregsAll, ?_, rfl⟩
      · split_ifs with hr0
        · exact ⟨by rw [hvN_pc, if_pos hr0], hvN_14, hvN_15, hvN_16⟩
        · exact ⟨by rw [hvN_pc, if_neg hr0], by rw [hkeep .x6 (by simp), hu6], by rw [hkeep .x7 (by simp), hu7],
            by rw [hkeep .x11 (by simp), hu11], by rw [hkeep .x17 (by simp), hu17],
            by rw [hkeep .x28 (by simp), hu28], hvN_29, hvN_30, hvN_14, hvN_15, hvN_16,
            by rw [hHbuf_keep 8#64 (by simp), hm8], by rw [hHbuf_keep 32#64 (by simp), hm32],
            by rw [hHbuf_keep 40#64 (by simp), hm40], by rw [hHbuf_keep 48#64 (by simp), hm48],
            by rw [hHbuf_keep 56#64 (by simp), hm56]⟩
      · intro addr haddr
        have h1 := haddr (0x1000, 0x1040) (by simp [runChainMem])
        have h2 := haddr (0x1200, 0x1220) (by simp [runChainMem])
        rw [hmemPost addr, writeHash_getMem_ne uPre a addr
          (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)]
        exact huPre_mem_ne addr
          (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1)
          (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1)
          (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1))).conseq (m₂ := 26) (by omega) ?_
  rintro uNext a cost ⟨uHash, a0, c₁, c₂, ⟨cHash, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpost, hregs, hmem, rfl⟩, _, rfl⟩ _
  refine ⟨hpost, hregs, hmem, ?_⟩
  unfold rcIterCost
  split_ifs <;> simp [ExecCost.add, wireCircuit, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]

private theorem runChain_loop {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode)
    (hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (hsubLoad : CodeAt image (base + 0x60#64) rcBlkLoad)
    (hsubStep1 : CodeAt image (base + 0x74#64) rcBlkStep1)
    (hsubRed : CodeAt image (base + 0x78#64) rcBlkRed)
    (hsubNext : CodeAt image (base + 0x90#64) rcBlkNext)
    (hecall_code : runChainCode[23]? = some 0x00000073#32)
    (kind layer word1 idx1 idx2 thr : Nat)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hthr : thr < 2 ^ 64) :
    ∀ (rem : Nat) (curStep : Nat) (curNd : Node) (u : MachineState),
      1 ≤ rem → curStep + rem ≤ 128 →
      RcInv base kind layer word1 idx1 idx2 thr curStep rem curNd u →
      SimRun image u (chainWireM kind layer word1 idx1 idx2 thr curStep rem curNd) (26 * rem)
        (fun t res cost =>
          t.pc = base + 0x9c#64 ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob u t ∧
          MemEqOutside runChainMem u t ∧
          cost = rcLoopCost thr curStep rem) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro curStep curNd u _ hcs hinv
    have hiter := runChain_iter hcode hsubPre hsubLoad hsubStep1 hsubRed hsubNext hecall_code
      kind layer word1 idx1 idx2 thr curStep rem' curNd hk hl hi1 hi2 hthr hcs u hinv
    unfold chainWireM
    cases rem' with
    | zero =>
      simp only [chainWireM]
      refine (SimRun.bind
        (ideal₂ := fun a => pure (rcRed thr curStep a))
        (m₂ := 0)
        (P₂ := fun uNext a _ t res c₂ => t = uNext ∧ res = rcRed thr curStep a ∧ c₂ = ⟨0, 0, 0, 0⟩)
        hiter (fun uNext a _ _ _ => SimRun.of_steps_val (rcRed thr curStep a) (Steps.refl uNext))).conseq
        (m₂ := 26 * 1) (by omega) ?_
      rintro t res cost ⟨uNext, a, c₁, c₂, ⟨hpost, hregs, hmem, rfl⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
      simp only [↓reduceIte] at hpost
      obtain ⟨hpcN, h14, h15, h16⟩ := hpost
      refine ⟨hpcN, h14, h15, h16, hregs, hmem, ?_⟩
      simp [rcLoopCost, ExecCost.add, ExecCost.zero]
    | succ rem'' =>
      have hcomb := SimRun.bind
        (ideal₂ := fun a => chainWireM kind layer word1 idx1 idx2 thr (curStep + 1) (rem'' + 1)
          (rcRed thr curStep a))
        (m₂ := 26 * (rem'' + 1))
        (P₂ := fun uNext a _ t res c₂ =>
          t.pc = base + 0x9c#64 ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob uNext t ∧
          MemEqOutside runChainMem uNext t ∧
          c₂ = rcLoopCost thr (curStep + 1) (rem'' + 1))
        hiter (fun uNext a _ hpost _ => by
          rcases hpost with ⟨hinv', _, _, _⟩
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hinv'
          exact ih (curStep + 1) (rcRed thr curStep a) uNext (by omega) (by omega) hinv')
      refine hcomb.conseq (m₂ := 26 * (rem'' + 1 + 1)) (by omega) ?_
      rintro t res cost ⟨uNext, a, c₁, c₂, ⟨_, hregs1, hmem1, rfl⟩,
        _, ⟨htpc, h14, h15, h16, hregs2, hmem2, rfl⟩, _, rfl⟩ _
      exact ⟨htpc, h14, h15, h16, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, rfl⟩

/-- **`run_chain` spec.** From `a0 = hdr0` base, `a1 = word1`, `a2 = start`, `a3 = n`, `a4..a6 = nd`,
    `a7 = thr`, runs `chainWireM … thr start n nd` in exact query lockstep and returns the node in
    `a4..a6`; `a7` and everything outside `runChainClob` / `runChainMem` are preserved. -/
theorem runChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode)
    (kind layer word1 idx1 idx2 thr start n : Nat) (nd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hthr : thr < 2 ^ 64)
    (hsteps : start + n ≤ 128)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 start)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 n)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 thr) :
    SimRun image s (chainWireM kind layer word1 idx1 idx2 thr start n nd) (14 + 26 * n)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res ∧
        t.getReg .x15 = nodeLo1 res ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside runChainMem s t ∧
        cost = if n = 0 then ⟨2, 2, 0, 0⟩ else
          ((ExecCost.mk 13 13 0 0).add (rcLoopCost thr start n)).add ⟨1, 1, 0, 0⟩) := by
  have hret_code : runChainCode[39]? = some 0x00008067#32 := rfl
  have hecall_code : runChainCode[23]? = some 0x00000073#32 := rfl
  have hsub0 : CodeAt image base rcBlk0 := by
    have := CodeAt.sub hcode 0 1 (by decide)
    simpa [rcBlk0] using this
  have hsubSetup : CodeAt image (base + 4#64) rcBlkSetup := CodeAt.sub hcode 1 12 (by decide)
  have hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash := CodeAt.sub hcode 13 10 (by decide)
  have hsubLoad : CodeAt image (base + 0x60#64) rcBlkLoad := CodeAt.sub hcode 24 5 (by decide)
  have hsubStep1 : CodeAt image (base + 0x74#64) rcBlkStep1 := CodeAt.sub hcode 29 1 (by decide)
  have hsubRed : CodeAt image (base + 0x78#64) rcBlkRed := CodeAt.sub hcode 30 6 (by decide)
  have hsubNext : CodeAt image (base + 0x90#64) rcBlkNext := CodeAt.sub hcode 36 3 (by decide)
  obtain ⟨s1, hst0, hpc1, hregs0, hmem0⟩ := rcBlk0_spec hsub0 s hpc
  cases n with
  | zero =>
    simp only [chainWireM]
    have hpc0 : s1.pc = base + BitVec.ofNat 64 (4 * 39) := by simpa [ha3] using hpc1
    have hstRet := Steps.of_ret hcode 39 hret_code s1 hpc0
    have htot : Steps image s 2 2 (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) :=
      Steps.of_eq (hst0.trans hstRet) (by rfl) (by rfl)
    refine (SimRun.of_steps_val nd htot).conseq (m₂ := 14 + 26 * 0) (by omega) ?_
    rintro t _ cost ⟨rfl, rfl, rfl⟩ _
    have hregs_fin : RegsPreserved [] s (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) :=
      hregs0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (fun _ h => h)
    refine ⟨?_, ?_, ?_, ?_, hregs_fin.mono (by simp), ?_, rfl⟩
    · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs0 .x1 (by simp)]
    · rw [hregs_fin .x14 (by simp), ha4]
    · rw [hregs_fin .x15 (by simp), ha5]
    · rw [hregs_fin .x16 (by simp), ha6]
    · intro a _; rw [MachineState.getMem_setPC, hmem0 a]
  | succ m =>
    have hm1_ne : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ 64)] at this
      simp at this
    have hpc0 : s1.pc = base + 4#64 := by simpa [ha3, hm1_ne] using hpc1
    obtain ⟨sLoop, hstSetup, hpcLoop, h6, h7, h11, h28, h29, h30, h14, h15, h16,
      hm8, hm32, hm40, hm48, hm56, hregsSetup, hmemSetup⟩ := rcBlkSetup_spec hsubSetup s1 hpc0
    have hInitSteps : Steps image s 13 13 sLoop :=
      Steps.of_eq (hst0.trans hstSetup) (by rfl) (by rfl)
    have hregs_init : RegsPreserved runChainClob s sLoop :=
      hregs0.trans hregsSetup (by simp) (fun _ h => h)
    have hmem_init : MemEqOutside runChainMem s sLoop :=
      fun addr haddr => (hmemSetup addr haddr).trans (hmem0 addr)
    have hinv : RcInv base kind layer word1 idx1 idx2 thr start (m + 1) nd sLoop :=
      ⟨hpcLoop, h6, h7, h11, by rw [hregs_init .x17 (by decide), ha7],
        by rw [h28, hregs0 .x10 (by simp), ha0],
        by rw [h29, hregs0 .x12 (by simp), ha2],
        by rw [h30, hregs0 .x13 (by simp), ha3],
        by rw [h14, hregs0 .x14 (by simp), ha4],
        by rw [h15, hregs0 .x15 (by simp), ha5],
        by rw [h16, hregs0 .x16 (by simp), ha6],
        by rw [hm8, hregs0 .x11 (by simp), ha1],
        hm32, hm40, hm48, hm56⟩
    have hloop_call := runChain_loop hcode hsubPre hsubLoad hsubStep1 hsubRed hsubNext hecall_code
      kind layer word1 idx1 idx2 thr hk hl hi1 hi2 hthr (m + 1) start nd sLoop (by omega) hsteps hinv
    have hInitLoop := SimRun.steps_then hInitSteps hloop_call
    have hFinal := SimRun.then_steps hInitLoop (fun t res cost ⟨c', ⟨htpc, _⟩, _, _⟩ _ =>
      Steps.of_ret hcode 39 hret_code t (by rw [htpc]))
    refine hFinal.conseq (m₂ := 14 + 26 * (m + 1)) (by omega) ?_
    rintro u res cost ⟨t, c₁, ⟨c', ⟨htpc, h14', h15', h16', hregs_l, hmem_l, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hra : t.getReg .x1 = s.getReg .x1 :=
      (hregs_init.trans hregs_l (fun _ h => h) (fun _ h => h)) .x1 (by decide)
    refine ⟨by rw [hra]; rfl, by simpa using h14', by simpa using h15', by simpa using h16', ?_, ?_, ?_⟩
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact (hregs_init.trans hregs_l (fun _ h => h) (fun _ h => h)) r hr
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact (hmem_init.trans hmem_l) a ha
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]

/-- Cost bounds of `runChain_spec`: `≤ 14 + 26 n` steps, `≤ 14 + 158 n` cycles, exactly `n` blocks/calls. -/
theorem runChain_cost_le (thr start n : Nat) :
    let c : ExecCost := if n = 0 then ⟨2, 2, 0, 0⟩ else
      ((ExecCost.mk 13 13 0 0).add (rcLoopCost thr start n)).add ⟨1, 1, 0, 0⟩
    c.steps ≤ 14 + 26 * n ∧ c.cycles ≤ 14 + 158 * n ∧ c.blocks = n ∧ c.calls = n := by
  intro c
  obtain ⟨h1, h2, h3, h4⟩ := rcLoopCost_bounds thr n start
  by_cases hn : n = 0
  · subst hn; simp [c]
  · simp only [c, hn, ↓reduceIte, ExecCost.add]; omega

/-! ### 4.4 Inline `chain_idx` (`7` insns): HT chain `ci` → `NARR` index

`a0 ← 9 + l` if `ci = step1Idx` (`CTRS[6]`), else `OB_l + ci − [ci > step1Idx]` (`s1 = l`, `s5 = OB_l`).
Two instances: `x = s8` in `ht_build_tree` (keygen `0x1278`, sign `0x2220`), `x = s6` in `ht_ver_tree`
(verify `0x1d90`). Both fall through to the `done` label at `base + 28`. -/

/-- `NARR` index of HT chain `ci` of layer `l` (`ob = OB_l`, `s1 = step1Idx`). -/
def chainIdxNat (l ob s1 ci : Nat) : Nat := if ci = s1 then 9 + l else ob + ci - (if s1 < ci then 1 else 0)

def chainIdxBuildCode : List (BitVec 32) := (keygenCode.drop 158).take 7
set_option maxRecDepth 100000 in
def chainIdxVerCode : List (BitVec 32) := (verifyCode.drop 868).take 7

theorem codeAt_chainIdxBuild_keygen : CodeAt keygenImage 0x1278#64 chainIdxBuildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_chainIdxBuild_sign : CodeAt signImage 0x2220#64 chainIdxBuildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_chainIdxVer_verify : CodeAt verifyImage 0x1d90#64 chainIdxVerCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem chainIdx_pc_keygen : (0x1278#64 : Word) + 28#64 = AutoLayout.KG_PC_hbt_ci_done := rfl
theorem chainIdx_pc_sign : (0x2220#64 : Word) + 28#64 = AutoLayout.SG_PC_hbt_ci_done := rfl
theorem chainIdx_pc_verify : (0x1d90#64 : Word) + 28#64 = AutoLayout.VR_PC_hvt_rsn_ok := rfl

private def cibBlk0 : List (BitVec 32) := (chainIdxBuildCode.drop 0).take 4
private def cibBlk1 : List (BitVec 32) := (chainIdxBuildCode.drop 4).take 3
set_option maxRecDepth 100000 in
private def civBlk0 : List (BitVec 32) := (chainIdxVerCode.drop 0).take 4
set_option maxRecDepth 100000 in
private def civBlk1 : List (BitVec 32) := (chainIdxVerCode.drop 4).take 3
shrincs_block cibSym0 := symRun {} cibBlk0 0x1000#64 8
shrincs_block cibSym1 := symRun {} cibBlk1 0x1000#64 8
set_option maxRecDepth 100000 in
shrincs_block civSym0 := symRun {} civBlk0 0x1000#64 8
set_option maxRecDepth 100000 in
shrincs_block civSym1 := symRun {} civBlk1 0x1000#64 8
private theorem cibIndep0 : allPcIndep cibBlk0 = true := rfl
private theorem cibIndep1 : allPcIndep cibBlk1 = true := rfl
set_option maxRecDepth 100000 in
private theorem civIndep0 : allPcIndep civBlk0 = true := rfl
set_option maxRecDepth 100000 in
private theorem civIndep1 : allPcIndep civBlk1 = true := rfl

/-- Registers clobbered by `chain_idx` (`t0`, `t1`, `a0`). -/
def chainIdxClob : List Reg := [.x5, .x6, .x10]

private theorem cibPres0 : regFilePreserved chainIdxClob cibSym0.res.st.regs = true := rfl
private theorem cibPres1 : regFilePreserved chainIdxClob cibSym1.res.st.regs = true := rfl
private theorem cibMem0 : cibSym0.res.st.mem = [] := rfl
private theorem cibMem1 : cibSym1.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
private theorem civPres0 : regFilePreserved chainIdxClob civSym0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem civPres1 : regFilePreserved chainIdxClob civSym1.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem civMem0 : civSym0.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
private theorem civMem1 : civSym1.res.st.mem = [] := rfl

private theorem chainIdx_arith (l ob s1 ci : Nat) (hl : l < 2 ^ 32) (hob : ob < 2 ^ 32) (hs1 : s1 < 2 ^ 32)
    (hci : ci < 2 ^ 32) (hne : ci ≠ s1) :
    BitVec.ofNat 64 ci - (if BitVec.ult (BitVec.ofNat 64 s1) (BitVec.ofNat 64 ci) then 1#64 else 0#64) +
      BitVec.ofNat 64 ob = BitVec.ofNat 64 (chainIdxNat l ob s1 ci) := by
  have hult : BitVec.ult (BitVec.ofNat 64 s1) (BitVec.ofNat 64 ci) = decide (s1 < ci) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  rw [hult]
  unfold chainIdxNat
  rw [if_neg hne]
  apply BitVec.eq_of_toNat_eq
  by_cases h : s1 < ci
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega

/-- `chain_idx` (`x = s8`, `ht_build_tree`): `a0 ← chainIdxNat l OB_l step1Idx ci`. -/
theorem chainIdxBuild_spec {image : Image} {base : Word}
    (hcode : CodeAt image base chainIdxBuildCode) (s : MachineState) (hpc : s.pc = base)
    (l ob s1 ci : Nat) (hl : l < 2 ^ 32) (hob : ob < 2 ^ 32) (hs1 : s1 < 2 ^ 32) (hci : ci < 2 ^ 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hx : s.getReg .x24 = BitVec.ofNat 64 ci) (hm : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1) :
    ∃ t : MachineState, ∃ k : Nat,
      Steps image s k k t ∧ k ≤ 7 ∧
      t.pc = base + 28#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (chainIdxNat l ob s1 ci) ∧
      RegsPreserved chainIdxClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base cibBlk0 := by
    have := CodeAt.sub hcode 0 4 (by decide); simpa [cibBlk0] using this
  have hsub1 : CodeAt image (base + 16#64) cibBlk1 := CodeAt.sub hcode 4 3 (by decide)
  have hm' : s.getMem 4992#64 = BitVec.ofNat 64 s1 := hm
  have hst0 := symRun_reloc cibSym0 cibIndep0 hsub0 s hpc trivial
  set u := cibSym0.res.st.toState s (cibSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hreg0 : RegsPreserved chainIdxClob s u := SymState.regsPreserved cibPres0 s _
  have hmem0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil cibMem0 s _
  have hu5 : u.getReg .x5 = BitVec.ofNat 64 s1 := by simp [hu, cibSym0.res, RegFile.get, E.eval, hm']
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 l + 9#64 := by
    simp [hu, cibSym0.res, RegFile.get, E.eval, BinOp.eval, h9]
  by_cases heq : ci = s1
  · have hupc : u.pc = base + 28#64 := by
      simp only [hu, SymState.toState_pc, cibSym0.res, E.eval, CmpOp.eval, hx, hm', heq, beq_self_eq_true,
        ↓reduceIte]
      exact bv_reloc_pc0 base 28#64
    refine ⟨u, 4, hst0, by decide, hupc, ?_, hreg0, hmem0⟩
    rw [hu10]; unfold chainIdxNat; rw [if_pos heq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hne : (BitVec.ofNat 64 ci == BitVec.ofNat 64 s1) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply heq
      have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    have hupc : u.pc = base + 16#64 := by
      simp only [hu, SymState.toState_pc, cibSym0.res, E.eval, CmpOp.eval, hx, hm', hne, Bool.false_eq_true,
        ↓reduceIte]
      exact bv_reloc_pc0 base 16#64
    have hst1 := symRun_reloc cibSym1 cibIndep1 hsub1 u hupc trivial
    set w := cibSym1.res.st.toState u (cibSym1.res.pc.eval u + (base + 16#64 - 0x1000#64)) with hw
    have hreg1 : RegsPreserved chainIdxClob u w := SymState.regsPreserved cibPres1 u _
    refine ⟨w, 7, Steps.of_eq (hst0.trans hst1) rfl rfl, le_rfl, ?_, ?_, hreg0.trans hreg1 (fun _ h => h)
      (fun _ h => h), fun a => (SymState.memEq_of_nil cibMem1 u _ a).trans (hmem0 a)⟩
    · simp only [hw, SymState.toState_pc, cibSym1.res, E.eval]; exact bv_reloc_pc base 16#64 12#64
    · simp only [hw, SymState.toState_getReg, cibSym1.res, RegFile.get, E.eval, BinOp.eval]
      have gx24 : u.getReg .x24 = BitVec.ofNat 64 ci := by rw [hreg0 .x24 (by decide), hx]
      have g21 : u.getReg .x21 = BitVec.ofNat 64 ob := by rw [hreg0 .x21 (by decide), h21]
      simp only [hu5, gx24, g21]
      exact chainIdx_arith l ob s1 ci hl hob hs1 hci heq

set_option maxRecDepth 100000 in
/-- `chain_idx` (`x = s6`, `ht_ver_tree`): `a0 ← chainIdxNat l OB_l step1Idx ci`. -/
theorem chainIdxVer_spec {image : Image} {base : Word}
    (hcode : CodeAt image base chainIdxVerCode) (s : MachineState) (hpc : s.pc = base)
    (l ob s1 ci : Nat) (hl : l < 2 ^ 32) (hob : ob < 2 ^ 32) (hs1 : s1 < 2 ^ 32) (hci : ci < 2 ^ 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hx : s.getReg .x22 = BitVec.ofNat 64 ci) (hm : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1) :
    ∃ t : MachineState, ∃ k : Nat,
      Steps image s k k t ∧ k ≤ 7 ∧
      t.pc = base + 28#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (chainIdxNat l ob s1 ci) ∧
      RegsPreserved chainIdxClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base civBlk0 := by
    have := CodeAt.sub hcode 0 4 (by decide); simpa [civBlk0] using this
  have hsub1 : CodeAt image (base + 16#64) civBlk1 := CodeAt.sub hcode 4 3 (by decide)
  have hm' : s.getMem 4992#64 = BitVec.ofNat 64 s1 := hm
  have hst0 := symRun_reloc civSym0 civIndep0 hsub0 s hpc trivial
  set u := civSym0.res.st.toState s (civSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hreg0 : RegsPreserved chainIdxClob s u := SymState.regsPreserved civPres0 s _
  have hmem0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil civMem0 s _
  have hu5 : u.getReg .x5 = BitVec.ofNat 64 s1 := by simp [hu, civSym0.res, RegFile.get, E.eval, hm']
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 l + 9#64 := by
    simp [hu, civSym0.res, RegFile.get, E.eval, BinOp.eval, h9]
  by_cases heq : ci = s1
  · have hupc : u.pc = base + 28#64 := by
      simp only [hu, SymState.toState_pc, civSym0.res, E.eval, CmpOp.eval, hx, hm', heq, beq_self_eq_true,
        ↓reduceIte]
      exact bv_reloc_pc0 base 28#64
    refine ⟨u, 4, hst0, by decide, hupc, ?_, hreg0, hmem0⟩
    rw [hu10]; unfold chainIdxNat; rw [if_pos heq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hne : (BitVec.ofNat 64 ci == BitVec.ofNat 64 s1) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply heq
      have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    have hupc : u.pc = base + 16#64 := by
      simp only [hu, SymState.toState_pc, civSym0.res, E.eval, CmpOp.eval, hx, hm', hne, Bool.false_eq_true,
        ↓reduceIte]
      exact bv_reloc_pc0 base 16#64
    have hst1 := symRun_reloc civSym1 civIndep1 hsub1 u hupc trivial
    set w := civSym1.res.st.toState u (civSym1.res.pc.eval u + (base + 16#64 - 0x1000#64)) with hw
    have hreg1 : RegsPreserved chainIdxClob u w := SymState.regsPreserved civPres1 u _
    refine ⟨w, 7, Steps.of_eq (hst0.trans hst1) rfl rfl, le_rfl, ?_, ?_, hreg0.trans hreg1 (fun _ h => h)
      (fun _ h => h), fun a => (SymState.memEq_of_nil civMem1 u _ a).trans (hmem0 a)⟩
    · simp only [hw, SymState.toState_pc, civSym1.res, E.eval]; exact bv_reloc_pc base 16#64 12#64
    · simp only [hw, SymState.toState_getReg, civSym1.res, RegFile.get, E.eval, BinOp.eval]
      have gx22 : u.getReg .x22 = BitVec.ofNat 64 ci := by rw [hreg0 .x22 (by decide), hx]
      have g21 : u.getReg .x21 = BitVec.ofNat 64 ob := by rw [hreg0 .x21 (by decide), h21]
      simp only [hu5, gx22, g21]
      exact chainIdx_arith l ob s1 ci hl hob hs1 hci heq

/-! ### 4.5 Raw 97-bit counter-mode randomizer `R_i = (R_0 + i) mod 2^97` (`sign`'s `sign_hmsg_next`)

`sign` keeps `R` as the pair `(s0, s1) = (lo0, hi)` with `R = lo0 + 2^64·hi`, `hi < 2^33`
(`s1 = (ans[64,128) << 31) >> 31` after `PRF_msg`). The 5-instruction block at `sign_hmsg_next`
(`addi s0, s0, 1; sltiu t0, s0, 1; add s1, s1, t0; slli s1, s1, 31; srli s1, s1, 31`) increments it modulo
`2^97` (`addModR_spec`), so after `i` trials it holds `rAt R_0 i` (`addModR_rAt`). `rPair_split` gives the
initial pair from the `PRF_msg` answer, `rPair_regs` the `NARR[12]` registers (`a4 = s0`, `a5 = s1`,
`a6 = s5 = 0`) and `rPair_hmsg` the `H_msg` words `w1 = s0`, `w2 = s1`. -/

/-- Value of the counter pair. -/
def rPair (lo0 hi : Nat) : Nat := lo0 + 2 ^ 64 * hi

theorem rAt_succ_toNat (r0 : RVal) (i : Nat) :
    (rAt r0 (i + 1)).toNat = ((rAt r0 i).toNat + 1) % 2 ^ 97 := by
  rw [rAt_toNat, rAt_toNat]; omega

/-- Initial pair from the `PRF_msg` answer: `s0 = ans[0,64)`, `s1 = (ans[64,128) << 31) >> 31`. -/
theorem rPair_split (a : BitVec 256) :
    (rOfAns a).toNat = rPair (a.extractLsb' 0 64).toNat ((a.extractLsb' 64 64 <<< 31) >>> 31).toNat ∧
    ((a.extractLsb' 64 64 <<< 31) >>> 31).toNat < 2 ^ 33 := by
  rw [bv_shl_shr_toNat _ 31 (by decide)]
  unfold rOfAns rPair
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := a.isLt
  generalize a.toNat = A at *
  constructor <;> omega

/-- `NARR[12]` registers of `R` (`R.setWidth 129`) from its pair: `a4 = s0`, `a5 = s1`, `a6 = 0`. -/
theorem rPair_regs (r : RVal) (lo0 hi : Nat) (hr : r.toNat = rPair lo0 hi)
    (hlo : lo0 < 2 ^ 64) (hhi : hi < 2 ^ 33) :
    nodeLo0 (r.setWidth 129) = BitVec.ofNat 64 lo0 ∧
    nodeLo1 (r.setWidth 129) = BitVec.ofNat 64 hi ∧
    BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) = 0#64 := by
  have hx : (r.setWidth 129).toNat = rPair lo0 hi := by
    rw [BitVec.toNat_setWidth, hr]; unfold rPair; omega
  obtain ⟨e0, e1, e2⟩ := node_regs_of_toNat _ _ hx
  unfold rPair at e0 e1 e2
  refine ⟨e0.trans ?_, e1.trans ?_, e2.trans ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)

/-- `H_msg` words `1, 2` of `wireHMsg r` from the pair (`w1 = s0`, `w2 = s1`). -/
theorem rPair_hmsg (r : RVal) (lo0 hi : Nat) (hr : r.toNat = rPair lo0 hi)
    (hlo : lo0 < 2 ^ 64) (hhi : hi < 2 ^ 33) :
    r.extractLsb' 0 64 = BitVec.ofNat 64 lo0 ∧ (r.extractLsb' 64 33).setWidth 64 = BitVec.ofNat 64 hi := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, hr]
    unfold rPair; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hr]
    unfold rPair; omega

theorem addModR_nat (lo0 hi : Nat) (hlo : lo0 < 2 ^ 64) (hhi : hi < 2 ^ 33) :
    rPair ((lo0 + 1) % 2 ^ 64) ((hi + (if (lo0 + 1) % 2 ^ 64 = 0 then 1 else 0)) % 2 ^ 33) =
      (rPair lo0 hi + 1) % 2 ^ 97 := by
  unfold rPair; split_ifs <;> omega

set_option maxRecDepth 100000 in
/-- The counter-increment code (`sign_hmsg_next`, first `5` insns). -/
def addModRCode : List (BitVec 32) := (signCode.drop 57).take 5

set_option maxRecDepth 100000 in
theorem codeAt_addModR_sign : CodeAt signImage AutoLayout.SG_PC_sign_hmsg_next addModRCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 100000 in
private def amrBlk0 : List (BitVec 32) := (addModRCode.drop 0).take 5
set_option maxRecDepth 100000 in
shrincs_block amrSym0 := symRun {} amrBlk0 0x1000#64 8
set_option maxRecDepth 100000 in
private theorem amrIndep0 : allPcIndep amrBlk0 = true := rfl

/-- Registers clobbered by the counter increment (`t0`, `s0`, `s1`). -/
def addModRClob : List Reg := [.x5, .x8, .x9]
set_option maxRecDepth 100000 in
private theorem amrPres0 : regFilePreserved addModRClob amrSym0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem amrMem0 : amrSym0.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
/-- **`addModR`**: the `5`-instruction increment maps the pair of `R` to the pair of `(R + 1) mod 2^97`,
    keeping `hi < 2^33`; it falls through to `sign_hmsg_next + 20` (the trial-counter update). -/
theorem addModR_spec {base : Word} {image : Image} (hcode : CodeAt image base addModRCode)
    (s : MachineState) (hpc : s.pc = base)
    (lo0 hi : Nat) (hlo : lo0 < 2 ^ 64) (hhi : hi < 2 ^ 33)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 lo0) (h9 : s.getReg .x9 = BitVec.ofNat 64 hi) :
    ∃ t : MachineState, ∃ lo0' hi' : Nat,
      Steps image s 5 5 t ∧
      t.pc = base + 20#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 lo0' ∧ t.getReg .x9 = BitVec.ofNat 64 hi' ∧
      lo0' < 2 ^ 64 ∧ hi' < 2 ^ 33 ∧
      rPair lo0' hi' = (rPair lo0 hi + 1) % 2 ^ 97 ∧
      RegsPreserved addModRClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base amrBlk0 := by
    have := CodeAt.sub hcode 0 5 (by decide); simpa [amrBlk0] using this
  have hst := symRun_reloc amrSym0 amrIndep0 hsub s hpc trivial
  set u := amrSym0.res.st.toState s (amrSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  set lo0' := (lo0 + 1) % 2 ^ 64 with hlo0'
  set m1 := hi + (if lo0' = 0 then 1 else 0) with hm1
  have e8 : BitVec.ofNat 64 lo0 + 1#64 = BitVec.ofNat 64 lo0' := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, hlo0']
  have hl' : lo0' < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hult : BitVec.ult (BitVec.ofNat 64 lo0') 1#64 = decide (lo0' = 0) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hl']
    by_cases h0 : lo0' = 0 <;> simp [h0] <;> omega
  have hm1lt : m1 < 2 ^ 64 := by simp only [hm1]; split <;> omega
  have em1 : BitVec.ofNat 64 hi + (if lo0' = 0 then (1 : Word) else 0) = BitVec.ofNat 64 m1 := by
    rw [hm1]; split_ifs <;> (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) <;> omega
  have ehi : (BitVec.ofNat 64 m1 <<< 31) >>> 31 = BitVec.ofNat 64 (m1 % 2 ^ 33) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ 31 (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1lt]
    omega
  have sh31 : (31#64 : Word).toNat % 64 = 31 := rfl
  refine ⟨u, lo0', m1 % 2 ^ 33, hst, ?_, ?_, ?_, hl', Nat.mod_lt _ (by decide), addModR_nat lo0 hi hlo hhi,
    SymState.regsPreserved amrPres0 s _, SymState.memEq_of_nil amrMem0 s _⟩
  · simp only [hu, SymState.toState_pc, amrSym0.res, E.eval]; exact bv_reloc_pc0 base 20#64
  · simp only [hu, SymState.toState_getReg, amrSym0.res, RegFile.get, E.eval, BinOp.eval, h8, e8]
  · simp only [hu, SymState.toState_getReg, amrSym0.res, RegFile.get, E.eval, BinOp.eval, h8, h9, e8,
      hult, decide_eq_true_eq, em1, sh31, ehi]

/-- Iterated form: if the pair holds `rAt r0 i`, one increment makes it hold `rAt r0 (i + 1)`. -/
theorem addModR_rAt (r0 : RVal) (i lo0 hi lo0' hi' : Nat)
    (h : rPair lo0 hi = (rAt r0 i).toNat)
    (h' : rPair lo0' hi' = (rPair lo0 hi + 1) % 2 ^ 97) :
    rPair lo0' hi' = (rAt r0 (i + 1)).toNat := by
  rw [h', h, rAt_succ_toNat]

end ShrincsGolfCandidate.Bgs4.Machine.Base
