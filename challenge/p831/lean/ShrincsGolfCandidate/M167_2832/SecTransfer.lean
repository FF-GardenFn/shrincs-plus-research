-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness
import ShrincsGolfCandidate.M167_2832.MaxFormClosure
import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# `M167_2832` Finite-Table Equivalence, Ideal Transfer, Keygen-Floor, and Budget Trimming (`SecTransfer.lean`)

Zero dependency on `Bgs4.Scheme` or `Machine/`. Provides:
1. Functional security game (`Programs`, `machinePrograms`, `signingOracle`, `interact`,
   `checkForgery`, `game`, `experiment`, `IdealSecure`, `machine_game`, `machine_experiment`).
2. Query cutoff (`cut`, `runWithState`, `cut_bound`, `cut_cost`, `cut_event`, `win_within_budget`).
3. Lazy-to-eager finite-table equivalence on `OracleComp World` (`footprint`, `fixed`, `shared`,
   `shared_eager`, `shared_ext`, `shared_event_le`, `shared_event_bound`), reusing
   `Budgets.extend` / `Budgets.tableDraw` directly for zero-cost `CapReduce` interoperability.
4. Exact query-count instrumentation (`count`, `runFixed`, `calls`, `Dominates`,
   `security_of_ideal`, `submission_security_of_ideal`).
5. Keygen call lower bound (`Q_MIN_M167 = 65,440 ≤ calls h (keygenIdeal sk)`) and
   `security_below_keygen` (`Q < Q_MIN_M167 → Pr[r.1 = true ∧ r.2 ≤ Q] = 0`).
6. Budget trimming (`gameTrimmed`, `gameTrimmedWithSk`, `progWith`, `signPlain`, `real_le_trimmed`).
-/

namespace ShrincsGolfCandidate.M167_2832.SecTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets
  (M167Sizes m167Sub idealProgram OutputRefines CompRefines OnlyQueries
   onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono
   extend extend_update tableSampler tableDraw absorb)
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (Q_MIN_M167)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Functional Security Game and Machine Boundary -/

abbrev Programs (sizes : Sizes) :=
  (p : Program) → Input sizes p → OracleComp HashSpec (Option (Output sizes p))

def machinePrograms (sub : Submission) : Programs sub.sizes :=
  fun p input => (·.output) <$> sub.run p input

def signingOracle {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :
    QueryImpl (SigningSpec sizes) (WriterT (SigningLog sizes) (OracleComp World)) :=
  QueryImpl.withLogging fun msg => liftM (programs .sign (sk, msg))

def interact {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey)
    (adv : Adversary sizes) (pk : PublicKey) :
    OracleComp World (Option (Forgery sizes) × SigningLog sizes) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    signingOracle programs sk) (adv pk)).run

def checkForgery {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (log : SigningLog sizes) (forgery : Forgery sizes) : OracleComp HashSpec Bool := do
  let accepted ← programs .verify (forgery.message, pk, forgery.signature)
  return accepted.isSome && decide (¬ log.Contains forgery.message forgery.signature)

def game {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let some pk ← liftM (programs .keygen sk) | return false
  let (final, log) ← interact programs sk adv pk
  let some forgery := final | return false
  let forged ← liftM (checkForgery programs pk log forgery)
  return decide log.WithinLifetime && forged

def experiment {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (game programs adv)).run.run' ∅

def IdealSecure {sizes : Sizes} (programs : Programs sizes) : Prop :=
  ∀ (adv : Adversary sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs adv] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS

theorem signingOracle_run {sizes : Sizes} (programs : Programs sizes)
    (sk : SecretKey) (msg : Message) :
    (signingOracle programs sk msg).run =
      (do let answer ← liftM (programs .sign (sk, msg))
          pure (answer, [⟨msg, answer⟩])) :=
  QueryImpl.run_withLogging_apply _ _

theorem machine_signingOracle (sub : Submission) (sk : SecretKey) :
    signingOracle (machinePrograms sub) sk = sub.signingOracle sk := by
  unfold signingOracle Submission.signingOracle
  congr 1; funext msg
  simp only [machinePrograms, map_eq_pure_bind, liftM_bind, liftM_pure]

theorem machine_interact (sub : Submission) (sk : SecretKey)
    (adv : Adversary sub.sizes) (pk : PublicKey) :
    interact (machinePrograms sub) sk adv pk = sub.interact sk adv pk := by
  simp only [interact, Submission.interact, machine_signingOracle]

theorem machine_checkForgery (sub : Submission) (pk : PublicKey)
    (log : SigningLog sub.sizes) (forgery : Forgery sub.sizes) :
    checkForgery (machinePrograms sub) pk log forgery = sub.checkForgery pk log forgery := by
  simp only [checkForgery, Submission.checkForgery, machinePrograms, bind_map_left]

theorem machine_game (sub : Submission) (adv : Adversary sub.sizes) :
    game (machinePrograms sub) adv = sub.game adv := by
  simp only [game, Submission.game, machine_interact, machine_checkForgery,
    machinePrograms, liftM_map, bind_map_left]
  congr 1; funext sk; congr 1; funext run
  cases run.output with
  | none => rfl
  | some pk =>
      dsimp only; congr 1; funext result
      rcases result with ⟨final, log⟩
      cases final <;> rfl

theorem machine_experiment (sub : Submission) (adv : Adversary sub.sizes) :
    experiment (machinePrograms sub) adv = sub.securityExperiment adv := by
  simp only [experiment, Submission.securityExperiment, machine_game]

/-! ### 2. Shared Random Oracle and Query Cutoff -/

def shared : QueryImpl World (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + HashSpec.randomOracle

def cut {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (program : OracleComp spec α) : Nat → OracleComp spec (Option α) :=
  OracleComp.construct
    (fun value _ => pure (some value))
    (fun q _ recur budget =>
      if charge q ≤ budget then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun answer =>
          recur answer (budget - charge q)
      else pure none) program

@[simp] theorem cut_pure {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (value : α) (budget : Nat) :
    cut charge (pure value) budget = pure (some value) := rfl

theorem cut_query {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (q : spec.Domain) (next : spec.Range q → OracleComp spec α) (budget : Nat) :
    cut charge ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) budget =
      if charge q ≤ budget then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun answer =>
          cut charge (next answer) (budget - charge q)
      else pure none := rfl

def runWithState {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (program : OracleComp spec α) (state : σ) : ProbComp (α × Nat × σ) :=
  (fun result => (result.1.1, Multiplicative.toAdd result.1.2, result.2)) <$>
    ((simulateQ (impl.withAddCost charge) program).run).run state

@[simp] theorem runWithState_pure {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (value : α) (state : σ) :
    runWithState impl charge (pure value) state = pure (value, 0, state) := by
  simp [runWithState]

theorem runWithState_query {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (q : spec.Domain) (next : spec.Range q → OracleComp spec α) (state : σ) :
    runWithState impl charge
        ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) state =
      ((impl q).run state >>= fun step =>
        (fun result => (result.1, charge q + result.2.1, result.2.2)) <$>
          runWithState impl charge (next step.1) step.2) := by
  simp [runWithState, QueryImpl.withAddCost_apply,
    WriterT.run_bind, AddWriterT.run_addTell,
    WriterT.run_liftM, StateT.run_bind, StateT.run_map,
    bind_assoc, map_bind, Functor.map_map]

theorem runWithState_counted {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    (fun result => (result.1, result.2.1)) <$> runWithState shared hashCost program cache =
      (simulateQ countedOracle program).run.run' cache := by
  simp only [runWithState, countedOracle, shared, StateT.run'_eq, Functor.map_map]
  rfl

/-! ### 3. Finite-Table Lazy-to-Eager Equivalence on `OracleComp World` -/

noncomputable def footprint {α : Type} (program : OracleComp World α) : Finset Query := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  exact OracleComp.construct (fun _ => ∅) (fun q _ tails =>
    let rest := Finset.univ.biUnion tails
    match q with
    | .inl _ => rest
    | .inr r => insert r rest) program

@[simp] theorem footprint_pure {α : Type} (a : α) : footprint (pure a) = ∅ := rfl

theorem mem_footprint_query_inl {α : Type} (coin : unifSpec.Domain)
    (k : World.Range (.inl coin) → OracleComp World α) (r : Query) :
    r ∈ footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= k) ↔
      ∃ x, r ∈ footprint (k x) := by
  classical
  change r ∈ @Finset.biUnion _ _ (Classical.decEq Query) Finset.univ (fun v => footprint (k v)) ↔ _
  simp [Finset.mem_biUnion]

theorem mem_footprint_query_inr {α : Type} (q : Query)
    (k : World.Range (.inr q) → OracleComp World α) (r : Query) :
    r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) ↔
      r = q ∨ ∃ x, r ∈ footprint (k x) := by
  classical
  change r ∈ @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq Query)) q
    (@Finset.biUnion _ _ (Classical.decEq Query) Finset.univ (fun v => footprint (k v))) ↔ _
  simp [Finset.mem_insert, Finset.mem_biUnion]

attribute [local irreducible] footprint

private theorem tail_mem {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
    (x : World.Range q) :
    footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := by
  intro r hr
  cases q with
  | inl coin => exact (mem_footprint_query_inl coin k r).mpr ⟨x, hr⟩
  | inr q => exact (mem_footprint_query_inr q k r).mpr (Or.inr ⟨x, hr⟩)

private theorem head_mem {α : Type} (q : Query) (k : World.Range (.inr q) → OracleComp World α) :
    q ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) :=
  (mem_footprint_query_inr q k q).mpr (Or.inl rfl)

def fixed (hash : Hash) : QueryImpl World ProbComp
  | .inl coin => query (spec := unifSpec) coin
  | .inr q => pure (hash q)

@[simp] theorem probFailure_tableDraw (D : Finset Query) :
    Pr[⊥ | tableDraw D] = 0 := by
  unfold tableDraw; simp

theorem tsum_probOutput_tableDraw (D : Finset Query) :
    ∑' g, Pr[= g | tableDraw D] = 1 := by
  rw [tsum_probOutput_eq_sub, probFailure_tableDraw, tsub_zero]

section FiniteTableProofs

attribute [local irreducible] tableDraw extend

theorem shared_eager {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] =
      𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D c g)) program] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
      apply evalSPMF_ext; intro y
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure,
        probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_tableDraw, one_mul]
  | query_bind q k ih =>
      have htail (x : World.Range q) := (tail_mem q k x).trans all
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
      change 𝒮[(shared q).run c >>= fun u => (simulateQ shared (k u.1)).run' u.2] = _
      cases q with
      | inl coin =>
          change 𝒮[((do let v ← query (spec := unifSpec) coin; pure (v, c)) : ProbComp _) >>= _] = _
          simp only [bind_assoc, pure_bind]
          trans 𝒮[do let v ← query (spec := unifSpec) coin; let g ← tableDraw D; simulateQ (fixed (extend D c g)) (k v)]
          · apply evalSPMF_bind_congr' _; intro v; exact ih v (htail v) c
          · rw [evalSPMF_bind_bind_swap]
            apply evalSPMF_bind_congr' _; intro g
            rw [simulateQ_bind, simulateQ_spec_query]; rfl
      | inr q =>
          have hq : q ∈ D := all (head_mem q k)
          change 𝒮[(HashSpec.randomOracle q).run c >>= _] = _
          rw [randomOracle.run_eq]
          simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind]
          cases hc : c q with
          | some v =>
              simp only [pure_bind]
              have h (g : D → BitVec 256) : extend D c g q = v := by simp [extend, hc]
              simp_rw [h]
              exact ih v (htail v) c
          | none =>
              simp only [bind_assoc, pure_bind]
              let f : (D → BitVec 256) → ProbComp α :=
                fun g => simulateQ (fixed (extend D c g)) (k (extend D c g q))
              trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q, hq⟩ v)]
              · apply evalSPMF_bind_congr' _; intro v
                rw [ih v (htail v) (c.cacheQuery q v)]
                apply evalSPMF_bind_congr' _; intro g
                have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by simp [extend, hc, hq]
                simp only [f, hval, extend_update D c g q hq hc v]
              · unfold tableDraw
                exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

theorem shared_ext {α : Type} (p q : OracleComp World α)
    (heq : ∀ hash, 𝒮[simulateQ (fixed hash) p] = 𝒮[simulateQ (fixed hash) q]) :
    𝒮[(simulateQ shared p).run' ∅] = 𝒮[(simulateQ shared q).run' ∅] := by
  classical
  let D := footprint p ∪ footprint q
  rw [shared_eager p D Finset.subset_union_left, shared_eager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => heq _

theorem shared_event_le {α β : Type} (p : OracleComp World α) (q : OracleComp World β)
    (ep : α → Prop) (eq : β → Prop)
    (hle : ∀ h, Pr[ep | simulateQ (fixed h) p] ≤ Pr[eq | simulateQ (fixed h) q]) :
    Pr[ep | (simulateQ shared p).run' ∅] ≤ Pr[eq | (simulateQ shared q).run' ∅] := by
  classical
  let D := footprint p ∪ footprint q
  rw [← probEvent_evalSPMF, ← probEvent_evalSPMF (p := eq),
    shared_eager p D Finset.subset_union_left,
    shared_eager q D Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  exact ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (hle _)

theorem shared_event_bound {α : Type} (p : OracleComp World α) (ep : α → Prop) (b : ENNReal)
    (hb : ∀ h, Pr[ep | simulateQ (fixed h) p] ≤ b) :
    Pr[ep | (simulateQ shared p).run' ∅] ≤ b := by
  classical
  let D := footprint p
  rw [← probEvent_evalSPMF, shared_eager p D (Finset.Subset.refl _), probEvent_evalSPMF,
    probEvent_bind_eq_tsum]
  calc
    ∑' g, Pr[= g | tableDraw D] * Pr[ep | simulateQ (fixed (extend D ∅ g)) p]
        ≤ ∑' g, Pr[= g | tableDraw D] * b :=
          ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (hb _)
    _ = (∑' g, Pr[= g | tableDraw D]) * b := ENNReal.tsum_mul_right
    _ ≤ 1 * b := mul_le_mul' tsum_probOutput_le_one le_rfl
    _ = b := one_mul b

end FiniteTableProofs

/-! ### 4. Exact Query-Count Instrumentation -/

def count {α : Type} (program : OracleComp World α) : Nat → OracleComp World (α × Nat) :=
  OracleComp.construct (fun value used => pure (value, used)) (fun q _ recur used =>
    (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
      recur answer (used + hashCost q)) program

@[simp] theorem count_pure {α : Type} (value : α) (used : Nat) :
    count (pure value) used = pure (value, used) := rfl

theorem count_query {α : Type} (q : World.Domain) (next : World.Range q → OracleComp World α)
    (used : Nat) :
    count ((liftM (World.query q) : OracleComp World (World.Range q)) >>= next) used =
      (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
        count (next answer) (used + hashCost q) := rfl

theorem project_count {α : Type} (program : OracleComp World α) (cache : QueryCache HashSpec)
    (used : Nat) :
    (simulateQ shared (count program used)).run' cache =
      (fun result : α × Nat × QueryCache HashSpec => (result.1, used + result.2.1)) <$>
        runWithState shared hashCost program cache := by
  induction program using OracleComp.inductionOn generalizing cache used with
  | pure value => simp [count]
  | query_bind q next ih =>
      rw [count_query, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
        map_bind, runWithState_query, map_bind]
      apply bind_congr; intro step
      rw [Functor.map_map]
      change (simulateQ shared (count (next step.1) (used + hashCost q))).run' step.2 = _
      simpa only [Function.comp_apply, Nat.add_assoc] using ih step.1 step.2 (used + hashCost q)

theorem shared_count_eq_counted {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    (simulateQ shared (count program 0)).run' cache =
      (simulateQ countedOracle program).run.run' cache := by
  simpa only [project_count, Nat.zero_add] using runWithState_counted program cache

theorem counted_event_le {α β : Type} (p : OracleComp World α) (q : OracleComp World β)
    (ep : α × Nat → Prop) (eq : β × Nat → Prop)
    (hle : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤
      Pr[eq | simulateQ (fixed h) (count q 0)]) :
    Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤
      Pr[eq | (simulateQ countedOracle q).run.run' ∅] := by
  rw [← shared_count_eq_counted p ∅, ← shared_count_eq_counted q ∅]
  exact shared_event_le (count p 0) (count q 0) ep eq hle

theorem counted_event_bound {α : Type} (p : OracleComp World α)
    (ep : α × Nat → Prop) (b : ENNReal)
    (hb : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤ b) :
    Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤ b := by
  rw [← shared_count_eq_counted p ∅]
  exact shared_event_bound (count p 0) ep b hb

/-! ### 5. Fixed-Oracle Evaluation, Raw Call Count (`calls`), and Cost Domination -/

abbrev runFixed {α : Type} (h : Hash) (p : OracleComp World α) (u : Nat) : ProbComp (α × Nat) :=
  simulateQ (fixed h) (count p u)

@[simp] theorem runFixed_pure {α : Type} (h : Hash) (a : α) (u : Nat) :
    runFixed h (pure a) u = pure (a, u) := rfl

theorem runFixed_query {α : Type} (h : Hash) (q : World.Domain)
    (k : World.Range q → OracleComp World α) (u : Nat) :
    runFixed h ((liftM (World.query q) : OracleComp World _) >>= k) u =
      fixed h q >>= fun v => runFixed h (k v) (u + hashCost q) := by
  change simulateQ (fixed h) ((liftM (World.query q) : OracleComp World _) >>= _) = _
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

theorem runFixed_bind {α β : Type} (h : Hash) (p : OracleComp World α)
    (k : α → OracleComp World β) (u : Nat) :
    runFixed h (p >>= k) u = runFixed h p u >>= fun r => runFixed h (k r.1) r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [runFixed_pure]
  | query_bind q f ih =>
      rw [bind_assoc, runFixed_query, runFixed_query, bind_assoc]
      exact bind_congr fun v => ih v _

def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

@[simp] theorem calls_pure {α : Type} (h : Hash) (a : α) : calls h (pure a) = 0 := rfl
@[simp] theorem calls_query (h : Hash) (q : Query) : calls h (HashSpec.query q) = 1 := rfl
@[simp] theorem calls_hQuery (h : Hash) (q : Query) : calls h (hQuery q) = 1 := rfl

theorem calls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    calls h (p >>= k) = calls h p + calls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [calls]
  | query_bind q f ih =>
      rw [bind_assoc, evalWithAnswerFn_bind]
      change 1 + calls h (f (h q) >>= k) =
        (1 + calls h (f (h q))) + calls h (k (evalWithAnswerFn h (f (h q))))
      rw [ih, Nat.add_assoc]

@[simp] theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    calls h (f <$> p) = calls h p := by
  rw [map_eq_pure_bind, calls_bind]; simp [calls_pure]

theorem runFixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) (u : Nat) :
    runFixed h (liftM p : OracleComp World α) u = pure (evalWithAnswerFn h p, u + calls h p) := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [calls, runFixed_pure]
  | query_bind q k ih =>
      rw [liftM_bind, evalWithAnswerFn_bind]
      change runFixed h ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) u =
        pure (_, u + (1 + calls h (k (h q))))
      rw [runFixed_query]
      change (pure (h q) >>= _) = _
      rw [pure_bind, ih]
      simp [hashCost, Nat.add_assoc]; rfl

theorem runFixed_mono_cost {α : Type} (h : Hash) (p : OracleComp World α)
    (u : Nat) {r : α × Nat} (hr : r ∈ support (runFixed h p u)) : u ≤ r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a =>
    simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact le_rfl
  | query_bind q k ih =>
    rw [runFixed_query, mem_support_bind_iff] at hr
    rcases hr with ⟨v, _, hv⟩
    exact le_trans (Nat.le_add_right u (hashCost q)) (ih v (u + hashCost q) hv)

def Dominates {α : Type} (h : Hash) (machine ideal : OracleComp World α) : Prop :=
  ∀ (u v : Nat), v ≤ u → ∀ (km ki : α × Nat → ProbComp Bool),
    (∀ (x : α) (i j : Nat), j ≤ i → Pr[= true | km (x, i)] ≤ Pr[= true | ki (x, j)]) →
    Pr[= true | runFixed h machine u >>= km] ≤ Pr[= true | runFixed h ideal v >>= ki]

theorem pure_dom {α : Type} (h : Hash) (x : α) : Dominates h (pure x) (pure x) := by
  intro u v huv km ki hcont
  simpa only [runFixed_pure, pure_bind] using hcont x u v huv

theorem bind_dom {α β : Type} (h : Hash) {p q : OracleComp World α}
    {f g : α → OracleComp World β}
    (head : Dominates h p q) (tail : ∀ x, Dominates h (f x) (g x)) :
    Dominates h (p >>= f) (q >>= g) := by
  intro u v huv km ki hcont
  simp only [runFixed_bind, bind_assoc]
  apply head u v huv
  intro x i j hji; exact tail x i j hji km ki hcont

theorem refl_dom {α : Type} (h : Hash) (p : OracleComp World α) : Dominates h p p := by
  induction p using OracleComp.inductionOn with
  | pure x => exact pure_dom h x
  | query_bind q k ih =>
      intro u v huv km ki hcont
      simp only [runFixed_query, bind_assoc, probOutput_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum; intro a
      apply mul_le_mul' le_rfl
      simpa only [probOutput_bind_eq_tsum] using
        ih a (u + hashCost q) (v + hashCost q) (Nat.add_le_add_right huv _) km ki hcont

theorem map_dom {α β : Type} (h : Hash) (f : α → β) {p q : OracleComp World α}
    (hle : Dominates h p q) : Dominates h (f <$> p) (f <$> q) := by
  simp only [map_eq_pure_bind]
  exact bind_dom h hle (fun x => pure_dom h (f x))

theorem raw_dom {α : Type} (h : Hash) (p q : OracleComp HashSpec α)
    (hout : evalWithAnswerFn h p = evalWithAnswerFn h q)
    (hcost : calls h q ≤ calls h p) :
    Dominates h (liftM p) (liftM q) := by
  intro u v huv km ki hcont
  simp only [runFixed_liftM, pure_bind, hout]
  exact hcont _ _ _ (Nat.add_le_add huv hcost)

theorem budget_dom {α : Type} (h : Hash) (p q : OracleComp World α)
    (hle : Dominates h p q) (win : α → Prop) (Q : Nat) :
    Pr[fun r => win r.1 ∧ r.2 ≤ Q | runFixed h p 0] ≤
      Pr[fun r => win r.1 ∧ r.2 ≤ Q | runFixed h q 0] := by
  classical
  let done : α × Nat → ProbComp Bool := fun r => pure (decide (win r.1 ∧ r.2 ≤ Q))
  have hcont (x : α) (i j : Nat) (hji : j ≤ i) :
      Pr[= true | done (x, i)] ≤ Pr[= true | done (x, j)] := by
    by_cases hx : win x ∧ i ≤ Q
    · have hx' : win x ∧ j ≤ Q := ⟨hx.1, hji.trans hx.2⟩
      simp [done, hx, hx']
    · simp [done, hx]
  have hr := hle 0 0 le_rfl done done hcont
  have hproj (r : ProbComp (α × Nat)) :
      Pr[= true | r >>= done] = Pr[fun z => win z.1 ∧ z.2 ≤ Q | r] := by
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro x
    by_cases hx : win x.1 ∧ x.2 ≤ Q <;> simp [done, hx]
  simpa only [hproj] using hr

def Entries {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes) : Prop :=
  ∀ p (input : Input sizes p), Dominates h (liftM (machine p input)) (liftM (ideal p input))

private abbrev gameHandlers {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    signingOracle programs sk

theorem handler_dom {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (sk : SecretKey) (q : (World + SigningSpec sizes).Domain) :
    Dominates h ((gameHandlers machine sk q).run) ((gameHandlers ideal sk q).run) := by
  cases q with
  | inl q => exact refl_dom h _
  | inr msg =>
      change Dominates h ((signingOracle machine sk msg).run) ((signingOracle ideal sk msg).run)
      rw [signingOracle_run, signingOracle_run]
      exact bind_dom h (entry .sign (sk, msg)) (fun _ => pure_dom h _)

theorem interaction_dom {sizes : Sizes} {α : Type} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (sk : SecretKey)
    (a : OracleComp (World + SigningSpec sizes) α) :
    Dominates h ((simulateQ (gameHandlers machine sk) a).run)
      ((simulateQ (gameHandlers ideal sk) a).run) := by
  induction a using OracleComp.inductionOn with
  | pure x => simp only [simulateQ_pure]; exact pure_dom h _
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
      exact bind_dom h (handler_dom h machine ideal entry sk q) (fun v => map_dom h _ (ih v.1))

theorem verify_dom {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (pk : PublicKey) (log : SigningLog sizes)
    (forgery : Forgery sizes) :
    Dominates h (liftM (checkForgery machine pk log forgery))
      (liftM (checkForgery ideal pk log forgery)) := by
  simp only [checkForgery, liftM_bind, liftM_pure]
  exact bind_dom h (entry .verify (forgery.message, pk, forgery.signature))
    (fun _ => pure_dom h _)

theorem game_dom {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (adv : Adversary sizes) :
    Dominates h (game machine adv) (game ideal adv) := by
  unfold game
  apply bind_dom h (refl_dom h _)
  intro sk
  apply bind_dom h (entry .keygen sk)
  rintro (_ | pk)
  · exact pure_dom h false
  · apply bind_dom h (interaction_dom h machine ideal entry sk (adv pk))
    rintro ⟨(_ | forgery), log⟩
    · exact pure_dom h false
    · exact bind_dom h (verify_dom h machine ideal entry pk log forgery) (fun _ => pure_dom h _)

/-- Machine hash-call lower bound contract for `M167_2832`. -/
def CallsDom (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input M167Sizes p),
    calls h (idealProgram p input) ≤ calls h ((m167Sub layout image).run p input)

theorem security_of_ideal {sub : Submission} {ideal : Programs sub.sizes}
    (hsec : IdealSecure ideal)
    (hout : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input)) :
    sub.Security := by
  intro adv Q hQ
  refine (counted_event_le (sub.game adv) (game ideal adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun r => r.1 = true ∧ r.2 ≤ Q) ?_).trans (hsec adv Q hQ)
  intro h
  rw [← machine_game sub adv]
  apply budget_dom h (game (machinePrograms sub) adv) (game ideal adv) _ (fun r => r = true) Q
  apply game_dom h (machinePrograms sub) ideal
  intro p input
  apply raw_dom h (machinePrograms sub p input) (ideal p input)
  · rw [machinePrograms, evalWithAnswerFn_map]; exact hout h p input
  · rw [machinePrograms, calls_map]; exact hcalls h p input

theorem submission_security_of_ideal (layout : Layout) (image : Program → Riscv.Image)
    (hsec : IdealSecure (sizes := M167Sizes) idealProgram)
    (hout : OutputRefines layout image)
    (hcalls : CallsDom layout image) :
    (m167Sub layout image).Security :=
  security_of_ideal (sub := m167Sub layout image) (ideal := idealProgram) hsec hout hcalls

/-! ### 6. Keygen Call Lower Bound (`≥ Q_MIN_M167 = 65,440`) & `security_below_keygen` -/

theorem compBlocks_le_mul_calls (h : Hash) (B : Nat) {α : Type} (oa : OracleComp HashSpec α)
    (hB : OnlyQueries (fun q => q.blocks ≤ B) oa) :
    compBlocks h oa ≤ B * calls h oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [compBlocks, calls]
  | query_bind q k ih =>
    have h1 : q.blocks ≤ B := hB.1
    have h2 : compBlocks h (k (h q)) ≤ B * calls h (k (h q)) := ih (h q) (hB.2 (h q))
    change q.blocks + compBlocks h (k (h q)) ≤ B * (1 + calls h (k (h q)))
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add h1 h2

private theorem onlyQueries_blocks_le_6_htChainM (layer tree lf ch : Nat) :
    ∀ steps start nd, OnlyQueries (fun q => q.blocks ≤ 6) (htChainM layer tree lf ch start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _; simp [htChainM]
  | succ steps ih =>
    intro start nd; unfold htChainM
    exact onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wireF]; omega) fun _ => ih _ _

private theorem onlyQueries_blocks_le_6_htLeafOneChainM (layer tree lf ch : Nat) (dOpt : Option WotsDigits) (sd : Node) :
    OnlyQueries (fun q => q.blocks ≤ 6) (htLeafOneChainM layer tree lf ch dOpt sd) := by
  unfold htLeafOneChainM
  dsimp only
  cases dOpt with
  | none => exact onlyQueries_bind (onlyQueries_blocks_le_6_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | some _ =>
    exact onlyQueries_bind (onlyQueries_blocks_le_6_htChainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_blocks_le_6_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

private theorem onlyQueries_blocks_le_6_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digsOpt : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries (fun q => q.blocks ≤ 6) (htLeafPairsM skSeed layer tree lf nPairs digsOpt rem endsAcc midsAcc) := by
  intro rem; induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc; unfold htLeafPairsM
    apply onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wirePrfHt]; omega)
    intro _
    dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_blocks_le_6_htLeafOneChainM _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_blocks_le_6_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
    · exact onlyQueries_bind (onlyQueries_blocks_le_6_htLeafOneChainM _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _
    · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
        onlyQueries_bind (onlyQueries_blocks_le_6_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
    · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _

private theorem onlyQueries_blocks_le_6_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat)
    (digsOpt : Option WotsDigits) :
    OnlyQueries (fun q => q.blocks ≤ 6) (htLeafM skSeed layer tree lf digsOpt) := by
  unfold htLeafM
  exact onlyQueries_bind (onlyQueries_blocks_le_6_htLeafPairsM _ _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wireWotsLeaf]) fun _ => onlyQueries_pure _ _

private theorem onlyQueries_blocks_le_6_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries (fun q => q.blocks ≤ 6) (htPadLeafM skSeed layer tree lf) := by
  unfold htPadLeafM
  exact onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wirePrfHt]; omega) fun _ =>
    by rw [onlyQueries_hQuery, blocks_wireWotsLeaf]

private theorem onlyQueries_blocks_le_6_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries (fun q => q.blocks ≤ 6) (buildL3LeavesM skSeed rem acc) := by
  intro rem; induction rem with
  | zero => intro _; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc; unfold buildL3LeavesM; dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_blocks_le_6_htLeafM _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
    · exact onlyQueries_bind (onlyQueries_blocks_le_6_htPadLeafM _ _ _ _) fun _ => ih _

private theorem onlyQueries_blocks_le_6_htMerklePairL3M (ht : Nat) :
    ∀ idx cur acc, OnlyQueries (fun q => q.blocks ≤ 6) (htMerklePairL3M ht idx cur acc) := by
  intro idx cur; induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [htMerklePairL3M]
  | singleton _ => intro _; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro acc; unfold htMerklePairL3M
    exact onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wireH]; omega) fun _ => ih _ _

private theorem onlyQueries_blocks_le_6_buildL3LevelsM :
    ∀ rem ht cur acc, OnlyQueries (fun q => q.blocks ≤ 6) (buildL3LevelsM rem ht cur acc) := by
  intro rem; induction rem with
  | zero => intro _ _ _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro ht cur acc; unfold buildL3LevelsM
    exact onlyQueries_bind (onlyQueries_blocks_le_6_htMerklePairL3M _ _ _ _) fun _ => ih _ _ _

private theorem onlyQueries_topNonzero (d a b : Node) (target n t : Nat) :
    OnlyQueries (fun q => q.blocks ≤ 6) (searchL3NonzeroM d a b target n t) := by
  induction n generalizing t with
  | zero => exact onlyQueries_pure _ _
  | succ n ih =>
    rw [searchL3NonzeroM_succ_eq]
    apply onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (by rw [blocks_wireH]; decide))
    intro x
    apply onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (by rw [blocks_wireH]; decide))
    intro y
    split_ifs
    · exact onlyQueries_pure _ _
    · exact ih _

theorem onlyQueries_blocks_le_6_buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    OnlyQueries (fun q => q.blocks ≤ 6) (buildL3HeapM skSeed computeRoot) := by
  unfold buildL3HeapM
  apply onlyQueries_bind (onlyQueries_blocks_le_6_buildL3LeavesM _ _ _)
  intro _
  apply onlyQueries_bind (onlyQueries_blocks_le_6_buildL3LevelsM _ _ _ _)
  intro levels
  apply onlyQueries_bind
  · rw [searchL3SpineM_eq]
    split_ifs
    · exact onlyQueries_pure _ _
    · exact onlyQueries_topNonzero _ _ _ _ _ _
  · intro out
    cases out with
    | exhausted => exact onlyQueries_pure _ _
    | found w =>
      apply onlyQueries_bind
      · cases computeRoot with
        | false => exact onlyQueries_pure _ _
        | true => exact (onlyQueries_hQuery _ _).mpr (by rw [blocks_wireH]; decide)
      · intro _; exact onlyQueries_pure _ _

/-- Both joins count even if the upper input was used before. -/
theorem calls_searchL3NonzeroM_step (h : Hash) (d a b : Node) (target n t : Nat) :
    let p := merkleNodeOf (h (wireH 3 0 3 6 a (d ^^^ BitVec.ofNat 129 t)))
    let y := merkleNodeOf (h (wireH 3 0 1 7 b p))
    calls h (searchL3NonzeroM d a b target (n + 1) t) =
      2 + (if y.toNat % 256 = target then 0 else calls h (searchL3NonzeroM d a b target n (t + 1))) := by
  rw [searchL3NonzeroM_succ_eq]
  simp only [calls_bind, calls_hQuery, evalWithAnswerFn_hQuery]
  split_ifs <;> (try simp only [calls_pure]) <;> omega

/-- The ordinary 392,638 blocks alone give the accepted 65,440 raw-call floor,
including if the search exhausts and the final root query is never made. -/
theorem calls_buildL3HeapM_ge (h : Hash) (seed : BitVec 128) (root : Bool) :
    Q_MIN_M167 ≤ calls h (buildL3HeapM seed root) := by
  have floor : 392638 ≤ compBlocks h (buildL3HeapM seed root) :=
    compBlocks_buildL3HeapM_floor h seed root
  have upper := compBlocks_le_mul_calls h 6 _ (onlyQueries_blocks_le_6_buildL3HeapM seed root)
  unfold Q_MIN_M167
  omega

theorem calls_keygenIdeal_ge (h : Hash) (sk : SecretKey) :
    Q_MIN_M167 ≤ calls h (keygenIdeal sk) := by
  rw [keygenIdeal_eq, calls_bind]
  exact (calls_buildL3HeapM_ge h _ true).trans (Nat.le_add_right _ _)

theorem calls_buildL3HeapM_false_pos (h : Hash) (skSeed : BitVec 128) :
    1 ≤ calls h (buildL3HeapM skSeed false) :=
  (by decide : 1 ≤ Q_MIN_M167).trans (calls_buildL3HeapM_ge h skSeed false)

theorem calls_signIdeal_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (signIdeal sk msg) := by
  unfold signIdeal signIdealWithFuel
  rw [calls_map, withSigningHeap_eq, calls_bind]
  exact (calls_buildL3HeapM_false_pos h _).trans (Nat.le_add_right _ _)

theorem calls_signIdealPlain_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (signIdealPlain sk msg) := by
  unfold signIdealPlain signIdealPlainWithFuel
  rw [calls_map, withSigningHeap_eq, calls_bind]
  exact (calls_buildL3HeapM_false_pos h _).trans (Nat.le_add_right _ _)

/-- Generic keygen call-floor theorem: if every keygen call costs `≥ K` raw hash calls,
    no adversary wins within budget `Q < K`. -/
theorem security_below_keygen_of {sizes : Sizes} (programs : Programs sizes) (K : Nat)
    (hkg : ∀ h sk, K ≤ calls h (programs .keygen sk))
    (adv : Adversary sizes) (Q : Nat) (hQ : Q < K) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs adv] = 0 := by
  apply le_antisymm _ zero_le
  refine counted_event_bound (game programs adv) (fun r => r.1 = true ∧ r.2 ≤ Q) 0 fun h => ?_
  apply le_of_eq
  rw [probEvent_eq_zero_iff]
  intro r hr hwin
  change r ∈ support (runFixed h (game programs adv) 0) at hr
  unfold game at hr
  rw [runFixed_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨sk, u0⟩, _, hr1⟩ := hr
  rw [runFixed_bind, runFixed_liftM, pure_bind] at hr1
  have h1 : K ≤ calls h (programs .keygen sk) := hkg h sk
  have hmono := runFixed_mono_cost h _ (u0 + calls h (programs .keygen sk)) hr1
  omega

/-- Any budget `Q < Q_MIN_M167 = 65,440` cannot even finish `keygenIdeal`, so winning probability is `0`. -/
theorem security_below_keygen (adv : Adversary M167Sizes) (Q : Nat) (hQ : Q < Q_MIN_M167) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  security_below_keygen_of idealProgram Q_MIN_M167
    (fun h sk => calls_keygenIdeal_ge h sk)
    adv Q hQ

/-! ### 7. Budget Trimming (`gameTrimmed`, `real_le_trimmed`) -/

abbrev SignProg : Type := SecretKey × Message → OracleComp HashSpec (Option CompactSig)

abbrev signPlain : SignProg := fun p => signIdealPlain p.1 p.2

def progWith (sgn : SignProg) : Programs M167Sizes
  | .keygen, sk => keygenIdeal sk
  | .sign, input => sgn input
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig

theorem progWith_signIdeal : progWith (fun p => signIdeal p.1 p.2) = idealProgram := by
  funext p input; cases p <;> rfl

def interactTrimmed {α : Type} (programs : Programs M167Sizes) (sk : SecretKey) :
    OracleComp (World + SigningSpec M167Sizes) α → Nat → Nat → SigningLog M167Sizes →
    OracleComp World (Option (α × SigningLog M167Sizes × Nat)) :=
  OracleComp.construct
    (fun a rem _ log => pure (some (a, log, rem)))
    (fun q _ recur rem srem log =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            recur x rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            recur ans (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            recur ans (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]))

def verifyTrimmed (programs : Programs M167Sizes) (pk : PublicKey) (log : SigningLog M167Sizes)
    (forgery : Forgery M167Sizes) (rem : Nat) : OracleComp HashSpec Bool := do
  let res ← cut (fun _ => 1) (programs .verify (forgery.message, pk, forgery.signature)) rem
  match res with
  | some (some ()) => return decide (¬ log.Contains forgery.message forgery.signature)
  | _ => return false

def gameTrimmedWithSk (programs : Programs M167Sizes) (Q : Nat) (adv : Adversary M167Sizes)
    (sk : SecretKey) : OracleComp World Bool := do
  let some pk ← liftM (programs .keygen sk) | return false
  let res ← interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) []
  match res with
  | none => return false
  | some (none, _, _) => return false
  | some (some forgery, log, remAfter) =>
      liftM (verifyTrimmed programs pk log forgery remAfter)

def gameTrimmed (programs : Programs M167Sizes) (Q : Nat) (adv : Adversary M167Sizes) :
    OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  gameTrimmedWithSk programs Q adv sk

theorem eval_cut_hash_of_le {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ rem, calls h p ≤ rem →
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = some (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem _; rfl
  | query_bind q k ih =>
    intro rem hle
    rw [cut_query]
    have hcalls : calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + calls h (k (h q)) := rfl
    rw [hcalls] at hle
    rw [if_pos (by omega : 1 ≤ rem)]
    change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) =
      some (evalWithAnswerFn h (k (h q)))
    exact ih (h q) (rem - 1) (by omega)

theorem simulateQ_fixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    change simulateQ (fixed h) ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change pure (h q) >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
    rw [pure_bind, ih]; rfl

private theorem interactTrimmed_pure {α : Type} (programs : Programs M167Sizes) (sk : SecretKey)
    (a : α) (rem srem : Nat) (log : SigningLog M167Sizes) :
    interactTrimmed programs sk (pure a) rem srem log = pure (some (a, log, rem)) := rfl

private theorem interactTrimmed_query {α : Type} (programs : Programs M167Sizes) (sk : SecretKey)
    (q : (World + SigningSpec M167Sizes).Domain)
    (k : (World + SigningSpec M167Sizes).Range q → OracleComp (World + SigningSpec M167Sizes) α)
    (rem srem : Nat) (log : SigningLog M167Sizes) :
    interactTrimmed programs sk
        ((liftM ((World + SigningSpec M167Sizes).query q) :
            OracleComp (World + SigningSpec M167Sizes) ((World + SigningSpec M167Sizes).Range q)) >>= k)
        rem srem log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed programs sk (k x) rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]) := by
  cases q with
  | inl wq => cases wq <;> rfl
  | inr msg => rfl

private theorem runFixed_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp World α) (u : Nat) :
    runFixed h (f <$> p) u = (fun r => (f r.1, r.2)) <$> runFixed h p u := by
  rw [map_eq_pure_bind, runFixed_bind, map_eq_pure_bind]
  exact bind_congr fun r => by simp only [runFixed_pure]

private theorem fixed_interact_le_trimmed {α : Type} (programs : Programs M167Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (sk : SecretKey) (Q : Nat)
    (a : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ (u rem srem : Nat) (log0 : SigningLog M167Sizes)
      (km : (α × SigningLog M167Sizes) × Nat → ProbComp Bool)
      (kt : Option (α × SigningLog M167Sizes × Nat) → ProbComp Bool),
      Q ≤ u + rem →
      log0.length ≤ u →
      min Q LIFETIME ≤ log0.length + srem →
      (∀ (x : α) (logSuf : SigningLog M167Sizes) (uf : Nat),
        uf ≤ Q → (log0 ++ logSuf).length ≤ LIFETIME →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0 ∨
        (∀ remf, Q ≤ uf + remf →
          Pr[= true | km ((x, log0 ++ logSuf), uf)] ≤ Pr[= true | kt (some (x, log0 ++ logSuf, remf))])) →
      (∀ (x : α) (logSuf : SigningLog M167Sizes) (uf : Nat),
        (Q < uf ∨ LIFETIME < (log0 ++ logSuf).length) →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0) →
      Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
          (WriterT (SigningLog M167Sizes) (OracleComp World)) +
          signingOracle programs sk) a).run) u >>= fun r =>
          km ((r.1.1, log0 ++ r.1.2), r.2)] ≤
      Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk a rem srem log0) >>= kt] := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    intro u rem srem log0 km kt hQ _ _ hcont hzero
    rw [interactTrimmed_pure]
    simp only [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
    have hempty : (∅ : SigningLog M167Sizes) = [] := rfl
    rw [hempty, List.append_nil]
    by_cases hcond : u ≤ Q ∧ log0.length ≤ LIFETIME
    · rcases hcont x [] u hcond.1 (by simpa using hcond.2) with h0 | hle
      · rw [List.append_nil] at h0; rw [h0]; exact zero_le
      · simpa only [List.append_nil] using hle rem hQ
    · have hbad : Q < u ∨ LIFETIME < (log0 ++ []).length := by simp; omega
      have h0 := hzero x [] u hbad
      rw [List.append_nil] at h0; rw [h0]; exact zero_le
  | query_bind q k ih =>
    intro u rem srem log0 km kt hQ hlogU hsrem hcont hzero
    rw [interactTrimmed_query]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    cases q with
    | inl wq =>
      have hof : ((QueryImpl.ofLift World (WriterT (SigningLog M167Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inl wq)).run =
          ((liftM (World.query wq) : OracleComp World _) >>= fun x => pure (x, ([] : SigningLog M167Sizes))) := by
        change (liftM (liftM (World.query wq) : OracleComp World _) :
            WriterT (SigningLog M167Sizes) (OracleComp World) _).run = _
        rw [WriterT.run_liftM, map_eq_pure_bind]; rfl
      rw [hof, bind_assoc]
      simp only [pure_bind]
      have hnil : ∀ (s : α × SigningLog M167Sizes),
          (([] : SigningLog M167Sizes) ++ s.2) = s.2 := fun _ => List.nil_append _
      simp only [hnil]
      cases wq with
      | inl coin =>
        dsimp only
        rw [runFixed_query, simulateQ_bind, simulateQ_spec_query, bind_assoc, bind_assoc]
        simp only [fixed, hashCost, Nat.add_zero]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro x
        apply mul_le_mul' le_rfl
        have hmap : (fun p : α × SigningLog M167Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        exact ih x u rem srem log0 km kt hQ hlogU hsrem hcont hzero
      | inr hq =>
        dsimp only
        rw [runFixed_query, bind_assoc]
        simp only [fixed, hashCost, pure_bind]
        have hmap : (fun p : α × SigningLog M167Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        by_cases hrem0 : rem = 0
        · rw [if_pos hrem0]
          have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog M167Sizes) (OracleComp World)) +
              signingOracle programs sk) (k (h hq))).run) (u + 1) >>= fun r =>
              km ((r.1.1, log0 ++ r.1.2), r.2)] = 0 := by
            rw [probOutput_bind_eq_tsum]
            refine ENNReal.tsum_eq_zero.mpr fun r => ?_
            by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
                (WriterT (SigningLog M167Sizes) (OracleComp World)) +
                signingOracle programs sk) (k (h hq))).run) (u + 1))
            · have hge := runFixed_mono_cost h _ (u + 1) hr
              rw [hzero r.1.1 r.1.2 r.2 (Or.inl (by omega)), mul_zero]
            · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
          rw [hlhs]; exact zero_le
        · rw [if_neg hrem0, simulateQ_bind, simulateQ_spec_query]
          change _ ≤ Pr[= true | (pure (h hq) >>= fun ans =>
            simulateQ (fixed h) (interactTrimmed programs sk (k ans) (rem - 1) srem log0)) >>= kt]
          rw [pure_bind]
          exact ih (h hq) (u + 1) (rem - 1) srem log0 km kt (by omega) (by omega) hsrem hcont hzero
    | inr msg =>
      dsimp only
      have hsg : ((QueryImpl.ofLift World (WriterT (SigningLog M167Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inr msg)).run =
          (liftM (programs .sign (sk, msg)) >>= fun ans => pure (ans, [⟨msg, ans⟩])) :=
        signingOracle_run programs sk msg
      rw [hsg, bind_assoc]; simp only [pure_bind]
      rw [runFixed_bind, runFixed_liftM, bind_assoc, pure_bind, runFixed_map, bind_map_left]
      set ans := evalWithAnswerFn h (programs .sign (sk, msg))
      set cs := calls h (programs .sign (sk, msg))
      have hcs : 1 ≤ cs := hsignPos h sk msg
      by_cases hstop : rem = 0 ∨ srem = 0
      · rw [if_pos hstop]
        have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog M167Sizes) (OracleComp World)) +
            signingOracle programs sk) (k ans)).run) (u + cs) >>= fun r =>
            km ((r.1.1, log0 ++ ([⟨msg, ans⟩] ++ r.1.2)), r.2)] = 0 := by
          rw [probOutput_bind_eq_tsum]
          refine ENNReal.tsum_eq_zero.mpr fun r => ?_
          by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog M167Sizes) (OracleComp World)) +
              signingOracle programs sk) (k ans)).run) (u + cs))
          · have hge := runFixed_mono_cost h _ (u + cs) hr
            have hbad : Q < r.2 ∨ LIFETIME < (log0 ++ (([⟨msg, ans⟩] : SigningLog M167Sizes) ++ r.1.2)).length := by
              rcases hstop with rfl | rfl
              · left; omega
              · simp only [List.length_append, List.length_cons, List.length_nil]
                by_cases hQL : Q ≤ LIFETIME
                · left; have : Q ≤ log0.length := by omega
                  omega
                · right; have : LIFETIME ≤ log0.length := by omega
                  omega
            rw [hzero r.1.1 (([⟨msg, ans⟩] : SigningLog M167Sizes) ++ r.1.2) r.2 hbad, mul_zero]
          · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
        simpa only [Function.comp_apply] using hlhs.trans_le zero_le
      · rw [if_neg hstop, simulateQ_bind, simulateQ_fixed_liftM, bind_assoc, pure_bind]
        have hremPos : 1 ≤ rem := by omega
        have hsremPos : 1 ≤ srem := by omega
        have hih := ih ans (u + cs) (rem - 1) (srem - 1) (log0 ++ [⟨msg, ans⟩]) km kt
          (by omega) (by simp; omega) (by simp; omega)
          (fun x logSuf uf huf hlen => by
            simpa only [List.append_assoc] using hcont x ([⟨msg, ans⟩] ++ logSuf) uf huf (by simpa only [List.append_assoc] using hlen))
          (fun x logSuf uf hbad => by
            simpa only [List.append_assoc] using hzero x ([⟨msg, ans⟩] ++ logSuf) uf (by simpa only [List.append_assoc] using hbad))
        simpa only [Function.comp_apply, List.append_assoc] using hih

private theorem fixed_real_le_trimmed (programs : Programs M167Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game programs adv) 0] ≤
      Pr[= true | simulateQ (fixed h) (gameTrimmed programs Q adv)] := by
  have hproj (m : ProbComp (Bool × Nat)) :
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] =
        Pr[= true | m >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] := by
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro ⟨b, u⟩
    by_cases hb : b = true ∧ u ≤ Q <;> simp [hb]
  rw [hproj]
  unfold game gameTrimmed gameTrimmedWithSk
  simp only [runFixed_bind, simulateQ_bind, bind_assoc]
  have hsk1 : runFixed h (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) 0 =
      ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure (sk, 0) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        runFixed h (liftM p : OracleComp World SecretKey) 0 = p >>= fun sk => pure (sk, 0) := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp [runFixed_pure]
      | query_bind q k ih =>
        rw [liftM_bind]
        change runFixed h ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) 0 = _
        rw [runFixed_query, bind_assoc]
        change (query (spec := unifSpec) q >>= fun v => runFixed h (liftM (k v)) 0) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  have hsk2 : simulateQ (fixed h) (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) =
      ($ᵗ SecretKey : ProbComp SecretKey) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        simulateQ (fixed h) (liftM p : OracleComp World SecretKey) = p := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp
      | query_bind q k ih =>
        rw [liftM_bind]
        change simulateQ (fixed h) ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) = _
        rw [simulateQ_bind, simulateQ_spec_query]
        change query (spec := unifSpec) q >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  rw [hsk1, hsk2, bind_assoc, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro sk
  apply mul_le_mul' le_rfl
  simp only [pure_bind, runFixed_liftM, simulateQ_fixed_liftM, Nat.zero_add]
  generalize (evalWithAnswerFn h (programs .keygen sk) : Option PublicKey) = kgOpt
  cases kgOpt with
  | none => simp [runFixed_pure]
  | some pk =>
    dsimp only
    rw [runFixed_bind, simulateQ_bind, bind_assoc]
    set u0 := calls h (programs .keygen sk)
    let km : (Option (Forgery M167Sizes) × SigningLog M167Sizes) × Nat → ProbComp Bool :=
      fun r =>
        match r.1.1 with
        | none => pure false
        | some forgery =>
            let chk := evalWithAnswerFn h (checkForgery programs pk r.1.2 forgery)
            let cv := calls h (checkForgery programs pk r.1.2 forgery)
            pure ((decide r.1.2.WithinLifetime && chk) && decide (r.2 + cv ≤ Q))
    let kt : Option (Option (Forgery M167Sizes) × SigningLog M167Sizes × Nat) → ProbComp Bool :=
      fun res =>
        match res with
        | none => pure false
        | some (none, _, _) => pure false
        | some (some forgery, log, remAfter) =>
            pure (evalWithAnswerFn h (verifyTrimmed programs pk log forgery remAfter))
    have hmid :
        Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog M167Sizes) (OracleComp World)) +
            signingOracle programs sk) (adv pk)).run) u0 >>= fun r =>
            km ((r.1.1, [] ++ r.1.2), r.2)] ≤
        Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) []) >>= kt] := by
      apply fixed_interact_le_trimmed programs hsignPos h sk Q (adv pk) u0 Q (min Q LIFETIME) [] km kt
        (by omega) (by simp) (by simp)
      · intro fin logSuf uf huf hlen
        cases fin with
        | none => left; simp [km]
        | some forgery =>
          right; intro remf hQrem
          simp only [km, kt, List.nil_append, probOutput_pure]
          have hcv : calls h (checkForgery programs pk logSuf forgery) =
              calls h (programs .verify (forgery.message, pk, forgery.signature)) := by
            simp [checkForgery]
          have hchk : evalWithAnswerFn h (checkForgery programs pk logSuf forgery) =
              ((evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature))).isSome &&
                decide (¬ logSuf.Contains forgery.message forgery.signature)) := by
            simp [checkForgery]
          rw [hcv, hchk]
          by_cases hbud : uf + calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ Q
          · have hleRem : calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ remf := by omega
            have hcut := eval_cut_hash_of_le h (programs .verify (forgery.message, pk, forgery.signature)) remf hleRem
            unfold verifyTrimmed
            rw [evalWithAnswerFn_bind, hcut]
            cases evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature)) with
            | none => simp
            | some u =>
              cases u
              by_cases hmem : logSuf.Contains forgery.message forgery.signature
              · simp [hbud, hmem]
              · simp [hbud, hmem]; split_ifs <;> simp
          · simp [hbud]
      · intro fin logSuf uf hbad
        cases fin with
        | none => simp [km]
        | some forgery =>
          simp only [km, List.nil_append]
          rcases hbad with hQlt | hLlt
          · have : ¬ (uf + calls h (checkForgery programs pk logSuf forgery) ≤ Q) := by omega
            simp [this]
          · have : ¬ logSuf.WithinLifetime := by unfold SigningLog.WithinLifetime; simp at hLlt; omega
            simp [this]
    refine le_trans (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_))
      (le_trans hmid (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_)))
    · unfold interact
      apply bind_congr; intro ⟨⟨fin, log⟩, uf⟩
      cases fin with
      | none => simp [km, runFixed_pure]
      | some forgery =>
        simp only [km, List.nil_append, runFixed_bind, runFixed_liftM, runFixed_pure, pure_bind]
    · apply bind_congr; intro res
      cases res with
      | none => simp [kt]
      | some p =>
        rcases p with ⟨fin, log, remAfter⟩
        cases fin with
        | none => simp [kt]
        | some forgery => simp [kt, simulateQ_fixed_liftM]

theorem real_le_trimmed (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] := by
  unfold experiment
  rw [← shared_count_eq_counted (game idealProgram adv) ∅]
  have hEv : Pr[= true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] =
      Pr[fun b => b = true | (simulateQ shared (gameTrimmed idealProgram Q adv)).run' ∅] :=
    (probEvent_eq_eq_probOutput _ true).symm
  rw [hEv]
  exact shared_event_le (count (game idealProgram adv) 0) (gameTrimmed idealProgram Q adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun b => b = true)
    (fun h => by
      rw [probEvent_eq_eq_probOutput]
      exact fixed_real_le_trimmed idealProgram calls_signIdeal_pos h adv Q)

end ShrincsGolfCandidate.M167_2832.SecTransfer
