import ShrincsGolfCandidate.M167_2832.SchemePadFacts
import ShrincsGolfCandidate.M167_2832.Budgets
import ShrincsGolfCandidate.M167_2832.BudgetsPad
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
7. Trimming with the sampled key's `PadGood` indicator and a single `Budgets.epsPad` loss.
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
   extend extend_update tableSampler tableDraw absorb epsPad prob_not_PadGood_le)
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

private theorem onlyQueries_blocks_le_1_htChainM (layer tree lf ch : Nat) :
    ∀ steps start nd, OnlyQueries (fun q => q.blocks ≤ 1) (htChainM layer tree lf ch start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _; exact onlyQueries_pure _ _
  | succ steps ih =>
    intro start nd; unfold htChainM
    exact onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wireF] <;> omega) fun _ => ih _ _

private theorem onlyQueries_blocks_le_1_htLeafOneChainM (layer tree lf ch : Nat) (dOpt : Option WotsDigits) (sd : Node) :
    OnlyQueries (fun q => q.blocks ≤ 1) (htLeafOneChainM layer tree lf ch dOpt sd) := by
  unfold htLeafOneChainM
  dsimp only
  cases dOpt with
  | none => exact onlyQueries_bind (onlyQueries_blocks_le_1_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | some _ =>
    exact onlyQueries_bind (onlyQueries_blocks_le_1_htChainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_blocks_le_1_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

private theorem onlyQueries_blocks_le_1_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digsOpt : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries (fun q => q.blocks ≤ 1) (htLeafPairsM skSeed layer tree lf nPairs digsOpt rem endsAcc midsAcc) := by
  intro rem; induction rem with
  | zero => intro _ _; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro endsAcc midsAcc; unfold htLeafPairsM
    apply onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wirePrfHt] <;> omega)
    intro _
    dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_blocks_le_1_htLeafOneChainM _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_blocks_le_1_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
    · exact onlyQueries_bind (onlyQueries_blocks_le_1_htLeafOneChainM _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _
    · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
        onlyQueries_bind (onlyQueries_blocks_le_1_htLeafOneChainM _ _ _ _ _ _) fun _ => ih _ _
    · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _ _


private theorem onlyQueries_blocks_le_1_htMerklePairL3M (ht : Nat) :
    ∀ idx cur acc, OnlyQueries (fun q => q.blocks ≤ 1) (htMerklePairL3M ht idx cur acc) := by
  intro idx cur; induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; exact onlyQueries_pure _ _
  | singleton _ => intro _; exact onlyQueries_pure _ _
  | cons_cons l r rest ih =>
    intro acc; unfold htMerklePairL3M
    exact onlyQueries_bind (by rw [onlyQueries_hQuery, blocks_wireH] <;> omega) fun _ => ih _ _

private theorem onlyQueries_blocks_le_1_buildL3LevelsM :
    ∀ rem ht cur acc, OnlyQueries (fun q => q.blocks ≤ 1) (buildL3LevelsM rem ht cur acc) := by
  intro rem; induction rem with
  | zero => intro _ _ _; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro ht cur acc; unfold buildL3LevelsM
    exact onlyQueries_bind (onlyQueries_blocks_le_1_htMerklePairL3M _ _ _ _) fun _ => ih _ _ _


/-- At most six blocks in any one query, with at most `extra` blocks in excess
of the number of calls over the whole run. The excess composes under bind,
including when a later query repeats an earlier one. -/
private def BuildBound {α : Type} (extra : Nat) (p : OracleComp HashSpec α) : Prop :=
  OnlyQueries (fun q => q.blocks ≤ 6) p ∧ ∀ h, compBlocks h p ≤ calls h p + extra

private theorem buildBound_bind {α β : Type} {p : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β} {a b : Nat}
    (hp : BuildBound a p) (hf : ∀ x, BuildBound b (f x)) : BuildBound (a+b) (p >>= f) := by
  refine ⟨onlyQueries_bind hp.1 (fun x => (hf x).1), fun h => ?_⟩
  rw [compBlocks_bind, calls_bind]
  have h₁ := hp.2 h
  have h₂ := (hf (evalWithAnswerFn h p)).2 h
  omega

private theorem buildBound_single {α : Type} {p : OracleComp HashSpec α}
    (hp : OnlyQueries (fun q => q.blocks ≤ 1) p) : BuildBound 0 p := by
  refine ⟨onlyQueries_mono (P := fun q => q.blocks ≤ 1) (fun _ hq => hq.trans (by decide : 1 ≤ 6)) hp, fun h => ?_⟩
  simpa only [Nat.one_mul, Nat.add_zero] using compBlocks_le_mul_calls h 1 p hp

private theorem buildBound_pure {α : Type} (a : α) : BuildBound 0 (pure a) :=
  buildBound_single (onlyQueries_pure _ _)

private theorem buildBound_leafHash (l tree lf : Nat) (ends : List Node) :
    BuildBound 5 (hQuery (wireWotsLeaf l tree lf ends)) := by
  refine ⟨(onlyQueries_hQuery _ _).mpr (blocks_wireWotsLeaf l tree lf ends).le, fun h => ?_⟩
  rw [compBlocks_hQuery, calls_hQuery, blocks_wireWotsLeaf] <;> decide

private theorem buildBound_htLeafM (seed : BitVec 128) (l tree lf : Nat) (ds : Option WotsDigits) :
    BuildBound 5 (htLeafM seed l tree lf ds) := by
  unfold htLeafM
  apply buildBound_bind (a := 0) (b := 5) (buildBound_single (onlyQueries_blocks_le_1_htLeafPairsM _ _ _ _ _ _ _ _ _))
  rintro ⟨ends, mids⟩
  exact buildBound_bind (a := 5) (b := 0) (buildBound_leafHash l tree lf ends) fun _ => buildBound_pure _

private theorem buildBound_htPadLeafM (seed : BitVec 128) (l tree lf : Nat) :
    BuildBound 5 (htPadLeafM seed l tree lf) := by
  unfold htPadLeafM
  apply buildBound_bind (a := 0) (b := 5)
  · exact buildBound_single ((onlyQueries_hQuery _ _).mpr (blocks_wirePrfHt _ _ _ _ _).le)
  · intro _; exact buildBound_leafHash _ _ _ _

private theorem buildBound_leaves (seed : BitVec 128) :
    ∀ n acc, BuildBound (5*n) (buildL3LeavesM seed n acc) := by
  intro n
  induction n with
  | zero => intro acc; exact buildBound_pure _
  | succ n ih =>
    intro acc
    rw [buildL3LeavesM, show 5*(n+1) = 5+5*n by omega]
    dsimp only
    by_cases live : 512 - (n+1) < htN 3
    · simp only [if_pos live, bind_assoc, pure_bind]
      apply buildBound_bind (a := 5) (b := 5*n) (buildBound_htLeafM seed 3 0 _ none)
      rintro ⟨raw, mids⟩
      simpa only [pure_bind] using ih (merkleNodeOf raw :: acc)
    · rw [if_neg live]
      exact buildBound_bind (a := 5) (b := 5*n) (buildBound_htPadLeafM seed 3 0 _) fun _ => ih _

private theorem onlyQueries_blocks_le_6_htChainM (layer tree lf ch : Nat) :
    ∀ steps start nd, OnlyQueries (fun q => q.blocks ≤ 6) (htChainM layer tree lf ch start steps nd) :=
  fun steps start nd => (buildBound_single (onlyQueries_blocks_le_1_htChainM layer tree lf ch steps start nd)).1

private theorem onlyQueries_blocks_le_6_htLeafOneChainM (layer tree lf ch : Nat) (dOpt : Option WotsDigits) (sd : Node) :
    OnlyQueries (fun q => q.blocks ≤ 6) (htLeafOneChainM layer tree lf ch dOpt sd) :=
  (buildBound_single (onlyQueries_blocks_le_1_htLeafOneChainM layer tree lf ch dOpt sd)).1

private theorem onlyQueries_blocks_le_6_htLeafPairsM (skSeed : BitVec 128) (layer tree lf nPairs : Nat)
    (digsOpt : Option WotsDigits) :
    ∀ rem endsAcc midsAcc,
      OnlyQueries (fun q => q.blocks ≤ 6) (htLeafPairsM skSeed layer tree lf nPairs digsOpt rem endsAcc midsAcc) :=
  fun rem es ms => (buildBound_single (onlyQueries_blocks_le_1_htLeafPairsM skSeed layer tree lf nPairs digsOpt rem es ms)).1

private theorem onlyQueries_blocks_le_6_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat)
    (digsOpt : Option WotsDigits) :
    OnlyQueries (fun q => q.blocks ≤ 6) (htLeafM skSeed layer tree lf digsOpt) :=
  (buildBound_htLeafM skSeed layer tree lf digsOpt).1

private theorem onlyQueries_blocks_le_6_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries (fun q => q.blocks ≤ 6) (htPadLeafM skSeed layer tree lf) :=
  (buildBound_htPadLeafM skSeed layer tree lf).1

private theorem onlyQueries_blocks_le_6_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries (fun q => q.blocks ≤ 6) (buildL3LeavesM skSeed rem acc) :=
  fun rem acc => (buildBound_leaves skSeed rem acc).1

private theorem onlyQueries_blocks_le_6_htMerklePairL3M (ht : Nat) :
    ∀ idx cur acc, OnlyQueries (fun q => q.blocks ≤ 6) (htMerklePairL3M ht idx cur acc) :=
  fun idx cur acc => (buildBound_single (onlyQueries_blocks_le_1_htMerklePairL3M ht idx cur acc)).1

private theorem onlyQueries_blocks_le_6_buildL3LevelsM :
    ∀ rem ht cur acc, OnlyQueries (fun q => q.blocks ≤ 6) (buildL3LevelsM rem ht cur acc) :=
  fun rem ht cur acc => (buildBound_single (onlyQueries_blocks_le_1_buildL3LevelsM rem ht cur acc)).1

attribute [local irreducible] buildL3LeavesM buildL3LevelsM

private theorem buildBound_ordinaryL3HeapM (seed : BitVec 128) :
    BuildBound 2560 (ordinaryL3HeapM seed) := by
  unfold ordinaryL3HeapM
  apply buildBound_bind (a := 2560) (b := 0) (buildBound_leaves seed 512 [])
  intro _
  exact buildBound_bind (a := 0) (b := 0)
    (buildBound_single (onlyQueries_blocks_le_1_buildL3LevelsM _ _ _ _)) fun _ => buildBound_pure _

/-- The predicate can express either a block bound or a structural footprint.
Prove the prefix and retry facts at variable lengths before specializing them. -/
private theorem onlyQueries_padPrefix {P : Query → Prop} (l tree : Nat) (i : PadInputs l) (t : Nat)
    (hw : ∀ idx k x y, P (wireH l tree idx k x y)) :
    ∀ n (hn : n ≤ padJoins l), OnlyQueries P (padPrefixM l tree i t n hn) := by
  intro n
  induction n with
  | zero => intro _; exact onlyQueries_pure _ _
  | succ n ih =>
    intro hn; rw [padPrefixM]
    apply onlyQueries_bind (ih (by omega))
    intro p
    exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hw _ _ _ _)) fun _ => onlyQueries_pure _ _

attribute [local irreducible] padPrefixM

private theorem onlyQueries_padNonzero {P : Query → Prop} (l tree : Nat) (i : PadInputs l)
    (hw : ∀ idx k x y, P (wireH l tree idx k x y)) :
    ∀ n t, OnlyQueries P (padNonzeroM l tree i n t) := by
  intro n
  induction n with
  | zero => intro t; rw [padNonzeroM_zero_eq]; exact onlyQueries_pure _ _
  | succ n ih =>
    intro t; rw [padNonzeroM_succ_eq]
    apply onlyQueries_bind (onlyQueries_padPrefix l tree i t hw _ _)
    intro path
    split_ifs
    · exact onlyQueries_pure _ _
    · exact ih _

attribute [local irreducible] padNonzeroM

private theorem onlyQueries_searchPad {P : Query → Prop} (l tree : Nat) (i : PadInputs l)
    (hw : ∀ idx k x y, P (wireH l tree idx k x y)) :
    OnlyQueries P (searchPadM l tree i) := by
  rw [searchPadM_eq]
  split_ifs
  · exact onlyQueries_pure _ _
  · exact onlyQueries_padNonzero l tree i hw _ _

attribute [local irreducible] ordinaryL3HeapM searchPadM

/-- Only the physical tree's ordinary inputs and its join answers can change
its outcome. The zero trial uses the ordinary inputs without a new query. -/
theorem padOutcome_congr_of_inputs {h₁ h₂ : Hash} (seed : BitVec 128) (l tree : Nat)
    (hen : padEnabled l = true)
    (hi : ordinaryPadInputs h₁ seed l tree = ordinaryPadInputs h₂ seed l tree)
    (hw : ∀ j k x y, h₁ (wireH l tree j k x y) = h₂ (wireH l tree j k x y)) :
    padOutcome h₁ seed l tree = padOutcome h₂ seed l tree := by
  rw [← eval_searchPadM_ordinary h₁ seed l tree hen,
      ← eval_searchPadM_ordinary h₂ seed l tree hen, hi]
  exact Budgets.evalWithAnswerFn_congr_of_onlyQueries
    (onlyQueries_searchPad (P := fun q => h₁ q = h₂ q) l tree _ hw) (fun _ he => he)

/-- Key-first spelling from the security plan; the event is exactly SC's. -/
abbrev PadGoodH (sk : SecretKey) (h : Hash) : Prop := Scheme.PadGood h sk

private theorem padGood_of_outcomes {h₁ h₂ : Hash} (sk : SecretKey)
    (eqs : ∀ l tree, padEnabled l = true →
      padOutcome h₁ (skSeedOf sk) l tree = padOutcome h₂ (skSeedOf sk) l tree) :
    PadGoodH sk h₁ ↔ PadGoodH sk h₂ := by
  constructor
  · intro hg gd l hen
    obtain ⟨w, hw⟩ := hg gd l hen
    exact ⟨w, (eqs l.val _ hen).symm.trans hw⟩
  · intro hg gd l hen
    obtain ⟨w, hw⟩ := hg gd l hen
    exact ⟨w, (eqs l.val _ hen).trans hw⟩

/-- The tag-3 and tag-4 tables never decide whether the key is good. -/
theorem padGoodH_congr {h₁ h₂ : Hash} (agree : ∀ q, queryTag q < 2 → h₁ q = h₂ q)
    (sk : SecretKey) : PadGoodH sk h₁ ↔ PadGoodH sk h₂ := by
  have hout (l tree : Nat) (hen : padEnabled l = true) :
      padOutcome h₁ (skSeedOf sk) l tree = padOutcome h₂ (skSeedOf sk) l tree := by
    apply padOutcome_congr_of_inputs _ _ _ hen
    · exact congrArg (PadInputs.ofNodes l)
        (funext fun k => funext fun j => Budgets.htTreeNode_congr agree (skSeedOf sk) l tree k j)
    · intro j k x y
      exact agree _ (by rw [wireH, queryTag_wireCircuit]; decide)
  exact padGood_of_outcomes sk hout

/-- A finite, key-independent cover, sufficient also for cylinder extension
of the indicator in the overlay continuation. A query with first component n
has n+1 blocks; for fixed n its body is a single finite bit-vector. -/
noncomputable def padStructuralDomain : Finset Query := by
  classical
  exact ((Finset.range 6).biUnion fun n =>
    Finset.univ.image (fun v => (⟨n, v⟩ : Query))).filter (fun q => queryTag q < 2)

theorem mem_padStructuralDomain (q : Query) (ht : queryTag q < 2) (hb : q.blocks ≤ 6) :
    q ∈ padStructuralDomain := by
  classical
  rcases q with ⟨n, v⟩
  dsimp only [Query.blocks] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨n, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩, ht⟩

attribute [local irreducible] padStructuralDomain

-- Prove the set operations with variable operands. In particular, membership
-- in the union over all hash answers never requires reducing its index set.
private theorem cover_insert {α : Type} [DecidableEq α] (a : α) (s D : Finset α)
    (ha : a ∈ D) (hs : s ⊆ D) : insert a s ⊆ D := by
  intro b hb
  rw [Finset.mem_insert] at hb
  rcases hb with rfl | h
  · exact ha
  · exact hs h

private theorem cover_biUnion {ι α : Type} [DecidableEq α] (s : Finset ι) (parts : ι → Finset α)
    (D : Finset α) (hparts : ∀ i ∈ s, parts i ⊆ D) : s.biUnion parts ⊆ D := by
  intro q hq
  rw [Finset.mem_biUnion] at hq
  obtain ⟨i, hi, hpart⟩ := hq
  exact hparts i hi hpart

private theorem hashFootprint_subset {α : Type} (D : Finset Query) (p : OracleComp HashSpec α)
    (hp : OnlyQueries (fun q => q ∈ D) p) : Budgets.footprint p ⊆ D := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => exact Finset.empty_subset D
  | query_bind r k ih =>
    let answers : Finset (HashSpec.Range r) := Finset.univ
    let tails (v : HashSpec.Range r) : Finset Query := Budgets.footprint (k v)
    have ht : answers.biUnion tails ⊆ D :=
      cover_biUnion answers tails D fun v _ => ih v (hp.2 v)
    change insert r (answers.biUnion tails) ⊆ D
    exact cover_insert r (answers.biUnion tails) D hp.1 ht

private theorem padEnabled_of_mem_padTrees {l u : Nat} (hu : u ∈ Budgets.padTrees l) :
    padEnabled l = true := by
  by_contra off
  have he : Budgets.padTrees l = ∅ := by
    unfold Budgets.padTrees
    exact if_neg off
  exact Finset.notMem_empty u (he ▸ hu)

attribute [local irreducible] Budgets.footprint Budgets.padTrees

private theorem qPad_subset_of_probes (sk : SecretKey) (D : Finset Query)
    (probe : ∀ l u, padEnabled l = true →
      Budgets.footprint (Budgets.padProbe (skSeedOf sk) l u) ⊆ D) : Budgets.Q_pad sk ⊆ D := by
  let parts (l u : Nat) := Budgets.footprint (Budgets.padProbe (skSeedOf sk) l u)
  have trees (l : Nat) : (Budgets.padTrees l).biUnion (parts l) ⊆ D :=
    cover_biUnion (Budgets.padTrees l) (parts l) D fun u hu =>
      probe l u (padEnabled_of_mem_padTrees hu)
  rw [Budgets.Q_pad_def]
  exact cover_biUnion (Finset.range D_LAYERS) (fun l => (Budgets.padTrees l).biUnion (parts l)) D
    (fun l _ => trees l)

private theorem onlyQueries_padProbe_on_cover (seed : BitVec 128) (D : Finset Query)
    (hd : padStructuralDomain ⊆ D) :
    ∀ l u, padEnabled l = true → OnlyQueries (fun q => q ∈ D) (Budgets.padProbe seed l u) := by
  classical
  have covered {α : Type} (p : OracleComp HashSpec α)
      (tags : OnlyQueries (fun q => queryTag q < 2) p)
      (sizes : OnlyQueries (fun q => q.blocks ≤ 6) p) : OnlyQueries (fun q => q ∈ D) p := by
    induction p using OracleComp.inductionOn with
    | pure a => exact onlyQueries_pure _ _
    | query_bind q k ih =>
      exact ⟨hd (mem_padStructuralDomain q tags.1 sizes.1), fun a => ih a (tags.2 a) (sizes.2 a)⟩
  have leaf (l u j : Nat) (ds : Option WotsDigits) :
      OnlyQueries (fun q => q ∈ D) (htLeafM seed l u j ds) :=
    covered _ (Budgets.onlyQueries_htLeafM seed l u j ds) (onlyQueries_blocks_le_6_htLeafM seed l u j ds)
  have padLeaf (l u j : Nat) : OnlyQueries (fun q => q ∈ D) (htPadLeafM seed l u j) :=
    covered _ (Budgets.onlyQueries_htPadLeafM seed l u j) (onlyQueries_blocks_le_6_htPadLeafM seed l u j)
  have join (l u j k : Nat) (x y : Node) : wireH l u j k x y ∈ D :=
    hd (mem_padStructuralDomain _ (by rw [wireH, queryTag_wireCircuit]; decide)
      (by rw [blocks_wireH]; decide))
  -- Lower probes walk an enabled tree with captures. At height zero they
  -- run an ordinary leaf; each positive height adds only its parent join.
  have cap (l u lf : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) (k base : Nat) :
      OnlyQueries (fun q => q ∈ D) (htSubtreeCapM seed l u lf ds sib a k base) := by
    induction k generalizing base with
    | zero =>
      rw [htSubtreeCapM]
      refine onlyQueries_bind ?_ (fun _ => onlyQueries_pure _ _)
      rw [htSubtreeM]
      split_ifs
      · exact onlyQueries_pure _ _
      · apply onlyQueries_bind (leaf l u base (some ds))
        rintro ⟨_, _⟩; exact onlyQueries_pure _ _
      · apply onlyQueries_bind (leaf l u base none)
        rintro ⟨_, _⟩; exact onlyQueries_pure _ _
      · exact onlyQueries_bind (padLeaf l u base) fun _ => onlyQueries_pure _ _
    | succ k ih =>
      rw [htSubtreeCapM]
      apply onlyQueries_bind (ih base)
      rintro ⟨⟨x, ax, sx⟩, cx⟩
      apply onlyQueries_bind (ih (base + 2^k))
      rintro ⟨⟨y, ay, sy⟩, cy⟩
      apply onlyQueries_bind ((onlyQueries_hQuery (fun q => q ∈ D) _).mpr (join l u _ k x y))
      intro raw
      dsimp only
      split_ifs <;> exact onlyQueries_pure _ _
  intro l u en
  by_cases top : l = 3
  · subst l
    rw [Budgets.padProbe_def, dif_pos (rfl : (3 : Nat) = 3)]
    have tags := onlyQueries_mono (P := Budgets.TreeFrame 3 0) (Q := fun q => queryTag q < 2)
      (fun _ hq => hq.1) (Budgets.frames_ordinaryL3 seed)
    exact onlyQueries_bind (f := fun hp => searchPadM 3 0 (heapInputs hp))
      (covered (ordinaryL3HeapM seed) tags (buildBound_ordinaryL3HeapM seed).1) fun hp =>
        onlyQueries_searchPad 3 0 (heapInputs hp) (join 3 0)
  · have half (ds : WotsDigits) (a : Node) (base : Nat) :
        OnlyQueries (fun q => q ∈ D) (Budgets.walkHalf seed l u 0 ds a base) := by
      rw [Budgets.walkHalf, if_pos en]
      exact cap l u 0 ds _ a _ base
    have walk (ds : WotsDigits) (a : Node) :
        OnlyQueries (fun q => q ∈ D) (Budgets.walkPair seed l u 0 ds a) := by
      unfold Budgets.walkPair
      exact onlyQueries_bind (half ds a 0) fun _ =>
        onlyQueries_bind (half ds a _) fun _ => onlyQueries_pure _ _
    rw [Budgets.padProbe_def, dif_neg top]
    refine onlyQueries_bind (oa := Budgets.lowerInputM seed l u) (f := searchPadM l u) ?_
      (fun i => onlyQueries_searchPad l u i (join l u))
    unfold Budgets.lowerInputM
    apply onlyQueries_bind (leaf l u 1 none)
    intro a
    exact onlyQueries_bind (walk _ (merkleNodeOf a.1)) fun _ => onlyQueries_pure _ _

/-- SPEC §8's finite-table bound on a concrete sufficient cover. This is the
only use of the pad exhaustion probability in the transfer. -/
theorem prob_padBad_on_cover (sk : SecretKey) (D : Finset Query) (hd : padStructuralDomain ⊆ D) :
    Pr[fun g => ¬ PadGood (extend D ∅ g) sk | tableDraw D] ≤ ENNReal.ofReal epsPad := by
  apply prob_not_PadGood_le sk D
  apply qPad_subset_of_probes sk D
  intro l u en
  exact hashFootprint_subset D (Budgets.padProbe (skSeedOf sk) l u)
    (onlyQueries_padProbe_on_cover (skSeedOf sk) D hd l u en)

private theorem onlyQueries_both {α : Type} {P T : Query → Prop} (p : OracleComp HashSpec α)
    (hp : OnlyQueries P p) (ht : OnlyQueries T p) : OnlyQueries (fun q => P q ∧ T q) p := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact ⟨⟨hp.1, ht.1⟩, fun v => ih v (hp.2 v) (ht.2 v)⟩

private theorem eval_pad_leaf_row (h : Hash) (seed : BitVec 128) (l tree idx : Nat) :
    evalWithAnswerFn h (htPadLeafM seed l tree idx) = htPadLeafRaw h seed l tree idx := by
  unfold htPadLeafM htPadLeafRaw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery]

/-- The finite-domain version of structural congruence. No agreement is
needed for longer adversarial inputs with a structural-looking first byte. -/
theorem padGoodH_congr_on_domain {h₁ h₂ : Hash} (D : Finset Query) (hd : padStructuralDomain ⊆ D)
    (agree : ∀ q ∈ D, h₁ q = h₂ q) (sk : SecretKey) : PadGoodH sk h₁ ↔ PadGoodH sk h₂ := by
  have row (q : Query) (ht : queryTag q < 2) (hb : q.blocks ≤ 6) : h₁ q = h₂ q :=
    agree q (hd (mem_padStructuralDomain q ht hb))
  have join (l tree j k : Nat) (x y : Node) : h₁ (wireH l tree j k x y) = h₂ (wireH l tree j k x y) :=
    row _ (by rw [wireH, queryTag_wireCircuit]; decide) (by rw [blocks_wireH]; decide)
  have run {α : Type} (p : OracleComp HashSpec α) (ht : OnlyQueries (fun q => queryTag q < 2) p)
      (hb : OnlyQueries (fun q => q.blocks ≤ 6) p) : evalWithAnswerFn h₁ p = evalWithAnswerFn h₂ p :=
    Budgets.evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_both p ht hb) (fun q hq => row q hq.1 hq.2)
  have nodes (seed : BitVec 128) (l tree k : Nat) : ∀ j,
      htTreeNode h₁ seed l tree k j = htTreeNode h₂ seed l tree k j := by
    induction k with
    | zero =>
      intro j; unfold htTreeNode
      by_cases live : j < htN l
      · rw [if_pos live, if_pos live]
        have he := run _ (Budgets.onlyQueries_htLeafM seed l tree j none)
          (onlyQueries_blocks_le_6_htLeafM seed l tree j none)
        rw [eval_htLeafM_spec h₁ seed l tree j none (fun _ ex => by cases ex),
            eval_htLeafM_spec h₂ seed l tree j none (fun _ ex => by cases ex)] at he
        exact congrArg merkleNodeOf (congrArg Prod.fst he)
      · rw [if_neg live, if_neg live]
        have he := run _ (Budgets.onlyQueries_htPadLeafM seed l tree j)
          (onlyQueries_blocks_le_6_htPadLeafM seed l tree j)
        rw [eval_pad_leaf_row, eval_pad_leaf_row] at he
        exact congrArg merkleNodeOf he
    | succ k ih =>
      intro j; unfold htTreeNode
      rw [ih (2*j), ih (2*j+1), join]
  apply padGood_of_outcomes sk
  intro l tree hen
  apply padOutcome_congr_of_inputs _ _ _ hen _ (join l tree)
  exact congrArg (PadInputs.ofNodes l) (funext fun k => funext fun j => nodes _ l tree k j)

private theorem buildBound_buildL3HeapM (seed : BitVec 128) (root : Bool) :
    BuildBound 2560 (buildL3HeapM seed root) := by
  rw [buildL3HeapM_eq]
  apply buildBound_bind (a := 2560) (b := 0) (buildBound_ordinaryL3HeapM seed)
  intro hp
  apply buildBound_single
  apply onlyQueries_bind
  · exact onlyQueries_searchPad 3 0 _ fun idx k x y => (blocks_wireH 3 0 idx k x y).le
  · intro result
    cases result with
    | exhausted => exact onlyQueries_pure _ _
    | found w =>
      rw [finishL3]
      apply onlyQueries_bind (oa := l3RootM (hp.freeze w) root)
      · cases root with
        | false => exact onlyQueries_pure _ _
        | true => exact (onlyQueries_hQuery _ _).mpr (blocks_wireH 3 0 0 8 _ _).le
      · intro _; exact onlyQueries_pure _ _

theorem onlyQueries_blocks_le_6_buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    OnlyQueries (fun q => q.blocks ≤ 6) (buildL3HeapM skSeed computeRoot) :=
  (buildBound_buildL3HeapM skSeed computeRoot).1

attribute [local irreducible] buildL3HeapM withSigningHeap signTryLoopMemo signTryLoopPlain

/-- The 512 six-block leaf hashes are the only excess over the raw call count.
The ordinary build alone costs at least 392638 blocks, even on top exhaustion. -/
theorem calls_buildL3HeapM_floor (h : Hash) (seed : BitVec 128) (root : Bool) :
    390078 ≤ calls h (buildL3HeapM seed root) := by
  have lower := compBlocks_buildL3HeapM_floor h seed root
  have upper := (buildBound_buildL3HeapM seed root).2 h
  omega

private theorem calls_prefix_le {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) : calls h p ≤ calls h (p >>= k) := by
  rw [calls_bind]
  exact Nat.le_add_right _ _

theorem calls_keygenIdeal_floor (h : Hash) (sk : SecretKey) :
    390078 ≤ calls h (keygenIdeal sk) := by
  rw [keygenIdeal_eq]
  exact (calls_buildL3HeapM_floor h _ true).trans (calls_prefix_le h _ _)

theorem calls_keygenIdeal_ge (h : Hash) (sk : SecretKey) :
    Q_MIN_M167 ≤ calls h (keygenIdeal sk) :=
  (by decide : Q_MIN_M167 ≤ 390078).trans (calls_keygenIdeal_floor h sk)

theorem calls_buildL3HeapM_false_pos (h : Hash) (skSeed : BitVec 128) :
    1 ≤ calls h (buildL3HeapM skSeed false) :=
  (by decide : 1 ≤ 390078).trans (calls_buildL3HeapM_floor h skSeed false)

private theorem calls_withSigningHeap_pos (h : Hash) (sk : SecretKey) (msg : Message)
    (run : L3Heap → RVal → OracleComp HashSpec (Option CompactSig)) :
    1 ≤ calls h (withSigningHeap sk msg run) := by
  rw [withSigningHeap_eq]
  exact (calls_buildL3HeapM_false_pos h _).trans (calls_prefix_le h _ _)

theorem calls_signIdeal_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (signIdeal sk msg) := by
  unfold signIdeal signIdealWithFuel
  exact calls_withSigningHeap_pos h sk msg
    (fun hp r0 => signTryLoopMemo (skSeedOf sk) msg hp r0 M_FTS 0 0 [] [])

theorem calls_signIdealPlain_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (signIdealPlain sk msg) := by
  unfold signIdealPlain signIdealPlainWithFuel
  exact calls_withSigningHeap_pos h sk msg
    (fun hp r0 => signTryLoopPlain (skSeedOf sk) msg hp r0 M_FTS 0)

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

/-! ### 8. Trimming with the good-key indicator

Keep the key and the eager table in scope together. A bad table contributes
zero wins to the masked experiment; the table draw is never conditioned. -/

open Classical in
noncomputable def fixedTrimmedGood (h : Hash) (programs : Programs M167Sizes)
    (Q : Nat) (adv : Adversary M167Sizes) (sk : SecretKey) : ProbComp Bool :=
  if PadGood h sk then simulateQ (fixed h) (gameTrimmedWithSk programs Q adv sk)
  else pure false

noncomputable def trimmedGood (D : Finset Query) (programs : Programs M167Sizes)
    (Q : Nat) (adv : Adversary M167Sizes) : ProbComp Bool := do
  let sk ← $ᵗ SecretKey
  let g ← tableDraw D
  fixedTrimmedGood (extend D ∅ g) programs Q adv sk

/-- Pointwise comparison outside an event of the *outer* draw. No independence
between the event and either continuation is required. -/
theorem bind_win_le_add_event {α : Type} (draw : ProbComp α)
    (f k : α → ProbComp Bool) (bad : α → Prop)
    (off : ∀ x, ¬ bad x → Pr[= true | f x] ≤ Pr[= true | k x]) :
    Pr[= true | draw >>= f] ≤ Pr[= true | draw >>= k] + Pr[bad | draw] := by
  classical
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hb : bad x
  · rw [if_pos hb]
    calc Pr[= x | draw] * Pr[= true | f x] ≤ Pr[= x | draw] * 1 :=
           mul_le_mul' le_rfl probOutput_le_one
      _ = Pr[= x | draw] := mul_one _
      _ ≤ _ := le_add_self
  · rw [if_neg hb, add_zero]
    exact mul_le_mul' le_rfl (off x hb)

/-- Averaging a per-key additive bound charges the bound at most once. -/
theorem bind_win_le_add_const {α : Type} (draw : ProbComp α)
    (f k : α → ProbComp Bool) (c : ENNReal)
    (hle : ∀ x, Pr[= true | f x] ≤ Pr[= true | k x] + c) :
    Pr[= true | draw >>= f] ≤ Pr[= true | draw >>= k] + c := by
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  calc
    _ ≤ ∑' x, Pr[= x | draw] * (Pr[= true | k x] + c) :=
      ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (hle x)
    _ = (∑' x, Pr[= x | draw] * Pr[= true | k x]) + (∑' x, Pr[= x | draw]) * c := by
      simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul' tsum_probOutput_le_one (le_refl c)).trans_eq (one_mul c))

private theorem bind_win_mono {α : Type} (draw : ProbComp α) (f k : α → ProbComp Bool)
    (hle : ∀ x, Pr[= true | f x] ≤ Pr[= true | k x]) :
    Pr[= true | draw >>= f] ≤ Pr[= true | draw >>= k] := by
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (hle x)

private theorem fixed_lift_coins {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change simulateQ (fixed h) ((liftM (World.query (.inl q)) : OracleComp World _) >>= fun x => liftM (k x)) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change (query (spec := unifSpec) q >>= fun x => simulateQ (fixed h) (liftM (k x) : OracleComp World α)) = _
    simp_rw [ih]; rfl

private theorem fixed_trimmed_draw_key (h : Hash) (programs : Programs M167Sizes)
    (Q : Nat) (adv : Adversary M167Sizes) :
    simulateQ (fixed h) (gameTrimmed programs Q adv) =
      (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
        simulateQ (fixed h) (gameTrimmedWithSk programs Q adv sk)) := by
  unfold gameTrimmed
  rw [simulateQ_bind, fixed_lift_coins]

theorem fixed_real_le_trimmed_good (programs : Programs M167Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game programs adv) 0] ≤
      Pr[= true | ($ᵗ SecretKey : ProbComp SecretKey) >>= fixedTrimmedGood h programs Q adv] +
        Pr[fun sk => ¬ PadGood h sk | ($ᵗ SecretKey : ProbComp SecretKey)] := by
  classical
  refine (fixed_real_le_trimmed programs hsignPos h adv Q).trans ?_
  rw [fixed_trimmed_draw_key]
  apply bind_win_le_add_event
  intro sk hn
  rw [fixedTrimmedGood, if_pos (not_not.mp hn)]

/-- The two independent outer draws can be taken key first, as in the overlay
law. The continuation still receives this very key and this very table. -/
theorem trimmed_eager_key_first (D : Finset Query) (programs : Programs M167Sizes)
    (Q : Nat) (adv : Adversary M167Sizes) (hd : footprint (gameTrimmed programs Q adv) ⊆ D) :
    Pr[= true | (simulateQ shared (gameTrimmed programs Q adv)).run' ∅] =
      Pr[= true | ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk programs Q adv sk)] := by
  have he : 𝒮[tableDraw D >>= fun g =>
      simulateQ (fixed (extend D ∅ g)) (gameTrimmed programs Q adv)] =
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (gameTrimmedWithSk programs Q adv sk)] := by
    simp_rw [fixed_trimmed_draw_key]
    exact evalSPMF_bind_bind_swap _ _ _
  rw [← probOutput_evalSPMF, shared_eager _ D hd ∅, he, probOutput_evalSPMF]

theorem trimmed_le_trimmed_good (D : Finset Query) (programs : Programs M167Sizes)
    (Q : Nat) (adv : Adversary M167Sizes) (hd : footprint (gameTrimmed programs Q adv) ⊆ D)
    (hpad : padStructuralDomain ⊆ D) :
    Pr[= true | (simulateQ shared (gameTrimmed programs Q adv)).run' ∅] ≤
      Pr[= true | trimmedGood D programs Q adv] + ENNReal.ofReal epsPad := by
  classical
  rw [trimmed_eager_key_first D programs Q adv hd]
  unfold trimmedGood
  apply bind_win_le_add_const
  intro sk
  refine (bind_win_le_add_event (tableDraw D) _ _ (fun g => ¬ PadGood (extend D ∅ g) sk) ?_).trans
    (add_le_add le_rfl (prob_padBad_on_cover sk D hpad))
  intro g hn
  rw [fixedTrimmedGood, if_pos (not_not.mp hn)]

theorem real_le_trimmed_good (adv : Adversary M167Sizes) (Q : Nat) (D : Finset Query)
    (hd : footprint (gameTrimmed idealProgram Q adv) ⊆ D)
    (hpad : padStructuralDomain ⊆ D) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | trimmedGood D idealProgram Q adv] + ENNReal.ofReal epsPad :=
  (real_le_trimmed adv Q).trans (trimmed_le_trimmed_good D idealProgram Q adv hd hpad)

theorem trimmed_good_le_trimmed (D : Finset Query) (programs : Programs M167Sizes)
    (Q : Nat) (adv : Adversary M167Sizes) (hd : footprint (gameTrimmed programs Q adv) ⊆ D) :
    Pr[= true | trimmedGood D programs Q adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed programs Q adv)).run' ∅] := by
  classical
  rw [trimmed_eager_key_first D programs Q adv hd]
  unfold trimmedGood
  apply bind_win_mono; intro sk
  apply bind_win_mono; intro g
  by_cases hg : PadGood (extend D ∅ g) sk
  · rw [fixedTrimmedGood, if_pos hg]
  · rw [fixedTrimmedGood, if_neg hg]
    rw [show Pr[= true | (pure false : ProbComp Bool)] = 0 by simp]
    exact zero_le

end ShrincsGolfCandidate.M167_2832.SecTransfer
