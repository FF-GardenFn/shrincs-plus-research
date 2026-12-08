import ShrincsGolf

namespace ShrincsGolfCandidate.F5_2871.SecTransfer
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

abbrev shared := unifFwdImpl HashSpec + HashSpec.randomOracle

/-- All hash requests on all branches, including branches selected by private coins. -/
noncomputable def footprint {α : Type} (program : OracleComp World α) : Finset Query := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  exact OracleComp.construct (fun _ => ∅) (fun q _ tails =>
    let rest := Finset.univ.biUnion tails
    match q with
    | .inl _ => rest
    | .inr r => insert r rest) program

private theorem tail_mem {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
    (x : World.Range q) : footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  cases q with
  | inl coin =>
    change footprint (k x) ⊆ Finset.univ.biUnion (fun v => footprint (k v))
    intro r hr
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hr⟩
  | inr r =>
    change footprint (k x) ⊆ insert r (Finset.univ.biUnion (fun v => footprint (k v)))
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_biUnion]
    exact Or.inr ⟨x,Finset.mem_univ _,ht⟩

private theorem head_mem {α : Type} (q : Query) (k : World.Range (.inr q) → OracleComp World α) :
    q ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  change q ∈ insert q (Finset.univ.biUnion fun v => footprint (k v))
  simp only [Finset.mem_insert, true_or]

/-- The footprint of a continuation reached by a coin draw is included
    in the footprint of the complete world program. -/
theorem footprint_after_coins {α β : Type} (p : ProbComp α) (k : α → OracleComp World β)
    (x : α) (hx : x ∈ support p) :
    footprint (k x) ⊆ footprint ((liftM p : OracleComp World α) >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [mem_support_pure_iff] at hx
    subst x
    simp only [liftM_pure, pure_bind]
    exact Finset.Subset.rfl
  | query_bind q tail ih =>
    rw [mem_support_bind_iff] at hx
    obtain ⟨v, _, ht⟩ := hx
    rw [liftM_bind, bind_assoc]
    exact (ih v ht).trans (tail_mem (.inl q) (fun u => (liftM (tail u) : OracleComp World α) >>= k) v)

/-- Fill the unanswered coordinates in a finite set from the eager table. -/
noncomputable def extend (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r,h⟩ else 0)

private theorem extend_update (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q,hq⟩ v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r ∈ D
    · have hn : (⟨r,hr⟩ : D) ≠ ⟨q,hq⟩ := fun he => e (congrArg Subtype.val he).symm
      simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr, Function.update_of_ne hn]
    · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr]

/-- Keep the adversary's private coin semantics and install one deterministic hash. -/
def fixed (hash : Hash) : QueryImpl World ProbComp
  | .inl coin => query (spec := unifSpec) coin
  | .inr q => pure (hash q)

private theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)] {α : Type}
    (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

/-- Opening a coordinate of the eager table is equivalent to sampling its
    value now and caching it before passing the remaining table to the continuation. -/
theorem extend_sample_query {α : Type} (D : Finset Query) (c : QueryCache HashSpec)
    (q : Query) (inside : q ∈ D) (k : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ (D → BitVec 256)) >>= fun draws =>
      let h := extend D c draws
      k (h q) h] =
    𝒮[(HashSpec.randomOracle q).run c >>= fun step =>
      ($ᵗ (D → BitVec 256)) >>= fun draws => k step.1 (extend D step.2 draws)] := by
  classical
  rw [randomOracle.run_eq]
  cases cached : c q with
  | some value =>
    simp only [pure_bind]
    apply evalSPMF_bind_congr' _
    intro draws
    rw [show extend D c draws q = value by simp only [extend, cached, Option.getD_some]]
  | none =>
    simp only [bind_assoc, pure_bind]
    let f (draws : D → BitVec 256) := k (extend D c draws q) (extend D c draws)
    change 𝒮[($ᵗ (D → BitVec 256)) >>= f] = _
    refine (absorb (⟨q, inside⟩ : D) f).symm.trans ?_
    apply evalSPMF_bind_congr' _
    intro value
    apply evalSPMF_bind_congr' _
    intro draws
    have updated := extend_update D c draws q inside cached value
    rw [show f (Function.update draws ⟨q, inside⟩ value) =
        k (extend D c (Function.update draws ⟨q, inside⟩ value) q)
          (extend D c (Function.update draws ⟨q, inside⟩ value)) from rfl, ← updated]
    rw [show extend D (c.cacheQuery q value) draws q = value by
      simp only [extend, QueryCache.cacheQuery_self, Option.getD_some]]

private noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := inferInstance
private noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) := @uniformSample _ (tableSampler D)
attribute [local irreducible] footprint tableSampler tableDraw extend

/-- A random-oracle world execution has the law of a single finite table sampled
before execution. The table covers every hash query the program could make. -/
theorem shared_eager {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] =
      𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D c g)) program] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
    letI : DecidableEq α := Classical.decEq α
    apply evalSPMF_ext
    intro y
    simp [simulateQ_pure, tableDraw]
  | query_bind q k ih =>
    have htail (x : World.Range q) := (tail_mem q k x).trans all
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(shared q).run c >>= fun u => (simulateQ shared (k u.1)).run' u.2] = _
    cases q with
    | inl coin =>
      change 𝒮[((do let v ← query (spec := unifSpec) coin; pure (v,c)) : ProbComp _) >>= _] = _
      simp only [bind_assoc, pure_bind]
      trans 𝒮[do let v ← query (spec := unifSpec) coin; let g ← tableDraw D; simulateQ (fixed (extend D c g)) (k v)]
      · apply evalSPMF_bind_congr' _
        intro v
        exact ih v (htail v) c
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _
        intro g
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
    | inr q =>
      have hq : q ∈ D := by
        apply all
        apply head_mem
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
        let f : (D → BitVec 256) → ProbComp α := fun g => simulateQ (fixed (extend D c g)) (k (extend D c g q))
        trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q,hq⟩ v)]
        · apply evalSPMF_bind_congr' _
          intro v
          rw [ih v (htail v) (c.cacheQuery q v)]
          apply evalSPMF_bind_congr' _
          intro g
          have hval : extend D c (Function.update g ⟨q,hq⟩ v) q = v := by
            simp [extend, hc, hq]
          simp only [f, hval, extend_update D c g q hq hc v]
        · letI : SampleableType (D → BitVec 256) := tableSampler D
          unfold tableDraw
          exact @absorb D _ _ (tableSampler D) α ⟨q,hq⟩ f

/-- Equality under every fixed hash transfers to equality of laws under the actual
shared random oracle, with the same independent private coins. -/
theorem shared_ext {α : Type} (p q : OracleComp World α)
    (eq : ∀ hash, 𝒮[simulateQ (fixed hash) p] = 𝒮[simulateQ (fixed hash) q]) :
    𝒮[(simulateQ shared p).run' ∅] =
      𝒮[(simulateQ shared q).run' ∅] := by
  classical
  let D := footprint p ∪ footprint q
  rw [shared_eager p D Finset.subset_union_left, shared_eager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => eq _




/-- Record the actual hash count while leaving each query and answer in place. -/
def count {α : Type} (p : OracleComp World α) : Nat → OracleComp World (α × Nat) :=
  OracleComp.construct (fun x u => pure (x, u)) (fun q _ tail u =>
    (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
      tail answer (u + hashCost q)) p

private theorem counted_apply (q : World.Domain) :
    (countedOracle q).run = (fun x => (x, Multiplicative.ofAdd (hashCost q))) <$> shared q := by
  simp only [countedOracle, QueryImpl.withAddCost_apply, AddWriterT.addTell,
    WriterT.run_bind, WriterT.run_tell, pure_bind, WriterT.run_monadLift, Functor.map_map]
  apply congrArg (· <$> shared q)
  funext x
  exact Prod.ext rfl (mul_one _)

theorem project {α : Type} (p : OracleComp World α) (c : QueryCache HashSpec) (u : Nat) :
    (simulateQ shared (count p u)).run' c =
      (fun z : α × Multiplicative Nat => (z.1, u + Multiplicative.toAdd z.2)) <$>
        (simulateQ countedOracle p).run.run' c := by
  induction p using OracleComp.inductionOn generalizing c u with
  | pure x =>
    simp [count, WriterT.run_pure]
  | query_bind q k ih =>
    change (simulateQ shared ((liftM (World.query q) : OracleComp World _) >>=
      fun answer => count (k answer) (u + hashCost q))).run' c = _
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    rw [WriterT.run_bind, counted_apply]
    simp only [StateT.run'_eq, StateT.run_bind, map_bind, StateT.run_map, bind_map_left]
    apply bind_congr
    intro step
    simp only [Functor.map_map]
    change _ = (fun z : (α × Multiplicative Nat) × QueryCache HashSpec =>
      (z.1.1, u + (hashCost q + Multiplicative.toAdd z.1.2))) <$>
        (simulateQ countedOracle (k step.1)).run.run step.2
    simpa only [StateT.run'_eq, Functor.map_map, Function.comp_apply, Nat.add_assoc] using
      ih step.1 step.2 (u + hashCost q)

theorem counted_eager {α : Type} (p : OracleComp World α) (D : Finset Query)
    (all : footprint (count p 0) ⊆ D) :
    𝒮[(simulateQ countedOracle p).run.run' ∅] =
      𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D ∅ g)) (count p 0)] := by
  have hp := project p ∅ 0
  change _ = (fun z : α × Nat => (z.1, 0 + z.2)) <$> _ at hp
  rw [show (fun z : α × Nat => (z.1, 0 + z.2)) = id by
    funext z; simp] at hp
  simpa only [id_map, hp] using shared_eager (count p 0) D all ∅

/-- Evaluate at a fixed hash, forwarding coins and maintaining the raw call count. -/
def fixedRun {α : Type} (h : Hash) (p : OracleComp World α) : StateT Nat ProbComp α :=
  fun used => simulateQ (fixed h) (count p used)

theorem fixedRun_query {α : Type} (h : Hash) (q : World.Domain)
    (k : World.Range q → OracleComp World α) (u : Nat) :
    (fixedRun h ((liftM (World.query q) : OracleComp World _) >>= k)).run u =
      fixed h q >>= fun v => (fixedRun h (k v)).run (u + hashCost q) := by
  change simulateQ (fixed h) ((liftM (World.query q) : OracleComp World _) >>= _) = _
  rw [simulateQ_bind, simulateQ_spec_query]
  rfl

theorem fixedRun_pure {α : Type} (h : Hash) (a : α) :
    fixedRun h (pure a) = pure a := rfl

theorem fixedRun_bind {α β : Type} (h : Hash) (p : OracleComp World α)
    (k : α → OracleComp World β) :
    fixedRun h (p >>= k) = fixedRun h p >>= fun x => fixedRun h (k x) := by
  funext u
  change (fixedRun h (p >>= k)).run u = ((fixedRun h p).run u >>= _)
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp only [pure_bind, fixedRun_pure, StateT.run_pure]; rfl
  | query_bind q f ih =>
    rw [bind_assoc, fixedRun_query, fixedRun_query, bind_assoc]
    exact bind_congr fun v => ih v _

theorem fixedRun_map {α β : Type} (h : Hash) (p : OracleComp World α) (f : α → β) :
    fixedRun h (f <$> p) = f <$> fixedRun h p := by
  simp only [map_eq_pure_bind, fixedRun_bind, fixedRun_pure]

def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

theorem fixedRun_lift {α : Type} (h : Hash) (p : OracleComp HashSpec α) (u : Nat) :
    (fixedRun h (liftM p)).run u = pure (evalWithAnswerFn h p, u + calls h p) := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [calls, fixedRun_pure]
  | query_bind q k ih =>
    rw [liftM_bind, evalWithAnswerFn_bind]
    change (fixedRun h ((liftM (World.query (.inr q)) : OracleComp World _) >>= _)).run u =
      pure (_, u + (1 + calls h (k (h q))))
    rw [fixedRun_query]
    change (pure (h q) >>= _) = _
    rw [pure_bind, ih]
    simp only [hashCost, Nat.add_assoc]
    rfl

/-- Continuations with smaller cost dominate their counterparts on the same
    logical answer, with free coins coupled. -/
def Dominates {α : Type} (machine ideal : StateT Nat ProbComp α) : Prop :=
  ∀ (u v : Nat), v ≤ u → ∀ (km ki : α × Nat → ProbComp Bool),
    (∀ x i j, j ≤ i → Pr[= true | km (x, i)] ≤ Pr[= true | ki (x, j)]) →
    Pr[= true | machine.run u >>= km] ≤ Pr[= true | ideal.run v >>= ki]

theorem pure_dom {α : Type} (x : α) : Dominates (pure x) (pure x) := by
  intro u v huv km ki hcont
  simpa only [StateT.run_pure, pure_bind] using hcont x u v huv

theorem bind_dom {α β : Type} {p q : StateT Nat ProbComp α}
    {f g : α → StateT Nat ProbComp β}
    (head : Dominates p q) (tail : ∀ x, Dominates (f x) (g x)) :
    Dominates (p >>= f) (q >>= g) := by
  intro u v huv km ki hcont
  simp only [StateT.run_bind, bind_assoc]
  apply head u v huv
  intro x i j hji
  exact tail x i j hji km ki hcont

theorem map_dom {α β : Type} (f : α → β) {p q : StateT Nat ProbComp α}
    (le : Dominates p q) :
    Dominates (f <$> p) (f <$> q) := by
  simp only [map_eq_pure_bind]
  exact bind_dom le (fun x => pure_dom (f x))

theorem fixedRun_dom {α : Type} (h : Hash) (p : OracleComp World α) :
    Dominates (fixedRun h p) (fixedRun h p) := by
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [fixedRun_pure] using pure_dom x
  | query_bind q k ih =>
    intro u v huv km ki hcont
    simp only [fixedRun_query, bind_assoc, probOutput_bind_eq_tsum]
    apply ENNReal.tsum_le_tsum
    intro a
    apply mul_le_mul' le_rfl
    simpa only [probOutput_bind_eq_tsum] using
      ih a (u + hashCost q) (v + hashCost q) (Nat.add_le_add_right huv _) km ki hcont

/-- Explicit fixed-hash results and their lower bounds on raw call counts. -/
abbrev Entries (sizes : Sizes) :=
  ∀ p, Input sizes p → Option (Output sizes p) × Nat

def entry {sizes : Sizes} (e : Entries sizes) (p : Program) (i : Input sizes p) :
    StateT Nat ProbComp (Option (Output sizes p)) :=
  fun u => pure ((e p i).1, u + (e p i).2)

theorem entry_run {sizes : Sizes} (e : Entries sizes) (p : Program) (i : Input sizes p) (u : Nat) :
    (entry e p i).run u = pure ((e p i).1, u + (e p i).2) := rfl

def EntryRefines (h : Hash) (sub : Submission) (e : Entries sub.sizes) : Prop :=
  ∀ p (i : Input sub.sizes p),
    (evalWithAnswerFn h (sub.run p i)).output = (e p i).1 ∧
      (e p i).2 ≤ calls h (sub.run p i)

theorem entry_dom (h : Hash) (sub : Submission) (e : Entries sub.sizes)
    (refines : EntryRefines h sub e) (p : Program) (i : Input sub.sizes p) :
    Dominates (RunResult.output <$> fixedRun h (liftM (sub.run p i))) (entry e p i) := by
  intro u v huv km ki hcont
  obtain ⟨hout, hcost⟩ := refines p i
  simp only [StateT.run_map, fixedRun_lift, map_pure, pure_bind, hout]
  exact hcont _ _ _ (Nat.add_le_add huv hcost)

attribute [local irreducible] Submission.run

private abbrev machineHandlers (sub : Submission) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sub.sizes) (OracleComp World)) + sub.signingOracle sk

private def specHandlers {sizes : Sizes} (h : Hash) (e : Entries sizes) (sk : SecretKey) :
    QueryImpl (World + SigningSpec sizes) (WriterT (SigningLog sizes) (StateT Nat ProbComp)) :=
  (fun q : World.Domain =>
    liftM (fixedRun h (liftM (World.query q) : OracleComp World (World.Range q)))) +
    QueryImpl.withLogging (fun msg => entry e .sign (sk, msg))

private theorem logging_run {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (so : QueryImpl spec m) (q : spec.Domain) :
    (QueryImpl.withLogging so q).run =
      (fun answer => (answer, [⟨q, answer⟩])) <$> so q := by
  have liftRun (x : m (spec.Range q)) :
      (liftM x : WriterT (QueryLog spec) m _).run =
        (fun answer => (answer, [])) <$> x := rfl
  rw [QueryImpl.withLogging_apply, WriterT.run_bind, liftRun]
  simp only [WriterT.run_bind, WriterT.run_tell, WriterT.run_pure,
    map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

private theorem signing_run (sub : Submission) (sk : SecretKey) (msg : Message) :
    (sub.signingOracle sk msg).run =
      (fun r : RunResult (Bytes sub.sizes.signature) => (r.output, [⟨msg, r.output⟩])) <$>
        (liftM (sub.run .sign (sk, msg)) : OracleComp World _) := by
  unfold Submission.signingOracle
  rw [logging_run]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

private theorem handler_dom (h : Hash) (sub : Submission) (e : Entries sub.sizes)
    (refines : EntryRefines h sub e) (sk : SecretKey) (q : (World + SigningSpec sub.sizes).Domain) :
    Dominates (fixedRun h ((machineHandlers sub sk q).run)) ((specHandlers h e sk q).run) := by
  cases q with
  | inl w =>
    let prog : OracleComp World (World.Range w) := liftM (World.query w)
    change Dominates
      (fixedRun h ((liftM prog : WriterT (SigningLog sub.sizes) (OracleComp World) _).run))
      ((liftM (fixedRun h prog) : WriterT (SigningLog sub.sizes) (StateT Nat ProbComp) _).run)
    change Dominates (fixedRun h ((fun x => (x, ([] : SigningLog sub.sizes))) <$> prog))
      ((fun x => (x, ([] : SigningLog sub.sizes))) <$> fixedRun h prog)
    rw [fixedRun_map]
    exact map_dom _ (fixedRun_dom _ _)
  | inr m =>
    change Dominates (fixedRun h ((sub.signingOracle sk m).run))
      ((QueryImpl.withLogging (spec := SigningSpec sub.sizes) (fun x => entry e .sign (sk, x)) m).run)
    rw [signing_run, logging_run, fixedRun_map]
    let log := fun sig : Option (Bytes sub.sizes.signature) => (sig, ([⟨m, sig⟩] : SigningLog sub.sizes))
    change Dominates ((log ∘ RunResult.output) <$> fixedRun h (liftM (sub.run .sign (sk, m))))
      (log <$> entry e .sign (sk, m))
    let run : StateT Nat ProbComp (RunResult (Output sub.sizes .sign)) :=
      fixedRun h (liftM (sub.run .sign (sk, m)))
    have eq : (log <$> (RunResult.output <$> run)) = ((log ∘ RunResult.output) <$> run) := by
      rw [Functor.map_map]
      rfl
    exact eq ▸ map_dom log (entry_dom h sub e refines .sign (sk, m))

theorem interact_dom (h : Hash) (sub : Submission) (e : Entries sub.sizes)
    (refines : EntryRefines h sub e) (sk : SecretKey) {α : Type}
    (p : OracleComp (World + SigningSpec sub.sizes) α) :
    Dominates (fixedRun h ((simulateQ (machineHandlers sub sk) p).run))
      ((simulateQ (specHandlers h e sk) p).run) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    simp only [simulateQ_pure, WriterT.run_pure, fixedRun_pure]
    exact pure_dom _
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, fixedRun_bind]
    apply bind_dom (handler_dom h sub e refines sk q)
    rintro ⟨x, log⟩
    rw [fixedRun_map]
    exact map_dom _ (ih x)

def specGameWithKey {sizes : Sizes} (h : Hash) (e : Entries sizes) (a : Adversary sizes)
    (sk : SecretKey) :
    StateT Nat ProbComp Bool := do
  let some pk ← entry e .keygen sk | return false
  let (final, log) ← (simulateQ (specHandlers h e sk) (a pk)).run
  let some f := final | return false
  let result ← entry e .verify (f.message, pk, f.signature)
  return decide log.WithinLifetime && (result.isSome && decide (¬ log.Contains f.message f.signature))

def specGame {sizes : Sizes} (h : Hash) (e : Entries sizes) (a : Adversary sizes) :
    StateT Nat ProbComp Bool := do
  let sk ← fixedRun h (liftM ($ᵗ SecretKey : ProbComp SecretKey))
  specGameWithKey h e a sk

private theorem fixedRun_coins {α : Type} (h : Hash) (p : ProbComp α) (u : Nat) :
    (fixedRun h (liftM p)).run u = (fun x => (x, u)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    rw [liftM_bind]
    change (fixedRun h ((liftM (World.query (.inl q)) : OracleComp World _) >>= _)).run u = _
    rw [fixedRun_query, map_bind]
    exact bind_congr fun v => ih v

theorem specGame_run_key {sizes : Sizes} (h : Hash) (e : Entries sizes)
    (a : Adversary sizes) (u : Nat) :
    (specGame h e a).run u =
      ($ᵗ SecretKey) >>= fun sk => (specGameWithKey h e a sk).run u := by
  simp only [specGame, StateT.run_bind, fixedRun_coins, bind_map_left]

private def CostMonotone {α : Type} (p : StateT Nat ProbComp α) : Prop :=
  ∀ u z, z ∈ support (p.run u) → u ≤ z.2

private theorem cost_pure {α : Type} (x : α) : CostMonotone (pure x) := by
  intro u z hz
  simp only [StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  exact le_rfl

private theorem cost_bind {α β : Type} {p : StateT Nat ProbComp α} {k : α → StateT Nat ProbComp β}
    (head : CostMonotone p) (tail : ∀ x, CostMonotone (k x)) : CostMonotone (p >>= k) := by
  intro u z hz
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨step, hs, hz⟩ := hz
  exact (head u step hs).trans (tail step.1 step.2 z hz)

private theorem cost_fixedRun {α : Type} (h : Hash) (p : OracleComp World α) :
    CostMonotone (fixedRun h p) := by
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [fixedRun_pure] using cost_pure x
  | query_bind q k ih =>
    intro u z hz
    rw [fixedRun_query, mem_support_bind_iff] at hz
    obtain ⟨x, _, tail⟩ := hz
    exact (Nat.le_add_right _ _).trans (ih x _ _ tail)

private theorem cost_entry {sizes : Sizes} (e : Entries sizes) (p : Program) (i : Input sizes p) :
    CostMonotone (entry e p i) := by
  intro u z hz
  rw [entry_run, mem_support_pure_iff] at hz
  subst z
  exact Nat.le_add_right _ _

private theorem cost_map {α β : Type} (f : α → β) {p : StateT Nat ProbComp α}
    (head : CostMonotone p) : CostMonotone (f <$> p) := by
  rw [map_eq_pure_bind]
  exact cost_bind head (fun x => cost_pure (f x))

private theorem cost_interact {sizes : Sizes} (h : Hash) (e : Entries sizes) (sk : SecretKey)
    {α : Type} (p : OracleComp (World + SigningSpec sizes) α) :
    CostMonotone ((simulateQ (specHandlers h e sk) p).run) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    simpa only [simulateQ_pure, WriterT.run_pure] using cost_pure (x, (∅ : SigningLog sizes))
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    apply cost_bind
    · cases q with
      | inl w =>
        change CostMonotone ((fun x => (x, ([] : SigningLog sizes))) <$>
          fixedRun h (liftM (World.query w) : OracleComp World (World.Range w)))
        exact cost_map _ (cost_fixedRun h _)
      | inr m =>
        change CostMonotone ((QueryImpl.withLogging (spec := SigningSpec sizes)
          (fun x => entry e .sign (sk, x)) m).run)
        rw [logging_run]
        exact cost_map _ (cost_entry e .sign (sk, m))
    · rintro ⟨x, log⟩
      exact cost_map _ (ih x)

theorem specGame_keygen_cost {sizes : Sizes} (h : Hash) (e : Entries sizes) (a : Adversary sizes)
    (minimum : Nat) (keygen : ∀ sk, minimum ≤ (e .keygen sk).2)
    (z : Bool × Nat) (hz : z ∈ support ((specGame h e a).run 0)) :
    minimum ≤ z.2 := by
  simp only [specGame, specGameWithKey, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨sk, u⟩, _, ⟨⟨pk, v⟩, hkey, tail⟩⟩ := hz
  rw [entry_run, mem_support_pure_iff] at hkey
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkey
  have spend : u + (e .keygen sk).2 ≤ z.2 := by
    cases hpk : (e .keygen sk).1 with
    | none => exact cost_pure false _ _ (by simpa only [hpk] using tail)
    | some pk =>
      refine cost_bind (cost_interact h e sk (a pk)) (fun x => ?_) _ _ (by simpa only [hpk] using tail)
      rcases x with ⟨_ | f, log⟩
      · exact cost_pure false
      · exact cost_bind (cost_entry e .verify (f.message, pk, f.signature)) (fun x => cost_pure _)
  exact (keygen sk).trans ((Nat.le_add_left _ _).trans spend)

attribute [local irreducible] fixedRun entry

private def finalMachine (sub : Submission) (pk : PublicKey)
    (x : Option (Forgery sub.sizes) × SigningLog sub.sizes) : OracleComp World Bool := do
  let some f := x.1 | return false
  let forged ← liftM (sub.checkForgery pk x.2 f)
  return decide x.2.WithinLifetime && forged

private def finalIdeal {sizes : Sizes} (e : Entries sizes) (pk : PublicKey)
    (x : Option (Forgery sizes) × SigningLog sizes) : StateT Nat ProbComp Bool := do
  let some f := x.1 | return false
  let result ← entry e .verify (f.message, pk, f.signature)
  return decide x.2.WithinLifetime &&
    (result.isSome && decide (¬ x.2.Contains f.message f.signature))

private theorem final_dom (h : Hash) (sub : Submission) (e : Entries sub.sizes)
    (refines : EntryRefines h sub e) (pk : PublicKey)
    (x : Option (Forgery sub.sizes) × SigningLog sub.sizes) :
    Dominates (fixedRun h (finalMachine sub pk x)) (finalIdeal e pk x) := by
  rcases x with ⟨(_ | ⟨msg, sig⟩), log⟩
  · simp only [finalMachine, finalIdeal, fixedRun_pure]
    exact pure_dom false
  · intro u v huv km ki hcont
    simp only [finalMachine, finalIdeal, Submission.checkForgery,
      liftM_bind, liftM_pure, bind_assoc, pure_bind, fixedRun_bind, fixedRun_pure,
      StateT.run_bind, StateT.run_pure, fixedRun_lift, entry_run]
    obtain ⟨out, cost⟩ := refines .verify (msg, pk, sig)
    simp only [out]
    exact hcont _ _ _ (Nat.add_le_add huv cost)

private theorem post_keygen (h : Hash) (sub : Submission) (e : Entries sub.sizes)
    (refines : EntryRefines h sub e) (a : Adversary sub.sizes) (sk : SecretKey) (pk : PublicKey) :
    Dominates (fixedRun h (sub.interact sk a pk >>= finalMachine sub pk))
      (((simulateQ (specHandlers h e sk) (a pk)).run) >>= finalIdeal e pk) := by
  rw [fixedRun_bind]
  exact bind_dom (interact_dom h sub e refines sk (a pk)) (final_dom h sub e refines pk)

theorem game_dom (h : Hash) (sub : Submission) (e : Entries sub.sizes)
    (refines : EntryRefines h sub e) (a : Adversary sub.sizes) :
    Dominates (fixedRun h (sub.game a)) (specGame h e a) := by
  unfold Submission.game specGame specGameWithKey
  rw [fixedRun_bind]
  apply bind_dom (fixedRun_dom h _)
  intro sk
  rw [fixedRun_bind]
  intro u v huv km ki hcont
  simp only [StateT.run_bind, fixedRun_lift, entry_run, pure_bind]
  obtain ⟨hout, hcost⟩ := refines .keygen sk
  have hc := Nat.add_le_add huv hcost
  erw [← hout]
  cases hpk : (evalWithAnswerFn h (sub.run .keygen sk)).output with
  | none =>
    rw [fixedRun_pure]
    exact hcont _ _ _ hc
  | some pk =>
    exact post_keygen h sub e refines a sk pk _ _ hc km ki hcont

theorem budget {α : Type} {p q : StateT Nat ProbComp α} (le : Dominates p q)
    (win : α → Prop) (Q : Nat) :
    Pr[fun r => win r.1 ∧ r.2 ≤ Q | p.run 0] ≤ Pr[fun r => win r.1 ∧ r.2 ≤ Q | q.run 0] := by
  classical
  let done : α × Nat → ProbComp Bool := fun r => pure (decide (win r.1 ∧ r.2 ≤ Q))
  have contin (x : α) (i j : Nat) (hji : j ≤ i) :
      Pr[= true | done (x, i)] ≤ Pr[= true | done (x, j)] := by
    by_cases hx : win x ∧ i ≤ Q
    · have hx' : win x ∧ j ≤ Q := ⟨hx.1, hji.trans hx.2⟩
      simp [done, hx, hx']
    · simp [done, hx]
  have hr := le 0 0 le_rfl done done contin
  have proj (r : ProbComp (α × Nat)) :
      Pr[= true | r >>= done] = Pr[fun z => win z.1 ∧ z.2 ≤ Q | r] := by
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr
    intro x
    by_cases hx : win x.1 ∧ x.2 ≤ Q <;> simp [done, hx]
  simpa only [proj] using hr

noncomputable def idealExperiment (sub : Submission) (e : Hash → Entries sub.sizes)
    (a : Adversary sub.sizes) (extra : Finset Query) : ProbComp (Bool × Nat) :=
  let D := footprint (count (sub.game a) 0) ∪ extra
  tableDraw D >>= fun g =>
    let h := extend D ∅ g
    (specGame h (e h) a).run 0

/-- The measured machine win event is dominated by the fixed-answer ideal game
    with the specified costs and a shared uniformly sampled finite table. -/
theorem idealExperiment_dom (sub : Submission) (e : Hash → Entries sub.sizes)
    (refines : ∀ h, EntryRefines h sub (e h)) (a : Adversary sub.sizes)
    (extra : Finset Query) (Q : Nat) :
    Pr[fun z => z.1 = true ∧ z.2 ≤ Q | sub.securityExperiment a] ≤
      Pr[fun z => z.1 = true ∧ z.2 ≤ Q | idealExperiment sub e a extra] := by
  let D := footprint (count (sub.game a) 0) ∪ extra
  rw [Submission.securityExperiment, ← probEvent_evalSPMF,
    counted_eager (sub.game a) D Finset.subset_union_left, probEvent_evalSPMF]
  simp only [idealExperiment, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro g
  let h : Hash := extend D ∅ g
  have hb := budget (game_dom h sub (e h) (refines h) a) (fun won => won = true) Q
  unfold fixedRun at hb
  exact hb

end ShrincsGolfCandidate.F5_2871.SecTransfer

namespace ShrincsGolfCandidate.F5_2871.SecPlanting

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option backward.isDefEq.respectTransparency false

abbrev Words (D : Type) := D → BitVec 256

/-- A programmed request is chosen using only lower-ranked labels. Its
address identifies its output label even across different assignments.
An absent request leaves the label in the auxiliary table. -/
structure Circuit (D R : Type) where
  rank : D → Nat
  request : Words D → D → Option R
  causal : ∀ (g g' : Words D) (d : D),
    (∀ e, rank e < rank d → g e = g' e) → request g d = request g' d
  unique : ∀ {g g' d e r}, request g d = some r → request g' e = some r → d = e

namespace Circuit

variable {D R : Type} (C : Circuit D R)

private def addressed [DecidableEq D] (address : R → D) (rank : D → Nat)
    (wire : Words D → D → Option R) (g : Words D) (d : D) : Option R :=
  let earlier : Words D := fun e => if rank e < rank d then g e else 0
  (wire earlier d).filter (fun r => decide (address r = d))

private theorem addressed_at [DecidableEq D] (address : R → D) (rank : D → Nat)
    (wire : Words D → D → Option R) (g : Words D) (d : D) {r : R}
    (eq : addressed address rank wire g d = some r) : address r = d := by
  unfold addressed at eq
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp eq).2

/-- Use the request's public address as the label index. The address
check rules out overlap, and only earlier labels enter request generation. -/
def ofAddresses [DecidableEq D] (address : R → D) (rank : D → Nat)
    (wire : Words D → D → Option R) : Circuit D R where
  rank := rank
  request := addressed address rank wire
  causal := by
    intro g g' d eq
    have he : (fun e => if rank e < rank d then g e else 0) =
        (fun e => if rank e < rank d then g' e else 0) := by
      funext e
      by_cases hl : rank e < rank d
      · simp only [if_pos hl, eq e hl]
      · simp only [if_neg hl]
    unfold addressed
    rw [he]
  unique := by
    intro g g' d e r hd he
    exact (addressed_at address rank wire g d hd).symm.trans
      (addressed_at address rank wire g' e he)

theorem request_ofAddresses [DecidableEq D] (address : R → D) (rank : D → Nat)
    (wire : Words D → D → Option R) (g : Words D) (d : D) {r : R}
    (hw : wire (fun e => if rank e < rank d then g e else 0) d = some r)
    (hd : address r = d) : (ofAddresses address rank wire).request g d = some r := by
  simp only [ofAddresses, addressed, hw, Option.filter_some, hd, decide_true, if_true]

noncomputable def site (g : Words D) (r : R) : Option D := by
  classical
  exact if h : ∃ d, C.request g d = some r then some (Classical.choose h) else none

private theorem site_some {g : Words D} {r : R} {d : D} :
    C.site g r = some d ↔ C.request g d = some r := by
  classical
  unfold site
  split
  · rename_i h
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact Classical.choose_spec h
    · intro hd
      exact congrArg some (C.unique (Classical.choose_spec h) hd)
  · rename_i h
    constructor
    · intro he
      cases he
    · intro hd
      exact (h ⟨d, hd⟩).elim

/-- Send the planted label to its chosen request and keep each residual
reply at every other request. -/
noncomputable def overlay (g : Words D) (base : Words R) : Words R :=
  fun r => (C.site g r).elim (base r) g

def displaced (g : Words D) (base : Words R) : Words D :=
  fun d => (C.request g d).elim (g d) base

theorem overlay_at {g : Words D} {base : Words R} {d : D} {r : R}
    (hr : C.request g d = some r) : C.overlay g base r = g d := by
  simp only [overlay, (C.site_some).mpr hr, Option.elim_some]

theorem extend_at (E : Finset Query) (C : Circuit D E) {g : Words D} {base : Words E}
    {d : D} {r : E} (hr : C.request g d = some r) :
    SecTransfer.extend E ∅ (C.overlay g base) r.val = g d := by
  simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos r.2]
  exact C.overlay_at hr

/-- Two disjoint sets of requests can be programmed with one table. -/
def sum {S : Type} (C : Circuit D R) (F : Circuit S R)
    (disjoint : ∀ g v d e r, C.request g d = some r → F.request v e = some r → False) :
    Circuit (D ⊕ S) R where
  rank := Sum.elim C.rank F.rank
  request := fun g => Sum.elim (C.request (g ∘ Sum.inl)) (F.request (g ∘ Sum.inr))
  causal := by
    rintro g g' (d | e) eq
    · exact C.causal _ _ d fun i hi => eq (.inl i) hi
    · exact F.causal _ _ e fun i hi => eq (.inr i) hi
  unique := by
    rintro g g' (d | d) (e | e) r hd he
    · exact congrArg Sum.inl (C.unique hd he)
    · exact (disjoint _ _ d e r hd he).elim
    · exact (disjoint _ _ e d r he hd).elim
    · exact congrArg Sum.inr (F.unique hd he)

theorem overlay_off {g : Words D} {base : Words R} {r : R}
    (hr : ∀ d, C.request g d ≠ some r) : C.overlay g base r = base r := by
  cases hs : C.site g r with
  | none => simp only [overlay, hs, Option.elim_none]
  | some d => exact (hr d ((C.site_some).mp hs)).elim

theorem overlay_congr_at {g : Words D} {left right : Words R} {r : R}
    (eq : left r = right r) : C.overlay g left r = C.overlay g right r := by
  simp only [overlay, eq]

theorem overlay_comm {S : Type} (F : Circuit S R) (g : Words D) (v : Words S)
    (base : Words R)
    (disjoint : ∀ i j r, C.request g i = some r → F.request v j = some r → False) :
    F.overlay v (C.overlay g base) = C.overlay g (F.overlay v base) := by
  funext r
  by_cases hit : ∃ i, C.request g i = some r
  · obtain ⟨i, hi⟩ := hit
    rw [F.overlay_off (fun j hj => disjoint i j r hi hj), C.overlay_at hi, C.overlay_at hi]
  · rw [C.overlay_off (fun i hi => hit ⟨i, hi⟩)]
    exact F.overlay_congr_at (C.overlay_off (fun i hi => hit ⟨i, hi⟩))

private def recoverStep (h : Words R) (aux : Words D) (d : D)
    (previous : ∀ e, C.rank e < C.rank d → BitVec 256) : BitVec 256 :=
  let g : Words D := fun e => if hl : C.rank e < C.rank d then previous e hl else 0
  (C.request g d).elim (aux d) h

/-- Read the labels back from the programmed hash in dependency order. -/
def recover (h : Words R) (aux : Words D) : Words D :=
  (measure C.rank).wf.fix (C.recoverStep h aux)

private theorem recover_eq (h : Words R) (aux : Words D) (d : D) :
    C.recover h aux d = (C.request (C.recover h aux) d).elim (aux d) h := by
  conv_lhs => rw [recover, WellFounded.fix_eq]
  let g : Words D := fun e => if C.rank e < C.rank d then C.recover h aux e else 0
  change (C.request g d).elim (aux d) h = _
  have hr : C.request g d = C.request (C.recover h aux) d :=
    C.causal _ _ _ (fun e he => if_pos he)
  rw [hr]

private theorem recover_overlay (g : Words D) (base : Words R) :
    C.recover (C.overlay g base) (C.displaced g base) = g := by
  funext d
  induction d using (measure C.rank).wf.induction with
  | h d ih =>
    rw [C.recover_eq, C.causal _ g d (fun e he => ih e he)]
    cases hd : C.request g d with
    | none => simp only [displaced, hd, Option.elim_none]
    | some r => exact C.overlay_at hd

noncomputable def restore (g : Words D) (h : Words R) (aux : Words D) : Words R :=
  fun r => (C.site g r).elim (h r) aux

/-- Swapping a cell with the canonical request preserves the uniform law.
The auxiliary output keeps the displaced answer, making the map reversible
even when the request depends on earlier swaps. -/
noncomputable def shuffle : (Words D × Words R) ≃ (Words R × Words D) where
  toFun x := (C.overlay x.1 x.2, C.displaced x.1 x.2)
  invFun x :=
    let g := C.recover x.1 x.2
    (g, C.restore g x.1 x.2)
  left_inv := by
    rintro ⟨g, base⟩
    change (C.recover (C.overlay g base) (C.displaced g base), _) = (g, base)
    rw [C.recover_overlay]
    congr 1
    funext r
    simp only [restore, overlay]
    cases hs : C.site g r with
    | none => rfl
    | some d => simp only [Option.elim_some, displaced, (C.site_some).mp hs]
  right_inv := by
    rintro ⟨h, aux⟩
    let g := C.recover h aux
    change (C.overlay g (C.restore g h aux), C.displaced g (C.restore g h aux)) = (h, aux)
    apply Prod.ext
    · funext r
      cases hs : C.site g r with
      | none => simp only [overlay, restore, hs, Option.elim_none]
      | some d =>
        have hd := (C.site_some).mp hs
        have hg := C.recover_eq h aux d
        change g d = (C.request g d).elim (aux d) h at hg
        simpa only [overlay, hs, Option.elim_some, hd] using hg
    · funext d
      have hg := C.recover_eq h aux d
      change g d = (C.request g d).elim (aux d) h at hg
      cases hd : C.request g d with
      | none => simpa only [displaced, hd, Option.elim_none] using hg
      | some r => simp only [displaced, hd, Option.elim_some, restore, (C.site_some).mpr hd]

theorem shuffle_uniform [SampleableType (Words D × Words R)] [SampleableType (Words R × Words D)] :
    𝒮[C.shuffle <$> ($ᵗ (Words D × Words R))] = 𝒮[$ᵗ (Words R × Words D)] :=
  evalSPMF_map_bijective_uniform_cross _ C.shuffle C.shuffle.bijective

theorem overlay_uniform [SampleableType (Words D)] [SampleableType (Words R)] :
    𝒮[(fun x : Words D × Words R => C.overlay x.1 x.2) <$> ($ᵗ (Words D × Words R))] =
      𝒮[$ᵗ Words R] := by
  calc
    _ = 𝒮[Prod.fst <$> (C.shuffle <$> ($ᵗ (Words D × Words R)))] := by
      simp only [Functor.map_map]
      rfl
    _ = 𝒮[Prod.fst <$> ($ᵗ (Words R × Words D))] := by
      simp only [evalSPMF_map, C.shuffle_uniform]
    _ = _ := evalSPMF_map_fst_uniformSample_prod

theorem overlay_bind [SampleableType (Words D)] [SampleableType (Words R)]
    {α : Type} (k : Words R → ProbComp α) :
    𝒮[(($ᵗ Words R) >>= k)] = 𝒮[(($ᵗ (Words D × Words R)) >>=
      fun pair => k (C.overlay pair.1 pair.2))] := by
  conv_rhs => rw [← bind_map_left]
  rw [evalSPMF_bind, evalSPMF_bind, C.overlay_uniform]

theorem uniform_product (A B : Type) [Fintype A] [Fintype B]
    [SampleableType A] [SampleableType B] :
    𝒮[($ᵗ (A × B))] =
      𝒮[(do let a ← $ᵗ A; let b ← $ᵗ B; pure (a, b) : ProbComp (A × B))] := by
  classical
  apply evalSPMF_ext_iff.mpr
  rintro ⟨a, b⟩
  have inv (n m : Nat) : ((n : ENNReal) * (m : ENNReal))⁻¹ =
      (n : ENNReal)⁻¹ * (m : ENNReal)⁻¹ :=
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top m)) (Or.inl (ENNReal.natCast_ne_top n))
  rw [probOutput_uniformSample, Fintype.card_prod, Nat.cast_mul, inv,
    probOutput_bind_eq_tsum, tsum_eq_single a]
  · rw [probOutput_bind_eq_tsum, tsum_eq_single b]
    · simp [probOutput_uniformSample, probOutput_pure]
    · intro b' h
      simp [probOutput_pure, h.symm]
  · intro a' h
    rw [probOutput_bind_eq_tsum]
    simp [probOutput_pure, h.symm]

theorem overlay_draw_bind [Fintype D] [Fintype R]
    [SampleableType (Words D)] [SampleableType (Words R)]
    {α : Type} (k : Words R → ProbComp α) :
    𝒮[(($ᵗ Words R) >>= k)] = 𝒮[(do
      let g ← $ᵗ Words D
      let base ← $ᵗ Words R
      k (C.overlay g base))] := by
  classical
  rw [C.overlay_bind k, evalSPMF_bind, evalSPMF_bind, uniform_product,
    evalSPMF_bind, bind_assoc]
  simp only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind]

end Circuit

/-- Every R2a structured hash input (at most 7 blocks: the layer-3 compress) fits in this finite part of the shared
oracle. The adversary's footprint can also contain longer queries. -/
noncomputable def structuredQueries : Finset Query :=
  Finset.univ.image (fun q : (n : Fin 7) × Bytes (64 * (n.val + 1)) => ⟨q.1.val, q.2⟩)

theorem mem_structuredQueries (q : Query) :
    q ∈ structuredQueries ↔ q.1 < 7 := by
  obtain ⟨n, w⟩ := q
  simp only [structuredQueries, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, _⟩, eq⟩
    have hn : k.val = n := congrArg Sigma.fst eq
    exact hn ▸ k.isLt
  · intro hn
    exact ⟨⟨⟨n, hn⟩, w⟩, rfl⟩

end ShrincsGolfCandidate.F5_2871.SecPlanting
