import ShrincsGolfCandidate.F5_2871.SecFinishTransfer

/-!
# F5_2871 WOTS Collision Potential Charge, Fixed-Table Replay, and Terminal Security Hook

Completes the penultimate security bridge:
- `splitFootprint`, `splitResidual`, `runTracked`, `splitBlind`: splitting residual sampling across
  an `OracleComp` step.
- `wotsPotential` / `observedWots_charge`: charging cached WOTS digest collisions to the public
  query trace at rate `wotsRate q` (`Rates.rHi` on kind-9 queries).
- `fixedGame_circuit`, `fixedRun_hash`, `fixedGame_verify`, `fixedGame_keygen_logged`,
  `FrameAudit`, `observed_verifier_replay`: replaying an accepting observed run on the planted
  oracle `signedHash` and establishing `TerminalAudit` → `security_of_terminal_audit`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecTransfer

open ShrincsGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

open OracleComp.EvalDist

theorem splitHeadMem {α : Type} (q : Query)
    (k : World.Range (.inr q) → OracleComp World α) :
    q ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  change q ∈ insert q (Finset.univ.biUnion fun v => footprint (k v))
  simp only [Finset.mem_insert, true_or]

open private tail_mem from ShrincsGolfCandidate.F5_2871.SecTransfer in
theorem splitFootprint {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) :
    footprint p ⊆ footprint (p >>= k) ∧
      ∀ x ∈ support p, footprint (k x) ⊆ footprint (p >>= k) := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  induction p using OracleComp.inductionOn with
  | pure x =>
    simp only [pure_bind, footprint, construct_pure, Finset.empty_subset, true_and,
      mem_support_pure_iff]
    rintro y rfl
    exact Finset.Subset.rfl
  | query_bind q f ih =>
    rw [bind_assoc]
    have tails (x : World.Range q) :=
      tail_mem q (fun y => f y >>= k) x
    constructor
    · cases q with
      | inl coin =>
        intro r hr
        change r ∈ Finset.univ.biUnion (fun x => footprint (f x)) at hr
        obtain ⟨x, _, hit⟩ := Finset.mem_biUnion.mp hr
        exact tails x ((ih x).1 hit)
      | inr request =>
        change insert request (Finset.univ.biUnion (fun x => footprint (f x))) ⊆
          insert request (Finset.univ.biUnion (fun x => footprint (f x >>= k)))
        have sub : Finset.univ.biUnion (fun x => footprint (f x)) ⊆
            Finset.univ.biUnion (fun x => footprint (f x >>= k)) := by
          intro r hr
          simp only [Finset.mem_biUnion] at hr ⊢
          obtain ⟨x, mem, hit⟩ := hr
          exact ⟨x, mem, (ih x).1 hit⟩
        exact Finset.insert_subset_insert request sub
    · intro x run
      rw [mem_support_bind_iff] at run
      obtain ⟨y, _, tail⟩ := run
      exact ((ih y).2 x tail).trans (tails y)

end ShrincsGolfCandidate.F5_2871.SecTransfer

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec Wire SecCodec BgsCode Digits
open SecAdvance (Row Active digestQuery install_cache programmedAnswer)
open SecPlantedTransfer Extraction BgsCover
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt)
open SecPlanting (Circuit Words structuredQueries)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

attribute [local irreducible] SecTransfer.footprint SecTransfer.extend

open private tail_mem from ShrincsGolfCandidate.F5_2871.SecTransfer in
theorem splitResidual {α β : Type} (p : OracleComp World α) (E : Finset Query)
    (covers : SecTransfer.footprint p ⊆ E) (memo : QueryCache HashSpec)
    (k : α → Hash → ProbComp β) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let r := SecTransfer.extend E memo words
      simulateQ (SecTransfer.fixed r) p >>= fun x => k x r] =
    𝒮[(simulateQ SecTransfer.shared p).run memo >>= fun x =>
      ($ᵗ Words E) >>= fun words => k x.1 (SecTransfer.extend E x.2 words)] := by
  induction p using OracleComp.inductionOn generalizing memo with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind q f ih =>
    have tails (x : World.Range q) : SecTransfer.footprint (f x) ⊆ E :=
      (tail_mem q f x).trans covers
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    cases q with
    | inl coin =>
      change 𝒮[($ᵗ Words E) >>= fun words => query (spec := unifSpec) coin >>= fun x =>
        simulateQ (SecTransfer.fixed (SecTransfer.extend E memo words)) (f x) >>= fun y =>
          k y (SecTransfer.extend E memo words)] = _
      simp only [SecTransfer.shared, QueryImpl.add_apply_inl, unifFwdImpl, StateT.run]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun x => ih x (tails x) memo
    | inr r =>
      have inside : r ∈ E := by
        apply covers
        apply SecTransfer.splitHeadMem
      simp only [SecTransfer.fixed, pure_bind, SecTransfer.shared, QueryImpl.add_apply_inr]
      rw [SecTransfer.extend_sample_query E memo r inside
        (fun x h => simulateQ (SecTransfer.fixed h) (f x) >>= fun y => k y h)]
      exact evalSPMF_bind_congr' _ fun x => ih x.1 (tails x.1) x.2

open SecFinalTransfer (Tracks worldMonitor)

open private shared_map from ShrincsGolfCandidate.F5_2871.SecFinalTransfer in
theorem runTracked {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (b : BindingState)
    (memo : QueryCache HashSpec) (cache : α → QueryCache HashSpec)
    (tracked : Tracks p (fun x c => c = cache x) memo) :
    (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) p).run b)).run memo =
      (fun x => (x, cache x.1)) <$> ((simulateQ (BlindCore.monitor g) p).run b) := by
  induction p using OracleComp.inductionOn generalizing b memo with
  | pure x =>
    have eq : memo = cache x := tracked
    simp only [simulateQ_pure, StateT.run_pure, map_pure, eq]
  | query_bind q f ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind]
    simp only [Tracks, construct_query_bind] at tracked
    rcases q with (coin | access) | test
    · cases coin with
      | inl n =>
        simp only [worldMonitor, StateT.run, BlindCore.monitor, BlindCore.records,
          BlindCore.observe, bind_map_left, map_bind, simulateQ_map, simulateQ_spec_query,
          StateT.run_map, SecTransfer.shared, QueryImpl.add_apply_inl, unifFwdImpl]
        change (((fun x => ((x, b), memo)) <$> query (spec := unifSpec) n) >>= fun x =>
          (simulateQ SecTransfer.shared ((simulateQ (worldMonitor g) (f x.1.1)).run x.1.2)).run x.2) = _
        rw [bind_map_left]
        exact bind_congr (fun x => ih x b memo (tracked x))
      | inr r =>
        have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inl (.inl (.inr r)))).run b)).run memo =
            (fun x : BitVec 256 × QueryCache HashSpec => ((x.1, b), x.2)) <$>
              (HashSpec.randomOracle r).run memo :=
          shared_map (q := .inr r) (fun x => (x, b)) memo
        rw [step, bind_map_left, randomOracle.run_eq, tracked.1]
        simp only [BlindCore.monitor, BlindCore.records, BlindCore.observe, StateT.run,
          map_bind, bind_map_left, bind_assoc, pure_bind]
        exact bind_congr (fun x => ih x b _ (tracked.2 x))
    · cases access with
      | inl d =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, StateT.run_pure, BlindCore.monitor,
          BlindCore.records, pure_bind]
        exact ih (g d) _ memo (tracked (g d))
      | inr probe =>
        simp only [worldMonitor, StateT.run, simulateQ_pure, StateT.run_pure, BlindCore.monitor,
          BlindCore.records, pure_bind]
        exact ih () _ memo (tracked ())
    · obtain ⟨r, target⟩ := test
      let next (x : BitVec 256) : BindingState :=
        (b.1, b.2 || decide ((BlindCore.resolveTarget g target).Hit x))
      have step : (simulateQ SecTransfer.shared ((worldMonitor g (.inr (r, target))).run b)).run memo =
          (fun x : BitVec 256 × QueryCache HashSpec => ((x.1, next x.1), x.2)) <$>
            (HashSpec.randomOracle r).run memo :=
        shared_map (q := .inr r) (fun x => (x, next x)) memo
      rw [step, bind_map_left, randomOracle.run_eq, tracked.1]
      simp only [BlindCore.monitor, StateT.run, map_bind, bind_map_left, bind_assoc, pure_bind]
      exact bind_congr (fun x => ih x (next x) _ (tracked.2 x))

open private monitorFixed from ShrincsGolfCandidate.F5_2871.SecFinalTransfer in
theorem splitBlind {α β : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (b : BindingState) (E : Finset Query)
    (covers : SecTransfer.footprint ((simulateQ (worldMonitor g) p).run b) ⊆ E)
    (memo : QueryCache HashSpec) (cache : α → QueryCache HashSpec)
    (tracked : Tracks p (fun x c => c = cache x) memo)
    (k : α × BindingState → Hash → ProbComp β) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let r := SecTransfer.extend E memo words
      ((simulateQ (BlindCore.fixedMonitor g r) p).run b) >>= fun x => k x r] =
    𝒮[((simulateQ (BlindCore.monitor g) p).run b) >>= fun x =>
      ($ᵗ Words E) >>= fun words => k x (SecTransfer.extend E (cache x.1) words)] := by
  simp only [← monitorFixed g, splitResidual _ E covers, runTracked g p b memo cache tracked,
    bind_map_left]

def HasWotsThreat (g : BlindCore.Table Address) (r : Hash)
    (cache : QueryCache HashSpec) : Prop :=
  ∃ q, cache q ≠ none ∧ WotsThreat g r q

noncomputable def wotsPotential (g : BlindCore.Table Address) (E : Finset Query)
    (cache : QueryCache HashSpec) : ENNReal :=
  Pr[fun w : Words E => HasWotsThreat g (SecTransfer.extend E cache w) cache | ($ᵗ Words E)]

theorem wotsPotential_empty (g : BlindCore.Table Address) (E : Finset Query) :
    wotsPotential g E ∅ = 0 := by
  apply probEvent_eq_zero_iff.mpr
  rintro w _ ⟨q, cached, _⟩
  exact cached (QueryCache.empty_apply q)

def CacheAgrees (r : Hash) (c : QueryCache HashSpec) : Prop :=
  ∀ q y, c q = some y → y = r q

theorem extend_agrees (E : Finset Query) (c : QueryCache HashSpec) (w : Words E) :
    CacheAgrees (SecTransfer.extend E c w) c := by
  intro q y hit
  rw [SecTransfer.extend, hit, Option.getD_some]

theorem cacheQuery_agrees {r : Hash} {c : QueryCache HashSpec}
    (agree : CacheAgrees r c) (q : Query) : CacheAgrees r (c.cacheQuery q (r q)) := by
  intro p y hit
  by_cases eq : p = q
  · subst p
    rw [QueryCache.cacheQuery_self, Option.some.injEq] at hit
    exact hit.symm
  · rw [QueryCache.cacheQuery_of_ne _ _ eq] at hit
    exact agree p y hit

theorem readSignHash_weak (g : BlindCore.Table Address) (r : Hash)
    (q : Query) (s : SecBlindGame.State Address) (b : BindingState)
    (agree : CacheAgrees r s.cache) :
    let c := if s.cache q = none then s.cache.cacheQuery q (r q) else s.cache
    ((simulateQ (BlindCore.fixedMonitor g r) (readSignHash q s)).run b) =
      pure ((r q, {s with cache := c}), b) := by
  cases cached : s.cache q with
  | none =>
    simp only [readSignHash, cached, if_true, SecBlindGame.readResidual, SecBlindGame.raw,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, BlindCore.fixedMonitor,
      simulateQ_pure, StateT.run_pure, pure_bind]
    rfl
  | some y =>
    simp only [readSignHash, cached, reduceCtorEq, if_false, simulateQ_pure, StateT.run_pure]
    rw [agree q y cached]

theorem readWotsGrind_weak (g : BlindCore.Table Address) (r : Hash)
    (wire : Nat → Query) (l : Fin 4) (target : Nat) (fuel start : Nat) (s : SecBlindGame.State Address)
    (b : BindingState) (agree : CacheAgrees r s.cache) :
    ∃ next : SecBlindGame.State Address,
      ((simulateQ (BlindCore.fixedMonitor g r) (readWotsGrind wire l target fuel start s)).run b) =
        pure (((findCtrAux (WotsTest r wire l target) fuel start).map (fun c => (c, r (wire c))), next), b) ∧
      CacheAgrees r next.cache ∧ CacheExtends s next ∧
      (∀ j, start ≤ j → j < start + fuel →
        (∀ c, findCtrAux (WotsTest r wire l target) fuel start = some c → j ≤ c) →
        next.cache (wire j) = some (r (wire j))) ∧
      ∀ q y, s.cache q = none → next.cache q = some y →
        ∃ j, q = wire j ∧
          ∀ c, findCtrAux (WotsTest r wire l target) fuel start = some c → j ≤ c := by
  induction fuel generalizing start s with
  | zero =>
    refine ⟨s, rfl, agree, fun _ _ h => h, ?_, ?_⟩
    · exact fun _ lo hi _ => (Nat.not_lt_of_ge lo hi).elim
    · intro q y empty saved
      rw [empty] at saved
      cases saved
  | succ fuel ih =>
    let q := wire start
    let next : SecBlindGame.State Address :=
      {s with cache := if s.cache q = none then s.cache.cacheQuery q (r q) else s.cache}
    have step := readSignHash_weak g r q s b agree
    change (simulateQ (BlindCore.fixedMonitor g r) (readSignHash (wire start) s)).run b =
      pure ((r (wire start), next), b) at step
    have keep : CacheExtends s next := by
      intro p y old
      by_cases empty : s.cache q = none
      · have diff : p ≠ q := by rintro rfl; rw [empty] at old; cases old
        simpa only [next, if_pos empty, QueryCache.cacheQuery_of_ne _ _ diff] using old
      · simpa only [next, if_neg empty] using old
    have saved : next.cache q = some (r q) := by
      cases hc : s.cache q with
      | none => simp only [next, hc, if_true, QueryCache.cacheQuery_self]
      | some x => simp only [next, hc, reduceCtorEq, if_false, agree q x hc]
    have other (p : Query) (diff : p ≠ q) : next.cache p = s.cache p := by
      by_cases empty : s.cache q = none
      · simp only [next, if_pos empty, QueryCache.cacheQuery_of_ne _ _ diff]
      · simp only [next, if_neg empty]
    have nextAgree : CacheAgrees r next.cache := by
      by_cases empty : s.cache q = none
      · simpa only [next, if_pos empty] using cacheQuery_agrees agree q
      · simpa only [next, if_neg empty] using agree
    have lower c (found : findCtrAux (WotsTest r wire l target) (fuel + 1) start = some c) :
        start ≤ c := (findCtrAux_some _ _ _ _ found).1
    by_cases accept : WotsTest r wire l target start = true
    · refine ⟨next, ?_, nextAgree, keep, ?_, ?_⟩
      · simp only [readWotsGrind, simulateQ_bind, StateT.run_bind, step, pure_bind,
          ← show WotsTest r wire l target start = wotsAcceptAns l (r (wire start)) target from rfl,
          accept, if_true, findCtrAux, Option.map_some, simulateQ_pure, StateT.run_pure]
      · intro j lo _ within
        have eq := Nat.le_antisymm (within start (by simp only [findCtrAux, accept, if_true])) lo
        rw [eq]
        exact saved
      · intro p y empty hit
        by_cases eq : p = q
        · exact ⟨start, eq, lower⟩
        · rw [other p eq, empty] at hit
          cases hit
    · have stop : findCtrAux (WotsTest r wire l target) (fuel + 1) start =
          findCtrAux (WotsTest r wire l target) fuel (start + 1) := by
        simp only [findCtrAux, if_neg accept]
      obtain ⟨out, ran, sound, extend, read, source⟩ := ih (start + 1) next nextAgree
      refine ⟨out, ?_, sound, keep.trans extend, ?_, ?_⟩
      · simpa only [readWotsGrind, simulateQ_bind, StateT.run_bind, step, pure_bind,
          ← show WotsTest r wire l target start = wotsAcceptAns l (r (wire start)) target from rfl,
          if_neg accept, stop] using ran
      · intro j lo hi within
        by_cases eq : j = start
        · subst j
          exact extend _ _ saved
        · exact read j (by omega) (by omega) (fun c found => within c (stop.trans found))
      · intro p y empty hit
        by_cases eq : p = q
        · exact ⟨start, eq, lower⟩
        · obtain ⟨j, h, within⟩ := source p y ((other p eq).trans empty) hit
          exact ⟨j, h, fun c found => within c (stop.symm.trans found)⟩

theorem exposeSites_weak (g : BlindCore.Table Address) (r : Hash)
    (sites : List Address) (seen : BlindCore.Record Address) (b : BindingState) :
    ∃ b', (simulateQ (BlindCore.fixedMonitor g r) (exposeSites sites seen)).run b =
      pure (installLabels g sites seen, b') := by
  induction sites generalizing seen b with
  | nil =>
    have same : installLabels g [] seen = seen := by
      funext a
      simp [installLabels]
    exact ⟨b, by simp [exposeSites, same]⟩
  | cons a sites ih =>
    have reveal : ((simulateQ (BlindCore.fixedMonitor g r) (SecBlindGame.disclose a)).run b) =
        pure (g a, Function.update b.1 a (some (g a)), b.2) := rfl
    simp only [exposeSites, simulateQ_bind, StateT.run_bind, reveal, pure_bind]
    obtain ⟨b', tail⟩ := ih (Function.update seen a (some (g a)))
      (Function.update b.1 a (some (g a)), b.2)
    exact ⟨b', by rw [tail, installLabels_cons]⟩

theorem openLayer_weak (g : BlindCore.Table Address) (r : Hash) (d : HMsgDecoded)
    (l : Fin 4) (s : SecBlindGame.State Address) (b : BindingState)
    (agree : CacheAgrees r s.cache) :
    ∃ (next : SecBlindGame.State Address) (reply : Option (HtLayerSig l)) (cost : Nat)
      (b' : BindingState),
      ((simulateQ (BlindCore.fixedMonitor g r) (openLayer d l s)).run b) =
        pure ((reply, cost, next), b') ∧
      CacheAgrees r next.cache ∧ SigningCacheStep g r s next ∧
      ∀ c, wotsStop g r d l = some c → ∀ j ≤ c, next.cache (wotsWire g d l j) ≠ none := by
  obtain ⟨b0, exposed⟩ := exposeSites_weak g r (earlySites d l) s.seen b
  let circuit := preparedLayer g d l s
  have wire := input_view g d l s
  have carry := target_view g d l s
  obtain ⟨next, effect, sound, keep, read, source⟩ :=
    readWotsGrind_weak g r (wotsWire g d l) l (tableCarryTarget g d l)
      (htGm l + 1) 0 circuit b0 agree
  have stopView :
      findCtrAux (WotsTest r (wotsWire g d l) l (tableCarryTarget g d l)) (htGm l + 1) 0 =
        wotsStop g r d l := rfl
  rw [stopView] at effect
  have safe : SigningCacheStep g r s next :=
    ⟨keep, fun q y old hit => by
      obtain ⟨j, rfl, within⟩ := source q y old hit
      exact wotsThreat_clear_on_signing_read g r d l j within⟩
  have known c (stop : wotsStop g r d l = some c) j (hj : j ≤ c) :
      next.cache (wotsWire g d l j) ≠ none := by
    have bound := (findCtrAux_some _ _ _ _ stop).2.1
    rw [read j (Nat.zero_le _) (hj.trans_lt bound) (fun k hk =>
      (Option.some.inj (stop.symm.trans hk)) ▸ hj)]
    exact Option.some_ne_none _
  simp only [openLayer, simulateQ_bind, StateT.run_bind, exposed, pure_bind]
  change ∃ (next : SecBlindGame.State Address) (reply : Option (HtLayerSig l)) (cost : Nat)
      (b' : BindingState),
      (((simulateQ (BlindCore.fixedMonitor g r)
        (readWotsGrind (wotsWire (recordTable circuit.seen) d l) l
          (tableCarryTarget (recordTable circuit.seen) d l) (htGm l + 1) 0 circuit)).run b0) >>= _) =
        pure ((reply, cost, next), b') ∧
      CacheAgrees r next.cache ∧ SigningCacheStep g r s next ∧
      ∀ c, wotsStop g r d l = some c → ∀ j ≤ c, next.cache (wotsWire g d l j) ≠ none
  rw [wire, carry, effect, pure_bind]
  cases stop : wotsStop g r d l with
  | none =>
    exact ⟨next, none, htGm l + 1, b0, rfl, sound, safe, fun _ h => by cases h⟩
  | some c =>
    let ans := r (wotsWire g d l c)
    obtain ⟨b', opened⟩ := exposeSites_weak g r (layerOpens d l ans) next.seen b0
    let after := installLabels g (layerOpens d l ans) next.seen
    refine ⟨{next with seen := after},
      some (layerReceipt (recordTable after) d l c ans), c + 1, b', ?_, sound, safe, ?_⟩
    · simp only [Option.map_some, simulateQ_bind, StateT.run_bind, opened, pure_bind,
        simulateQ_pure, StateT.run_pure, ans, after]
    · intro k found
      exact known k (stop.trans found)

theorem openSign_weak (g : BlindCore.Table Address) (r : Hash) (row : Row)
    (s : SecBlindGame.State Address) (b : BindingState) (agree : CacheAgrees r s.cache)
    (x : (Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address) × BindingState)
    (ran : x ∈ support ((simulateQ (BlindCore.fixedMonitor g r) ((openSign tgt) row s)).run b)) :
    SigningCacheStep g r s x.1.2.2 := by
  cases stop : (SecAdvance.stop tgt) row with
  | none =>
    simp only [openSign, stop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
    subst x
    exact SigningCacheStep.refl g r s
  | some c =>
    let d := decodeHMsg (row.2 (Fin.ofNat _ c))
    obtain ⟨s0, l0, _, b0, step0, sound0, safe0, _⟩ := openLayer_weak g r d 0 s b agree
    simp only [openSign, stop, ← show d = decodeHMsg (row.2 (Fin.ofNat _ c)) from rfl,
      simulateQ_bind, StateT.run_bind, step0, pure_bind] at ran
    cases l0 with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
      subst x
      exact safe0
    | some l0 =>
      obtain ⟨s1, l1, _, b1, step1, sound1, safe1, _⟩ := openLayer_weak g r d 1 s0 b0 sound0
      simp only [simulateQ_bind, StateT.run_bind, step1, pure_bind] at ran
      cases l1 with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
        subst x
        exact safe0.trans safe1
      | some l1 =>
        obtain ⟨s2, l2, _, b2, step2, sound2, safe2, _⟩ := openLayer_weak g r d 2 s1 b1 sound1
        simp only [simulateQ_bind, StateT.run_bind, step2, pure_bind] at ran
        cases l2 with
        | none =>
          simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
          subst x
          exact (safe0.trans safe1).trans safe2
        | some l2 =>
          obtain ⟨s3, l3, _, b3, step3, _, safe3, _⟩ := openLayer_weak g r d 3 s2 b2 sound2
          simp only [simulateQ_bind, StateT.run_bind, step3, pure_bind] at ran
          cases l3 with
          | none =>
            simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
            subst x
            exact ((safe0.trans safe1).trans safe2).trans safe3
          | some l3 =>
            simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
              mem_support_bind_iff, mem_support_pure_iff] at ran
            obtain ⟨_, _, rfl⟩ := ran
            exact ((safe0.trans safe1).trans safe2).trans safe3

theorem worldRuns_bind {α β : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α)
    (k : α → OracleComp (BlindCore.Blind Address) β) (b : BindingState) :
    ((simulateQ (worldMonitor g) (p >>= k)).run b) =
      ((simulateQ (worldMonitor g) p).run b) >>= fun x =>
        ((simulateQ (worldMonitor g) (k x.1)).run x.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

theorem worldRuns_support {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (b : BindingState)
    (x : α × BindingState) (run : x ∈ support ((simulateQ (BlindCore.monitor g) p).run b)) :
    x ∈ support ((simulateQ (worldMonitor g) p).run b) := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run ⊢
    exact run
  | query_bind q f ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run ⊢
    obtain ⟨y, head, tail⟩ := run
    refine ⟨y, ?_, ih y.1 y.2 tail⟩
    rcases q with (coin | access) | test
    · cases coin <;> simp only [worldMonitor, BlindCore.monitor, BlindCore.records,
        BlindCore.observe, StateT.run, support_map] at head ⊢ <;>
        obtain ⟨v, _, rfl⟩ := head <;> exact ⟨v, by simp, rfl⟩
    · cases access <;> exact head
    · obtain ⟨q, target⟩ := test
      simp only [worldMonitor, BlindCore.monitor, StateT.run, support_map] at head ⊢
      obtain ⟨v, _, rfl⟩ := head
      exact ⟨v, by simp, rfl⟩

theorem wotsPotential_step {α : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (worldMonitor g) p).run b) ⊆ E)
    (memo : QueryCache HashSpec) (cache : α → QueryCache HashSpec)
    (tracked : Tracks p (fun x c => c = cache x) memo)
    (event : Hash → Prop)
    (step : ∀ w : Words E, let r := SecTransfer.extend E memo w
      ∀ x ∈ support ((simulateQ (BlindCore.fixedMonitor g r) p).run b),
        HasWotsThreat g r (cache x.1) → HasWotsThreat g r memo ∨ event r) :
    expectedValue ((simulateQ (BlindCore.monitor g) p).run b) (fun x =>
      wotsPotential g E (cache x.1)) ≤
      wotsPotential g E memo + Pr[fun w : Words E => event (SecTransfer.extend E memo w) | ($ᵗ Words E)] := by
  classical
  let k (x : α × BindingState) (r : Hash) : ProbComp Bool :=
    pure (decide (HasWotsThreat g r (cache x.1)))
  have law := congrArg (fun law => Pr[(· = true) | law]) (splitBlind g p b E cover memo cache tracked k)
  simp only [probEvent_evalSPMF, probEvent_bind_eq_expectedValue, probEvent_pure, k,
    decide_eq_true_eq, SecCoverage.mean_indicator] at law
  rw [← show _ = expectedValue ((simulateQ (BlindCore.monitor g) p).run b)
    (fun x => wotsPotential g E (cache x.1)) from law]
  refine le_trans ?_ (probEvent_or_le _ _ _)
  rw [← SecCoverage.mean_indicator]
  refine expectedValue_mono _ fun w => ?_
  refine (probEvent_mono (step w)).trans ?_
  rw [probEvent_const]
  split <;> simp

theorem wotsPotential_sign (g : BlindCore.Table Address) (r : Row)
    (s : SecBlindGame.State Address) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (worldMonitor g) ((openSign tgt) r s)).run b) ⊆ E) :
    expectedValue ((simulateQ (BlindCore.monitor g) ((openSign tgt) r s)).run b) (fun x =>
      wotsPotential g E x.1.2.2.cache) ≤ wotsPotential g E s.cache := by
  refine (wotsPotential_step g ((openSign tgt) r s) b E cover s.cache (fun x => x.2.2.cache)
    (openSign_tracks r s) (fun _ => False) ?_).trans_eq ?_
  · intro w h x ran hit
    obtain ⟨q, cached, threat⟩ := hit
    cases before : s.cache q with
    | none =>
      cases after : x.1.2.2.cache q with
      | none => exact (cached after).elim
      | some y =>
        exact ((openSign_weak g h r s b (extend_agrees E s.cache w) x ran).2 q y before after threat).elim
    | some y => exact Or.inl ⟨q, by rw [before]; exact Option.some_ne_none _, threat⟩
  · rw [probEvent_eq_zero_iff.mpr (fun _ _ h => h), add_zero]

theorem request_cache_change (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address) (x : BitVec 256 × SecBlindGame.State Address)
    (ran : x ∈ support (SecBlindGame.request decode hi q s)) :
    x.2.cache = s.cache ∨ (s.cache q = none ∧ x.2.cache = s.cache.cacheQuery q x.1) := by
  have residual (target : Option Address) (empty : s.cache q = none)
      (run : x ∈ support (SecBlindGame.readResidual q target s)) :
      x.2.cache = s.cache ∨ (s.cache q = none ∧ x.2.cache = s.cache.cacheQuery q x.1) := by
    cases target <;> simp only [SecBlindGame.readResidual, mem_support_bind_iff, mem_support_pure_iff] at run <;>
      obtain ⟨_, _, rfl⟩ := run <;> exact Or.inr ⟨empty, rfl⟩
  cases cached : s.cache q with
  | some y =>
    simp only [SecBlindGame.request, cached, mem_support_pure_iff] at ran
    subst x
    exact Or.inl rfl
  | none =>
    cases decoded : decode q with
    | none =>
      simpa only [cached] using residual none cached
        (by simpa only [SecBlindGame.request, cached, decoded] using ran)
    | some f =>
      cases ins : SecBlindGame.inspect s.seen f.inputs with
      | known =>
        simp only [SecBlindGame.request, cached, decoded, ins, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        exact Or.inl rfl
      | different =>
        simpa only [cached] using residual (some f.site) cached
          (by simpa only [SecBlindGame.request, cached, decoded, ins] using ran)
      | guess d y =>
        simp only [SecBlindGame.request, cached, decoded, ins, mem_support_bind_iff] at ran
        obtain ⟨_, _, ran⟩ := ran
        simpa only [cached] using residual (some f.site) cached ran

theorem fixedRuns_support {α : Type} (g : BlindCore.Table Address) (r : Hash)
    (p : OracleComp (BlindCore.Blind Address) α) (b : BindingState)
    (x : α × BindingState) (run : x ∈ support ((simulateQ (BlindCore.fixedMonitor g r) p).run b)) :
    x.1 ∈ support p := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run ⊢
    exact congrArg Prod.fst run
  | query_bind q f ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨y, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨y.1, by simp, ih y.1 y.2 tail⟩

theorem wotsPotential_request (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (q : Query)
    (s : SecBlindGame.State Address) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (worldMonitor g)
      (SecBlindGame.request decode hi q s)).run b) ⊆ E) :
    expectedValue ((simulateQ (BlindCore.monitor g) (SecBlindGame.request decode hi q s)).run b)
      (fun x => wotsPotential g E x.1.2.cache) ≤ wotsPotential g E s.cache + wotsRate q := by
  let event (r : Hash) : Prop := s.cache q = none ∧ WotsThreat g r q
  refine (wotsPotential_step g (SecBlindGame.request decode hi q s) b E cover s.cache
    (fun x => x.2.cache) (request_tracks hi q s) event ?_).trans (add_le_add le_rfl ?_)
  · intro w r x ran hit
    rcases request_cache_change hi q s x.1 (fixedRuns_support g r _ b x ran) with same | ⟨empty, same⟩
    · exact Or.inl (same ▸ hit)
    · obtain ⟨p, hp, threat⟩ := hit
      by_cases eq : p = q
      · exact Or.inr ⟨empty, eq ▸ threat⟩
      · rw [same, QueryCache.cacheQuery_of_ne _ _ eq] at hp
        exact Or.inl ⟨p, hp, threat⟩
  · by_cases possible : s.cache q = none ∧ ∃ (d : HMsgDecoded) (l : Fin 4), WotsQueryAt d l q
    · obtain ⟨empty, d, l, j, node, hq⟩ := possible
      have tag : tagOf q = 0 := hq ▸ tagOf_reqWotsDigest ..
      have kind : kindOf q = 9 := hq ▸ kindOf_reqWotsDigest ..
      have inside : q ∈ E := by
        apply cover
        simp only [SecBlindGame.request, empty, decode_kind_nine tag kind,
          SecBlindGame.readResidual, SecBlindGame.raw, simulateQ_bind, simulateQ_spec_query,
          worldMonitor, StateT.run_bind, bind_map_left, simulateQ_pure, StateT.run_pure]
        change q ∈ SecTransfer.footprint (((fun x : BitVec 256 => (x, b)) <$>
          World.query (.inr q)) >>= _)
        rw [bind_map_left]
        apply SecTransfer.splitHeadMem
      exact (probEvent_mono (fun _ _ hit => hit.2)).trans (wotsThreat_fresh_charge g E s.cache q inside empty)
    · refine (probEvent_eq_zero_iff.mpr ?_).le.trans zero_le
      rintro w _ ⟨empty, d, l, pos, _⟩
      exact possible ⟨empty, d, l, pos⟩

theorem worldRuns_sub {α β : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α)
    (k : α → OracleComp (BlindCore.Blind Address) β) (b : BindingState)
    (E : Finset Query) (cover : SecTransfer.footprint ((simulateQ (worldMonitor g) (p >>= k)).run b) ⊆ E) :
    SecTransfer.footprint ((simulateQ (worldMonitor g) p).run b) ⊆ E ∧
      ∀ x ∈ support ((simulateQ (BlindCore.monitor g) p).run b),
        SecTransfer.footprint ((simulateQ (worldMonitor g) (k x.1)).run x.2) ⊆ E := by
  rw [worldRuns_bind] at cover
  obtain ⟨head, tail⟩ := SecTransfer.splitFootprint ((simulateQ (worldMonitor g) p).run b)
    (fun x => ((simulateQ (worldMonitor g) (k x.1)).run x.2))
  exact ⟨head.trans cover, fun x ran => (tail x (worldRuns_support g p b x ran)).trans cover⟩

theorem worldRuns_map_sub {α β : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (f : α → β) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (worldMonitor g) (f <$> p)).run b) ⊆ E) :
    SecTransfer.footprint ((simulateQ (worldMonitor g) p).run b) ⊆ E := by
  rw [map_eq_pure_bind] at cover
  exact (worldRuns_sub g p (pure ∘ f) b E cover).1

noncomputable def wotsFee (s : BlindGameState) : ENNReal :=
  (s.trace.map wotsRate).sum

noncomputable def stepFee (q : GameSpec.Domain) (s : BlindGameState) : ENNReal :=
  match q with
  | .inl (.inr r) => if s.remaining = 0 then 0 else wotsRate r
  | _ => 0

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem compiledStep_wots (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) (q : GameSpec.Domain) (s : BlindGameState)
    (ts : SecCoverage.TapeState) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (worldMonitor g)
      ((compileTape tgt) hist ((blindStep tgt) hi q s) ts)).run b) ⊆ E) :
    let p := ((simulateQ (BlindCore.monitor g) ((compileTape tgt) hist ((blindStep tgt) hi q s) ts)).run b)
    expectedValue p (fun x => wotsPotential g E x.1.coverage.value.2.circuit.cache)
        ≤ wotsPotential g E s.circuit.cache + stepFee q s ∧
      ∀ x ∈ support p, wotsFee x.1.coverage.value.2 = wotsFee s + stepFee q s := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [blindStep, ← map_eq_pure_bind, compileTape_map, simulateQ_map, StateT.run_map,
      expectedValue_map, stepFee, add_zero, SecCoverage.mean_const, le_rfl, support_map, true_and]
    rintro _ ⟨_, _, rfl⟩
    rfl
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, compileTape_pure, simulateQ_pure, StateT.run_pure,
        SecCoverage.mean_pure, stepFee, add_zero, le_rfl, mem_support_pure_iff, true_and]
      rintro _ rfl
      rfl
    · by_cases tag : tagOf q = 3
      · have fee : wotsRate q = 0 := by simp only [wotsRate, tag, reduceCtorEq, false_and, if_false]
        simp only [blindStep, room, tag, if_false, if_true, ← map_eq_pure_bind, compileTape_map,
          simulateQ_map, StateT.run_map, expectedValue_map, stepFee, fee, add_zero,
          SecCoverage.mean_const, le_rfl, support_map, true_and]
        rintro _ ⟨_, _, rfl⟩
        simp only [wotsFee, List.map_cons, List.sum_cons, fee, zero_add]
      · simp only [blindStep, room, tag, if_false, ← map_eq_pure_bind, compileTape_map,
          compileTape_liftBlind, Functor.map_map] at cover ⊢
        obtain cover := worldRuns_map_sub g _ _ b E cover
        simp only [simulateQ_map, StateT.run_map, expectedValue_map, support_map, stepFee, room, if_false]
        refine ⟨wotsPotential_request g hi q s.circuit b E cover, ?_⟩
        rintro _ ⟨_, _, rfl⟩
        simp only [wotsFee, List.map_cons, List.sum_cons, add_comm]
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, compileTape_pure, simulateQ_pure, StateT.run_pure,
        SecCoverage.mean_pure, stepFee, add_zero, le_rfl, mem_support_pure_iff, true_and]
      rintro _ rfl
      rfl
    · simp only [blindStep, cap, if_false, compileTape_bind] at cover ⊢
      have tailCover := (worldRuns_sub g _ _ b E cover).2
      simp only [simulateQ_bind, StateT.run_bind, SecCoverage.mean_bind, mem_support_bind_iff,
        simulateQ_map, StateT.run_map, expectedValue_map, support_map, stepFee, add_zero]
      constructor
      · refine (expectedValue_mono_of_support (fun head ran => ?_)).trans_eq (SecCoverage.mean_const _ _)
        have tail := worldRuns_map_sub g _ _ head.2 E (tailCover head ran)
        rw [compileTape_liftBlind] at tail
        have signCover := (worldRuns_sub g _ _ head.2 E tail).1
        have known := worldRuns_map_sub g _ _ head.2 E signCover
        rw [compileTape_liftBlind, simulateQ_map, StateT.run_map, expectedValue_map]
        refine le_trans (expectedValue_mono _ (fun x => ?_))
          (wotsPotential_sign g head.1.coverage.value s.circuit head.2 E known)
        split <;> simp only [compileTape_pure, simulateQ_pure, StateT.run_pure, SecCoverage.mean_pure,
          mergeTapeObservation, signNext, le_rfl]
      · rintro _ ⟨head, _, tail, ran, rfl⟩
        simp only [compileTape_bind, compileTape_liftBlind, simulateQ_bind, StateT.run_bind,
          mem_support_bind_iff, simulateQ_map, StateT.run_map, support_map] at ran
        obtain ⟨inner, _, last, ran, rfl⟩ := ran
        split at ran <;> simp only [compileTape_pure, simulateQ_pure, StateT.run_pure,
          mem_support_pure_iff] at ran <;> subst last <;> rfl

theorem stepFee_finite (q : GameSpec.Domain) (s : BlindGameState) : stepFee q s ≠ ⊤ := by
  rcases q with (⟨coin | q⟩ | msg)
  · simp [stepFee]
  · simp only [stepFee, wotsRate]
    split
    · simp
    · split
      · unfold Rates.rHi Rates.baseUnit
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
      · simp
  · simp [stepFee]

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem compiledRun_wots (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) {α : Type} (p : OracleComp GameSpec α) (s : BlindGameState)
    (ts : SecCoverage.TapeState) (b : BindingState) (E : Finset Query)
    (cover : SecTransfer.footprint ((simulateQ (worldMonitor g)
      ((compileTape tgt) hist ((blindRun tgt) hi p s) ts)).run b) ⊆ E) :
    let m := ((simulateQ (BlindCore.monitor g) ((compileTape tgt) hist ((blindRun tgt) hi p s) ts)).run b)
    expectedValue m (fun x => wotsPotential g E x.1.coverage.value.2.circuit.cache) + wotsFee s ≤
      wotsPotential g E s.circuit.cache + expectedValue m (fun x => wotsFee x.1.coverage.value.2) := by
  induction p using OracleComp.inductionOn generalizing s ts b with
  | pure x =>
    simp only [blindRun, construct_pure, compileTape_pure, simulateQ_pure, StateT.run_pure,
      SecCoverage.mean_pure, le_rfl]
  | query_bind q f ih =>
    simp only [blindRun, construct_query_bind, compileTape_bind] at cover ⊢
    obtain ⟨stepCover, tailCover⟩ := worldRuns_sub g _ _ b E cover
    obtain ⟨charged, stepTrace⟩ := compiledStep_wots g hi hist q s ts b E stepCover
    simp only [simulateQ_bind, StateT.run_bind, SecCoverage.mean_bind, simulateQ_map,
      StateT.run_map, expectedValue_map, mergeTapeObservation]
    let step := ((simulateQ (BlindCore.monitor g) ((compileTape tgt) hist ((blindStep tgt) hi q s) ts)).run b)
    let follow (x : TapeObservation (Option (GameSpec.Range q) × BlindGameState) × BindingState) :=
      ((simulateQ (BlindCore.monitor g) ((compileTape tgt) hist (match x.1.coverage.value.1 with
        | none => pure (none, x.1.coverage.value.2)
        | some answer => (blindRun tgt) hi (f answer) x.1.coverage.value.2) x.1.coverage.state)).run x.2)
    let φ (x : TapeObservation (Option α × BlindGameState) × BindingState) :=
      wotsPotential g E x.1.coverage.value.2.circuit.cache
    let fee (x : TapeObservation (Option α × BlindGameState) × BindingState) :=
      wotsFee x.1.coverage.value.2
    change expectedValue step (fun x => expectedValue (follow x) φ) + wotsFee s ≤
      wotsPotential g E s.circuit.cache + expectedValue step (fun x => expectedValue (follow x) fee)
    have branch : ∀ x ∈ support step,
        expectedValue (follow x) φ + (wotsFee s + stepFee q s) ≤
          wotsPotential g E x.1.coverage.value.2.circuit.cache + expectedValue (follow x) fee := by
      intro x ran
      rw [← stepTrace x ran]
      have tail := worldRuns_map_sub g _ _ x.2 E (tailCover x ran)
      cases answer : x.1.coverage.value.1 with
      | none =>
        simp only [follow, answer, compileTape_pure, simulateQ_pure, StateT.run_pure,
          SecCoverage.mean_pure, φ, fee, le_rfl]
      | some a =>
        simpa only [follow, answer, φ, fee] using
          ih a x.1.coverage.value.2 x.1.coverage.state x.2 (by simpa only [answer, blindRun] using tail)
    have mean := expectedValue_mono_of_support branch
    simp only [expectedValue_add, SecCoverage.mean_const] at mean
    apply (ENNReal.add_le_add_iff_right (stepFee_finite q s)).mp
    calc
      _ = expectedValue step (fun x => expectedValue (follow x) φ) + (wotsFee s + stepFee q s) :=
        add_assoc _ _ _
      _ ≤ _ := mean
      _ ≤ (wotsPotential g E s.circuit.cache + stepFee q s) +
          expectedValue step (fun x => expectedValue (follow x) fee) := add_le_add charged le_rfl
      _ = _ := add_right_comm _ _ _

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem compiledGame_wots (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) (tape : List Row)
    (draw : tape ∈ support (SecAdvance.sample LIFETIME)) (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) :
    let b : BindingState := (fun _ => none, false)
    let E := commonQueries layout image a (residualFootprint a Q)
    let run := ((simulateQ (BlindCore.monitor g) (compiledGame hi a Q tape)).run b)
    expectedValue run (fun x => wotsPotential g E x.1.coverage.value.2.circuit.cache) ≤
      expectedValue run (fun x => wotsFee x.1.coverage.value.2) := by
  intro b E run
  have covers := compiledGame_covered layout image a Q tape draw g hi
  unfold compiledGame at covers
  have tailCover := (worldRuns_sub g _ _ b E covers).2
  have revealed : ((g keygenRoot, g (topSite7 0), g (topSite7 1)), revealedRecord g (fun _ => none), false) ∈
      support ((simulateQ (BlindCore.monitor g) startReveals).run ((fun _ => none), false)) := by
    rw [startReveals_monitor, mem_support_pure_iff]
  have cov := worldRuns_map_sub g _ _ _ E (tailCover _ revealed)
  let s : BlindGameState :=
    ⟨⟨startSeen (g keygenRoot) (g (topSite7 0)) (g (topSite7 1)), ∅⟩, Q - KEYGEN_CALLS, [], []⟩
  have bound := compiledRun_wots g hi ((signingHistory (tgtOfNodes (g (topSite7 0)) (g (topSite7 1)))) tape)
    (queryGame a (packNode16 (merkleWords (g keygenRoot)))) s
    (SecAdvance.initial, tape) (revealedRecord g (fun _ => none), false) E cov
  have fee0 : wotsFee s = 0 := by simp [s, wotsFee]
  have pot0 : wotsPotential g E s.circuit.cache = 0 := wotsPotential_empty g E
  simp only [fee0, add_zero, pot0, zero_add] at bound
  simpa only [run, b, s, compiledGame, compiledTail, simulateQ_bind, StateT.run_bind, startReveals_monitor,
    pure_bind, simulateQ_map, StateT.run_map, expectedValue_map, Function.comp_def, mergeTapeObservation]
    using bound

theorem wotsPotential_hit (g : BlindCore.Table Address) (E : Finset Query)
    (s : SecBlindGame.State Address) (q : Query) (hit : CachedWotsThreat g s q) :
    1 ≤ wotsPotential g E s.cache := by
  have threats (w : Words E) : HasWotsThreat g (SecTransfer.extend E s.cache w) s.cache := by
    obtain ⟨d, l, pos, answered, c, halt, known, ne, collision⟩ := hit
    let r := SecTransfer.extend E s.cache w
    have answer (p : Query) (cached : s.cache p ≠ none) : (s.cache p).getD 0 = r p := by
      cases saved : s.cache p with
      | none => exact (cached saved).elim
      | some y => exact extend_agrees E s.cache w p y saved
    refine ⟨q, answered, d, l, pos, c, ?_, ne, ?_⟩
    · apply findCtrAux_prefix_congr _ _ _ _ _ halt
      intro j hj
      change WotsTest (fun p => (s.cache p).getD 0) (wotsWire g d l) l (tableCarryTarget g d l) j =
        WotsTest r (wotsWire g d l) l (tableCarryTarget g d l) j
      unfold WotsTest
      dsimp only
      rw [answer _ (known j hj)]
    · change merkleWords (r q) = merkleWords (r (wotsWire g d l c))
      rw [← answer q answered, ← answer _ (known c le_rfl)]
      exact collision
  have eq := probEvent_ext (mx := ($ᵗ Words E))
    (q := fun _ => True) (fun w _ => iff_true_intro (threats w))
  simp [wotsPotential, eq, probEvent_const]

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem observedWots_charge (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat) :
    Pr[observedWots | observedWithKey a Q] ≤
      expectedValue (observedWithKey a Q) (fun z => ((observedTrace z).map wotsRate).sum) := by
  classical
  simp only [observedWithKey, sampleObservedWorld, sampleObservedGame, SecCoverage.mean_bind,
    SecCoverage.mean_pure, expectedValue_map, probEvent_bind_eq_expectedValue, probEvent_pure,
    probEvent_map, observedWots, observedTrace, SecCoverage.mean_const]
  apply expectedValue_mono
  intro g
  apply expectedValue_mono_of_support
  intro tape draw
  let b : BindingState := (fun _ => none, false)
  let p := compiledGame (fun _ => 0) a Q tape
  let E := commonQueries layout image a (residualFootprint a Q)
  have law : (tapeObserve (tableTgt g)) ((signingHistory (tableTgt g)) tape) (tapeBlindGame g (fun _ => 0) a Q) (SecAdvance.initial, tape) =
      moveMonitor <$> ((simulateQ (BlindCore.monitor g) p).run b) := by
    simp only [p, compiledGame_monitor]
    exact compileTape_law (BlindCore.monitor g) (fun _ _ => rfl) _ _ _ _
  simp only [law, expectedValue_map, Function.comp_apply, moveMonitor, SecCoverage.mean_const]
  refine le_trans (expectedValue_mono _ (fun x => ?_)) (compiledGame_wots layout image a Q tape draw g (fun _ => 0))
  rw [← SecCoverage.mean_indicator]
  refine (expectedValue_mono _ (fun sk => ?_)).trans_eq (SecCoverage.mean_const _ _)
  split
  · rename_i hit
    obtain ⟨q, _, threat⟩ := hit
    exact wotsPotential_hit g E _ q threat
  · exact zero_le

theorem support_of_same_law {α : Type} (p q : ProbComp α) (law : 𝒮[p] = 𝒮[q])
    {x : α} (run : x ∈ support p) : x ∈ support q := by
  classical
  by_contra absent
  have zero : Pr[(· = x) | q] = 0 :=
    probEvent_eq_zero_iff.mpr (fun y mem eq => absent (eq ▸ mem))
  rw [← probEvent_evalSPMF, ← law, probEvent_evalSPMF] at zero
  exact probEvent_eq_zero_iff.mp zero x run rfl

theorem fixedWitness_of_observed (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat)
    (z : ObservedWorld × SecretKey) (run : z ∈ support (observedWithKey a Q)) :
    ∃ (t : Tables) (tape : List Row),
      t.key = z.2 ∧ t.low = z.1.2.1 ∧ t.high = z.1.2.2 ∧
      t.queries = commonQueries layout image a (residualFootprint a Q) ∧
      tape ∈ support (SecAdvance.sample LIFETIME) ∧
      z.1.1 ∈ support ((tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape) (tapeBlindGame t.low t.high a Q)
        (SecAdvance.initial, tape)) ∧
      z.1.1 ∈ support ((tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape)
        (interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q)
          (fun _ => none, false)) (SecAdvance.initial, tape)) := by
  rw [observedWithKey, mem_support_bind_iff] at run
  obtain ⟨world, draw, paired⟩ := run
  rw [support_map] at paired
  obtain ⟨sk, _, rfl⟩ := paired
  simp only [sampleObservedWorld, mem_support_bind_iff, mem_support_pure_iff] at draw
  obtain ⟨g, _, out, ran, rfl⟩ := draw
  rw [sampleObservedGame, mem_support_bind_iff] at ran
  obtain ⟨tape, draw, ran⟩ := ran
  have eager := support_of_same_law _ _ (tape_fixed_eager layout image a Q tape draw g (fun _ => 0)) ran
  rw [mem_support_bind_iff] at eager
  obtain ⟨ordinary, _, fixed⟩ := eager
  let seeds : Words Address := g
  let rows : Words Address := g
  let t : Tables := ⟨_, structured_in_common layout image a _, sk, seeds, rows, ordinary⟩
  have low : t.low = g := by
    funext x
    simp only [t, Tables.low, labels, lowHalf, rows, seeds, ite_self]
  have high : t.high = fun _ => 0 := rfl
  exact ⟨t, tape, rfl, low, high, rfl, draw, by simpa only [low, high] using ran, by
    simpa only [low, high, Tables.residual] using fixed⟩

def CircuitValid (t : Tables) (s : MonitorState) : Prop :=
  s.2.2.1.1 = s.1.circuit.seen ∧ SecBlindGame.Coherent decode t.low t.residual s.1.circuit

theorem fixedStep_circuit (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (valid : CircuitValid t s) (x : Option (GameSpec.Range q) × MonitorState)
    (ran : x ∈ support ((executeStep tgt) t q s)) (clear : x.2.2.2.1.2 = false) :
    CircuitValid t x.2 := by
  obtain ⟨s, d, b, advance⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact ⟨rfl, sound⟩
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at ran
      subst x
      exact ⟨rfl, sound⟩
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        exact ⟨rfl, sound⟩
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨out, step, rfl⟩ := ran
        obtain ⟨_, _, sync, coherent, _⟩ :=
          SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit bad sound out step clear
        exact ⟨sync, coherent⟩
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at ran
      subst x
      exact ⟨rfl, sound⟩
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, sign, rest⟩ := ran
      obtain ⟨next, validNext, effect⟩ := openSign_fixed t.low t.residual row.1 s.circuit bad sound
      rw [effect, mem_support_pure_iff] at sign
      subst step
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst x <;>
        exact ⟨rfl, validNext⟩

theorem fixedRun_circuit {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : MonitorState) (valid : CircuitValid t s) (out : Option α × MonitorState)
    (ran : out ∈ support ((executeRun tgt) t p s)) (clear : ¬ MonitorHit t out.2) :
    CircuitValid t out.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [executeRun, construct_pure, mem_support_pure_iff] at ran
    subst out
    exact valid
  | query_bind q f ih =>
    simp only [executeRun, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨answer, next⟩, step, tail⟩ := ran
    cases answer with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      have hb : next.2.2.1.2 = false :=
        Bool.eq_false_iff.mpr (fun bad => clear (Or.inr (Or.inr bad)))
      exact fixedStep_circuit t q s valid _ step hb
    | some a =>
      have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (executeRun_hit t (f a) next (Or.inr (Or.inr bad)) out tail)
      exact ih a next (fixedStep_circuit t q s valid _ step hb) tail

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem fixedGame_circuit (t : Tables) (a : F5Adversary) (Q : Nat)
    (out : Option GameOutput × MonitorState) (ran : out ∈ support ((executeGame tgt) t a Q))
    (clear : ¬ MonitorHit t out.2) : CircuitValid t out.2 :=
  fixedRun_circuit t _ _ ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
    (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩ out ran clear

theorem fixedRun_hash {α : Type} (t : Tables) (p : OracleComp HashSpec α)
    (s : MonitorState) (valid : CircuitValid t s) (out : Option α × MonitorState)
    (ran : out ∈ support ((executeRun tgt) t (liftHash p) s)) (clear : ¬ MonitorHit t out.2)
    (answer : α) (returned : out.1 = some answer) :
    let h := signedHash t.base t.key out.2.2.1
    out.2.1.trace = (queryTrace h p).reverse ++ s.1.trace ∧
      answer = evalWithAnswerFn h p ∧ SecAdvance.Extends s.2.1 out.2.2.1 := by
  intro h
  induction p using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [liftHash, liftM_pure, executeRun, construct_pure, mem_support_pure_iff] at ran
    subst out
    change some a = some answer at returned
    have eq := Option.some.inj returned
    subst answer
    exact ⟨rfl, rfl, SecAdvance.Extends.refl _⟩
  | query_bind q f ih =>
    have reads : liftHash ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) =
        ((liftM (GameSpec.query (.inl (.inr q))) : OracleComp GameSpec _) >>=
          fun y => liftHash (f y)) := by
      simp only [liftHash, liftM_bind]
      rfl
    rw [reads, executeRun, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    cases response with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      cases returned
    | some y =>
      have clearNext : ¬ MonitorHit t next :=
        fun marked => clear (executeRun_hit t (liftHash (f y)) next marked out tail)
      have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clearNext (Or.inr (Or.inr bad))
      obtain ⟨trace, result, preserved⟩ := ih y next (fixedStep_circuit t _ s valid _ step hb) tail
      have finish (traceStep : next.1.trace = q :: s.1.trace)
          (advance : SecAdvance.Extends s.2.1 next.2.1) (reply : h q = y) :
          out.2.1.trace =
              (queryTrace h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f)).reverse ++
                s.1.trace ∧
            answer = evalWithAnswerFn h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) ∧
            SecAdvance.Extends s.2.1 out.2.2.1 := by
        refine ⟨?_, ?_, advance.trans preserved⟩
        · rw [trace, traceStep, ← reply]
          simp only [queryTrace, construct_query_bind, List.reverse_cons, List.append_assoc,
            List.singleton_append]
        · rw [result, evalWithAnswerFn_bind]
          change evalWithAnswerFn h (f y) = evalWithAnswerFn h (f (h q))
          rw [reply]
      obtain ⟨s, d, b, advance⟩ := s
      by_cases room : s.remaining = 0
      · simp only [executeStep, room, if_true, mem_support_pure_iff] at step
        cases step
      · by_cases tag : tagOf q = 3
        · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff,
            mem_support_pure_iff] at step
          obtain ⟨x, raw, same⟩ := step
          cases same
          obtain ⟨preserve, cached⟩ := SecAdvance.raw_extends d q x raw
          exact finish rfl preserve (signedHash_digest _ _ _ _ tag _ (preserved _ _ cached))
        · obtain ⟨sync, coherent⟩ := valid
          have eq : b.1 = s.circuit.seen := sync
          simp only [executeStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at step
          obtain ⟨x, read, same⟩ := step
          cases same
          have secret : ¬ Security.SecretRequest t.key q := fun found =>
            clearNext (Or.inl ⟨q, List.mem_cons_self .., found⟩)
          have ran : x ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
              (SecBlindGame.request decode t.high q s.circuit)).run (s.circuit.seen, b.2)) := by
            have eta : b = (s.circuit.seen, b.2) := Prod.ext eq rfl
            rw [← eta]
            exact read
          obtain ⟨_, value, _, _, _⟩ :=
            SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit b.2 coherent x ran hb
          refine finish rfl (SecAdvance.Extends.refl d) ?_
          rw [show h = signedHash t.base t.key out.2.2.1 from rfl,
            signedHash_outside _ _ _ _ (fun region => region.elim tag (fun hp => secret (Or.inr hp)))]
          exact (seededReference_outside_seed t.key t.queries t.all t.seeds t.rows t.ordinary q
            (fun bad => secret (Or.inl bad))).trans value.symm

theorem executeRun_bind {α β : Type} (t : Tables) (p : OracleComp GameSpec α)
    (k : α → OracleComp GameSpec β) (s : MonitorState) :
    (executeRun tgt) t (p >>= k) s = (executeRun tgt) t p s >>= fun x =>
      match x.1 with
      | none => pure (none, x.2)
      | some a => (executeRun tgt) t (k a) x.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [pure_bind, executeRun, construct_pure]
  | query_bind q f ih =>
    simp only [bind_assoc, executeRun, construct_query_bind]
    apply bind_congr
    rintro ⟨_ | a, next⟩
    · simp only [pure_bind]
    · exact ih a next

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem fixedGame_verify (t : Tables) (a : F5Adversary) (Q : Nat)
    (out : Option GameOutput × MonitorState) (run : out ∈ support ((executeGame tgt) t a Q))
    (clear : ¬ MonitorHit t out.2) (f : Forgery F5Sizes)
    (returned : out.1 = some (some f, true)) :
    let h := signedHash t.base t.key out.2.2.1
    let pk := packNode16 (merkleWords (t.low keygenRoot))
    let verifier := SecFinalTransfer.verifyOracle f.message pk (WireCodec.decodeSig f.signature)
    evalWithAnswerFn h verifier = true ∧ queryTrace h verifier ⊆ out.2.1.trace := by
  intro h pk verifier
  let s := startState t.low Q
  let start : MonitorState := (s, SecAdvance.initial, (s.circuit.seen, false), false)
  let complete (f : Option (Forgery F5Sizes)) : OracleComp GameSpec GameOutput := do
    let some f := f | return (none, false)
    let accepted ← liftHash (SecFinalTransfer.verifyOracle f.message pk (WireCodec.decodeSig f.signature))
    return (some f, accepted)
  change out ∈ support ((executeRun tgt) t (a pk >>= complete) start) at run
  rw [executeRun_bind, mem_support_bind_iff] at run
  obtain ⟨⟨value, next⟩, adv, tail⟩ := run
  cases value with
  | none =>
    rw [mem_support_pure_iff] at tail
    subst out
    cases returned
  | some value =>
    cases value with
    | none =>
      simp only [complete, executeRun, construct_pure, mem_support_pure_iff] at tail
      subst out
      cases returned
    | some candidate =>
      simp only [complete, executeRun_bind, mem_support_bind_iff] at tail
      obtain ⟨⟨accepted, state⟩, read, last⟩ := tail
      cases accepted with
      | none =>
        rw [mem_support_pure_iff] at last
        subst out
        cases returned
      | some accepted =>
        simp only [executeRun, construct_pure, mem_support_pure_iff] at last
        subst out
        simp only [Option.some.injEq, Prod.mk.injEq] at returned
        obtain ⟨same, accepted⟩ := returned
        cases same
        subst accepted
        have valid : CircuitValid t next := fixedRun_circuit t (a pk) start
          ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩
          _ adv (fun marked => clear (executeRun_hit t (liftHash verifier) next marked _ read))
        obtain ⟨trace, yes, _⟩ := fixedRun_hash t verifier next valid _ read clear true rfl
        refine ⟨yes.symm, ?_⟩
        intro q member
        rw [trace]
        exact List.mem_append_left _ (List.mem_reverse.mpr member)

noncomputable def digestMemoOf (sk : SecretKey) (s : SecAdvance.State) :
    QueryCache HashSpec := by
  classical
  exact fun q => if tagOf q = 3 then s.cache q else
    if h : ∃ m, reqPrfMsg (skPrfOf sk) m = q then (s.signed (Classical.choose h)).map Prod.fst else none

theorem digestMemoOf_spec (sk : SecretKey) (s : SecAdvance.State) :
    DigestMemo sk (digestMemoOf sk s) s := by
  constructor
  · intro q tag
    simp only [digestMemoOf, tag, if_true]
  · intro m
    have addr : ∃ n, reqPrfMsg (skPrfOf sk) n = reqPrfMsg (skPrfOf sk) m := ⟨m, rfl⟩
    rw [digestMemoOf, tagOf_reqPrfMsg, if_neg (by decide : (2 : Nat) ≠ 3), dif_pos addr,
      prfMsg_injective _ (Classical.choose_spec addr)]

theorem tableBase_fill (t : Tables) :
    SecTransfer.extend t.queries ∅ (fun q => t.base q.val) = t.base := by
  funext q
  by_cases inside : q ∈ t.queries
  · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos inside]
  · unfold Tables.base seededReference
    rw [publicReference_eq _ t.all]
    simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg inside]

theorem complete_signedHash (t : Tables) (s : SecAdvance.State) :
    t.complete (digestMemoOf t.key s) (fun q => t.base q.val) = signedHash t.base t.key s := by
  rw [Tables.complete, (digestMemoOf_spec t.key s).signedHash, tableBase_fill]
  congr 1
  funext q
  simp only [digestHash]
  split <;> rfl

variable (tgt) in
def DigestValid (t : Tables) (s : MonitorState) : Prop :=
  (SecAdvance.Coherent tgt) s.2.1 ∧
    (∀ q ∉ t.queries, s.2.1.cache q = none) ∧
    ∀ e ∈ s.1.log, ∃ row, s.2.1.signed e.1 = some row ∧
      e.2 = ((SecAdvance.stop tgt) row).bind (fun c =>
        (signatureReceipt t.low t.residual (decodeHMsg (row.2 (Fin.ofNat _ c)))
          (foldSalt (saltOf row.1) c)).map WireCodec.encodeSig)

theorem fixedStep_digest (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (valid : CircuitValid t s) (digests : (DigestValid tgt) t s)
    (covered : match q with | .inl (.inr r) => r ∈ t.queries | _ => True)
    (x : Option (GameSpec.Range q) × MonitorState) (run : x ∈ support ((executeStep tgt) t q s)) :
    (DigestValid tgt) t x.2 := by
  obtain ⟨s, d, b, advance⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨sync, coherent⟩ := valid
  obtain ⟨dsound, dcover, log⟩ := digests
  change b = s.circuit.seen at sync
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨_, _, rfl⟩ := run
    exact ⟨dsound, dcover, log⟩
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at run
      subst x
      exact ⟨dsound, dcover, log⟩
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨raw, read, rfl⟩ := run
        have same := raw_keeps_signed d q raw read
        have nextSound := coherent_of_extends (SecAdvance.raw_extends d q raw read).1 same dsound
        refine ⟨nextSound, ?_, ?_⟩
        · intro p outside
          have ne : p ≠ q := fun eq => outside (eq ▸ covered)
          change raw.2.cache p = none
          rw [SecAdvance.raw, support_map] at read
          obtain ⟨⟨value, cache⟩, shape, rfl⟩ := read
          rw [randomOracle.run_eq] at shape
          cases cached : d.cache q with
          | none =>
            simp only [cached, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at shape
            obtain ⟨_, _, rfl, rfl⟩ := shape
            change (d.cache.cacheQuery q value) p = none
            rw [QueryCache.cacheQuery_of_ne _ _ ne]
            exact dcover p outside
          | some y =>
            simp only [cached, mem_support_pure_iff, Prod.mk.injEq] at shape
            obtain ⟨rfl, rfl⟩ := shape
            exact dcover p outside
        · intro e mem
          obtain ⟨row, assigned, r⟩ := log e mem
          exact ⟨row, by change raw.2.signed e.1 = some row; rw [← same]; exact assigned, r⟩
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        exact ⟨dsound, dcover, log⟩
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at run
      subst x
      exact ⟨dsound, dcover, log⟩
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at run
      obtain ⟨row, drawn, opened, step, rest⟩ := run
      have invariants : (SecAdvance.Coherent tgt) row.2.1 ∧
          (∀ q ∉ t.queries, row.2.1.cache q = none) ∧ row.2.1.signed msg = some row.1 ∧
          ∀ m r, d.signed m = some r → row.2.1.signed m = some r := by
        cases old : d.signed msg with
        | some r =>
          simp only [SecAdvance.signFrom, old, mem_support_pure_iff] at drawn
          subst row
          exact ⟨dsound, dcover, old, fun _ _ h => h⟩
        | none =>
          simp only [SecAdvance.signFrom, old, support_map] at drawn
          obtain ⟨r, _, rfl⟩ := drawn
          refine ⟨SecAdvance.install_coherent dsound msg ((SecAdvance.effective tgt) d msg r), ?_, ?_, ?_⟩
          · intro p outside
            rw [install_cache, dcover p outside, Option.or_none]
            cases assigned : (programmedAnswer tgt) msg ((SecAdvance.effective tgt) d msg r) p with
            | none => rfl
            | some y =>
              obtain ⟨c, read⟩ := SecAdvance.programmedAnswer_address assigned
              exact (outside (t.all ((SecPlanting.mem_structuredQueries p).mpr
                (by rw [← read]; change 0 < 7; decide)))).elim
          · simp only [SecAdvance.install, Function.update_self]
          · intro m r hr
            have ne : m ≠ msg := by rintro rfl; rw [old] at hr; cases hr
            simpa only [SecAdvance.install, Function.update_of_ne ne] using hr
      obtain ⟨next, _, effect⟩ := openSign_fixed t.low t.residual row.1 s.circuit bad coherent
      rw [effect, mem_support_pure_iff] at step
      subst opened
      obtain ⟨sound, inside, current, previous⟩ := invariants
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst x <;> refine ⟨sound, inside, ?_⟩
      · intro e mem
        obtain ⟨r, hr, h⟩ := log e mem
        exact ⟨r, previous e.1 r hr, h⟩
      · intro e mem
        rcases List.mem_cons.mp mem with eq | old
        · subst e
          exact ⟨row.1, current, rfl⟩
        · obtain ⟨r, hr, h⟩ := log e old
          exact ⟨r, previous e.1 r hr, h⟩

theorem fixedRun_digest {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : MonitorState) (circuit : CircuitValid t s) (digests : (DigestValid tgt) t s)
    (covers : QueryCover t.queries p) (out : Option α × MonitorState)
    (ran : out ∈ support ((executeRun tgt) t p s)) (clear : ¬ MonitorHit t out.2) :
    (DigestValid tgt) t out.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [executeRun, construct_pure, mem_support_pure_iff] at ran
    subst out
    exact digests
  | query_bind q f ih =>
    simp only [QueryCover, construct_query_bind] at covers
    simp only [executeRun, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    have nextDigests := fixedStep_digest t q s circuit digests
      (by rcases q with (⟨coin | q⟩ | msg) <;> exact covers.1) _ step
    cases response with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      exact nextDigests
    | some a =>
      have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (executeRun_hit t (f a) next (Or.inr (Or.inr bad)) out tail)
      exact ih a next (fixedStep_circuit t q s circuit _ step hb) nextDigests (covers.2 a) tail

theorem digestMemoOf_inside (t : Tables) (s : SecAdvance.State)
    (inside : ∀ q ∉ t.queries, s.cache q = none) :
    ∀ q ∉ t.queries, digestMemoOf t.key s q = none := by
  intro q out
  rw [digestMemoOf]
  split
  · exact inside q out
  · split
    next addr =>
      obtain ⟨m, rfl⟩ := addr
      exact (out (t.all ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 7; decide)))).elim
    next no => rfl

theorem fixedGame_keygen_logged (t : Tables) (out : MonitorState)
    (digests : (DigestValid tgt) t out) (htgt : tgt = gcTgtF t.base (skSeedOf t.key)) :
    let h := signedHash t.base t.key out.2.1
    keygenF h t.key = packNode16 (merkleWords (t.low keygenRoot)) ∧
      ∀ e ∈ out.1.log, e.2 = (signStructF h t.key e.1).map WireCodec.encodeSig := by
  intro h
  obtain ⟨coherent, inside, logged⟩ := digests
  let memo := digestMemoOf t.key out.2.1
  let words : Words t.queries := fun q => t.base q.val
  have memoIn := digestMemoOf_inside t out.2.1 inside
  have complete : t.complete memo words = h := complete_signedHash t out.2.1
  constructor
  · rw [← complete, Tables.complete, ← extend_completion t.queries memo words memoIn]
    exact mixed_keygen t.key t.queries t.all t.seeds t.rows t.ordinary _
  · intro e mem
    obtain ⟨row, assigned, receipt⟩ := logged e mem
    obtain ⟨next, _, signed⟩ := mixed_openSign t.queries t.all t.key t.seeds t.rows
      t.ordinary words memo out.2.1 e.1 row (digestMemoOf_spec t.key out.2.1)
      memoIn coherent assigned htgt SecBlindGame.initial false
      (SecBlindGame.initial_coherent decode t.low t.residual)
    obtain ⟨s', _, ran⟩ := openSign_fixed t.low t.residual row SecBlindGame.initial false
      (SecBlindGame.initial_coherent decode t.low t.residual)
    have same := ran.symm.trans signed
    have valueEq {α : Type} {x y : α} (eq : (pure x : ProbComp α) = pure y) : x = y := by
      have mem : x ∈ support (pure y : ProbComp α) := by rw [← eq, mem_support_pure_iff]
      rwa [mem_support_pure_iff] at mem
    have eq := congrArg (fun z : (Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address) × BindingState =>
      z.1.1) (valueEq same)
    rw [receipt, ← complete]
    exact eq

def FrameAudit (t : Tables) (s : BlindGameState) : Prop :=
  ∀ q ∈ s.trace, ∀ f, decode q = some f →
    SecBlindGame.OutputHit t.low q f.site (SecBlindGame.reference decode t.low t.high t.residual q) →
    f.Matches t.low

open private inspect_known from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem fixedStep_frames (t : Tables) (q : GameSpec.Domain) (s : MonitorState)
    (valid : CircuitValid t s) (audit : FrameAudit t s.1)
    (out : Option (GameSpec.Range q) × MonitorState)
    (ran : out ∈ support ((executeStep tgt) t q s)) (clear : out.2.2.2.1.2 = false) :
    FrameAudit t out.2.1 := by
  obtain ⟨s, d, b, advance⟩ := s
  obtain ⟨b, bad⟩ := b
  obtain ⟨same, sound⟩ := valid
  change b = s.circuit.seen at same
  subst b
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [executeStep, mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact audit
  · by_cases room : s.remaining = 0
    · simp only [executeStep, room, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · by_cases tag : tagOf q = 3
      · simp only [executeStep, room, if_false, tag, if_true, mem_support_bind_iff,
          mem_support_pure_iff] at ran
        obtain ⟨_, _, rfl⟩ := ran
        intro p mem f decoded hit
        rcases List.mem_cons.mp mem with eq | old
        · subst p
          have zero := (decoded_public decoded).1
          rw [tag] at zero
          cases zero
        · exact audit p old f decoded hit
      · simp only [executeStep, room, tag, if_false, mem_support_bind_iff, mem_support_pure_iff] at ran
        obtain ⟨x, step, rfl⟩ := ran
        obtain ⟨_, reply, _, _, inspect⟩ :=
          SecBlindGame.request_agrees decode t.low t.high t.residual q s.circuit bad sound x step clear
        intro p mem f decoded hit
        rcases List.mem_cons.mp mem with eq | old
        · subst p
          have known := inspect f decoded (by rw [reply]; exact hit)
          exact fun a ha => (inspect_known sound.seen known a ha).2
        · exact audit p old f decoded hit
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [executeStep, cap, if_true, mem_support_pure_iff] at ran
      subst out
      exact audit
    · simp only [executeStep, cap, if_false, mem_support_bind_iff] at ran
      obtain ⟨row, _, step, opened, rest⟩ := ran
      split at rest <;> rw [mem_support_pure_iff] at rest <;> subst out <;> exact audit

theorem fixedRun_frames {α : Type} (t : Tables) (p : OracleComp GameSpec α)
    (s : MonitorState) (valid : CircuitValid t s) (audit : FrameAudit t s.1)
    (out : Option α × MonitorState) (ran : out ∈ support ((executeRun tgt) t p s))
    (clear : ¬ MonitorHit t out.2) : FrameAudit t out.2.1 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [executeRun, construct_pure, mem_support_pure_iff] at ran
    subst out
    exact audit
  | query_bind q f ih =>
    simp only [executeRun, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨response, next⟩, step, tail⟩ := ran
    cases response with
    | none =>
      rw [mem_support_pure_iff] at tail
      subst out
      exact fixedStep_frames t q s valid audit _ step
        (Bool.eq_false_iff.mpr fun bad => clear (Or.inr (Or.inr bad)))
    | some a =>
      have hb : next.2.2.1.2 = false := Bool.eq_false_iff.mpr fun bad =>
        clear (executeRun_hit t (f a) next (Or.inr (Or.inr bad)) out tail)
      exact ih a next (fixedStep_circuit t q s valid _ step hb)
        (fixedStep_frames t q s valid audit _ step hb) tail

theorem signedHash_public (t : Tables) (s : SecAdvance.State) (q : Query)
    (tag : tagOf q = 0) : signedHash t.base t.key s q =
      SecBlindGame.reference decode t.low t.high t.residual q := by
  rw [signedHash_outside _ _ _ _ (outsideDigest_of_tag _ _ (by rw [tag]; decide) (by rw [tag]; decide))]
  apply seededReference_outside_seed
  intro ⟨one, _⟩
  rw [tag] at one
  cases one

theorem FrameAudit.clear {t : Tables} {s : BlindGameState} (audit : FrameAudit t s)
    (state : SecAdvance.State) (pairs : List (Query × Query))
    (paired : ∀ p ∈ pairs, p.1 ∈ s.trace ∧ ∃ f fc, decode p.1 = some f ∧
      decode p.2 = some fc ∧ f.site = fc.site ∧ fc.Matches t.low) :
    Extraction.Clear (signedHash t.base t.key state) pairs := by
  intro p mem collision
  obtain ⟨read, f, fc, decoded, canon, site, matched⟩ := paired p mem
  rw [signedHash_public t state _ (decoded_public decoded).1,
    signedHash_public t state _ (decoded_public canon).1] at collision
  have label : SecBlindGame.reference decode t.low t.high t.residual p.2 = t.low f.site := by
    simp only [SecBlindGame.reference, canon, if_pos matched, site]
  have hit := (outputHit_same_width t.low p.1 f.site _ _ label).mp collision
  exact SecBlindGame.decodeFrame_unique t.low p.1 p.2 f fc
    (decode_iff.mp decoded).1 (decode_iff.mp canon).1 site (audit p.1 read f decoded hit) matched

attribute [local irreducible] SecAdvance.sample tapeObserve observedWithKey

open private coherent_reveal from ShrincsGolfCandidate.F5_2871.SecBlindGame in
theorem observed_verifier_replay (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat)
    (z : ObservedWorld × SecretKey) (run : z ∈ support (observedWithKey a Q))
    (noKey : ¬ observedKey z) (noAdvance : ¬ observedAdvance z) (noBinding : ¬ bindingFlag z)
    (f : Forgery F5Sizes)
    (returned : z.1.1.coverage.value.1.1 = some (some f, true)) :
    ∃ (t : Tables) (tape : List Row),
      t.key = z.2 ∧ t.low = z.1.2.1 ∧ t.high = z.1.2.2 ∧
      t.queries = commonQueries layout image a (residualFootprint a Q) ∧
      tape ∈ support (SecAdvance.sample LIFETIME) ∧
      z.1.1 ∈ support ((tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape) (tapeBlindGame t.low t.high a Q)
        (SecAdvance.initial, tape)) ∧
      z.1.1 ∈ support ((tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape)
        (interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q)
          (fun _ => none, false)) (SecAdvance.initial, tape)) ∧
      gameView (advanceView ([], false) z.1.1) ∈ support ((executeGame (tableTgt t.low)) t a Q) ∧
      FrameAudit t z.1.1.coverage.value.1.2 ∧
      SecBlindGame.Coherent decode t.low t.residual z.1.1.coverage.value.1.2.circuit ∧
      let h := signedHash t.base t.key z.1.1.coverage.state.1
      let sig := WireCodec.decodeSig f.signature
      verifyStructF h (keygenF h t.key) f.message sig = true ∧
        queryTrace h (SecFinalTransfer.verifyOracle f.message (keygenF h t.key) sig) ⊆ observedTrace z ∧
        ∀ e ∈ z.1.1.coverage.value.1.2.log, e.2 = (signStructF h t.key e.1).map WireCodec.encodeSig := by
  obtain ⟨t, tape, key, low, high, table, draw, online, eager⟩ :=
    fixedWitness_of_observed layout image a Q z run
  let out := gameView (advanceView ([], false) z.1.1)
  have real : out ∈ support ((executeGame (tableTgt t.low)) t a Q) := by
    apply support_of_same_law _ _ (executeGame_observedFixed t a Q).symm
    rw [mem_support_bind_iff]
    refine ⟨tape, draw, ?_⟩
    rw [support_map]
    exact ⟨z.1.1, eager, rfl⟩
  have clear : ¬ MonitorHit t out.2 := by
    rintro (secret | advanced | bad)
    · apply noKey
      change ∃ q ∈ observedTrace z, Security.SecretRequest t.key q at secret
      rw [key] at secret
      exact secret
    · exact noAdvance advanced
    · exact noBinding bad
  have valid := (fixedGame_circuit t a Q out real clear).2
  have covers : QueryCover t.queries (queryGame a (packNode16 (merkleWords (t.low keygenRoot)))) := by
    rw [table]
    exact game_in_common layout image a _ _
  have digests := fixedRun_digest t _ _ ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
    (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩
    ⟨SecAdvance.initial_coherent, fun q _ => QueryCache.empty_apply q, by simp [startState]⟩
    covers out real clear
  obtain ⟨eq, logged⟩ := fixedGame_keygen_logged t out.2 digests
    (gcTgtF_seededReference t.queries t.all t.key t.seeds t.rows t.ordinary).symm
  obtain ⟨accepted, reads⟩ := fixedGame_verify t a Q out real clear f returned
  let h := signedHash t.base t.key z.1.1.coverage.state.1
  let pk := packNode16 (merkleWords (t.low keygenRoot))
  let sig := WireCodec.decodeSig f.signature
  change keygenF h t.key = pk at eq
  change evalWithAnswerFn h (SecFinalTransfer.verifyOracle f.message pk sig) = true at accepted
  change queryTrace h (SecFinalTransfer.verifyOracle f.message pk sig) ⊆ observedTrace z at reads
  rw [← eq, SecFinalTransfer.eval_verifyOracle] at accepted
  rw [← eq] at reads
  have frames := fixedRun_frames t _ _ ⟨rfl, coherent_reveal (coherent_reveal (coherent_reveal
    (SecBlindGame.initial_coherent decode t.low t.residual) keygenRoot) (topSite7 0)) (topSite7 1)⟩
    (by intro q mem; cases mem) out real clear
  exact ⟨t, tape, key, low, high, table, draw, online, eager, real, frames, valid, accepted, reads, logged⟩

def TerminalAudit (layout : Layout) (image : Program → Riscv.Image) (a : F5Adversary) (Q : Nat) : Prop :=
  ∀ (z : ObservedWorld × SecretKey) (t : Tables) (tape : List Row)
    (f : Forgery F5Sizes),
    z ∈ support (observedWithKey a Q) → t.key = z.2 → t.low = z.1.2.1 → t.high = z.1.2.2 →
    t.queries = commonQueries layout image a (residualFootprint a Q) →
    tape ∈ support (SecAdvance.sample LIFETIME) →
    z.1.1 ∈ support ((tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape) (tapeBlindGame t.low t.high a Q)
      (SecAdvance.initial, tape)) →
    z.1.1 ∈ support ((tapeObserve (tableTgt t.low)) ((signingHistory (tableTgt t.low)) tape)
      (interleaved (BlindCore.fixedMonitor t.low t.residual) (blindGame t.high a Q)
        (fun _ => none, false)) (SecAdvance.initial, tape)) →
    gameView (advanceView ([], false) z.1.1) ∈ support ((executeGame (tableTgt t.low)) t a Q) →
    FrameAudit t z.1.1.coverage.value.1.2 →
    SecBlindGame.Coherent decode t.low t.residual z.1.1.coverage.value.1.2.circuit →
    ¬ observedKey z → ¬ observedAdvance z → ¬ bindingFlag z → ¬ observedWots z →
    ¬ observedCoverage z →
    let h := signedHash t.base t.key z.1.1.coverage.state.1
    let sig := WireCodec.decodeSig f.signature
    verifyStructF h (keygenF h t.key) f.message sig = true →
    queryTrace h (SecFinalTransfer.verifyOracle f.message (keygenF h t.key) sig) ⊆ observedTrace z →
    (∀ e ∈ z.1.1.coverage.value.1.2.log, e.2 = (signStructF h t.key e.1).map WireCodec.encodeSig) →
    Extraction.VerificationAudit h t.key f.message sig ∧
      Extraction.BgsExposureAudit h (skSeedOf t.key) ((signingHistory (tableTgt t.low)) tape) (Extraction.decipher h f.message sig) sig

theorem terminal_probability_of_audit (layout : Layout) (image : Program → Riscv.Image)
    (a : F5Adversary) (Q : Nat)
    (audit : TerminalAudit layout image a Q) :
    Pr[fun z => observedWin z ∨ observedKey z ∨ observedAdvance z ∨ bindingFlag z |
      observedWithKey a Q] ≤
    Pr[fun z => ((observedKey z ∨ observedAdvance z) ∨ (bindingFlag z ∨ observedWots z)) ∨
      observedCoverage z | observedWithKey a Q] := by
  apply probEvent_mono
  intro z run event
  by_contra absent
  have noKey : ¬ observedKey z := fun h => absent (Or.inl (Or.inl (Or.inl h)))
  have noAdvance : ¬ observedAdvance z := fun h => absent (Or.inl (Or.inl (Or.inr h)))
  have noBinding : ¬ bindingFlag z := fun h => absent (Or.inl (Or.inr (Or.inl h)))
  have noWots : ¬ observedWots z := fun h => absent (Or.inl (Or.inr (Or.inr h)))
  have noCoverage : ¬ observedCoverage z := fun h => absent (Or.inr h)
  have win := event.resolve_right (fun h => h.elim noKey (fun h => h.elim noAdvance noBinding))
  obtain ⟨x, returned, f, forgery, yes, fresh⟩ := win
  have same : x = (some f, true) := Prod.ext forgery yes
  rw [same] at returned
  obtain ⟨t, tape, key, low, high, table, draw, online, eager, real, frames, coherent, accept, reads, logged⟩ :=
    observed_verifier_replay layout image a Q z run noKey noAdvance noBinding f returned
  obtain ⟨verification, exposure⟩ := audit z t tape f run key low high table draw online eager real frames coherent
    noKey noAdvance noBinding noWots noCoverage accept reads logged
  have hv : (WireCodec.decodeSig f.signature).validTail = true :=
    (Extraction.verification_path _ t.key f.message (WireCodec.decodeSig f.signature) accept).1
  exact audit_terminal_win a Q t.low t.high t.key tape z.1.1 online f returned fresh
    (Bool.eq_false_iff.mpr noCoverage) (Bool.eq_false_iff.mpr noAdvance) rfl t.base
    (gcTgtF_seededReference t.queries t.all t.key t.seeds t.rows t.ordinary).symm _
    (WireCodec.decode_gc f.signature)
    (WireCodec.encode_decode f.signature hv)
    (reads (verifyOracle_hmsg_read _ _ _ _ hv)) ⟨accept, verification, exposure, logged⟩

end ShrincsGolfCandidate.F5_2871.SecFinish
