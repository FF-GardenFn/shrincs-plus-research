import ShrincsGolfCandidate.F5_2871.SecMonitor97

/-!
# SALT97 frame charge: `bindingFlag97_charge`

Counterpart of `bindingFlag_charge` on the flagged observed game. As there, the blind game is compiled to a
table-independent `Blind` computation (`compileTape97`, the flagged step `step97` as lifted coins), so
`BlindCore.from_empty` bills the binding flag against the frame fees of the run. The digest and early tapes
are drawn inside the compiled game, after the start reveals fix the gate target (`compiledGame97`).
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

variable {tgt : Nat → Nat}

variable (tgt) in
/-- Counterpart of `compileTape` for the flagged step. -/
noncomputable def compileTape97 {α : Type} (history : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) :
    TapeState97 → OracleComp (BlindCore.Blind Address) (Observed97 α) :=
  OracleComp.construct (fun x ts => pure ⟨x, ts, [], false⟩)
    (fun q _ tail ts => match q with
      | .inl q => do
        let (x, next) ← liftM ((step97 tgt) q ts)
        (record97 tgt) history ts next q x <$> tail x next
      | .inr q => do
        let x ← (BlindCore.Blind Address).query q
        tail x ts) p

noncomputable def moveMonitor97 {α : Type} (z : Observed97 α × BindingState) :
    Observed97 (α × BindingState) :=
  {value := (z.1.value, z.2), state := z.1.state, calls := z.1.calls, hit := z.1.hit}

theorem monitor_coins {α : Type} (monitor : Monitor)
    (coin : ∀ (w : unifSpec.Domain) (b : BindingState),
      ((monitor (.inl (.inl (.inl w)))).run b) = (fun x => (x, b)) <$> query (spec := unifSpec) w)
    (p : ProbComp α) (b : BindingState) :
    (simulateQ monitor (liftM p : OracleComp (BlindCore.Blind Address) α)).run b =
      (fun x => (x, b)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [liftM_pure, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind w f h =>
    rw [liftM_bind]
    change ((simulateQ monitor ((BlindCore.Blind Address).query (.inl (.inl (.inl w))) >>=
      fun x => liftM (f x))).run b) = _
    rw [run_simulateQ_query_bind, coin, bind_map_left, map_bind]
    exact bind_congr h

theorem compileTape97_law {α : Type} (monitor : Monitor)
    (coin : ∀ (w : unifSpec.Domain) (b : BindingState),
      ((monitor (.inl (.inl (.inl w)))).run b) = (fun x => (x, b)) <$> query (spec := unifSpec) w)
    (history : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (ts : TapeState97) (b : BindingState) :
    (observe97 tgt) history (interleaved monitor p b) ts =
      moveMonitor97 <$> ((simulateQ monitor ((compileTape97 tgt) history p ts)).run b) := by
  induction p using OracleComp.inductionOn generalizing ts b with
  | pure x =>
    simp only [interleaved, simulateQ_pure, StateT.run_pure, observe97_pure, compileTape97,
      construct_pure, map_pure, moveMonitor97]
  | query_bind q k ih =>
    rw [interleaved, run_simulateQ_query_bind]
    cases q with
    | inl q =>
      change (observe97 tgt) history (SecAdvance.TapeSpec.query q >>= fun x =>
        interleaved monitor (k x) b) ts = _
      rw [observe97_query_bind]
      simp only [compileTape97, construct_query_bind, simulateQ_bind, StateT.run_bind, map_bind]
      rw [monitor_coins monitor coin, bind_map_left]
      apply bind_congr; intro x
      rw [ih]; simp only [simulateQ_map, StateT.run_map, Functor.map_map]; rfl
    | inr q =>
      change (observe97 tgt) history ((liftM ((monitor q).run b) : OracleComp SecAdvance.TapeSpec _) >>=
        fun z => interleaved monitor (k z.1) z.2) ts = _
      rw [observe97_bind, observe97_coins]
      simp only [bind_map_left, compileTape97, construct_query_bind, run_simulateQ_query_bind, map_bind]
      apply bind_congr; intro x
      rw [ih, Functor.map_map]; rfl

theorem compileTape97_bind {α β : Type} (hist : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (k : α → OracleComp BlindGameSpec β) (ts : TapeState97) :
    (compileTape97 tgt) hist (p >>= k) ts =
      (compileTape97 tgt) hist p ts >>= fun head => merge97 head <$>
        (compileTape97 tgt) hist (k head.value) head.state := by
  classical
  induction p using OracleComp.inductionOn generalizing ts with
  | pure x =>
    simp only [pure_bind, compileTape97, construct_pure]
    exact (id_map' _).symm
  | query_bind q f ih =>
    simp only [bind_assoc, compileTape97, construct_query_bind]
    cases q with
    | inl q =>
      simp only [bind_assoc, bind_map_left]
      apply bind_congr; intro x
      change (record97 tgt) hist ts x.2 q x.1 <$> (compileTape97 tgt) hist (f x.1 >>= k) x.2 =
        ((compileTape97 tgt) hist (f x.1) x.2 >>= fun head =>
          merge97 ((record97 tgt) hist ts x.2 q x.1 head) <$>
            (compileTape97 tgt) hist (k head.value) head.state)
      rw [ih, map_bind]
      apply bind_congr; intro head
      simp only [Functor.map_map]; congr 1; funext tail
      simp only [merge97, record97, List.append_assoc, Bool.or_assoc]
    | inr q =>
      simp only [bind_assoc]
      exact bind_congr (fun x => ih x ts)

theorem compileTape97_liftBlind {α : Type} (hist : List HMsgDecoded)
    (p : OracleComp (BlindCore.Blind Address) α) (ts : TapeState97) :
    (compileTape97 tgt) hist (liftBlind p) ts = (fun x => (⟨x, ts, [], false⟩ : Observed97 α)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [liftBlind, simulateQ_pure, compileTape97, construct_pure, map_pure]
  | query_bind q k ih =>
    simp only [liftBlind, simulateQ_bind, simulateQ_spec_query, compileTape97, construct_query_bind, map_bind]
    exact bind_congr (fun x => ih x)

theorem compileTape97_pure {α : Type} (hist : List HMsgDecoded) (x : α) (ts : TapeState97) :
    (compileTape97 tgt) hist (pure x) ts = pure ⟨x, ts, [], false⟩ := by
  simp only [compileTape97, construct_pure]

theorem compileTape97_map {α β : Type} (hist : List HMsgDecoded) (f : α → β)
    (p : OracleComp BlindGameSpec α) (ts : TapeState97) :
    (compileTape97 tgt) hist (f <$> p) ts =
      (fun z => (⟨f z.value, z.state, z.calls, z.hit⟩ : Observed97 β)) <$> (compileTape97 tgt) hist p ts := by
  rw [map_eq_pure_bind, compileTape97_bind]
  simp only [compileTape97_pure, map_eq_pure_bind, pure_bind, merge97, List.append_nil, Bool.or_false]

theorem compileTape97_left (hist : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain) (ts : TapeState97) :
    (compileTape97 tgt) hist (BlindGameSpec.query (.inl q)) ts =
      (fun z : SecAdvance.TapeSpec.Range q × TapeState97 =>
        (record97 tgt) hist ts z.2 q z.1 (⟨z.1, z.2, [], false⟩ : Observed97 _)) <$>
        (liftM ((step97 tgt) q ts) : OracleComp (BlindCore.Blind Address) _) := by
  nth_rewrite 1 [← bind_pure (liftM (BlindGameSpec.query (.inl q)) : OracleComp BlindGameSpec _)]
  simp only [compileTape97, construct_query_bind, construct_pure, map_eq_pure_bind, pure_bind]

theorem compileTape97_support {α : Type} (hist : List HMsgDecoded)
    (p : OracleComp BlindGameSpec α) (ts : TapeState97)
    (z : Observed97 α) (ran : z ∈ support ((compileTape97 tgt) hist p ts)) :
    z.value ∈ support p := by
  induction p using OracleComp.inductionOn generalizing ts z with
  | pure x =>
    simp only [compileTape97, construct_pure, mem_support_pure_iff] at ran ⊢
    exact congrArg (fun z => z.value) ran
  | query_bind q k ih =>
    simp only [compileTape97, construct_query_bind] at ran
    rw [mem_support_bind_iff]
    cases q with
    | inl q =>
      rw [mem_support_bind_iff] at ran
      obtain ⟨x, _, h⟩ := ran
      rw [support_map] at h
      obtain ⟨out, step, rfl⟩ := h
      exact ⟨x.1, by simp, ih x.1 x.2 out step⟩
    | inr q =>
      rw [mem_support_bind_iff] at ran
      obtain ⟨x, _, step⟩ := ran
      exact ⟨x, by simp, ih x ts _ step⟩

theorem free_tapeQuery97 (hist : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain) (ts : TapeState97) :
    FreeOfBindingCharge ((compileTape97 tgt) hist (BlindGameSpec.query (.inl q)) ts) := by
  rw [compileTape97_left]
  exact free_map _ _ (free_coins _)

theorem compiledStep97_billed (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) (q : GameSpec.Domain) (s : BlindGameState)
    (ts : TapeState97) (inv : ExposureInvariant s.circuit.seen)
    (out : Observed97 (Option (GameSpec.Range q) × BlindGameState) × Nat)
    (ran : out ∈ support (BlindCore.billed g ((compileTape97 tgt) hist ((blindStep tgt) hi q s) ts))) :
    BlindCore.invoice out + frameFee s ≤ frameFee out.1.value.2 := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [blindStep, ← map_eq_pure_bind, compileTape97_map, BlindCore.billed_map, support_map] at ran
    obtain ⟨head, headRan, rfl⟩ := ran
    have bill := free_tapeQuery97 hist (.inl (.inl coin)) ts g head headRan
    simp only [BlindCore.invoice, bill, Nat.cast_zero, zero_mul, zero_add, le_rfl]
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, compileTape97_pure, BlindCore.billed_pure,
        mem_support_pure_iff] at ran
      subst out
      simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
    · by_cases tag : tagOf q = 3
      · simp only [blindStep, room, tag, if_false, if_true, ← map_eq_pure_bind, compileTape97_map,
          BlindCore.billed_map, support_map] at ran
        obtain ⟨head, headRan, rfl⟩ := ran
        have bill := free_tapeQuery97 hist (.inl (.inr q)) ts g head headRan
        simp only [BlindCore.invoice, bill, Nat.cast_zero, zero_mul, frameFee, List.map_cons,
          List.sum_cons, fee_digest tag, zero_add, le_rfl]
      · simp only [blindStep, room, tag, if_false, ← map_eq_pure_bind, compileTape97_map,
          compileTape97_liftBlind, BlindCore.billed_map, support_map] at ran
        obtain ⟨_, ⟨head, headRan, rfl⟩, rfl⟩ := ran
        have fee := request_frame_fee g hi q s.circuit inv.1 head headRan
        change BlindCore.invoice head + frameFee s ≤ frameRate q + frameFee s
        exact add_le_add_left fee _
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, compileTape97_pure, BlindCore.billed_pure,
        mem_support_pure_iff] at ran
      subst out
      simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
    · simp only [blindStep, cap, if_false] at ran
      rw [compileTape97_bind, BlindCore.billed_bind, mem_support_bind_iff] at ran
      simp only [BlindCore.billed_map, support_map] at ran
      obtain ⟨head, headRan, tail, tailRan, rfl⟩ := ran
      have headFee := free_tapeQuery97 hist (.inr msg) ts g head headRan
      obtain ⟨inner, innerRan, rfl⟩ := tailRan
      have freeInner : FreeOfBindingCharge ((compileTape97 tgt) hist
          (liftBlind ((openSign tgt) head.1.value s.circuit) >>= fun x =>
            if x.2.1 > s.remaining then pure (none, {s with circuit := x.2.2})
            else pure (some x.1, signNext s msg x.1 x.2.1 x.2.2)) head.1.state) := by
        rw [compileTape97_bind]
        apply free_bind
        · rw [compileTape97_liftBlind]; exact free_map _ _ (free_openSign _ _)
        · intro sign
          split <;> (simp only [compileTape97_pure, map_pure]; exact free_pure _)
      have innerFee := freeInner g inner innerRan
      have trace : inner.1.value.2.trace = s.trace := by
        have sup := compileTape97_support _ _ _ _ (billed_supported g _ inner innerRan)
        rw [mem_support_bind_iff] at sup
        obtain ⟨x, _, ht⟩ := sup
        split at ht <;> rw [mem_support_pure_iff] at ht <;> rw [ht]
      simp only [BlindCore.invoice, headFee, innerFee, Nat.cast_zero, zero_mul,
        zero_add, frameFee, merge97, trace, le_rfl]

theorem compiledRun97_billed (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (hist : List HMsgDecoded) {α : Type} (p : OracleComp GameSpec α) (s : BlindGameState)
    (ts : TapeState97) (inv : ExposureInvariant s.circuit.seen)
    (out : Observed97 (Option α × BlindGameState) × Nat)
    (ran : out ∈ support (BlindCore.billed g ((compileTape97 tgt) hist ((blindRun tgt) hi p s) ts))) :
    BlindCore.invoice out + frameFee s ≤ frameFee out.1.value.2 := by
  induction p using OracleComp.inductionOn generalizing s ts out with
  | pure x =>
    simp only [blindRun, construct_pure, compileTape97_pure, BlindCore.billed_pure,
      mem_support_pure_iff] at ran
    subst out
    simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, compileTape97_bind, BlindCore.billed_bind,
      BlindCore.billed_map, mem_support_bind_iff, support_map] at ran
    obtain ⟨head, step, _, ⟨tail, rest, rfl⟩, rfl⟩ := ran
    have headFee := compiledStep97_billed g hi hist q s ts inv head step
    have headInv := blindStep_exposure hi q s inv _
      (compileTape97_support _ _ _ _ (billed_supported g _ head step))
    have tailFee : BlindCore.invoice tail + frameFee head.1.value.2 ≤ frameFee tail.1.value.2 := by
      cases answer : head.1.value.1 with
      | none =>
        simp only [answer, compileTape97_pure, BlindCore.billed_pure, mem_support_pure_iff] at rest
        subst tail
        simp only [BlindCore.invoice, Nat.cast_zero, zero_mul, zero_add, le_rfl]
      | some x =>
        exact ih x _ _ headInv tail (by simpa only [answer, blindRun] using rest)
    dsimp only [BlindCore.invoice, merge97]
    rw [Nat.cast_add, add_mul, add_assoc]
    exact (add_le_add_right headFee _).trans tailFee

/-- The compiled run after the start reveals `v` (counterpart of `compiledTail`). -/
noncomputable def compiledTail97 (t : Nat → Nat) (hist : List HMsgDecoded)
    (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat)
    (v : BitVec 256 × BitVec 256 × BitVec 256) (ts : TapeState97) :
    OracleComp (BlindCore.Blind Address) (Observed97 (Option GameOutput × BlindGameState)) :=
  merge97 (⟨v, ts, [], false⟩ : Observed97 _) <$>
    (compileTape97 t) hist ((blindRun (tgtOfNodes v.2.1 v.2.2)) hi
      (queryGame a (packNode16 (merkleWords v.1)))
      ⟨⟨startSeen v.1 v.2.1 v.2.2, ∅⟩, Q - KEYGEN_CALLS, [], []⟩) ts

theorem compileTape97_blindGame (hist : List HMsgDecoded) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) (ts : TapeState97) :
    (compileTape97 tgt) hist (blindGame hi a Q) ts =
      startReveals >>= fun v => compiledTail97 tgt hist hi a Q v ts := by
  simp only [blindGame, compileTape97_bind, compileTape97_liftBlind, bind_map_left, compiledTail97]

/-- Table-independent compiled flagged game: the tapes are drawn after the start reveals fix the gate target. -/
noncomputable def compiledGame97 (hi : SecBlindGame.HighTable Address) (a : F5Adversary) (Q : Nat) :
    OracleComp (BlindCore.Blind Address) (Observed97 (Option GameOutput × BlindGameState)) :=
  startReveals >>= fun v =>
    (liftM (sampleEarly (tgtOfNodes v.2.1 v.2.2) LIFETIME) : OracleComp (BlindCore.Blind Address) _) >>= fun d =>
      (liftM (sampleEarly (tgtOfNodes v.2.1 v.2.2) Salt97.EARLY_CAP) :
        OracleComp (BlindCore.Blind Address) _) >>= fun e =>
        compiledTail97 (tgtOfNodes v.2.1 v.2.2) (capHistory d e) hi a Q v (init97 d e, d)

theorem tapeBlindGame_interleaved (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) :
    tapeBlindGame g hi a Q = interleaved (BlindCore.monitor g) (blindGame hi a Q) (fun _ => none, false) := rfl

theorem compiledGame97_law (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) :
    (sampleObservedGame97 (tableTgt g)) g hi a Q =
      moveMonitor97 <$> ((simulateQ (BlindCore.monitor g) (compiledGame97 hi a Q)).run (fun _ => none, false)) := by
  simp only [sampleObservedGame97, tapeBlindGame_interleaved,
    compileTape97_law (tgt := tableTgt g) (BlindCore.monitor g) (fun _ _ => rfl), compileTape97_blindGame,
    compiledGame97, simulateQ_bind, StateT.run_bind, startReveals_monitor, pure_bind, tgtOfNodes_table,
    monitor_coins (BlindCore.monitor g) (fun _ _ => rfl), bind_map_left, map_bind]

theorem billed_free_bind {α β : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) α) (k : α → OracleComp (BlindCore.Blind Address) β)
    (free : FreeOfBindingCharge p) (out : β × Nat) (ran : out ∈ support (BlindCore.billed g (p >>= k))) :
    ∃ x, ∃ y ∈ support (BlindCore.billed g (k x)), y = out := by
  rw [BlindCore.billed_bind, mem_support_bind_iff] at ran
  obtain ⟨head, headRan, tail⟩ := ran
  rw [support_map] at tail
  obtain ⟨y, yRan, rfl⟩ := tail
  refine ⟨head.1, y, yRan, ?_⟩
  rw [free g head headRan]
  rfl

theorem compiledGame97_billed (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat)
    (out : Observed97 (Option GameOutput × BlindGameState) × Nat)
    (ran : out ∈ support (BlindCore.billed g (compiledGame97 hi a Q))) :
    BlindCore.invoice out ≤ frameFee out.1.value.2 := by
  obtain ⟨v, y1, r1, rfl⟩ := billed_free_bind g _ _ free_startReveals out ran
  obtain ⟨d, y2, r2, rfl⟩ := billed_free_bind g _ _ (free_coins _) y1 r1
  obtain ⟨e, y3, r3, rfl⟩ := billed_free_bind g _ _ (free_coins _) y2 r2
  simp only [compiledTail97, BlindCore.billed_map, support_map] at r3
  obtain ⟨inner, innerRan, rfl⟩ := r3
  have inv := startSeen_exposure v.1 v.2.1 v.2.2
  have tailFee := compiledRun97_billed g hi _ (queryGame a (packNode16 (merkleWords v.1)))
    ⟨⟨startSeen v.1 v.2.1 v.2.2, ∅⟩, Q - KEYGEN_CALLS, [], []⟩ (init97 d e, d) inv inner innerRan
  simpa only [frameFee, List.map_nil, List.sum_nil, add_zero, BlindCore.invoice, merge97] using tailFee

open private expectedValue_map from ShrincsGolfCandidate.F5_2871.BlindCore in
theorem frameCharge97 (a : F5Adversary) (Q : Nat) (hi : SecBlindGame.HighTable Address) :
    Pr[fun z => z.value.2.2 = true |
        ($ᵗ BlindCore.Table Address) >>= fun g => (sampleObservedGame97 (tableTgt g)) g hi a Q] ≤
      expectedValue (($ᵗ BlindCore.Table Address) >>= fun g => (sampleObservedGame97 (tableTgt g)) g hi a Q)
        (fun z => frameFee z.value.1.2) := by
  let p := compiledGame97 hi a Q
  let b : BindingState := (fun _ => none, false)
  have decomp : (($ᵗ BlindCore.Table Address) >>= fun g => (sampleObservedGame97 (tableTgt g)) g hi a Q) =
      moveMonitor97 <$> (($ᵗ BlindCore.Table Address) >>= fun g => ((simulateQ (BlindCore.monitor g) p).run b)) := by
    rw [map_bind]; exact bind_congr (fun g => compiledGame97_law g hi a Q)
  rw [decomp, probEvent_map, expectedValue_map]
  refine (BlindCore.from_empty p).trans ?_
  simp only [SecCoverage.mean_bind]
  apply expectedValue_mono; intro g
  refine (expectedValue_mono_of_support (fun out ran => compiledGame97_billed g hi a Q out ran)).trans_eq ?_
  have proj := (BlindCore.billed_projection g p).trans (BlindCore.monitor_projection g p b).symm
  have eq := congrArg (fun m => expectedValue m (fun z => frameFee z.value.2)) proj
  simpa only [expectedValue_map, moveMonitor97] using eq

/-- **The frame charge of the flagged game** (counterpart of `bindingFlag_charge`). -/
theorem bindingFlag97_charge (a : F5Adversary) (Q : Nat) :
    Pr[bindingFlag97 | observedWithKey97 a Q] ≤
      expectedValue (observedWithKey97 a Q) (fun z => ((observedTrace97 z).map frameRate).sum) := by
  classical
  unfold bindingFlag97
  change Pr[fun z => z.1.1.value.2.2 = true | observedWithKey97 a Q] ≤
    expectedValue (observedWithKey97 a Q) (fun z => frameFee z.1.1.value.1.2)
  rw [← SecCoverage.mean_indicator,
    observedWithKey97_forget a Q (fun z => if z.value.2.2 = true then 1 else 0),
    observedWithKey97_forget a Q (fun z => frameFee z.value.1.2),
    ← SecCoverage.mean_bind, ← SecCoverage.mean_bind, SecCoverage.mean_indicator]
  exact frameCharge97 a Q (fun _ => 0)

end ShrincsGolfCandidate.F5_2871.SecFinish
