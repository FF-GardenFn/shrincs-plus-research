import ShrincsGolfCandidate.F5_2871.SecFinishTail
import ShrincsGolfCandidate.F5_2871.SecGame97

/-!
# SALT97 observed game: observer algebra, trace and probe budget

The flagged observer `SecObserve97.observe97` has the same algebra as `tapeObserve` (bind, coins, map, single query) and
the same bookkeeping of probes, so the blind game's probes are exactly its digest trace and their number is bounded by the
game budget `Q - KEYGEN_CALLS` (counterparts of `observe_blindGame_trace` / `observe_blindGame_budget`).
-/

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec BgsCode
open SecObserve97 Salt97.Program97 Salt97.FlagStep
open SecBlindGame (Address)
open SecAdvance (Row)
open scoped ENNReal

variable {tgt : Nat → Nat}

/-- Concatenation of two flagged observations (counterpart of `mergeTapeObservation`). -/
def merge97 {α β : Type} (head : Observed97 α) (tail : Observed97 β) : Observed97 β :=
  {tail with calls := head.calls ++ tail.calls, hit := head.hit || tail.hit}

theorem observe97_bind {α β : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (k : α → OracleComp SecAdvance.TapeSpec β) (s : TapeState97) :
    (observe97 tgt) history (p >>= k) s =
      (observe97 tgt) history p s >>= fun head =>
        merge97 head <$> (observe97 tgt) history (k head.value) head.state := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [pure_bind, observe97, construct_pure]
    exact (id_map' _).symm
  | query_bind q f ih =>
    rw [bind_assoc, observe97_query_bind, observe97_query_bind, bind_assoc]
    apply bind_congr; intro step
    rw [ih, map_bind, bind_map_left]
    apply bind_congr; intro head
    rw [Functor.map_map]; congr 1; funext tail
    simp only [merge97, record97, List.append_assoc, Bool.or_assoc]

theorem observe97_coins {α : Type} (history : List HMsgDecoded) (p : ProbComp α) (s : TapeState97) :
    (observe97 tgt) history (liftM p) s = (fun a => (⟨a, s, [], false⟩ : Observed97 α)) <$> p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => simp only [liftM_pure, observe97, construct_pure, map_pure]
  | query_bind q f ih =>
    rw [liftM_bind]
    change (observe97 tgt) history (SecAdvance.TapeSpec.query (.inl (.inl q)) >>= fun x => liftM (f x)) s = _
    rw [map_bind]
    simp only [observe97_query_bind, step97, programmed97, StateT.run, bind_map_left]
    apply bind_congr; intro x
    have neutral : ∀ s' : TapeState97,
        (record97 tgt) history s s' (.inl (.inl q)) x = (id : Observed97 α → Observed97 α) := by
      intro s'
      funext z
      have hm : decide ((marked97 tgt) history s s' (.inl (.inl q)) x) = false :=
        decide_eq_false (by simp [marked97])
      simp only [record97, SecCoverage.probes, List.nil_append, hm, Bool.false_or, id_eq]
    change (record97 tgt) history s s (.inl (.inl q)) x <$> (observe97 tgt) history (liftM (f x)) s = _
    rw [neutral]
    change (fun z : Observed97 α => z) <$> (observe97 tgt) history (liftM (f x)) s = _
    rw [id_map', ih]

theorem observe97_map_value {α β : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (f : α → β) (s : TapeState97) :
    (observe97 tgt) history (f <$> p) s =
      (fun z => (⟨f z.value, z.state, z.calls, z.hit⟩ : Observed97 β)) <$> (observe97 tgt) history p s := by
  rw [map_eq_pure_bind, observe97_bind]
  simp only [observe97_pure, map_eq_pure_bind, pure_bind, merge97, List.append_nil, Bool.or_false]

theorem observe97_query (history : List HMsgDecoded) (q : SecAdvance.TapeSpec.Domain) (s : TapeState97) :
    (observe97 tgt) history (SecAdvance.TapeSpec.query q) s =
      (fun z : SecAdvance.TapeSpec.Range q × TapeState97 => by
        classical
        exact (⟨z.1, z.2, SecCoverage.probes q, decide ((marked97 tgt) history s z.2 q z.1)⟩ : Observed97 _)) <$>
        (step97 tgt) q s := by
  classical
  nth_rewrite 1 [← bind_pure (liftM (SecAdvance.TapeSpec.query q) :
    OracleComp SecAdvance.TapeSpec (SecAdvance.TapeSpec.Range q))]
  simp only [observe97, construct_query_bind, construct_pure, record97, List.append_nil, Bool.or_false,
    map_eq_pure_bind, pure_bind]

theorem observe97_support_value {α : Type} (history : List HMsgDecoded)
    (p : OracleComp SecAdvance.TapeSpec α) (s : TapeState97)
    (out : Observed97 α) (run : out ∈ support ((observe97 tgt) history p s)) :
    out.value ∈ support p := by
  induction p using OracleComp.inductionOn generalizing s out with
  | pure x =>
    simp only [observe97_pure, mem_support_pure_iff] at run
    subst out; simp only [mem_support_pure_iff]
  | query_bind q k ih =>
    rw [observe97_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨x, next⟩, _, tailRun⟩ := run
    rw [support_map] at tailRun
    obtain ⟨tail, ran, rfl⟩ := tailRun
    rw [mem_support_bind_iff]
    exact ⟨x, by simp, ih x next tail ran⟩

theorem observe97_blindStep_trace (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (q : GameSpec.Domain)
    (s : BlindGameState) (seen : BindingState) (ts : TapeState97)
    (out : Observed97 ((Option (GameSpec.Range q) × BlindGameState) × BindingState))
    (run : out ∈ support ((observe97 tgt) history (tapeBlindRun g ((blindStep tgt) hi q s) seen) ts)) :
    out.calls.reverse ++ digestTrace s.trace =
      digestTrace out.value.1.2.trace := by
  have observeLeft {α : Type} (r : SecAdvance.TapeSpec.Domain)
      (f : SecAdvance.TapeSpec.Range r → α) :
      ∀ o ∈ support ((observe97 tgt) history
        (tapeBlindRun g (f <$> (liftM (BlindGameSpec.query (.inl r)) : OracleComp BlindGameSpec _)) seen) ts),
        ∃ x, o.calls = SecCoverage.probes r ∧ o.value.1 = f x := by
    intro o ho
    rw [tapeBlindRun_map, tapeBlindRun_left, observe97_map_value, observe97_map_value,
      observe97_query] at ho
    simp only [Functor.map_map, support_map] at ho
    obtain ⟨step, _, rfl⟩ := ho
    exact ⟨step.1, rfl, rfl⟩
  have observeLift {α β : Type} (p : OracleComp (BlindCore.Blind Address) α)
      (f : α → β) (initial : BindingState) (tape : TapeState97) :
      ∀ o ∈ support ((observe97 tgt) history
        (tapeBlindRun g (f <$> liftBlind p) initial) tape),
        ∃ x, o.calls = [] ∧ o.value.1 = f x := by
    intro o ho
    rw [tapeBlindRun_map, tapeBlindRun_liftBlind, observe97_map_value, observe97_coins] at ho
    simp only [Functor.map_map, support_map] at ho
    obtain ⟨step, _, rfl⟩ := ho
    exact ⟨step.1, rfl, rfl⟩
  rcases q with (⟨coin | q⟩ | msg)
  · let f := fun x : World.Range (.inl coin) => (some x, s)
    obtain ⟨x, fees, value⟩ := observeLeft (.inl (.inl coin)) f out
      (by rw [map_eq_pure_bind]; exact run)
    rw [fees, value]; rfl
  · by_cases room : s.remaining = 0
    · simp only [blindStep, room, if_true, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at run
      subst out; rfl
    let next : BlindGameState := {s with remaining := s.remaining - 1, trace := q :: s.trace}
    let f := fun x : BitVec 256 => (some x, next)
    by_cases tag : tagOf q = 3
    · obtain ⟨x, fees, value⟩ := observeLeft (.inl (.inr q)) f out
        (by rw [map_eq_pure_bind]; simp only [blindStep, room, if_false, tag, if_true] at run; exact run)
      rw [fees, value]
      simp only [SecCoverage.probes, List.reverse_singleton, List.singleton_append, next,
        digestTrace, List.filter_cons, tag, BEq.rfl, if_true, f]
    · let f' := fun x : BitVec 256 × SecBlindGame.State Address =>
        (some x.1, {next with circuit := x.2})
      obtain ⟨x, fees, value⟩ := observeLift (SecBlindGame.request decode hi q s.circuit) f' seen ts out
        (by simpa only [blindStep, room, tag, if_false, f', next, map_eq_pure_bind] using run)
      rw [fees, value]
      simp only [List.reverse_nil, List.nil_append, next, f', digestTrace, List.filter_cons, beq_iff_eq,
        tag, if_false]
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, cap, if_true, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at run
      subst out; rfl
    simp only [blindStep, cap, if_false, tapeBlindRun_bind] at run
    rw [observe97_bind, mem_support_bind_iff] at run
    obtain ⟨head, headRun, tailRun⟩ := run
    have headMapped : id <$> (liftM (BlindGameSpec.query (.inl (.inr msg))) :
        OracleComp BlindGameSpec Row) = liftM (BlindGameSpec.query (.inl (.inr msg))) := id_map' _
    obtain ⟨_, fees, _⟩ := observeLeft (.inr msg) id head (by rw [headMapped]; exact headRun)
    rw [support_map] at tailRun
    obtain ⟨tail, tailRun, rfl⟩ := tailRun
    let f : Option (Bytes SIG_BYTES) × Nat × SecBlindGame.State Address →
        Option (GameSpec.Range (.inr msg)) × BlindGameState := fun x =>
      if x.2.1 > s.remaining then (none, {s with circuit := x.2.2})
      else
        let next : BlindGameState := {s with
          circuit := x.2.2
          remaining := s.remaining - x.2.1
          log := ⟨msg, x.1⟩ :: s.log }
        (some x.1, next)
    obtain ⟨⟨reply, cost, circuit⟩, tailFees, value⟩ :=
      observeLift ((openSign tgt) head.value.1 s.circuit) f head.value.2 head.state tail
        (by simp only [map_eq_pure_bind, tapeBlindRun_bind, f, apply_ite]
            simpa only [apply_ite, ite_apply, tapeBlindRun_pure] using tailRun)
    change (head.calls ++ tail.calls).reverse ++ digestTrace s.trace =
      digestTrace tail.value.1.2.trace
    rw [fees, tailFees, value]
    by_cases expensive : s.remaining < cost <;>
      simp only [SecCoverage.probes, List.nil_append, List.reverse_nil, f, gt_iff_lt, expensive, if_true, if_false]

theorem observe97_blindRun_trace {α : Type} (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (p : OracleComp GameSpec α)
    (s : BlindGameState) (seen : BindingState) (ts : TapeState97)
    (out : Observed97 ((Option α × BlindGameState) × BindingState))
    (run : out ∈ support ((observe97 tgt) history (tapeBlindRun g ((blindRun tgt) hi p s) seen) ts)) :
    out.calls.reverse ++ digestTrace s.trace =
      digestTrace out.value.1.2.trace := by
  induction p using OracleComp.inductionOn generalizing s seen ts out with
  | pure x =>
    simp only [blindRun, construct_pure, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at run
    subst out; rfl
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, tapeBlindRun_bind] at run
    rw [observe97_bind, mem_support_bind_iff] at run
    obtain ⟨step, stepRan, ran⟩ := run
    have trace := observe97_blindStep_trace g hi history q s seen ts step stepRan
    rw [support_map] at ran
    obtain ⟨tail, tailRan, rfl⟩ := ran
    cases answer : step.value.1.1 with
    | none =>
      simp only [answer, tapeBlindRun_pure, observe97_pure, mem_support_pure_iff] at tailRan
      subst tail
      simpa only [merge97, List.append_nil] using trace
    | some x =>
      simp only [answer] at tailRan
      have result := ih x step.value.1.2 step.value.2 step.state tail tailRan
      change (step.calls ++ tail.calls).reverse ++ digestTrace s.trace =
        digestTrace tail.value.1.2.trace
      rw [List.reverse_append, List.append_assoc, trace, result]

theorem observe97_blindGame_trace (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (a : F5Adversary) (Q : Nat)
    (ts : TapeState97)
    (out : Observed97 ((Option GameOutput × BlindGameState) × BindingState))
    (htgt : tgt = tableTgt g)
    (run : out ∈ support ((observe97 tgt) history (tapeBlindGame g hi a Q) ts)) :
    out.calls.reverse = digestTrace out.value.1.2.trace := by
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind] at run
  rw [observe97_bind, mem_support_bind_iff] at run
  obtain ⟨head, headRan, tailRan⟩ := run
  rw [tapeBlindRun_liftBlind, observe97_coins, support_map, startReveals_monitor] at headRan
  obtain ⟨v, hv, rfl⟩ := headRan
  rw [mem_support_pure_iff] at hv
  subst hv
  rw [support_map] at tailRan
  obtain ⟨tail, ran, rfl⟩ := tailRan
  rw [tgtOfNodes_table, ← htgt] at ran
  have trace := observe97_blindRun_trace g hi history _ _ _ ts tail ran
  simpa only [merge97, List.nil_append, digestTrace, List.filter_nil,
    List.append_nil] using trace

theorem observe97_blindGame_budget (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (history : List HMsgDecoded) (a : F5Adversary) (Q : Nat)
    (ts : TapeState97)
    (out : Observed97 ((Option GameOutput × BlindGameState) × BindingState))
    (htgt : tgt = tableTgt g)
    (run : out ∈ support ((observe97 tgt) history (tapeBlindGame g hi a Q) ts)) :
    out.calls.length ≤ Q - KEYGEN_CALLS := by
  have length := congrArg List.length (observe97_blindGame_trace g hi history a Q ts out htgt run)
  rw [List.length_reverse] at length
  rw [length]
  exact (List.length_filter_le _ _).trans
    (tapeBlindGame_budget g hi a Q _ (observe97_support_value history _ ts out run))


end ShrincsGolfCandidate.F5_2871.SecFinish
