import ShrincsGolfCandidate.F5_2871.Salt97.Laws
import ShrincsGolfCandidate.F5_2871.SecFinishTail

/-!
# The tag-3 budget of the blind game, at path level

`tapeBlindGame g hi a Q` makes at most `Q - KEYGEN_CALLS` raw tag-3 hash queries on every execution path
(`Salt97Laws.Tag3Bound`, quantified over all answers):

* `blindStep` checks `remaining ≠ 0` before a tag-3 query and decrements `remaining` with it;
* coins, signing rows, the other hash queries and every monitored blind query issue no tag-3 tape query,
  and no step increases `remaining`.

Main result: `tapeBlindGame_tag3`.
-/

set_option linter.constructorNameAsVariable false

namespace ShrincsGolfCandidate.F5_2871.SecFinish

open ShrincsGolf OracleComp OracleSpec
open Requests Spec
open SecBlindGame (Address)
open Salt97Laws (Tag3Bound)

variable {tgt : Nat → Nat}

theorem tag3_pure {α : Type} (x : α) (n : Nat) :
    Tag3Bound (pure x : OracleComp SecAdvance.TapeSpec α) n := by
  simp only [Tag3Bound, construct_pure]

theorem tag3_mono {α : Type} (p : OracleComp SecAdvance.TapeSpec α) :
    ∀ {n m : Nat}, Tag3Bound p n → n ≤ m → Tag3Bound p m := by
  induction p using OracleComp.inductionOn with
  | pure x => intro n m _ _; exact tag3_pure x m
  | query_bind q k ih =>
    intro n m h hnm
    rcases q with ((c | q') | msg)
    · simp only [Tag3Bound, construct_query_bind] at h ⊢
      exact fun u => ih u (h u) hnm
    · by_cases t : tagOf q' = 3
      · simp only [Tag3Bound, construct_query_bind, t, if_true] at h ⊢
        exact ⟨by omega, fun u => ih u (h.2 u) (by omega)⟩
      · simp only [Tag3Bound, construct_query_bind, t, if_false] at h ⊢
        exact fun u => ih u (h u) hnm
    · simp only [Tag3Bound, construct_query_bind] at h ⊢
      exact fun u => ih u (h u) hnm

/-- Coins lifted into the tape spec issue no tag-3 query. -/
theorem tag3_coins_bind {α β : Type} (p : ProbComp α) (k : α → OracleComp SecAdvance.TapeSpec β)
    (n : Nat) (tail : ∀ a, Tag3Bound (k a) n) :
    Tag3Bound ((liftM p : OracleComp SecAdvance.TapeSpec α) >>= k) n := by
  induction p using OracleComp.inductionOn with
  | pure a => rw [liftM_pure, pure_bind]; exact tail a
  | query_bind q f ih =>
    rw [liftM_bind, bind_assoc]
    change Tag3Bound (SecAdvance.TapeSpec.query (.inl (.inl q)) >>= fun x => liftM (f x) >>= k) n
    simp only [Tag3Bound, construct_query_bind]
    exact fun u => ih u

/-- A tape query that is not a tag-3 hash query keeps the budget. -/
theorem tag3_tapeQuery {β : Type} (g : BlindCore.Table Address) (q : SecAdvance.TapeSpec.Domain)
    (state : BindingState)
    (k : SecAdvance.TapeSpec.Range q × BindingState → OracleComp SecAdvance.TapeSpec β) (n : Nat)
    (tail : ∀ z, Tag3Bound (k z) n) (free : ∀ q', q = .inl (.inr q') → tagOf q' ≠ 3) :
    Tag3Bound (tapeBlindRun g (BlindGameSpec.query (.inl q)) state >>= k) n := by
  change Tag3Bound ((SecAdvance.TapeSpec.query q >>= fun x => pure (x, state)) >>= k) n
  rw [bind_assoc]
  simp only [pure_bind]
  rcases q with ((c | q') | msg)
  · simp only [Tag3Bound, construct_query_bind]
    exact fun u => tail (u, state)
  · have t := free q' rfl
    simp only [Tag3Bound, construct_query_bind, t, if_false]
    exact fun u => tail (u, state)
  · simp only [Tag3Bound, construct_query_bind]
    exact fun u => tail (u, state)

/-- A tag-3 hash query spends one unit of a positive budget. -/
theorem tag3_tapeQuery_tag {β : Type} (g : BlindCore.Table Address) (q : Query) (t : tagOf q = 3)
    (state : BindingState)
    (k : SecAdvance.TapeSpec.Range (.inl (.inr q)) × BindingState → OracleComp SecAdvance.TapeSpec β)
    (n : Nat) (pos : 0 < n) (tail : ∀ z, Tag3Bound (k z) (n - 1)) :
    Tag3Bound (tapeBlindRun g (BlindGameSpec.query (.inl (.inl (.inr q)))) state >>= k) n := by
  change Tag3Bound ((SecAdvance.TapeSpec.query (.inl (.inr q)) >>= fun x => pure (x, state)) >>= k) n
  rw [bind_assoc]
  simp only [pure_bind, Tag3Bound, construct_query_bind, t, if_true]
  exact ⟨pos, fun u => tail (u, state)⟩

/-- Monitored blind queries run on coins only. -/
theorem tag3_liftBlind {γ β : Type} (g : BlindCore.Table Address)
    (p : OracleComp (BlindCore.Blind Address) γ) (state : BindingState)
    (k : γ × BindingState → OracleComp SecAdvance.TapeSpec β) (n : Nat)
    (tail : ∀ z, Tag3Bound (k z) n) :
    Tag3Bound (tapeBlindRun g (liftBlind p) state >>= k) n := by
  rw [tapeBlindRun_liftBlind]
  exact tag3_coins_bind _ k n tail

theorem tag3_tapeBlindRun_pure {α β : Type} (g : BlindCore.Table Address) (x : α)
    (state : BindingState) (k : α × BindingState → OracleComp SecAdvance.TapeSpec β) (n : Nat)
    (tail : Tag3Bound (k (x, state)) n) :
    Tag3Bound (tapeBlindRun g (pure x) state >>= k) n := by
  simp only [tapeBlindRun, simulateQ_pure, StateT.run_pure, pure_bind]
  exact tail

/-- One blind step: the continuation gets the budget left in the step's output state. -/
theorem tag3_blindStep {β : Type} (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (q : GameSpec.Domain) (s : BlindGameState)
    (state : BindingState)
    (f : (Option (GameSpec.Range q) × BlindGameState) × BindingState → OracleComp SecAdvance.TapeSpec β)
    (tail : ∀ z, Tag3Bound (f z) z.1.2.remaining) :
    Tag3Bound (tapeBlindRun g ((blindStep tgt) hi q s) state >>= f) s.remaining := by
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [blindStep, tapeBlindRun_bind, bind_assoc]
    refine tag3_tapeQuery g (.inl (.inl coin)) state _ _ (fun x => ?_) (by intro q' h; cases h)
    exact tag3_tapeBlindRun_pure g _ _ _ _ (tail _)
  · by_cases room : s.remaining = 0
    · simp only [blindStep, if_pos room]
      exact tag3_tapeBlindRun_pure g _ _ _ _ (tail _)
    by_cases digest : tagOf q = 3
    · simp only [blindStep, room, if_false, digest, if_true, tapeBlindRun_bind, bind_assoc]
      refine tag3_tapeQuery_tag g q digest state _ _ (by omega) (fun x => ?_)
      exact tag3_tapeBlindRun_pure g _ _ _ _ (tail _)
    · simp only [blindStep, room, digest, if_false, tapeBlindRun_bind, bind_assoc]
      refine tag3_liftBlind g _ state _ _ ?_
      rintro ⟨⟨response, circuit⟩, seen⟩
      exact tag3_tapeBlindRun_pure g _ _ _ _ (tag3_mono _ (tail _) (Nat.sub_le _ _))
  · by_cases cap : LIFETIME ≤ s.log.length
    · simp only [blindStep, if_pos cap]
      exact tag3_tapeBlindRun_pure g _ _ _ _ (tail _)
    simp only [blindStep, cap, if_false, tapeBlindRun_bind, bind_assoc]
    refine tag3_tapeQuery g (.inr msg) state _ _ (fun x => ?_) (by intro q' h; cases h)
    refine tag3_liftBlind g ((openSign tgt) x.1 s.circuit) x.2 _ _ ?_
    rintro ⟨⟨reply, cost, circuit⟩, seen⟩
    by_cases expensive : s.remaining < cost
    · simp only [gt_iff_lt, if_pos expensive]
      exact tag3_tapeBlindRun_pure g _ _ _ _ (tail _)
    · simp only [gt_iff_lt, expensive, if_false]
      exact tag3_tapeBlindRun_pure g _ _ _ _ (tag3_mono _ (tail _) (Nat.sub_le _ _))

theorem tag3_blindRun {α : Type} (g : BlindCore.Table Address)
    (hi : SecBlindGame.HighTable Address) (p : OracleComp GameSpec α)
    (s : BlindGameState) (state : BindingState) :
    Tag3Bound (tapeBlindRun g ((blindRun tgt) hi p s) state) s.remaining := by
  induction p using OracleComp.inductionOn generalizing s state with
  | pure x =>
    simp only [blindRun, construct_pure, tapeBlindRun, simulateQ_pure, StateT.run_pure]
    exact tag3_pure _ _
  | query_bind q k ih =>
    simp only [blindRun, construct_query_bind, tapeBlindRun_bind]
    refine tag3_blindStep g hi q s state _ ?_
    rintro ⟨⟨answer, next⟩, seen⟩
    cases answer with
    | none =>
      trivial
    | some x => exact ih x next seen

/-- **Path-level tag-3 budget.** Every execution path of the tape blind game makes at most
`Q - KEYGEN_CALLS` raw tag-3 hash queries. -/
theorem tapeBlindGame_tag3 (g : BlindCore.Table Address) (hi : SecBlindGame.HighTable Address)
    (a : F5Adversary) (Q : Nat) :
    Tag3Bound (tapeBlindGame g hi a Q) (Q - KEYGEN_CALLS) := by
  simp only [tapeBlindGame, blindGame, tapeBlindRun_bind]
  refine tag3_liftBlind g _ _ _ _ (fun out => ?_)
  have key := tag3_blindRun (tgt := tgtOfNodes out.1.2.1 out.1.2.2) g hi
    (queryGame a (packNode16 (merkleWords out.1.1)))
    ⟨⟨startSeen out.1.1 out.1.2.1 out.1.2.2, ∅⟩, Q - KEYGEN_CALLS, [], []⟩ out.2
  exact key

end ShrincsGolfCandidate.F5_2871.SecFinish
