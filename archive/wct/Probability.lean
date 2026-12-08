import ShrincsGolfCandidate.WctCompact.Counted

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec ShrincsGolfCandidate.Wct5.Security.FiniteTable
variable {I : Type} {W : OracleSpec.{0,0} I} {M : Type → Type} [Monad M] [LawfulMonad M]
variable {σ α β : Type}

/-- Terminal relabeling commutes with any lawful oracle interpreter, even one that mutates its own state. -/
theorem terminal_map (H : QueryImpl W M) (f : α → β) (p : OracleComp W α) :
    simulateQ H (f <$> p) = f <$> simulateQ H p := by
  induction p using PFunctor.FreeM.induction with
  | pure x =>
    change pure (f x) = f <$> (pure x : M α)
    rw [map_pure]
  | lift_bind q next ih =>
    change (H q >>= fun u => simulateQ H (f <$> next u)) =
      f <$> (H q >>= fun u => simulateQ H (next u))
    rw [map_bind]
    exact congrArg (fun k => H q >>= k) (funext ih)

/-- Applies to the organizer's shared lazy oracle and its actual cache, regardless of the initial table. -/
theorem counted_state_relabel (H : QueryImpl World (StateT σ M)) (initial : σ)
    (f : α → β) (p : OracleComp World α) (used : Nat) :
    (simulateQ H (count (f <$> p) used)).run' initial =
      (fun r : α × Nat => (f r.1,r.2)) <$> (simulateQ H (count p used)).run' initial := by
  change (simulateQ H (count (PFunctor.FreeM.map f p) used)).run' initial = _
  rw [counted_relabel]
  change (simulateQ H ((fun r : α × Nat => (f r.1,r.2)) <$> count p used)).run' initial = _
  rw [terminal_map]
  simp only [StateT.run'_eq,StateT.run_map,Functor.map_map]

def budgetEvent (Q : Nat) (r : Bool × Nat) : Prop := r.1=true ∧ r.2≤Q

omit [LawfulMonad M] in
/-- The budgeted success of either projection can be compared with *any* event measure satisfying
the two ordinary laws below. No independence of cache entries, finite supports or signs is needed. -/
theorem event_domination {T : Type} [LE T]
    (mass : {a : Type} → M a → (a → Prop) → T)
    (mapLaw : ∀ {a b : Type} (f : a → b) (p : M a) (e : b → Prop),
      mass (f <$> p) e = mass p (fun x => e (f x)))
    (monoLaw : ∀ {a : Type} (p : M a) (e e' : a → Prop),
      (∀ x, e x → e' x) → mass p e ≤ mass p e')
    (joint : M (Votes × Nat)) (Q : Nat) :
    mass ((fun r : Votes × Nat => (r.1.compact,r.2)) <$> joint) (budgetEvent Q) ≤
      mass ((fun r : Votes × Nat => (r.1.full,r.2)) <$> joint) (budgetEvent Q) := by
  rw [mapLaw,mapLaw]
  exact monoLaw _ _ _ (fun r => within_budget r Q)

end ShrincsGolfCandidate.WctCompact
