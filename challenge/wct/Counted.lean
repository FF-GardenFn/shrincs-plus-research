import ShrincsGolfCandidate.WctCompact.GameCore
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-- The organizer's exact counter commutes with relabeling the terminal result.
Includes cache hits and every honest, adversarial and final HASH; private coins are forwarded. -/
theorem counted_relabel {α β : Type} (f : α → β) (p : OracleComp World α) (used : Nat) :
    count (PFunctor.FreeM.map f p) used =
      PFunctor.FreeM.map (fun r : α × Nat => (f r.1,r.2)) (count p used) := by
  induction p using PFunctor.FreeM.induction generalizing used with
  | pure x => rfl
  | lift_bind q next ih =>
    change PFunctor.FreeM.liftBind q (fun u => count (PFunctor.FreeM.map f (next u)) (used+hashCost q)) =
      PFunctor.FreeM.liftBind q (fun u => PFunctor.FreeM.map _ (count (next u) (used+hashCost q)))
    exact congrArg (PFunctor.FreeM.liftBind q) (funext (fun u => ih u (used+hashCost q)))

theorem counted_games {little big : OracleComp World Bool} {joint : OracleComp World Votes}
    (left : little=Votes.compact <$> joint) (right : big=Votes.full <$> joint) (used : Nat) :
    ∃ together : OracleComp World (Votes × Nat),
      count little used = PFunctor.FreeM.map (fun r => (r.1.compact,r.2)) together ∧
      count big used = PFunctor.FreeM.map (fun r => (r.1.full,r.2)) together :=
  ⟨count joint used,left ▸ counted_relabel Votes.compact joint used,right ▸ counted_relabel Votes.full joint used⟩

theorem within_budget (r : Votes × Nat) (Q : Nat) :
    r.1.compact=true ∧ r.2≤Q → r.1.full=true ∧ r.2≤Q :=
  fun h => ⟨r.1.inclusion h.1,h.2⟩

end ShrincsGolfCandidate.WctCompact
