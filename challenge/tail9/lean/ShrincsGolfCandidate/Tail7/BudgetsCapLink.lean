import ShrincsGolfCandidate.Tail7.BudgetsCap
import ShrincsGolfCandidate.Tail7.Completeness

/-! Link check: `keygenIdeal7_none_le` has exactly the type of `completeness7`'s hypothesis `hCap`. -/

namespace ShrincsGolfCandidate.Tail7.Completeness

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Tail7
open ShrincsGolfCandidate.Tail7.Security
open scoped BigOperators ENNReal

/-- `hCap` of `completeness7`, stated as there, from the budgets package. -/
theorem hCap_of_budgets :
    ∀ sk : SecretKey, Pr[= none | withRandomOracle (keygenIdeal7 sk)] ≤ ENNReal.ofReal ((1 / 2) ^ 130) :=
  ShrincsGolfCandidate.Tail7.Budgets.keygenIdeal7_none_le

/-- `completeness7` accepts it as its `hCap` argument. -/
example (layout : Layout) (image : Program → Riscv.Image) :=
  completeness7 layout image (hCap := ShrincsGolfCandidate.Tail7.Budgets.keygenIdeal7_none_le)

end ShrincsGolfCandidate.Tail7.Completeness
