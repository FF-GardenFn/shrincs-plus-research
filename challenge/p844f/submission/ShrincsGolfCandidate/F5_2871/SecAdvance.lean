import ShrincsGolfCandidate.F5_2871.SecAdvanceBase

/-!
# Advance observation (SALT97)

`advanceObserved` records the raw probes and the `AdvanceMark` of a run under `programmed` (fresh row draws). Under SALT97 the
F5 escrow (`Selective.deposit` / `raw_charge` / `sign_charge`, one 2^-129 salt guess per entry) and its amortised
`advance_monitor_bound` are REMOVED: with a 97-bit salt an early hit is no longer billed per raw query; it is flagged and
replayed (`Salt97.FlagStep.raw97`), and the remaining losses are bounded by the flag coupling
(`SecFinish.Salt97P.FlagCoupling`, `ha97_of_coupling`, `Salt97Top.planted_bound_of_monitor97`).
-/

namespace ShrincsGolfCandidate.F5_2871.SecAdvance

open ShrincsGolf Requests SecCodec Spec BgsCode OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.F5_2871.BlindCore

private def probes : TapeSpec.Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

variable (tgt) in
private def AdvanceMark (s : SecAdvance.State) :
    (q : TapeSpec.Domain) → TapeSpec.Range q → Prop
  | .inr m, r => s.signed m = none ∧ (SecAdvance.advance tgt) s m r
  | _, _ => False


structure AdvanceObserved (α : Type) where
  output : α
  state : SecAdvance.State
  calls : List Query
  hit : Bool

variable (tgt) in
noncomputable def advanceObserved {α : Type} (p : OracleComp TapeSpec α) :
    SecAdvance.State → ProbComp (AdvanceObserved α) := by
  classical
  exact OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← ((programmed tgt) q).run s
    (fun z => {z with
      calls := probes q ++ z.calls
      hit := decide ((AdvanceMark tgt) s q v) || z.hit}) <$> rec v s') p


private theorem advanceObserved_query {α : Type} (q : TapeSpec.Domain)
    (k : TapeSpec.Range q → OracleComp TapeSpec α) (s : SecAdvance.State) :
    (advanceObserved tgt) ((TapeSpec.query q : OracleComp TapeSpec _) >>= k) s =
      (((programmed tgt) q).run s >>= fun x =>
        (fun z => {z with
          calls := probes q ++ z.calls
          hit := @decide ((AdvanceMark tgt) s q x.1) (Classical.propDecidable _) || z.hit}) <$>
        (advanceObserved tgt) (k x.1) x.2) := by
  simp only [advanceObserved, construct_query_bind]


end ShrincsGolfCandidate.F5_2871.SecAdvance
