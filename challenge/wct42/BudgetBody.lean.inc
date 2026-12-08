/-- The full moment proof needs no average-time assumption about successful signing:
the keygen result and the two fixed-function charges suffice for every secret and message. -/
theorem budget_transfer42 (small big : Submission)
    (keyOut : ∀ h : Hash, ∀ sk : SecretKey,
      (evalWithAnswerFn h (small.run .keygen sk)).output=(evalWithAnswerFn h (big.run .keygen sk)).output)
    (keyCost : ∀ h : Hash, ∀ sk : SecretKey,
      (evalWithAnswerFn h (small.run .keygen sk)).compressions=(evalWithAnswerFn h (big.run .keygen sk)).compressions)
    (signCost : ∀ h : Hash, ∀ sk m,
      (evalWithAnswerFn h (small.run .sign (sk,m))).compressions=(evalWithAnswerFn h (big.run .sign (sk,m))).compressions)
    (original : big.CompressionBudgets) : small.CompressionBudgets := by
  intro sk p b hb
  have hp : p≠.verify := by intro eq; subst p; cases hb
  let f : Nat → ENNReal := fun n => (2 : ENNReal)^((COMPRESSION_TAIL_PARAMETER : ℝ)*(n : ℝ)/b)
  let project : HonestResult → Nat := fun r => r.compressions p
  have each (m : Message) :
      expectedValue (withRandomOracle (small.honest sk m)) (fun r => f (project r)) =
      expectedValue (withRandomOracle (big.honest sk m)) (fun r => f (project r)) := by
    calc
      _ = expectedValue (withRandomOracle (project <$> small.honest sk m)) f := by
        rw [withRandomOracle_map,expectedValue_map]
      _ = expectedValue (withRandomOracle (project <$> big.honest sk m)) f := by
        apply ShrincsGolfCandidate.Wct5.Budgets.expectedValue_withRandomOracle_congr
        intro h
        rw [evalWithAnswerFn_map,evalWithAnswerFn_map]
        exact budget_coordinates42 small big h sk m (keyOut h sk) (keyCost h sk) (signCost h sk m) p hp
      _ = _ := by rw [withRandomOracle_map,expectedValue_map]
  have ok := original sk p b hb
  rw [expectedValue_bind] at ok ⊢
  exact (congrArg (expectedValue ($ᵗ Message : ProbComp Message)) (funext each)).le.trans ok
