-- Adapted from submission 62ad48fd (Apache 2.0).
import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness

/-!
# `M167_2832` Budgets (`Budgets.lean`)

Exports the three competition budget & completeness statements parameterized over any RV64IM
`(layout : Layout) (image : Program → Riscv.Image)` satisfying `OutputRefines` and `CompRefines`:
- `submission_completeness`: `(m167Sub layout image).Completeness` (`≥ 1 - 2^-128`)
- `submission_compressionBudgets`: `(m167Sub layout image).CompressionBudgets`
  (keygen and sign stopped exponential moments; sign `E[2^(16 N / 3,744,996)] ≤ 2^16`)
- `submission_verificationCompressionLimit`: `(m167Sub layout image).VerificationCompressionLimit`
  (verify `≤ 2,314`, cross-multiplication slack 3,926)
-/
namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := sorry

/-- **Completeness.** -/
theorem submission_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (m167Sub layout image).Completeness := sorry

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := sorry

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := sorry

/-- An unreached signer is charged nothing (abstract submission: no run is ever unfolded). -/
private theorem evalWithAnswerFn_honest_sign_comp_none (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output = none) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = 0 := sorry

private theorem compBlocks_idealProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : CompactSig) :
    compBlocks h (idealProgram .verify (msg, pk, sig)) ≤ VERIFY_COMPS := sorry

/-- A skipped signer costs zero. Its direct-run moment includes all failures. -/
private theorem honest_sign_charge {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).compressions .sign =
      if (evalWithAnswerFn h (keygenIdeal sk)).isSome then compBlocks h (signIdeal sk msg) else 0 := sorry

/-- Key generation, unlike signing, is always reached. The direct computation
includes the actual paid nonzero joins, including all misses on exhaustion. -/
private theorem honest_keygen_charge {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).compressions .keygen =
      compBlocks h (keygenIdeal sk) := sorry

private theorem moment_pow (b n : Nat) :
    (2 : ENNReal)^((COMPRESSION_TAIL_PARAMETER : ℝ) * n / b) =
      ((2 : ENNReal)^((COMPRESSION_TAIL_PARAMETER : ℝ) / b))^n := sorry

/-- **Compression budgets**, including paid failures and unreached programs. -/
theorem submission_compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image) :
    (m167Sub layout image).CompressionBudgets := sorry

/-- **Verification compression limit**: every verify run spends `≤ 2,314` blocks and
    `5024 · 2314 ≤ 4121 · 2822`. -/
theorem submission_verificationCompressionLimit {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) :
    (m167Sub layout image).VerificationCompressionLimit := sorry

end ShrincsGolfCandidate.M167_2832.Budgets
