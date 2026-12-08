-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness

/-!
# `M167_2832` Budgets (`Budgets.lean`)

Exports the three competition budget & completeness statements parameterized over any RV64IM
`(layout : Layout) (image : Program → Riscv.Image)` satisfying `OutputRefines` and `CompRefines`:
- `submission_completeness`: `(m167Sub layout image).Completeness` (`≥ 1 - 2^-128`)
- `submission_compressionBudgets`: `(m167Sub layout image).CompressionBudgets`
  (keygen `E[2^(16 N / 395,263)] ≤ 2^16`; sign `E[2^(16 N / 3,744,996)] ≤ 2^16`)
- `submission_verificationCompressionLimit`: `(m167Sub layout image).VerificationCompressionLimit`
<<<<<<< ours
  (verify `≤ 2,322`, `5024 · 2322 = 11,665,728 ≤ 11,666,551 = 4121 · 2831`)
||||||| base
  (verify `≤ 2,322`, `5024 · 2322 = 11,665,728 ≤ 11,670,672 = 4121 · 2832`)
=======
  (verify `≤ 2,317`, `5024 · 2317 = 11,640,608 ≤ 11,641,825 = 4121 · 2825`)
>>>>>>> theirs
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := by
  rw [withRandomOracle, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, ev_map]
  rfl

/-- **Completeness.** -/
theorem submission_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (m167Sub layout image).Completeness :=
  completeness_core href

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

/-- An unreached signer is charged nothing (abstract submission: no run is ever unfolded). -/
private theorem evalWithAnswerFn_honest_sign_comp_none (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output = none) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = 0 := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | some pk => rw [hkgOut] at hkg; cases hkg
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte]

private theorem compBlocks_idealProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : CompactSig) :
    compBlocks h (idealProgram .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
  (compBlocks_map h (fun ok : Bool => if ok then some () else none) (verifyIdeal pk msg sig)).trans_le
    (compBlocks_verifyIdeal_le h pk msg sig)

/-- A skipped signer costs zero. Its direct-run moment includes all failures. -/
private theorem honest_sign_charge {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).compressions .sign =
      if (evalWithAnswerFn h (keygenIdeal sk)).isSome then compBlocks h (signIdeal sk msg) else 0 := by
  have hk : (evalWithAnswerFn h ((m167Sub layout image).run .keygen sk)).output =
      evalWithAnswerFn h (keygenIdeal sk) := href h .keygen sk
  cases e : evalWithAnswerFn h (keygenIdeal sk) with
  | none =>
    rw [e] at hk
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact evalWithAnswerFn_honest_sign_comp_none _ h sk msg hk
  | some pk =>
    simp only [Option.isSome_some, ↓reduceIte]
    exact evalWithAnswerFn_honest_sign_comp_aux _ h sk msg _ (by rw [hk, e]; rfl)
      (hcomp h .sign (sk,msg))

/-- Key generation, unlike signing, is always reached. The direct computation
includes the actual paid nonzero joins, including all misses on exhaustion. -/
private theorem honest_keygen_charge {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).compressions .keygen =
      compBlocks h (keygenIdeal sk) :=
  evalWithAnswerFn_honest_keygen_comp_aux _ h sk msg _ (hcomp h .keygen sk)

private theorem moment_pow (b n : Nat) :
    (2 : ENNReal)^((COMPRESSION_TAIL_PARAMETER : ℝ) * n / b) =
      ((2 : ENNReal)^((COMPRESSION_TAIL_PARAMETER : ℝ) / b))^n := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]

/-- **Compression budgets**, including paid failures and unreached programs. -/
theorem submission_compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image) :
    (m167Sub layout image).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  let honestM := (m167Sub layout image).honest sk msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget; subst hbudget
    simp_rw [moment_pow]
    change expectedValue (withRandomOracle honestM) (fun r => zKey ^ r.compressions .keygen) ≤ _
    let direct := Prod.snd <$> countBlocks (keygenIdeal sk)
    refine (expectedValue_withRandomOracle_le honestM direct _ (fun n => zKey^n) ?_).trans ?_
    · intro h
      simp only [honestM, direct, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks, honest_keygen_charge hcomp] <;>
        exact le_rfl
    · rw [expectedValue_countBlocks_eq_V]
      exact (V_keygenIdeal_pilot sk).trans (by norm_num [COMPRESSION_TAIL_PARAMETER])
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget; subst hbudget
    simp_rw [moment_pow]
    change expectedValue (withRandomOracle honestM) (fun r => zSign ^ r.compressions .sign) ≤ _
    let direct := Prod.snd <$> countBlocks (signIdeal sk msg)
    refine (expectedValue_withRandomOracle_le honestM direct _ (fun n => zSign^n) ?_).trans ?_
    · intro h
      apply pow_le_pow_right₀ one_le_zSign
      simp only [honestM, direct, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks,
        honest_sign_charge href hcomp]
      split <;> simp
    · rw [expectedValue_countBlocks_eq_V]
      exact V_signIdeal_le sk msg

<<<<<<< ours
/-- **Verification compression limit**: every verify run spends `≤ 2,322` blocks and
    `5024 · 2322 ≤ 4121 · 2831`. -/
||||||| base
/-- **Verification compression limit**: every verify run spends `≤ 2,322` blocks and
    `5024 · 2322 ≤ 4121 · 2832`. -/
=======
/-- **Verification compression limit**: every verify run spends `≤ 2,317` blocks and
    `5024 · 2317 ≤ 4121 · 2825`. -/
>>>>>>> theirs
theorem submission_verificationCompressionLimit {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) :
    (m167Sub layout image).VerificationCompressionLimit := by
  intro h input
  rw [hcomp h .verify input]
  rcases input with ⟨msg, pk, sig⟩
  have hle : compBlocks h (idealProgram .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
    compBlocks_idealProgram_verify_le h msg pk sig
  have hlim : VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_COMPS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * (m167Sub layout image).sizes.signature := by
    change 5024 * VERIFY_COMPS_CERT ≤ 4121 * S_BYTES_CERT
    rw [Nat.mul_comm]
    exact verify_le_budget
  exact le_trans (Nat.mul_le_mul_left _ hle) hlim

end ShrincsGolfCandidate.M167_2832.Budgets
