import ShrincsGolfCandidate.Tail7.Security.AbsSum
import ShrincsGolfCandidate.Tail7.Security.Static

/-!
# Tail7 security: the game-level reduction with program variables (package `Abs`)

Tail7's security experiment is reduced, oracle by oracle, to the parent's trimmed game run by a wrapper
adversary on the swapped oracle, weighted by the event `Fpar`; summed over the search counter and closed by
the weighted parent theorem (`WPT`, taken as a hypothesis) it gives `IdealSecure` for Tail7's ideal programs
(`tail7/SECURITY-ROUTE.md`, sections 2 and 7).

Every heavy lemma takes the programs as variables (`P7 : Programs sizes7`, `P : Programs bgs4Sizes`), so
neither the elaborator nor the kernel can evaluate a program (key generation alone is a 390,079-call tree
build). The concrete programs enter only in this file, once:

* `AbsSwap.lean`: §1 fixed-oracle tools, §2 swap invariance of the uniform table, §4 `fpar_sum_le_one`.
* `AbsWrap.lean`: §3 the wrapper adversary `wrapAdv completeM c adv` and its step equations.
* `AbsCore.lean`, `AbsCouple.lean`, `AbsOne.lean`: §5 `core_interact` (the interaction), `fixed_sk_le`
  (one key), for program variables.
* `AbsSum.lean`: `AbsFacts`, `WPTA`, `fixed_le_sumA`, `experiment_le_sumA`, `idealSecureA`, for program
  variables.
* this file: `ReduceFacts`, `WPT`, the six program equations (each `rfl` on one constructor), the facts for
  the variables discharged from `ReduceFacts` (`absFacts`), and `fixed_le_sum`, `experiment_le_sum`,
  `idealSecure7` for `idealProgram7` and `idealProgram`.
-/

namespace ShrincsGolfCandidate.Tail7.Security.Abs

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

-- As in `FiniteTable`: never unfold a footprint (its coin branches range over all answers).
attribute [local irreducible] footprint

/-! ### The facts and the weighted parent theorem, for the concrete programs -/

/-- The facts the reduction consumes, proved by the `Static` and `Complete` packages. -/
structure ReduceFacts (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES)) :
    Prop where
  hInv : ∀ c : Nat, c < 2 ^ 64 → Function.Involutive (swapQ c)
  hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
    (winner h s = some c ↔ Fpar c (swapHash c h) s)
  hFpar : ∀ (c : Nat) (h : Hash) (s : BitVec 128), evalWithAnswerFn h (fparM c s) = decide (Fpar c h s)
  hKg : ∀ (h : Hash) (sk : SecretKey) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (keygenIdeal7 sk) = evalWithAnswerFn (swapHash c h) (keygenIdeal sk)
  hKgNone : ∀ (h : Hash) (sk : SecretKey), winner h (skSeedOf sk) = none →
    evalWithAnswerFn h (keygenIdeal7 sk) = none
  hSg : ∀ (h : Hash) (sk : SecretKey) (m : Message) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (signIdeal7 (sk, m)) = (evalWithAnswerFn (swapHash c h) (signIdeal (sk, m))).map dropByte
  hKgCalls : ∀ (h : Hash) (sk : SecretKey), KEYGEN_CALLS + 3 ≤ calls h (keygenIdeal7 sk)
  hVf : ∀ (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
    evalWithAnswerFn h (verifyIdeal7 (m, pk, s)) =
      evalWithAnswerFn h (verifyIdeal (m, pk, evalWithAnswerFn h (completeM m s)))
  hVfSwap : ∀ (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES),
    evalWithAnswerFn (swapHash c h) (verifyIdeal x) = evalWithAnswerFn h (verifyIdeal x)
  hCmSwap : ∀ (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES),
    evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s)
  hDrop : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), dropByte (evalWithAnswerFn h (completeM m s)) = s
  hCmCalls : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), calls h (completeM m s) ≤ 2367

/-- The weighted parent theorem at the meeting point (`WeightGame.lean`), a hypothesis here. -/
def WPT : Prop :=
  ∀ (adv : Adversary bgs4Sizes) (Q c : Nat), 1 ≤ Q → Q ≤ 2 ^ 127 → c < SEARCH_CAP →
    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅]

/-! ### The program equations (one constructor each) and two facts about the real programs -/

theorem idealProgram7_keygen (sk : SecretKey) : idealProgram7 .keygen sk = keygenIdeal7 sk := rfl

theorem idealProgram7_sign (sk : SecretKey) (m : Message) :
    idealProgram7 .sign (sk, m) = signIdeal7 (sk, m) := rfl

theorem idealProgram7_verify (x : Message × PublicKey × Bytes S7_BYTES) :
    idealProgram7 .verify x = verifyIdeal7 x := rfl

theorem idealProgram_keygen (sk : SecretKey) : idealProgram .keygen sk = keygenIdeal sk := rfl

theorem idealProgram_sign (sk : SecretKey) (m : Message) :
    idealProgram .sign (sk, m) = signIdeal (sk, m) := rfl

theorem idealProgram_verify (x : Message × PublicKey × Bytes S_BYTES) :
    idealProgram .verify x = verifyIdeal x := rfl

/-- The parent's verifier makes at most `2367` hash calls on any input (`compBlocks_verifyIdeal_le`). -/
theorem calls_verifyIdeal_le (h : Hash) (x : Message × PublicKey × Bytes S_BYTES) :
    calls h (verifyIdeal x) ≤ 2367 :=
  (calls_le_compBlocks h _).trans (compBlocks_verifyIdeal_le h x)

/-- The budget the reduction uses is below key generation's proved call count. -/
theorem budget_le_keygenCalls : (4734 : Nat) ≤ KEYGEN_CALLS + 3 := by
  unfold KEYGEN_CALLS; norm_num

/-! ### The facts for the variables, at the concrete programs -/

theorem absFacts (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (F : ReduceFacts completeM) : AbsFacts completeM idealProgram7 idealProgram where
  hInv := F.hInv
  hWin := F.hWin
  hFpar := F.hFpar
  hKg := fun h sk c hw => by
    rw [idealProgram7_keygen, idealProgram_keygen]
    exact F.hKg h sk c hw
  hKgNone := fun h sk hw => by
    rw [idealProgram7_keygen]
    exact F.hKgNone h sk hw
  hSg := fun h sk m c hw => by
    rw [idealProgram7_sign, idealProgram_sign]
    exact F.hSg h sk m c hw
  hKgCalls := fun h sk => by
    rw [idealProgram7_keygen]
    exact le_trans budget_le_keygenCalls (F.hKgCalls h sk)
  hVf := fun h m pk s => by
    rw [idealProgram7_verify, idealProgram_verify]
    exact F.hVf h m pk s
  hVfSwap := fun c h x => by
    rw [idealProgram_verify]
    exact F.hVfSwap c h x
  hCmSwap := F.hCmSwap
  hDrop := F.hDrop
  hCmCalls := F.hCmCalls
  hVfCalls := fun h x => by
    rw [idealProgram_verify]
    exact calls_verifyIdeal_le h x
  hSgPos := fun h sk m => by
    rw [idealProgram7_sign]
    exact calls_signIdeal7_pos h sk m

/-! ### The concrete statements -/

/-- **The per-oracle inequality.** For every fixed oracle `h`, Tail7's counted game wins within `Q` with at
    most the sum over counters of the wrapper's weighted trimmed-game wins on `swapHash c h`. -/
theorem fixed_le_sum (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (F : ReduceFacts completeM) (h : Hash) (adv : Adversary sizes7) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game idealProgram7 adv) 0] ≤
      ∑ c ∈ Finset.range SEARCH_CAP,
        Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedW idealProgram Q (wrapAdv completeM c adv) c)] :=
  fixed_le_sumA completeM idealProgram7 idealProgram (absFacts completeM F) h adv Q

/-- **The reduction.** Tail7's experiment wins within `Q` with at most the sum over counters of the
    wrapper's weighted trimmed-game wins under the uniform oracle. -/
theorem experiment_le_sum (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (F : ReduceFacts completeM) (adv : Adversary sizes7) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram7 adv] ≤
      ∑ c ∈ Finset.range SEARCH_CAP,
        Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q (wrapAdv completeM c adv) c)).run' ∅] :=
  experiment_le_sumA completeM idealProgram7 idealProgram (absFacts completeM F) adv Q

/-- **Tail7 is secure in the ideal model**, given the facts of `ReduceFacts` and the weighted parent
    theorem `WPT`. -/
theorem idealSecure7 (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (F : ReduceFacts completeM) (hWPT : WPT) :
    IdealSecure (sizes := sizes7) idealProgram7 :=
  idealSecureA completeM idealProgram7 idealProgram (absFacts completeM F) hWPT

end ShrincsGolfCandidate.Tail7.Security.Abs
