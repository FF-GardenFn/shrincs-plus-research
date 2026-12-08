import ShrincsGolfCandidate.Tail7.Security.AbsCouple

/-!
# Tail7 security, package `Abs`: one key and one oracle

`AbsTop.lean` is the package entry. The programs are variables; `hVcalls` and `hSpos` are as in
`core_interact`, and the key generation's call count enters as `hkgc : 4734 ≤ calls h (P7 .keygen sk)`.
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

/-- **One key.** If the search stops at `c` for this key, Tail7's counted game on `h` wins within `Q` with
    at most the probability that the wrapper wins the parent's trimmed game on `swapHash c h`. -/
theorem fixed_sk_le (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (P7 : Programs sizes7) (P : Programs bgs4Sizes)
    (hCmCalls : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), calls h (completeM m s) ≤ 2367)
    (hVcalls : ∀ (h : Hash) (x : Message × PublicKey × Bytes S_BYTES), calls h (P .verify x) ≤ 2367)
    (hSpos : ∀ (h : Hash) (sk : SecretKey) (msg : Message), 1 ≤ calls h (P7 .sign (sk, msg)))
    (h : Hash) (c : Nat) (hinv : Function.Involutive (swapQ c)) (sk : SecretKey)
    (hkg : evalWithAnswerFn h (P7 .keygen sk) = evalWithAnswerFn (swapHash c h) (P .keygen sk))
    (hkgc : 4734 ≤ calls h (P7 .keygen sk))
    (hsg : ∀ msg : Message, evalWithAnswerFn h (P7 .sign (sk, msg)) =
      Option.map dropByte (evalWithAnswerFn (swapHash c h) (P .sign (sk, msg))))
    (hvf : ∀ (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
      (evalWithAnswerFn h (P7 .verify (m, pk, s))).isSome = true →
        evalWithAnswerFn (swapHash c h) (P .verify (m, pk, evalWithAnswerFn (swapHash c h) (completeM m s))) =
          some ())
    (hdrop : ∀ (m : Message) (s : Bytes S7_BYTES), dropByte (evalWithAnswerFn (swapHash c h) (completeM m s)) = s)
    (adv : Adversary sizes7) (Q : Nat) :
    Pr[= true | runFixed h (gameWithSk P7 adv sk) 0 >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] ≤
      Pr[= true | simulateQ (fixed (swapHash c h))
        (gameTrimmedWithSk P Q (wrapAdv completeM c adv) sk)] := by
  unfold gameWithSk gameTrimmedWithSk
  simp only [runFixed_bind, simulateQ_bind, pure_bind, runFixed_liftM, simulateQ_fixed_liftHash, Nat.zero_add]
  rw [hkg]
  generalize hkgVal : (evalWithAnswerFn (swapHash c h) (P .keygen sk) : Option PublicKey) = kgOpt
  cases kgOpt with
  | none => simp [runFixed_pure]
  | some pk =>
    dsimp only
    rw [runFixed_bind, simulateQ_bind, bind_assoc]
    have hmid := core_interact completeM P7 P hCmCalls hVcalls hSpos h c hinv sk hsg hvf hdrop pk Q (adv pk)
      (calls h (P7 .keygen sk)) Q (min Q LIFETIME) [] (by omega) (Nat.zero_le _)
      (le_of_eq (Nat.zero_add _).symm)
    refine le_trans (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_))
      (le_trans hmid (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_)))
    · unfold interact
      apply bind_congr; intro ⟨⟨fin, log⟩, uf⟩
      cases fin with
      | none => simp [km7, runFixed_pure]
      | some forgery =>
        simp only [km7, mapLog_nil, List.nil_append, runFixed_bind, runFixed_liftM, runFixed_pure, pure_bind]
    · apply bind_congr; intro res
      rcases res with _ | ⟨fin, log, remAfter⟩
      · simp [ktP]
      · cases fin with
        | none => simp [ktP]
        | some forgery => simp [ktP, simulateQ_fixed_liftHash]

end ShrincsGolfCandidate.Tail7.Security.Abs
