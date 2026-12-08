import ShrincsGolfCandidate.Tail7.Security.ReduceCouple

/-!
# Tail7 security, package `Reduce`: one key and one oracle

`Reduce.lean` is the package entry; see its header for the plan.
-/

namespace ShrincsGolfCandidate.Tail7.Security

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
-- Never unfold the programs themselves: every step below works on their outputs and call counts.
attribute [local irreducible] keygenIdeal7 signIdeal7 verifyIdeal7 keygenIdeal signIdeal verifyIdeal

section Core

variable (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))

/-- **One key.** If the search stops at `c` for this key, Tail7's counted game on `h` wins within `Q` with
    at most the probability that the wrapper wins the parent's trimmed game on `swapHash c h`. -/
theorem fixed_sk_le (hCmCalls : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), calls h (completeM m s) ≤ 2367)
    (h : Hash) (c : Nat) (hinv : Function.Involutive (swapQ c)) (sk : SecretKey)
    (hkg : evalWithAnswerFn h (idealProgram7 .keygen sk) = evalWithAnswerFn (swapHash c h) (idealProgram .keygen sk))
    (hkgc : 4734 ≤ calls h (idealProgram7 .keygen sk))
    (hsg : ∀ msg : Message, evalWithAnswerFn h (idealProgram7 .sign (sk, msg)) =
      Option.map dropByte (evalWithAnswerFn (swapHash c h) (idealProgram .sign (sk, msg))))
    (hvf : ∀ (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
      (evalWithAnswerFn h (idealProgram7 .verify (m, pk, s))).isSome = true →
        evalWithAnswerFn (swapHash c h) (verifyIdeal (m, pk, evalWithAnswerFn (swapHash c h) (completeM m s))) =
          some ())
    (hdrop : ∀ (m : Message) (s : Bytes S7_BYTES), dropByte (evalWithAnswerFn (swapHash c h) (completeM m s)) = s)
    (adv : Adversary sizes7) (Q : Nat) :
    Pr[= true | runFixed h (gameWithSk idealProgram7 adv sk) 0 >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] ≤
      Pr[= true | simulateQ (fixed (swapHash c h))
        (gameTrimmedWithSk idealProgram Q (wrapAdv completeM c adv) sk)] := by
  unfold gameWithSk gameTrimmedWithSk
  simp only [runFixed_bind, simulateQ_bind, pure_bind, runFixed_liftM, simulateQ_fixed_liftHash, Nat.zero_add]
  rw [hkg]
  generalize hkgVal : (evalWithAnswerFn (swapHash c h) (idealProgram .keygen sk) : Option PublicKey) = kgOpt
  cases kgOpt with
  | none => simp [runFixed_pure]
  | some pk =>
    dsimp only
    rw [runFixed_bind, simulateQ_bind, bind_assoc]
    have hmid := core_interact completeM hCmCalls h c hinv sk hsg hvf hdrop pk Q (adv pk)
      (calls h (idealProgram7 .keygen sk)) Q (min Q LIFETIME) []
      -- no `omega` here: its certificate would make the kernel evaluate key generation's call count
      (le_of_eq_of_le (Nat.add_comm Q 4734) (Nat.add_le_add_right hkgc Q))
      (Nat.zero_le _) (le_of_eq (Nat.zero_add _).symm)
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

/-- **The per-oracle inequality.** For every fixed oracle `h`, Tail7's counted game wins within `Q` with at
    most the sum over counters of the wrapper's weighted trimmed-game wins on `swapHash c h`. -/
theorem fixed_le_sum (F : ReduceFacts completeM) (h : Hash) (adv : Adversary sizes7) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game idealProgram7 adv) 0] ≤
      ∑ c ∈ Finset.range SEARCH_CAP,
        Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedW idealProgram Q (wrapAdv completeM c adv) c)] := by
  have hproj : ∀ m : ProbComp (Bool × Nat), Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] =
      Pr[= true | m >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] := by
    intro m
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro ⟨b, u⟩
    by_cases hb : b = true ∧ u ≤ Q <;> simp [hb]
  rw [hproj, game_eq_bind, runFixed_bind, runFixed_liftProb]
  simp only [bind_assoc, pure_bind]
  rw [probOutput_bind_eq_tsum]
  have hR : ∀ c, Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedW idealProgram Q (wrapAdv completeM c adv) c)] =
      ∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
        Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedWithSk idealProgram Q (wrapAdv completeM c adv) sk) >>=
          fun win => pure (win && evalWithAnswerFn (swapHash c h) (fparM c (skSeedOf sk)))] := by
    intro c
    unfold gameTrimmedW
    rw [simulateQ_bind, simulateQ_fixed_liftProb, probOutput_bind_eq_tsum]
    refine tsum_congr fun sk => ?_
    congr 2
    rw [simulateQ_bind]
    refine bind_congr fun win => ?_
    rw [simulateQ_bind, simulateQ_fixed_liftHash, pure_bind]
    rfl
  simp only [hR]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun sk => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  cases hw : winner h (skSeedOf sk) with
  | none =>
    have hk : evalWithAnswerFn h (idealProgram7 .keygen sk) = none := F.hKgNone h sk hw
    have h0 : Pr[= true | runFixed h (gameWithSk idealProgram7 adv sk) 0 >>= fun r =>
        pure (r.1 && decide (r.2 ≤ Q))] = 0 := by
      unfold gameWithSk
      rw [runFixed_bind, runFixed_liftM, pure_bind, hk]
      simp [runFixed_pure]
    rw [h0]; exact zero_le
  | some c =>
    have hc : c < SEARCH_CAP := winner_lt hw
    refine le_trans ?_ (Finset.single_le_sum (f := fun c =>
      Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedWithSk idealProgram Q (wrapAdv completeM c adv) sk) >>=
        fun win => pure (win && evalWithAnswerFn (swapHash c h) (fparM c (skSeedOf sk)))])
      (fun _ _ => zero_le) (Finset.mem_range.mpr hc))
    have hfp : evalWithAnswerFn (swapHash c h) (fparM c (skSeedOf sk)) = true := by
      rw [F.hFpar]; exact decide_eq_true ((F.hWin h _ c hc).mp hw)
    dsimp only
    rw [hfp]
    have hb : ∀ x : ProbComp Bool, (x >>= fun win => pure (win && true)) = x := fun x => by simp
    rw [hb]
    have hvf : ∀ (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
        (evalWithAnswerFn h (idealProgram7 .verify (m, pk, s))).isSome = true →
          evalWithAnswerFn (swapHash c h) (verifyIdeal (m, pk, evalWithAnswerFn (swapHash c h) (completeM m s))) =
            some () := by
      intro m pk s hacc
      have e : evalWithAnswerFn (swapHash c h) (verifyIdeal (m, pk, evalWithAnswerFn (swapHash c h) (completeM m s))) =
          evalWithAnswerFn h (verifyIdeal7 (m, pk, s)) := by
        rw [F.hCmSwap, F.hVfSwap, ← F.hVf]
      rw [e]
      exact option_unit_of_isSome hacc
    exact fixed_sk_le completeM F.hCmCalls h c (F.hInv c (lt_pow64_of_lt_cap hc)) sk
      (F.hKg h sk c hw) (le_trans (by norm_num : (4734 : ℕ) ≤ 392639) (F.hKgCalls h sk))
      (fun msg => F.hSg h sk msg c hw) hvf (fun m s => F.hDrop _ m s) adv Q

end Core

end ShrincsGolfCandidate.Tail7.Security
