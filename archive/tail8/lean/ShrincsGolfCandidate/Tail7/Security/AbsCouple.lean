import ShrincsGolfCandidate.Tail7.Security.AbsCore

/-!
# Tail7 security, package `Abs`: the coupling of the two interactions

`AbsTop.lean` is the package entry. The programs are variables (`P7` Tail7's, `P` the parent's); the two
facts the coupling needs about the real programs are hypotheses:

* `hVcalls`: the parent's verifier makes at most `2367` hash calls on any input;
* `hSpos`: Tail7's signer makes at least one hash call.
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

/-- **The coupling of the interactions.** Tail7's interaction on `h` against the parent's trimmed
    interaction of the wrapper on `swapHash c h`, for one key: the wrapper's view is Tail7's adversary's
    view (`hinv`, `hsg`), the logs agree up to `dropByte`, and the budget `Q + 4734 ≤ u + rem` (key
    generation's calls pay for the completion and the parent's verification) keeps the trimmed run uncut
    whenever Tail7's run wins within `Q`. -/
theorem core_interact (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (P7 : Programs sizes7) (P : Programs bgs4Sizes)
    (hCmCalls : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), calls h (completeM m s) ≤ 2367)
    (hVcalls : ∀ (h : Hash) (x : Message × PublicKey × Bytes S_BYTES), calls h (P .verify x) ≤ 2367)
    (hSpos : ∀ (h : Hash) (sk : SecretKey) (msg : Message), 1 ≤ calls h (P7 .sign (sk, msg)))
    (h : Hash) (c : Nat) (hinv : Function.Involutive (swapQ c)) (sk : SecretKey)
    (hsg : ∀ msg : Message, evalWithAnswerFn h (P7 .sign (sk, msg)) =
      Option.map dropByte (evalWithAnswerFn (swapHash c h) (P .sign (sk, msg))))
    (hvf : ∀ (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
      (evalWithAnswerFn h (P7 .verify (m, pk, s))).isSome = true →
        evalWithAnswerFn (swapHash c h) (P .verify (m, pk, evalWithAnswerFn (swapHash c h) (completeM m s))) =
          some ())
    (hdrop : ∀ (m : Message) (s : Bytes S7_BYTES), dropByte (evalWithAnswerFn (swapHash c h) (completeM m s)) = s)
    (pk : PublicKey) (Q : Nat) (a : OracleComp (World + SigningSpec sizes7) (Option (Forgery sizes7))) :
    ∀ (u rem srem : Nat) (log0 : SigningLog bgs4Sizes),
      Q + 4734 ≤ u + rem → log0.length ≤ u → min Q LIFETIME ≤ log0.length + srem →
      Pr[= true | runFixed h ((simulateQ (handlers7 P7 sk) a).run) u >>= fun r =>
          km7 P7 h pk Q ((r.1.1, mapLog log0 ++ r.1.2), r.2)] ≤
      Pr[= true | simulateQ (fixed (swapHash c h))
          (interactTrimmed P sk (wrapComp c (wrapFinish completeM) a) rem srem log0) >>=
            ktP P (swapHash c h) pk] := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    intro u rem srem log0 hQ hlogU hsrem
    simp only [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
    have hempty : (∅ : SigningLog sizes7) = [] := rfl
    rw [hempty, List.append_nil, wrapComp_pure]
    cases x with
    | none => simp [km7]
    | some f =>
      have hcv : calls h (checkForgery P7 pk (mapLog log0) f) =
          calls h (P7 .verify (f.message, pk, f.signature)) := by
        simp [checkForgery]
      have hchk : evalWithAnswerFn h (checkForgery P7 pk (mapLog log0) f) =
          ((evalWithAnswerFn h (P7 .verify (f.message, pk, f.signature))).isSome &&
            decide (¬ (mapLog log0).Contains f.message f.signature)) := by
        simp [checkForgery]
      by_cases hacc : (evalWithAnswerFn h (P7 .verify (f.message, pk, f.signature))).isSome = true
      · by_cases hfresh : (mapLog log0).Contains f.message f.signature
        · have h0 : Pr[= true | km7 P7 h pk Q ((some f, mapLog log0), u)] = 0 := by
            simp [km7, hchk, hfresh]
          rw [h0]; exact zero_le
        · by_cases hbud : u + calls h (P7 .verify (f.message, pk, f.signature)) ≤ Q
          · have hcm := hCmCalls (swapHash c h) f.message f.signature
            have hvc := hVcalls (swapHash c h)
              (f.message, pk, evalWithAnswerFn (swapHash c h) (completeM f.message f.signature))
            have hR := fixed_finish_some completeM P (swapHash c h) pk sk f rem srem log0 (by omega)
              (by omega) (hvf f.message pk f.signature hacc)
              (fun hc => hfresh (by have := contains_mapLog log0 _ _ hc; rwa [hdrop] at this))
            rw [hR, probOutput_pure_self]
            exact probOutput_le_one
          · have h0 : Pr[= true | km7 P7 h pk Q ((some f, mapLog log0), u)] = 0 := by
              simp [km7, hcv, hbud]
            rw [h0]; exact zero_le
      · have hacc' : (evalWithAnswerFn h (P7 .verify (f.message, pk, f.signature))).isSome = false := by
          simpa using hacc
        have h0 : Pr[= true | km7 P7 h pk Q ((some f, mapLog log0), u)] = 0 := by
          simp [km7, hchk, hacc']
        rw [h0]; exact zero_le
  | query_bind q k ih =>
    intro u rem srem log0 hQ hlogU hsrem
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    cases q with
    | inl wq =>
      have hof : ((handlers7 P7 sk) (.inl wq)).run =
          ((liftM (World.query wq) : OracleComp World _) >>= fun x => pure (x, ([] : SigningLog sizes7))) := by
        change (liftM (liftM (World.query wq) : OracleComp World _) :
            WriterT (SigningLog sizes7) (OracleComp World) _).run = _
        rw [WriterT.run_liftM, map_eq_pure_bind]
        rfl
      rw [hof, bind_assoc]
      simp only [pure_bind]
      have hnil : ∀ (s : Option (Forgery sizes7) × SigningLog sizes7),
          (([] : SigningLog sizes7) ++ s.2) = s.2 := fun _ => List.nil_append _
      simp only [hnil]
      cases wq with
      | inl n =>
        rw [interactTrimmed_wrap_coin]
        rw [runFixed_query, simulateQ_bind, simulateQ_spec_query, bind_assoc, bind_assoc]
        simp only [fixed, hashCost, Nat.add_zero]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro x
        apply mul_le_mul' le_rfl
        have hmap : (fun p : Option (Forgery sizes7) × SigningLog sizes7 => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        exact ih x u rem srem log0 hQ hlogU hsrem
      | inr hq =>
        rw [interactTrimmed_wrap_hash]
        rw [runFixed_query, bind_assoc]
        simp only [fixed, hashCost, pure_bind]
        have hmap : (fun p : Option (Forgery sizes7) × SigningLog sizes7 => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        by_cases hrem0 : rem = 0
        · rw [if_pos hrem0]
          refine le_of_eq_of_le ?_ zero_le
          apply bind_km7_zero
          intro r hr
          have := runFixed_ge h _ (u + 1) r hr
          left
          show Q < r.2
          omega
        · rw [if_neg hrem0, simulateQ_bind, simulateQ_spec_query]
          have hval : fixed (swapHash c h) (.inr (swapQ c hq)) = (pure (h hq) : ProbComp (BitVec 256)) := by
            show (pure (h (swapQ c (swapQ c hq))) : ProbComp (BitVec 256)) = pure (h hq)
            rw [hinv hq]
          rw [hval, pure_bind]
          exact ih (h hq) (u + 1) (rem - 1) srem log0 (by omega) (by omega) hsrem
    | inr msg =>
      rw [interactTrimmed_wrap_sign]
      have hsgr : ((handlers7 P7 sk) (.inr msg)).run =
          (liftM (P7 .sign (sk, msg)) >>= fun ans => pure (ans, [⟨msg, ans⟩])) :=
        signingOracle_run P7 sk msg
      rw [hsgr, bind_assoc]
      simp only [pure_bind]
      rw [runFixed_bind, runFixed_liftM, bind_assoc, pure_bind, runFixed_map', bind_map_left]
      set ans := evalWithAnswerFn h (P7 .sign (sk, msg)) with hans
      set cs := calls h (P7 .sign (sk, msg)) with hcs_def
      have hcs : 1 ≤ cs := hSpos h sk msg
      by_cases hstop : rem = 0 ∨ srem = 0
      · rw [if_pos hstop]
        have hlhs : Pr[= true | runFixed h ((simulateQ (handlers7 P7 sk) (k ans)).run) (u + cs) >>= fun r =>
            km7 P7 h pk Q ((r.1.1, mapLog log0 ++ ([⟨msg, ans⟩] ++ r.1.2)), r.2)] = 0 := by
          apply bind_km7_zero
          intro r hr
          have hge := runFixed_ge h _ (u + cs) r hr
          show Q < r.2 ∨ LIFETIME < (mapLog log0 ++ (([⟨msg, ans⟩] : SigningLog sizes7) ++ r.1.2)).length
          simp only [List.length_append, mapLog_length, List.length_cons, List.length_nil]
          rcases hstop with h0 | h0
          · left; omega
          · by_cases hQL : Q ≤ LIFETIME
            · left
              have : min Q LIFETIME = Q := Nat.min_eq_left hQL
              omega
            · right
              have : min Q LIFETIME = LIFETIME := Nat.min_eq_right (by omega)
              omega
        simpa only [Function.comp_apply] using hlhs.trans_le zero_le
      · rw [if_neg hstop, simulateQ_bind, simulateQ_fixed_liftHash, bind_assoc, pure_bind]
        rw [← hsg msg]
        have hih := ih ans (u + cs) (rem - 1) (srem - 1)
          (log0 ++ [⟨msg, evalWithAnswerFn (swapHash c h) (P .sign (sk, msg))⟩])
          (by omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        simpa only [Function.comp_apply, mapLog_append, mapLog_singleton, ← hsg msg, List.append_assoc]
          using hih

end ShrincsGolfCandidate.Tail7.Security.Abs
