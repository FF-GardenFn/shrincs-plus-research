import ShrincsGolfCandidate.Tail7.Security.AbsOne

/-!
# Tail7 security, package `Abs`: the sum over counters, averaging, ideal security for program variables

`AbsTop.lean` is the package entry. `AbsFacts completeM P7 P` collects what the reduction needs about the
programs `P7` (Tail7's) and `P` (the parent's): the fields of `ReduceFacts` restated for the variables,
with the key generation's call count as the `4734` the budget uses, and the two facts about the real
programs that the coupling uses (`hVfCalls`, `hSgPos`). `WPTA P` is the weighted parent theorem for `P`.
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

/-- The facts the reduction consumes, for program variables. -/
structure AbsFacts (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (P7 : Programs sizes7) (P : Programs bgs4Sizes) : Prop where
  hInv : ∀ c : Nat, c < 2 ^ 64 → Function.Involutive (swapQ c)
  hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
    (winner h s = some c ↔ Fpar c (swapHash c h) s)
  hFpar : ∀ (c : Nat) (h : Hash) (s : BitVec 128), evalWithAnswerFn h (fparM c s) = decide (Fpar c h s)
  hKg : ∀ (h : Hash) (sk : SecretKey) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (P7 .keygen sk) = evalWithAnswerFn (swapHash c h) (P .keygen sk)
  hKgNone : ∀ (h : Hash) (sk : SecretKey), winner h (skSeedOf sk) = none →
    evalWithAnswerFn h (P7 .keygen sk) = none
  hSg : ∀ (h : Hash) (sk : SecretKey) (m : Message) (c : Nat), winner h (skSeedOf sk) = some c →
    evalWithAnswerFn h (P7 .sign (sk, m)) = (evalWithAnswerFn (swapHash c h) (P .sign (sk, m))).map dropByte
  hKgCalls : ∀ (h : Hash) (sk : SecretKey), 4734 ≤ calls h (P7 .keygen sk)
  hVf : ∀ (h : Hash) (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
    evalWithAnswerFn h (P7 .verify (m, pk, s)) =
      evalWithAnswerFn h (P .verify (m, pk, evalWithAnswerFn h (completeM m s)))
  hVfSwap : ∀ (c : Nat) (h : Hash) (x : Message × PublicKey × Bytes S_BYTES),
    evalWithAnswerFn (swapHash c h) (P .verify x) = evalWithAnswerFn h (P .verify x)
  hCmSwap : ∀ (c : Nat) (h : Hash) (m : Message) (s : Bytes S7_BYTES),
    evalWithAnswerFn (swapHash c h) (completeM m s) = evalWithAnswerFn h (completeM m s)
  hDrop : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), dropByte (evalWithAnswerFn h (completeM m s)) = s
  hCmCalls : ∀ (h : Hash) (m : Message) (s : Bytes S7_BYTES), calls h (completeM m s) ≤ 2367
  hVfCalls : ∀ (h : Hash) (x : Message × PublicKey × Bytes S_BYTES), calls h (P .verify x) ≤ 2367
  hSgPos : ∀ (h : Hash) (sk : SecretKey) (msg : Message), 1 ≤ calls h (P7 .sign (sk, msg))

/-- The weighted parent theorem at the meeting point, for the parent's program variable `P`. -/
def WPTA (P : Programs bgs4Sizes) : Prop :=
  ∀ (adv : Adversary bgs4Sizes) (Q c : Nat), 1 ≤ Q → Q ≤ 2 ^ 127 → c < SEARCH_CAP →
    Pr[= true | (simulateQ shared (gameTrimmedW P Q adv c)).run' ∅] ≤
      ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅]

/-- **The per-oracle inequality.** For every fixed oracle `h`, Tail7's counted game wins within `Q` with at
    most the sum over counters of the wrapper's weighted trimmed-game wins on `swapHash c h`. -/
theorem fixed_le_sumA (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (P7 : Programs sizes7) (P : Programs bgs4Sizes) (F : AbsFacts completeM P7 P)
    (h : Hash) (adv : Adversary sizes7) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game P7 adv) 0] ≤
      ∑ c ∈ Finset.range SEARCH_CAP,
        Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedW P Q (wrapAdv completeM c adv) c)] := by
  have hproj : ∀ m : ProbComp (Bool × Nat), Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] =
      Pr[= true | m >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] := by
    intro m
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro ⟨b, u⟩
    by_cases hb : b = true ∧ u ≤ Q <;> simp [hb]
  rw [hproj, game_eq_bind, runFixed_bind, runFixed_liftProb]
  simp only [bind_assoc, pure_bind]
  rw [probOutput_bind_eq_tsum]
  have hR : ∀ c, Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedW P Q (wrapAdv completeM c adv) c)] =
      ∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
        Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedWithSk P Q (wrapAdv completeM c adv) sk) >>=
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
    have hk : evalWithAnswerFn h (P7 .keygen sk) = none := F.hKgNone h sk hw
    have h0 : Pr[= true | runFixed h (gameWithSk P7 adv sk) 0 >>= fun r =>
        pure (r.1 && decide (r.2 ≤ Q))] = 0 := by
      unfold gameWithSk
      rw [runFixed_bind, runFixed_liftM, pure_bind, hk]
      simp [runFixed_pure]
    rw [h0]; exact zero_le
  | some c =>
    have hc : c < SEARCH_CAP := winner_lt hw
    refine le_trans ?_ (Finset.single_le_sum (f := fun c =>
      Pr[= true | simulateQ (fixed (swapHash c h)) (gameTrimmedWithSk P Q (wrapAdv completeM c adv) sk) >>=
        fun win => pure (win && evalWithAnswerFn (swapHash c h) (fparM c (skSeedOf sk)))])
      (fun _ _ => zero_le) (Finset.mem_range.mpr hc))
    have hfp : evalWithAnswerFn (swapHash c h) (fparM c (skSeedOf sk)) = true := by
      rw [F.hFpar]; exact decide_eq_true ((F.hWin h _ c hc).mp hw)
    rw [hfp]
    have hb : ∀ x : ProbComp Bool, (x >>= fun win => pure (win && true)) = x := fun x => by simp
    rw [hb]
    have hvf : ∀ (m : Message) (pk : PublicKey) (s : Bytes S7_BYTES),
        (evalWithAnswerFn h (P7 .verify (m, pk, s))).isSome = true →
          evalWithAnswerFn (swapHash c h) (P .verify (m, pk, evalWithAnswerFn (swapHash c h) (completeM m s))) =
            some () := by
      intro m pk s hacc
      have e : evalWithAnswerFn (swapHash c h) (P .verify (m, pk, evalWithAnswerFn (swapHash c h) (completeM m s))) =
          evalWithAnswerFn h (P7 .verify (m, pk, s)) := by
        rw [F.hCmSwap, F.hVfSwap, ← F.hVf]
      rw [e]
      exact option_unit_of_isSome hacc
    exact fixed_sk_le completeM P7 P F.hCmCalls F.hVfCalls F.hSgPos h c (F.hInv c (lt_pow64_of_lt_cap hc)) sk
      (F.hKg h sk c hw) (F.hKgCalls h sk) (fun msg => F.hSg h sk msg c hw) hvf (fun m s => F.hDrop _ m s) adv Q

/-! ### 6. Averaging and ideal security -/

/-- **The reduction.** Tail7's experiment wins within `Q` with at most the sum over counters of the
    wrapper's weighted trimmed-game wins under the uniform oracle. -/
theorem experiment_le_sumA (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (P7 : Programs sizes7) (P : Programs bgs4Sizes) (F : AbsFacts completeM P7 P)
    (adv : Adversary sizes7) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment P7 adv] ≤
      ∑ c ∈ Finset.range SEARCH_CAP,
        Pr[= true | (simulateQ shared (gameTrimmedW P Q (wrapAdv completeM c adv) c)).run' ∅] := by
  let GW : Nat → OracleComp World Bool := fun c => gameTrimmedW P Q (wrapAdv completeM c adv) c
  let D : Finset Query := footprint (game P7 adv) ∪
    (Finset.range SEARCH_CAP).biUnion (fun c => footprint (GW c) ∪ (footprint (GW c)).image (swapQ c))
  have hD0 : footprint (count (game P7 adv) 0) ⊆ D := by
    rw [footprint_count]; exact Finset.subset_union_left
  have hDc : ∀ c ∈ Finset.range SEARCH_CAP, ∀ q ∈ footprint (GW c), q ∈ D ∧ swapQ c q ∈ D := by
    intro c hc q hq
    exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_union_left _ hq⟩),
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)⟩)⟩
  unfold experiment
  rw [← shared_count_eq_counted (game P7 adv) ∅, ← probEvent_evalSPMF,
    shared_eager _ D hD0 ∅, probEvent_evalSPMF, probEvent_bind_eq_tsum]
  calc ∑' g, Pr[= g | tableDraw D] * Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
          simulateQ (fixed (extend D ∅ g)) (count (game P7 adv) 0)]
      ≤ ∑' g, Pr[= g | tableDraw D] * ∑ c ∈ Finset.range SEARCH_CAP,
          Pr[= true | simulateQ (fixed (swapHash c (extend D ∅ g))) (GW c)] :=
        ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (fixed_le_sumA completeM P7 P F (extend D ∅ g) adv Q)
    _ = ∑ c ∈ Finset.range SEARCH_CAP, ∑' g, Pr[= g | tableDraw D] *
          Pr[= true | simulateQ (fixed (swapHash c (extend D ∅ g))) (GW c)] := by
        simp_rw [Finset.mul_sum]
        exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = ∑ c ∈ Finset.range SEARCH_CAP, Pr[= true | (simulateQ shared (GW c)).run' ∅] := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hs := swap_eager (GW c) (fun b => b = true) (swapQ c)
          (F.hInv c (lt_pow64_of_lt_cap (Finset.mem_range.mp hc))) D
          (fun q hq => (hDc c hc q hq).1) (fun q hq => (hDc c hc q hq).2)
        simp only [probEvent_eq_eq_probOutput] at hs
        exact hs

/-- **Ideal security for program variables**, given `AbsFacts` and the weighted parent theorem for `P`. -/
theorem idealSecureA (completeM : Message → Bytes S7_BYTES → OracleComp HashSpec (Bytes S_BYTES))
    (P7 : Programs sizes7) (P : Programs bgs4Sizes) (F : AbsFacts completeM P7 P) (hWPT : WPTA P) :
    IdealSecure (sizes := sizes7) P7 := by
  intro adv Q hQ1
  have hred := experiment_le_sumA completeM P7 P F adv Q
  have hsum := fpar_sum_le_one F.hInv F.hWin F.hFpar
  by_cases hQ : Q ≤ 2 ^ 127
  · calc Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment P7 adv]
        ≤ ∑ c ∈ Finset.range SEARCH_CAP,
            Pr[= true | (simulateQ shared (gameTrimmedW P Q (wrapAdv completeM c adv) c)).run' ∅] := hred
      _ ≤ ∑ c ∈ Finset.range SEARCH_CAP,
            ((Q : ℝ≥0∞) / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] :=
          Finset.sum_le_sum fun c hc => hWPT _ Q c hQ1 hQ (Finset.mem_range.mp hc)
      _ = ((Q : ℝ≥0∞) / 2 ^ 127) *
            ∑ c ∈ Finset.range SEARCH_CAP, Pr[= true | (simulateQ shared (fparGame c)).run' ∅] := by
          rw [Finset.mul_sum]
      _ ≤ ((Q : ℝ≥0∞) / 2 ^ 127) * 1 := mul_le_mul' le_rfl hsum
      _ = (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by rw [mul_one, show SECURITY_BITS = 127 from rfl]
  · have hge : (2 ^ 127 : ℕ) ≤ Q := Nat.le_of_not_le hQ
    have hge' : (2 : ℝ≥0∞) ^ 127 ≤ (Q : ℝ≥0∞) := by exact_mod_cast hge
    have h1 : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
      rw [show SECURITY_BITS = 127 from rfl,
        ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
      exact hge'
    exact probEvent_le_one.trans h1

end ShrincsGolfCandidate.Tail7.Security.Abs
