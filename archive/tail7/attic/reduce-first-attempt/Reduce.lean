import ShrincsGolfCandidate.Tail7.Security.ReduceOne


/-!
# Tail7 security: the game-level reduction (package `Reduce`)

Tail7's security experiment is reduced, oracle by oracle, to the parent's trimmed game run by a wrapper
adversary on the swapped oracle, weighted by the event `Fpar`; summed over the search counter and closed by
the weighted parent theorem (`WPT`, taken as a hypothesis) it gives `IdealSecure` for Tail7's ideal programs
(`tail7/SECURITY-ROUTE.md`, sections 2 and 7).

* §1 Fixed-oracle tools: a fixed-oracle run reads only its footprint; reproved private helpers of the
  parent's `Trim.lean`.
* §2 Swap invariance: the uniform table is invariant under an involution of the query space
  (`swap_eager`, eager form; `swap_invariance`, lazy form for a renamed program).
* §3 The wrapper adversary `wrapAdv completeM c adv` and its step equations.
* §4 The sum lemma `fpar_sum_le_one`.
* §5 The per-oracle core: `core_interact` (the interaction), `fixed_sk_le` (one key), `fixed_le_sum`
  (the sum over counters).
* §6 Averaging (`experiment_le_sum`) and the final `idealSecure7`.

Facts proved elsewhere (packages `Static`, `Complete`) are the fields of `ReduceFacts`; the weighted parent
theorem is `WPT`.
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

/-! ### 6. Averaging and the final statement -/

/-- **The reduction.** Tail7's experiment wins within `Q` with at most the sum over counters of the
    wrapper's weighted trimmed-game wins under the uniform oracle. -/
theorem experiment_le_sum (F : ReduceFacts completeM) (adv : Adversary sizes7) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram7 adv] ≤
      ∑ c ∈ Finset.range SEARCH_CAP,
        Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q (wrapAdv completeM c adv) c)).run' ∅] := by
  let GW : Nat → OracleComp World Bool := fun c => gameTrimmedW idealProgram Q (wrapAdv completeM c adv) c
  let D : Finset Query := footprint (game idealProgram7 adv) ∪
    (Finset.range SEARCH_CAP).biUnion (fun c => footprint (GW c) ∪ (footprint (GW c)).image (swapQ c))
  have hD0 : footprint (count (game idealProgram7 adv) 0) ⊆ D := by
    rw [footprint_count]; exact Finset.subset_union_left
  have hDc : ∀ c ∈ Finset.range SEARCH_CAP, ∀ q ∈ footprint (GW c), q ∈ D ∧ swapQ c q ∈ D := by
    intro c hc q hq
    exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_union_left _ hq⟩),
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)⟩)⟩
  unfold experiment
  rw [← shared_count_eq_counted (game idealProgram7 adv) ∅, ← probEvent_evalSPMF,
    shared_eager _ D hD0 ∅, probEvent_evalSPMF, probEvent_bind_eq_tsum]
  calc ∑' g, Pr[= g | tableDraw D] * Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
          simulateQ (fixed (extend D ∅ g)) (count (game idealProgram7 adv) 0)]
      ≤ ∑' g, Pr[= g | tableDraw D] * ∑ c ∈ Finset.range SEARCH_CAP,
          Pr[= true | simulateQ (fixed (swapHash c (extend D ∅ g))) (GW c)] :=
        ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (fixed_le_sum completeM F (extend D ∅ g) adv Q)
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

/-- **Tail7 is secure in the ideal model**, given the facts of `ReduceFacts` and the weighted parent
    theorem `WPT`. -/
theorem idealSecure7 (F : ReduceFacts completeM) (hWPT : WPT) :
    IdealSecure (sizes := sizes7) idealProgram7 := by
  intro adv Q hQ1
  have hred := experiment_le_sum completeM F adv Q
  have hsum := fpar_sum_le_one F.hInv F.hWin F.hFpar
  by_cases hQ : Q ≤ 2 ^ 127
  · calc Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram7 adv]
        ≤ ∑ c ∈ Finset.range SEARCH_CAP,
            Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q (wrapAdv completeM c adv) c)).run' ∅] := hred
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

end Core

end ShrincsGolfCandidate.Tail7.Security
