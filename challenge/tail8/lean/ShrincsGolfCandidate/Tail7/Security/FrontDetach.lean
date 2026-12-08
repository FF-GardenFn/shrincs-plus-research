import ShrincsGolfCandidate.Tail7.Security.FrontBase

/-!
# Tail7 security, package `Front` (part 2): the overlay law and the detach step with the weight

Deliverables 2, 3 and 4 of the package (`tail7/SECURITY-ROUTE.md`, section 5, rows "overlay law" and "detach").

* `trimmedW_eq_realOnSecrets`: the parent's `trimmed_eq_realOnSecrets` (`BlindSim2899A.lean`) for the trimmed game
  followed by the weight's honest recomputation, through the generic `shared_keyed_eq_overlay`.
* `trimmedW_le_detachedW`: the parent's `trimmed_le_detached` (`BlindSim2899B4.lean`) with the weight; the
  pointwise step is `realOnSecrets_le_detached` times the indicator of the (deterministic) tail.
* `detachedWinStW_weight_eq`: the weight has the same probability in `detachedWinStW` as in `fparGame`.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS

/-! ### 2. The overlay law with the weight -/

/-- The parent's `trimmed_eq_realOnSecrets` (`BlindSim2899A.lean` 429) for any keyed program: run on the shared lazy
    oracle after a uniform key, it has the law of the same program run with the key `ω.sk` on the fixed table
    `fullOverlay (extend D ∅ g) ω`, averaged over `ω ← sampleFullSecrets` and `g ← tableDraw D`. -/
theorem shared_keyed_eq_overlay {α : Type} (D : Finset Query) (P : SecretKey → OracleComp World α)
    (hfp : ∀ sk, footprint (P sk) ⊆ D) :
    𝒮[(simulateQ shared ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>= P)).run' ∅] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω => tableDraw D >>= fun g =>
        simulateQ (fixed (fullOverlay (extend D ∅ g) ω)) (P ω.sk)] := by
  have hfpAll : footprint ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>= P) ⊆ D :=
    footprint_bind_subset_union _ _ D (by rw [front_footprint_liftProb]; exact Finset.empty_subset _) hfp
  rw [shared_eager _ D hfpAll ∅]
  have hStep1 :
      𝒮[tableDraw D >>= fun g => simulateQ (fixed (extend D ∅ g))
          ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>= P)] =
      𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => tableDraw D >>= fun g =>
        simulateQ (fixed (extend D ∅ g)) (P sk)] := by
    have hgm : ∀ g : D → BitVec 256,
        simulateQ (fixed (extend D ∅ g)) ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>= P) =
        (($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => simulateQ (fixed (extend D ∅ g)) (P sk)) := by
      intro g
      rw [simulateQ_bind, simulateQ_fixed_liftProb]
    simp_rw [hgm]
    exact evalSPMF_bind_bind_swap _ _ _
  rw [hStep1]
  unfold sampleFullSecrets
  simp only [bind_assoc]
  apply evalSPMF_bind_congr' _; intro sk
  rw [← fullOverlay_law M_WOTS_le_pow24 D sk (fun t => simulateQ (fixed (extend D ∅ t)) (P sk))]
  apply evalSPMF_bind_congr_support; intro ω hω
  have hskEq : ω.sk = sk := sampleFullSecretsForSk_sk_eq D sk hω
  rw [hskEq]
  apply evalSPMF_bind_congr' _; intro g
  have hsimEq :
      simulateQ (fixed (extend D ∅ (fun q : D => fullOverlay (extend D ∅ g) ω q.val))) (P sk) =
      simulateQ (fixed (fullOverlay (extend D ∅ g) ω)) (P sk) := by
    apply simulateQ_fixed_congr_on_footprint
    intro q hq
    have hqD : q ∈ D := hfp sk hq
    simp [extend, hqD]
  rw [hsimEq]

/-- **Deliverable 2 (law).** The trimmed game with the weight, as the average over the planted secrets `ω` and the base
    table `g` of the same game, key `ω.sk`, on the fixed table `fullOverlay (extend D ∅ g) ω`. -/
theorem trimmedW_eq_realOnSecrets (sgn : SignProg) (adv : Adversary bgs4Sizes) (Q : Nat) {c : Nat}
    (hc : c ≤ SEARCH_CAP) :
    Pr[= true | (simulateQ shared (gameTrimmedW (progWith sgn) Q adv c)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain sgn Q adv) ∅ g) ω))
          (gameTrimmedWWithSk (progWith sgn) Q adv c ω.sk)] := by
  rw [gameTrimmedW_eq_bind, ← probOutput_evalSPMF,
    shared_keyed_eq_overlay (allDomain sgn Q adv) (gameTrimmedWWithSk (progWith sgn) Q adv c)
      (footprint_gameTrimmedWWithSk_subset_allDomain sgn Q adv hc),
    probOutput_evalSPMF]

/-! ### 3. The detach step with the weight -/

/-- The detached game followed by the tail, under a fixed base table: the tail is the constant `tailVal`. -/
theorem simulateQ_fixed_detachedTail (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (Q : Nat)
    (adv : Adversary bgs4Sizes) (c : Nat) :
    simulateQ (fixed base) (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w)) =
      (fun st => (st, tailVal c ω.v base)) <$> simulateQ (fixed base) (detachedFinal sgn ω Q adv) := by
  rw [simulateQ_bind, map_eq_bind_pure_comp]
  refine bind_congr fun st => ?_
  rw [simulateQ_bind, simulateQ_fixed_tailComp, pure_bind, simulateQ_pure]
  rfl

/-- **Pointwise identical-until-bad with the weight.** For every base table and planted secrets, the real trimmed game
    with the weight on the overlay wins at most as often as the detached game on the base table ends bad with the
    tail succeeding. -/
theorem realOnSecretsW_le_detachedW {sgn : SignProg} (hI : SignIface sgn) (ω : FullSecrets M_FTS M_WOTS)
    (base : Hash) (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat) :
    Pr[= true | simulateQ (fixed (fullOverlay base ω)) (gameTrimmedWWithSk (progWith sgn) Q adv c ω.sk)] ≤
      Pr[fun r => finalBad r.1 = true ∧ r.2 = true |
        simulateQ (fixed base) (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w))] := by
  have hD : Pr[= true | simulateQ (fixed base) (detachedGame sgn ω Q adv)] =
      Pr[fun st => finalBad st = true | simulateQ (fixed base) (detachedFinal sgn ω Q adv)] := by
    rw [detachedGame_eq_map, simulateQ_map, ← probEvent_eq_eq_probOutput, probEvent_map]
    rfl
  have hmain := realOnSecrets_le_detached hI ω base Q adv
  rw [hD] at hmain
  rw [simulateQ_fixed_gameTrimmedWWithSk, eval_fparM_fullOverlay, simulateQ_fixed_detachedTail,
    ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map]
  rw [← probEvent_eq_eq_probOutput] at hmain
  cases tailVal c ω.v base
  · have e1 : ((fun b : Bool => b = true) ∘ fun win : Bool => win && false) = fun _ => False := by
      funext b; simp
    rw [e1]; simp
  · have e1 : ((fun b : Bool => b = true) ∘ fun win : Bool => win && true) = fun b => b = true := by
      funext b; simp
    have e2 : ((fun r : DetState × Bool => finalBad r.1 = true ∧ r.2 = true) ∘ fun st => (st, true)) =
        fun st => finalBad st = true := by
      funext st; simp
    rw [e1, e2]; exact hmain

/-- **Deliverable 3 (the detach step with the weight).** -/
theorem trimmedW_le_detachedW {sgn : SignProg} (hI : SignIface sgn) (adv : Adversary bgs4Sizes) (Q : Nat)
    {c : Nat} (hc : c ≤ SEARCH_CAP) :
    Pr[= true | (simulateQ shared (gameTrimmedW (progWith sgn) Q adv c)).run' ∅] ≤
      Pr[fun r => finalBad r.1 = true ∧ r.2 = true | detachedWinStW sgn Q adv c] := by
  rw [trimmedW_eq_realOnSecrets sgn adv Q hc]
  unfold detachedWinStW
  rw [probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro ω
  apply mul_le_mul' le_rfl
  have hsh : Pr[fun r => finalBad r.1 = true ∧ r.2 = true |
        (simulateQ shared (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w))).run' ∅] =
      Pr[fun r => finalBad r.1 = true ∧ r.2 = true | tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (extend (allDomain sgn Q adv) ∅ g))
          (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w))] := by
    rw [← probEvent_evalSPMF, shared_eager _ (allDomain sgn Q adv)
      (footprint_detachedTail_subset_allDomain sgn ω Q adv hc) ∅, probEvent_evalSPMF]
  rw [hsh, probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro g
  exact mul_le_mul' le_rfl (realOnSecretsW_le_detachedW hI ω (extend (allDomain sgn Q adv) ∅ g) Q adv c)

/-! ### 4. The weight's probability on the detached side -/

/-- **Deliverable 4.** The tail succeeds in `detachedWinStW` exactly as often as the weight holds in `fparGame`. -/
theorem detachedWinStW_weight_eq (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) {c : Nat}
    (hc : c ≤ SEARCH_CAP) :
    Pr[fun r => r.2 = true | detachedWinStW sgn Q adv c] =
      Pr[= true | (simulateQ shared (fparGame c)).run' ∅] := by
  have hR : Pr[= true | (simulateQ shared (fparGame c)).run' ∅] =
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (fullOverlay (extend (allDomain sgn Q adv) ∅ g) ω))
          (liftM (fparM c (skSeedOf ω.sk)) : OracleComp World Bool)] := by
    rw [fparGame_eq_bind, ← probOutput_evalSPMF,
      shared_keyed_eq_overlay (allDomain sgn Q adv)
        (fun sk => (liftM (fparM c (skSeedOf sk)) : OracleComp World Bool))
        (fun sk => (footprint_fparM_subset_tailDomain hc sk).trans (tailDomain_subset_allDomain sgn Q adv)),
      probOutput_evalSPMF]
  rw [hR]
  unfold detachedWinStW
  rw [probEvent_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine tsum_congr fun ω => ?_
  congr 1
  rw [← probEvent_evalSPMF, shared_eager _ (allDomain sgn Q adv)
      (footprint_detachedTail_subset_allDomain sgn ω Q adv hc) ∅, probEvent_evalSPMF,
    probEvent_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine tsum_congr fun g => ?_
  congr 1
  rw [simulateQ_fixed_detachedTail, simulateQ_fixed_liftM', eval_fparM_fullOverlay, probEvent_map]
  cases tailVal c ω.v (extend (allDomain sgn Q adv) ∅ g)
  · have e1 : ((fun r : DetState × Bool => r.2 = true) ∘ fun st => (st, false)) = fun _ => False := by
      funext st; simp
    rw [e1]; simp
  · have e1 : ((fun r : DetState × Bool => r.2 = true) ∘ fun st => (st, true)) = fun _ => True := by
      funext st; simp
    rw [e1]; simp

/-- The direction the final normalisation needs. -/
theorem detachedWinStW_weight_le (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) {c : Nat}
    (hc : c ≤ SEARCH_CAP) :
    Pr[fun r => r.2 = true | detachedWinStW sgn Q adv c] ≤
      Pr[= true | (simulateQ shared (fparGame c)).run' ∅] :=
  le_of_eq (detachedWinStW_weight_eq sgn Q adv hc)

end ShrincsGolfCandidate.Tail7.Security
