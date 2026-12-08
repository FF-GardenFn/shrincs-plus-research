import ShrincsGolfCandidate.Tail7.Budgets

/-!
# Tail7: probability that key generation reaches the search cap (package B, for completeness)

`keygenIdeal7_none_le`: under the lazy random oracle, `keygenIdeal7 sk` returns `none` with probability at most
`2^-130`, the hypothesis `hCap` of `Tail7/Completeness.lean` (`completeness7`), stated character for character;
it is derived from the sharp form `keygenIdeal7_none_le_161` (`2^-161`).

Proof: the same trial analysis as the budgets (`Tail7/Budgets.lean` §4), with the result functional
`1[none]` in place of the block moment. A trial with counter `c ≥ 1` misses with probability at most
`ρ = 255/256 + 2 ε` (`ε = 2^19 / 2^120`) whatever happened before; trial `0` is charged `1`; so
`Pr[none] ≤ ρ^28671 ≤ 2^-161` (`(255/256)^28671 ≈ 2^-161.9`). The built top tree always has the spine shape
(`spineOf_build_isSome`), so the search never returns `none` on shape.
-/

namespace ShrincsGolfCandidate.Tail7.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Budgets
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

/-! ### Expectation of a result functional under the lazy oracle -/

/-- `E[g(result)]` of `oa` under the lazy random oracle started at cache `c`. -/
noncomputable def PE {α : Type} (oa : OracleComp HashSpec α) (c : RCache) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  expectedValue (roRun oa c) (fun x => g x.1)

theorem PE_pure {α : Type} (a : α) (c : RCache) (g : α → ℝ≥0∞) :
    PE (pure a : OracleComp HashSpec α) c g = g a := by
  simp [PE]

theorem PE_bind_eq {α β : Type} (oa : OracleComp HashSpec α) (f : α → OracleComp HashSpec β)
    (c : RCache) (g : β → ℝ≥0∞) :
    PE (oa >>= f) c g = expectedValue (roRun oa c) (fun x => PE (f x.1) x.2 g) := by
  unfold PE
  rw [roRun_bind, ev_bind]

theorem PE_bind_le {α β : Type} (oa : OracleComp HashSpec α) (f : α → OracleComp HashSpec β)
    (c : RCache) (g : β → ℝ≥0∞) (b : ℝ≥0∞)
    (h : ∀ x ∈ support (roRun oa c), PE (f x.1) x.2 g ≤ b) : PE (oa >>= f) c g ≤ b := by
  rw [PE_bind_eq]
  exact expectedValue_le_of_support h

theorem PE_query_worst {γ : Type} (q : Query) (c : RCache) (f : BitVec 256 → OracleComp HashSpec γ)
    (g : γ → ℝ≥0∞) (b : ℝ≥0∞) (hf : ∀ u c', Ext q c c' → PE (f u) c' g ≤ b) :
    PE (hQuery q >>= f) c g ≤ b :=
  PE_bind_le _ _ _ _ _ fun x hx => by
    rw [roRun_hQuery] at hx
    exact hf x.1 x.2 (ext_of_mem_support hx)

theorem PE_query_fresh {γ : Type} (q : Query) (c : RCache) (hc : c q = none)
    (f : BitVec 256 → OracleComp HashSpec γ) (g : γ → ℝ≥0∞) (P : BitVec 256 → Prop) [DecidablePred P]
    (x y : ℝ≥0∞) (hf : ∀ u, PE (f u) (c.cacheQuery q u) g ≤ if P u then x else y) :
    PE (hQuery q >>= f) c g ≤
      Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * x +
        Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * y := by
  rw [PE_bind_eq, roRun_hQuery, expectedValue_ro_fresh q c hc]
  exact ev_ite_le P x y _ hf

/-! ### The miss probability of the trial loop -/

/-- Per-trial miss bound `ρ = 255/256 + 2 ε`. -/
noncomputable def rhoM (M : Nat) : ℝ≥0∞ := ENNReal.ofReal (255 / 256) + 2 * epsM M

/-- `255/256 ≤ 1` (the name keeps the first version's label). -/
theorem ofReal_127_le_one : ENNReal.ofReal (255 / 256) ≤ 1 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Miss chain, counters `c ≥ 1`.** For a continuation worth at most `1` on `none` and `0` on a winner, the
    loop with `fuel` trials left is worth at most `ρ^fuel`. -/
theorem PE_matchLoop_le {β : Type} (kl kr s6 s7 xL : Node)
    (k : Option (BitVec 256 × BitVec 256 × BitVec 256) → OracleComp HashSpec β) (g : β → ℝ≥0∞)
    (M : Nat) (hk0 : ∀ c, PE (k none) c g ≤ 1) (hk1 : ∀ r c, PE (k (some r)) c g ≤ 0) :
    ∀ fuel c (cache : RCache), 1 ≤ c → c + fuel ≤ 2 ^ 64 →
      (∀ c', c ≤ c' → c' < c + fuel → cache (wireH 3 c' 7 5 kl kr) = none) →
      cnt (wireH 3 0 3 6 s6) cache + fuel ≤ M → cnt (wireH 3 0 1 7 s7) cache + fuel ≤ M →
      PE (matchLoop kl kr s6 s7 xL fuel c >>= k) cache g ≤ rhoM M ^ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro c cache _ _ _ _ _
    simp only [matchLoop, pure_bind, pow_zero]
    exact hk0 cache
  | succ fuel ih =>
    intro c cache hc1 hcb hq1 hc2 hc3
    have hc64 : c < 2 ^ 64 := by omega
    have hbr : ∀ (a b : BitVec 256) (x x' : Node) (c1 c2 : RCache) (y : BitVec 256) (c3 : RCache),
        Ext (wireH 3 c 7 5 kl kr) cache c1 → Ext (wireH 3 0 3 6 s6 x) c1 c2 →
        Ext (wireH 3 0 1 7 s7 x') c2 c3 →
        PE ((if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
          else matchLoop kl kr s6 s7 xL fuel (c + 1)) >>= k) c3 g ≤
          (if f7 (merkleNodeOf y) = f7 xL then 0 else rhoM M ^ fuel) := by
      intro a b x x' c1 c2 y c3 e1 e2 e3
      obtain ⟨_, i2, i3, i4⟩ := chain_inv (fun _ => True) (fun _ _ _ _ _ => trivial) kl kr s6 s7 M fuel c
        (by omega) e1 e2 e3 trivial (fun c' h1 h2 => hq1 c' (by omega) (by omega)) hc2 hc3
      split_ifs with hy
      · rw [pure_bind]; exact hk1 _ _
      · exact ih (c + 1) c3 (by omega) (by omega) i2 i3 i4
    have hLy : ∀ (a b : BitVec 256) (x : Node) (c1 c2 : RCache),
        Ext (wireH 3 c 7 5 kl kr) cache c1 → Ext (wireH 3 0 3 6 s6 x) c1 c2 →
        PE (hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b)) >>= fun y =>
          (if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
            else matchLoop kl kr s6 s7 xL fuel (c + 1)) >>= k) c2 g ≤
          (if (c2 (wireH 3 0 1 7 s7 (merkleNodeOf b))).isSome = true then rhoM M ^ fuel
            else ENNReal.ofReal (255 / 256) * rhoM M ^ fuel) := by
      intro a b x c1 c2 e1 e2
      split_ifs with hs
      · refine PE_query_worst _ c2 _ g _ fun y c3 e3 => ?_
        refine (hbr a b x (merkleNodeOf b) c1 c2 y c3 e1 e2 e3).trans ?_
        split_ifs
        · simp
        · exact le_rfl
      · have hnone : c2 (wireH 3 0 1 7 s7 (merkleNodeOf b)) = none :=
          Option.not_isSome_iff_eq_none.mp hs
        refine (PE_query_fresh _ c2 hnone _ g (fun y => f7 (merkleNodeOf y) = f7 xL) 0 (rhoM M ^ fuel)
          (fun y => hbr a b x (merkleNodeOf b) c1 c2 y _ e1 e2 (Or.inr ⟨y, rfl⟩))).trans (le_of_eq ?_)
        rw [prob_hit, prob_miss, mul_zero, zero_add]
    have hLb : ∀ (a : BitVec 256) (c1 : RCache), Ext (wireH 3 c 7 5 kl kr) cache c1 →
        PE (hQuery (wireH 3 0 3 6 s6 (merkleNodeOf a)) >>= fun b =>
          hQuery (wireH 3 0 1 7 s7 (merkleNodeOf b)) >>= fun y =>
            (if f7 (merkleNodeOf y) = f7 xL then pure (some (a, b, y))
              else matchLoop kl kr s6 s7 xL fuel (c + 1)) >>= k) c1 g ≤
          (if (c1 (wireH 3 0 3 6 s6 (merkleNodeOf a))).isSome = true then rhoM M ^ fuel
            else epsM M * rhoM M ^ fuel + ENNReal.ofReal (255 / 256) * rhoM M ^ fuel) := by
      intro a c1 e1
      have hcnt3 : cnt (wireH 3 0 1 7 s7) c1 ≤ M := by
        have := e1.cnt_eq (F := wireH 3 0 1 7 s7) (fun y => (q1_ne_q3 hc64 _ _ _ _).symm)
        omega
      split_ifs with hs
      · refine PE_query_worst _ c1 _ g _ fun b c2 e2 => ?_
        refine (hLy a b (merkleNodeOf a) c1 c2 e1 e2).trans ?_
        split_ifs
        · exact le_rfl
        · exact (mul_le_mul' ofReal_127_le_one le_rfl).trans (le_of_eq (one_mul _))
      · have hnone : c1 (wireH 3 0 3 6 s6 (merkleNodeOf a)) = none :=
          Option.not_isSome_iff_eq_none.mp hs
        refine (PE_query_fresh _ c1 hnone _ g
          (fun b => (c1 (wireH 3 0 1 7 s7 (merkleNodeOf b))).isSome = true) (rhoM M ^ fuel)
          (ENNReal.ofReal (255 / 256) * rhoM M ^ fuel) (fun b => ?_)).trans ?_
        · have h := hLy a b (merkleNodeOf a) c1 _ e1 (Or.inr ⟨b, rfl⟩)
          rw [QueryCache.cacheQuery_of_ne c1 b (q2_ne_q3 _ _ _ _).symm] at h
          exact h
        · exact add_le_add (mul_le_mul' (prob_cached_le_M _ c1 M hcnt3) le_rfl)
            ((mul_le_mul' probEvent_le_one le_rfl).trans (le_of_eq (one_mul _)))
    have hq1c : cache (wireH 3 c 7 5 kl kr) = none := hq1 c le_rfl (by omega)
    simp only [matchLoop, bind_assoc]
    refine (PE_query_fresh _ cache hq1c _ g
      (fun a => (cache (wireH 3 0 3 6 s6 (merkleNodeOf a))).isSome = true) (rhoM M ^ fuel)
      (epsM M * rhoM M ^ fuel + ENNReal.ofReal (255 / 256) * rhoM M ^ fuel) (fun a => ?_)).trans ?_
    · have h := hLb a _ (Or.inr ⟨a, rfl⟩)
      rw [QueryCache.cacheQuery_of_ne cache a (q1_ne_q2 hc64 _ _ _ _).symm] at h
      exact h
    · refine (add_le_add (mul_le_mul' (prob_cached_le_M _ cache M (by omega)) le_rfl)
        (mul_le_mul' probEvent_le_one le_rfl)).trans (le_of_eq ?_)
      unfold rhoM
      ring

/-- **Miss chain from counter `0`**: trial `0` is charged `1`, then `ρ^fuel`. -/
theorem PE_matchLoop_zero_le {β : Type} (kl kr s6 s7 xL : Node)
    (k : Option (BitVec 256 × BitVec 256 × BitVec 256) → OracleComp HashSpec β) (g : β → ℝ≥0∞)
    (M : Nat) (hk0 : ∀ c, PE (k none) c g ≤ 1) (hk1 : ∀ r c, PE (k (some r)) c g ≤ 0)
    (fuel : Nat) (cache : RCache) (hcb : fuel + 1 ≤ 2 ^ 64)
    (hq1 : ∀ c', 1 ≤ c' → c' < 1 + fuel → cache (wireH 3 c' 7 5 kl kr) = none)
    (hc2 : cnt (wireH 3 0 3 6 s6) cache + (fuel + 1) ≤ M)
    (hc3 : cnt (wireH 3 0 1 7 s7) cache + (fuel + 1) ≤ M) :
    PE (matchLoop kl kr s6 s7 xL (fuel + 1) 0 >>= k) cache g ≤ rhoM M ^ fuel := by
  have hmain := PE_matchLoop_le kl kr s6 s7 xL k g M hk0 hk1
  simp only [matchLoop, bind_assoc]
  refine PE_query_worst _ cache _ g _ fun a c1 e1 => ?_
  refine PE_query_worst _ c1 _ g _ fun b c2 e2 => ?_
  refine PE_query_worst _ c2 _ g _ fun y c3 e3 => ?_
  obtain ⟨_, i2, i3, i4⟩ := chain_inv (fun _ => True) (fun _ _ _ _ _ => trivial) kl kr s6 s7 M fuel 0
    (by omega) e1 e2 e3 trivial (fun c' h1 h2 => hq1 c' (by omega) (by omega)) hc2 hc3
  split_ifs with hy
  · rw [pure_bind]; exact (hk1 _ _).trans (by simp)
  · exact hmain fuel 1 c3 le_rfl (by omega) i2 i3 i4

/-- **Miss chain of the search** on a tree of the spine shape. -/
theorem PE_matchSearch_le {β : Type} (t : MerkleTree) (ht : (spineOf t).isSome = true)
    (kk : Option MerkleTree → OracleComp HashSpec β) (g : β → ℝ≥0∞)
    (hk0 : ∀ c, PE (kk none) c g ≤ 1) (hk1 : ∀ r c, PE (kk (some r)) c g ≤ 0)
    (cache : RCache)
    (hfresh : ∀ q, queryTag q = TAG_CIRCUIT → word1 q ≠ 0 → cache q = none)
    (hcnt : ∀ F : Node → Query, Function.Injective F → cnt F cache ≤ 392640) :
    PE (matchSearch t >>= kk) cache g ≤ rhoM 524288 ^ 28671 := by
  rcases hsp : spineOf t with _ | sp
  · rw [hsp] at ht; simp at ht
  · simp only [matchSearch, hsp, bind_assoc]
    rw [show SEARCH_CAP = 28671 + 1 from rfl]
    refine PE_matchLoop_zero_le sp.kl sp.kr sp.s6 sp.s7 sp.xL _ g 524288 ?_ ?_ 28671 cache (by norm_num)
      ?_ ?_ ?_
    · intro c; simp only [pure_bind]; exact hk0 c
    · intro r c
      rcases r with ⟨a, b, y⟩
      simp only [pure_bind]; exact hk1 _ c
    · intro c' h1 h2
      exact hfresh _ (queryTag_wireH _ _ _ _ _ _)
        (word1_q1_ne h1 (lt_of_lt_of_le (by omega : c' < 28672) (by norm_num)) _ _)
    · have := hcnt _ (q2_inj sp.s6); omega
    · have := hcnt _ (q3_inj sp.s7); omega

/-! ### The built top tree has the spine shape -/

theorem eval_buildTreeCacheM_succ (h : Hash) (s : BitVec 128) (layer tree n base : Nat) :
    evalWithAnswerFn h (buildTreeCacheM s layer tree (n + 1) base) =
      MerkleTree.node
        (h (wireH layer tree base n
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM s layer tree n (2 * base))).root)
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM s layer tree n (2 * base + 1))).root)))
        (evalWithAnswerFn h (buildTreeCacheM s layer tree n (2 * base)))
        (evalWithAnswerFn h (buildTreeCacheM s layer tree n (2 * base + 1))) := by
  simp only [buildTreeCacheM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

theorem spineOf_build_isSome (h : Hash) (s : BitVec 128) :
    (spineOf (evalWithAnswerFn h (buildL3CacheM s))).isSome = true := by
  have e9 : evalWithAnswerFn h (buildL3CacheM s) = _ := eval_buildTreeCacheM_succ h s 3 0 8 0
  have e8 : evalWithAnswerFn h (buildTreeCacheM s 3 0 8 (2 * 0 + 1)) = _ :=
    eval_buildTreeCacheM_succ h s 3 0 7 (2 * 0 + 1)
  have e7 : evalWithAnswerFn h (buildTreeCacheM s 3 0 7 (2 * (2 * 0 + 1) + 1)) = _ :=
    eval_buildTreeCacheM_succ h s 3 0 6 _
  have e6 : evalWithAnswerFn h (buildTreeCacheM s 3 0 6 (2 * (2 * (2 * 0 + 1) + 1) + 1)) = _ :=
    eval_buildTreeCacheM_succ h s 3 0 5 _
  rw [e9, e8, e7, e6]
  rfl

/-! ### The cap probability -/

/-- `ρ^28671 ≤ 2^-161`: `161 · 0.6931471808 = 111.60 ≤ (1/256 - 2 ε) · 28671 = 111.996`. -/
theorem cap_num : rhoM 524288 ^ 28671 ≤ ENNReal.ofReal ((1 / 2) ^ 161) := by
  have hr : rhoM 524288 = ENNReal.ofReal (255 / 256 + 2 * (((524288 : ℕ) : ℝ) / 2 ^ 120)) := by
    unfold rhoM epsM
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hr, ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have key := pow_one_sub_le_inv_two_pow (A := 1) (B := 1 / 256 - 2 * (((524288 : ℕ) : ℝ) / 2 ^ 120))
    (by norm_num) (by norm_num) (by norm_num) (N := 28671) (K := 161) (by norm_num)
  have e : (255 / 256 + 2 * (((524288 : ℕ) : ℝ) / 2 ^ 120)) =
      (1 - (1 / 256 - 2 * (((524288 : ℕ) : ℝ) / 2 ^ 120))) / 1 := by ring
  rw [e]
  exact key

/-- **Cap probability of key generation, sharp form**: the lazy random oracle makes all `28,672` trials miss
    with probability at most `2^-161`. -/
theorem keygenIdeal7_none_le_161 :
    ∀ sk : SecretKey, Pr[= none | withRandomOracle (keygenIdeal7 sk)] ≤ ENNReal.ofReal ((1 / 2) ^ 161) := by
  intro sk
  have hPr : Pr[= none | withRandomOracle (keygenIdeal7 sk)] =
      PE (keygenIdeal7 sk) ∅ (fun r => if r = none then 1 else 0) := by
    rw [← probEvent_eq_eq_probOutput, ← expectedValue_ite_one, withRandomOracle, StateT.run'_eq, ev_map]
    rfl
  rw [hPr]
  refine le_trans ?_ cap_num
  unfold keygenIdeal7
  refine PE_bind_le _ _ _ _ _ fun x hx => ?_
  have hshape : (spineOf x.1).isSome = true := by
    obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
      (buildL3CacheM (skSeedOf sk)) ∅ x.1).mpr ⟨x.2, hx⟩
    rw [← hh]
    exact spineOf_build_isSome h _
  refine PE_matchSearch_le x.1 hshape _ _ ?_ ?_ x.2 ?_ ?_
  · intro c
    simp [PE_pure]
  · intro t c
    dsimp only
    refine PE_bind_le _ _ _ _ _ fun y _ => ?_
    simp [PE_pure]
  · intro q _ hw
    exact roRun_preserves_fresh (onlyP0_buildL3CacheM _) (fun h => hw h.2) ∅ rfl x hx
  · intro F hF
    have := cnt_roRun_le F hF _ KEYGEN_PAD_BLOCKS (fun h => (compBlocks_buildL3CacheM h _).le) ∅ x hx
    rw [cnt_empty] at this
    unfold KEYGEN_PAD_BLOCKS at this
    omega

/-- **Cap probability of key generation** (hypothesis `hCap` of `completeness7`), from the sharp form:
    `2^-161 ≤ 2^-130`. -/
theorem keygenIdeal7_none_le :
    ∀ sk : SecretKey, Pr[= none | withRandomOracle (keygenIdeal7 sk)] ≤ ENNReal.ofReal ((1 / 2) ^ 130) :=
  fun sk => (keygenIdeal7_none_le_161 sk).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end ShrincsGolfCandidate.Tail7.Budgets
