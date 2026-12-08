import ShrincsGolfCandidate.Tail7.Security.WeightGame

/-!
# Tail7 security, package `Reduce`: fixed-oracle tools, swap invariance, the sum lemma

`Reduce.lean` is the package entry; this file holds §1, §2 and §4 of its plan.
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
set_option maxHeartbeats 400000

-- As in `FiniteTable`: never unfold a footprint (its coin branches range over all answers).
attribute [local irreducible] footprint

/-! ### 1. Fixed-oracle tools -/

/-- A fixed-oracle run reads the oracle only on the program's footprint. -/
theorem simulateQ_fixed_congr {α : Type} (h₁ h₂ : Hash) :
    ∀ (p : OracleComp World α), (∀ q ∈ footprint p, h₁ q = h₂ q) →
      simulateQ (fixed h₁) p = simulateQ (fixed h₂) p := by
  intro p
  induction p using OracleComp.inductionOn with
  | pure a => intro _; rfl
  | query_bind q k ih =>
    intro heq
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    cases q with
    | inl n =>
      simp only [fixed]
      exact bind_congr fun x => ih x fun r hr => heq r ((mem_footprint_query_inl n k r).mpr ⟨x, hr⟩)
    | inr r0 =>
      have h0 : h₁ r0 = h₂ r0 := heq r0 ((mem_footprint_query_inr r0 k r0).mpr (Or.inl rfl))
      simp only [fixed, pure_bind]
      rw [h0]
      exact ih (h₂ r0) fun r hr => heq r ((mem_footprint_query_inr r0 k r).mpr (Or.inr ⟨h₂ r0, hr⟩))

theorem simulateQ_fixed_liftProb {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    change simulateQ (fixed h) ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change query (spec := unifSpec) q >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
    exact bind_congr fun v => ih v

theorem runFixed_liftProb {α : Type} (h : Hash) (p : ProbComp α) (u : Nat) :
    runFixed h (liftM p : OracleComp World α) u = p >>= fun x => pure (x, u) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [runFixed_pure]
  | query_bind q k ih =>
    rw [liftM_bind]
    change runFixed h ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) u = _
    rw [runFixed_query, bind_assoc]
    change (query (spec := unifSpec) q >>= fun v => runFixed h (liftM (k v)) u) = _
    exact bind_congr fun v => ih v

theorem simulateQ_fixed_liftHash {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    change simulateQ (fixed h) ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change pure (h q) >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
    rw [pure_bind, ih]
    rfl

theorem runFixed_ge {α : Type} (h : Hash) (p : OracleComp World α) :
    ∀ (u : Nat) (r : α × Nat), r ∈ support (runFixed h p u) → u ≤ r.2 := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro u r hr
    simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact le_rfl
  | query_bind q k ih =>
    intro u r hr
    rw [runFixed_query, mem_support_bind_iff] at hr
    rcases hr with ⟨v, _, hv⟩
    exact le_trans (Nat.le_add_right u (hashCost q)) (ih v (u + hashCost q) r hv)

theorem runFixed_map' {α β : Type} (h : Hash) (f : α → β) (p : OracleComp World α) (u : Nat) :
    runFixed h (f <$> p) u = (fun r => (f r.1, r.2)) <$> runFixed h p u := by
  rw [map_eq_pure_bind, runFixed_bind, map_eq_pure_bind]
  exact bind_congr fun r => by simp only [runFixed_pure]

theorem calls_le_compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p ≤ compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact le_rfl
  | query_bind q k ih =>
    have e1 : calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + calls h (k (h q)) := rfl
    have e2 : compBlocks h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        q.blocks + compBlocks h (k (h q)) := rfl
    rw [e1, e2]
    have hb : 1 ≤ q.blocks := by unfold Query.blocks; omega
    have := ih (h q)
    omega

/-- The parent's verifier makes at most `2367` hash calls on any input (`compBlocks_verifyIdeal_le`). -/
theorem calls_verifyIdeal_le (h : Hash) (x : Message × PublicKey × Bytes S_BYTES) :
    calls h (verifyIdeal x) ≤ 2367 :=
  (calls_le_compBlocks h _).trans (compBlocks_verifyIdeal_le h x)

/-- Tail7's signer makes at least one hash call (the message PRF). -/
theorem calls_signIdeal7_pos (h : Hash) (sk : SecretKey) (msg : Message) :
    1 ≤ calls h (idealProgram7 .sign (sk, msg)) := by
  obtain ⟨k, hk⟩ : ∃ k, idealProgram7 .sign (sk, msg) = hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k :=
    ⟨_, rfl⟩
  rw [hk, calls_bind, calls_hQuery]
  exact Nat.le_add_right 1 _

theorem option_unit_of_isSome {o : Option Unit} (ho : o.isSome = true) : o = some () := by
  cases o with
  | none => simp at ho
  | some u => cases u; rfl

theorem winner_lt {h : Hash} {s : BitVec 128} {c : Nat} (hw : winner h s = some c) : c < SEARCH_CAP := by
  dsimp only [winner] at hw
  have := ((firstMatch_eq_some_iff h _ _ _ _ _ SEARCH_CAP 0 c).mp hw).2.1
  omega

theorem lt_pow64_of_lt_cap {c : Nat} (hc : c < SEARCH_CAP) : c < 2 ^ 64 :=
  lt_of_lt_of_le hc (by unfold SEARCH_CAP; norm_num)

/-! ### 2. Swap invariance of the uniform oracle -/

/-- `σ` restricted to `D`: `σ q` when it lies in `D`, else `q`. -/
noncomputable def restrictSwap (σ : Query → Query) (D : Finset Query) (x : D) : D :=
  @dite _ (σ x.1 ∈ D) (Classical.propDecidable _) (fun hx => ⟨σ x.1, hx⟩) (fun _ => x)

theorem restrictSwap_involutive (σ : Query → Query) (hσ : Function.Involutive σ) (D : Finset Query) :
    Function.Involutive (restrictSwap σ D) := by
  intro x
  rcases x with ⟨q, hq⟩
  by_cases hx : σ q ∈ D
  · have hb : σ (σ q) ∈ D := by rw [hσ q]; exact hq
    have e1 : restrictSwap σ D ⟨q, hq⟩ = ⟨σ q, hx⟩ := by simp only [restrictSwap, dif_pos hx]
    have e2 : restrictSwap σ D ⟨σ q, hx⟩ = ⟨σ (σ q), hb⟩ := by simp only [restrictSwap, dif_pos hb]
    rw [e1, e2]
    exact Subtype.ext (hσ q)
  · have e1 : restrictSwap σ D ⟨q, hq⟩ = ⟨q, hq⟩ := by simp only [restrictSwap, dif_neg hx]
    rw [e1, e1]

/-- The uniform table on `D` is invariant under precomposition with an involution of `D`. -/
theorem tableDraw_tsum_comp (D : Finset Query) (τ : D → D) (hτ : Function.Involutive τ)
    (F : (D → BitVec 256) → ℝ≥0∞) :
    ∑' g, Pr[= g | tableDraw D] * F (g ∘ τ) = ∑' g, Pr[= g | tableDraw D] * F g := by
  let e : (D → BitVec 256) ≃ (D → BitVec 256) :=
    { toFun := fun g => g ∘ τ
      invFun := fun g => g ∘ τ
      left_inv := fun g => funext fun x => congrArg g (hτ x)
      right_inv := fun g => funext fun x => congrArg g (hτ x) }
  have hp : ∀ g, Pr[= g | tableDraw D] = Pr[= e g | tableDraw D] := fun g => by
    unfold tableDraw
    exact @probOutput_uniformSample_inj _ (tableSampler D) g (e g)
  rw [← Equiv.tsum_eq e (fun g => Pr[= g | tableDraw D] * F g)]
  refine tsum_congr fun g => ?_
  rw [hp g]; rfl

/-- **Swap invariance, eager form.** For an involution `σ` of the query space and a finite domain `D`
    holding the footprint of `p` and its image under `σ`, averaging the run of `p` against the eager table
    read through `σ` gives the lazy oracle's law. -/
theorem swap_eager {α : Type} (p : OracleComp World α) (ev : α → Prop) (σ : Query → Query)
    (hσ : Function.Involutive σ) (D : Finset Query) (hD : ∀ q ∈ footprint p, q ∈ D)
    (hσD : ∀ q ∈ footprint p, σ q ∈ D) :
    ∑' g, Pr[= g | tableDraw D] * Pr[ev | simulateQ (fixed (fun q => extend D ∅ g (σ q))) p] =
      Pr[ev | (simulateQ shared p).run' ∅] := by
  have hfix : ∀ g : D → BitVec 256,
      simulateQ (fixed (fun q => extend D ∅ g (σ q))) p =
        simulateQ (fixed (extend D ∅ (g ∘ restrictSwap σ D))) p := fun g =>
    simulateQ_fixed_congr _ _ p fun q hq => by
      have hqD : q ∈ D := hD q hq
      have hsq : σ q ∈ D := hσD q hq
      simp [extend, restrictSwap, hsq, hqD]
  have hsum : ∑' g, Pr[= g | tableDraw D] * Pr[ev | simulateQ (fixed (fun q => extend D ∅ g (σ q))) p] =
      ∑' g, Pr[= g | tableDraw D] * Pr[ev | simulateQ (fixed (extend D ∅ (g ∘ restrictSwap σ D))) p] :=
    tsum_congr fun g => by rw [hfix g]
  rw [hsum, tableDraw_tsum_comp D (restrictSwap σ D) (restrictSwap_involutive σ hσ D)
    (fun g => Pr[ev | simulateQ (fixed (extend D ∅ g)) p])]
  have hall : footprint p ⊆ D := fun q hq => hD q hq
  have h2 : Pr[ev | (simulateQ shared p).run' ∅] =
      Pr[ev | (do let g ← tableDraw D; simulateQ (fixed (extend D ∅ g)) p)] := by
    rw [← probEvent_evalSPMF, shared_eager p D hall ∅, probEvent_evalSPMF]
  rw [h2, probEvent_bind_eq_tsum]

/-- Rename every hash query through `σ`; coins are forwarded. -/
def renameStep {α : Type} (σ : Query → Query) (q : World.Domain)
    (recur : World.Range q → OracleComp World α) : OracleComp World α :=
  match q, recur with
  | .inl n, recur => (liftM (World.query (.inl n)) : OracleComp World _) >>= recur
  | .inr r, recur => (liftM (World.query (.inr (σ r))) : OracleComp World _) >>= recur

/-- `p` run against the oracle read through `σ`, as a computation on the plain oracle. -/
def renameQ {α : Type} (σ : Query → Query) : OracleComp World α → OracleComp World α :=
  OracleComp.construct (fun a => pure a) (fun q _ recur => renameStep σ q recur)

theorem renameQ_coin {α : Type} (σ : Query → Query) (n : ℕ)
    (k : World.Range (.inl n) → OracleComp World α) :
    renameQ σ ((liftM (World.query (.inl n)) : OracleComp World _) >>= k) =
      (liftM (World.query (.inl n)) : OracleComp World _) >>= fun x => renameQ σ (k x) := rfl

theorem renameQ_hash {α : Type} (σ : Query → Query) (r : Query)
    (k : World.Range (.inr r) → OracleComp World α) :
    renameQ σ ((liftM (World.query (.inr r)) : OracleComp World _) >>= k) =
      (liftM (World.query (.inr (σ r))) : OracleComp World _) >>= fun x => renameQ σ (k x) := rfl

theorem fixed_renameQ {α : Type} (σ : Query → Query) (h : Hash) (p : OracleComp World α) :
    simulateQ (fixed h) (renameQ σ p) = simulateQ (fixed (fun q => h (σ q))) p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    cases q with
    | inl n =>
      rw [renameQ_coin, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
      simp only [fixed]
      exact bind_congr fun x => ih x
    | inr r =>
      rw [renameQ_hash, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
      simp only [fixed, pure_bind]
      exact ih _

theorem footprint_renameQ {α : Type} (σ : Query → Query) (p : OracleComp World α) :
    ∀ q ∈ footprint (renameQ σ p), ∃ r ∈ footprint p, q = σ r := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro q hq
    have : renameQ σ (pure a : OracleComp World α) = pure a := rfl
    rw [this, footprint_pure] at hq
    simp at hq
  | query_bind q k ih =>
    intro x hx
    cases q with
    | inl n =>
      rw [renameQ_coin, mem_footprint_query_inl] at hx
      obtain ⟨y, hy⟩ := hx
      obtain ⟨r, hr, rfl⟩ := ih y x hy
      exact ⟨r, (mem_footprint_query_inl n k r).mpr ⟨y, hr⟩, rfl⟩
    | inr r0 =>
      rw [renameQ_hash, mem_footprint_query_inr] at hx
      rcases hx with rfl | ⟨y, hy⟩
      · exact ⟨r0, (mem_footprint_query_inr r0 k r0).mpr (Or.inl rfl), rfl⟩
      · obtain ⟨r, hr, rfl⟩ := ih y x hy
        exact ⟨r, (mem_footprint_query_inr r0 k r).mpr (Or.inr ⟨y, hr⟩), rfl⟩

/-- **Swap invariance, lazy form.** Running any `World` computation against the lazy random oracle read
    through an involution `σ` of the query space has the same law as running it directly. -/
theorem swap_invariance {α : Type} (p : OracleComp World α) (ev : α → Prop) (σ : Query → Query)
    (hσ : Function.Involutive σ) :
    Pr[ev | (simulateQ shared (renameQ σ p)).run' ∅] = Pr[ev | (simulateQ shared p).run' ∅] := by
  let D : Finset Query := footprint p ∪ (footprint p).image σ
  have hD : footprint (renameQ σ p) ⊆ D := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := footprint_renameQ σ p q hq
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hr)
  rw [← probEvent_evalSPMF, shared_eager _ D hD ∅, probEvent_evalSPMF, probEvent_bind_eq_tsum]
  simp only [fixed_renameQ]
  exact swap_eager p ev σ hσ D (fun q hq => Finset.mem_union_left _ hq)
    (fun q hq => Finset.mem_union_right _ (Finset.mem_image_of_mem σ hq))

/-! ### 4. The sum lemma -/

theorem sum_ite_some_le_one (w : Option Nat) (s : Finset Nat) :
    ∑ c ∈ s, (if w = some c then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  cases w with
  | none => simp
  | some a =>
    calc ∑ c ∈ s, (if some a = some c then (1 : ℝ≥0∞) else 0)
        ≤ ∑ c ∈ s, (if c = a then (1 : ℝ≥0∞) else 0) :=
          Finset.sum_le_sum fun c _ => by split_ifs <;> simp_all
      _ = if a ∈ s then 1 else 0 := Finset.sum_ite_eq' s a (fun _ => (1 : ℝ≥0∞))
      _ ≤ 1 := by split_ifs <;> simp

/-- **The sum lemma.** The weights of the counters below the cap sum to at most one: under the uniform
    oracle the `c`-th weight is `Pr[winner = some c]` (swap invariance), and these events are disjoint. -/
theorem fpar_sum_le_one (hInv : ∀ c : Nat, c < 2 ^ 64 → Function.Involutive (swapQ c))
    (hWin : ∀ (h : Hash) (s : BitVec 128) (c : Nat), c < SEARCH_CAP →
      (winner h s = some c ↔ Fpar c (swapHash c h) s))
    (hFpar : ∀ (c : Nat) (h : Hash) (s : BitVec 128), evalWithAnswerFn h (fparM c s) = decide (Fpar c h s)) :
    ∑ c ∈ Finset.range SEARCH_CAP, Pr[= true | (simulateQ shared (fparGame c)).run' ∅] ≤ 1 := by
  let D : Finset Query := (Finset.range SEARCH_CAP).biUnion
    (fun c => footprint (fparGame c) ∪ (footprint (fparGame c)).image (swapQ c))
  have hDc : ∀ c ∈ Finset.range SEARCH_CAP, ∀ q ∈ footprint (fparGame c), q ∈ D ∧ swapQ c q ∈ D := by
    intro c hc q hq
    exact ⟨Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_union_left _ hq⟩,
      Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)⟩⟩
  have hterm : ∀ c ∈ Finset.range SEARCH_CAP, Pr[= true | (simulateQ shared (fparGame c)).run' ∅] =
      ∑' g, Pr[= g | tableDraw D] * Pr[= true | simulateQ (fixed (swapHash c (extend D ∅ g))) (fparGame c)] := by
    intro c hc
    have hs := swap_eager (fparGame c) (fun b => b = true) (swapQ c)
      (hInv c (lt_pow64_of_lt_cap (Finset.mem_range.mp hc))) D
      (fun q hq => (hDc c hc q hq).1) (fun q hq => (hDc c hc q hq).2)
    simp only [probEvent_eq_eq_probOutput] at hs
    exact hs.symm
  have hfix : ∀ (h : Hash) (c : Nat), c < SEARCH_CAP →
      Pr[= true | simulateQ (fixed (swapHash c h)) (fparGame c)] =
        ∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          (if winner h (skSeedOf sk) = some c then 1 else 0) := by
    intro h c hc
    unfold fparGame
    rw [simulateQ_bind, simulateQ_fixed_liftProb, probOutput_bind_eq_tsum]
    refine tsum_congr fun sk => ?_
    rw [simulateQ_fixed_liftHash, probOutput_pure, hFpar]
    congr 1
    by_cases hw : winner h (skSeedOf sk) = some c
    · have hf : Fpar c (swapHash c h) (skSeedOf sk) := (hWin h _ c hc).mp hw
      simp [hw, hf]
    · have hf : ¬ Fpar c (swapHash c h) (skSeedOf sk) := fun hf => hw ((hWin h _ c hc).mpr hf)
      simp [hw, hf]
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  calc ∑' g, ∑ c ∈ Finset.range SEARCH_CAP, Pr[= g | tableDraw D] *
          Pr[= true | simulateQ (fixed (swapHash c (extend D ∅ g))) (fparGame c)]
      ≤ ∑' g, Pr[= g | tableDraw D] * 1 := by
        refine ENNReal.tsum_le_tsum fun g => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul' le_rfl ?_
        rw [Finset.sum_congr rfl fun c hc => hfix (extend D ∅ g) c (Finset.mem_range.mp hc),
          ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        calc ∑' sk, ∑ c ∈ Finset.range SEARCH_CAP, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
                (if winner (extend D ∅ g) (skSeedOf sk) = some c then 1 else 0)
            ≤ ∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] * 1 := by
              refine ENNReal.tsum_le_tsum fun sk => ?_
              rw [← Finset.mul_sum]
              exact mul_le_mul' le_rfl (sum_ite_some_le_one _ _)
          _ ≤ 1 := by simp only [mul_one]; exact tsum_probOutput_le_one
    _ ≤ 1 := by simp only [mul_one]; exact tsum_probOutput_le_one


end ShrincsGolfCandidate.Tail7.Security
