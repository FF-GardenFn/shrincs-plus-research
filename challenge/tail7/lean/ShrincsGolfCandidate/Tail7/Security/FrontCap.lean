import ShrincsGolfCandidate.Tail7.Security.FrontBase

/-!
# Tail7 security, package `Front` (part 3): the signer cap with the weight

Deliverable 1 (`tail7/SECURITY-ROUTE.md`, section 5, row "signer cap"; section 7, correction 4). The parent's
`trimmed_ideal_le_plain` (`CapReduce2899.lean` 1044) bounds, per key and per fibre `glo` of the answers of tag
below `3`, the fraction of high-tag tables on which the capped signer differs from the plain one by `2^-145`
(`fiber_bound_cap32`). Every query of the weight's honest recomputation has tag `0`, so the weight is a function of
`glo`, and the additive `2^-145` comes out multiplied by the weight's probability.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

attribute [local irreducible] footprint tableDraw extend
attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal M_FTS M_WOTS

/-! ### 1. The key split and the weighted bad-event bound -/

/-- The parent's key split (`trimmed_ideal_le_plain`, `hsplit`) for any keyed program. -/
theorem shared_keyed_split (P : SecretKey → OracleComp World Bool) :
    Pr[= true | (simulateQ shared
        ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>= P)).run' ∅] =
      ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
        Pr[fun b => b = true | (simulateQ shared (P sk)).run' ∅] := by
  rw [← probEvent_eq_eq_probOutput]
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have hsk : (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)).run ∅ =
      (fun sk => (sk, ∅)) <$> ($ᵗ SecretKey : ProbComp SecretKey) := by
    rfl
  rw [hsk, map_eq_pure_bind, bind_assoc]
  simp only [pure_bind, probEvent_bind_eq_tsum]
  rfl

/-- The parent's `shared_event_add_le` (`CapReduce2899.lean` 1019) with a weight: on tables where `p1` and `p2`
    disagree only the tables where also the weight holds are charged, provided `p1` never wins without it. -/
theorem shared_event_add_le_weighted (p1 p2 : OracleComp World Bool) (D : Finset Query)
    (h1 : footprint p1 ⊆ D) (h2 : footprint p2 ⊆ D) (Bad W : (D → BitVec 256) → Prop)
    (hagree : ∀ g, ¬ Bad g →
      simulateQ (fixed (extend D ∅ g)) p1 = simulateQ (fixed (extend D ∅ g)) p2)
    (hW : ∀ g, ¬ W g → Pr[fun b => b = true | simulateQ (fixed (extend D ∅ g)) p1] = 0) :
    Pr[fun b => b = true | (simulateQ shared p1).run' ∅] ≤
      Pr[fun b => b = true | (simulateQ shared p2).run' ∅] + Pr[fun g => Bad g ∧ W g | tableDraw D] := by
  classical
  have hprob : ∀ {β : Type} {c1 c2 : ProbComp β} {P : β → Prop}, 𝒮[c1] = 𝒮[c2] → Pr[P | c1] = Pr[P | c2] := by
    intro β c1 c2 P heq
    simp only [probEvent_eq_tsum_ite, probOutput_def, heq]
  rw [hprob (shared_eager p1 D h1 ∅), hprob (shared_eager p2 D h2 ∅)]
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases hbw : Bad g ∧ W g
  · rw [if_pos hbw]
    calc Pr[= g | tableDraw D] * Pr[fun b => b = true | simulateQ (fixed (extend D ∅ g)) p1]
        ≤ Pr[= g | tableDraw D] * 1 := mul_le_mul' le_rfl probEvent_le_one
      _ = Pr[= g | tableDraw D] := mul_one _
      _ ≤ _ := le_add_self
  · rw [if_neg hbw, add_zero]
    by_cases hb : Bad g
    · have hw : ¬ W g := fun hw => hbw ⟨hb, hw⟩
      rw [hW g hw, mul_zero]
      exact bot_le
    · rw [hagree g hb]

/-- The weight's probability over the eager table is its probability on the shared lazy oracle. -/
theorem prob_weight_eq_shared (D : Finset Query) (c : Nat) (s : BitVec 128)
    (h3 : footprint (liftM (fparM c s) : OracleComp World Bool) ⊆ D) :
    Pr[fun g : D → BitVec 256 => evalWithAnswerFn (extend D ∅ g) (fparM c s) = true | tableDraw D] =
      Pr[fun b => b = true | (simulateQ shared (liftM (fparM c s) : OracleComp World Bool)).run' ∅] := by
  classical
  symm
  rw [← probEvent_evalSPMF, shared_eager _ D h3 ∅, probEvent_evalSPMF, probEvent_bind_eq_tsum,
    probEvent_eq_tsum_ite]
  refine tsum_congr fun g => ?_
  rw [simulateQ_fixed_liftM']
  by_cases hw : evalWithAnswerFn (extend D ∅ g) (fparM c s) = true
  · rw [if_pos hw, hw]
    simp
  · rw [if_neg hw]
    have hf : evalWithAnswerFn (extend D ∅ g) (fparM c s) = false := by simpa using hw
    rw [hf]
    simp

/-! ### 2. The weight is a function of the low-tag fibre -/

theorem onlyQueries_fparM_tag (c : Nat) (s : BitVec 128) :
    Budgets.OnlyQueries (fun q => queryTag q < 3) (fparM c s) :=
  onlyQueries_fparM (fun q => queryTag q < 3) c s
    (Budgets.onlyQueries_mono (fun q (hq : queryTag q < 2) => (by omega : queryTag q < 3))
      (Budgets.onlyQueries_buildL3CacheM s))
    (fun j _ a b => ⟨queryTag_wireH_lt_three _ _ _ _ _ _, queryTag_wireH_lt_three _ _ _ _ _ _,
      queryTag_wireH_lt_three _ _ _ _ _ _⟩)

theorem extend_eq_hLo' (D : Finset Query) (g : D → BitVec 256) (q : Query) (hq : queryTag q < 3) :
    extend D ∅ g q = hLo' D (splitD' D g).1 q := by
  by_cases hD : q ∈ D
  · have hlo : q ∈ Dlo' D := Finset.mem_filter.mpr ⟨hD, hq⟩
    have h1 : extend D ∅ g q = g ⟨q, hD⟩ := by simp [extend, hD]
    have h2 : hLo' D (splitD' D g).1 q = g ⟨q, hD⟩ := by simp [hLo', hlo, splitD']
    rw [h1, h2]
  · have hlo : q ∉ Dlo' D := fun h => hD (Finset.mem_filter.mp h).1
    have h1 : extend D ∅ g q = 0 := by simp [extend, hD]; rfl
    have h2 : hLo' D (splitD' D g).1 q = 0 := by simp [hLo', hlo]
    rw [h1, h2]

/-- Counting over a subtype with its own `Fintype` instance (taken implicitly, so any decidability instance fits). -/
theorem card_subtype_and_le {α : Type} (A B : α → Prop) {i1 : Fintype {x // A x ∧ B x}}
    {i2 : Fintype {x // A x}} : @Fintype.card {x // A x ∧ B x} i1 ≤ @Fintype.card {x // A x} i2 :=
  Fintype.card_le_of_injective (fun x => ⟨x.1, x.2.1⟩) (fun _a _b h => Subtype.ext (Subtype.mk.inj h))

theorem card_subtype_and_false {α : Type} (A B : α → Prop) (hB : ∀ x, ¬ B x)
    {i : Fintype {x // A x ∧ B x}} : @Fintype.card {x // A x ∧ B x} i = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun x => hB x.1 x.2.2⟩

theorem card_subtype_true {α : Type} [Fintype α] (B : α → Prop) (hB : ∀ x, B x)
    {i : Fintype {x // B x}} : @Fintype.card {x // B x} i = Fintype.card α :=
  Fintype.card_congr ⟨fun x => x.1, fun x => ⟨x, hB x⟩, fun _ => rfl, fun _ => rfl⟩

/-- Every table `g` is the split pair `((splitD' D g).1, (splitD' D g).2)`, so counting over `g` is counting over
    the low part and, inside each, the high part. -/
theorem card_split (D : Finset Query) (R : (D → BitVec 256) → Prop) {i1 : Fintype {g : D → BitVec 256 // R g}}
    [i2 : ∀ glo : Dlo' D → BitVec 256, Fintype {ghi : Dhi' D → BitVec 256 // R ((splitD' D).symm (glo, ghi))}] :
    (@Fintype.card {g : D → BitVec 256 // R g} i1 : ENNReal) =
      ∑ glo : Dlo' D → BitVec 256,
        (Fintype.card {ghi : Dhi' D → BitVec 256 // R ((splitD' D).symm (glo, ghi))} : ENNReal) := by
  let e : {g : D → BitVec 256 // R g} ≃
      (glo : Dlo' D → BitVec 256) × {ghi : Dhi' D → BitVec 256 // R ((splitD' D).symm (glo, ghi))} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨(splitD' D g).1, ⟨(splitD' D g).2, by simpa [(splitD' D).symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨(splitD' D).symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => Subtype.ext ((splitD' D).symm_apply_apply g)
    right_inv := fun ⟨glo, ⟨ghi, hgh⟩⟩ => by
      have h1 : (splitD' D ((splitD' D).symm (glo, ghi))).1 = glo :=
        congrArg Prod.fst ((splitD' D).apply_symm_apply (glo, ghi))
      have h2 : (splitD' D ((splitD' D).symm (glo, ghi))).2 = ghi :=
        congrArg Prod.snd ((splitD' D).apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2) }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]

open Classical in
/-- The parent's per-fibre bound (`fiber_bound_cap32`) on the high part of the table, as a count. -/
theorem card_fiber_signIdeal_ne_plain (sk : SecretKey) (D : Finset Query) (hFts : Budgets.Q_fts ⊆ D)
    (hHt : Budgets.Q_ht ⊆ D) (glo : Dlo' D → BitVec 256) :
    (Fintype.card {ghi : Dhi' D → BitVec 256 //
        ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdealPlain (sk, msg))} : ENNReal) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * (Fintype.card (Dhi' D → BitVec 256) : ENNReal) := by
  let eH : {ghi : Dhi' D → BitVec 256 //
      ∃ msg : Message, evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdeal (sk, msg)) ≠
        evalWithAnswerFn (extend D ∅ ((splitD' D).symm (glo, ghi))) (signIdealPlain (sk, msg))} ≃
      {p : (Dm' D → BitVec 256) × (Dw' D → BitVec 256) //
        ∃ msg : Message, evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (hOf' D glo p.1 p.2) (signIdealPlain (sk, msg))} := {
      toFun := fun ⟨ghi, h⟩ => ⟨splitH' D ghi, by unfold hOf'; simpa [(splitH' D).symm_apply_apply] using h⟩
      invFun := fun ⟨p, h⟩ => ⟨(splitH' D).symm p, h⟩
      left_inv := fun ⟨ghi, _⟩ => Subtype.ext ((splitH' D).symm_apply_apply ghi)
      right_inv := fun ⟨p, _⟩ => Subtype.ext ((splitH' D).apply_symm_apply p)
    }
  have hc : Fintype.card _ = Fintype.card _ := Fintype.card_congr eH
  have hden : Fintype.card (Dhi' D → BitVec 256) =
      Fintype.card (Dm' D → BitVec 256) * Fintype.card (Dw' D → BitVec 256) := by
    rw [Fintype.card_congr (splitH' D), Fintype.card_prod]
  rw [hc, hden, Nat.cast_mul]
  exact fiber_bound_cap32 sk D hFts hHt glo

open Classical in
/-- Counting form of the weighted cap bound: tables where the signers differ and the weight holds are at most
    `2^-145` of the tables where the weight holds, the weight being a function `Wlo` of the low part. -/
theorem card_bad_and_weight_le (sk : SecretKey) (D : Finset Query) (hFts : Budgets.Q_fts ⊆ D)
    (hHt : Budgets.Q_ht ⊆ D) (W : (D → BitVec 256) → Prop) (Wlo : (Dlo' D → BitVec 256) → Prop)
    (hW : ∀ glo ghi, W ((splitD' D).symm (glo, ghi)) ↔ Wlo glo)
    {i1 : Fintype {g : D → BitVec 256 //
        (∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg))) ∧ W g}}
    {i2 : Fintype {g : D → BitVec 256 // W g}} :
    (@Fintype.card {g : D → BitVec 256 //
        (∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg))) ∧ W g} i1 : ENNReal) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * (@Fintype.card {g : D → BitVec 256 // W g} i2 : ENNReal) := by
  rw [card_split, card_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun glo _ => ?_
  by_cases hw : Wlo glo
  · rw [card_subtype_true _ (fun ghi => (hW glo ghi).mpr hw)]
    have hfib := card_fiber_signIdeal_ne_plain sk D hFts hHt glo
    exact le_trans (Nat.cast_le.mpr (card_subtype_and_le _ _)) hfib
  · rw [card_subtype_and_false _ _ (fun ghi h => hw ((hW glo ghi).mp h)), Nat.cast_zero]
    exact bot_le

open Classical in
/-- **The weighted fibre bound.** -/
theorem prob_bad_and_weight_le (sk : SecretKey) (D : Finset Query) (hFts : Budgets.Q_fts ⊆ D)
    (hHt : Budgets.Q_ht ⊆ D) (W : (D → BitVec 256) → Prop) (Wlo : (Dlo' D → BitVec 256) → Prop)
    (hW : ∀ glo ghi, W ((splitD' D).symm (glo, ghi)) ↔ Wlo glo) :
    Pr[fun g : D → BitVec 256 =>
        (∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
          evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg))) ∧ W g | tableDraw D] ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * Pr[W | tableDraw D] := by
  have hunif : tableDraw D = ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) := by
    unfold tableDraw; rfl
  rw [hunif, probEvent_uniformSample, probEvent_uniformSample, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← mul_div_assoc]
  exact ENNReal.div_le_div_right (card_bad_and_weight_le sk D hFts hHt W Wlo hW) _

/-! ### 3. Per key, then averaged over the key -/

theorem perKey_ideal_le_plainW (adv : Adversary bgs4Sizes) (Q c : Nat) (sk : SecretKey) :
    Pr[fun b => b = true | (simulateQ shared (gameTrimmedWWithSk idealProgram Q adv c sk)).run' ∅] ≤
      Pr[fun b => b = true | (simulateQ shared (gameTrimmedWWithSk (progWith signPlain) Q adv c sk)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) *
          Pr[fun b => b = true | (simulateQ shared (liftM (fparM c (skSeedOf sk)) : OracleComp World Bool)).run' ∅] := by
  classical
  let D := footprint (gameTrimmedWWithSk idealProgram Q adv c sk) ∪
    footprint (gameTrimmedWWithSk (progWith signPlain) Q adv c sk) ∪ Budgets.Q_fts ∪ Budgets.Q_ht ∪
    footprint (liftM (fparM c (skSeedOf sk)) : OracleComp World Bool)
  have h1 : footprint (gameTrimmedWWithSk idealProgram Q adv c sk) ⊆ D := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
  have h2 : footprint (gameTrimmedWWithSk (progWith signPlain) Q adv c sk) ⊆ D := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have hFts : Budgets.Q_fts ⊆ D := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
  have hHt : Budgets.Q_ht ⊆ D := fun q hq => Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have h3 : footprint (liftM (fparM c (skSeedOf sk)) : OracleComp World Bool) ⊆ D := fun q hq =>
    Finset.mem_union_right _ hq
  have hWeq : ∀ g : D → BitVec 256, evalWithAnswerFn (extend D ∅ g) (fparM c (skSeedOf sk)) =
      evalWithAnswerFn (hLo' D (splitD' D g).1) (fparM c (skSeedOf sk)) := fun g =>
    Budgets.evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_fparM_tag c (skSeedOf sk))
      (fun q hq => extend_eq_hLo' D g q hq)
  have hstep := shared_event_add_le_weighted
    (gameTrimmedWWithSk idealProgram Q adv c sk) (gameTrimmedWWithSk (progWith signPlain) Q adv c sk) D h1 h2
    (fun g => ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (signIdeal (sk, msg)) ≠
      evalWithAnswerFn (extend D ∅ g) (signIdealPlain (sk, msg)))
    (fun g => evalWithAnswerFn (hLo' D (splitD' D g).1) (fparM c (skSeedOf sk)) = true)
    (fun g hnot => by
      have hs := gameTrimmedWithSk_eq_of_sign_agree idealProgram (progWith signPlain) (extend D ∅ g) Q adv sk
        (by unfold idealProgram progWith; rfl) (by unfold idealProgram progWith; rfl)
        (fun msg => by by_contra hne; exact hnot ⟨msg, hne⟩)
      rw [simulateQ_fixed_gameTrimmedWWithSk, simulateQ_fixed_gameTrimmedWWithSk, hs])
    (fun g hw => by
      have hf : evalWithAnswerFn (extend D ∅ g) (fparM c (skSeedOf sk)) = false := by
        rw [hWeq]; simpa using hw
      rw [simulateQ_fixed_gameTrimmedWWithSk, hf, probEvent_map]
      have e1 : ((fun b : Bool => b = true) ∘ fun win : Bool => win && false) = fun _ => False := by
        funext b; simp
      rw [e1]; simp)
  refine hstep.trans (add_le_add le_rfl ?_)
  refine (prob_bad_and_weight_le sk D hFts hHt
    (fun g => evalWithAnswerFn (hLo' D (splitD' D g).1) (fparM c (skSeedOf sk)) = true)
    (fun glo => evalWithAnswerFn (hLo' D glo) (fparM c (skSeedOf sk)) = true)
    (fun glo ghi => by simp only [Equiv.apply_symm_apply])).trans (le_of_eq ?_)
  rw [← prob_weight_eq_shared D c (skSeedOf sk) h3]
  simp only [hWeq]

/-- **Deliverable 1 (the signer cap with the weight).** The capped signer of `idealProgram` against the plain signer:
    the parent's additive `2^-145` comes out multiplied by the weight's probability. -/
theorem trimmedW_ideal_le_plain (adv : Adversary bgs4Sizes) (Q c : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
      Pr[= true | (simulateQ shared (gameTrimmedW (progWith signPlain) Q adv c)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅] := by
  rw [gameTrimmedW_eq_bind, gameTrimmedW_eq_bind, fparGame_eq_bind, shared_keyed_split, shared_keyed_split,
    shared_keyed_split]
  refine (ENNReal.tsum_le_tsum fun sk => mul_le_mul' le_rfl (perKey_ideal_le_plainW adv Q c sk)).trans
    (le_of_eq ?_)
  simp_rw [mul_add]
  rw [ENNReal.tsum_add]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun sk => ?_
  ring

end ShrincsGolfCandidate.Tail7.Security
