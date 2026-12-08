-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecProjO2Couple

/-!
# `M167_2832` Non-`H_msg` Potential Supermartingale & Main Bound (`SecProjO2Main.lean`)

Zero dependency on `Bgs4.Scheme`. Proves **`detached_finalBadOSafe_le`**:
`Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] ≤ cMax * E[otherCountO | detachedWinSt Q adv]`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (cMax)
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] plantedSig canonicalParsedSig encodeCompactSig mkParsedSig fullOverlay
attribute [local irreducible] decodeHWots0 decodeHWotsTarget decodeHWotsCarry

/-! ### 1. Potential `pot` and expectation helpers -/

variable {top : TopRecord}

noncomputable def pot {top : TopRecord} (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) : ℝ≥0∞ :=
  (ls.checks.map fun ch =>
    Pr[fun p : SecretKey × CircuitVals => queryBadOSafe top wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 p.2 |
      sampleRem D ls.sd ls.sw ls.v]).sum

theorem expectedValue_bind_eq {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (f : β → ℝ≥0∞) :
    expectedValue (m >>= k) f = expectedValue m (fun a => expectedValue (k a) f) := by
  unfold expectedValue
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => by ring

theorem expectedValue_of_evalSPMF_eq {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂])
    (f : α → ℝ≥0∞) : expectedValue m₁ f = expectedValue m₂ f := by
  unfold expectedValue
  refine tsum_congr fun x => ?_
  have ho : Pr[= x | m₁] = Pr[= x | m₂] := by
    rw [← probOutput_evalSPMF, h, probOutput_evalSPMF]
  rw [ho]

theorem expectedValue_pure_eq {α : Type} (a : α) (f : α → ℝ≥0∞) :
    expectedValue (pure a : ProbComp α) f = f a := by
  unfold expectedValue
  rw [tsum_eq_single a (fun b hb => by simp [hb])]
  simp

theorem expectedValue_const_eq {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (c : ℝ≥0∞) :
    expectedValue m (fun _ => c) = c := by
  unfold expectedValue
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

theorem expectedValue_const_mul' {α : Type} (m : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expectedValue m (fun x => c * f x) = c * expectedValue m f := by
  unfold expectedValue; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => by ring

theorem expectedValue_mono_support {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support m, f x ≤ g x) : expectedValue m f ≤ expectedValue m g := by
  unfold expectedValue
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support m
  · exact mul_le_mul' le_rfl (h x hx)
  · have h0 : Pr[= x | m] = 0 := (probOutput_eq_zero_iff m x).mpr hx
    rw [h0, zero_mul, zero_mul]

theorem expectedValue_list_sum {α β : Type} (m : ProbComp α) (L : List β) (f : β → α → ℝ≥0∞) :
    expectedValue m (fun a => (L.map (fun b => f b a)).sum) =
      (L.map (fun b => expectedValue m (fun a => f b a))).sum := by
  induction L with
  | nil => simp [expectedValue]
  | cons b rest ih => simp only [List.map_cons, List.sum_cons]; rw [expectedValue_add, ih]

theorem lazyRunHash_pure {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (a : α) (ls : LazySt) : lazyRunHash (top := top) baseH wotsRaw (pure a) ls = pure (a, ls) := rfl

theorem lazyInteract_pure {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (a : α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract (top := top) D baseH prfMsg wotsRaw (pure a) rem srem ls = pure (some (a, rem), ls) := rfl

theorem lazyInteract_coin {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (coin : unifSpec.Domain) (k : (World + SigningSpec M167Sizes).Range (.inl (.inl coin)) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract (top := top) D baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inl (.inl coin)))) >>= k) rem srem ls =
      (query (spec := unifSpec) coin : ProbComp _) >>= fun x => lazyInteract (top := top) D baseH prfMsg wotsRaw (k x) rem srem ls :=
  rfl

theorem probFailure_lazyQuery (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (q : Query) : Pr[⊥ | lazyQuery (top := top) baseH wotsRaw ls q] = 0 := by
  classical
  unfold lazyQuery
  repeat' split
  all_goals simp

theorem probFailure_lazySignStep (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (msg : Message) : Pr[⊥ | lazySignStep (top := top) D baseH prfMsg wotsRaw ls msg] = 0 := by
  unfold lazySignStep; dsimp only; repeat' split; all_goals simp

theorem probFailure_lazyRunHash {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp HashSpec α) : ∀ ls, Pr[⊥ | lazyRunHash (top := top) baseH wotsRaw p ls] = 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro ls; rw [lazyRunHash_pure]; simp
  | query_bind q k ih => intro ls; rw [lazyRunHash_query_bind]; simp [ih]

theorem probFailure_lazyInteract {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, Pr[⊥ | lazyInteract (top := top) D baseH prfMsg wotsRaw p rem srem ls] = 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem ls; rw [lazyInteract_pure]; simp
  | query_bind q k ih =>
    intro rem srem ls
    rcases q with (coin | hq) | msg
    · rw [lazyInteract_coin]; simp [ih]
    · rw [lazyInteract_hq]; split_ifs <;> simp [probFailure_lazyQuery, ih]
    · rw [lazyInteract_msg]; split_ifs <;> simp [probFailure_lazySignStep, ih]

theorem lazyRunHash_mono_inv {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls → ∀ x ∈ support (lazyRunHash (top := top) baseH wotsRaw p ls),
      LazyInv wotsRaw x.2 ∧ ls.checks.length ≤ x.2.checks.length := by
  induction p using OracleComp.inductionOn with
  | pure a => intro ls hi x hx; rw [lazyRunHash_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
  | query_bind q k ih =>
    intro ls hi x hx
    rw [lazyRunHash_query_bind, mem_support_bind_iff] at hx
    rcases hx with ⟨v, hv, hxv⟩
    have hq := lazyQuery_preserves_inv (top := top) hi q hv
    have h2 := ih v.1 v.2 hq.1 x hxv
    exact ⟨h2.1, hq.2.trans h2.2⟩

theorem lazyInteract_mono_inv {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls → ∀ x ∈ support (lazyInteract (top := top) D baseH prfMsg wotsRaw p rem srem ls),
      LazyInv wotsRaw x.2 ∧ ls.checks.length ≤ x.2.checks.length := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem ls hi x hx; rw [lazyInteract_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
  | query_bind q k ih =>
    intro rem srem ls hi x hx
    rcases q with (coin | hq) | msg
    · rw [lazyInteract_coin, mem_support_bind_iff] at hx; rcases hx with ⟨v, _, hxv⟩; exact ih v rem srem ls hi x hxv
    · rw [lazyInteract_hq] at hx
      split_ifs at hx
      · rw [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
      · rw [mem_support_bind_iff] at hx; rcases hx with ⟨v, hv, hxv⟩
        have hq' := lazyQuery_preserves_inv (top := top) hi hq hv
        have h2 := ih v.1 (rem - 1) srem v.2 hq'.1 x hxv
        exact ⟨h2.1, hq'.2.trans h2.2⟩
    · rw [lazyInteract_msg] at hx
      split_ifs at hx
      · rw [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hi, le_rfl⟩
      · rw [mem_support_bind_iff] at hx; rcases hx with ⟨v, hv, hxv⟩
        have hs' := lazySignStep_preserves_inv (top := top) hi msg hv
        have h2 := ih v.1 (rem - 1) (srem - 1) v.2 hs'.1 x hxv
        exact ⟨h2.1, (le_of_eq hs'.2.symm).trans h2.2⟩

/-! ### 2. Supermartingale induction on `pot` and `detached_finalBadOSafe_le` -/

theorem probEvent_any_checks_le_pot (D : Finset Query) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) :
    Pr[fun p : SecretKey × CircuitVals =>
        ∃ ch ∈ ls.checks, queryBadOSafe top wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 p.2 |
      sampleRem D ls.sd ls.sw ls.v] ≤ pot (top := top) D wotsRaw ls := by
  unfold pot
  induction ls.checks with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.map_cons, List.sum_cons]
    refine le_trans ?_ ((probEvent_or_le _ _ _).trans (add_le_add le_rfl ih))
    refine probEvent_mono fun p _ h => ?_
    rcases h with ⟨ch', hmem, hq⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Or.inl hq
    · exact Or.inr ⟨ch', hrest, hq⟩

theorem expectedValue_pot_revealStep (D : Finset Query)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt)
    {sd' : List GoodDigest} {sw' : WotsLeaf → Option (Nat × WotsDigits)}
    (hmono : ∀ u, Disclosed ls.sd ls.sw u → Disclosed sd' sw' u)
    (upd : CircuitVals → LazySt)
    (hupd : ∀ v1, (upd v1).sd = sd' ∧ (upd v1).sw = sw' ∧ (upd v1).v = v1 ∧ (upd v1).checks = ls.checks) :
    expectedValue (revealStep D ls.sd ls.sw sd' sw' ls.v) (fun v1 => pot (top := top) D wotsRaw (upd v1)) =
      pot (top := top) D wotsRaw ls := by
  have h1 : ∀ v1, pot (top := top) D wotsRaw (upd v1) =
      (ls.checks.map fun ch =>
        Pr[fun p : SecretKey × CircuitVals => queryBadOSafe top wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p.1 p.2 |
          sampleRem D sd' sw' v1]).sum := by
    intro v1; unfold pot; obtain ⟨h1, h2, h3, h4⟩ := hupd v1; rw [h1, h2, h3, h4]
  simp_rw [h1]
  rw [expectedValue_list_sum]
  unfold pot; congr 1
  refine List.map_congr_left fun ch _ => ?_
  have hlaw := reveal_sampleRem_law D hmono ls.v
  rw [← probEvent_of_evalSPMF_eq hlaw, probEvent_bind_eq_tsum]; rfl

theorem lazySignStep_pot_eq (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    expectedValue (lazySignStep (top := top) D baseH prfMsg wotsRaw ls msg) (fun r => pot (top := top) D wotsRaw r.2) =
      pot (top := top) D wotsRaw ls := by
  unfold lazySignStep; dsimp only
  cases evalWithAnswerFn baseH (signSearch (m := M_FTS) ⟨0, ls.v, prfMsg, wotsRaw, top⟩ msg) with
  | none => rw [expectedValue_pure_eq]; rfl
  | some jgd =>
    rcases jgd with ⟨j, gd⟩; dsimp only
    let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
    cases h0 : wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) with
    | none => rw [expectedValue_pure_eq]; rfl
    | some p0 =>
      cases h1 : wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) with
      | none => rw [expectedValue_pure_eq]; rfl
      | some p1 =>
        cases h2 : wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) with
        | none => rw [expectedValue_pure_eq]; rfl
        | some p2 =>
          cases h3 : wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
          | none => rw [expectedValue_pure_eq]; rfl
          | some p3 =>
            rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
            have hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) =
                some ((![c0, c1, c2, c3] l), (![cw0, cw1, cw2, cw3] l)) := by
              intro l; fin_cases l; exact h0; exact h1; exact h2; exact h3
            have hagree : ∀ l : Fin D_LAYERS, ∀ p, ls.sw (wotsLeafOfPos l pos) = some p →
                p = (![c0, c1, c2, c3] l, ![cw0, cw1, cw2, cw3] l) := fun l p hp =>
              Option.some.inj ((hinv.hsw _ p hp).symm.trans (hwt l))
            have hmono : ∀ u, Disclosed ls.sd ls.sw u →
                Disclosed (gd :: ls.sd) (updateSw4 ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]) u :=
              disclosed_mono (fun _ h => List.mem_cons_of_mem gd h) (fun _ _ h => updateSw4_mono_some hagree h)
            rw [expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
            exact expectedValue_pot_revealStep (top := top) D wotsRaw ls hmono _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩)

theorem lazyQuery_pot_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) {ls : LazySt} (hinv : LazyInv wotsRaw ls)
    (q : Query) :
    expectedValue (lazyQuery (top := top) baseH wotsRaw ls q) (fun r => pot (top := top) D wotsRaw r.2) ≤
      pot (top := top) D wotsRaw ls +
        cMax * expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
          (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  classical
  unfold lazyQuery
  cases lazyAllowed (top := top) wotsRaw ls q with
  | some ans => rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | none =>
    cases hMsgFrame q with
    | some rm => split_ifs <;> (rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp [pot])
    | none =>
      cases ls.cache q with
      | some y => rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      | none =>
        rw [expectedValue_bind_eq, expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
        have hlen : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            (fun _ => (((ls.checks.length + 1) - ls.checks.length : Nat) : ℝ≥0∞)) = 1 := by
          simp only [Nat.add_sub_cancel_left, Nat.cast_one]
          exact expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)) 1
        simp only [List.length_cons]
        rw [hlen, mul_one]
        have hpot : ∀ y : BitVec 256,
            pot (top := top) D wotsRaw { ls with
              seenCase2 := q :: ls.seenCase2
              cache := ls.cache.cacheQuery q y
              checks := (ls.sd, ls.sw, q, y) :: ls.checks } =
            Pr[fun p : SecretKey × CircuitVals => queryBadOSafe top wotsRaw ls.sd ls.sw q y p.1 p.2 |
              sampleRem D ls.sd ls.sw ls.v] + pot (top := top) D wotsRaw ls := fun y => by
          unfold pot; simp [List.map_cons, List.sum_cons]
        simp_rw [hpot]
        rw [expectedValue_add, expectedValue_const_eq _ (probFailure_uniformSample (BitVec 256)), add_comm]
        refine add_le_add le_rfl ?_
        have hq := queryBadOSafe_prob_le top D hSite hSeed ls.sd ls.sw hinv.hcons ls.v wotsRaw q
        refine le_trans ?_ hq
        rw [probEvent_bind_eq_tsum]; unfold expectedValue
        refine ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
        beta_reduce
        rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite (sampleRem D ls.sd ls.sw ls.v)]
        refine le_of_eq (tsum_congr fun p => ?_)
        by_cases hp : queryBadOSafe top wotsRaw ls.sd ls.sw q y p.1 p.2 <;> simp [hp, probEvent_pure]

theorem lazyRunHash_pot_le {α : Type} {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      expectedValue (lazyRunHash (top := top) baseH wotsRaw prog ls) (fun r => pot (top := top) D wotsRaw r.2) ≤
        pot (top := top) D wotsRaw ls +
          cMax * expectedValue (lazyRunHash (top := top) baseH wotsRaw prog ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  induction prog using OracleComp.inductionOn with
  | pure a => intro ls _; simp [lazyRunHash, expectedValue_pure_eq]
  | query_bind q k ih =>
    intro ls hinv
    rw [lazyRunHash_query_bind, expectedValue_bind_eq, expectedValue_bind_eq]
    have hstep : expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
        (fun u => expectedValue (lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2) (fun r => pot (top := top) D wotsRaw r.2)) ≤
      expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
        (fun u => pot (top := top) D wotsRaw u.2 +
          cMax * expectedValue (lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2)
            (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
      expectedValue_mono_support _ fun u hu => ih u.1 u.2 (lazyQuery_preserves_inv (top := top) hinv q hu).1
    refine hstep.trans ?_
    rw [expectedValue_add, expectedValue_const_mul']
    calc expectedValue (lazyQuery (top := top) baseH wotsRaw ls q) (fun u => pot (top := top) D wotsRaw u.2) +
          cMax * expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))
        ≤ (pot (top := top) D wotsRaw ls + cMax * expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
            (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) +
          cMax * expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
          add_le_add (lazyQuery_pot_le (top := top) hSite hSeed baseH wotsRaw hinv q) le_rfl
      _ = pot (top := top) D wotsRaw ls + cMax *
          (expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
            (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) +
           expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))) := by ring
      _ ≤ pot (top := top) D wotsRaw ls + cMax *
          expectedValue (lazyQuery (top := top) baseH wotsRaw ls q)
            (fun u => expectedValue (lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2)
              (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) := by
          rw [← expectedValue_add]
          refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
          have hle1 : ls.checks.length ≤ u.2.checks.length := (lazyQuery_preserves_inv (top := top) hinv q hu).2
          have hpf : Pr[⊥ | lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2] = 0 := probFailure_lazyRunHash (top := top) _ _ _ _
          rw [← expectedValue_const_eq (lazyRunHash (top := top) baseH wotsRaw (k u.1) u.2) hpf
              ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞), ← expectedValue_add]
          refine expectedValue_mono_support _ fun r hr => ?_
          have hle2 : u.2.checks.length ≤ r.2.checks.length :=
            (lazyRunHash_mono_inv (top := top) baseH wotsRaw _ _ (lazyQuery_preserves_inv (top := top) hinv q hu).1 r hr).2
          rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)

theorem lazyInteract_pot_le {α : Type} {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (prog : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      expectedValue (lazyInteract (top := top) D baseH prfMsg wotsRaw prog rem srem ls) (fun r => pot (top := top) D wotsRaw r.2) ≤
        pot (top := top) D wotsRaw ls +
          cMax * expectedValue (lazyInteract (top := top) D baseH prfMsg wotsRaw prog rem srem ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) := by
  have hpfI : ∀ {β : Type} (p : OracleComp (World + SigningSpec M167Sizes) β) rem srem st,
      Pr[⊥ | lazyInteract (top := top) D baseH prfMsg wotsRaw p rem srem st] = 0 :=
    fun p => probFailure_lazyInteract (top := top) D baseH prfMsg wotsRaw p
  have hmonoI : ∀ {β : Type} (p : OracleComp (World + SigningSpec M167Sizes) β) rem srem st,
      LazyInv wotsRaw st → ∀ x ∈ support (lazyInteract (top := top) D baseH prfMsg wotsRaw p rem srem st),
        st.checks.length ≤ x.2.checks.length :=
    fun p rem srem st hst x hx => (lazyInteract_mono_inv (top := top) D baseH prfMsg wotsRaw p rem srem st hst x hx).2
  induction prog using OracleComp.inductionOn with
  | pure a => intro rem srem ls _; rw [lazyInteract_pure, expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | query_bind q k ih =>
    intro rem srem ls hinv
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        rw [lazyInteract_coin, expectedValue_bind_eq, expectedValue_bind_eq]
        refine (expectedValue_mono_support _ fun x _ => ih x rem srem ls hinv).trans ?_
        rw [expectedValue_add, expectedValue_const_eq _ (by simp), expectedValue_const_mul']
        exact le_rfl
      | inr hq =>
        by_cases h0 : rem = 0
        · rw [lazyInteract_hq, if_pos h0, expectedValue_pure_eq, expectedValue_pure_eq]; simp
        · rw [lazyInteract_hq, if_neg h0, expectedValue_bind_eq, expectedValue_bind_eq]
          refine (expectedValue_mono_support _ fun u hu => ih u.1 (rem - 1) srem u.2 (lazyQuery_preserves_inv (top := top) hinv hq hu).1).trans ?_
          rw [expectedValue_add, expectedValue_const_mul']
          calc _ ≤ (pot (top := top) D wotsRaw ls + cMax * expectedValue (lazyQuery (top := top) baseH wotsRaw ls hq)
                  (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞))) +
                cMax * expectedValue (lazyQuery (top := top) baseH wotsRaw ls hq)
                  (fun u => expectedValue (lazyInteract (top := top) D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
                    (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞))) :=
                add_le_add (lazyQuery_pot_le (top := top) hSite hSeed baseH wotsRaw hinv hq) le_rfl
            _ = pot (top := top) D wotsRaw ls + cMax *
                (expectedValue (lazyQuery (top := top) baseH wotsRaw ls hq) (fun u => ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞)) +
                 expectedValue (lazyQuery (top := top) baseH wotsRaw ls hq) (fun u => expectedValue (lazyInteract (top := top) D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
                    (fun r => ((r.2.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)))) := by ring
            _ ≤ _ := by
                rw [← expectedValue_add]
                refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
                have hle1 := (lazyQuery_preserves_inv (top := top) hinv hq hu).2
                rw [← expectedValue_const_eq (lazyInteract (top := top) D baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
                    (hpfI _ _ _ _) ((u.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞), ← expectedValue_add]
                refine expectedValue_mono_support _ fun r hr => ?_
                have hle2 := hmonoI _ _ _ _ (lazyQuery_preserves_inv (top := top) hinv hq hu).1 r hr
                rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)
    | inr msg =>
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [lazyInteract_msg, if_pos h0, expectedValue_pure_eq, expectedValue_pure_eq]; simp
      · rw [lazyInteract_msg, if_neg h0, expectedValue_bind_eq, expectedValue_bind_eq]
        refine (expectedValue_mono_support _ fun u hu => ih u.1 (rem - 1) (srem - 1) u.2 (lazySignStep_preserves_inv (top := top) hinv msg hu).1).trans ?_
        rw [expectedValue_add, expectedValue_const_mul', lazySignStep_pot_eq (top := top) D baseH prfMsg wotsRaw hinv msg]
        refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
        have hlenEq := (lazySignStep_preserves_inv (top := top) hinv msg hu).2
        simp_rw [hlenEq]; exact le_rfl

theorem lazyFinal_pot_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    expectedValue (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0) (fun ls => pot (top := top) D wotsRaw ls) ≤
      cMax * expectedValue (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0) (fun ls => (ls.checks.length : ℝ≥0∞)) := by
  have hpfR : ∀ {β : Type} (p : OracleComp HashSpec β) (st : LazySt),
      Pr[⊥ | lazyRunHash (top := top) baseH wotsRaw p st] = 0 := fun p st => probFailure_lazyRunHash (top := top) baseH wotsRaw p st
  have hmonoR : ∀ {β : Type} (p : OracleComp HashSpec β) st, LazyInv wotsRaw st →
      ∀ x ∈ support (lazyRunHash (top := top) baseH wotsRaw p st), st.checks.length ≤ x.2.checks.length :=
    fun p st hst x hx => (lazyRunHash_mono_inv (top := top) baseH wotsRaw p st hst x hx).2
  have hpresI : ∀ {β : Type} (prog : OracleComp (World + SigningSpec M167Sizes) β) rem srem ls,
      LazyInv wotsRaw ls → ∀ r ∈ support (lazyInteract (top := top) D baseH prfMsg wotsRaw prog rem srem ls),
      LazyInv wotsRaw r.2 :=
    fun prog rem srem ls hi r hr => (lazyInteract_mono_inv (top := top) D baseH prfMsg wotsRaw prog rem srem ls hi r hr).1
  unfold lazyFinal
  set pk := pkRootOf (v0.av topRootSite)
  rw [expectedValue_bind_eq, expectedValue_bind_eq]
  have htail : ∀ u ∈ support (lazyInteract (top := top) D baseH prfMsg wotsRaw (adv pk) Q (min Q LIFETIME) (initLazySt v0)),
      expectedValue (match u.1 with
        | some (some forgery, remAfter) =>
            if u.2.log.Contains forgery.message forgery.signature then pure u.2
            else lazyRunHash (top := top) baseH wotsRaw (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) u.2 >>= fun p => pure p.2
        | _ => pure u.2) (fun ls => pot (top := top) D wotsRaw ls) ≤
      pot (top := top) D wotsRaw u.2 +
      cMax * expectedValue (match u.1 with
        | some (some forgery, remAfter) =>
            if u.2.log.Contains forgery.message forgery.signature then pure u.2
            else lazyRunHash (top := top) baseH wotsRaw (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) u.2 >>= fun p => pure p.2
        | _ => pure u.2) (fun ls => ((ls.checks.length - u.2.checks.length : Nat) : ℝ≥0∞)) := by
    intro u hu
    have hinv1 := hpresI _ _ _ _ (lazyInv_init wotsRaw v0) u hu
    rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
    · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · dsimp only
      split_ifs
      · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      · rw [expectedValue_bind_eq, expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
        exact lazyRunHash_pot_le (top := top) hSite hSeed baseH wotsRaw _ ls1 hinv1
  refine (expectedValue_mono_support _ htail).trans ?_
  rw [expectedValue_add, expectedValue_const_mul']
  have hint := lazyInteract_pot_le (top := top) hSite hSeed baseH prfMsg wotsRaw (adv pk) Q (min Q LIFETIME)
    (initLazySt v0) (lazyInv_init wotsRaw v0)
  have hinit0 : pot (top := top) D wotsRaw (initLazySt v0) = 0 := by simp [pot, initLazySt]
  have hinitLen : (initLazySt v0).checks.length = 0 := rfl
  simp only [hinit0, zero_add, hinitLen, Nat.sub_zero] at hint
  refine le_trans (add_le_add hint le_rfl) ?_
  rw [← mul_add, ← expectedValue_add]
  refine mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_)
  have hinv1 := hpresI _ _ _ _ (lazyInv_init wotsRaw v0) u hu
  rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
  · dsimp only; rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  · dsimp only; rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  · dsimp only
    split_ifs
    · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · rw [expectedValue_bind_eq, expectedValue_bind_eq]; simp_rw [expectedValue_pure_eq]
      rw [← expectedValue_const_eq (lazyRunHash (top := top) baseH wotsRaw _ ls1) (hpfR _ _) (ls1.checks.length : ℝ≥0∞),
        ← expectedValue_add]
      refine expectedValue_mono_support _ fun r hr => ?_
      have hle := hmonoR _ ls1 hinv1 r hr
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)

theorem probEvent_bind_le_const_mul_ev {α β : Type} (m : ProbComp α) (k : α → ProbComp β)
    (P : β → Prop) (f : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a ∈ support m, Pr[P | k a] ≤ c * expectedValue (k a) f) :
    Pr[P | m >>= k] ≤ c * expectedValue (m >>= k) f := by
  rw [probEvent_bind_eq_tsum, expectedValue_bind_eq, ← expectedValue_const_mul']
  exact expectedValue_mono_support m h

theorem inner_finalBadOSafe_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    Pr[fun st => finalBadOSafe st = true | sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, p.2, prfMsg, wotsRaw, top⟩ Q adv)).run' ∅] ≤
      cMax * expectedValue (sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, p.2, prfMsg, wotsRaw, top⟩ Q adv)).run' ∅)
        (fun st => (otherCountO st : ℝ≥0∞)) := by
  cases win : top.outcome with
  | exhausted =>
    have hz : Pr[fun st => finalBadOSafe st = true | sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1,p.2,prfMsg,wotsRaw,top⟩ Q adv)).run' ∅] = 0 := by
      rw [probEvent_eq_zero_iff]
      intro st hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨p, _, same⟩ := hs
      simp only [detachedFinalPure, win, simulateQ_pure, StateT.run'_eq, StateT.run_pure,
        map_pure, support_pure, Set.mem_singleton_iff] at same
      subst st
      intro bad
      change false = true at bad
      cases bad
    rw [hz]; exact bot_le
  | found a =>
    have hc := lazyFinal_couple (top := top) D baseH prfMsg wotsRaw Q adv v0 win
    rw [probEvent_of_evalSPMF_eq hc, expectedValue_of_evalSPMF_eq hc]
    have hInvFinal : ∀ ls ∈ support (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0), LazyInv wotsRaw ls := by
      intro ls hls
      unfold lazyFinal at hls
      rcases (mem_support_bind_iff _ _ _).mp hls with ⟨u, hu, hlu⟩
      have hinv1 := (lazyInteract_mono_inv (top := top) D baseH prfMsg wotsRaw _ _ _ _ (lazyInv_init wotsRaw v0) u hu).1
      rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
      · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
      · dsimp only at hlu
        split_ifs at hlu
        · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
        · rcases (mem_support_bind_iff _ _ _).mp hlu with ⟨u2, hu2, hlu2⟩
          simp only [support_pure, Set.mem_singleton_iff] at hlu2; subst hlu2
          exact (lazyRunHash_mono_inv (top := top) baseH wotsRaw _ ls1 hinv1 u2 hu2).1
    have hLle : Pr[fun st => finalBadOSafe st = true |
        lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
          sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet (top := top) ls p.1 p.2)] ≤
        expectedValue (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0) (fun ls => pot (top := top) D wotsRaw ls) := by
      rw [probEvent_bind_eq_tsum]
      refine expectedValue_mono_support (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0) fun ls hls => ?_
      have hinv := hInvFinal ls hls
      have h1 : Pr[fun st => finalBadOSafe st = true |
          sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet (top := top) ls p.1 p.2)] =
          Pr[fun p => finalBadOSafe (reconstructDet (top := top) ls p.1 p.2) = true | sampleRem D ls.sd ls.sw ls.v] :=
        (probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => reconstructDet (top := top) ls p.1 p.2) rfl _).symm
      rw [h1]
      exact (probEvent_mono fun p _ hp => finalBadOSafe_reconstructDet_imp (top := top) hinv p.1 p.2 hp).trans
        (probEvent_any_checks_le_pot (top := top) D wotsRaw ls)
    have hReq : expectedValue (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
          sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet (top := top) ls p.1 p.2))
          (fun st => (otherCountO st : ℝ≥0∞)) =
        expectedValue (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0)
          (fun ls => (ls.checks.length : ℝ≥0∞)) := by
      rw [expectedValue_bind_eq]
      have hpt : ∀ ls ∈ support (lazyFinal (top := top) D baseH prfMsg wotsRaw Q adv v0),
          expectedValue (sampleRem D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet (top := top) ls p.1 p.2))
            (fun st => (otherCountO st : ℝ≥0∞)) = (ls.checks.length : ℝ≥0∞) := by
        intro ls hls
        have hinv := hInvFinal ls hls
        rw [expectedValue_bind_eq]
        simp_rw [expectedValue_pure_eq, otherCountO_reconstructDet (top := top) hinv]
        exact expectedValue_const_eq _ (probFailure_sampleRem _ _ _ _) _
      exact le_antisymm (expectedValue_mono_support _ fun ls h => (hpt ls h).le)
        (expectedValue_mono_support _ fun ls h => (hpt ls h).ge)
    rw [hReq]
    exact hLle.trans (lazyFinal_pot_le (top := top) hSite hSeed baseH prfMsg wotsRaw Q adv v0)

/-- **Main Non-`H_msg` Bound for `M167_2832`:**
    `Pr[finalBadOSafe = true | detachedWinSt Q adv] ≤ cMax * E[otherCountO | detachedWinSt Q adv]`. -/
theorem detached_finalBadOSafe_le (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] ≤
      cMax * expectedValue (detachedWinSt Q adv) (fun st => (otherCountO st : ℝ≥0∞)) := by
  have hSite : ∀ s : Site, s ∈ domSite (allDomain Q adv) :=
    fun s => (mem_listSite _ s).mp (mem_listSite_allDomain Q adv s)
  have hSeed : ∀ s : Seed, s ∈ domSeed (allDomain Q adv) :=
    fun s => (mem_listSeed _ s).mp (mem_listSeed_allDomain Q adv s)
  have hfac := detachedWinSt_eq_factor Q adv
  rw [probEvent_of_evalSPMF_eq hfac, expectedValue_of_evalSPMF_eq hfac]
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun prfMsg _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun wotsRaw _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun gH _ => ?_
  refine probEvent_bind_le_const_mul_ev _ _ _ _ _ fun u _ => ?_
  exact inner_finalBadOSafe_le (top := u.2) hSite hSeed _ prfMsg wotsRaw Q adv u.1

end ShrincsGolfCandidate.M167_2832.SecProjO2
