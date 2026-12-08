import ShrincsGolfCandidate.Tail7.Security.Tail

/-!
# Tail7 security, package `WPot`: the weighted potential and the weighted `inner_finalBadO_le`

`tail7/SECURITY-ROUTE.md`, section 4. The parent's `inner_finalBadO_le` (`BlindProjO2Main.lean` 526) with the
tail's success indicator inside both expectations, for the same adversary, with the constant `c2899` and no
additive term (`inner_finalBadO_weighted_le`).

The proof re-runs the parent's potential induction with the weight `Omega c v0 ls.cache`:

* `lazyFinal_couple_cache`: the parent's `lazyFinal_couple` keeping the final cache;
* the weight is a martingale of the lazy game (`lazyRunHash_omega`, `lazyInteract_omega`, from T1);
* one fresh query adds at most `c2899 · Omega` to `pot · Omega` (`lazyQuery_wpot_le`, from T1, T2, T3 and the
  parent's `queryBadO_prob_le`); a signature leaves `pot · Omega` unchanged in expectation;
* `wstep_bind` composes the steps; `lazyFinal_wpot_le` is the weighted `lazyFinal_pot_le`.

The values the tail reads are those of `v0`. Every one of them is at a top-tree site of height field at least
`4`, disclosed for every history under the patched `Disclosed2899`; `VInv` records that the lazy state's values
agree with `v0` there.
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2
open ShrincsGolfCandidate.Tail7
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] plantedSig canonicalParsedSig encodeSig mkParsedSig fullOverlay
attribute [local irreducible] decodeHWots0 decodeHWotsTarget decodeHWotsCarry
attribute [local irreducible] Omega

/-! ### 1. Sites disclosed for every history, and the value invariant -/

/-- A site every history discloses (with the patched threshold: top-tree height field at least `4`). -/
def AlwaysDisc (s : Site) : Prop := ∀ sd sw, Disclosed2899 sd sw (.inr s)

theorem ad_sKl : AlwaysDisc sKl := fun _ _ => Or.inl ⟨rfl, by decide⟩
theorem ad_sKr : AlwaysDisc sKr := fun _ _ => Or.inl ⟨rfl, by decide⟩
theorem ad_sS6 : AlwaysDisc sS6 := fun _ _ => Or.inl ⟨rfl, by decide⟩
theorem ad_sHd : AlwaysDisc sHd := fun _ _ => Or.inl ⟨rfl, by decide⟩
theorem ad_sS7 : AlwaysDisc sS7 := fun _ _ => Or.inl ⟨rfl, by decide⟩
theorem ad_sP : AlwaysDisc sP := fun _ _ => Or.inl ⟨rfl, by decide⟩
theorem ad_sXR : AlwaysDisc sXR := fun _ _ => Or.inl ⟨rfl, by decide⟩

/-- The lazy state's circuit values agree with `v0` on every always-disclosed site. -/
def VInv (v0 : CircuitVals) (ls : LazySt) : Prop := ∀ s, AlwaysDisc s → ls.v.av s = v0.av s

theorem vInv_init (v0 : CircuitVals) : VInv v0 (initLazySt v0) := fun _ _ => rfl

theorem labelNode_eq_of_vInv {v0 : CircuitVals} {ls : LazySt} (hv : VInv v0 ls) {s : Site}
    (hs : AlwaysDisc s) : labelNode ls.v (.inr s) = labelNode v0 (.inr s) := by
  simp only [labelNode_inr, CircuitVals.raw, hv s hs]

theorem revealStep_agree {D : Finset Query} {sd sd' : List GoodDigest}
    {sw sw' : WotsLeaf → Option (Nat × WotsDigits)} {v r : CircuitVals}
    (hr : r ∈ support (revealStep D sd sw sd' sw' v)) {s : Site} (hs : Disclosed2899 sd sw (.inr s)) :
    r.av s = v.av s := by
  classical
  unfold revealStep at hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  rcases hr with ⟨sv, _, av, hav, rfl⟩
  exact sampleFnOnto_apply_not_mem _ _ _ (by simp [List.mem_filter, hs]) hav

theorem lazyQuery_v {baseH : Hash} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    {q : Query} {r : BitVec 256 × LazySt} (hr : r ∈ support (lazyQuery baseH wotsRaw ls q)) :
    r.2.v = ls.v := by
  classical
  unfold lazyQuery at hr
  cases ha : lazyAllowed wotsRaw ls q with
  | some ans => rw [ha, support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | none =>
    rw [ha] at hr
    cases hh : hMsgFrame q with
    | some rm =>
      rw [hh] at hr
      split_ifs at hr <;> (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl)
    | none =>
      rw [hh] at hr
      cases hc : ls.cache q with
      | some y => rw [hc, support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
      | none =>
        rw [hc, mem_support_bind_iff] at hr
        rcases hr with ⟨y, _, hy⟩
        rw [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl

theorem vInv_lazyQuery {v0 : CircuitVals} {baseH : Hash} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} {q : Query} (hv : VInv v0 ls) {r : BitVec 256 × LazySt}
    (hr : r ∈ support (lazyQuery baseH wotsRaw ls q)) : VInv v0 r.2 := fun s hs => by
  rw [lazyQuery_v hr]; exact hv s hs

/-- A signing step never touches the cache, and keeps the values at always-disclosed sites. -/
theorem lazySignStep_cache_vInv {D : Finset Query} {sgn : SignProg} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    (msg : Message) {r : Option (Bytes S_BYTES) × LazySt}
    (hr : r ∈ support (lazySignStep D sgn baseH prfMsg wotsRaw ls msg)) (v0 : CircuitVals) :
    r.2.cache = ls.cache ∧ (VInv v0 ls → VInv v0 r.2) := by
  unfold lazySignStep at hr
  dsimp only at hr
  repeat' split at hr
  all_goals first
    | (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, id⟩)
    | (rw [mem_support_bind_iff] at hr
       obtain ⟨v1, hv1, hr2⟩ := hr
       rw [support_pure, Set.mem_singleton_iff] at hr2
       subst hr2
       exact ⟨rfl, fun hv s hs => (revealStep_agree hv1 (hs _ _)).trans (hv s hs)⟩)

theorem lazyRunHash_vInv {α : Type} (v0 : CircuitVals) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (prog : OracleComp HashSpec α) :
    ∀ ls, VInv v0 ls → ∀ x ∈ support (lazyRunHash baseH wotsRaw prog ls), VInv v0 x.2 := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro ls hv x hx
    rw [lazyRunHash_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hv
  | query_bind q k ih =>
    intro ls hv x hx
    rw [lazyRunHash_query_bind, mem_support_bind_iff] at hx
    rcases hx with ⟨u, hu, hxu⟩
    exact ih u.1 u.2 (vInv_lazyQuery hv hu) x hxu

theorem lazyInteract_vInv {α : Type} (v0 : CircuitVals) (D : Finset Query) (sgn : SignProg)
    (baseH : Hash) (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (prog : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem ls, VInv v0 ls →
      ∀ x ∈ support (lazyInteract D sgn baseH prfMsg wotsRaw prog rem srem ls), VInv v0 x.2 := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro rem srem ls hv x hx
    rw [lazyInteract_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hv
  | query_bind q k ih =>
    intro rem srem ls hv x hx
    rcases q with (coin | hq) | msg
    · rw [lazyInteract_coin, mem_support_bind_iff] at hx
      rcases hx with ⟨u, _, hxu⟩
      exact ih u rem srem ls hv x hxu
    · rw [lazyInteract_hq] at hx
      split_ifs at hx
      · rw [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hv
      · rw [mem_support_bind_iff] at hx
        rcases hx with ⟨u, hu, hxu⟩
        exact ih u.1 (rem - 1) srem u.2 (vInv_lazyQuery hv hu) x hxu
    · rw [lazyInteract_msg] at hx
      split_ifs at hx
      · rw [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hv
      · rw [mem_support_bind_iff] at hx
        rcases hx with ⟨u, hu, hxu⟩
        exact ih u.1 (rem - 1) (srem - 1) u.2 ((lazySignStep_cache_vInv msg hu v0).2 hv) x hxu

/-! ### 2. The weight is a martingale of the lazy game (from T1) -/

theorem mart_bind {α β : Type} (m : ProbComp α) (K : α → ProbComp β) (sa : α → LazySt)
    (sb : β → LazySt) (ls : LazySt) (Ω : LazySt → ℝ≥0∞)
    (hm : expectedValue m (fun u => Ω (sa u)) = Ω ls)
    (hk : ∀ u ∈ support m, expectedValue (K u) (fun r => Ω (sb r)) = Ω (sa u)) :
    expectedValue (m >>= K) (fun r => Ω (sb r)) = Ω ls := by
  rw [expectedValue_bind_eq, expectedValue_congr_of_support hk, hm]

theorem lazyQuery_omega (c : Nat) (v0 : CircuitVals) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) (q : Query) :
    expectedValue (lazyQuery baseH wotsRaw ls q) (fun r => Omega c v0 r.2.cache) = Omega c v0 ls.cache := by
  classical
  unfold lazyQuery
  cases lazyAllowed wotsRaw ls q with
  | some ans => exact expectedValue_pure_eq _ _
  | none =>
    cases hMsgFrame q with
    | some rm => split_ifs <;> exact expectedValue_pure_eq _ _
    | none =>
      cases hc : ls.cache q with
      | some y => exact expectedValue_pure_eq _ _
      | none =>
        rw [expectedValue_bind_eq]
        simp_rw [expectedValue_pure_eq]
        exact omega_tower c v0 ls.cache q hc

theorem lazySignStep_omega (c : Nat) (v0 : CircuitVals) (D : Finset Query) (sgn : SignProg)
    (baseH : Hash) (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (msg : Message) :
    expectedValue (lazySignStep D sgn baseH prfMsg wotsRaw ls msg) (fun r => Omega c v0 r.2.cache) =
      Omega c v0 ls.cache := by
  have hc : ∀ r ∈ support (lazySignStep D sgn baseH prfMsg wotsRaw ls msg),
      Omega c v0 r.2.cache = Omega c v0 ls.cache := fun r hr => by
    rw [(lazySignStep_cache_vInv msg hr v0).1]
  rw [expectedValue_congr_of_support hc]
  exact expectedValue_const_eq _ (probFailure_lazySignStep D sgn baseH prfMsg wotsRaw ls msg) _

theorem lazyRunHash_omega {α : Type} (c : Nat) (v0 : CircuitVals) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (prog : OracleComp HashSpec α) :
    ∀ ls, expectedValue (lazyRunHash baseH wotsRaw prog ls) (fun r => Omega c v0 r.2.cache) =
      Omega c v0 ls.cache := by
  induction prog using OracleComp.inductionOn with
  | pure a => intro ls; rw [lazyRunHash_pure]; exact expectedValue_pure_eq _ _
  | query_bind q k ih =>
    intro ls
    rw [lazyRunHash_query_bind]
    exact mart_bind (lazyQuery baseH wotsRaw ls q) (fun u => lazyRunHash baseH wotsRaw (k u.1) u.2)
      Prod.snd Prod.snd ls (fun s => Omega c v0 s.cache) (lazyQuery_omega c v0 baseH wotsRaw ls q)
      (fun u _ => ih u.1 u.2)

theorem lazyInteract_omega {α : Type} (c : Nat) (v0 : CircuitVals) (D : Finset Query) (sgn : SignProg)
    (baseH : Hash) (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (prog : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem ls, expectedValue (lazyInteract D sgn baseH prfMsg wotsRaw prog rem srem ls)
      (fun r => Omega c v0 r.2.cache) = Omega c v0 ls.cache := by
  induction prog using OracleComp.inductionOn with
  | pure a => intro rem srem ls; rw [lazyInteract_pure]; exact expectedValue_pure_eq _ _
  | query_bind q k ih =>
    intro rem srem ls
    rcases q with (coin | hq) | msg
    · rw [lazyInteract_coin, expectedValue_bind_eq]
      exact (expectedValue_congr_of_support fun x _ => ih x rem srem ls).trans
        (expectedValue_const_eq _ (by simp) _)
    · rw [lazyInteract_hq]
      split_ifs
      · exact expectedValue_pure_eq _ _
      · exact mart_bind (lazyQuery baseH wotsRaw ls hq)
          (fun u => lazyInteract D sgn baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
          Prod.snd Prod.snd ls (fun s => Omega c v0 s.cache) (lazyQuery_omega c v0 baseH wotsRaw ls hq)
          (fun u _ => ih u.1 (rem - 1) srem u.2)
    · rw [lazyInteract_msg]
      split_ifs
      · exact expectedValue_pure_eq _ _
      · exact mart_bind (lazySignStep D sgn baseH prfMsg wotsRaw ls msg)
          (fun u => lazyInteract D sgn baseH prfMsg wotsRaw (k u.1) (rem - 1) (srem - 1) u.2)
          Prod.snd Prod.snd ls (fun s => Omega c v0 s.cache)
          (lazySignStep_omega c v0 D sgn baseH prfMsg wotsRaw ls msg)
          (fun u _ => ih u.1 (rem - 1) (srem - 1) u.2)

/-! ### 3. A fresh check and the weight (from T2, T3) -/

theorem queryBadO_of_frame {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {q : Query} {y : BitVec 256} {sk : SecretKey}
    {v : CircuitVals} {s : Site} {xs : List Node} (hf : frame q = some (s, xs)) :
    queryBadO wotsRaw sd sw q y sk v ↔ (UndisclosedParentsMatch v sd sw s xs ∨ matchesSite v s y) := by
  unfold queryBadO
  simp only [hf]

theorem queryBadO_false_of_frame_none {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)} {q : Query}
    (hf : frame q = none) (htag : queryTag q = TAG_CIRCUIT) (y : BitVec 256) (sk : SecretKey)
    (v : CircuitVals) : ¬ queryBadO wotsRaw sd sw q y sk v := by
  have h1 : queryTag q ≠ TAG_PRF := by rw [htag]; decide
  have h2 : queryTag q ≠ TAG_PRF_MSG := by rw [htag]; decide
  have hw : wotsFrame q = none := by
    cases hw : wotsFrame q with
    | none => rfl
    | some res => exact absurd (queryTag_of_wotsFrame hw) (by rw [htag]; decide)
  unfold queryBadO
  simp only [hf, h1, h2, hw, ↓reduceIte, not_false_eq_true]

/-- A handle-shaped query with a nonzero tree word is never bad: it has no frame and is a circuit-tag query. -/
theorem queryBadO_handle_false {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {j : Nat} (hj : j % 2 ^ 64 ≠ 0) (a b : Node)
    (y : BitVec 256) (sk : SecretKey) (v : CircuitVals) :
    ¬ queryBadO wotsRaw sd sw (wireH 3 j 7 5 a b) y sk v :=
  queryBadO_false_of_frame_none (frame_wireH_handle_none j hj a b)
    (queryTag_wireCircuit 1 (by decide) KIND_H_HT 3 j 7 5 0 [a, b]) y sk v

theorem allowedAns_of_frame_some {mFts mWots : Nat} {ω : FullSecrets mFts mWots} {st : DetState}
    {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s, xs))
    (hxs : xs = (parents s).map (labelNode ω.v)) (hd : ∀ u ∈ parents s, Disclosed2899 st.sd st.sw u) :
    allowedAns ω st q = some (ω.v.av s) := by
  unfold allowedAns
  simp only [hf]
  exact if_pos ⟨hxs, hd⟩

/-- The parent's own handle query (tree word `0` modulo `2 ^ 64`) is answered by `lazyAllowed`. -/
theorem lazyAllowed_handle {v0 : CircuitVals} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hv : VInv v0 ls) {j : Nat} (hj : j % 2 ^ 64 = 0) :
    lazyAllowed wotsRaw ls (wireH 3 j 7 5 (spineV v0).kl (spineV v0).kr) = some (ls.v.av sHd) := by
  refine allowedAns_of_frame_some (frame_wireH_handle_zero hj _ _) ?_ ?_
  · rw [parents_sHd]
    show [labelNode v0 (.inr sKl), labelNode v0 (.inr sKr)] =
      [labelNode ls.v (.inr sKl), labelNode ls.v (.inr sKr)]
    rw [labelNode_eq_of_vInv hv ad_sKl, labelNode_eq_of_vInv hv ad_sKr]
  · intro u hu
    rw [parents_sHd] at hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · exact ad_sKl _ _
    · exact ad_sKr _ _

theorem matchesSite_congr {v v' : CircuitVals} {s : Site} (hs : s ≠ topRootSite)
    (he : v.av s = v'.av s) {y : BitVec 256} (hm : matchesSite v s y) : matchesSite v' s y := by
  unfold matchesSite at hm ⊢
  rw [if_neg hs] at hm ⊢
  have e : v.raw s = v'.raw s := by unfold CircuitVals.raw; rw [he]
  rw [← e]; exact hm

/-- At the handle's parent, a bad check is a planted match (both parents are always disclosed). -/
theorem match_of_bad_q2 {v0 : CircuitVals} {D : Finset Query}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt} (hv : VInv v0 ls) {z : Node}
    {y : BitVec 256} {p : SecretKey × CircuitVals} (hp : p ∈ support (sampleRem D ls.sd ls.sw ls.v))
    (hbad : queryBadO wotsRaw ls.sd ls.sw (wireH 3 0 3 6 (spineV v0).s6 z) y p.1 p.2) :
    matchesSite v0 sP y := by
  rcases (queryBadO_of_frame (frame_wireH_sP _ _)).mp hbad with hupm | hms
  · exfalso
    obtain ⟨u, hu, hnd⟩ := hupm.1
    rw [parents_sP] at hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · exact hnd (ad_sS6 _ _)
    · exact hnd (ad_sHd _ _)
  · exact matchesSite_congr sP_ne_top
      (((vAgreeOn_of_mem_support_sampleRem hp).2 sP (ad_sP _ _)).trans (hv sP ad_sP)) hms

/-- At the right root child, a bad check is a planted match (both parents are always disclosed). -/
theorem match_of_bad_q3 {v0 : CircuitVals} {D : Finset Query}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt} (hv : VInv v0 ls) {z : Node}
    {y : BitVec 256} {p : SecretKey × CircuitVals} (hp : p ∈ support (sampleRem D ls.sd ls.sw ls.v))
    (hbad : queryBadO wotsRaw ls.sd ls.sw (wireH 3 0 1 7 (spineV v0).s7 z) y p.1 p.2) :
    matchesSite v0 sXR y := by
  rcases (queryBadO_of_frame (frame_wireH_sXR _ _)).mp hbad with hupm | hms
  · exfalso
    obtain ⟨u, hu, hnd⟩ := hupm.1
    rw [parents_sXR] at hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · exact hnd (ad_sS7 _ _)
    · exact hnd (ad_sP _ _)
  · exact matchesSite_congr sXR_ne_top
      (((vAgreeOn_of_mem_support_sampleRem hp).2 sXR (ad_sXR _ _)).trans (hv sXR ad_sXR)) hms

theorem exists_of_probEvent_ne_zero {α : Type} {m : ProbComp α} {P : α → Prop}
    (h : Pr[P | m] ≠ 0) : ∃ x ∈ support m, P x := by
  by_contra hcon
  exact h (probEvent_eq_zero_iff.mpr fun x hx hP => hcon ⟨x, hx, hP⟩)

/-- **Pointwise step at a fresh query.** For a fresh (not allowed) query `q` and every answer `y`, the new
    check's term times the weight after caching `y` is at most the same term times the weight before. -/
theorem fresh_pointwise (c : Nat) (v0 : CircuitVals) {D : Finset Query}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt} (hv : VInv v0 ls) {q : Query}
    (ha : lazyAllowed wotsRaw ls q = none) (y : BitVec 256) :
    Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2 |
        sampleRem D ls.sd ls.sw ls.v] * Omega c v0 (ls.cache.cacheQuery q y) ≤
      Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2 |
        sampleRem D ls.sd ls.sw ls.v] * Omega c v0 ls.cache := by
  classical
  by_cases hS : TailShape c v0 q
  · rcases hS with ⟨j, _, _, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have h0 : Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw
          (wireH 3 j 7 5 (spineV v0).kl (spineV v0).kr) y p.1 p.2 | sampleRem D ls.sd ls.sw ls.v] = 0 := by
        rw [probEvent_eq_zero_iff]
        intro p _ hbad
        by_cases hjm : j % 2 ^ 64 = 0
        · rw [lazyAllowed_handle hv hjm] at ha
          cases ha
        · exact queryBadO_handle_false hjm _ _ y p.1 p.2 hbad
      rw [h0, zero_mul, zero_mul]
    · rcases eq_or_ne (Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw
          (wireH 3 0 3 6 (spineV v0).s6 z) y p.1 p.2 | sampleRem D ls.sd ls.sw ls.v]) 0 with h0 | h0
      · rw [h0, zero_mul, zero_mul]
      · obtain ⟨p, hp, hbad⟩ := exists_of_probEvent_ne_zero h0
        exact mul_le_mul' le_rfl (omega_kill_q2 c v0 ls.cache z y (match_of_bad_q2 hv hp hbad))
    · rcases eq_or_ne (Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw
          (wireH 3 0 1 7 (spineV v0).s7 z) y p.1 p.2 | sampleRem D ls.sd ls.sw ls.v]) 0 with h0 | h0
      · rw [h0, zero_mul, zero_mul]
      · obtain ⟨p, hp, hbad⟩ := exists_of_probEvent_ne_zero h0
        exact mul_le_mul' le_rfl (omega_kill_q3 c v0 ls.cache z y (match_of_bad_q3 hv hp hbad))
  · rw [omega_irrel c v0 ls.cache q y hS]

/-- The parent's per-query bound, as an expectation over the fresh answer. -/
theorem expectedValue_newterm_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) {ls : LazySt}
    (hcons : SignedConsistent ls.sd ls.sw) (q : Query) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
      Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2 |
        sampleRem D ls.sd ls.sw ls.v]) ≤ c2899 := by
  classical
  have hq := queryBadO_prob_le D hSite hSeed ls.sd ls.sw hcons ls.v wotsRaw q
  refine le_trans ?_ hq
  rw [probEvent_bind_eq_tsum]
  unfold expectedValue
  refine ENNReal.tsum_le_tsum fun y => ?_
  refine mul_le_mul' le_rfl ?_
  beta_reduce
  rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite (sampleRem D ls.sd ls.sw ls.v)]
  refine le_of_eq (tsum_congr fun p => ?_)
  by_cases hp : queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2
  · simp [hp, probEvent_pure]
  · simp [hp, probEvent_pure]

/-! ### 4. One step of the weighted potential -/

/-- **Weighted `lazyQuery_pot_le`.** -/
theorem lazyQuery_wpot_le (c : Nat) (v0 : CircuitVals) {D : Finset Query}
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) {ls : LazySt} (hinv : LazyInv wotsRaw ls)
    (hv : VInv v0 ls) (q : Query) :
    expectedValue (lazyQuery baseH wotsRaw ls q) (fun r => pot D wotsRaw r.2 * Omega c v0 r.2.cache) ≤
      pot D wotsRaw ls * Omega c v0 ls.cache +
        c2899 * expectedValue (lazyQuery baseH wotsRaw ls q)
          (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞) * Omega c v0 r.2.cache) := by
  classical
  unfold lazyQuery
  cases ha : lazyAllowed wotsRaw ls q with
  | some ans => rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | none =>
    cases hMsgFrame q with
    | some rm => split_ifs <;> (rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp [pot])
    | none =>
      cases hc : ls.cache q with
      | some y => rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      | none =>
        rw [expectedValue_bind_eq, expectedValue_bind_eq]
        simp_rw [expectedValue_pure_eq]
        have hpot : ∀ y : BitVec 256,
            pot D wotsRaw { ls with
              seenCase2 := q :: ls.seenCase2
              cache := ls.cache.cacheQuery q y
              checks := (ls.sd, ls.sw, q, y) :: ls.checks } =
            Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2 |
              sampleRem D ls.sd ls.sw ls.v] + pot D wotsRaw ls := fun y => by
          unfold pot; simp [List.map_cons, List.sum_cons]
        simp_rw [hpot]
        simp only [List.length_cons, Nat.add_sub_cancel_left, Nat.cast_one, one_mul, add_mul]
        rw [expectedValue_add, expectedValue_const_mul', omega_tower c v0 ls.cache q hc]
        refine le_trans (le_of_eq (add_comm _ _)) (add_le_add le_rfl ?_)
        calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
              Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2 |
                sampleRem D ls.sd ls.sw ls.v] * Omega c v0 (ls.cache.cacheQuery q y))
            ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
              Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2 |
                sampleRem D ls.sd ls.sw ls.v] * Omega c v0 ls.cache) :=
              expectedValue_mono _ fun y => fresh_pointwise c v0 hv ha y
          _ = expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y =>
              Pr[fun p : SecretKey × CircuitVals => queryBadO wotsRaw ls.sd ls.sw q y p.1 p.2 |
                sampleRem D ls.sd ls.sw ls.v]) * Omega c v0 ls.cache := expectedValue_mul_const _ _ _
          _ ≤ c2899 * Omega c v0 ls.cache :=
              mul_le_mul' (expectedValue_newterm_le hSite hSeed wotsRaw hinv.hcons q) le_rfl

/-- **Weighted `lazySignStep_pot_eq`.** -/
theorem lazySignStep_wpot_eq (c : Nat) (v0 : CircuitVals) (D : Finset Query) (sgn : SignProg)
    (baseH : Hash) (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    expectedValue (lazySignStep D sgn baseH prfMsg wotsRaw ls msg)
        (fun r => pot D wotsRaw r.2 * Omega c v0 r.2.cache) =
      pot D wotsRaw ls * Omega c v0 ls.cache := by
  have hc : ∀ r ∈ support (lazySignStep D sgn baseH prfMsg wotsRaw ls msg),
      pot D wotsRaw r.2 * Omega c v0 r.2.cache = pot D wotsRaw r.2 * Omega c v0 ls.cache :=
    fun r hr => by rw [(lazySignStep_cache_vInv msg hr v0).1]
  rw [expectedValue_congr_of_support hc, expectedValue_mul_const,
    lazySignStep_pot_eq D sgn baseH prfMsg wotsRaw hinv msg]

/-! ### 5. Composition of weighted steps -/

/-- One weighted step followed by a weighted continuation, with the weight a martingale of the
    continuation, is a weighted step. -/
theorem wstep_bind {α β : Type} (m : ProbComp α) (K : α → ProbComp β) (sa : α → LazySt)
    (sb : β → LazySt) (ls : LazySt) (Φ Ω : LazySt → ℝ≥0∞) (len : LazySt → Nat) (C : ℝ≥0∞)
    (hstep : expectedValue m (fun u => Φ (sa u)) ≤
      Φ ls + C * expectedValue m (fun u => ((len (sa u) - len ls : Nat) : ℝ≥0∞) * Ω (sa u)))
    (hk : ∀ u ∈ support m, expectedValue (K u) (fun r => Φ (sb r)) ≤
      Φ (sa u) + C * expectedValue (K u) (fun r => ((len (sb r) - len (sa u) : Nat) : ℝ≥0∞) * Ω (sb r)))
    (hmart : ∀ u ∈ support m, expectedValue (K u) (fun r => Ω (sb r)) = Ω (sa u))
    (hmono1 : ∀ u ∈ support m, len ls ≤ len (sa u))
    (hmono2 : ∀ u ∈ support m, ∀ r ∈ support (K u), len (sa u) ≤ len (sb r)) :
    expectedValue (m >>= K) (fun r => Φ (sb r)) ≤
      Φ ls + C * expectedValue (m >>= K) (fun r => ((len (sb r) - len ls : Nat) : ℝ≥0∞) * Ω (sb r)) := by
  rw [expectedValue_bind_eq, expectedValue_bind_eq]
  calc expectedValue m (fun u => expectedValue (K u) (fun r => Φ (sb r)))
      ≤ expectedValue m (fun u => Φ (sa u) +
          C * expectedValue (K u) (fun r => ((len (sb r) - len (sa u) : Nat) : ℝ≥0∞) * Ω (sb r))) :=
        expectedValue_mono_support _ hk
    _ = expectedValue m (fun u => Φ (sa u)) +
          C * expectedValue m (fun u =>
            expectedValue (K u) (fun r => ((len (sb r) - len (sa u) : Nat) : ℝ≥0∞) * Ω (sb r))) := by
        rw [expectedValue_add, expectedValue_const_mul']
    _ ≤ (Φ ls + C * expectedValue m (fun u => ((len (sa u) - len ls : Nat) : ℝ≥0∞) * Ω (sa u))) +
          C * expectedValue m (fun u =>
            expectedValue (K u) (fun r => ((len (sb r) - len (sa u) : Nat) : ℝ≥0∞) * Ω (sb r))) :=
        add_le_add hstep le_rfl
    _ = Φ ls + C * (expectedValue m (fun u => ((len (sa u) - len ls : Nat) : ℝ≥0∞) * Ω (sa u)) +
          expectedValue m (fun u =>
            expectedValue (K u) (fun r => ((len (sb r) - len (sa u) : Nat) : ℝ≥0∞) * Ω (sb r)))) := by
        ring
    _ ≤ Φ ls + C * expectedValue m (fun u =>
          expectedValue (K u) (fun r => ((len (sb r) - len ls : Nat) : ℝ≥0∞) * Ω (sb r))) := by
        rw [← expectedValue_add]
        refine add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono_support _ fun u hu => ?_))
        have h1 := hmono1 u hu
        rw [← hmart u hu, ← expectedValue_const_mul', ← expectedValue_add]
        refine expectedValue_mono_support _ fun r hr => le_of_eq ?_
        have h2 := hmono2 u hu r hr
        rw [← add_mul, ← Nat.cast_add,
          show len (sa u) - len ls + (len (sb r) - len (sa u)) = len (sb r) - len ls by omega]

/-! ### 6. The weighted potential over whole runs -/

/-- **Weighted `lazyRunHash_pot_le`.** -/
theorem lazyRunHash_wpot_le {α : Type} (c : Nat) (v0 : CircuitVals) {D : Finset Query}
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D) (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls → VInv v0 ls →
      expectedValue (lazyRunHash baseH wotsRaw prog ls)
          (fun r => pot D wotsRaw r.2 * Omega c v0 r.2.cache) ≤
        pot D wotsRaw ls * Omega c v0 ls.cache +
          c2899 * expectedValue (lazyRunHash baseH wotsRaw prog ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞) * Omega c v0 r.2.cache) := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro ls _ _
    rw [lazyRunHash_pure, expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | query_bind q k ih =>
    intro ls hinv hv
    rw [lazyRunHash_query_bind]
    exact wstep_bind (lazyQuery baseH wotsRaw ls q) (fun u => lazyRunHash baseH wotsRaw (k u.1) u.2)
      Prod.snd Prod.snd ls (fun s => pot D wotsRaw s * Omega c v0 s.cache) (fun s => Omega c v0 s.cache)
      (fun s => s.checks.length) c2899
      (lazyQuery_wpot_le c v0 hSite hSeed baseH wotsRaw hinv hv q)
      (fun u hu => ih u.1 u.2 (lazyQuery_preserves_inv hinv q hu).1 (vInv_lazyQuery hv hu))
      (fun u _ => lazyRunHash_omega c v0 baseH wotsRaw (k u.1) u.2)
      (fun u hu => (lazyQuery_preserves_inv hinv q hu).2)
      (fun u hu r hr =>
        (lazyRunHash_mono_inv baseH wotsRaw _ _ (lazyQuery_preserves_inv hinv q hu).1 r hr).2)

/-- **Weighted `lazyInteract_pot_le`.** -/
theorem lazyInteract_wpot_le {α : Type} (c : Nat) (v0 : CircuitVals) {D : Finset Query}
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D) (sgn : SignProg)
    (baseH : Hash) (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (prog : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls → VInv v0 ls →
      expectedValue (lazyInteract D sgn baseH prfMsg wotsRaw prog rem srem ls)
          (fun r => pot D wotsRaw r.2 * Omega c v0 r.2.cache) ≤
        pot D wotsRaw ls * Omega c v0 ls.cache +
          c2899 * expectedValue (lazyInteract D sgn baseH prfMsg wotsRaw prog rem srem ls)
            (fun r => ((r.2.checks.length - ls.checks.length : Nat) : ℝ≥0∞) * Omega c v0 r.2.cache) := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro rem srem ls _ _
    rw [lazyInteract_pure, expectedValue_pure_eq, expectedValue_pure_eq]; simp
  | query_bind q k ih =>
    intro rem srem ls hinv hv
    rcases q with (coin | hq) | msg
    · rw [lazyInteract_coin, expectedValue_bind_eq, expectedValue_bind_eq]
      refine (expectedValue_mono_support _ fun x _ => ih x rem srem ls hinv hv).trans ?_
      rw [expectedValue_add, expectedValue_const_eq _ (by simp), expectedValue_const_mul']
      exact le_rfl
    · rw [lazyInteract_hq]
      split_ifs with h0
      · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      · exact wstep_bind (lazyQuery baseH wotsRaw ls hq)
          (fun u => lazyInteract D sgn baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
          Prod.snd Prod.snd ls (fun s => pot D wotsRaw s * Omega c v0 s.cache) (fun s => Omega c v0 s.cache)
          (fun s => s.checks.length) c2899
          (lazyQuery_wpot_le c v0 hSite hSeed baseH wotsRaw hinv hv hq)
          (fun u hu => ih u.1 (rem - 1) srem u.2 (lazyQuery_preserves_inv hinv hq hu).1 (vInv_lazyQuery hv hu))
          (fun u _ => lazyInteract_omega c v0 D sgn baseH prfMsg wotsRaw (k u.1) (rem - 1) srem u.2)
          (fun u hu => (lazyQuery_preserves_inv hinv hq hu).2)
          (fun u hu r hr => (lazyInteract_mono_inv D sgn baseH prfMsg wotsRaw _ _ _ _
            (lazyQuery_preserves_inv hinv hq hu).1 r hr).2)
    · rw [lazyInteract_msg]
      split_ifs with h0
      · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      · refine wstep_bind (lazySignStep D sgn baseH prfMsg wotsRaw ls msg)
          (fun u => lazyInteract D sgn baseH prfMsg wotsRaw (k u.1) (rem - 1) (srem - 1) u.2)
          Prod.snd Prod.snd ls (fun s => pot D wotsRaw s * Omega c v0 s.cache) (fun s => Omega c v0 s.cache)
          (fun s => s.checks.length) c2899 ?_
          (fun u hu => ih u.1 (rem - 1) (srem - 1) u.2 (lazySignStep_preserves_inv hinv msg hu).1
            ((lazySignStep_cache_vInv msg hu v0).2 hv))
          (fun u _ => lazyInteract_omega c v0 D sgn baseH prfMsg wotsRaw (k u.1) (rem - 1) (srem - 1) u.2)
          (fun u hu => (lazySignStep_preserves_inv hinv msg hu).2.ge)
          (fun u hu r hr => (lazyInteract_mono_inv D sgn baseH prfMsg wotsRaw _ _ _ _
            (lazySignStep_preserves_inv hinv msg hu).1 r hr).2)
        rw [lazySignStep_wpot_eq c v0 D sgn baseH prfMsg wotsRaw hinv msg]
        exact le_self_add

/-- Invariants on the support of `lazyFinal`. -/
theorem lazyFinal_inv (v0 : CircuitVals) (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    ∀ ls ∈ support (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0), LazyInv wotsRaw ls := by
  intro ls hls
  unfold lazyFinal at hls
  rcases (mem_support_bind_iff _ _ _).mp hls with ⟨u, hu, hlu⟩
  have hinv1 := (lazyInteract_mono_inv D sgn baseH prfMsg wotsRaw _ _ _ _ (lazyInv_init wotsRaw v0) u hu).1
  rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
  · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
  · dsimp only at hlu
    split_ifs at hlu
    · simp only [support_pure, Set.mem_singleton_iff] at hlu; subst hlu; exact hinv1
    · rcases (mem_support_bind_iff _ _ _).mp hlu with ⟨u2, hu2, hlu2⟩
      simp only [support_pure, Set.mem_singleton_iff] at hlu2; subst hlu2
      exact (lazyRunHash_mono_inv baseH wotsRaw _ ls1 hinv1 u2 hu2).1

/-- **Weighted `lazyFinal_pot_le`.** -/
theorem lazyFinal_wpot_le (c : Nat) (v0 : CircuitVals) {D : Finset Query}
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D) (sgn : SignProg)
    (baseH : Hash) (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    expectedValue (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0)
        (fun ls => pot D wotsRaw ls * Omega c v0 ls.cache) ≤
      c2899 * expectedValue (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0)
        (fun ls => (ls.checks.length : ℝ≥0∞) * Omega c v0 ls.cache) := by
  have hpresI : ∀ u ∈ support (lazyInteract D sgn baseH prfMsg wotsRaw
      (adv (pkRootOf (v0.av topRootSite))) Q (min Q LIFETIME) (initLazySt v0)),
      LazyInv wotsRaw u.2 ∧ VInv v0 u.2 := fun u hu =>
    ⟨(lazyInteract_mono_inv D sgn baseH prfMsg wotsRaw _ _ _ _ (lazyInv_init wotsRaw v0) u hu).1,
      lazyInteract_vInv v0 D sgn baseH prfMsg wotsRaw _ _ _ _ (vInv_init v0) u hu⟩
  have hinit0 : pot D wotsRaw (initLazySt v0) = 0 := by simp [pot, initLazySt]
  have hinitLen : (initLazySt v0).checks.length = 0 := rfl
  unfold lazyFinal
  refine (wstep_bind _ _ Prod.snd id (initLazySt v0) (fun s => pot D wotsRaw s * Omega c v0 s.cache)
    (fun s => Omega c v0 s.cache) (fun s => s.checks.length) c2899 ?_ ?_ ?_ ?_ ?_).trans ?_
  · exact lazyInteract_wpot_le c v0 hSite hSeed sgn baseH prfMsg wotsRaw _ _ _ (initLazySt v0)
      (lazyInv_init wotsRaw v0) (vInv_init v0)
  · intro u hu
    obtain ⟨hinv1, hv1⟩ := hpresI u hu
    rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
    · dsimp only; rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · dsimp only; rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
    · dsimp only
      split_ifs
      · rw [expectedValue_pure_eq, expectedValue_pure_eq]; simp
      · rw [expectedValue_bind_eq, expectedValue_bind_eq]
        simp_rw [expectedValue_pure_eq]
        exact lazyRunHash_wpot_le c v0 hSite hSeed baseH wotsRaw _ ls1 hinv1 hv1
  · intro u _
    rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
    · dsimp only; exact expectedValue_pure_eq _ _
    · dsimp only; exact expectedValue_pure_eq _ _
    · dsimp only
      split_ifs
      · exact expectedValue_pure_eq _ _
      · rw [expectedValue_bind_eq]
        simp_rw [expectedValue_pure_eq]
        exact lazyRunHash_omega c v0 baseH wotsRaw _ ls1
  · intro u _
    rw [hinitLen]
    exact Nat.zero_le _
  · intro u hu r hr
    obtain ⟨hinv1, _⟩ := hpresI u hu
    rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
    · dsimp only at hr ⊢
      rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
    · dsimp only at hr ⊢
      rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
    · dsimp only at hr ⊢
      split_ifs at hr
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
      · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨u2, hu2, hr2⟩
        rw [support_pure, Set.mem_singleton_iff] at hr2; subst hr2
        exact (lazyRunHash_mono_inv baseH wotsRaw _ ls1 hinv1 u2 hu2).2
  · simp only [hinit0, zero_mul, zero_add, hinitLen, Nat.sub_zero, id_eq, le_refl]

/-! ### 7. The cache-keeping coupling -/

/-- `lazyFinal_couple` keeping the final cache. -/
theorem lazyFinal_couple_cache (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary bgs4Sizes) (v0 : CircuitVals) :
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run ∅] =
      𝒮[lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          pure (reconstructDet ls p.1 p.2, ls.cache)] := by
  have hpk : ∀ p ∈ support (sampleRem D [] (fun _ => none) v0),
      p.2.av topRootSite = v0.av topRootSite := fun p hp =>
    (vAgreeOn_of_mem_support_sampleRem hp).2 topRootSite (disclosed_topRootSite [] (fun _ => none))
  have h1 : 𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run ∅] =
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      let pk := pkRootOf (v0.av topRootSite)
      (simulateQ shared (detachedInteractPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ (adv pk) Q (min Q LIFETIME)
        (reconstructDet (initLazySt v0) p.1 p.2))).run ∅ >>= fun u =>
        match u.1.1 with
        | some (some forgery, remAfter) =>
            if u.1.2.log.Contains forgery.message forgery.signature then pure (u.1.2, u.2)
            else
              (simulateQ shared (detachedRunHashPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩
                (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) u.1.2)).run u.2 >>=
              fun u2 => pure (u2.1.2, u2.2)
        | _ => pure (u.1.2, u.2)] := by
    apply evalSPMF_bind_congr_support; intro p hp
    unfold detachedFinalPure
    rw [hpk p hp, simulateQ_bind, StateT.run_bind]
    apply evalSPMF_bind_congr' _; intro u
    rcases u with ⟨⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩, c1⟩
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · dsimp only
      split_ifs
      · simp [StateT.run_pure]
      · rw [simulateQ_bind, StateT.run_bind]
        apply evalSPMF_bind_congr' _; intro u2
        simp [StateT.run_pure]
  rw [h1]
  have hint := evalSPMF_bind_left (lazyInteract_couple (D := D) (sgn := sgn) (baseH := baseH)
    (prfMsg := prfMsg) (adv (pkRootOf (v0.av topRootSite))) Q (min Q LIFETIME) (initLazySt v0)
    (lazyInv_init wotsRaw v0))
    (fun x => match x.1.1.1 with
      | some (some forgery, remAfter) =>
          if x.1.1.2.log.Contains forgery.message forgery.signature then pure (x.1.1.2, x.1.2)
          else
            (simulateQ shared (detachedRunHashPure baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
              (cut (fun _ => 1) (verifyIdeal (forgery.message, pkRootOf (v0.av topRootSite),
                forgery.signature)) remAfter)
              x.1.1.2)).run x.1.2 >>= fun u2 => pure (u2.1.2, u2.2)
      | _ => pure (x.1.1.2, x.1.2))
  simp only [bind_assoc, pure_bind, initLazySt] at hint
  simp only [initLazySt] at hint ⊢
  rw [hint]
  unfold lazyFinal
  simp only [bind_assoc]
  apply evalSPMF_bind_congr_support; intro u hu
  have hinv1 : LazyInv wotsRaw u.2 :=
    (lazyInteract_mono_inv D sgn baseH prfMsg wotsRaw _ _ _ _ (lazyInv_init wotsRaw v0) u hu).1
  rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
  · rfl
  · rfl
  · dsimp only
    by_cases hc : ls1.log.Contains forgery.message forgery.signature
    · rw [if_pos hc]
      simp only [pure_bind]
      apply evalSPMF_bind_congr' _; intro x
      rw [if_pos (show (reconstructDet ls1 x.1 x.2).log.Contains forgery.message forgery.signature from hc)]
    · rw [if_neg hc]
      have hr := evalSPMF_bind_left (lazyRunHash_couple (D := D) (baseH := baseH) (prfMsg := prfMsg)
        (cut (fun _ => 1) (verifyIdeal (forgery.message, pkRootOf (v0.av topRootSite), forgery.signature))
          remAfter)
        ls1 hinv1) (fun x => pure (x.1.1.2, x.1.2))
      simp only [bind_assoc, pure_bind] at hr ⊢
      refine Eq.trans ?_ hr
      apply evalSPMF_bind_congr' _; intro x
      rw [if_neg (show ¬ (reconstructDet ls1 x.1 x.2).log.Contains forgery.message forgery.signature from hc)]

/-! ### 8. The weighted theorem -/

/-- The game followed by the tail, read through the lazy game: every expectation of a function of the final
    detached state and the tail's result. -/
theorem weighted_game_eq (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary bgs4Sizes) (v0 : CircuitVals) (c : Nat) (f : DetState × Bool → ℝ≥0∞) :
    expectedValue (sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>= fun st =>
          tailComp c v0 >>= fun w => pure (st, w))).run' ∅) f =
      expectedValue (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0) (fun ls =>
        expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p =>
          expectedValue ((simulateQ shared (tailComp c v0)).run' ls.cache) (fun w =>
            f (reconstructDet ls p.1 p.2, w)))) := by
  have hsplit : ∀ p : SecretKey × CircuitVals,
      (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>= fun st =>
          tailComp c v0 >>= fun w => pure (st, w))).run' ∅ =
        (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run ∅ >>= fun sc =>
          (simulateQ shared (tailComp c v0)).run' sc.2 >>= fun w => pure (sc.1, w) := by
    intro p
    simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      map_bind, bind_map_left, map_pure]
  simp_rw [hsplit]
  rw [← bind_assoc, expectedValue_bind_eq,
    expectedValue_of_evalSPMF_eq (lazyFinal_couple_cache D sgn baseH prfMsg wotsRaw Q adv v0),
    expectedValue_bind_eq]
  congr 1
  funext ls
  rw [expectedValue_bind_eq]
  congr 1
  funext p
  rw [expectedValue_pure_eq]
  dsimp only
  rw [expectedValue_bind_eq]
  simp_rw [expectedValue_pure_eq]

/-- **The weighted `inner_finalBadO_le`.** With the tail's success inside both expectations, for the same
    adversary and the same `v0`, the parent's constant `c2899`, no additive term. -/
theorem inner_finalBadO_weighted_le {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    (hSeed : ∀ s : Seed, s ∈ domSeed D) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary bgs4Sizes) (v0 : CircuitVals) (c : Nat) :
    expectedValue (sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>= fun st =>
          tailComp c v0 >>= fun w => pure (st, w))).run' ∅)
      (fun r => if finalBadO r.1 = true ∧ r.2 = true then 1 else 0) ≤
    c2899 * expectedValue (sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv >>= fun st =>
          tailComp c v0 >>= fun w => pure (st, w))).run' ∅)
      (fun r => if r.2 = true then (otherCount r.1 : ℝ≥0∞) else 0) := by
  have hInv := lazyFinal_inv v0 D sgn baseH prfMsg wotsRaw Q adv
  rw [weighted_game_eq, weighted_game_eq]
  simp only [expectedValue_tail_and, expectedValue_tail_ite]
  calc expectedValue (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0) (fun ls =>
        expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p =>
          (if finalBadO (reconstructDet ls p.1 p.2) = true then 1 else 0) * Omega c v0 ls.cache))
      ≤ expectedValue (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0)
          (fun ls => pot D wotsRaw ls * Omega c v0 ls.cache) := by
        refine expectedValue_mono_support _ fun ls hls => ?_
        rw [expectedValue_mul_const, expectedValue_ite_one]
        exact mul_le_mul' ((probEvent_mono fun p _ hp =>
          finalBadO_reconstructDet_imp (hInv ls hls) p.1 p.2 hp).trans
            (probEvent_any_checks_le_pot D wotsRaw ls)) le_rfl
    _ ≤ c2899 * expectedValue (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0)
          (fun ls => (ls.checks.length : ℝ≥0∞) * Omega c v0 ls.cache) :=
        lazyFinal_wpot_le c v0 hSite hSeed sgn baseH prfMsg wotsRaw Q adv
    _ = c2899 * expectedValue (lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0) (fun ls =>
          expectedValue (sampleRem D ls.sd ls.sw ls.v) (fun p =>
            (otherCount (reconstructDet ls p.1 p.2) : ℝ≥0∞) * Omega c v0 ls.cache)) := by
        congr 1
        refine expectedValue_congr_of_support fun ls hls => ?_
        simp_rw [otherCount_reconstructDet (hInv ls hls)]
        exact (expectedValue_const_eq _ (probFailure_sampleRem _ _ _ _) _).symm

#print axioms omega_tower
#print axioms omega_irrel
#print axioms omega_kill_q2
#print axioms omega_kill_q3
#print axioms inner_finalBadO_weighted_le

end ShrincsGolfCandidate.Tail7.Security
