import ShrincsGolfCandidate.Tail7.Security.DetW
import ShrincsGolfCandidate.Tail7.Security.WeightGame
import ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce2899

/-!
# Tail7 security, package `Front` (part 1): the domain and the weight under the overlay

`tail7/SECURITY-ROUTE.md`, sections 5 and 7. The weight `fparM c (skSeedOf sk)` (the honest recomputation of
`Fpar c`) is carried from the trimmed real game `gameTrimmedW` to the detached game with the tail
`detachedWinStW` (`DetW.lean`). This file holds what the two other parts share.

* §0 Domain (deliverable 0): the footprints of `gameTrimmedW` and of the detached game followed by `tailComp` lie
  in the parent's `allDomain`, patched in the overlay (`Bgs4/Ext2899/BlindSim2899A.lean`) with the union term
  `tailDomain`. The keyed game `gameTrimmedWWithSk` and its form under a fixed table.
* §1 Under the full overlay the honest recomputation of the weight is the planted tail on the base table
  (`eval_fparM_fullOverlay`, `simulateQ_fixed_tailComp_eq_fparM`; deliverable 2, deterministic half).

Parts 2 and 3 are `FrontDetach.lean` and `FrontCap.lean`; `Front.lean` assembles them.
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

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS
-- The honest tree build is never evaluated here: every fact about it comes from `SchemeLemmas` and
-- `eval_buildTreeCacheM_honest`. Keeping the builders opaque stops any reduction from unfolding 392,639 queries.
attribute [local irreducible] buildL3CacheM buildTreeCacheM frame fullOverlay circuitOverlay wireH

/-! ### 0. The domain -/

/-- A lifted coin computation makes no hash query. -/
theorem front_footprint_liftProb {α : Type} (p : ProbComp α) :
    footprint (liftM p : OracleComp World α) = ∅ := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin k ih =>
    ext r
    change r ∈ footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => liftM (k x)) ↔
      r ∈ (∅ : Finset Query)
    rw [mem_footprint_query_inl]
    simp [ih]

/-- A hash computation whose every query (on every branch) lies in `S` has its footprint in `S`. -/
theorem front_footprint_liftM_subset {α : Type} (S : Finset Query) (p : OracleComp HashSpec α)
    (hp : Budgets.OnlyQueries (fun q => q ∈ S) p) :
    footprint (liftM p : OracleComp World α) ⊆ S := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (k v)) ⊆ S
    intro r hr
    rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨v, hv⟩
    · exact hp.1
    · exact ih v (hp.2 v) hv

/-- Every query of a hash computation lies in the footprint of its lift. -/
theorem front_onlyQueries_footprint {α : Type} (p : OracleComp HashSpec α) :
    Budgets.OnlyQueries (fun q => q ∈ footprint (liftM p : OracleComp World α)) p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    refine ⟨?_, fun u => Budgets.onlyQueries_mono (fun r hr => ?_) (ih u)⟩
    · change q ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (k v))
      exact (mem_footprint_query_inr q _ q).mpr (Or.inl rfl)
    · change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (k v))
      exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨u, hr⟩)

theorem wireH_handle_mem_tailDomain {j : Nat} (hj : j ≤ 28672) (a b : Node) :
    wireH 3 j 7 5 a b ∈ tailDomain := by
  unfold tailDomain
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(j, (a, b)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), mem_finsetUniv _⟩, rfl⟩)))

theorem wireH_parent_mem_tailDomain (a b : Node) : wireH 3 0 3 6 a b ∈ tailDomain := by
  unfold tailDomain
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(a, b), mem_finsetUniv _, rfl⟩)))

theorem wireH_root_mem_tailDomain (a b : Node) : wireH 3 0 1 7 a b ∈ tailDomain := by
  unfold tailDomain
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(a, b), mem_finsetUniv _, rfl⟩))

theorem footprint_buildL3CacheM_subset_tailDomain (sk : SecretKey) :
    footprint (liftM (buildL3CacheM (skSeedOf sk)) : OracleComp World MerkleTree) ⊆ tailDomain := by
  intro q hq
  unfold tailDomain
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨sk, mem_finsetUniv _, hq⟩)

private theorem onlyQueries_trialM (P : Query → Prop) {sp : Spine} {j : Nat}
    (h1 : P (wireH 3 j 7 5 sp.kl sp.kr)) (h2 : ∀ x, P (wireH 3 0 3 6 sp.s6 x))
    (h3 : ∀ x, P (wireH 3 0 1 7 sp.s7 x)) :
    Budgets.OnlyQueries P (trialM sp j) := by
  unfold trialM
  refine Budgets.onlyQueries_bind ((Budgets.onlyQueries_hQuery _ _).mpr h1) fun a => ?_
  refine Budgets.onlyQueries_bind ((Budgets.onlyQueries_hQuery _ _).mpr (h2 _)) fun b => ?_
  refine Budgets.onlyQueries_bind ((Budgets.onlyQueries_hQuery _ _).mpr (h3 _)) fun y => ?_
  exact Budgets.onlyQueries_pure _ _

/-- The honest recomputation of the weight queries the layer-3 cache build, then the three search frames at tree words
    `0 … c` only. -/
theorem onlyQueries_fparM (P : Query → Prop) (c : Nat) (s : BitVec 128)
    (hb : Budgets.OnlyQueries P (buildL3CacheM s))
    (hw : ∀ j, j ≤ c → ∀ a b : Node, P (wireH 3 j 7 5 a b) ∧ P (wireH 3 0 3 6 a b) ∧ P (wireH 3 0 1 7 a b)) :
    Budgets.OnlyQueries P (fparM c s) := by
  have hloop : ∀ (sp : Spine) n j, j + n ≤ c + 1 → Budgets.OnlyQueries P (failLoop sp n j) := by
    intro sp n
    induction n with
    | zero => intro j _; exact Budgets.onlyQueries_pure _ _
    | succ n ih =>
      intro j hj
      simp only [failLoop]
      refine Budgets.onlyQueries_bind (onlyQueries_trialM P (hw j (by omega) _ _).1
        (fun x => (hw 0 (by omega) _ x).2.1) (fun x => (hw 0 (by omega) _ x).2.2)) fun r => ?_
      split_ifs
      · exact Budgets.onlyQueries_pure _ _
      · exact ih (j + 1) (by omega)
  unfold fparM
  refine Budgets.onlyQueries_bind hb fun t => ?_
  split
  · exact Budgets.onlyQueries_pure _ _
  · refine Budgets.onlyQueries_bind (onlyQueries_trialM P (hw 0 (by omega) _ _).1
      (fun x => (hw 0 (by omega) _ x).2.1) (fun x => (hw 0 (by omega) _ x).2.2)) fun r => ?_
    split_ifs
    · exact hloop _ c 1 (by omega)
    · exact Budgets.onlyQueries_pure _ _

/-- The honest recomputation of the weight only queries `tailDomain` (for `c ≤ SEARCH_CAP`). -/
theorem footprint_fparM_subset_tailDomain {c : Nat} (hc : c ≤ SEARCH_CAP) (sk : SecretKey) :
    footprint (liftM (fparM c (skSeedOf sk)) : OracleComp World Bool) ⊆ tailDomain := by
  have hc' : c ≤ 28672 := hc
  apply front_footprint_liftM_subset
  exact onlyQueries_fparM (fun q => q ∈ tailDomain) c (skSeedOf sk)
    (Budgets.onlyQueries_mono (fun q hq => footprint_buildL3CacheM_subset_tailDomain sk hq)
      (front_onlyQueries_footprint (buildL3CacheM (skSeedOf sk))))
    (fun j hj a b => ⟨wireH_handle_mem_tailDomain (by omega) a b, wireH_parent_mem_tailDomain a b,
      wireH_root_mem_tailDomain a b⟩)

/-! ### 0b. The trimmed game with the weight, key by key -/

/-- The trimmed game with the weight for a fixed key: `gameTrimmedW` is the uniform key followed by this. -/
def gameTrimmedWWithSk (programs : Programs bgs4Sizes) (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat)
    (sk : SecretKey) : OracleComp World Bool := do
  let win ← gameTrimmedWithSk programs Q adv sk
  let w ← liftM (fparM c (skSeedOf sk))
  pure (win && w)

theorem gameTrimmedW_eq_bind (programs : Programs bgs4Sizes) (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat) :
    gameTrimmedW programs Q adv c =
      (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>=
        gameTrimmedWWithSk programs Q adv c := rfl

theorem fparGame_eq_bind (c : Nat) :
    fparGame c = (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>= fun sk =>
      (liftM (fparM c (skSeedOf sk)) : OracleComp World Bool) := rfl

/-- Under a fixed table the weight is the constant `evalWithAnswerFn h (fparM …)`. -/
theorem simulateQ_fixed_gameTrimmedWWithSk (h : Hash) (programs : Programs bgs4Sizes) (Q : Nat)
    (adv : Adversary bgs4Sizes) (c : Nat) (sk : SecretKey) :
    simulateQ (fixed h) (gameTrimmedWWithSk programs Q adv c sk) =
      (fun win => win && evalWithAnswerFn h (fparM c (skSeedOf sk))) <$>
        simulateQ (fixed h) (gameTrimmedWithSk programs Q adv sk) := by
  unfold gameTrimmedWWithSk
  rw [simulateQ_bind, map_eq_bind_pure_comp]
  refine bind_congr fun win => ?_
  rw [simulateQ_bind, simulateQ_fixed_liftM', pure_bind, simulateQ_pure]
  rfl

/-- **Deliverable 0, trimmed side, key by key.** -/
theorem footprint_gameTrimmedWWithSk_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes)
    {c : Nat} (hc : c ≤ SEARCH_CAP) (sk : SecretKey) :
    footprint (gameTrimmedWWithSk (progWith sgn) Q adv c sk) ⊆ allDomain sgn Q adv := by
  unfold gameTrimmedWWithSk
  apply footprint_bind_subset_union
  · have hskMem : sk ∈ support (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) :=
      mem_support_liftProb ($ᵗ SecretKey) (by simp)
    exact (footprint_bind_subset (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)
      (gameTrimmedWithSk (progWith sgn) Q adv) sk hskMem).trans
        (footprint_gameTrimmed_subset_allDomain sgn Q adv)
  · intro win
    apply footprint_bind_subset_union
    · exact (footprint_fparM_subset_tailDomain hc sk).trans (tailDomain_subset_allDomain sgn Q adv)
    · intro w; simp

/-- **Deliverable 0, trimmed side.** The trimmed game with the weight only queries `allDomain`. -/
theorem footprint_gameTrimmedW_subset_allDomain (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes)
    {c : Nat} (hc : c ≤ SEARCH_CAP) :
    footprint (gameTrimmedW (progWith sgn) Q adv c) ⊆ allDomain sgn Q adv := by
  rw [gameTrimmedW_eq_bind]
  exact footprint_bind_subset_union _ _ _ (by rw [front_footprint_liftProb]; exact Finset.empty_subset _)
    (footprint_gameTrimmedWWithSk_subset_allDomain sgn Q adv hc)

private theorem footprint_ask_subset (v : CircuitVals) (r : Query) (S : Finset Query) (hr : r ∈ S) :
    footprint (ask v r) ⊆ S := by
  unfold ask
  split
  · simp
  · intro q hq
    have hq' : q ∈ footprint ((liftM (World.query (.inr r)) : OracleComp World (BitVec 256)) >>= pure) := by
      rw [bind_pure]; exact hq
    rcases (mem_footprint_query_inr r _ q).mp hq' with rfl | ⟨x, hx⟩
    · exact hr
    · simp at hx

private theorem footprint_trialV_subset (v : CircuitVals) {j : Nat} (hj : j ≤ 28672) :
    footprint (trialV v j) ⊆ tailDomain := by
  unfold trialV
  refine footprint_bind_subset_union _ _ _
    (footprint_ask_subset _ _ _ (wireH_handle_mem_tailDomain hj _ _)) fun a => ?_
  refine footprint_bind_subset_union _ _ _
    (footprint_ask_subset _ _ _ (wireH_parent_mem_tailDomain _ _)) fun b => ?_
  exact footprint_ask_subset _ _ _ (wireH_root_mem_tailDomain _ _)

private theorem footprint_tailLoop_subset (v : CircuitVals) :
    ∀ n j, j + n ≤ 28673 → footprint (tailLoop v n j) ⊆ tailDomain := by
  intro n
  induction n with
  | zero => intro j _; simp [tailLoop]
  | succ n ih =>
    intro j hj
    simp only [tailLoop]
    refine footprint_bind_subset_union _ _ _ (footprint_trialV_subset v (by omega)) fun y => ?_
    split_ifs
    · simp
    · exact ih (j + 1) (by omega)

/-- The tail only queries `tailDomain` (for `c ≤ SEARCH_CAP`). -/
theorem footprint_tailComp_subset_tailDomain {c : Nat} (hc : c ≤ SEARCH_CAP) (v : CircuitVals) :
    footprint (tailComp c v) ⊆ tailDomain := by
  have hc' : c ≤ 28672 := hc
  unfold tailComp
  split_ifs
  · exact footprint_tailLoop_subset v c 1 (by omega)
  · simp

/-- **Deliverable 0, detached side.** The detached game followed by the tail only queries `allDomain`. -/
theorem footprint_detachedTail_subset_allDomain (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (Q : Nat)
    (adv : Adversary bgs4Sizes) {c : Nat} (hc : c ≤ SEARCH_CAP) :
    footprint (detachedFinal sgn ω Q adv >>= fun st => tailComp c ω.v >>= fun w => pure (st, w)) ⊆
      allDomain sgn Q adv := by
  apply footprint_bind_subset_union _ _ _ (ProjO2.footprint_detachedFinal_subset_allDomain sgn ω Q adv)
  intro st
  apply footprint_bind_subset_union _ _ _
    ((footprint_tailComp_subset_tailDomain hc ω.v).trans (tailDomain_subset_allDomain sgn Q adv))
  intro w; simp

/-! ### 1. Under the full overlay the weight is the planted tail -/

theorem queryTag_wireH_front (l t i h : Nat) (a b : Node) : queryTag (wireH l t i h a b) = TAG_CIRCUIT := by
  rw [wireH, queryTag_wireCircuit]

theorem queryTag_wireH_lt_two (l t i h : Nat) (a b : Node) : queryTag (wireH l t i h a b) < 2 := by
  rw [queryTag_wireH_front]; decide

theorem queryTag_wireH_lt_three (l t i h : Nat) (a b : Node) : queryTag (wireH l t i h a b) < 3 := by
  rw [queryTag_wireH_front]; decide

private theorem prfFrame_eq_none_of_tag (sk : BitVec 128) (q : Query) (ht : queryTag q = TAG_CIRCUIT) :
    prfFrame sk q = none := by
  cases hp : prfFrame sk q with
  | none => rfl
  | some r =>
    exfalso
    have h1 := queryTag_eq_prf_of_prfFrame hp
    rw [ht] at h1
    simp [TAG_CIRCUIT, TAG_PRF] at h1

private theorem prfFrame_wireH_front (sk : BitVec 128) (l t i h : Nat) (a b : Node) :
    prfFrame sk (wireH l t i h a b) = none :=
  prfFrame_eq_none_of_tag sk _ (queryTag_wireH_front l t i h a b)

private theorem tans_eq_getD (v : CircuitVals) (h : Hash) (r : Query) : tans v h r = (canon v r).getD (h r) := by
  unfold tans
  cases canon v r <;> rfl

/-- On a tag-`0` query that is not a PRF frame the full overlay answers as the tail's `ask` does on the base table. -/
theorem fullOverlay_eq_tans {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (r : Query)
    (ht : queryTag r = TAG_CIRCUIT) :
    fullOverlay base ω r = tans ω.v base r := by
  rw [fullOverlay_of_queryTag_lt_two base ω (show queryTag r < 2 by rw [ht]; decide),
    circuitOverlay_eq_canon base _ ω.v r (prfFrame_eq_none_of_tag _ r ht), tans_eq_getD]

/-- On a circuit node query the full overlay answers as the tail's `ask` does on the base table. -/
theorem fullOverlay_wireH_eq_tans {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (l t i h : Nat) (a b : Node) :
    fullOverlay base ω (wireH l t i h a b) = tans ω.v base (wireH l t i h a b) :=
  fullOverlay_eq_tans base ω _ (queryTag_wireH_front l t i h a b)

private theorem l3Sub_root_overlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (n b : Nat)
    (hn : n ≤ htHeight 3) (hb : b < 2 ^ (htHeight 3 - n)) :
    (l3Sub (fullOverlay base ω) (skSeedOf ω.sk) n b).root =
      ω.v.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ n b hn hb) :=
  (eval_buildTreeCacheM_honest (fullOverlay_agrees base ω) ⟨3, by decide⟩ ⟨0, by decide⟩ n hn b hb).1

/-- Under the overlay the search inputs read from the honest tree are the planted spine. -/
theorem canonSpine_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    canonSpine (fullOverlay base ω) (skSeedOf ω.sk) = spineV ω.v := by
  have h1 := l3Sub_root_overlay base ω 5 14 (by decide) (by decide)
  have h2 := l3Sub_root_overlay base ω 5 15 (by decide) (by decide)
  have h3 := l3Sub_root_overlay base ω 6 6 (by decide) (by decide)
  have h4 := l3Sub_root_overlay base ω 7 2 (by decide) (by decide)
  have h5 := l3Sub_root_overlay base ω 8 0 (by decide) (by decide)
  unfold canonSpine
  rw [h1, h2, h3, h4, h5]
  rfl

private theorem trialAt_snd_snd (h : Hash) (kl kr s6 s7 : Node) (c : Nat) :
    (trialAt h kl kr s6 s7 c).2.2 = trialY h kl kr s6 s7 c := rfl

private theorem eval_trialM (h : Hash) (sp : Spine) (j : Nat) :
    evalWithAnswerFn h (trialM sp j) = trialAt h sp.kl sp.kr sp.s6 sp.s7 j := by
  unfold trialM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rfl

private theorem eval_fparM (h : Hash) (c : Nat) (s : BitVec 128) :
    evalWithAnswerFn h (fparM c s) =
      if f7 (merkleNodeOf (trialY h (canonSpine h s).kl (canonSpine h s).kr (canonSpine h s).s6
          (canonSpine h s).s7 0)) = f7 (canonSpine h s).xL
      then evalWithAnswerFn h (failLoop (canonSpine h s) c 1) else false := by
  unfold fparM
  rw [evalWithAnswerFn_bind, spineOf_buildL3CacheM]
  dsimp only
  rw [evalWithAnswerFn_bind, eval_trialM]
  exact (apply_ite (evalWithAnswerFn h) _ _ _).trans (if_congr Iff.rfl rfl rfl)

/-- A table that answers every circuit node query as `tans v base` gives the tail's trial values. -/
private theorem trialY_eq_trialVal (H base : Hash) (v : CircuitVals)
    (hH : ∀ (l t i h : Nat) (a b : Node), H (wireH l t i h a b) = tans v base (wireH l t i h a b)) (j : Nat) :
    trialY H (spineV v).kl (spineV v).kr (spineV v).s6 (spineV v).s7 j = trialVal v base j := by
  unfold trialY trialB trialA trialVal
  rw [hH, hH, hH]

private theorem trialY_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (j : Nat) :
    trialY (fullOverlay base ω) (spineV ω.v).kl (spineV ω.v).kr (spineV ω.v).s6 (spineV ω.v).s7 j =
      trialVal ω.v base j :=
  trialY_eq_trialVal _ base ω.v (fullOverlay_wireH_eq_tans base ω) j

private theorem eval_failLoop_of_trial (H base : Hash) (v : CircuitVals)
    (hT : ∀ j, trialY H (spineV v).kl (spineV v).kr (spineV v).s6 (spineV v).s7 j = trialVal v base j) :
    ∀ n j, evalWithAnswerFn H (failLoop (spineV v) n j) = loopVal v base n j := by
  intro n
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    simp only [failLoop, loopVal]
    rw [evalWithAnswerFn_bind, eval_trialM, trialAt_snd_snd, hT j]
    exact (apply_ite (evalWithAnswerFn H) _ _ _).trans (if_congr Iff.rfl rfl (ih (j + 1)))

private theorem eval_failLoop_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    ∀ n j, evalWithAnswerFn (fullOverlay base ω) (failLoop (spineV ω.v) n j) = loopVal ω.v base n j :=
  eval_failLoop_of_trial _ base ω.v (trialY_fullOverlay base ω)

/-- **Deliverable 2 (deterministic half).** Under the full overlay the honest recomputation of the weight evaluates
    to the planted tail on the base table. -/
theorem eval_fparM_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (c : Nat) :
    evalWithAnswerFn (fullOverlay base ω) (fparM c (skSeedOf ω.sk)) = tailVal c ω.v base := by
  rw [eval_fparM, canonSpine_fullOverlay]
  have hy : trialY (fullOverlay base ω) (spineV ω.v).kl (spineV ω.v).kr (spineV ω.v).s6 (spineV ω.v).s7 0 =
      ω.v.av sXR := by
    have h0 := (trialAt_zero_canon (fullOverlay base ω) (skSeedOf ω.sk)).2.2
    rw [canonSpine_fullOverlay] at h0
    rw [h0]
    exact l3Sub_root_overlay base ω 8 1 (by decide) (by decide)
  rw [hy, eval_failLoop_fullOverlay]
  rfl

/-- **Deliverable 2 (deterministic half), as the tail.** The planted tail on the base table returns the honest
    recomputation of the weight under the overlay. -/
theorem simulateQ_fixed_tailComp_eq_fparM {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (c : Nat) :
    simulateQ (fixed base) (tailComp c ω.v) =
      pure (evalWithAnswerFn (fullOverlay base ω) (fparM c (skSeedOf ω.sk))) := by
  rw [simulateQ_fixed_tailComp, eval_fparM_fullOverlay]

end ShrincsGolfCandidate.Tail7.Security
