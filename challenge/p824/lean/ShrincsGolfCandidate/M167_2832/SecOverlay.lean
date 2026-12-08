-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecPatch

/-!
# `M167_2832` Blind Game Overlay: Finite Domains, `FullSecrets`, `fullOverlay` (`SecOverlay.lean`)

Zero dependency on `Bgs4.Scheme`. Self-contained port of `BlindGame2899/Overlay.lean` onto
`M167_2832`'s wire framing, 144-bit `C = 1` unranked WOTS+C carry shift, and merged `H_wots` input pair.
-/

namespace ShrincsGolfCandidate.M167_2832.SecOverlay

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecPatch
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

theorem M_FTS_lt_pow32 : M_FTS < 2 ^ 32 := by decide

attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt

theorem frame_eq_none_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hp : prfFrame skSeed q = some res) : frame q = none :=
  frame_eq_none_of_queryTag_ne (by rw [queryTag_eq_prf_of_prfFrame hp]; decide)

theorem prfFrame_eq_none_of_frame {skSeed : BitVec 128} {q : Query} {res : Site × List Node}
    (hf : frame q = some res) : prfFrame skSeed q = none := by
  cases hp : prfFrame skSeed q with
  | none => rfl
  | some r =>
    have h1 := queryTag_eq_prf_of_prfFrame hp
    have h0 := queryTag_eq_zero_of_frame hf
    rw [h0] at h1; simp [TAG_CIRCUIT, TAG_PRF] at h1

/-- All ancestor sites of `s` (including `s` itself), defined by well-founded recursion on `labelDepth`. -/
noncomputable def siteAncestors (s : Site) : Finset Site := by
  classical
  exact insert s (((parents s).filterMap Sum.getRight?).toFinset.biUnion fun p =>
    if h : labelDepth (.inr p) < labelDepth (.inr s) then siteAncestors p else ∅)
termination_by labelDepth (.inr s)

theorem mem_siteAncestors_self (s : Site) : s ∈ siteAncestors s := by
  classical
  rw [siteAncestors]
  exact Finset.mem_insert_self _ _

theorem mem_siteAncestors_of_parent {s p : Site} (hp : Sum.inr p ∈ parents s)
    {t : Site} (ht : t ∈ siteAncestors p) : t ∈ siteAncestors s := by
  classical
  rw [siteAncestors]
  apply Finset.mem_insert_of_mem
  rw [Finset.mem_biUnion]
  refine ⟨p, ?_, ?_⟩
  · rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨Sum.inr p, hp, rfl⟩
  · have hlt : labelDepth (.inr p) < labelDepth (.inr s) := labelDepth_parent_lt s hp
    rw [dif_pos hlt]
    exact ht

/-- Finite WOTS leaf set extracted from a query footprint `D`. -/
noncomputable def domWots (D : Finset Query) : Finset WotsLeaf := by
  classical
  exact D.biUnion fun q => match wotsFrame q with | some (w, _, _, _) => {w} | none => ∅

/-- Finite message set extracted from a query footprint `D`. -/
noncomputable def domMsg (D : Finset Query) : Finset Message := by
  classical
  exact D.biUnion fun q =>
    (if queryTag q = TAG_PRF_MSG then {extractMsg36 q} else ∅) ∪
    (match hMsgFrame q with | some (_, msg) => {msg} | none => ∅)

/-- Finite downward-closed site set extracted from a query footprint `D`. -/
noncomputable def domSite (D : Finset Query) : Finset Site := by
  classical
  let s0 : Finset Site :=
    insert topRootSite
      ((D.biUnion fun q => match frame q with | some (s, _) => {s} | none => ∅) ∪
       (domWots D).biUnion fun w => {honestMsgChild w 0, honestMsgChild w 1})
  exact s0.biUnion siteAncestors

/-- Finite seed set extracted from a query footprint `D` and `domSite D`. -/
noncomputable def domSeed (D : Finset Query) : Finset Seed := by
  classical
  exact (D.biUnion fun q => (prfSeedsOfQuery q).toFinset) ∪
    ((domSite D).biUnion fun s => ((parents s).filterMap Sum.getLeft?).toFinset)

theorem mem_domWots_of_wotsFrame {D : Finset Query} {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node}
    (hq : q ∈ D) (hf : wotsFrame q = some (w, c, lt, rt)) : w ∈ domWots D := by
  classical
  unfold domWots
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp [hf]⟩

theorem mem_domMsg_of_prfMsgFrame {D : Finset Query} {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hq : q ∈ D) (hf : prfMsgFrame skPrf q = some msg) : msg ∈ domMsg D := by
  classical
  unfold domMsg
  rw [Finset.mem_biUnion]
  have htag := (queryTag_of_prfMsgFrame hf).1
  have hqeq := wirePrfMsg_of_prfMsgFrame hf
  have hex : extractMsg36 q = msg := by rw [hqeq]; exact extractMsg36_wirePrfMsg skPrf msg
  exact ⟨q, hq, Finset.mem_union_left _ (by simp [htag, hex])⟩

theorem mem_domMsg_of_hMsgFrame {D : Finset Query} {q : Query} {r : RVal} {msg : Message}
    (hq : q ∈ D) (hf : hMsgFrame q = some (r, msg)) : msg ∈ domMsg D := by
  classical
  unfold domMsg
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, Finset.mem_union_right _ (by simp [hf])⟩

theorem mem_domSite_topRootSite (D : Finset Query) : topRootSite ∈ domSite D := by
  classical
  unfold domSite
  rw [Finset.mem_biUnion]
  exact ⟨topRootSite, Finset.mem_insert_self _ _, mem_siteAncestors_self _⟩

theorem mem_domSite_of_frame {D : Finset Query} {q : Query} {s : Site} {xs : List Node}
    (hq : q ∈ D) (hf : frame q = some (s, xs)) : s ∈ domSite D := by
  classical
  unfold domSite
  rw [Finset.mem_biUnion]
  refine ⟨s, Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_), mem_siteAncestors_self _⟩
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp [hf]⟩

/-- Merged `H_wots`: both children of the child tree's root (the planted input pair) are in the domain. -/
theorem mem_domSite_honestMsgChild {D : Finset Query} {w : WotsLeaf} (hw : w ∈ domWots D) (b : Fin 2) :
    honestMsgChild w b ∈ domSite D := by
  classical
  unfold domSite
  rw [Finset.mem_biUnion]
  refine ⟨honestMsgChild w b, Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_), mem_siteAncestors_self _⟩
  rw [Finset.mem_biUnion]
  refine ⟨w, hw, ?_⟩
  fin_cases b <;> simp

theorem mem_domSite_of_parent {D : Finset Query} {s p : Site}
    (hs : s ∈ domSite D) (hp : Sum.inr p ∈ parents s) : p ∈ domSite D := by
  classical
  unfold domSite at hs ⊢
  rw [Finset.mem_biUnion] at hs ⊢
  obtain ⟨r, hr, hsr⟩ := hs
  have htrans : ∀ (a b c : Site), b ∈ siteAncestors a → c ∈ siteAncestors b → c ∈ siteAncestors a := by
    intro a
    induction hn : labelDepth (.inr a) using Nat.strongRecOn generalizing a with
    | ind n ih =>
      intro b c hba hcb
      rw [siteAncestors] at hba
      rcases Finset.mem_insert.mp hba with rfl | hbu
      · exact hcb
      · rw [Finset.mem_biUnion] at hbu
        obtain ⟨u, hu, hbu'⟩ := hbu
        rw [List.mem_toFinset, List.mem_filterMap] at hu
        obtain ⟨lbl, hlbl, hget⟩ := hu
        cases lbl with
        | inl _ => cases hget
        | inr u' =>
          simp only [Sum.getRight?, Option.some.injEq] at hget
          subst u'
          have hlt : labelDepth (.inr u) < labelDepth (.inr a) := labelDepth_parent_lt a hlbl
          rw [dif_pos hlt] at hbu'
          have hcu : c ∈ siteAncestors u := ih (labelDepth (.inr u)) (hn ▸ hlt) u rfl b c hbu' hcb
          exact mem_siteAncestors_of_parent hlbl hcu
  exact ⟨r, hr, htrans r s p hsr (mem_siteAncestors_of_parent hp (mem_siteAncestors_self p))⟩

theorem mem_domSeed_of_prfFrame {D : Finset Query} {skSeed : BitVec 128} {q : Query}
    {s0 : Seed} {os1 : Option Seed} (hq : q ∈ D) (hf : prfFrame skSeed q = some (s0, os1)) :
    s0 ∈ domSeed D ∧ ∀ s1, os1 = some s1 → s1 ∈ domSeed D := by
  classical
  obtain ⟨h0, h1⟩ := prfSeedsOfQuery_mem_of_prfFrame hf
  unfold domSeed
  refine ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr h0⟩),
    fun s1 hs1 => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr (h1 s1 hs1)⟩)⟩

theorem mem_domSeed_of_parent {D : Finset Query} {s : Site} {seed : Seed}
    (hs : s ∈ domSite D) (hp : Sum.inl seed ∈ parents s) : seed ∈ domSeed D := by
  classical
  unfold domSeed
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩)
  rw [List.mem_toFinset, List.mem_filterMap]
  exact ⟨Sum.inl seed, hp, rfl⟩

/-- `Nodup` list orderings extracted from `D` (`listSite D` sorted by decreasing `labelDepth`). -/
noncomputable def listWots (D : Finset Query) : List WotsLeaf := (domWots D).toList
noncomputable def listMsg (D : Finset Query) : List Message := (domMsg D).toList
noncomputable def listSeed (D : Finset Query) : List Seed := (domSeed D).toList
noncomputable def listSite (D : Finset Query) : List Site :=
  (domSite D).toList.mergeSort (fun s1 s2 => decide (labelDepth (.inr s2) ≤ labelDepth (.inr s1)))

theorem listWots_nodup (D : Finset Query) : (listWots D).Nodup := Finset.nodup_toList _
theorem listMsg_nodup (D : Finset Query) : (listMsg D).Nodup := Finset.nodup_toList _
theorem listSeed_nodup (D : Finset Query) : (listSeed D).Nodup := Finset.nodup_toList _

theorem listSite_perm (D : Finset Query) : (listSite D).Perm (domSite D).toList :=
  List.mergeSort_perm _ _

theorem listSite_nodup (D : Finset Query) : (listSite D).Nodup :=
  (listSite_perm D).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_listWots (D : Finset Query) (w : WotsLeaf) : w ∈ listWots D ↔ w ∈ domWots D :=
  Finset.mem_toList
theorem mem_listMsg (D : Finset Query) (m : Message) : m ∈ listMsg D ↔ m ∈ domMsg D :=
  Finset.mem_toList
theorem mem_listSeed (D : Finset Query) (s : Seed) : s ∈ listSeed D ↔ s ∈ domSeed D :=
  Finset.mem_toList
theorem mem_listSite (D : Finset Query) (s : Site) : s ∈ listSite D ↔ s ∈ domSite D := by
  rw [(listSite_perm D).mem_iff, Finset.mem_toList]

theorem listSite_pairwise (D : Finset Query) :
    (listSite D).Pairwise (fun s1 s2 => labelDepth (.inr s2) ≤ labelDepth (.inr s1)) := by
  have hpw := List.pairwise_mergeSort
    (le := fun s1 s2 : Site => decide (labelDepth (.inr s2) ≤ labelDepth (.inr s1)))
    (l := (domSite D).toList)
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
  exact hpw.imp fun h => of_decide_eq_true h

/-- The PK site has no consumers. Reserve its independent answer for the
selected root query; do not program the ordinary root as well. -/
def CircuitVals.withRoot (v : CircuitVals) (z : BitVec 256) : CircuitVals :=
  ⟨v.sv, Function.update v.av topRootSite z⟩

theorem inputs_withRoot (v : CircuitVals) (z : BitVec 256) :
    TopInputs.ofVals (CircuitVals.withRoot v z) = TopInputs.ofVals v := by
  simp only [TopInputs.ofVals, labelNode_inr, CircuitVals.withRoot,
    Function.update_of_ne l3IntervalSite_ne_topRootSite,
    Function.update_of_ne l3Left6Site_ne_topRootSite,
    Function.update_of_ne l3Left7Site_ne_topRootSite,
    Function.update_of_ne (Ne.symm topRootSite_ne_l3Top0Site)]

theorem initial_withRoot (v : CircuitVals) (z : BitVec 256) :
    initialTopRows (CircuitVals.withRoot v z) = initialTopRows v := by
  have hp : (CircuitVals.withRoot v z).av l3ParentSite = v.av l3ParentSite :=
    Function.update_of_ne (Ne.symm topRootSite_ne_l3ParentSite) z v.av
  have hy : (CircuitVals.withRoot v z).av l3Top1Site = v.av l3Top1Site :=
    Function.update_of_ne (Ne.symm topRootSite_ne_l3Top1Site) z v.av
  unfold initialTopRows
  rw [inputs_withRoot, hp, hy]

noncomputable def nonRootSites (D : Finset Query) := (listSite D).filter (· != topRootSite)

theorem mem_nonRootSites (D : Finset Query) (s : Site) :
    s ∈ nonRootSites D ↔ s ∈ listSite D ∧ s ≠ topRootSite := by simp [nonRootSites]

/-- All eagerly planted secret values (symbolic in `mFts`, `mWots` so Lean never unfolds `M_FTS`/`M_WOTS`). -/
structure FullSecrets (mFts mWots : Nat) where
  sk : SecretKey
  v : CircuitVals
  prfMsg : Message → BitVec 256
  wotsRaw : WotsLeaf → Fin mWots → BitVec 256
  top : TopRecord

def FullSecrets.spine {m n : Nat} (ω : FullSecrets m n) : Option L3Spine :=
  match ω.top.outcome with
  | .exhausted => none
  | .found a => some (a.spine (.ofVals ω.v))

/-- Sample all eager secret tables on the finite domain lists of `D` for a fixed `sk`. -/
noncomputable def sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    ProbComp (FullSecrets mFts mWots) := do
  let sv ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let av ← sampleFn (nonRootSites D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let prfMsg ← sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
  let v : CircuitVals := ⟨sv, av⟩
  let top ← sampleTopRecord (.ofVals v) (initialTopRows v)
  let z ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  return { sk, v := CircuitVals.withRoot v z, prfMsg, wotsRaw, top }

theorem sampled_top_valid {m n : Nat} {D : Finset Query} {sk : SecretKey} {ω : FullSecrets m n}
    (hw : ω ∈ support (sampleFullSecretsForSk m n D sk)) : ValidTopRecord ω.v ω.top := by
  simp only [sampleFullSecretsForSk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨sv, _, av, _, salts, _, wots, _, r, hr, z, _, rfl⟩ := hw
  apply validTopRecord_of_support
  rw [inputs_withRoot, initial_withRoot]
  exact hr

/-- Sample `sk ← $ᵗ SecretKey` together with all eager secret tables on `D`. -/
noncomputable def sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    ProbComp (FullSecrets mFts mWots) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  sampleFullSecretsForSk mFts mWots D sk

@[simp] theorem probFailure_sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    Pr[⊥ | sampleFullSecretsForSk mFts mWots D sk] = 0 :=
  VarDecomp.probFailure_probComp _

@[simp] theorem probFailure_sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    Pr[⊥ | sampleFullSecrets mFts mWots D] = 0 :=
  VarDecomp.probFailure_probComp _

/-- Full overlay of `ω : FullSecrets mFts mWots` on top of an arbitrary base hash function `base`
    (`PRF_msg`, `H_wots` search prefixes, `PRF` seeds and canonical circuit sites; `H_msg` is `base`). -/
noncomputable def fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (q : Query) : BitVec 256 := by
  classical
  exact
    match prfMsgFrame (skPrfOf ω.sk) q with
    | some msg => ω.prfMsg msg
    | none =>
      match wotsFrame q with
      | some (w, c, lt, rt) =>
          if h : (lt, rt) = honestMsgPair ω.v w ∧
              inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
            carryShift w.l.val (auth0CarryOf ω.v w)
              (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.1 (htSearchCap_le mWots w.l.val)⟩)
          else base q
      | none => circuitOverlay base (skSeedOf ω.sk) ω.v ω.top q

theorem fullOverlay_of_queryTag_lt_two {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} (ht : queryTag q < 2) :
    fullOverlay base ω q = circuitOverlay base (skSeedOf ω.sk) ω.v ω.top q := by
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases h : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame h).1; simp [TAG_PRF_MSG] at this; omega
  have h4 : wotsFrame q = none := by
    cases h : wotsFrame q with
    | none => rfl
    | some r => have := queryTag_of_wotsFrame h; simp [TAG_H_WOTS] at this; omega
  unfold fullOverlay; rw [h2, h4]

theorem fullOverlay_agrees {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (ok : ValidTopRecord ω.v ω.top) :
    AgreesOnSearch (fullOverlay base ω) (skSeedOf ω.sk) ω.v ω.top := by
  have hag := circuitOverlay_agrees base (skSeedOf ω.sk) ok
  have first (t : Nat) := @fullOverlay_of_queryTag_lt_two mFts mWots base ω
    ((TopInputs.ofVals ω.v).first t)
    (by rw [queryTag_eq_zero_of_frame (frame_topFirst _ _)]; decide)
  have last (p : Node) := @fullOverlay_of_queryTag_lt_two mFts mWots base ω
    ((TopInputs.ofVals ω.v).last p)
    (by rw [queryTag_eq_zero_of_frame (frame_topLast _ _)]; decide)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (topTrialsM_congr _ first last _ _).trans hag.scan,
    ?_, ?_, ?_⟩
  · intro s hn
    have htag : queryTag (canonicalQuery ω.v s) = TAG_CIRCUIT :=
      queryTag_eq_zero_of_frame (frame_siteQuery s _ (List.length_map _))
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [htag]; decide)]
    exact hag.ordinary.site s hn
  · intro pos owner pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [wireBgsPrf, queryTag_wirePrf]; decide)]
    exact hag.ordinary.prfBgsLo pos owner pair
  · intro pos owner pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [wireBgsPrf, queryTag_wirePrf]; decide)]
    exact hag.ordinary.prfBgsHi pos owner pair
  · intro l tree leaf pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [wirePrfHt, queryTag_wirePrf]; decide)]
    exact hag.ordinary.prfHtLo l tree leaf pair
  · intro l tree leaf pair h1
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [wirePrfHt, queryTag_wirePrf]; decide)]
    exact hag.ordinary.prfHtHi l tree leaf pair h1

  · intro t a ha; rw [first]; exact hag.firstRow t a ha
  · intro p a ha; rw [last]; exact hag.lastRow p a ha
  · intro w hw
    rw [fullOverlay_of_queryTag_lt_two base ω
      (by rw [queryTag_eq_zero_of_frame (frame_canonicalQuery _ _ _)]; decide)]
    exact hag.root w hw

theorem fullOverlay_of_prfMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {msg : Message} (h : prfMsgFrame (skPrfOf ω.sk) q = some msg) :
    fullOverlay base ω q = ω.prfMsg msg := by
  unfold fullOverlay; rw [h]

/-- `H_msg` is never planted: the eager overlay answers every `H_msg` query from `base`. -/
theorem fullOverlay_of_hMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    fullOverlay base ω q = base q := by
  have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame h
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hp : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame hp).1; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF_MSG] at this
  have h4 : wotsFrame q = none := by
    cases hw : wotsFrame q with
    | none => rfl
    | some r => have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
  have hp : prfFrame (skSeedOf ω.sk) q = none := by
    cases hp : prfFrame (skSeedOf ω.sk) q with
    | none => rfl
    | some r => have := queryTag_eq_prf_of_prfFrame hp; rw [htag] at this; simp [TAG_H_MSG, TAG_PRF] at this
  have hf : frame q = none := by
    cases hf : frame q with
    | none => rfl
    | some r => have := queryTag_eq_zero_of_frame hf; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
  unfold fullOverlay; rw [h2, h4]; simp only [circuitOverlay, hf, ordinaryCircuitOverlay, hp]

theorem fullOverlay_of_wotsFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node} (h : wotsFrame q = some (w, c, lt, rt)) :
    fullOverlay base ω q =
      letI := Classical.propDecidable
      if hc : (lt, rt) = honestMsgPair ω.v w ∧
          inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
        carryShift w.l.val (auth0CarryOf ω.v w)
          (ω.wotsRaw w ⟨c, lt_of_lt_of_le hc.2.1 (htSearchCap_le mWots w.l.val)⟩)
      else base q := by
  have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame h
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hp : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame hp).1; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF_MSG] at this
  unfold fullOverlay; rw [h2, h]; dsimp only
  by_cases hc : (lt, rt) = honestMsgPair ω.v w ∧
      inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc]

theorem fullOverlay_wirePrfMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    fullOverlay base ω (wirePrfMsg (skPrfOf ω.sk) msg) = ω.prfMsg msg :=
  fullOverlay_of_prfMsgFrame base ω (prfMsgFrame_wirePrfMsg (skPrfOf ω.sk) msg)

theorem fullOverlay_wireHMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (r : RVal) (msg : Message) :
    fullOverlay base ω (wireHMsg r msg) = base (wireHMsg r msg) :=
  fullOverlay_of_hMsgFrame base ω (hMsgFrame_wireHMsg r msg)

theorem fullOverlay_wireHWots {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf)
    (c : Fin (htSearchCap mWots w.l.val))
    (hc : inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c.val) :
    fullOverlay base ω (wireHWots w.l.val w.tree.val w.leaf.val c.val (honestMsgPair ω.v w).1
        (honestMsgPair ω.v w).2) =
      carryShift w.l.val (auth0CarryOf ω.v w)
        (ω.wotsRaw w ⟨c.val, lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)⟩) := by
  have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)) hmWots
  have hf : wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val c.val (honestMsgPair ω.v w).1
      (honestMsgPair ω.v w).2) = some (w, c.val, (honestMsgPair ω.v w).1, (honestMsgPair ω.v w).2) := by
    rw [wotsFrame_wireHWots w, Nat.mod_eq_of_lt hc24]
  rw [fullOverlay_of_wotsFrame base ω hf, dif_pos ⟨rfl, hc⟩]

end ShrincsGolfCandidate.M167_2832.SecOverlay
