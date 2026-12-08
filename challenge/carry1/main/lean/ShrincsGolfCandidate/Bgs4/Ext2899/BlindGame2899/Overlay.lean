import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Patch
import ShrincsGolfCandidate.Carry1.Ranking

/-!
# `S = 2,899 B` blind game, §4c (part 1): finite domains, `FullSecrets`, `fullOverlay` (`BlindGame2899/Overlay.lean`)

EXT-13 port of Wave D's `BlindGame.lean` §4c (domain extraction and the eager overlay). 2,899 B changes:

* `wotsFrame` returns the merged `H_wots` input pair, so `fullOverlay` plants the search prefix of WOTS leaf `w`
  exactly on the queries `wireHWots w … c lt rt` with `(lt, rt) = honestMsgPair ω.v w` (EXT-8's merged input:
  the labels of `honestMsgChild w 0/1`), instead of Wave D's 256-bit root `ω.v.av (honestMsgSite w)`;
* `domSite` contains both `honestMsgChild w b` for `w ∈ domWots D` (`mem_domSite_honestMsgChild`);
* `hMsgFrame` carries the raw 97-bit `R : RVal`.

Derived from the accepted 2,881-byte leader's file of the same path; the layer carry follows the earlier accepted
family's `Overlay.lean` (both from the organizer's Apache 2.0 repository).

Carry1 (after the earlier accepted family's carry design): the planted search prefix of WOTS leaf `w` is the
reference (digit-`0`) decoder's (`decodeHWots0`) on the raw answers `ω.wotsRaw w`, and the planted answers are their
shifts `Carry1.carryShift w.l (topDigitV ω.v w)` to the leaf's target digit; the signer's target search over the
shifted answers is the reference search over the raw ones (`Carry1.firstSome_carryShift`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Carry1 (carryShift decodeTargetC htDigitRadix)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem M_FTS_lt_pow32 : M_FTS < 2 ^ 32 := by decide

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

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

/-- All eagerly planted secret values (parameterized by symbolic search limits `mFts`, `mWots` so Lean's kernel
    never unfolds `M_FTS` or `M_WOTS`). The `H_msg` oracle is NOT planted: the PR retry loop reads the base
    oracle at `R_i = R_0 + i`; only the `PRF_msg` answers (whose low 97 bits `rOfAns` are `R_0`) are secrets. -/
structure FullSecrets (mFts mWots : Nat) where
  sk : SecretKey
  v : CircuitVals
  prfMsg : Message → BitVec 256
  wotsRaw : WotsLeaf → Fin mWots → BitVec 256

/-- Sample all eager secret tables on the finite domain lists of `D` for a fixed `sk`. -/
noncomputable def sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    ProbComp (FullSecrets mFts mWots) := do
  let sv ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let av ← sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let prfMsg ← sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
  return { sk, v := ⟨sv, av⟩, prfMsg, wotsRaw }

/-- Sample `sk ← $ᵗ SecretKey` together with all eager secret tables on `D`. -/
noncomputable def sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    ProbComp (FullSecrets mFts mWots) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  sampleFullSecretsForSk mFts mWots D sk

@[simp] theorem probFailure_sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    Pr[⊥ | sampleFullSecretsForSk mFts mWots D sk] = 0 := by
  simp [sampleFullSecretsForSk]

@[simp] theorem probFailure_sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    Pr[⊥ | sampleFullSecrets mFts mWots D] = 0 := by
  simp [sampleFullSecrets]

/-- Gate carry: an `H_msg` answer read in the circuit's gate-target coordinates (an involution, `gateRelabelV_invol`). -/
noncomputable def gateRelabelV (v : CircuitVals) (x : BitVec 256) : BitVec 256 :=
  gateXor (gateTgtV v ⟨(extractPos x).toNat, (extractPos x).isLt⟩) x

theorem gateRelabelV_invol (v : CircuitVals) (x : BitVec 256) : gateRelabelV v (gateRelabelV v x) = x := by
  unfold gateRelabelV
  have hp : (⟨(extractPos (gateXor (gateTgtV v ⟨(extractPos x).toNat, (extractPos x).isLt⟩) x)).toNat,
      (extractPos (gateXor (gateTgtV v ⟨(extractPos x).toNat, (extractPos x).isLt⟩) x)).isLt⟩ :
        Fin (2 ^ H_TOTAL)) = ⟨(extractPos x).toNat, (extractPos x).isLt⟩ :=
    Fin.ext (by rw [extractPos_gateXor])
  rw [hp, gateXor_gateXor]

theorem decodeHMsgV_gateRelabelV (v : CircuitVals) (x : BitVec 256) :
    decodeHMsgV v (gateRelabelV v x) = decodeHMsg x := by
  show decodeHMsg (gateRelabelV v (gateRelabelV v x)) = decodeHMsg x
  rw [gateRelabelV_invol]

private theorem hMsgFrame_none_of_tag {q : Query} (h : queryTag q ≠ TAG_H_MSG) : hMsgFrame q = none := by
  cases hm : hMsgFrame q with
  | none => rfl
  | some r => exact absurd (queryTag_of_hMsgFrame hm) h

/-! #### Carry1: the target decoder over shifted answers is the reference decoder (`Carry1/HWots.lean` at the
concrete ranking, `Carry1/Ranking.lean`) -/

theorem topDigitV_lt (v : CircuitVals) (w : WotsLeaf) : topDigitV v w < htDigitRadix w.l.val :=
  Carry1.nodeDigit_lt w.l.isLt _

theorem decodeTargetC_carryShift {l c : Nat} (hc : c < htDigitRadix l) (y : BitVec 256) :
    decodeTargetC l c (carryShift l c y) = decodeHWots0 l y := by
  have h := Carry1.decodeTarget_carryShift Carry1.wotsRanking (l := l) (c := c)
    (by rw [Carry1.carryT_eq_htDigitRadix]; exact hc) y
  rw [Carry1.decodeTarget_wotsRanking, Carry1.decodeRef_wotsRanking] at h
  exact h

/-- Inverse shift (the earlier accepted family's `decodeHWotsTarget_eq_decodeHWots0_symm`): the target decoder on
    any answer is the reference decoder on its inverse shift. -/
theorem decodeTargetC_eq_decodeHWots0_symm {l c : Nat} (hc : c < htDigitRadix l) (y : BitVec 256) :
    decodeTargetC l c y = decodeHWots0 l ((carryShift l c).symm y) := by
  rw [← decodeTargetC_carryShift hc ((carryShift l c).symm y), Equiv.apply_symm_apply]

theorem inSearchPrefix_carryShiftC {l c : Nat} (hc : c < htDigitRadix l) (k : Nat)
    (raw : Fin k → BitVec 256) (j : Nat) :
    inSearchPrefix (decodeTargetC l c) k (fun i => carryShift l c (raw i)) j ↔
      inSearchPrefix (decodeHWots0 l) k raw j := by
  have e1 : Carry1.decodeTarget Carry1.wotsRanking l c = decodeTargetC l c :=
    funext (Carry1.decodeTarget_wotsRanking l c)
  have e2 : Carry1.decodeRef Carry1.wotsRanking l = decodeHWots0 l :=
    funext (Carry1.decodeRef_wotsRanking l)
  rw [← e1, ← e2]
  exact Carry1.inSearchPrefix_carryShift Carry1.wotsRanking (by rw [Carry1.carryT_eq_htDigitRadix]; exact hc) k raw j

theorem firstSome_carryShiftC {l c : Nat} (hc : c < htDigitRadix l) (k : Nat) (raw : Fin k → BitVec 256) :
    firstSome (decodeTargetC l c) k (fun i => carryShift l c (raw i)) = firstSome (decodeHWots0 l) k raw := by
  have e1 : Carry1.decodeTarget Carry1.wotsRanking l c = decodeTargetC l c :=
    funext (Carry1.decodeTarget_wotsRanking l c)
  have e2 : Carry1.decodeRef Carry1.wotsRanking l = decodeHWots0 l :=
    funext (Carry1.decodeRef_wotsRanking l)
  rw [← e1, ← e2]
  exact Carry1.firstSome_carryShift Carry1.wotsRanking (by rw [Carry1.carryT_eq_htDigitRadix]; exact hc) k raw

/-- Full overlay of `ω : FullSecrets mFts mWots` on top of an arbitrary base hash function `base`
    (`PRF_msg`, `H_wots` search prefixes, `PRF` seeds and canonical circuit sites; gate carry: `H_msg` is `base`
    read in the circuit's gate-target coordinates, `gateRelabelV ω.v`). -/
noncomputable def fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (q : Query) : BitVec 256 := by
  classical
  exact
    match hMsgFrame q with
    | some _ => gateRelabelV ω.v (base q)
    | none =>
    match prfMsgFrame (skPrfOf ω.sk) q with
    | some msg => ω.prfMsg msg
    | none =>
      match wotsFrame q with
      | some (w, c, lt, rt) =>
          if h : (lt, rt) = honestMsgPair ω.v w ∧
              inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
            carryShift w.l.val (topDigitV ω.v w)
              (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.1 (htSearchCap_le mWots w.l.val)⟩)
          else base q
      | none => circuitOverlay base (skSeedOf ω.sk) ω.v q

theorem fullOverlay_of_queryTag_lt_two {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} (ht : queryTag q < 2) :
    fullOverlay base ω q = circuitOverlay base (skSeedOf ω.sk) ω.v q := by
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases h : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame h).1; simp [TAG_PRF_MSG] at this; omega
  have h4 : wotsFrame q = none := by
    cases h : wotsFrame q with
    | none => rfl
    | some r => have := queryTag_of_wotsFrame h; simp [TAG_H_WOTS] at this; omega
  have h3 : hMsgFrame q = none := hMsgFrame_none_of_tag (by simp [TAG_H_MSG]; omega)
  unfold fullOverlay; rw [h3, h2, h4]

theorem fullOverlay_agrees {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := by
  have hag := circuitOverlay_agrees base (skSeedOf ω.sk) ω.v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pos layer owner pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsLo pos layer owner pair
  · intro pos layer owner pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsHi pos layer owner pair
  · intro l tree leaf pair
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtLo l tree leaf pair
  · intro l tree leaf pair h1
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtHi l tree leaf pair h1
  · intro s
    have htag : queryTag (canonicalQuery ω.v s) = TAG_CIRCUIT :=
      queryTag_eq_zero_of_frame (frame_siteQuery s _ (List.length_map _))
    rw [fullOverlay_of_queryTag_lt_two base ω (by rw [htag]; decide)]
    exact hag.site s

theorem fullOverlay_of_prfMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {msg : Message} (h : prfMsgFrame (skPrfOf ω.sk) q = some msg) :
    fullOverlay base ω q = ω.prfMsg msg := by
  have h3 : hMsgFrame q = none := hMsgFrame_none_of_tag (by
    rw [(queryTag_of_prfMsgFrame h).1]; simp [TAG_PRF_MSG, TAG_H_MSG])
  unfold fullOverlay; rw [h3, h]

/-- `H_msg` is never planted: the eager overlay answers every `H_msg` query by `base` in gate-target coordinates. -/
theorem fullOverlay_of_hMsgFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    fullOverlay base ω q = gateRelabelV ω.v (base q) := by
  unfold fullOverlay; rw [h]

/-- The overlay reads `base` only at the queried point. -/
theorem fullOverlay_congr_base {mFts mWots : Nat} {base1 base2 : Hash} (ω : FullSecrets mFts mWots) {q : Query}
    (hb : base1 q = base2 q) : fullOverlay base1 ω q = fullOverlay base2 ω q := by
  unfold fullOverlay circuitOverlay
  simp only [hb]

theorem fullOverlay_of_wotsFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node} (h : wotsFrame q = some (w, c, lt, rt)) :
    fullOverlay base ω q =
      letI := Classical.propDecidable
      if hc : (lt, rt) = honestMsgPair ω.v w ∧
          inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
        carryShift w.l.val (topDigitV ω.v w)
          (ω.wotsRaw w ⟨c, lt_of_lt_of_le hc.2.1 (htSearchCap_le mWots w.l.val)⟩)
      else base q := by
  have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame h
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hp : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some m => have := (queryTag_of_prfMsgFrame hp).1; rw [htag] at this; simp [TAG_H_WOTS, TAG_PRF_MSG] at this
  have h3 : hMsgFrame q = none := hMsgFrame_none_of_tag (by rw [htag]; simp [TAG_H_WOTS, TAG_H_MSG])
  unfold fullOverlay; rw [h3, h2, h]; dsimp only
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
    fullOverlay base ω (wireHMsg r msg) = gateRelabelV ω.v (base (wireHMsg r msg)) :=
  fullOverlay_of_hMsgFrame base ω (hMsgFrame_wireHMsg r msg)

/-- Gate carry: the signer-side decode of an overlay `H_msg` answer is the fixed decode of `base`'s answer. -/
theorem decodeHMsgV_fullOverlay_wireHMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (r : RVal) (msg : Message) :
    decodeHMsgV ω.v (fullOverlay base ω (wireHMsg r msg)) = decodeHMsg (base (wireHMsg r msg)) := by
  rw [fullOverlay_wireHMsg, decodeHMsgV_gateRelabelV]

theorem fullOverlay_wireHWots {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf)
    (c : Fin (htSearchCap mWots w.l.val))
    (hc : inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c.val) :
    fullOverlay base ω (wireHWots w.l.val w.tree.val w.leaf.val c.val (honestMsgPair ω.v w).1
        (honestMsgPair ω.v w).2) =
      carryShift w.l.val (topDigitV ω.v w)
        (ω.wotsRaw w ⟨c.val, lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)⟩) := by
  have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)) hmWots
  have hf : wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val c.val (honestMsgPair ω.v w).1
      (honestMsgPair ω.v w).2) = some (w, c.val, (honestMsgPair ω.v w).1, (honestMsgPair ω.v w).2) := by
    rw [wotsFrame_wireHWots w, Nat.mod_eq_of_lt hc24]
  rw [fullOverlay_of_wotsFrame base ω hf, dif_pos ⟨rfl, hc⟩]

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.decodeTargetC_carryShift
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.decodeTargetC_eq_decodeHWots0_symm
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.firstSome_carryShiftC
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.inSearchPrefix_carryShiftC
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.fullOverlay_wireHWots
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.fullOverlay_agrees
