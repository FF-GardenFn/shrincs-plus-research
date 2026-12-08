import ShrincsGolfCandidate.M167_2832.SecPadOverlay
import ShrincsGolfCandidate.M167_2832.SecHonest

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

theorem M_FTS_lt_pow32 : M_FTS < 2 ^ 32 := sorry

attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt

theorem frame_eq_none_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hp : prfFrame skSeed q = some res) : frame q = none := sorry

theorem prfFrame_eq_none_of_frame {skSeed : BitVec 128} {q : Query} {res : Site × List Node}
    (hf : frame q = some res) : prfFrame skSeed q = none := sorry

/-- All ancestor sites of `s` (including `s` itself), defined by well-founded recursion on `labelDepth`. -/
noncomputable def siteAncestors (s : Site) : Finset Site := by
  classical
  exact insert s (((parents s).filterMap Sum.getRight?).toFinset.biUnion fun p =>
    if h : labelDepth (.inr p) < labelDepth (.inr s) then siteAncestors p else ∅)
termination_by labelDepth (.inr s)

theorem mem_siteAncestors_self (s : Site) : s ∈ siteAncestors s := sorry

theorem mem_siteAncestors_of_parent {s p : Site} (hp : Sum.inr p ∈ parents s)
    {t : Site} (ht : t ∈ siteAncestors p) : t ∈ siteAncestors s := sorry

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
    (hq : q ∈ D) (hf : wotsFrame q = some (w, c, lt, rt)) : w ∈ domWots D := sorry

theorem mem_domMsg_of_prfMsgFrame {D : Finset Query} {skPrf : BitVec 128} {q : Query} {msg : Message}
    (hq : q ∈ D) (hf : prfMsgFrame skPrf q = some msg) : msg ∈ domMsg D := sorry

theorem mem_domMsg_of_hMsgFrame {D : Finset Query} {q : Query} {r : RVal} {msg : Message}
    (hq : q ∈ D) (hf : hMsgFrame q = some (r, msg)) : msg ∈ domMsg D := sorry

theorem mem_domSite_topRootSite (D : Finset Query) : topRootSite ∈ domSite D := sorry

theorem mem_domSite_of_frame {D : Finset Query} {q : Query} {s : Site} {xs : List Node}
    (hq : q ∈ D) (hf : frame q = some (s, xs)) : s ∈ domSite D := sorry

/-- Merged `H_wots`: both children of the child tree's root (the planted input pair) are in the domain. -/
theorem mem_domSite_honestMsgChild {D : Finset Query} {w : WotsLeaf} (hw : w ∈ domWots D) (b : Fin 2) :
    honestMsgChild w b ∈ domSite D := sorry

theorem mem_domSite_of_parent {D : Finset Query} {s p : Site}
    (hs : s ∈ domSite D) (hp : Sum.inr p ∈ parents s) : p ∈ domSite D := sorry

theorem mem_domSeed_of_prfFrame {D : Finset Query} {skSeed : BitVec 128} {q : Query}
    {s0 : Seed} {os1 : Option Seed} (hq : q ∈ D) (hf : prfFrame skSeed q = some (s0, os1)) :
    s0 ∈ domSeed D ∧ ∀ s1, os1 = some s1 → s1 ∈ domSeed D := sorry

theorem mem_domSeed_of_parent {D : Finset Query} {s : Site} {seed : Seed}
    (hs : s ∈ domSite D) (hp : Sum.inl seed ∈ parents s) : seed ∈ domSeed D := sorry

/-- `Nodup` list orderings extracted from `D` (`listSite D` sorted by decreasing `labelDepth`). -/
noncomputable def listWots (D : Finset Query) : List WotsLeaf := (domWots D).toList
noncomputable def listMsg (D : Finset Query) : List Message := (domMsg D).toList
noncomputable def listSeed (D : Finset Query) : List Seed := (domSeed D).toList
noncomputable def listSite (D : Finset Query) : List Site :=
  (domSite D).toList.mergeSort (fun s1 s2 => decide (labelDepth (.inr s2) ≤ labelDepth (.inr s1)))

theorem listWots_nodup (D : Finset Query) : (listWots D).Nodup := sorry
theorem listMsg_nodup (D : Finset Query) : (listMsg D).Nodup := sorry
theorem listSeed_nodup (D : Finset Query) : (listSeed D).Nodup := sorry

theorem listSite_perm (D : Finset Query) : (listSite D).Perm (domSite D).toList := sorry

theorem listSite_nodup (D : Finset Query) : (listSite D).Nodup := sorry

theorem mem_listWots (D : Finset Query) (w : WotsLeaf) : w ∈ listWots D ↔ w ∈ domWots D := sorry
theorem mem_listMsg (D : Finset Query) (m : Message) : m ∈ listMsg D ↔ m ∈ domMsg D := sorry
theorem mem_listSeed (D : Finset Query) (s : Seed) : s ∈ listSeed D ↔ s ∈ domSeed D := sorry
theorem mem_listSite (D : Finset Query) (s : Site) : s ∈ listSite D ↔ s ∈ domSite D := sorry

theorem listSite_pairwise (D : Finset Query) :
    (listSite D).Pairwise (fun s1 s2 => labelDepth (.inr s2) ≤ labelDepth (.inr s1)) := sorry

/-- All circuit coordinates have a representative in the enlarged game domain.
Closure of game and pad-test footprints is a separate property of that domain. -/
structure ContainsRepsZ (D : Finset Query) : Prop where
  site : ∀ s, s ∈ listSite D
  seed : ∀ s, s ∈ listSeed D
  wots : ∀ w, w ∈ listWots D
  msg : ∀ m, m ∈ listMsg D

noncomputable def nonRootSites (D : Finset Query) : List Site := (listSite D).filter (fun s => !(reserved s))
noncomputable def rootSites (D : Finset Query) : List Site := (listSite D).filter reserved

theorem mem_nonRootSites (D : Finset Query) (s : Site) :
    s ∈ nonRootSites D ↔ s ∈ listSite D ∧ reserved s = false := sorry

theorem mem_rootSites (D : Finset Query) (s : Site) :
    s ∈ rootSites D ↔ s ∈ listSite D ∧ reserved s = true := sorry

/-- One chronological stopped record per physical key. Roots are raw circuit
coordinates; neither a second PK nor a second lower full-root word is stored. -/
structure FullSecrets (mFts mWots : Nat) where
  sk : SecretKey
  v : CircuitVals
  prfMsg : Message → BitVec 256
  wotsRaw : WotsLeaf → Fin mWots → BitVec 256
  record : (k : TreeKey) → PadRecord k

abbrev FullSecretsZ := FullSecrets

abbrev FullSecrets.f {m n : Nat} (ω : FullSecrets m n) : ForestZ := ω.record
abbrev FullSecrets.top {m n : Nat} (ω : FullSecrets m n) : PadRecord ⟨3,0⟩ := ω.record ⟨3,0⟩

def FullSecrets.spine {m n : Nat} (ω : FullSecrets m n) : Option (PadSpine 3) :=
  match ω.top.outcome with | .exhausted => none | .found w => some w

/-- Conditional on the ordinary raw words, the forest draws independently at
distinct physical keys. The salt and normalized WOTS draws do not inspect it. -/
noncomputable def sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    ProbComp (FullSecrets mFts mWots) := do
  let prfMsg ← sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let sv ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let av ← sampleFn (nonRootSites D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let v : CircuitVals := ⟨sv,av⟩
  let f ← sampleForest v
  let z ← rootDraw (rootSites D)
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec mWots)
  return { sk, v := CircuitVals.withRoots v z, prfMsg, wotsRaw, record := f }

noncomputable abbrev sampleFullSecretsForSkZ := sampleFullSecretsForSk

theorem sampled_forest_valid {m n : Nat} {D : Finset Query} {sk : SecretKey} {ω : FullSecrets m n}
    (hw : ω ∈ support (sampleFullSecretsForSkZ m n D sk)) : ValidForest ω.v ω.f := sorry

noncomputable def sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    ProbComp (FullSecrets mFts mWots) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  sampleFullSecretsForSk mFts mWots D sk

@[simp] theorem probFailure_sampleFullSecretsForSk (mFts mWots : Nat) (D : Finset Query) (sk : SecretKey) :
    Pr[⊥ | sampleFullSecretsForSk mFts mWots D sk] = 0 := sorry

@[simp] theorem probFailure_sampleFullSecrets (mFts mWots : Nat) (D : Finset Query) :
    Pr[⊥ | sampleFullSecrets mFts mWots D] = 0 := sorry

/-- Only tags two and four are programmed here. In particular the underlying
hash may be passed to the structural overlay's agreement theorem unchanged. -/
noncomputable def tapesOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (q : Query) : BitVec 256 := by
  classical exact
    match prfMsgFrame (skPrfOf ω.sk) q with
    | some m => ω.prfMsg m
    | none => match wotsFrame q with
      | some (w,c,lt,rt) =>
        if h : (lt,rt) = selMsgPairZ ω.v ω.f w ∧
            inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
              (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
          carryShift w.l.val (auth0CarryOf ω.v w)
            (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.1 (htSearchCap_le mWots w.l.val)⟩)
        else base q
      | none => base q

noncomputable def fullOverlay {m n : Nat} (base : Hash) (ω : FullSecrets m n) : Hash :=
  circuitOverlay (tapesOverlay base ω) (skSeedOf ω.sk) ω.v ω.f

noncomputable abbrev fullOverlayZ {m n : Nat} := @fullOverlay m n

private theorem tapesOverlay_of_lt_two {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} (ht : queryTag q < 2) : tapesOverlay base ω q = base q := sorry

theorem fullOverlay_of_queryTag_lt_two {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} (ht : queryTag q < 2) :
    fullOverlay base ω q = circuitOverlay base (skSeedOf ω.sk) ω.v ω.f q := sorry

theorem fullOverlay_agrees {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    (hv : ValidForest ω.v ω.f) : AgreesOnSearchZ (fullOverlay base ω) (skSeedOf ω.sk) ω.v ω.f := sorry

theorem fullOverlayZ_agrees {m n : Nat} (base : Hash) (ω : FullSecretsZ m n)
    (hv : ValidForest ω.v ω.f) : AgreesOnSearchZ (fullOverlayZ base ω) (skSeedOf ω.sk) ω.v ω.f := sorry

theorem fullOverlayZ_of_search_frame {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} {s : Site} {xs : List Node} {b : TreeKey}
    (hf : frame q = some (s,xs)) (hs : padRole s = some (.inl b)) :
    fullOverlayZ base ω q = (recordReplay (ω.record b) q).getD (base q) := sorry

/-- This index uses the packed physical prefix, including its gaps. -/
def recordKeyAt (l : Fin D_LAYERS) (p : HTPos) : TreeKey :=
  ⟨l, ⟨htTree l.val (htPosToNat p), htTree_lt_pow l.isLt (htPosToNat_lt p)⟩⟩

private def digestAt (p : HTPos) : GoodDigest :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, 0, fun _ => 0, 0, 0, fun _ => 0, 0⟩

/-- Replay identifies the two *predicates*, before taking probabilities.
Both implications use the same reachable forest; neither assumes success. -/
theorem padGoodH_fullOverlay_iff {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    (hv : ValidForest ω.v ω.f) :
    Scheme.PadGood (fullOverlayZ base ω) ω.sk ↔ SecHonest.PadGood ω.f := sorry

theorem fullOverlay_of_aux {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} (ht : 2 ≤ queryTag q) : fullOverlay base ω q = tapesOverlay base ω q := sorry

theorem fullOverlay_of_prfMsgFrame {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} {msg : Message} (h : prfMsgFrame (skPrfOf ω.sk) q = some msg) :
    fullOverlay base ω q = ω.prfMsg msg := sorry

theorem fullOverlay_of_hMsgFrame {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    fullOverlay base ω q = base q := sorry

theorem fullOverlay_of_wotsFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node} (h : wotsFrame q = some (w, c, lt, rt)) :
    fullOverlay base ω q =
      letI := Classical.propDecidable
      if hc : (lt, rt) = selMsgPairZ ω.v ω.f w ∧
          inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
        carryShift w.l.val (auth0CarryOf ω.v w)
          (ω.wotsRaw w ⟨c, lt_of_lt_of_le hc.2.1 (htSearchCap_le mWots w.l.val)⟩)
      else base q := sorry

theorem fullOverlayZ_of_wotsFrame {mFts mWots : Nat} (base : Hash) (ω : FullSecretsZ mFts mWots)
    {q : Query} {w : WotsLeaf} {c : Nat} {lt rt : Node} (h : wotsFrame q = some (w, c, lt, rt)) :
    fullOverlayZ base ω q =
      letI := Classical.propDecidable
      if hc : (lt, rt) = selMsgPairZ ω.v ω.f w ∧
          inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
            (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
        carryShift w.l.val (auth0CarryOf ω.v w)
          (ω.wotsRaw w ⟨c, lt_of_lt_of_le hc.2.1 (htSearchCap_le mWots w.l.val)⟩)
      else base q := sorry

theorem fullOverlay_wirePrfMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    fullOverlay base ω (wirePrfMsg (skPrfOf ω.sk) msg) = ω.prfMsg msg := sorry

theorem fullOverlay_wireHMsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (r : RVal) (msg : Message) :
    fullOverlay base ω (wireHMsg r msg) = base (wireHMsg r msg) := sorry

theorem fullOverlay_wireHWots {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf)
    (c : Fin (htSearchCap mWots w.l.val))
    (hc : inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c.val) :
    fullOverlay base ω (wireHWots w.l.val w.tree.val w.leaf.val c.val (selMsgPairZ ω.v ω.f w).1
        (selMsgPairZ ω.v ω.f w).2) =
      carryShift w.l.val (auth0CarryOf ω.v w)
        (ω.wotsRaw w ⟨c.val, lt_of_lt_of_le c.isLt (htSearchCap_le mWots w.l.val)⟩) := sorry

end ShrincsGolfCandidate.M167_2832.SecOverlay
