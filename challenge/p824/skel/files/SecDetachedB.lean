import ShrincsGolfCandidate.M167_2832.SecDetachedA
import ShrincsGolfCandidate.M167_2832.SecSignSecrets
import ShrincsGolfCandidate.M167_2832.SecExtract

/-!
# `M167_2832` Detached Game, Part B: State, Steps, Footprint, and Invariants (`SecDetachedB.lean`)

The message search consults the public top carry, salt and normalized WOTS tapes.
Only a returned signature opens a lower record. A Case-2 input is tested with
the disclosure history at that query.
-/

namespace ShrincsGolfCandidate.M167_2832.SecDetached

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest hiding canonicalParsedSigZ
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] encodeCompactSig SecHonest.canonicalParsedSigZ searchPadM padNonzeroM

/-! ### 1. Signed-leaf map, `SignedConsistent`, and `BadHalfCasc` monotonicity -/

theorem knownList_mono_sub {H1 H2 : List BgsChoice} (hsub : ∀ b ∈ H1, b ∈ H2) :
    ∀ (r : OccOwner.Rounds) (ow : OccOwner.Owner), KnownList H1 r ow → KnownList H2 r ow := sorry

theorem halfCasc2_mono {H1 H2 : List BgsChoice} (hsub : ∀ b ∈ H1, b ∈ H2) (hh : HalfCasc2 H1) :
    HalfCasc2 H2 := sorry

theorem badHalfCasc_mono {sd1 sd2 : List GoodDigest} (hsub : ∀ gd ∈ sd1, gd ∈ sd2)
    (h : BadHalfCasc sd1) : BadHalfCasc sd2 := sorry

/-- Update the WOTS signed-leaf map on all `4` layers along global position `pos`. -/
def updateSw4 (sw : WotsLeaf → Option (Nat × WotsDigits)) (pos : Fin (2 ^ H_TOTAL))
    (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) : WotsLeaf → Option (Nat × WotsDigits) :=
  fun w => if w = wotsLeafOfPos w.l pos then some (ctrs w.l, cws w.l) else sw w

theorem updateSw4_apply_layer (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) (l : Fin D_LAYERS) :
    updateSw4 sw pos ctrs cws (wotsLeafOfPos l pos) = some (ctrs l, cws l) := sorry

theorem updateSw4_apply_of_ne (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) {w : WotsLeaf}
    (hne : ∀ l : Fin D_LAYERS, w ≠ wotsLeafOfPos l pos) :
    updateSw4 sw pos ctrs cws w = sw w := sorry

theorem updateSw4_mono_some {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {pos : Fin (2 ^ H_TOTAL)} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l))
    {w : WotsLeaf} {p : Nat × WotsDigits} (hw : sw w = some p) :
    updateSw4 sw pos ctrs cws w = some p := sorry

theorem signedConsistent_empty : SignedConsistent [] (fun _ => none) := sorry

theorem signedConsistent_updateSw4 {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some p → p = (ctrs l, cws l))
    (hval : ∀ l : Fin D_LAYERS, wotsValidX l.val (cws l)) :
    SignedConsistent (gd :: sd) (updateSw4 sw (htPosToFin gd.htPos) ctrs cws) := sorry

theorem firstSome_eq_of_inSearchPrefix_some {β : Type} (dec : BitVec 256 → Option β)
    (M : Nat) (raw : Fin M → BitVec 256) (c : Nat) (b : β)
    (hpref : inSearchPrefix dec M raw c) (hdec : dec (raw ⟨c, hpref.1⟩) = some b) :
    firstSome dec M raw = some (c, b) := sorry

/-- Only this record is public before the first signature. -/
abbrev detTopKey : TreeKey := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩

/-! ### 2. Honest `H_msg` line search on planted secrets -/

noncomputable def honestRunHash {α : Type} : OracleComp HashSpec α → OracleComp World (α × List Query) :=
  OracleComp.construct
    (fun a => pure (a, []))
    (fun q _ recur =>
      (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
        recur y >>= fun p => pure (p.1, q :: p.2))

theorem honestRunHash_pure {α : Type} (a : α) : honestRunHash (pure a) = pure (a, []) := sorry

theorem honestRunHash_query {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    honestRunHash ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) =
      (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
        honestRunHash (k y) >>= fun p => pure (p.1, q :: p.2) := sorry

theorem simulateQ_fixed_honestRunHash {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (honestRunHash p) = pure (evalWithAnswerFn h p, queriedOn h p) := sorry

/-- Argument order used by the detached signing game and its projection. -/
noncomputable abbrev RecordLast.canonicalParsedSigZ (v : CircuitVals) (gd : GoodDigest)
    (cws : Fin D_LAYERS → WotsDigits) (r : RVal) (ctrs : Fin D_LAYERS → Nat) (f : PadRecords) :=
  SecHonest.canonicalParsedSigZ v f gd cws r ctrs

open RecordLast (canonicalParsedSigZ)

noncomputable def plantedSig {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (j : Nat)
    (gd : GoodDigest) : Option CompactSig :=
  let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
  match plantedWots ω ⟨0, by decide⟩ pos, plantedWots ω ⟨1, by decide⟩ pos,
      plantedWots ω ⟨2, by decide⟩ pos, plantedWots ω ⟨3, by decide⟩ pos with
  | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
      some (encodeCompactSig (canonicalParsedSigZ ω.v gd ![cw0, cw1, cw2, cw3]
        (rAt (rOfAns (ω.prfMsg msg)) j) ![c0, c1, c2, c3] ω.record))
  | _, _, _, _ => none

noncomputable abbrev plantedSigZ {m n : Nat} (ω : FullSecrets m n) := plantedSig ω

theorem trialFromSecrets_eq_plantedSig {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecretsZ base ω msg i =
      match decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
      | none => none
      | some gd => plantedSig ω msg i gd := sorry

theorem plantedSig_isSome_iff {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (j : Nat)
    (gd : GoodDigest) :
    (plantedSig ω msg j gd).isSome = true ↔
      ∀ l : Fin D_LAYERS, (plantedWots ω l (htPosToFin gd.htPos)).isSome = true := sorry

theorem plantedSigZ_isSome_iff {m n : Nat} (ω : FullSecrets m n) (msg : Message) (j : Nat)
    (gd : GoodDigest) :
    (plantedSigZ ω msg j gd).isSome = true ↔
      ∀ l, (plantedWots ω l (htPosToFin gd.htPos)).isSome = true := sorry

/-- This test precedes construction of any opening bytes. -/
noncomputable def trialReadyZ {m n : Nat} (ω : FullSecrets m n) (gd : GoodDigest) : Bool :=
  let p := htPosToFin gd.htPos
  (plantedWots ω ⟨0, by decide⟩ p).isSome &&
    ((plantedWots ω ⟨1, by decide⟩ p).isSome &&
      ((plantedWots ω ⟨2, by decide⟩ p).isSome && (plantedWots ω ⟨3, by decide⟩ p).isSome))

private theorem ready_eq {m n : Nat} (ω : FullSecrets m n) (msg : Message) (j : Nat) (gd : GoodDigest) :
    trialReadyZ ω gd = (plantedSig ω msg j gd).isSome := sorry

/-- The plain signer's `H_msg` line search on the planted secrets (pure `H_msg` queries). -/
noncomputable def prSearch {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, i =>
      (liftM (OracleSpec.query (spec := HashSpec) (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) :
          OracleComp HashSpec _) >>= fun ans =>
        match decodeHMsgTarget (l3CarryWith ω.v ω.spine) ans with
        | none => prSearch ω msg fuel (i + 1)
        | some gd =>
            if trialReadyZ ω gd then pure (some (i, gd)) else prSearch ω msg fuel (i + 1)

noncomputable abbrev prSearchZ {m n : Nat} (ω : FullSecrets m n) := prSearch ω

private theorem prSearch_step {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (fuel i : Nat) :
    prSearch ω msg (fuel + 1) i =
      (liftM (OracleSpec.query (spec := HashSpec) (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) :
          OracleComp HashSpec _) >>= fun ans =>
        match decodeHMsgTarget (l3CarryWith ω.v ω.spine) ans with
        | none => prSearch ω msg fuel (i + 1)
        | some gd =>
            if trialReadyZ ω gd then pure (some (i, gd)) else prSearch ω msg fuel (i + 1) := sorry

/-- Equality of the public carry function. No lower outcome is tested. -/
def SameTopSelector {m n : Nat} (ω η : FullSecrets m n) : Prop :=
  l3CarryWith ω.v ω.spine = l3CarryWith η.v η.spine

theorem prSearch_congr_before_reveal {mFts mWots : Nat} {ω η : FullSecrets mFts mWots}
    (htop : SameTopSelector ω η) (hsalt : ω.prfMsg = η.prfMsg) (htapes : ω.wotsRaw = η.wotsRaw)
    (m : Message) (n i : Nat) : prSearchZ ω m n i = prSearchZ η m n i := sorry

theorem prSearch_succ {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (fuel i : Nat) :
    prSearch ω msg (fuel + 1) i =
      (liftM (OracleSpec.query (spec := HashSpec) (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) :
          OracleComp HashSpec _) >>= fun ans =>
        match decodeHMsgTarget (l3CarryWith ω.v ω.spine) ans with
        | none => prSearch ω msg fuel (i + 1)
        | some gd =>
            if (plantedSig ω msg i gd).isSome then pure (some (i, gd)) else prSearch ω msg fuel (i + 1) := sorry

theorem signLoopFromSecrets_eq_prSearch {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    ∀ fuel i, signLoopFromSecrets base ω msg fuel i =
      (evalWithAnswerFn base (prSearch ω msg fuel i)).bind (fun p => plantedSig ω msg p.1 p.2) := sorry

theorem prSearch_some {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i j gd, evalWithAnswerFn base (prSearch ω msg fuel i) = some (j, gd) →
      i ≤ j ∧ j < i + fuel ∧ (∀ k, i ≤ k → k < j → trialFromSecretsZ base ω msg k = none) ∧
        decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) j) msg)) = some gd ∧
        (plantedSig ω msg j gd).isSome = true := sorry

/-- On a failed preamble, neither a signing request nor its fixed simulation
reads a message row. Every request on a successful key uses the same carry. -/
noncomputable def signSearch {m n : Nat} (ω : FullSecrets m n) (msg : Message) :
    OracleComp HashSpec (Option (Nat × GoodDigest)) :=
  match (ω.record detTopKey).outcome with
  | .exhausted => pure none
  | .found _ => prSearch ω msg M_FTS 0

theorem signFromSecrets_eq_signSearch {m n : Nat} (base : Hash) (ω : FullSecrets m n) (msg : Message) :
    signFromSecretsZ base ω msg =
      (evalWithAnswerFn base (signSearch ω msg)).bind (fun p => plantedSig ω msg p.1 p.2) := sorry

/-! ### 3. Detached state, allowed answers, causal `badNowSafe`, bad events -/

structure DetState where
  sd : List GoodDigest
  sw : WotsLeaf → Option (Nat × WotsDigits)
  sigPt : Message → Option RVal
  log : SigningLog M167Sizes
  seenCase2 : List Query
  honestH : List Query
  badNow : Bool
  badNowSafe : Bool
  tag3 : List (RVal × Message × Option GoodDigest)
  tag4Ans : List (WotsLeaf × BitVec 256)

def initDetState : DetState :=
  { sd := [], sw := fun _ => none, sigPt := fun _ => none, log := [],
    seenCase2 := [], honestH := [], badNow := false, badNowSafe := false,
    tag3 := [], tag4Ans := [] }

/-- Causal sync invariant: as long as `¬ BadHalfCasc st.sd`, `badNow = badNowSafe`. -/
def SafeSync (st : DetState) : Prop := ¬ BadHalfCasc st.sd → st.badNow = st.badNowSafe

theorem safeSync_init : SafeSync initDetState := sorry

/-- Only a returned digest can enlarge the set of open physical keys. -/
theorem opened_return_iff (sd : List GoodDigest) (gd : GoodDigest) (k : TreeKey) :
    opened (gd :: sd) k ↔ opened sd k ∨ htTree k.1.val gd.posNat = k.2.val := sorry

/-- Only reachable physical packed prefixes participate. -/
abbrev activePad (k : TreeKey) : Prop :=
  padEnabled k.1.val = true ∧ ∃ p : HTPos, htTree k.1.val (htPosToNat p) = k.2.val

/-- This classification depends only on the frame, never on a record. -/
inductive PadSiteCase (s : Site) where
  | column (k : TreeKey) (ha : activePad k) (j : Fin (padJoins k.1.val)) (hs : s = colSite k j)
  | root (k : TreeKey) (ha : activePad k) (hs : s = rootSite k)
  | ordinary (nc : ∀ k, activePad k → ∀ j, s ≠ colSite k j)
             (nr : ∀ k, activePad k → s ≠ rootSite k)

noncomputable def padSiteCase (s : Site) : PadSiteCase s := by
  classical
  by_cases hc : ∃ k : TreeKey, activePad k ∧ ∃ j, s = colSite k j
  · exact .column hc.choose hc.choose_spec.1 hc.choose_spec.2.choose hc.choose_spec.2.choose_spec
  · by_cases hr : ∃ k : TreeKey, activePad k ∧ s = rootSite k
    · exact .root hr.choose hr.choose_spec.1 hr.choose_spec.2
    · exact .ordinary (fun k ha j he => hc ⟨k, ha, j, he⟩) (fun k ha he => hr ⟨k, ha, he⟩)

/-- Lower virtual roots always use the total pair. Top exhaustion plants no PK. -/
def rootPlanted {k : TreeKey} (r : PadRecord k) : Prop :=
  k.1.val ≠ 3 ∨ ∃ w, r.outcome = .found w

noncomputable def framedRow {m n : Nat} (ω : FullSecrets m n) (q : Query) (s : Site)
    (xs : List Node) : Option (BitVec 256) := by
  classical
  exact match padSiteCase s with
  | .column k _ _ _ => recordReplay (ω.record k) q
  | .root k _ _ =>
      if rootPlanted (ω.record k) ∧ xs = (parents s).map (openingLabel ω.v ω.record)
      then some (ω.v.av s) else none
  | .ordinary _ _ =>
      if xs = (parents s).map (labelNode ω.v) then some (ω.v.av s) else none

theorem fullOverlay_framedRow {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs)) :
    fullOverlayZ base ω q = (framedRow ω q s xs).getD (base q) := sorry

/-- Test visibility before asking whether this complete input was tried. -/
def frameOpen (st : DetState) (s : Site) : Prop :=
  match padSiteCase s with
  | .column k _ _ _ | .root k _ _ => opened st.sd k
  | .ordinary _ _ => ∀ u ∈ parents s, DisclosedZ st.sd st.sw u

noncomputable def allowedAns {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    Option (BitVec 256) := by
  classical
  exact
    match frame q with
    | some (s, xs) => if frameOpen st s then framedRow ω q s xs else none
    | none =>
      match wotsFrame q with
      | some (w, c, lt, rt) =>
          if (st.sw w).isSome then
            if h : (lt, rt) = selMsgPairZ ω.v ω.record w ∧
                inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
                  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
              some (carryShift w.l.val (auth0CarryOf ω.v w)
                (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.1 (htSearchCap_le mWots w.l.val)⟩))
            else none
          else none
      | none => none

noncomputable abbrev allowedAnsZ {m n : Nat} (ω : FullSecrets m n) := allowedAns ω

/-- Ordinary Case-2 input check. -/
def UndisclosedParentsMatch (v : CircuitVals) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ DisclosedZ sd sw u) ∧
  ∀ (i : Nat) (u : Label), (parents s)[i]? = some u → ¬ DisclosedZ sd sw u → xs[i]? = some (labelNode v u)

/-- At a column this replaces the ordinary parent hit, including for zero.
There is still just one authentic output target at the physical site. -/
def badInputZ {m n : Nat} (ω : FullSecrets m n) (st : DetState)
    (q : Query) (s : Site) (xs : List Node) : Prop :=
  match padSiteCase s with
  | .column k _ _ _ => ¬ opened st.sd k ∧ (recordReplay (ω.record k) q).isSome = true
  | .root k _ _ => ¬ opened st.sd k ∧ xs = (parents s).map (openingLabel ω.v ω.record)
  | .ordinary _ _ => UndisclosedParentsMatch ω.v st.sd st.sw s xs

/-- Record a Case-2 query `q` with answer `y` (first occurrence only).
    Updates both `badNow` and causal `badNowSafe` (gated by `¬ BadHalfCasc st.sd`). -/
noncomputable def recordBadDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (q : Query) (y : BitVec 256) : DetState := by
  classical
  exact
    if q ∈ st.seenCase2 then st
    else
      let st0 := { st with seenCase2 := q :: st.seenCase2 }
      let safe : Bool := !decide (BadHalfCasc st.sd)
      match frame q with
      | some (s, xs) =>
          let hit : Bool := decide (badInputZ ω st q s xs) || decide (matchesOpeningSiteZ ω.v ω.record s y)
          { st0 with badNow := st.badNow || hit, badNowSafe := st.badNowSafe || (safe && hit) }
      | none =>
        if queryTag q = TAG_PRF then
          let hit : Bool := decide (extractSkSeed q = skSeedOf ω.sk)
          { st0 with badNow := st.badNow || hit, badNowSafe := st.badNowSafe || (safe && hit) }
        else if queryTag q = TAG_PRF_MSG then
          let hit : Bool := decide (extractSkPrf q = skPrfOf ω.sk)
          { st0 with badNow := st.badNow || hit, badNowSafe := st.badNowSafe || (safe && hit) }
        else
          match hMsgFrame q with
          | some (r, m) => { st0 with tag3 := (r, m, decodeHMsgTarget (l3CarryWith ω.v ω.spine) y) :: st.tag3 }
          | none =>
            match wotsFrame q with
            | some (w, _, lt, rt) =>
                let hit : Bool := decide (st.sw w = none ∧ (lt, rt) = selMsgPairZ ω.v ω.record w)
                { st0 with
                  badNow := st.badNow || hit
                  badNowSafe := st.badNowSafe || (safe && hit)
                  tag4Ans := (w, (carryShift w.l.val (auth0CarryOf ω.v w)).symm y) :: st.tag4Ans }
            | none => st0

/-- True-coverage `H_msg` bad entry (`bgsCoveredList (histAt st.sd gd.posNat) gd.bgs`). -/
noncomputable def hmsgBadEntry (st : DetState) (e : RVal × Message × Option GoodDigest) : Bool := by
  classical
  exact
    match e.2.2 with
    | some gd => decide (bgsCoveredList (histAt st.sd gd.posNat) gd.bgs ∧ st.sigPt e.2.1 ≠ some e.1)
    | none => false

/-- Final bad predicate of the detached game. -/
noncomputable def finalBad (st : DetState) : Bool :=
  st.badNow ||
  st.tag3.any (hmsgBadEntry st) ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeHWots0 p.1.l.val p.2 = some cw0)
    | none => false)

/-- Pure signing tail for `signPlain`: computes both the signature and updated state directly from `found`. -/
noncomputable def signFromFound {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) : Option CompactSig × DetState :=
  match found with
  | none => (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some (j, gd) =>
    let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
    match plantedWots ω ⟨0, by decide⟩ pos, plantedWots ω ⟨1, by decide⟩ pos,
        plantedWots ω ⟨2, by decide⟩ pos, plantedWots ω ⟨3, by decide⟩ pos with
    | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
        let sig := encodeCompactSig (canonicalParsedSigZ ω.v gd ![cw0, cw1, cw2, cw3]
          (rAt (rOfAns (ω.prfMsg msg)) j) ![c0, c1, c2, c3] ω.record)
        (some sig, { st with
          sd := gd :: st.sd
          sw := updateSw4 st.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
          sigPt := Function.update st.sigPt msg (some (rAt (rOfAns (ω.prfMsg msg)) j))
          log := st.log ++ [⟨msg, some sig⟩] })
    | _, _, _, _ => (none, { st with log := st.log ++ [⟨msg, none⟩] })

theorem signFromFound_fst {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) :
    (signFromFound ω st msg found).1 = found.bind (fun p => plantedSig ω msg p.1 p.2) := sorry

theorem signFromFound_log {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) :
    (signFromFound ω st msg found).2.log = st.log ++ [⟨msg, (signFromFound ω st msg found).1⟩] := sorry

/-- A failed response is logged, but does not disclose a tree, a WOTS word,
or a signed randomizer. This holds even for arbitrary ghost completions. -/
theorem signFromFound_none_history {m n : Nat} (ω : FullSecrets m n) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) (h : (signFromFound ω st msg found).1 = none) :
    (signFromFound ω st msg found).2 = { st with log := st.log ++ [⟨msg, none⟩] } := sorry

theorem signFromFound_badNow {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (msg : Message) (found : Option (Nat × GoodDigest)) :
    (signFromFound ω st msg found).2.badNow = st.badNow ∧
    (signFromFound ω st msg found).2.badNowSafe = st.badNowSafe := sorry

theorem signFromFound_safeSync {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (msg : Message) (found : Option (Nat × GoodDigest)) (hs : SafeSync st) :
    SafeSync (signFromFound ω st msg found).2 := sorry

/-- **Detached signing step** (pure `H_msg` line search — ZERO `overlayRun`!). -/
noncomputable def signStepDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (msg : Message) : OracleComp World (Option CompactSig × DetState) :=
  honestRunHash (signSearch ω msg) >>= fun p =>
    pure (signFromFound ω { st with honestH := p.2 ++ st.honestH } msg p.1)

noncomputable def signStepDetFixed {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) (msg : Message) : Option CompactSig × DetState :=
  signFromFound ω { st with honestH := queriedOn base (signSearch ω msg) ++ st.honestH } msg
    (evalWithAnswerFn base (signSearch ω msg))

theorem simulateQ_fixed_signStepDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) (msg : Message) :
    simulateQ (fixed base) (signStepDet ω st msg) = pure (signStepDetFixed ω base st msg) := sorry

theorem signStepDetFixed_fst_ghost {m n : Nat} (ω : FullSecrets m n) (base : Hash)
    (st : DetState) (msg : Message) :
    (signStepDetFixed ω base st msg).1 = signFromSecretsZ base ω msg := sorry

theorem signStepDetFixed_log_ghost {m n : Nat} (ω : FullSecrets m n) (base : Hash)
    (st : DetState) (msg : Message) :
    (signStepDetFixed ω base st msg).2.log = st.log ++ [⟨msg, signFromSecretsZ base ω msg⟩] := sorry

theorem signStepDetFixed_fst (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) (msg : Message)
    (hv : ValidForest ω.v ω.record) (hg : SecHonest.PadGood ω.record) :
    (signStepDetFixed ω base st msg).1 = evalWithAnswerFn (fullOverlayZ base ω) (signPlain (ω.sk, msg)) := sorry

theorem signStepDetFixed_log (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) (msg : Message)
    (hv : ValidForest ω.v ω.record) (hg : SecHonest.PadGood ω.record) :
    (signStepDetFixed ω base st msg).2.log =
      st.log ++ [⟨msg, evalWithAnswerFn (fullOverlayZ base ω) (signPlain (ω.sk, msg))⟩] := sorry

/-! ### 4. Queries, interaction, detached game, and footprint -/

noncomputable def detachedQuery {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    OracleComp World (BitVec 256 × DetState) :=
  match allowedAns ω st q with
  | some ans => pure (ans, st)
  | none => do
      let y ← (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))
      pure (y, recordBadDet ω st q y)

/-- No new random draw or bad flag on a searched-row replay, at any time in
the signing history. This is pointwise even for a miss shared by several tweaks. -/
theorem detachedQuery_cachedSearch {m n : Nat} (ω : FullSecrets m n) (st : DetState)
    {q : Query} {s : Site} {xs : List Node} {y : BitVec 256} (hf : frame q = some (s,xs))
    {k : TreeKey} {ha : activePad k} {j : Fin (padJoins k.1.val)} {hs : s = colSite k j}
    (col : padSiteCase s = .column k ha j hs) (ho : opened st.sd k)
    (seen : recordReplay (ω.record k) q = some y) : detachedQuery ω st q = pure (y,st) := sorry

noncomputable def detachedRunHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp HashSpec α → DetState → OracleComp World (α × DetState) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st =>
      detachedQuery ω st q >>= fun p => recur p.1 p.2)

noncomputable def detachedInteract {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp (World + SigningSpec M167Sizes) α → Nat → Nat → DetState →
    OracleComp World (Option (α × Nat) × DetState) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQuery ω st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else signStepDet ω st msg >>= fun p => recur p.1 (rem - 1) (srem - 1) p.2)

theorem detachedInteract_pure {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (a : α) (rem srem : Nat) (st : DetState) :
    detachedInteract ω (pure a) rem srem st = pure (some (a, rem), st) := sorry

theorem detachedInteract_query {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (q : (World + SigningSpec M167Sizes).Domain)
    (k : (World + SigningSpec M167Sizes).Range q → OracleComp (World + SigningSpec M167Sizes) α)
    (rem srem : Nat) (st : DetState) :
    detachedInteract ω ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) q) :
        OracleComp (World + SigningSpec M167Sizes) _) >>= k) rem srem st =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract ω (k x) rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQuery ω st hq >>= fun p => detachedInteract ω (k p.1) (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else signStepDet ω st msg >>= fun p =>
            detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2 := sorry

/-- The detached continuation after a successful structural build. -/
noncomputable def detachedFinalWin {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (Q : Nat)
    (adv : Adversary M167Sizes) : OracleComp World DetState := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteract ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure st1
      else
        let (_, st2) ← detachedRunHash ω
          (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

/-- A failed keygen never calls the adversary or the final verifier. -/
noncomputable def detachedFinal {m n : Nat} (ω : FullSecrets m n) (Q : Nat)
    (adv : Adversary M167Sizes) : OracleComp World DetState :=
  match (ω.record detTopKey).outcome with
  | .exhausted => pure initDetState
  | .found _ => detachedFinalWin ω Q adv

/-- The detached game returning `finalBad`. -/
noncomputable def detachedGame {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (Q : Nat)
    (adv : Adversary M167Sizes) : OracleComp World Bool :=
  finalBad <$> detachedFinal ω Q adv

theorem footprint_bind_subset_union {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := sorry

private theorem footprint_cut_mono {α : Type} (p : OracleComp HashSpec α) :
    ∀ {r1 r2 : Nat}, r1 ≤ r2 →
      footprint (liftM (cut (fun _ => 1) p r1) : OracleComp World _) ⊆
      footprint (liftM (cut (fun _ => 1) p r2) : OracleComp World _) := sorry

private theorem footprint_detachedRunHash_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp HashSpec α) :
    ∀ st, footprint (detachedRunHash ω p st) ⊆ footprint (liftM p : OracleComp World α) := sorry

private theorem footprint_honestRunHash_prSearch {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i, footprint (honestRunHash (prSearch ω msg fuel i)) ⊆ hmsgDomain := sorry

private theorem detachedInteract_rem_le {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st r, r ∈ support (detachedInteract ω p rem srem st) →
      ∀ a remAfter, r.1 = some (a, remAfter) → remAfter ≤ rem := sorry

private theorem footprint_detachedInteract_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, footprint (detachedInteract ω p rem srem st) ⊆ interactFootprint p rem ∪ hmsgDomain := sorry

private theorem footprint_bind_subset_support {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x ∈ support p, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := sorry

private theorem footprint_detachedFinalWin_subset_allDomain {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (detachedFinalWin ω Q adv) ⊆ allDomain Q adv := sorry

theorem footprint_detachedFinal_subset_allDomain {m n : Nat} (ω : FullSecrets m n) (Q : Nat)
    (adv : Adversary M167Sizes) : footprint (detachedFinal ω Q adv) ⊆ allDomain Q adv := sorry

theorem footprint_detachedGame_subset_allDomain {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (detachedGame ω Q adv) ⊆ allDomain Q adv := sorry

noncomputable abbrev detachedGameZ {m n : Nat} (ω : FullSecrets m n) := detachedGame ω

/-! ### 5. Invariants & single-step lemmas -/

theorem frame_none_of_hMsgFrame' {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    frame q = none := sorry

theorem wotsFrame_none_of_hMsgFrame' {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    wotsFrame q = none := sorry

theorem allowedAns_of_hMsgFrame {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) : allowedAns ω st q = none := sorry

theorem allowedAns_eq_fullOverlay {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) {q : Query} {ans : BitVec 256} (hal : allowedAns ω st q = some ans) :
    fullOverlayZ base ω q = ans := sorry

theorem allowedAnsZ_eq_fullOverlay {m n : Nat} (ω : FullSecrets m n) (base : Hash)
    (st : DetState) {q : Query} {ans : BitVec 256} (hal : allowedAnsZ ω st q = some ans) :
    fullOverlayZ base ω q = ans := sorry

theorem allowedAns_congr {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    {st1 st2 : DetState} (hsd : st1.sd = st2.sd) (hsw : st1.sw = st2.sw) (q : Query) :
    allowedAns ω st1 q = allowedAns ω st2 q := sorry

/-- Raw agreement is only required at visible coordinates. The independent
master key halves are not part of this condition. -/
def RawAgreeZ (P : Label → Prop) (v v' : CircuitVals) : Prop :=
  (∀ s, P (.inl s) → v.sv s = v'.sv s) ∧ (∀ s, P (.inr s) → v.av s = v'.av s)

private theorem label_of_rawAgree {P : Label → Prop} {v v' : CircuitVals}
    (hv : RawAgreeZ P v v') {u : Label} (hu : P u) : labelNode v u = labelNode v' u := sorry

set_option linter.constructorNameAsVariable false in
theorem frameOpen_parents {st : DetState} (hc : SignedConsistent st.sd st.sw) {s : Site}
    (ho : frameOpen st s) : ∀ u ∈ parents s, DisclosedZ st.sd st.sw u := sorry

private theorem opening_of_rawAgree {m n : Nat} {ω η : FullSecrets m n} {st : DetState}
    (hc : SignedConsistent st.sd st.sw) (hv : RawAgreeZ (DisclosedZ st.sd st.sw) ω.v η.v)
    (hr : ∀ k, opened st.sd k → ω.record k = η.record k)
    {u : Label} (hu : DisclosedZ st.sd st.sw u) :
    openingLabel ω.v ω.record u = openingLabel η.v η.record u := sorry

private theorem disclosed_honestMsgChild_of_signed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    {w : WotsLeaf} (hw : (sw w).isSome) (b : Fin 2) :
    DisclosedZ sd sw (.inr (honestMsgChild w b)) := sorry

private theorem disclosed_auth0Site_of_signed {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {w : WotsLeaf} (hw : (sw w).isSome) :
    DisclosedZ sd sw (.inr (auth0Site w)) := sorry


/-- At a changed half the signed WOTS leaf is the owner of this exact physical
child. At ordinary labels the single-coordinate raw agreement is sufficient. -/
private theorem opening_signed_child {m n : Nat} {ω η : FullSecrets m n} {st : DetState}
    (hc : SignedConsistent st.sd st.sw) (hv : RawAgreeZ (DisclosedZ st.sd st.sw) ω.v η.v)
    (hr : ∀ k, opened st.sd k → ω.record k = η.record k)
    {w : WotsLeaf} (signed : (st.sw w).isSome = true) (b : Fin 2) :
    openingLabel ω.v ω.record (.inr (honestMsgChild w b)) =
      openingLabel η.v η.record (.inr (honestMsgChild w b)) := sorry

/-- Completions agreeing on the visible raw coordinates, the open records
(including the top) and WOTS tapes make the same Case-1/Case-2 choice and
return the same Case-1 word. No good-forest or no-bad assumption. -/
theorem allowedAnsZ_congr {m n : Nat} {ω η : FullSecrets m n} {st : DetState}
    (hc : SignedConsistent st.sd st.sw) (hv : RawAgreeZ (DisclosedZ st.sd st.sw) ω.v η.v)
    (hr : ∀ k, opened st.sd k → ω.record k = η.record k)
    (hw : ω.wotsRaw = η.wotsRaw) (q : Query) : allowedAnsZ ω st q = allowedAnsZ η st q := sorry

private theorem undisclosedParentsMatch_of_canonical {v : CircuitVals} {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {s : Site} {xs : List Node}
    (hxs : xs = (parents s).map (labelNode v)) (hnot : ¬ ∀ u ∈ parents s, DisclosedZ sd sw u) :
    UndisclosedParentsMatch v sd sw s xs := sorry

private theorem framedRow_none_of_uncovered {m n : Nat} (ω : FullSecrets m n) (st : DetState)
    {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs))
    (no : allowedAns ω st q = none) (clean : ¬ badInputZ ω st q s xs) : framedRow ω q s xs = none := sorry

structure DetInv (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hswRaw : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    firstSome (decodeHWots0 w.l.val) (htSearchCap M_WOTS w.l.val)
      (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) = some (ctr0, cw0)
  hsig : ∀ m r, st.sigPt m = some r →
    ∃ sig', st.log.Contains m sig' ∧ signFromSecretsZ base ω m = some sig' ∧
      ∃ j, (∀ k < j, trialFromSecretsZ base ω m k = none) ∧ (trialFromSecretsZ base ω m j).isSome = true ∧
        r = rAt (rOfAns (ω.prfMsg m)) j

def BadInv (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) : Prop :=
  st.badNow = false → ∀ q ∈ st.seenCase2,
    fullOverlayZ base ω q = base q ∧
    (∀ s xs, frame q = some (s, xs) → ¬ matchesOpeningSiteZ ω.v ω.record s (base q)) ∧
    (∀ r m, hMsgFrame q = some (r, m) → (r, m, decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base q)) ∈ st.tag3) ∧
    (∀ w c lt rt, wotsFrame q = some (w, c, lt, rt) → (w, (carryShift w.l.val (auth0CarryOf ω.v w)).symm (base q)) ∈ st.tag4Ans)

theorem detInv_init (ω : FullSecrets M_FTS M_WOTS) (base : Hash) : DetInv ω base initDetState := sorry

theorem badInv_init (ω : FullSecrets M_FTS M_WOTS) (base : Hash) : BadInv ω base initDetState := sorry

theorem detInv_of_eq {ω : FullSecrets M_FTS M_WOTS} {base : Hash} {st st' : DetState} (hdi : DetInv ω base st)
    (hsd : st'.sd = st.sd) (hsw : st'.sw = st.sw) (hsp : st'.sigPt = st.sigPt) (hlg : st'.log = st.log) :
    DetInv ω base st' := sorry

theorem badInv_of_eq {ω : FullSecrets M_FTS M_WOTS} {base : Hash} {st st' : DetState} (hbi : BadInv ω base st)
    (hs : st'.seenCase2 = st.seenCase2) (h3 : st'.tag3 = st.tag3) (h4 : st'.tag4Ans = st.tag4Ans)
    (hb : st'.badNow = false → st.badNow = false) : BadInv ω base st' := sorry

theorem recordBadDet_safeSync {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (q : Query) (y : BitVec 256) (hs : SafeSync st) : SafeSync (recordBadDet ω st q y) := sorry

theorem recordBadDet_step (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState)
    (hbi : BadInv ω base st) (q : Query) (hnone : allowedAns ω st q = none) :
    let st' := recordBadDet ω st q (base q)
    (st'.badNow = false → st.badNow = false ∧ fullOverlayZ base ω q = base q) ∧
    BadInv ω base st' ∧
    st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.sigPt = st.sigPt ∧ st'.log = st.log ∧
    st'.honestH = st.honestH := sorry

theorem recordBadDet_badNow_mono {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256) (h : st.badNow = true) :
    (recordBadDet ω st q y).badNow = true := sorry

theorem recordBadDet_badNow_false {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256)
    (h : (recordBadDet ω st q y).badNow = false) : st.badNow = false := sorry

theorem recordBadDet_seen {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256) :
    (∀ x ∈ st.seenCase2, x ∈ (recordBadDet ω st q y).seenCase2) ∧
    q ∈ (recordBadDet ω st q y).seenCase2 ∧
    (recordBadDet ω st q y).honestH = st.honestH := sorry

theorem signFromFound_fields {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) :
    let st' := (signFromFound ω st msg found).2
    st'.seenCase2 = st.seenCase2 ∧ st'.tag3 = st.tag3 ∧ st'.tag4Ans = st.tag4Ans ∧ st'.honestH = st.honestH ∧
      (st'.badNow = false → st.badNow = false) := sorry

private theorem log_contains_mono {log : SigningLog M167Sizes} (x : SigningLog M167Sizes) {m : Message}
    {s' : CompactSig} (h : log.Contains m s') : (log ++ x).Contains m s' := sorry

theorem detInv_signStepDetFixed (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState)
    (hdi : DetInv ω base st) (hbi : BadInv ω base st) (msg : Message) :
    DetInv ω base (signStepDetFixed ω base st msg).2 ∧ BadInv ω base (signStepDetFixed ω base st msg).2 := sorry

/-! ### 6. Deterministic hash runs (`evalDetHash`) -/

noncomputable def evalDetHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) :
    OracleComp HashSpec α → DetState → α × DetState :=
  OracleComp.construct
    (fun a st => (a, st))
    (fun q _ recur st =>
      match allowedAns ω st q with
      | some ans => recur ans st
      | none => recur (base q) (recordBadDet ω st q (base q)))

theorem simulateQ_fixed_detachedRunHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp HashSpec α) (st : DetState) :
    simulateQ (fixed base) (detachedRunHash ω p st) = pure (evalDetHash ω base p st) := sorry

theorem evalDetHash_query_bind {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (st : DetState) :
    evalDetHash ω base ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      match allowedAns ω st q with
      | some ans => evalDetHash ω base (k ans) st
      | none => evalDetHash ω base (k (base q)) (recordBadDet ω st q (base q)) := sorry

theorem evalDetHash_mono {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, (∀ x ∈ st.seenCase2, x ∈ (evalDetHash ω base p st).2.seenCase2) ∧
      (evalDetHash ω base p st).2.honestH = st.honestH ∧
      ((evalDetHash ω base p st).2.badNow = false → st.badNow = false) := sorry

theorem evalDetHash_spec {α : Type} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, DetInv ω base st → BadInv ω base st →
      let r := evalDetHash ω base p st
      DetInv ω base r.2 ∧ BadInv ω base r.2 ∧
      r.2.sd = st.sd ∧ r.2.sw = st.sw ∧ r.2.sigPt = st.sigPt ∧ r.2.log = st.log ∧
      r.2.honestH = st.honestH ∧
      (r.2.badNow = false →
        r.1 = evalWithAnswerFn (fullOverlayZ base ω) p ∧
        ∀ q ∈ queriedOn (fullOverlayZ base ω) p,
          allowedAns ω st q = some (fullOverlayZ base ω q) ∨ q ∈ r.2.seenCase2) := sorry

end ShrincsGolfCandidate.M167_2832.SecDetached
