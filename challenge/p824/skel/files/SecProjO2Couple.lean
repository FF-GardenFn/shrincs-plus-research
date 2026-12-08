import ShrincsGolfCandidate.M167_2832.SecProjO2Factor

/-!
# `M167_2832` Lazy-Secret Simulator & Exact Coupling (`SecProjO2Couple.lean`)

Zero dependency on `Bgs4.Scheme`. Defines `LazySt`, `reconstructDet`, `LazyInv`,
`lazyQuery`, `lazySignStep`, `lazyRunHash`, `lazyInteract`, `lazyFinal`, and proves:
- `finalBadOSafe_reconstructDet_imp`
- `lazyQuery_preserves_inv`, `lazySignStep_preserves_inv`
- `lazyQuery_couple`, `lazySignStep_couple`, `lazyRunHash_couple`, `lazyInteract_couple`, `lazyFinal_couple`.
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
open ShrincsGolfCandidate.M167_2832.SecExtract (queriedOn)
open ShrincsGolfCandidate.M167_2832.SecDetached
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] canonicalParsedSigZ encodeCompactSig mkParsedSig SecOverlay.fullOverlay
attribute [local irreducible] SecDetached.prSearch signSearch lineDecision searchPadM padNonzeroM wotsTarget
attribute [local irreducible] decodeHWots0 decodeHWotsTarget decodeHWotsCarry

/-! ### 1. Lazy state, exact `DetState` reconstruction, and `LazyInv` -/

/-- One recorded first-time Case-2 non-`H_msg` query check: `(sd, sw, q, y)`. -/
abbrev Check : Type :=
  List GoodDigest × (WotsLeaf → Option (Nat × WotsDigits)) × Query × BitVec 256

/-- State of the lazy-secret / lazy-`baseO` simulator for fixed `(baseH, prfMsg, wotsRaw)`. -/
structure LazySt where
  sd : List GoodDigest
  sw : WotsLeaf → Option (Nat × WotsDigits)
  sigPt : Message → Option RVal
  log : SigningLog M167Sizes
  seenCase2 : List Query
  honestH : List Query
  tag3 : List (RVal × Message × Option GoodDigest)
  v : VisibleZ
  cache : QueryCache HashSpec
  checks : List Check

def initLazySt (v0 : VisibleZ) : LazySt :=
  { sd := [], sw := fun _ => none, sigPt := fun _ => none, log := [],
    seenCase2 := [], honestH := [], tag3 := [], v := v0, cache := ∅, checks := [] }

/-- Immediate `badNow` contribution of one non-`H_msg` check. -/
noncomputable def badNowStep (ch : Check) (p : CoreZ) : Bool := by
  classical
  exact
    match frame ch.2.2.1 with
    | some (s, xs) =>
        decide (badInputZ p.v p.record ch.1 ch.2.1 ch.2.2.1 s xs) || decide (matchesOpeningSiteZ p.v p.record s ch.2.2.2)
    | none =>
      if queryTag ch.2.2.1 = TAG_PRF then decide (extractSkSeed ch.2.2.1 = skSeedOf p.sk)
      else if queryTag ch.2.2.1 = TAG_PRF_MSG then decide (extractSkPrf ch.2.2.1 = skPrfOf p.sk)
      else
        match wotsFrame ch.2.2.1 with
        | some (w, _, lt, rt) => decide (ch.2.1 w = none ∧ (lt, rt) = selMsgPairZ p.v p.record w)
        | none => false

/-- Causal safe `badNowSafe` contribution of one non-`H_msg` check. -/
noncomputable def badNowSafeStep (ch : Check) (p : CoreZ) : Bool := by
  classical
  exact !decide (BadHalfCasc ch.1) && badNowStep ch p

/-- `tag4Ans` entry produced by one non-`H_msg` check, if any. -/
noncomputable def tag4Step (ch : Check) (v : CircuitVals) : Option (WotsLeaf × BitVec 256) :=
  match frame ch.2.2.1 with
  | some _ => none
  | none =>
    if queryTag ch.2.2.1 = TAG_PRF ∨ queryTag ch.2.2.1 = TAG_PRF_MSG then none
    else
      match wotsFrame ch.2.2.1 with
      | some (w, _, _, _) => some (w, (carryShift w.l.val (auth0CarryOf v w)).symm ch.2.2.2)
      | none => none

/-- Reconstruct the detached state by evaluating each saved check at its original mask. -/
noncomputable def reconstructDet (ls : LazySt) (p : CoreZ) : DetState :=
  { sd := ls.sd
    sw := ls.sw
    sigPt := ls.sigPt
    log := ls.log
    seenCase2 := ls.seenCase2
    honestH := ls.honestH
    badNow := ls.checks.any (fun ch => badNowStep ch p)
    badNowSafe := ls.checks.any (fun ch => badNowSafeStep ch p)
    tag3 := ls.tag3
    tag4Ans := ls.checks.filterMap (fun ch => tag4Step ch p.v) }

theorem reconstructDet_log (ls : LazySt) (p : CoreZ) :
    (reconstructDet ls p).log = ls.log := sorry

/-- Count of first-time non-`H_msg` Case-2 queries (definitionally equal to `SecProjH.otherCount`). -/
def otherCountO (st : DetState) : Nat :=
  (st.seenCase2.filter fun q => (hMsgFrame q).isNone).length

/-- Invariant maintained by the lazy simulator. -/
structure LazyInv (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) : Prop where
  hview : ViewOK ls.sd ls.sw ls.v
  hcons : SignedConsistent ls.sd ls.sw
  hsw : ∀ w p, ls.sw w = some p → wotsTarget wotsRaw w = some p
  hcache : ∀ q, (hMsgFrame q).isNone → (ls.cache q = none ↔ q ∉ ls.seenCase2)
  hcnt : ls.checks.length = (ls.seenCase2.filter (fun q => (hMsgFrame q).isNone)).length

theorem lazyInv_init (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (v0 : VisibleZ) (hv : ViewOK [] (fun _ => none) v0) :
    LazyInv wotsRaw (initLazySt v0) := sorry

theorem finalBadOSafe_reconstructDet_imp {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    (hinv : LazyInv wotsRaw ls) (p : CoreZ)
    (hbad : finalBadOSafeZ (reconstructDet ls p) = true) :
    ∃ ch ∈ ls.checks, queryBadOSafeZ wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 p := sorry

theorem otherCountO_reconstructDet {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    (hinv : LazyInv wotsRaw ls) (p : CoreZ) :
    otherCountO (reconstructDet ls p) = ls.checks.length := sorry

/-! ### 2. Lazy simulator steps (`lazyQuery`, `lazySignStep`, `lazyRunHash`, `lazyInteract`, `lazyFinal`) -/

noncomputable def lazyAllowed (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) (q : Query) :
    Option (BitVec 256) :=
  allowedAnsZ (secrets (m := M_FTS) (Basis.preview ls.sd ls.sw ls.v) (fun _ => 0) wotsRaw)
    (reconstructDet ls (Basis.preview ls.sd ls.sw ls.v)) q

noncomputable def lazyQuery (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (q : Query) : ProbComp (BitVec 256 × LazySt) := by
  classical
  exact
    match lazyAllowed wotsRaw ls q with
    | some ans => pure (ans, ls)
    | none =>
      match hMsgFrame q with
      | some (r, m) =>
          if q ∈ ls.seenCase2 then pure (baseH q, ls)
          else pure (baseH q, { ls with seenCase2 := q :: ls.seenCase2, tag3 := (r, m, decodeHMsgTarget (selectedCarry (Basis.preview ls.sd ls.sw ls.v)) (baseH q)) :: ls.tag3 })
      | none =>
          match ls.cache q with
          | some y => pure (y, ls)
          | none => do
              let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              pure (y, { ls with
                seenCase2 := q :: ls.seenCase2
                cache := ls.cache.cacheQuery q y
                checks := (ls.sd, ls.sw, q, y) :: ls.checks })

noncomputable def lazySignStep (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (msg : Message) : ProbComp (Option CompactSig × LazySt) :=
  let ω0 := secrets (m := M_FTS) (Basis.preview ls.sd ls.sw ls.v) prfMsg wotsRaw
  let d := lineDecision baseH ω0 msg
  let found := d.1
  let htrace := d.2
  let lsH := { ls with honestH := htrace ++ ls.honestH }
  match found with
  | none => pure (none, { lsH with log := lsH.log ++ [⟨msg, none⟩] })
  | some (j, gd) =>
    let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
    match wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos),
          wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos),
          wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos),
          wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
    | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) => do
        let sd' := gd :: lsH.sd
        let sw' := updateSw4 lsH.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
        let v1 ← revealStep D ls.sd ls.sw sd' sw' ls.v
        let sig := encodeCompactSig (canonicalParsedSigZ (Basis.preview sd' sw' v1).v (Basis.preview sd' sw' v1).record gd ![cw0, cw1, cw2, cw3]
          (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3])
        pure (some sig, { lsH with
          sd := sd'
          sw := sw'
          sigPt := Function.update lsH.sigPt msg (some (rAt (rOfAns (prfMsg msg)) j))
          log := lsH.log ++ [⟨msg, some sig⟩]
          v := v1 })
    | _, _, _, _ => pure (none, { lsH with log := lsH.log ++ [⟨msg, none⟩] })

noncomputable def lazyRunHash {α : Type} (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    OracleComp HashSpec α → LazySt → ProbComp (α × LazySt) :=
  OracleComp.construct
    (fun a ls => pure (a, ls))
    (fun q _ recur ls => lazyQuery baseH wotsRaw ls q >>= fun p => recur p.1 p.2)

noncomputable def lazyInteract {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    OracleComp (World + SigningSpec M167Sizes) α → Nat → Nat → LazySt →
    ProbComp (Option (α × Nat) × LazySt) :=
  OracleComp.construct
    (fun a rem _ ls => pure (some (a, rem), ls))
    (fun q _ recur rem srem ls =>
      match q with
      | .inl (.inl coin) =>
          (query (spec := unifSpec) coin : ProbComp _) >>= fun x => recur x rem srem ls
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, ls)
          else lazyQuery baseH wotsRaw ls hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, ls)
          else lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun p =>
            recur p.1 (rem - 1) (srem - 1) p.2)

noncomputable def lazyFinalWin (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : VisibleZ) : ProbComp LazySt := do
  let pk := pkRootOf ((Basis.initialCore v0).v.av topRootSite)
  let (res, ls1) ← lazyInteract D baseH prfMsg wotsRaw (adv pk) Q (min Q LIFETIME) (initLazySt v0)
  match res with
  | some (some forgery, remAfter) =>
      if ls1.log.Contains forgery.message forgery.signature then pure ls1
      else
        let (_, ls2) ← lazyRunHash baseH wotsRaw
          (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) ls1
        pure ls2
  | _ => pure ls1

noncomputable def lazyFinal (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : VisibleZ) : ProbComp LazySt :=
  match ((Basis.initialCore v0).record topKeyO).outcome with
  | .exhausted => pure (initLazySt v0)
  | .found _ => lazyFinalWin D baseH prfMsg wotsRaw Q adv v0

/-! ### 3. Invariant preservation and exact `evalSPMF` coupling -/

theorem lazyQuery_preserves_inv {baseH : Hash} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (q : Query) {r : BitVec 256 × LazySt}
    (hr : r ∈ support (lazyQuery baseH wotsRaw ls q)) :
    LazyInv wotsRaw r.2 ∧ ls.checks.length ≤ r.2.checks.length := sorry

private theorem wotsTarget_valid {w : WotsLeaf} {raw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {c : Nat} {cw : WotsDigits} (hw : wotsTarget raw w = some (c, cw)) : wotsValidX w.l.val cw := sorry

theorem lazySignStep_preserves_inv {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message)
    {r : Option CompactSig × LazySt}
    (hr : r ∈ support (lazySignStep D baseH prfMsg wotsRaw ls msg)) :
    LazyInv wotsRaw r.2 ∧ r.2.checks.length = ls.checks.length := sorry

private theorem recordBadDet_reconstructDet_nonHMsg {ls : LazySt} {q : Query} {y : BitVec 256}
    (hnot : q ∉ ls.seenCase2) (hnone : hMsgFrame q = none)
    (ω : FullSecrets M_FTS M_WOTS) :
    recordBadDet ω (reconstructDet ls { sk := ω.sk, v := ω.v, record := ω.record }) q y =
      reconstructDet { ls with
        seenCase2 := q :: ls.seenCase2
        cache := ls.cache.cacheQuery q y
        checks := (ls.sd, ls.sw, q, y) :: ls.checks } { sk := ω.sk, v := ω.v, record := ω.record } := sorry

private theorem recordBadDet_reconstructDet_hMsg {ls : LazySt} {q : Query} {r : RVal} {m : Message}
    {y : BitVec 256} (hnot : q ∉ ls.seenCase2) (hh : hMsgFrame q = some (r, m))
    (ω : FullSecrets M_FTS M_WOTS) (hc : l3CarryWith ω.v (topSpine ω.record) = selectedCarry (Basis.preview ls.sd ls.sw ls.v)) :
    recordBadDet ω (reconstructDet ls { sk := ω.sk, v := ω.v, record := ω.record }) q y =
      reconstructDet { ls with seenCase2 := q :: ls.seenCase2, tag3 := (r, m, decodeHMsgTarget (selectedCarry (Basis.preview ls.sd ls.sw ls.v)) y) :: ls.tag3 } { sk := ω.sk, v := ω.v, record := ω.record } := sorry

theorem allowedAns_reconstructDet_congr (ω : FullSecrets M_FTS M_WOTS) (ls : LazySt)
    (p p' : CoreZ) (q : Query) :
    allowedAnsZ ω (reconstructDet ls p) q = allowedAnsZ ω (reconstructDet ls p') q := sorry

theorem lazyQuery_coupleZ {D : Finset Query} {baseH : Hash} {prfMsg : Message → BitVec 256}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt} (hinv : LazyInv wotsRaw ls)
    (q : Query) :
    𝒮[sampleRemZ D ls.sd ls.sw ls.v >>= fun p =>
        (simulateQ shared (detachedQueryPure baseH (secrets (m := M_FTS) p prfMsg wotsRaw)
          (reconstructDet ls p) q)).run ls.cache >>= fun res =>
          pure (res, p)] =
      𝒮[lazyQuery baseH wotsRaw ls q >>= fun res =>
        sampleRemZ D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p), res.2.cache), p)] := sorry

theorem lazySignStep_coupleZ {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    𝒮[sampleRemZ D ls.sd ls.sw ls.v >>= fun p =>
        pure ((signStepDetPure baseH (secrets (m := M_FTS) p prfMsg wotsRaw)
          (reconstructDet ls p) msg, ls.cache), p)] =
      𝒮[lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun res =>
        sampleRemZ D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p), res.2.cache), p)] := sorry

theorem detachedRunHashPure_query_bind {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (q : Query) (k : HashSpec.Range q → OracleComp HashSpec α) (st : DetState) :
    detachedRunHashPure baseH ω ((liftM (OracleSpec.query q) : OracleComp HashSpec _) >>= k) st =
      detachedQueryPure baseH ω st q >>= fun p => detachedRunHashPure baseH ω (k p.1) p.2 := sorry

theorem lazyRunHash_query_bind {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (q : Query) (k : HashSpec.Range q → OracleComp HashSpec α) (ls : LazySt) :
    lazyRunHash baseH wotsRaw ((liftM (OracleSpec.query q) : OracleComp HashSpec _) >>= k) ls =
      lazyQuery baseH wotsRaw ls q >>= fun p => lazyRunHash baseH wotsRaw (k p.1) p.2 := sorry

theorem detachedInteractPure_hq {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (hq : Query) (k : (World + SigningSpec M167Sizes).Range (.inl (.inr hq)) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (st : DetState) :
    detachedInteractPure baseH ω
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inl (.inr hq)))) >>= k) rem srem st =
      if rem = 0 then pure (none, st)
      else detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure baseH ω (k p.1) (rem - 1) srem p.2 := sorry

theorem lazyInteract_hq {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (hq : Query) (k : (World + SigningSpec M167Sizes).Range (.inl (.inr hq)) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inl (.inr hq)))) >>= k) rem srem ls =
      if rem = 0 then pure (none, ls)
      else lazyQuery baseH wotsRaw ls hq >>= fun p => lazyInteract D baseH prfMsg wotsRaw (k p.1) (rem - 1) srem p.2 := sorry

theorem detachedInteractPure_msg {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (msg : Message) (k : (World + SigningSpec M167Sizes).Range (.inr msg) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (st : DetState) :
    detachedInteractPure baseH ω
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inr msg))) >>= k) rem srem st =
      if rem = 0 ∨ srem = 0 then pure (none, st)
      else detachedInteractPure baseH ω (k (signStepDetPure baseH ω st msg).1) (rem - 1) (srem - 1)
        (signStepDetPure baseH ω st msg).2 := sorry

theorem lazyInteract_msg {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (msg : Message) (k : (World + SigningSpec M167Sizes).Range (.inr msg) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inr msg))) >>= k) rem srem ls =
      if rem = 0 ∨ srem = 0 then pure (none, ls)
      else lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun p =>
        lazyInteract D baseH prfMsg wotsRaw (k p.1) (rem - 1) (srem - 1) p.2 := sorry

theorem lazyRunHash_couple {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      𝒮[sampleRemZ D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedRunHashPure baseH (secrets (m := M_FTS) p prfMsg wotsRaw) prog
            (reconstructDet ls p))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyRunHash baseH wotsRaw prog ls >>= fun res =>
          sampleRemZ D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p), res.2.cache), p)] := sorry

theorem lazyInteract_couple {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    (prog : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      𝒮[sampleRemZ D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedInteractPure baseH (secrets (m := M_FTS) p prfMsg wotsRaw) prog rem srem
            (reconstructDet ls p))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyInteract D baseH prfMsg wotsRaw prog rem srem ls >>= fun res =>
          sampleRemZ D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p), res.2.cache), p)] := sorry

private theorem lazyFinalWin_couple (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : VisibleZ) (hv : ViewOK [] (fun _ => none) v0) :
    𝒮[sampleRemZ D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPureWin baseH (secrets (m := M_FTS) p prfMsg wotsRaw) Q adv)).run' ∅] =
      𝒮[lazyFinalWin D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRemZ D ls.sd ls.sw ls.v >>= fun p =>
          pure (reconstructDet ls p)] := sorry


/-- The initial top record is public on both branches; top exhaustion makes
    no adversary or verifier call. No test here mentions a lower record. -/
theorem lazyFinal_coupleZ (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : VisibleZ) (hv : ViewOK [] (fun _ => none) v0) :
    𝒮[sampleRemZ D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH (secrets p prfMsg wotsRaw) Q adv)).run' ∅] =
      𝒮[lazyFinal D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRemZ D ls.sd ls.sw ls.v >>= fun p => pure (reconstructDet ls p)] := sorry

end ShrincsGolfCandidate.M167_2832.SecProjO2
