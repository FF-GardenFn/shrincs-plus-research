import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2Factor

/-!
# EXT-15C-O2 · `BlindProjO2Main.lean`: Lazy-secret coupling, list potential, and `detached_finalBadO_le`

Proves `BlindProjOCount sgn` (`detached_finalBadO_le`) for every `sgn : SignProg` satisfying
`SignIface sgn` and `SignOutDetCap sgn` (including `signPlain` and EXT-11B's capped `signIdeal`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2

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
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] canonicalParsedSig encodeSig mkParsedSig fullOverlay

/-! ### 1. Lazy state, exact `DetState` reconstruction, and `LazyInv` -/

/-- One recorded first-time Case-2 non-`H_msg` query check: `(sd, sw, q, y)`. -/
abbrev Check : Type :=
  List GoodDigest × (WotsLeaf → Option (Nat × WotsDigits)) × Query × BitVec 256

/-- State of the lazy-secret / lazy-`baseO` simulator for fixed `(baseH, prfMsg, wotsRaw)`. -/
structure LazySt where
  sd : List GoodDigest
  sw : WotsLeaf → Option (Nat × WotsDigits)
  sigPt : Message → Option RVal
  log : SigningLog bgs4Sizes
  seenCase2 : List Query
  honestH : List Query
  tag3 : List (RVal × Message × BitVec 256)
  v : CircuitVals
  cache : QueryCache HashSpec
  checks : List Check

def initLazySt (v0 : CircuitVals) : LazySt :=
  { sd := [], sw := fun _ => none, sigPt := fun _ => none, log := [],
    seenCase2 := [], honestH := [], tag3 := [], v := v0, cache := ∅, checks := [] }

/-- Immediate `badNow` contribution of one non-`H_msg` check. -/
noncomputable def badNowStep (ch : Check) (sk : SecretKey) (v : CircuitVals) : Bool := by
  classical
  exact
    match frame ch.2.2.1 with
    | some (s, xs) =>
        decide (UndisclosedParentsMatch v ch.1 ch.2.1 s xs) || decide (matchesSite v s ch.2.2.2)
    | none =>
      if queryTag ch.2.2.1 = TAG_PRF then decide (extractSkSeed ch.2.2.1 = skSeedOf sk)
      else if queryTag ch.2.2.1 = TAG_PRF_MSG then decide (extractSkPrf ch.2.2.1 = skPrfOf sk)
      else
        match wotsFrame ch.2.2.1 with
        | some (w, _, lt, rt) => decide (ch.2.1 w = none ∧ (lt, rt) = honestMsgPair v w)
        | none => false

/-- `tag4Ans` entry produced by one non-`H_msg` check, if any. -/
noncomputable def tag4Step (ch : Check) : Option (WotsLeaf × BitVec 256) :=
  match frame ch.2.2.1 with
  | some _ => none
  | none =>
    if queryTag ch.2.2.1 = TAG_PRF ∨ queryTag ch.2.2.1 = TAG_PRF_MSG then none
    else
      match wotsFrame ch.2.2.1 with
      | some (w, _, _, _) => some (w, ch.2.2.2)
      | none => none

/-- Exact `DetState` reconstructed from a `LazySt` and full secrets `(sk, v)`. -/
noncomputable def reconstructDet (ls : LazySt) (sk : SecretKey) (v : CircuitVals) : DetState :=
  { sd := ls.sd
    sw := ls.sw
    sigPt := ls.sigPt
    log := ls.log
    seenCase2 := ls.seenCase2
    honestH := ls.honestH
    badNow := ls.checks.any (fun ch => badNowStep ch sk v)
    tag3 := ls.tag3
    tag4Ans := ls.checks.filterMap tag4Step }

theorem reconstructDet_log (ls : LazySt) (sk : SecretKey) (v : CircuitVals) :
    (reconstructDet ls sk v).log = ls.log := rfl

/-- Invariant maintained by the lazy simulator. -/
structure LazyInv (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) : Prop where
  hcons : SignedConsistent ls.sd ls.sw
  hsw : ∀ w p, ls.sw w = some p → wotsTarget wotsRaw w = some p
  hcache : ∀ q, (hMsgFrame q).isNone → (ls.cache q = none ↔ q ∉ ls.seenCase2)
  hcnt : ls.checks.length = (ls.seenCase2.filter (fun q => (hMsgFrame q).isNone)).length

theorem lazyInv_init (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (v0 : CircuitVals) :
    LazyInv wotsRaw (initLazySt v0) where
  hcons := signedConsistent_empty
  hsw _ _ h := by cases h
  hcache _ _ := by simp [initLazySt]
  hcnt := rfl

theorem finalBadO_reconstructDet_imp {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    (hinv : LazyInv wotsRaw ls) (sk : SecretKey) (v : CircuitVals)
    (hbad : finalBadO (reconstructDet ls sk v) = true) :
    ∃ ch ∈ ls.checks, queryBadO wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 sk v := by
  classical
  unfold finalBadO reconstructDet at hbad
  simp only [Bool.or_eq_true, List.any_eq_true] at hbad
  rcases hbad with ⟨ch, hmem, hb⟩ | ⟨p, hp, hdec⟩
  · refine ⟨ch, hmem, ?_⟩
    unfold badNowStep at hb
    unfold queryBadO
    cases hfr : frame ch.2.2.1 with
    | some sxs =>
      rw [hfr] at hb
      simpa [Bool.or_eq_true] using hb
    | none =>
      rw [hfr] at hb
      dsimp only
      split_ifs at hb ⊢ with h1 h2
      · simpa using hb
      · simpa using hb
      · cases hwf : wotsFrame ch.2.2.1 with
        | none => rw [hwf] at hb; cases hb
        | some wf =>
          rw [hwf] at hb
          rcases wf with ⟨w, c, lt, rt⟩
          exact Or.inl (of_decide_eq_true hb)
  · rw [List.mem_filterMap] at hp
    rcases hp with ⟨ch, hmem, htag⟩
    refine ⟨ch, hmem, ?_⟩
    unfold tag4Step at htag
    unfold queryBadO
    cases hfr : frame ch.2.2.1 with
    | some _ => rw [hfr] at htag; cases htag
    | none =>
      rw [hfr] at htag
      by_cases h1 : queryTag ch.2.2.1 = TAG_PRF
      · rw [if_pos (Or.inl h1)] at htag; cases htag
      · by_cases h2 : queryTag ch.2.2.1 = TAG_PRF_MSG
        · rw [if_pos (Or.inr h2)] at htag; cases htag
        · rw [if_neg (by simp [h1, h2])] at htag
          rw [if_neg h1, if_neg h2]
          cases hwf : wotsFrame ch.2.2.1 with
          | none => rw [hwf] at htag; cases htag
          | some wf =>
            rcases wf with ⟨w, _, lt, rt⟩
            rw [hwf] at htag
            injection htag with hpEq; subst hpEq
            cases hsw : ls.sw w with
            | none => rw [hsw] at hdec; cases hdec
            | some ccw =>
              rcases ccw with ⟨ctr0, cw0⟩
              rw [hsw] at hdec
              have hwt := hinv.hsw w (ctr0, cw0) hsw
              dsimp only
              rw [hwt]
              exact Or.inr (of_decide_eq_true hdec)

theorem otherCount_reconstructDet {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    (hinv : LazyInv wotsRaw ls) (sk : SecretKey) (v : CircuitVals) :
    otherCount (reconstructDet ls sk v) = ls.checks.length :=
  hinv.hcnt.symm

/-! ### 2. Lazy simulator steps (`lazyQuery`, `lazySignStep`, `lazyRunHash`, `lazyInteract`, `lazyFinal`) -/

noncomputable def lazyAllowed (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) (q : Query) :
    Option (BitVec 256) :=
  allowedAns (⟨0, ls.v, fun _ => 0, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) (reconstructDet ls 0 ls.v) q

noncomputable def lazyQuery (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (q : Query) : ProbComp (BitVec 256 × LazySt) := by
  classical
  exact
    match lazyAllowed wotsRaw ls q with
    | some ans => pure (ans, ls)
    | none =>
      match hMsgFrame q with
      | some (r, m) =>
          if q ∈ ls.seenCase2 then pure (gateRelabelV ls.v (baseH q), ls)
          else pure (gateRelabelV ls.v (baseH q),
            { ls with seenCase2 := q :: ls.seenCase2, tag3 := (r, m, baseH q) :: ls.tag3 })
      | none =>
          match ls.cache q with
          | some y => pure (y, ls)
          | none => do
              let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              pure (y, { ls with
                seenCase2 := q :: ls.seenCase2
                cache := ls.cache.cacheQuery q y
                checks := (ls.sd, ls.sw, q, y) :: ls.checks })

noncomputable def lazySignStep (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (msg : Message) : ProbComp (Option (Bytes S_BYTES) × LazySt) :=
  let ω0 : FullSecrets M_FTS M_WOTS := ⟨0, ls.v, prfMsg, wotsRaw⟩
  let found := evalWithAnswerFn baseH (prSearch ω0 msg M_FTS 0)
  let htrace := queriedOn baseH (prSearch ω0 msg M_FTS 0)
  let lsH := { ls with honestH := htrace ++ ls.honestH }
  if signAccepts sgn baseH prfMsg wotsRaw msg then
    match found with
    | none => pure (none, { lsH with log := lsH.log ++ [⟨msg, none⟩] })
    | some (j, gd) =>
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      match wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos),
            wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos),
            wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos),
            wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) => do
          let sd' := gd :: lsH.sd
          let sw' := updateSw4 lsH.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
          let v1 ← revealStep D ls.sd ls.sw sd' sw' ls.v
          let sig := encodeSig (gcStripSig (canonicalParsedSig v1 gd ![cw0, cw1, cw2, cw3]
            (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3]))
          pure (some sig, { lsH with
            sd := sd'
            sw := sw'
            sigPt := Function.update lsH.sigPt msg (some (rAt (rOfAns (prfMsg msg)) j))
            log := lsH.log ++ [⟨msg, some sig⟩]
            v := v1 })
      | _, _, _, _ => pure (none, { lsH with log := lsH.log ++ [⟨msg, none⟩] })
  else
    pure (none, { lsH with log := lsH.log ++ [⟨msg, none⟩] })

noncomputable def lazyRunHash {α : Type} (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    OracleComp HashSpec α → LazySt → ProbComp (α × LazySt) :=
  OracleComp.construct
    (fun a ls => pure (a, ls))
    (fun q _ recur ls => lazyQuery baseH wotsRaw ls q >>= fun p => recur p.1 p.2)

noncomputable def lazyInteract {α : Type} (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → LazySt →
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
          else lazySignStep D sgn baseH prfMsg wotsRaw ls msg >>= fun p =>
            recur p.1 (rem - 1) (srem - 1) p.2)

noncomputable def lazyFinal (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary bgs4Sizes) (v0 : CircuitVals) : ProbComp LazySt := do
  let pk := pkRootOf (v0.av topRootSite)
  let (res, ls1) ← lazyInteract D sgn baseH prfMsg wotsRaw (adv pk) Q (min Q LIFETIME) (initLazySt v0)
  match res with
  | some (some forgery, remAfter) =>
      if ls1.log.Contains forgery.message forgery.signature then pure ls1
      else
        let (_, ls2) ← lazyRunHash baseH wotsRaw
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) ls1
        pure ls2
  | _ => pure ls1

/-! ### 3. Invariant preservation and exact `evalSPMF` coupling -/

theorem lazyQuery_preserves_inv {baseH : Hash} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (q : Query) {r : BitVec 256 × LazySt}
    (hr : r ∈ support (lazyQuery baseH wotsRaw ls q)) :
    LazyInv wotsRaw r.2 ∧ ls.checks.length ≤ r.2.checks.length := by
  classical
  unfold lazyQuery at hr
  cases ha : lazyAllowed wotsRaw ls q with
  | some ans =>
    rw [ha, support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨hinv, le_rfl⟩
  | none =>
    rw [ha] at hr
    cases hh : hMsgFrame q with
    | some rm =>
      rw [hh] at hr
      split_ifs at hr with hmem
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, le_rfl⟩
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        refine ⟨⟨hinv.hcons, hinv.hsw, ?_, ?_⟩, le_rfl⟩
        · intro q' hq'
          have hne : q' ≠ q := fun he => by subst he; simp [hh] at hq'
          simpa [hne] using hinv.hcache q' hq'
        · simp [hh, hinv.hcnt]
    | none =>
      rw [hh] at hr
      cases hc : ls.cache q with
      | some y =>
        rw [hc, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, le_rfl⟩
      | none =>
        rw [hc, mem_support_bind_iff] at hr
        rcases hr with ⟨y, _, hy⟩
        rw [support_pure, Set.mem_singleton_iff] at hy; subst hy
        refine ⟨⟨hinv.hcons, hinv.hsw, ?_, ?_⟩, Nat.le_succ _⟩
        · intro q' hq'
          by_cases he : q' = q
          · subst he; simp [QueryCache.cacheQuery]
          · simp only [QueryCache.cacheQuery, Function.update_of_ne he, List.mem_cons, he, false_or]
            exact hinv.hcache q' hq'
        · simp [hh, hinv.hcnt]

theorem lazySignStep_preserves_inv {D : Finset Query} {sgn : SignProg} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message)
    {r : Option (Bytes S_BYTES) × LazySt}
    (hr : r ∈ support (lazySignStep D sgn baseH prfMsg wotsRaw ls msg)) :
    LazyInv wotsRaw r.2 ∧ r.2.checks.length = ls.checks.length := by
  unfold lazySignStep at hr
  dsimp only at hr
  split_ifs at hr with hacc
  · cases hf : evalWithAnswerFn baseH (prSearch ⟨0, ls.v, prfMsg, wotsRaw⟩ msg M_FTS 0) with
    | none =>
      rw [hf, support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt⟩, rfl⟩
    | some jgd =>
      rcases jgd with ⟨j, gd⟩
      rw [hf] at hr; dsimp only at hr
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      cases h0 : wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) with
      | none => rw [h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt⟩, rfl⟩
      | some p0 =>
        cases h1 : wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) with
        | none => rw [h0, h1, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt⟩, rfl⟩
        | some p1 =>
          cases h2 : wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) with
          | none => rw [h0, h1, h2, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt⟩, rfl⟩
          | some p2 =>
            cases h3 : wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
            | none => rw [h0, h1, h2, h3, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt⟩, rfl⟩
            | some p3 =>
              rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
              rw [h0, h1, h2, h3] at hr
              dsimp only at hr
              rw [mem_support_bind_iff] at hr
              rcases hr with ⟨v1, _, hv1⟩
              rw [support_pure, Set.mem_singleton_iff] at hv1; subst hv1
              have hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) =
                  some ((![c0, c1, c2, c3] l), (![cw0, cw1, cw2, cw3] l)) := by
                intro l; fin_cases l <;> assumption
              have hagree : ∀ l : Fin D_LAYERS, ∀ p, ls.sw (wotsLeafOfPos l pos) = some p →
                  p = (![c0, c1, c2, c3] l, ![cw0, cw1, cw2, cw3] l) := by
                intro l p hp
                have := (hinv.hsw _ p hp).symm.trans (hwt l)
                exact Option.some.inj this
              have hval : ∀ l : Fin D_LAYERS, wotsValid l.val (![cw0, cw1, cw2, cw3] l) := by
                intro l
                have hs := firstSome_some_spec (decodeHWots l.val) (htSearchCap M_WOTS l.val) _ _ _ (hwt l)
                obtain ⟨_, hdec, _⟩ := hs
                exact decodeHWots_valid hdec
              refine ⟨⟨signedConsistent_updateSw4 hinv.hcons gd _ _ hagree hval, ?_, hinv.hcache, hinv.hcnt⟩, rfl⟩
              intro w p hp
              dsimp only at hp
              by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
              · rcases hex with ⟨l, rfl⟩
                have hl1 := updateSw4_apply_layer ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3] l
                have hpe := Option.some.inj (hp.symm.trans hl1)
                subst hpe
                exact hwt l
              · push Not at hex
                exact hinv.hsw w p ((updateSw4_apply_of_ne ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3] hex).symm.trans hp)
  · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt⟩, rfl⟩

private theorem recordBadDet_reconstructDet_nonHMsg {ls : LazySt} {q : Query} {y : BitVec 256}
    (hnot : q ∉ ls.seenCase2) (hnone : hMsgFrame q = none)
    (ω : FullSecrets M_FTS M_WOTS) :
    recordBadDet ω (reconstructDet ls ω.sk ω.v) q y =
      reconstructDet { ls with
        seenCase2 := q :: ls.seenCase2
        cache := ls.cache.cacheQuery q y
        checks := (ls.sd, ls.sw, q, y) :: ls.checks } ω.sk ω.v := by
  classical
  unfold recordBadDet reconstructDet
  rw [if_neg hnot]
  simp only [List.any_cons, List.filterMap_cons, badNowStep, tag4Step]
  cases hfr : frame q with
  | some sxs =>
    rcases sxs with ⟨s, xs⟩
    dsimp only
    rw [Bool.or_assoc (List.any _ _), Bool.or_comm (List.any _ _)]
  | none =>
    dsimp only
    by_cases h1 : queryTag q = TAG_PRF
    · simp only [eq_true h1, true_or, ↓reduceIte]
      rw [Bool.or_comm (List.any _ _)]
    · by_cases h2 : queryTag q = TAG_PRF_MSG
      · simp only [eq_false h1, eq_true h2, or_true, ↓reduceIte]
        rw [Bool.or_comm (List.any _ _)]
      · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte, hnone]
        cases hwf : wotsFrame q with
        | none => rfl
        | some wf =>
          rcases wf with ⟨w, c, lt, rt⟩
          dsimp only
          rw [Bool.or_comm (List.any _ _)]

private theorem recordBadDet_reconstructDet_hMsg {ls : LazySt} {q : Query} {r : RVal} {m : Message}
    {y : BitVec 256} (hnot : q ∉ ls.seenCase2) (hh : hMsgFrame q = some (r, m))
    (ω : FullSecrets M_FTS M_WOTS) :
    recordBadDet ω (reconstructDet ls ω.sk ω.v) q y =
      reconstructDet { ls with seenCase2 := q :: ls.seenCase2, tag3 := (r, m, y) :: ls.tag3 } ω.sk ω.v := by
  classical
  have hfr : frame q = none := frame_none_of_hMsgFrame' hh
  have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame hh
  have h1 : queryTag q ≠ TAG_PRF := by rw [htag]; decide
  have h2 : queryTag q ≠ TAG_PRF_MSG := by rw [htag]; decide
  unfold recordBadDet reconstructDet
  dsimp only
  rw [if_neg hnot, hfr, if_neg h1, if_neg h2, hh]

theorem allowedAns_reconstructDet_congr (ω : FullSecrets M_FTS M_WOTS) (ls : LazySt)
    (sk₁ : SecretKey) (v₁ : CircuitVals) (sk₂ : SecretKey) (v₂ : CircuitVals) (q : Query) :
    allowedAns ω (reconstructDet ls sk₁ v₁) q = allowedAns ω (reconstructDet ls sk₂ v₂) q := by
  unfold allowedAns reconstructDet; rfl

/-- Gate carry: the gate sites (the two top-tree level-`8` nodes) are always disclosed, so every resampled secret
    relabels `H_msg` answers exactly as the lazy state does. -/
theorem gateRelabelV_congr_disclosed {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v1 v2 : CircuitVals} (h : vAgreeOn (Disclosed2899 sd sw) v1 v2) (x : BitVec 256) :
    gateRelabelV v1 x = gateRelabelV v2 x := by
  have key : ∀ (j : Nat) (hj : j < 2 ^ (htHeight 3 - GC_LEVEL)),
      v1.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL j (by decide) hj) =
      v2.raw (htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ GC_LEVEL j (by decide) hj) := by
    intro j hj
    unfold CircuitVals.raw zeroSite
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply h.2
    simp only [htTreeLabel, GC_LEVEL, Disclosed2899]
    first
      | exact Or.inl ⟨rfl, by decide⟩
      | exact Or.inl ⟨trivial, by decide⟩
      | (left; constructor <;> first | rfl | trivial | decide)
      | (left; decide)
  unfold gateRelabelV gateTgtV gcNodeV
  rw [key]

theorem lazyQuery_couple {D : Finset Query} {baseH : Hash} {prfMsg : Message → BitVec 256}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt} (hinv : LazyInv wotsRaw ls)
    (q : Query) :
    𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
        (simulateQ shared (detachedQueryPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩
          (reconstructDet ls p.1 p.2) q)).run ls.cache >>= fun res =>
          pure (res, p)] =
      𝒮[lazyQuery baseH wotsRaw ls q >>= fun res =>
        sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  classical
  have hall : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      allowedAns (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) (reconstructDet ls p.1 p.2) q =
        lazyAllowed wotsRaw ls q := fun p hp =>
    (allowedAns_congr_disclosed (ω₁ := ⟨p.1, p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, fun _ => 0, wotsRaw⟩)
      (st := reconstructDet ls p.1 p.2) hinv.hcons rfl (vAgreeOn_of_mem_support_sampleRem hp) q).trans
      (allowedAns_reconstructDet_congr _ ls p.1 p.2 0 ls.v q)
  unfold lazyQuery
  cases hla : lazyAllowed wotsRaw ls q with
  | some ans =>
    simp only [pure_bind]
    apply evalSPMF_bind_congr_support; intro p hp
    unfold detachedQueryPure
    rw [hall p hp, hla]
    simp [StateT.run_pure]
  | none =>
    cases hh : hMsgFrame q with
    | some rm =>
      rcases rm with ⟨r, m⟩
      dsimp only
      by_cases hmem : q ∈ ls.seenCase2
      · rw [if_pos hmem]; simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_pos (by simp [hh])]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        have : recordBadDet (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
            (reconstructDet ls p.1 p.2) q (baseH q) = reconstructDet ls p.1 p.2 := by
          unfold recordBadDet; exact if_pos hmem
        have hdA : detAns (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) q (baseH q) =
            gateRelabelV ls.v (baseH q) :=
          (detAns_of_hMsg _ _ hh).trans (gateRelabelV_congr_disclosed (vAgreeOn_of_mem_support_sampleRem hp) _)
        rw [this, hdA]
      · rw [if_neg hmem]; simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_pos (by simp [hh])]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        have hdA : detAns (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) q (baseH q) =
            gateRelabelV ls.v (baseH q) :=
          (detAns_of_hMsg _ _ hh).trans (gateRelabelV_congr_disclosed (vAgreeOn_of_mem_support_sampleRem hp) _)
        rw [recordBadDet_reconstructDet_hMsg hmem hh, hdA]
    | none =>
      have hnotSome : ¬ (hMsgFrame q).isSome := by simp [hh]
      cases hc : ls.cache q with
      | some y =>
        have hmem : q ∈ ls.seenCase2 := by
          by_contra hnot
          have := (hinv.hcache q (by simp [hh])).mpr hnot
          rw [hc] at this; cases this
        simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_neg hnotSome]
        simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
        have hsh : (shared (.inr q)).run ls.cache = pure (y, ls.cache) := by
          change (HashSpec.randomOracle q).run ls.cache = _
          rw [randomOracle.run_eq, hc]
        rw [hsh]
        simp only [pure_bind]
        have : recordBadDet (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
            (reconstructDet ls p.1 p.2) q y = reconstructDet ls p.1 p.2 := by
          unfold recordBadDet; exact if_pos hmem
        rw [this, detAns_of_none _ _ hh]
      | none =>
        have hnot : q ∉ ls.seenCase2 := (hinv.hcache q (by simp [hh])).mp hc
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_neg hnotSome]
        simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
        have hsh : (shared (.inr q)).run ls.cache =
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, ls.cache.cacheQuery q y) := by
          change (HashSpec.randomOracle q).run ls.cache = _
          rw [randomOracle.run_eq, hc]
        rw [hsh]
        simp only [bind_assoc, pure_bind]
        apply evalSPMF_bind_congr' _; intro y
        rw [recordBadDet_reconstructDet_nonHMsg hnot hh, detAns_of_none _ _ hh]

theorem lazySignStep_couple {D : Finset Query} {sgn : SignProg} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
        pure ((signStepDetPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩
          (reconstructDet ls p.1 p.2) msg, ls.cache), p)] =
      𝒮[lazySignStep D sgn baseH prfMsg wotsRaw ls msg >>= fun res =>
        sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  have hpr1 : ∀ p : SecretKey × CircuitVals,
      evalWithAnswerFn baseH (prSearch (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) =
        evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) :=
    fun p => (prSearch_congr (ω₁ := ⟨p.1, p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, prfMsg, wotsRaw⟩)
      (fun _ _ => rfl) rfl rfl msg M_FTS 0).1
  have hpr2 : ∀ p : SecretKey × CircuitVals,
      queriedOn baseH (prSearch (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) =
        queriedOn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) :=
    fun p => (prSearch_congr (ω₁ := ⟨p.1, p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, prfMsg, wotsRaw⟩)
      (fun _ _ => rfl) rfl rfl msg M_FTS 0).2
  have hacc : signAccepts sgn baseH prfMsg wotsRaw msg = true := rfl
  unfold lazySignStep signStepDetPure signFromFound plantedSig
  simp only [hpr1, hpr2, hacc, plantedWots_eq_wotsTarget, if_true]
  cases hf : evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) with
  | none =>
    simp only [Option.bind_none, pure_bind]
    apply evalSPMF_bind_congr' _; intro p
    rfl
  | some jgd =>
    rcases jgd with ⟨j, gd⟩
    simp only [Option.bind_some]
    set pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩ with hpos
    cases h0 : wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) with
    | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
    | some p0 =>
      cases h1 : wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) with
      | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
      | some p1 =>
        cases h2 : wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) with
        | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
        | some p2 =>
          cases h3 : wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
          | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
          | some p3 =>
            rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
            have hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) =
                some ((![c0, c1, c2, c3] l), (![cw0, cw1, cw2, cw3] l)) := by
              intro l; fin_cases l <;> assumption
            have hagree : ∀ l : Fin D_LAYERS, ∀ p, ls.sw (wotsLeafOfPos l pos) = some p →
                p = (![c0, c1, c2, c3] l, ![cw0, cw1, cw2, cw3] l) := by
              intro l p hp; exact Option.some.inj ((hinv.hsw _ p hp).symm.trans (hwt l))
            have hmono : ∀ u, Disclosed2899 ls.sd ls.sw u →
                Disclosed2899 (gd :: ls.sd) (updateSw4 ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]) u :=
              fun u hu => disclosed_mono_cons hagree hu
            rw [← evalSPMF_bind_left (reveal_sampleRem_law D hmono ls.v)]
            simp only [bind_assoc, pure_bind]
            apply evalSPMF_bind_congr' _; intro v1
            apply evalSPMF_bind_congr_support; intro p hp
            have hv := vAgreeOn_of_mem_support_sampleRem hp
            have hsig : canonicalParsedSig p.2 gd ![cw0, cw1, cw2, cw3]
                (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3] =
              canonicalParsedSig v1 gd ![cw0, cw1, cw2, cw3]
                (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3] :=
              canonicalParsedSig_congr_disclosed gd _ _ _ hv
            rw [hsig]
            rfl

theorem detachedRunHashPure_query_bind {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (q : Query) (k : HashSpec.Range q → OracleComp HashSpec α) (st : DetState) :
    detachedRunHashPure baseH ω ((liftM (OracleSpec.query q) : OracleComp HashSpec _) >>= k) st =
      detachedQueryPure baseH ω st q >>= fun p => detachedRunHashPure baseH ω (k p.1) p.2 := rfl

theorem lazyRunHash_query_bind {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (q : Query) (k : HashSpec.Range q → OracleComp HashSpec α) (ls : LazySt) :
    lazyRunHash baseH wotsRaw ((liftM (OracleSpec.query q) : OracleComp HashSpec _) >>= k) ls =
      lazyQuery baseH wotsRaw ls q >>= fun p => lazyRunHash baseH wotsRaw (k p.1) p.2 := rfl

theorem detachedInteractPure_hq {α : Type} (sgn : SignProg) (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (hq : Query) (k : (World + SigningSpec bgs4Sizes).Range (.inl (.inr hq)) →
      OracleComp (World + SigningSpec bgs4Sizes) α) (rem srem : Nat) (st : DetState) :
    detachedInteractPure sgn baseH ω
      ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq)))) >>= k) rem srem st =
      if rem = 0 then pure (none, st)
      else detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure sgn baseH ω (k p.1) (rem - 1) srem p.2 :=
  rfl

theorem lazyInteract_hq {α : Type} (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (hq : Query) (k : (World + SigningSpec bgs4Sizes).Range (.inl (.inr hq)) →
      OracleComp (World + SigningSpec bgs4Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D sgn baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq)))) >>= k) rem srem ls =
      if rem = 0 then pure (none, ls)
      else lazyQuery baseH wotsRaw ls hq >>= fun p => lazyInteract D sgn baseH prfMsg wotsRaw (k p.1) (rem - 1) srem p.2 :=
  rfl

theorem detachedInteractPure_msg {α : Type} (sgn : SignProg) (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (msg : Message) (k : (World + SigningSpec bgs4Sizes).Range (.inr msg) →
      OracleComp (World + SigningSpec bgs4Sizes) α) (rem srem : Nat) (st : DetState) :
    detachedInteractPure sgn baseH ω
      ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg))) >>= k) rem srem st =
      if rem = 0 ∨ srem = 0 then pure (none, st)
      else detachedInteractPure sgn baseH ω (k (signStepDetPure sgn baseH ω st msg).1) (rem - 1) (srem - 1)
        (signStepDetPure sgn baseH ω st msg).2 :=
  rfl

theorem lazyInteract_msg {α : Type} (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (msg : Message) (k : (World + SigningSpec bgs4Sizes).Range (.inr msg) →
      OracleComp (World + SigningSpec bgs4Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D sgn baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg))) >>= k) rem srem ls =
      if rem = 0 ∨ srem = 0 then pure (none, ls)
      else lazySignStep D sgn baseH prfMsg wotsRaw ls msg >>= fun p =>
        lazyInteract D sgn baseH prfMsg wotsRaw (k p.1) (rem - 1) (srem - 1) p.2 :=
  rfl

theorem lazyRunHash_couple {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedRunHashPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ prog
            (reconstructDet ls p.1 p.2))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyRunHash baseH wotsRaw prog ls >>= fun res =>
          sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro ls _
    simp [detachedRunHashPure, lazyRunHash, StateT.run_pure]
  | query_bind q k ih =>
    intro ls hinv
    simp only [detachedRunHashPure_query_bind, lazyRunHash_query_bind, simulateQ_bind, StateT.run_bind,
      bind_assoc]
    have hq := evalSPMF_bind_left (lazyQuery_couple (D := D) (baseH := baseH) (prfMsg := prfMsg) hinv q)
      (fun x => (simulateQ shared (detachedRunHashPure baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
        (k x.1.1.1) x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
    simp only [bind_assoc, pure_bind] at hq
    rw [hq]
    apply evalSPMF_bind_congr_support; intro u hu
    exact ih u.1 u.2 (lazyQuery_preserves_inv hinv q hu).1

theorem lazyInteract_couple {α : Type} {D : Finset Query} {sgn : SignProg} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    (prog : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedInteractPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ prog rem srem
            (reconstructDet ls p.1 p.2))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyInteract D sgn baseH prfMsg wotsRaw prog rem srem ls >>= fun res =>
          sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro rem srem ls _
    simp [detachedInteractPure, lazyInteract, StateT.run_pure]
  | query_bind q k ih =>
    intro rem srem ls hinv
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change 𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
            (query (spec := unifSpec) coin : ProbComp _) >>= fun x =>
            (simulateQ shared (detachedInteractPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ (k x) rem srem
              (reconstructDet ls p.1 p.2))).run ls.cache >>= fun res => pure (res, p)] =
          𝒮[(query (spec := unifSpec) coin : ProbComp _) >>= fun x =>
            lazyInteract D sgn baseH prfMsg wotsRaw (k x) rem srem ls >>= fun res =>
            sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
              pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)]
        rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro x
        exact ih x rem srem ls hinv
      | inr hq =>
        by_cases h0 : rem = 0
        · simp [detachedInteractPure, lazyInteract, h0, StateT.run_pure]
        · simp only [detachedInteractPure_hq, lazyInteract_hq, if_neg h0, simulateQ_bind, StateT.run_bind,
            bind_assoc]
          have hqc := evalSPMF_bind_left (lazyQuery_couple (D := D) (baseH := baseH) (prfMsg := prfMsg) hinv hq)
            (fun x => (simulateQ shared (detachedInteractPure sgn baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
              (k x.1.1.1) (rem - 1) srem x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
          simp only [bind_assoc, pure_bind] at hqc
          rw [hqc]
          apply evalSPMF_bind_congr_support; intro u hu
          exact ih u.1 (rem - 1) srem u.2 (lazyQuery_preserves_inv hinv hq hu).1
    | inr msg =>
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp [detachedInteractPure, lazyInteract, h0, StateT.run_pure]
      · simp only [detachedInteractPure_msg, lazyInteract_msg, if_neg h0, bind_assoc]
        have hsc := evalSPMF_bind_left (lazySignStep_couple (D := D) (sgn := sgn) (baseH := baseH) (prfMsg := prfMsg) hinv msg)
          (fun x => (simulateQ shared (detachedInteractPure sgn baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
            (k x.1.1.1) (rem - 1) (srem - 1) x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
        simp only [bind_assoc, pure_bind] at hsc
        rw [hsc]
        apply evalSPMF_bind_congr_support; intro u hu
        exact ih u.1 (rem - 1) (srem - 1) u.2 (lazySignStep_preserves_inv hinv msg hu).1

theorem lazyFinal_couple (D : Finset Query) (sgn : SignProg) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary bgs4Sizes) (v0 : CircuitVals) :
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] =
      𝒮[lazyFinal D sgn baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          pure (reconstructDet ls p.1 p.2)] := by
  have hpk : ∀ p ∈ support (sampleRem D [] (fun _ => none) v0),
      p.2.av topRootSite = v0.av topRootSite := fun p hp =>
    (vAgreeOn_of_mem_support_sampleRem hp).2 topRootSite (disclosed_topRootSite [] (fun _ => none))
  have h1 : 𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] =
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      let pk := pkRootOf (v0.av topRootSite)
      (simulateQ shared (detachedInteractPure sgn baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ (adv pk) Q (min Q LIFETIME)
        (reconstructDet (initLazySt v0) p.1 p.2))).run ∅ >>= fun u =>
        match u.1.1 with
        | some (some forgery, remAfter) =>
            if u.1.2.log.Contains forgery.message forgery.signature then pure u.1.2
            else
              (simulateQ shared (detachedRunHashPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩
                (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) u.1.2)).run u.2 >>=
              fun u2 => pure u2.1.2
        | _ => pure u.1.2] := by
    apply evalSPMF_bind_congr_support; intro p hp
    unfold detachedFinalPure
    rw [hpk p hp, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
    apply evalSPMF_bind_congr' _; intro u
    rcases u with ⟨⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩, c1⟩
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · dsimp only
      split_ifs
      · simp [StateT.run_pure]
      · rw [simulateQ_bind, StateT.run_bind, map_bind]
        apply evalSPMF_bind_congr' _; intro u2
        simp [StateT.run_pure]
  rw [h1]
  have hint := evalSPMF_bind_left (lazyInteract_couple (D := D) (sgn := sgn) (baseH := baseH)
    (prfMsg := prfMsg) (adv (pkRootOf (v0.av topRootSite))) Q (min Q LIFETIME) (initLazySt v0) (lazyInv_init wotsRaw v0))
    (fun x => match x.1.1.1 with
      | some (some forgery, remAfter) =>
          if x.1.1.2.log.Contains forgery.message forgery.signature then pure x.1.1.2
          else
            (simulateQ shared (detachedRunHashPure baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
              (cut (fun _ => 1) (verifyIdeal (forgery.message, pkRootOf (v0.av topRootSite), forgery.signature)) remAfter)
              x.1.1.2)).run x.1.2 >>= fun u2 => pure u2.1.2
      | _ => pure x.1.1.2)
  simp only [bind_assoc, pure_bind, initLazySt] at hint
  simp only [initLazySt] at hint ⊢
  rw [hint]
  unfold lazyFinal
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr_support; intro u hu
  have hinv1 : LazyInv wotsRaw u.2 := by
    have hpres : ∀ {α : Type} (prog : OracleComp (World + SigningSpec bgs4Sizes) α) rem srem ls,
        LazyInv wotsRaw ls → ∀ r ∈ support (lazyInteract D sgn baseH prfMsg wotsRaw prog rem srem ls),
        LazyInv wotsRaw r.2 := by
      intro α prog
      induction prog using OracleComp.inductionOn with
      | pure a => intro _ _ ls hi r hr; simp only [lazyInteract, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
      | query_bind q k ih =>
        intro rem srem ls hi r hr
        cases q with
        | inl qW =>
          cases qW with
          | inl coin =>
            change r ∈ support ((query (spec := unifSpec) coin : ProbComp _) >>= fun x => lazyInteract D sgn baseH prfMsg wotsRaw (k x) rem srem ls) at hr
            rcases (mem_support_bind_iff _ _ _).mp hr with ⟨x, _, hx⟩
            exact ih x rem srem ls hi r hx
          | inr hq =>
            change r ∈ support (if rem = 0 then pure (none, ls) else lazyQuery baseH wotsRaw ls hq >>= fun p => lazyInteract D sgn baseH prfMsg wotsRaw (k p.1) (rem - 1) srem p.2) at hr
            split_ifs at hr
            · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
            · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨p, hp, hkp⟩
              exact ih p.1 (rem - 1) srem p.2 (lazyQuery_preserves_inv hi hq hp).1 r hkp
        | inr msg =>
          change r ∈ support (if rem = 0 ∨ srem = 0 then pure (none, ls) else lazySignStep D sgn baseH prfMsg wotsRaw ls msg >>= fun p => lazyInteract D sgn baseH prfMsg wotsRaw (k p.1) (rem - 1) (srem - 1) p.2) at hr
          split_ifs at hr
          · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
          · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨p, hp, hkp⟩
            exact ih p.1 (rem - 1) (srem - 1) p.2 (lazySignStep_preserves_inv hi msg hp).1 r hkp
    exact hpres _ _ _ _ (lazyInv_init wotsRaw v0) u hu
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
        (cut (fun _ => 1) (verifyIdeal (forgery.message, pkRootOf (v0.av topRootSite), forgery.signature)) remAfter)
        ls1 hinv1) (fun x => pure x.1.1.2)
      simp only [bind_assoc, pure_bind] at hr ⊢
      refine Eq.trans ?_ hr
      apply evalSPMF_bind_congr' _; intro x
      rw [if_neg (show ¬ (reconstructDet ls1 x.1 x.2).log.Contains forgery.message forgery.signature from hc)]

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2
