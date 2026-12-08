import ShrincsGolfCandidate.M167_2832.SecDetachedB

/-!
# `M167_2832` Detached Game, Part C: Lock-Step Coupling & 3-Way Safe Split (`SecDetachedC.lean`)

On a valid, good forest, the real plain game is dominated by the detached game.
After integration the mask is forgotten. Only the cap and key-wide pad terms
are added to the unconditional three-way split.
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
open ShrincsGolfCandidate.M167_2832.CapReduce
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] allDomain sampleFullSecrets gameTrimmed gameTrimmedWithSk SecOverlay.fullOverlay

/-! ### 1. Helpers -/

theorem simulateQ_fixed_liftM' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := sorry

theorem eval_cut_some_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ (rem : Nat) (res : α),
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = some res →
      evalWithAnswerFn h p = res ∧
      ∀ q ∈ queriedOn h p, q ∈ queriedOn h (cut (fun _ => 1) p rem) := sorry

theorem queriedOn_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    queriedOn h (f <$> p) = queriedOn h p := sorry

/-! ### 2. Zero forgery when `finalBad = false` -/

/-- Allowed circuit queries can include misses. Only a winner's row can
bind there; all other joins have the ordinary inputs, except the deferred root. -/
private theorem allowed_binding (ω : FullSecrets M_FTS M_WOTS) (st : DetState)
    (hv : ValidForest ω.v ω.record) (hg : SecHonest.PadGood ω.record) (hc : SignedConsistent st.sd st.sw)
    {q : Query} {s : Site} {xs : List Node} {raw : BitVec 256}
    (allowed : allowedAns ω st q = some raw) (hf : frame q = some (s,xs))
    (hit : matchesOpeningSiteZ ω.v ω.record s raw) :
    xs = (parents s).map (openingLabel ω.v ω.record) ∧
      ∀ u ∈ parents s, DisclosedZ st.sd st.sw u := sorry

theorem verify_false_of_finalBad_false (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (hv : ValidForest ω.v ω.record) (hg : SecHonest.PadGood ω.record)
    (st1 : DetState) (hdi1 : DetInv ω base st1) (hbi1 : BadInv ω base st1)
    (forgery : Forgery M167Sizes) (remAfter : Nat)
    (hnotLog : ¬ st1.log.Contains forgery.message forgery.signature)
    (hfb : finalBad (evalDetHash ω base
      (cut (fun _ => 1) (idealProgram .verify (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature))
        remAfter) st1).2 = false) :
    evalWithAnswerFn (fullOverlayZ base ω)
      (verifyTrimmed (progWith signPlain) (pkRootOf (ω.v.av topRootSite)) st1.log forgery remAfter) = false := sorry

/-! ### 3. Lock-step coupling -/

theorem detachedInteract_fixed_bad_stays {β : Type} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (p' : OracleComp (World + SigningSpec M167Sizes) β) :
    ∀ (r0 s0 : Nat) (s : DetState), DetInv ω base s → BadInv ω base s → s.badNow = true →
      ∀ r' ∈ support (simulateQ (fixed base) (detachedInteract ω p' r0 s0 s)),
        DetInv ω base r'.2 ∧ BadInv ω base r'.2 ∧ r'.2.badNow = true := sorry

theorem fixed_interact_real_le_detached {α : Type} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (hv : ValidForest ω.v ω.record) (hg : SecHonest.PadGood ω.record) (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, DetInv ω base st → BadInv ω base st →
      ∀ (kReal : Option (α × SigningLog M167Sizes × Nat) → ProbComp Bool)
        (kDet : Option (α × Nat) × DetState → ProbComp Bool),
      (∀ res st', DetInv ω base st' → BadInv ω base st' →
        (st'.badNow = false →
          Pr[= true | kReal (res.map fun x => (x.1, st'.log, x.2))] ≤ Pr[= true | kDet (res, st')]) ∧
        (st'.badNow = true → Pr[= true | kDet (res, st')] = 1)) →
      Pr[= true | simulateQ (fixed (fullOverlayZ base ω))
          (interactTrimmed (progWith signPlain) ω.sk p rem srem st.log) >>= kReal] ≤
      Pr[= true | simulateQ (fixed base) (detachedInteract ω p rem srem st) >>= kDet] := sorry

theorem evalDetHash_badNow_mono {β : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p' : OracleComp HashSpec β) :
    ∀ (s0 : DetState), s0.badNow = true → (evalDetHash ω base p' s0).2.badNow = true := sorry

/-! ### 4. Main detached domination (`real_le_detached_plus_cap`) -/

noncomputable def kReal5b (h : Hash) (pk : PublicKey) :
    Option (Option (Forgery M167Sizes) × SigningLog M167Sizes × Nat) → ProbComp Bool := fun res =>
  match res with
  | none => pure false
  | some (none, _, _) => pure false
  | some (some forgery, log, remAfter) => pure (evalWithAnswerFn h (verifyTrimmed (progWith signPlain) pk log forgery remAfter))

noncomputable def kDet5b (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (pk : PublicKey) :
    Option (Option (Forgery M167Sizes) × Nat) × DetState → ProbComp Bool := fun r =>
  match r with
  | (some (some forgery, remAfter), st1) =>
      if st1.log.Contains forgery.message forgery.signature then pure (finalBad st1)
      else pure (finalBad (evalDetHash ω base
        (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st1).2)
  | (_, st1) => pure (finalBad st1)

theorem real_game_split (h : Hash) (sk : SecretKey) (pk : PublicKey) (Q : Nat) (adv : Adversary M167Sizes)
    (hkg : evalWithAnswerFn h ((progWith signPlain) .keygen sk) = some pk) :
    simulateQ (fixed h) (gameTrimmedWithSk (progWith signPlain) Q adv sk) =
      simulateQ (fixed h) (interactTrimmed (progWith signPlain) sk (adv pk) Q (min Q LIFETIME) []) >>= kReal5b h pk := sorry

theorem det_game_split (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (Q : Nat) (adv : Adversary M167Sizes)
    {w : PadSpine 3} (win : (ω.record detTopKey).outcome = .found w) :
    simulateQ (fixed base) (detachedGame ω Q adv) =
      simulateQ (fixed base) (detachedInteract ω (adv (pkRootOf (ω.v.av topRootSite))) Q (min Q LIFETIME)
        initDetState) >>= kDet5b ω base (pkRootOf (ω.v.av topRootSite)) := sorry

theorem kont5b_bad (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (pk : PublicKey)
    (res : Option (Option (Forgery M167Sizes) × Nat)) (st' : DetState) (hbt' : st'.badNow = true) :
    Pr[= true | kDet5b ω base pk (res, st')] = 1 := sorry

theorem kont5b_good (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (hv : ValidForest ω.v ω.record) (hg : SecHonest.PadGood ω.record)
    (res : Option (Option (Forgery M167Sizes) × Nat)) (st' : DetState)
    (hdi' : DetInv ω base st') (hbi' : BadInv ω base st') :
    Pr[= true | kReal5b (fullOverlayZ base ω) (pkRootOf (ω.v.av topRootSite))
        (res.map fun x => (x.1, st'.log, x.2))] ≤
      Pr[= true | kDet5b ω base (pkRootOf (ω.v.av topRootSite)) (res, st')] := sorry

/-- On a failed key generation the game returns `false` with no further call
(stated for abstract programs, so that nothing can evaluate the key generator). -/
private theorem game_keygen_none (h : Hash) (programs : Programs M167Sizes) (Q : Nat)
    (adv : Adversary M167Sizes) (sk : SecretKey)
    (hkg : evalWithAnswerFn h (programs .keygen sk) = none) :
    simulateQ (fixed h) (gameTrimmedWithSk programs Q adv sk) = pure false := sorry

theorem realOnSecrets_le_detachedZ (ω : FullSecrets M_FTS M_WOTS)
    (hv : ValidForest ω.v ω.record) (hg : SecHonest.PadGood ω.record) (base : Hash) (Q : Nat)
    (adv : Adversary M167Sizes) :
    Pr[= true | simulateQ (fixed (fullOverlayZ base ω)) (gameTrimmedWithSk (progWith signPlain) Q adv ω.sk)] ≤
    Pr[= true | simulateQ (fixed base) (detachedGameZ ω Q adv)] := sorry

/-- The detached experiment samples the original key distribution, including
all exhausted records. Its top failure branch does not call the adversary. -/
noncomputable def detachedWinZ (Q : Nat) (adv : Adversary M167Sizes) : ProbComp Bool :=
  sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
    (simulateQ shared (detachedGameZ ω Q adv)).run' ∅

theorem trimmed_plain_le_detached (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | trimmedPlainGood Q adv] ≤ Pr[= true | detachedWinZ Q adv] := sorry

theorem real_le_detached_plus_cap_pad (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | detachedWinZ Q adv] + fr 1 (2^145) + fr 1 (2^157) := sorry

/-! ### 5. `SafeSync` invariance & 3-way split (`finalBadOSafe`, `finalBadH`, `BadHalfCasc`) -/

/-- The `H_msg` part of `finalBad`. -/
noncomputable def finalBadH (st : DetState) : Bool := st.tag3.any (hmsgBadEntry st)

/-- The causal safe non-`H_msg` part of `finalBad`: `badNowSafe` or WOTS codeword collision. -/
noncomputable def finalBadOSafe (st : DetState) : Bool :=
  st.badNowSafe ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeHWots0 p.1.l.val p.2 = some cw0)
    | none => false)

/-- Averaged detached game law on final `DetState`. -/
noncomputable def detachedWinSt (Q : Nat) (adv : Adversary M167Sizes) : ProbComp DetState :=
  sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal ω Q adv)).run' ∅

noncomputable abbrev detachedWinStZ := detachedWinSt
noncomputable abbrev finalBadOSafeZ := finalBadOSafe
noncomputable abbrev finalBadHZ := finalBadH

theorem detachedWin_eq (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
      Pr[fun st => finalBad st = true | detachedWinSt Q adv] := sorry

private theorem evalDetHash_safeSync {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp HashSpec α) :
    ∀ st, SafeSync st → SafeSync (evalDetHash ω base p st).2 := sorry

private theorem detachedInteract_fixed_safeSync {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, SafeSync st →
      ∀ r ∈ support (simulateQ (fixed base) (detachedInteract ω p rem srem st)), SafeSync r.2 := sorry

theorem detachedFinal_fixed_safeSync (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (Q : Nat)
    (adv : Adversary M167Sizes) {st : DetState}
    (hst : st ∈ support (simulateQ (fixed base) (detachedFinal ω Q adv))) : SafeSync st := sorry

theorem detachedWinSt_safeSync (Q : Nat) (adv : Adversary M167Sizes) {st : DetState}
    (hst : st ∈ support (detachedWinSt Q adv)) : SafeSync st := sorry

/-- **3-way split of the detached game**: `finalBad` is covered by causal safe `finalBadOSafe`,
    `H_msg` forgery `finalBadH`, and the bad-tape half-cascade event `BadHalfCasc st.sd`. -/
theorem detachedWin_le_split3 (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] ≤
      Pr[fun st => finalBadOSafe st = true | detachedWinSt Q adv] +
      Pr[fun st => finalBadH st = true | detachedWinSt Q adv] +
      Pr[fun st => BadHalfCasc st.sd | detachedWinSt Q adv] := sorry

theorem detachedWinLeSplit3Z (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[= true | detachedWinZ Q adv] ≤
      Pr[fun st => finalBadOSafeZ st = true | detachedWinStZ Q adv] +
      Pr[fun st => finalBadHZ st = true | detachedWinStZ Q adv] +
      Pr[fun st => BadHalfCasc st.sd | detachedWinStZ Q adv] := sorry

end ShrincsGolfCandidate.M167_2832.SecDetached
