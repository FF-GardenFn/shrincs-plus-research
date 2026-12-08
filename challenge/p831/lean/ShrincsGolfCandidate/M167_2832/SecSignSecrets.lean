-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecOverlay
import ShrincsGolfCandidate.M167_2832.SecHonest

/-!
# `M167_2832` Signing From Secrets (`SecSignSecrets.lean`)

Zero dependency on `Bgs4.Scheme`. Connects `signIdeal` / `signIdealPlain` evaluated on
`fullOverlay base ω` to the secret-side retry loop `signFromSecrets base ω` (which queries
`base` only on `H_msg` and reads the four planted WOTS search prefixes from `ω.wotsRaw`).
-/

namespace ShrincsGolfCandidate.M167_2832.SecSignSecrets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-- Planted result of the layer-`l` `H_wots` search at position `pos`. -/
noncomputable def plantedWots {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (l : Fin D_LAYERS)
    (pos : Fin (2 ^ H_TOTAL)) : Option (Nat × WotsDigits) :=
  firstSome (decodeHWots0 l.val) (htSearchCap mWots l.val)
    (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (ω.wotsRaw (wotsLeafOfPos l pos)))

/-- One PR trial from secrets: `H_msg` from `base` at `R_i`, then the four planted searches. -/
noncomputable def trialFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) : Option CompactSig :=
  match decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => none
  | some gd =>
      let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
      match plantedWots ω ⟨0, by decide⟩ pos, plantedWots ω ⟨1, by decide⟩ pos,
          plantedWots ω ⟨2, by decide⟩ pos, plantedWots ω ⟨3, by decide⟩ pos with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          some (encodeCompactSig (canonicalParsedSig ω.v gd ![cw0, cw1, cw2, cw3]
            (rAt (rOfAns (ω.prfMsg msg)) i) ![c0, c1, c2, c3] ω.spine))
      | _, _, _, _ => none

/-- The PR retry loop from secrets: the first accepted trial in `[i, i + fuel)`. -/
noncomputable def signLoopFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) : Nat → Nat → Option CompactSig
  | 0, _ => none
  | fuel + 1, i =>
      match trialFromSecrets base ω msg i with
      | some sig => some sig
      | none => signLoopFromSecrets base ω msg fuel (i + 1)

/-- Deterministic signing from secrets (`M_FTS` trials from `R_0`). -/
noncomputable def signFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) : Option CompactSig :=
  match ω.top.outcome with
  | .exhausted => none
  | .found _ => signLoopFromSecrets base ω msg M_FTS 0

theorem signFromSecrets_of_win {m n : Nat} (base : Hash) (ω : FullSecrets m n) (msg : Message)
    {a : TopTrial} (hw : ω.top.outcome = .found a) :
    signFromSecrets base ω msg = signLoopFromSecrets base ω msg M_FTS 0 := by
  rw [signFromSecrets, hw]

theorem signFromSecrets_of_exhausted {m n : Nat} (base : Hash) (ω : FullSecrets m n) (msg : Message)
    (hw : ω.top.outcome = .exhausted) : signFromSecrets base ω msg = none := by
  rw [signFromSecrets, hw]

theorem eval_keygenIdeal_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (ok : ValidTopRecord ω.v ω.top) :
    evalWithAnswerFn (fullOverlay base ω) (keygenIdeal ω.sk) =
      match ω.top.outcome with
      | .exhausted => none
      | .found _ => some (pkRootOf (ω.v.av topRootSite)) :=
  eval_keygenIdeal_honest (fullOverlay_agrees base ω ok)

/-! ### Trial-level facts -/

theorem trialFromSecrets_some {mFts mWots : Nat} {base : Hash} {ω : FullSecrets mFts mWots} {msg : Message}
    {i : Nat} {sig : CompactSig} (h : trialFromSecrets base ω msg i = some sig) :
    ∃ (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, plantedWots ω l (htPosToFin gd.htPos) = some (ctrs l, cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSig ω.v gd cws (rAt (rOfAns (ω.prfMsg msg)) i) ctrs ω.spine) := by
  unfold trialFromSecrets at h
  cases hd : decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => rw [hd] at h; cases h
  | some gd =>
    rw [hd] at h
    dsimp only at h
    generalize h0 : plantedWots ω ⟨0, by decide⟩ (htPosToFin gd.htPos) = o0 at h
    generalize h1 : plantedWots ω ⟨1, by decide⟩ (htPosToFin gd.htPos) = o1 at h
    generalize h2 : plantedWots ω ⟨2, by decide⟩ (htPosToFin gd.htPos) = o2 at h
    generalize h3 : plantedWots ω ⟨3, by decide⟩ (htPosToFin gd.htPos) = o3 at h
    rcases o0 with _ | ⟨c0, cw0⟩
    · revert h; simp
    rcases o1 with _ | ⟨c1, cw1⟩
    · revert h; simp
    rcases o2 with _ | ⟨c2, cw2⟩
    · revert h; simp
    rcases o3 with _ | ⟨c3, cw3⟩
    · revert h; simp
    simp only at h
    refine ⟨gd, ![c0, c1, c2, c3], ![cw0, cw1, cw2, cw3], rfl, ?_, (Option.some.inj h).symm⟩
    intro l
    fin_cases l
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem trialFromSecrets_of_accept {mFts mWots : Nat} {base : Hash} {ω : FullSecrets mFts mWots}
    {msg : Message} {i : Nat} {gd : GoodDigest} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hd : decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd)
    (hS : ∀ l : Fin D_LAYERS, plantedWots ω l (htPosToFin gd.htPos) = some (ctrs l, cws l)) :
    trialFromSecrets base ω msg i =
      some (encodeCompactSig (canonicalParsedSig ω.v gd cws (rAt (rOfAns (ω.prfMsg msg)) i) ctrs ω.spine)) := by
  unfold trialFromSecrets
  rw [hd]
  dsimp only
  rw [hS ⟨0, by decide⟩, hS ⟨1, by decide⟩, hS ⟨2, by decide⟩, hS ⟨3, by decide⟩]
  dsimp only
  have hctrsEq : ![ctrs ⟨0, by decide⟩, ctrs ⟨1, by decide⟩, ctrs ⟨2, by decide⟩, ctrs ⟨3, by decide⟩] = ctrs := by
    funext l; fin_cases l <;> rfl
  have hcwsEq : ![cws ⟨0, by decide⟩, cws ⟨1, by decide⟩, cws ⟨2, by decide⟩, cws ⟨3, by decide⟩] = cws := by
    funext l; fin_cases l <;> rfl
  rw [hctrsEq, hcwsEq]

theorem trialFromSecrets_eq_none_iff {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecrets base ω msg i = none ↔
      ∀ gd, decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd →
        ∃ l : Fin D_LAYERS, plantedWots ω l (htPosToFin gd.htPos) = none := by
  constructor
  · intro hnone gd hd
    by_contra hall
    push Not at hall
    have hS : ∀ l : Fin D_LAYERS, ∃ p, plantedWots ω l (htPosToFin gd.htPos) = some p :=
      fun l => Option.ne_none_iff_exists'.mp (hall l)
    choose p hp using hS
    have := trialFromSecrets_of_accept (ctrs := fun l => (p l).1) (cws := fun l => (p l).2) hd
      (fun l => by rw [hp l])
    rw [hnone] at this; cases this
  · intro hrej
    cases hs : trialFromSecrets base ω msg i with
    | none => rfl
    | some sig =>
      exfalso
      obtain ⟨gd, ctrs, cws, hd, hS, _⟩ := trialFromSecrets_some hs
      obtain ⟨l, hl⟩ := hrej gd hd
      rw [hS l] at hl; cases hl

/-! ### Loop-level facts -/

theorem signLoopFromSecrets_of_first {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) {j : Nat} {sig : CompactSig} (hj : trialFromSecrets base ω msg j = some sig) :
    ∀ fuel i0, i0 ≤ j → j < i0 + fuel →
      (∀ k, i0 ≤ k → k < j → trialFromSecrets base ω msg k = none) →
      signLoopFromSecrets base ω msg fuel i0 = some sig := by
  intro fuel
  induction fuel with
  | zero => intro i0 h1 h2 _; omega
  | succ fuel ih =>
    intro i0 h1 h2 hrej
    unfold signLoopFromSecrets
    by_cases hij : i0 = j
    · subst hij; rw [hj]
    · rw [hrej i0 le_rfl (by omega)]
      exact ih (i0 + 1) (by omega) (by omega) (fun k hk1 hk2 => hrej k (by omega) hk2)

theorem signLoopFromSecrets_some {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    ∀ fuel i0 (sig : CompactSig), signLoopFromSecrets base ω msg fuel i0 = some sig →
      ∃ j, i0 ≤ j ∧ j < i0 + fuel ∧ (∀ k, i0 ≤ k → k < j → trialFromSecrets base ω msg k = none) ∧
        trialFromSecrets base ω msg j = some sig := by
  intro fuel
  induction fuel with
  | zero => intro i0 sig h; simp [signLoopFromSecrets] at h
  | succ fuel ih =>
    intro i0 sig h
    unfold signLoopFromSecrets at h
    cases ht : trialFromSecrets base ω msg i0 with
    | some s =>
      rw [ht] at h
      simp only at h
      exact ⟨i0, le_rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), by rw [ht]; exact h⟩
    | none =>
      rw [ht] at h
      obtain ⟨j, hj1, hj2, hrej, hjs⟩ := ih (i0 + 1) sig h
      refine ⟨j, by omega, by omega, fun k hk1 hk2 => ?_, hjs⟩
      by_cases hk : k = i0
      · subst hk; exact ht
      · exact hrej k (by omega) hk2

/-! ### `fullOverlay` evaluation -/

private theorem firstSome_carryShift (l carry : Nat) (hc : carry < htCarryT l) :
    ∀ (k : Nat) (raw : Fin k → BitVec 256),
      firstSome (decodeHWotsTarget l carry) k (fun i => carryShift l carry (raw i)) =
        firstSome (decodeHWots0 l) k raw := by
  intro k
  induction k with
  | zero => intro raw; simp [firstSome]
  | succ k ih =>
    intro raw
    simp only [firstSome, decodeHWotsTarget_carryShift l carry hc]
    cases decodeHWots0 l (raw 0) with
    | some v => rfl
    | none => rw [ih (fun i => raw i.succ)]

theorem honestWotsSearch_fullOverlay {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS)
    (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) :
    honestWotsSearch (fullOverlay base ω) ω.v (wotsLeafOfPos l pos) = plantedWots ω l pos := by
  unfold honestWotsSearch plantedWots
  let w := wotsLeafOfPos l pos
  let k := htSearchCap M_WOTS l.val
  have hkEq : htMaxCtr l.val = k := (htSearchCap_M_WOTS l.val).symm
  let raw0 : Fin k → BitVec 256 := vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw w)
  let rawC : Fin k → BitVec 256 := fun i => carryShift w.l.val (auth0CarryOf ω.v w) (raw0 i)
  have hev := eval_searchLoop_eq_firstSome (fullOverlay base ω)
    (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgPair ω.v w).1 (honestMsgPair ω.v w).2)
    (decodeHWotsTarget w.l.val (auth0CarryOf ω.v w)) k 0 rawC
    (fun c hc => by
      rw [Nat.zero_add]
      have hc0 : inSearchPrefix (decodeHWots0 w.l.val) k raw0 c.val := by
        refine ⟨hc.1, fun j hj => ?_⟩
        have h := hc.2 j hj
        rwa [decodeHWotsTarget_carryShift w.l.val (auth0CarryOf ω.v w) (auth0CarryOf_lt ω.v w)] at h
      exact fullOverlay_wireHWots M_WOTS_le_pow24 base ω w c hc0)
  change evalWithAnswerFn (fullOverlay base ω) (searchLoop
      (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgPair ω.v w).1 (honestMsgPair ω.v w).2)
      (decodeHWotsTarget w.l.val (auth0CarryOf ω.v w)) (htMaxCtr l.val) 0) = _
  have hmap0 : ∀ o : Option (Nat × WotsDigits), (fun p : Nat × WotsDigits => (0 + p.1, p.2)) <$> o = o := by
    intro o; cases o <;> simp
  rw [hkEq, hev, hmap0]
  exact firstSome_carryShift w.l.val (auth0CarryOf ω.v w) (auth0CarryOf_lt ω.v w) k raw0

theorem trialRejected_iff {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS) (msg : Message) (i : Nat) :
    TrialRejected (fullOverlay base ω) ω.v (rOfAns (ω.prfMsg msg)) msg i ω.spine ↔
      trialFromSecrets base ω msg i = none := by
  rw [trialFromSecrets_eq_none_iff]
  unfold TrialRejected
  simp only [fullOverlay_wireHMsg, honestWotsSearch_fullOverlay]

private theorem loop_of_honest (base : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (msg : Message) {sig : CompactSig} {a : TopTrial} (hw : ω.top.outcome = .found a)
    (h : let sp := some (a.spine (.ofVals ω.v))
         let r0 := rOfAns ((fullOverlay base ω) (wirePrfMsg (skPrfOf ω.sk) msg))
         ∃ (i : Nat) (gd : GoodDigest) (cs : Fin D_LAYERS → Nat) (ws : Fin D_LAYERS → WotsDigits),
           i < M_FTS ∧ (∀ k < i, TrialRejected (fullOverlay base ω) ω.v r0 msg k sp) ∧
           decodeHMsgTarget (l3CarryWith ω.v sp) ((fullOverlay base ω) (wireHMsg (rAt r0 i) msg)) = some gd ∧
           (∀ l, honestWotsSearch (fullOverlay base ω) ω.v (wotsLeafOfPos l (htPosToFin gd.htPos)) =
             some (cs l, ws l)) ∧ sig = encodeCompactSig (canonicalParsedSig ω.v gd ws (rAt r0 i) cs sp)) :
    signLoopFromSecrets base ω msg M_FTS 0 = some sig := by
  have sp : ω.spine = some (a.spine (.ofVals ω.v)) := by rw [FullSecrets.spine, hw]
  obtain ⟨i, gd, cs, ws, hi, prev, hd, hs, wire⟩ := h
  simp only [← sp, fullOverlay_wirePrfMsg, fullOverlay_wireHMsg] at prev hd wire
  have planted : ∀ l, plantedWots ω l (htPosToFin gd.htPos) = some (cs l, ws l) :=
    fun l => (honestWotsSearch_fullOverlay base ω _ l).symm.trans (hs l)
  have trial : trialFromSecrets base ω msg i = some sig := by
    rw [trialFromSecrets_of_accept hd planted, wire]
  exact signLoopFromSecrets_of_first base ω msg trial M_FTS 0 (Nat.zero_le _) (by omega)
    (fun k _ hk => (trialRejected_iff base ω msg k).mp (prev k hk))

/-- A successful memoized signature agrees byte for byte with the secret loop. -/
theorem eval_signIdeal_fullOverlay_some (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message)
    (ok : ValidTopRecord ω.v ω.top) {sig : CompactSig}
    (hsg : evalWithAnswerFn (fullOverlay base ω) (signIdeal ω.sk msg) = some sig) :
    signFromSecrets base ω msg = some sig := by
  have ag := fullOverlay_agrees base ω ok
  cases hw : ω.top.outcome with
  | exhausted =>
    have hsg' : evalWithAnswerFn (fullOverlay base ω) (signIdealWithFuel M_FTS ω.sk msg) = some sig := hsg
    rw [eval_signMemoWithFuel_exhausted ag hw] at hsg'
    cases hsg'
  | found a =>
    rw [signFromSecrets_of_win base ω msg hw]
    exact loop_of_honest base ω msg hw (eval_signIdeal_honest ag hw hsg)

/-- Both failure reasons and the successful compact output agree with the plain signer. -/
theorem eval_signIdealPlain_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message)
    (ok : ValidTopRecord ω.v ω.top) :
    evalWithAnswerFn (fullOverlay base ω) (signIdealPlain ω.sk msg) = signFromSecrets base ω msg := by
  have ag := fullOverlay_agrees base ω ok
  cases hw : ω.top.outcome with
  | exhausted =>
    rw [signFromSecrets_of_exhausted base ω msg hw]
    exact eval_signPlainWithFuel_exhausted ag hw msg M_FTS
  | found a =>
    rw [signFromSecrets_of_win base ω msg hw]
    have sp : ω.spine = some (a.spine (.ofVals ω.v)) := by rw [FullSecrets.spine, hw]
    cases hsg : evalWithAnswerFn (fullOverlay base ω) (signIdealPlain ω.sk msg) with
    | some sig => exact (loop_of_honest base ω msg hw (eval_signIdealPlain_honest ag hw hsg)).symm
    | none =>
      cases hsl : signLoopFromSecrets base ω msg M_FTS 0 with
      | none => rfl
      | some sig =>
        exfalso
        obtain ⟨j, _, hj, prev, trial⟩ := signLoopFromSecrets_some base ω msg M_FTS 0 sig hsl
        obtain ⟨gd, cs, ws, hd, hs, _⟩ := trialFromSecrets_some trial
        have accepted : ∀ l : Fin D_LAYERS,
            (honestWotsSearch (fullOverlay base ω) ω.v (wotsLeafOfPos l (htPosToFin gd.htPos))).isSome := by
          intro l; rw [honestWotsSearch_fullOverlay, hs l]; rfl
        have someSig := signIdealPlain_isSome_of_accept ag hw (j := j) (gd := gd) (by omega)
          (by simpa only [← sp, fullOverlay_wirePrfMsg, fullOverlay_wireHMsg] using hd)
          accepted (fun k hk => by
            rw [← sp, fullOverlay_wirePrfMsg]
            exact (trialRejected_iff base ω msg k).mpr (prev k (Nat.zero_le _) hk))
        rw [hsg] at someSig
        cases someSig

end ShrincsGolfCandidate.M167_2832.SecSignSecrets
