import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Overlay

/-!
# `S = 2,883 B` blind game, §4c (part 3): signing from secrets (`BlindGame2899/SignSecrets.lean`)

Derived from the accepted 2,881-byte leader's file of the same path; the layer-carry step of
`honestWotsSearch_fullOverlay` follows the earlier accepted family's `SignSecrets.lean` (both from the organizer's
Apache 2.0 repository). Carry1: the signature strips the top node (`topStripSig`, was `gcStripSig`); the honest
signer's layer search carries the table's targets (`signHtLoop skSeed (layerTgt tbl pos)`).

The `bgs9l5-2883` signer (`Scheme.signTryLoop`) is a **PR retry loop**: trial `i` queries `H_msg` at `R_i = R_0 + i`
(`R_0 = rOfAns (PRF_msg)`), and it is *accepted* only if the digest decodes **and** all four merged-input `H_wots`
searches succeed; otherwise the signer moves on to trial `i + 1` (at most `M_FTS = 2^25` trials). So the secret-side
signer is redesigned rather than transcribed:

* `plantedWots ω l pos`: the planted search result (`firstSome` over the planted prefix `ω.wotsRaw`; carry1: the
  reference digit-`0` decoder `decodeHWots0`, which the signer's target search over the shifted planted answers
  reproduces, `firstSome_carryShiftC`);
* `trialFromSecrets`, `signLoopFromSecrets`, `signFromSecrets`: the same retry loop over `base`'s `H_msg`
  answers and the planted searches;
* `honestWotsSearch_fullOverlay`: under `fullOverlay` every honest (merged-input) search **is** the planted one;
* `trialRejected_iff`: EXT-8's `TrialRejected` under `fullOverlay` is exactly "the secret trial returns `none`";
* **`eval_signIdeal_fullOverlay`**: `signIdeal` evaluated against `fullOverlay base ω` equals
  `signFromSecrets base ω`. The proof uses EXT-8's honest-signing dichotomy (`eval_signIdeal_honest`,
  `eval_signHtLoop_honest`, `eval_signHtLoop_none_honest`), not a re-execution of the signer.

**Sign-loop seam (EXT-11).** Everything here depends on the sign loop only through the *value* of
`evalWithAnswerFn h (signIdeal …)`, never through its query trace. EXT-11's memoized loop transfers through a
result-equality lemma (`evalWithAnswerFn_signTryLoopMemo_eq`) alone.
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
open ShrincsGolfCandidate.Carry1 (carryShift decodeTargetC)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-- Planted result of the layer-`l` `H_wots` search at position `pos`. -/
noncomputable def plantedWots {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (l : Fin D_LAYERS)
    (pos : Fin (2 ^ H_TOTAL)) : Option (Nat × WotsDigits) :=
  firstSome (decodeHWots0 l.val) (htSearchCap mWots l.val)
    (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (ω.wotsRaw (wotsLeafOfPos l pos)))

/-- One PR trial from secrets: `H_msg` from `base` at `R_i`, then the four planted searches. -/
noncomputable def trialFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) : Option (Bytes S_BYTES) :=
  match decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => none
  | some gd =>
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      match plantedWots ω ⟨0, by decide⟩ pos, plantedWots ω ⟨1, by decide⟩ pos,
          plantedWots ω ⟨2, by decide⟩ pos, plantedWots ω ⟨3, by decide⟩ pos with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          some (encodeSig (topStripSig (canonicalParsedSig ω.v gd ![cw0, cw1, cw2, cw3]
            (rAt (rOfAns (ω.prfMsg msg)) i) ![c0, c1, c2, c3])))
      | _, _, _, _ => none

/-- The PR retry loop from secrets: the first accepted trial in `[i, i + fuel)`. -/
noncomputable def signLoopFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) : Nat → Nat → Option (Bytes S_BYTES)
  | 0, _ => none
  | fuel + 1, i =>
      match trialFromSecrets base ω msg i with
      | some sig => some sig
      | none => signLoopFromSecrets base ω msg fuel (i + 1)

/-- Deterministic signing from secrets (`M_FTS` trials from `R_0`). -/
noncomputable def signFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) : Option (Bytes S_BYTES) :=
  signLoopFromSecrets base ω msg M_FTS 0

theorem eval_keygenIdeal_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    evalWithAnswerFn (fullOverlay base ω) (keygenIdeal ω.sk) = some (pkRootOf (ω.v.av topRootSite)) :=
  eval_keygenIdeal_honest (fullOverlay_agrees base ω)

/-! ### Trial-level facts -/

theorem trialFromSecrets_some {mFts mWots : Nat} {base : Hash} {ω : FullSecrets mFts mWots} {msg : Message}
    {i : Nat} {sig : Bytes S_BYTES} (h : trialFromSecrets base ω msg i = some sig) :
    ∃ (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩ = some (ctrs l, cws l)) ∧
      sig = encodeSig (topStripSig (canonicalParsedSig ω.v gd cws (rAt (rOfAns (ω.prfMsg msg)) i) ctrs)) := by
  unfold trialFromSecrets at h
  cases hd : decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => rw [hd] at h; cases h
  | some gd =>
    rw [hd] at h
    dsimp only at h
    generalize h0 : plantedWots ω ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o0 at h
    generalize h1 : plantedWots ω ⟨1, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o1 at h
    generalize h2 : plantedWots ω ⟨2, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o2 at h
    generalize h3 : plantedWots ω ⟨3, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o3 at h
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
    (hd : decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd)
    (hS : ∀ l : Fin D_LAYERS, plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩ = some (ctrs l, cws l)) :
    trialFromSecrets base ω msg i =
      some (encodeSig (topStripSig (canonicalParsedSig ω.v gd cws (rAt (rOfAns (ω.prfMsg msg)) i) ctrs))) := by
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

/-- A secret trial returns `none` iff (it does not decode, or some planted search is exhausted). -/
theorem trialFromSecrets_eq_none_iff {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecrets base ω msg i = none ↔
      ∀ gd, decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd →
        ∃ l : Fin D_LAYERS, plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩ = none := by
  constructor
  · intro hnone gd hd
    by_contra hall
    push_neg at hall
    have hS : ∀ l : Fin D_LAYERS, ∃ p, plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩ = some p :=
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
    (msg : Message) {j : Nat} {sig : Bytes S_BYTES} (hj : trialFromSecrets base ω msg j = some sig) :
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
    ∀ fuel i0 (sig : Bytes S_BYTES), signLoopFromSecrets base ω msg fuel i0 = some sig →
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

/-- Under `fullOverlay`, every honest merged-input `H_wots` search is the planted one. -/
theorem honestWotsSearch_fullOverlay {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS)
    (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) :
    honestWotsSearch (fullOverlay base ω) ω.v (wotsLeafOfPos l pos) = plantedWots ω l pos := by
  unfold honestWotsSearch plantedWots
  let w := wotsLeafOfPos l pos
  let k := htSearchCap M_WOTS l.val
  have hkEq : htMaxCtr l.val = k := (htSearchCap_M_WOTS l.val l.isLt).symm
  let raw0 : Fin k → BitVec 256 := vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw w)
  let rawC : Fin k → BitVec 256 := fun i => carryShift w.l.val (topDigitV ω.v w) (raw0 i)
  have hev := eval_searchLoop_eq_firstSome (fullOverlay base ω)
    (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgPair ω.v w).1 (honestMsgPair ω.v w).2)
    (decodeTargetC w.l.val (topDigitV ω.v w)) k 0 rawC
    (fun c hc => by
      rw [Nat.zero_add]
      have hc0 : inSearchPrefix (decodeHWots0 w.l.val) k raw0 c.val := by
        refine ⟨hc.1, fun j hj => ?_⟩
        have h := hc.2 j hj
        rwa [decodeTargetC_carryShift (topDigitV_lt ω.v w)] at h
      exact fullOverlay_wireHWots M_WOTS_le_pow24 base ω w c hc0)
  change evalWithAnswerFn (fullOverlay base ω) (searchLoop
      (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgPair ω.v w).1 (honestMsgPair ω.v w).2)
      (decodeTargetC w.l.val (topDigitV ω.v w)) (htMaxCtr l.val) 0) = _
  have hmap0 : ∀ o : Option (Nat × WotsDigits), (fun p : Nat × WotsDigits => (0 + p.1, p.2)) <$> o = o := by
    intro o; cases o <;> simp
  rw [hkEq, hev, hmap0]
  exact firstSome_carryShiftC (topDigitV_lt ω.v w) k raw0

/-- EXT-8's `TrialRejected` under `fullOverlay` is "the secret trial returns `none`". -/
theorem trialRejected_iff {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS) (msg : Message) (i : Nat) :
    TrialRejected (fullOverlay base ω) ω.v (rOfAns (ω.prfMsg msg)) msg i ↔
      trialFromSecrets base ω msg i = none := by
  rw [trialFromSecrets_eq_none_iff]
  unfold TrialRejected
  simp only [decodeHMsgV_fullOverlay_wireHMsg, honestWotsSearch_fullOverlay]

attribute [local irreducible] bgsSignFtsM signHtLoop

/-- Signer side: if every trial in `[i0, j)` is rejected and trial `j` is accepted, the honest retry loop succeeds. -/
theorem signTryLoop_isSome_of_accept {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) {tbl : Nat → Nat → BitVec 256} (htbl : TopCanon h skSeed tbl)
    (r0 : RVal) (msg : Message) {j : Nat} {gd : GoodDigest}
    (hdj : decodeHMsgV v (h (wireHMsg (rAt r0 j) msg)) = some gd)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩)).isSome) :
    ∀ fuel i0, i0 ≤ j → j < i0 + fuel → (∀ k, i0 ≤ k → k < j → TrialRejected h v r0 msg k) →
      (evalWithAnswerFn h (signTryLoop skSeed tbl r0 msg fuel i0)).isSome := by
  intro fuel
  induction fuel with
  | zero => intro i0 h1 h2 _; omega
  | succ fuel ih =>
    intro i0 h1 h2 hrej
    unfold signTryLoop
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, decodeHMsgT_eq_V hag htbl]
    by_cases hij : i0 = j
    · subst hij
      rw [hdj]
      dsimp only
      simp only [evalWithAnswerFn_bind]
      rw [eval_bgsSignFtsM_honest hag gd]
      dsimp only
      rw [evalWithAnswerFn_signHtLoopG_gd h skSeed tbl htbl (layerTgt tbl gd.pos.toNat) gd]
      cases hht : evalWithAnswerFn h (signHtLoop skSeed (layerTgt tbl gd.pos.toNat) D_LAYERS gd.pos.toNat
          (forestChildren v ⟨gd.pos.toNat, gd.pos.isLt⟩) [] [] [] []) with
      | none =>
        exfalso
        obtain ⟨l, hl⟩ := eval_signHtLoop_none_honest hag ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.inRange _
          (layerTgt_eq_V hag htbl ⟨gd.pos.toNat, gd.pos.isLt⟩) [] [] [] hht
        have := haj l; rw [hl] at this; cases this
      | some htRes =>
        rcases htRes with ⟨s1s, oths, auths, ctrsHt⟩
        simp
    · have hrejI := hrej i0 le_rfl (by omega)
      have ihI := ih (i0 + 1) (by omega) (by omega) (fun k hk1 hk2 => hrej k (by omega) hk2)
      cases hdec : decodeHMsgV v (h (wireHMsg (rAt r0 i0) msg)) with
      | none => exact ihI
      | some gd0 =>
        dsimp only
        simp only [evalWithAnswerFn_bind]
        rw [eval_bgsSignFtsM_honest hag gd0]
        dsimp only
        rw [evalWithAnswerFn_signHtLoopG_gd h skSeed tbl htbl (layerTgt tbl gd0.pos.toNat) gd0]
        cases hht : evalWithAnswerFn h (signHtLoop skSeed (layerTgt tbl gd0.pos.toNat) D_LAYERS gd0.pos.toNat
            (forestChildren v ⟨gd0.pos.toNat, gd0.pos.isLt⟩) [] [] [] []) with
        | none => exact ihI
        | some htRes =>
          exfalso
          rcases htRes with ⟨s1s, oths, auths, ctrsHt⟩
          obtain ⟨ctrs, cws, hS, _⟩ :=
            eval_signHtLoop_honest hag ⟨gd0.pos.toNat, gd0.pos.isLt⟩ gd0.inRange _
              (layerTgt_eq_V hag htbl ⟨gd0.pos.toNat, gd0.pos.isLt⟩) [] [] [] s1s oths auths ctrsHt hht
          obtain ⟨l, hl⟩ := hrejI gd0 hdec
          rw [hS l] at hl; cases hl

/-- `signIdealPlain` succeeds as soon as its retry loop does. -/
theorem signIdealPlain_isSome_of_loop {h : Hash} {sk : SecretKey} {msg : Message}
    (hl : (evalWithAnswerFn h (signTryLoop (skSeedOf sk) (evalWithAnswerFn h (topTableM (skSeedOf sk)))
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0)).isSome) :
    (evalWithAnswerFn h (signIdealPlain (sk, msg))).isSome := by
  unfold signIdealPlain
  dsimp only
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  cases ht : evalWithAnswerFn h (signTryLoop (skSeedOf sk) (evalWithAnswerFn h (topTableM (skSeedOf sk)))
      (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0) with
  | none => rw [ht] at hl; cases hl
  | some res =>
    rcases res with ⟨r, fts, s1s, oths, auths, ctrsHt⟩
    rfl

/-- **Soundness of `signIdeal` against `fullOverlay`** (2,899 B, SIGN-CAP `K = 14`):
    whenever `signIdeal` returns `some sig`, `signFromSecrets` returns `some sig`. -/
theorem eval_signIdeal_fullOverlay_some (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message)
    {sig : Bytes S_BYTES}
    (hsg : evalWithAnswerFn (fullOverlay base ω) (signIdeal (ω.sk, msg)) = some sig) :
    signFromSecrets base ω msg = some sig := by
  have hag : AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := fullOverlay_agrees base ω
  set r0 := rOfAns (ω.prfMsg msg) with hr0
  have hr : rOfAns ((fullOverlay base ω) (wirePrfMsg (skPrfOf ω.sk) msg)) = r0 := by
    rw [fullOverlay_wirePrfMsg]
  obtain ⟨i, gd, ctrs, cws, hi, hrej, hd, hS, hsig⟩ := eval_signIdeal_honest hag hsg
  simp only [hr] at hrej hd hsig
  rw [decodeHMsgV_fullOverlay_wireHMsg] at hd
  have hS' : ∀ l : Fin D_LAYERS, plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩ = some (ctrs l, cws l) :=
    fun l => (honestWotsSearch_fullOverlay base ω _ l).symm.trans (hS l)
  have htri : trialFromSecrets base ω msg i = some sig := by
    rw [trialFromSecrets_of_accept hd hS', hsig]
  exact signLoopFromSecrets_of_first base ω msg htri M_FTS 0 (Nat.zero_le _) (by omega)
    (fun k _ hk => (trialRejected_iff base ω msg k).1 (hrej k hk))


/-- **`signIdealPlain` against `fullOverlay` is `signFromSecrets`** (2,899 B, PR retry loop). -/
theorem eval_signIdealPlain_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω) (signIdealPlain (ω.sk, msg)) = signFromSecrets base ω msg := by
  have hag : AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := fullOverlay_agrees base ω
  set r0 := rOfAns (ω.prfMsg msg) with hr0
  have hr : rOfAns ((fullOverlay base ω) (wirePrfMsg (skPrfOf ω.sk) msg)) = r0 := by
    rw [fullOverlay_wirePrfMsg]
  cases hsg : evalWithAnswerFn (fullOverlay base ω) (signIdealPlain (ω.sk, msg)) with
  | some sig =>
    obtain ⟨i, gd, ctrs, cws, hi, hrej, hd, hS, hsig⟩ := eval_signIdealPlain_honest hag hsg
    simp only [hr] at hrej hd hsig
    rw [decodeHMsgV_fullOverlay_wireHMsg] at hd
    have hS' : ∀ l : Fin D_LAYERS, plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩ = some (ctrs l, cws l) :=
      fun l => (honestWotsSearch_fullOverlay base ω _ l).symm.trans (hS l)
    have htri : trialFromSecrets base ω msg i = some sig := by
      rw [trialFromSecrets_of_accept hd hS', hsig]
    symm
    exact signLoopFromSecrets_of_first base ω msg htri M_FTS 0 (Nat.zero_le _) (by omega)
      (fun k _ hk => (trialRejected_iff base ω msg k).1 (hrej k hk))
  | none =>
    symm
    cases hsl : signFromSecrets base ω msg with
    | none => rfl
    | some sig =>
      exfalso
      obtain ⟨j, _, hj, hrej, hjs⟩ := signLoopFromSecrets_some base ω msg M_FTS 0 sig hsl
      obtain ⟨gd, ctrs, cws, hd, hS, _⟩ := trialFromSecrets_some hjs
      have hd' : decodeHMsgV ω.v ((fullOverlay base ω) (wireHMsg (rAt r0 j) msg)) = some gd := by
        rw [decodeHMsgV_fullOverlay_wireHMsg]; exact hd
      have haj : ∀ l : Fin D_LAYERS,
          (honestWotsSearch (fullOverlay base ω) ω.v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩)).isSome := by
        intro l; rw [honestWotsSearch_fullOverlay, hS l]; rfl
      have hloop := signTryLoop_isSome_of_accept hag (topTable_canon _ _) r0 msg hd' haj M_FTS 0 (Nat.zero_le _) (by omega)
        (fun k _ hk => (trialRejected_iff base ω msg k).2 (hrej k (Nat.zero_le _) hk))
      rw [← hr] at hloop
      have hsome := signIdealPlain_isSome_of_loop hloop
      rw [hsg] at hsome
      cases hsome

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.honestWotsSearch_fullOverlay
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.trialRejected_iff
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.eval_signIdeal_fullOverlay_some
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.eval_signIdealPlain_fullOverlay
