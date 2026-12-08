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

attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] searchLoop searchPadM padNonzeroM ordinaryL3HeapM buildL3HeapM
  keygenIdeal signIdeal signIdealPlain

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
          some (encodeCompactSig (canonicalParsedSigZ ω.v ω.f gd ![cw0, cw1, cw2, cw3]
            (rAt (rOfAns (ω.prfMsg msg)) i) ![c0, c1, c2, c3]))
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

noncomputable abbrev trialFromSecretsZ {m n : Nat} := @trialFromSecrets m n
noncomputable abbrev signFromSecretsZ {m n : Nat} := @signFromSecrets m n

theorem signFromSecrets_of_win {m n : Nat} (base : Hash) (ω : FullSecrets m n) (msg : Message)
    {w : PadSpine 3} (hw : ω.top.outcome = .found w) :
    signFromSecrets base ω msg = signLoopFromSecrets base ω msg M_FTS 0 := sorry

theorem signFromSecrets_of_exhausted {m n : Nat} (base : Hash) (ω : FullSecrets m n) (msg : Message)
    (hw : ω.top.outcome = .exhausted) : signFromSecrets base ω msg = none := sorry

theorem eval_keygenIdeal_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (hv : ValidForest ω.v ω.f) :
    evalWithAnswerFn (fullOverlay base ω) (keygenIdeal ω.sk) =
      match ω.top.outcome with | .exhausted => none | .found _ => some (pkRootOf (ω.v.av topRootSite)) := sorry

theorem eval_keygenIdeal_fullOverlayZ {mFts mWots : Nat} (base : Hash) (ω : FullSecretsZ mFts mWots)
    (hv : ValidForest ω.v ω.f) :
    evalWithAnswerFn (fullOverlayZ base ω) (keygenIdeal ω.sk) =
      match ω.top.outcome with | .exhausted => none | .found _ => some (pkRootOf (ω.v.av topRootSite)) := sorry

/-! ### Trial-level facts -/

theorem trialFromSecrets_some {mFts mWots : Nat} {base : Hash} {ω : FullSecrets mFts mWots} {msg : Message}
    {i : Nat} {sig : CompactSig} (h : trialFromSecrets base ω msg i = some sig) :
    ∃ (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, plantedWots ω l (htPosToFin gd.htPos) = some (ctrs l, cws l)) ∧
      sig = encodeCompactSig (canonicalParsedSigZ ω.v ω.f gd cws (rAt (rOfAns (ω.prfMsg msg)) i) ctrs) := sorry

theorem trialFromSecrets_of_accept {mFts mWots : Nat} {base : Hash} {ω : FullSecrets mFts mWots}
    {msg : Message} {i : Nat} {gd : GoodDigest} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hd : decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd)
    (hS : ∀ l : Fin D_LAYERS, plantedWots ω l (htPosToFin gd.htPos) = some (ctrs l, cws l)) :
    trialFromSecrets base ω msg i =
      some (encodeCompactSig (canonicalParsedSigZ ω.v ω.f gd cws (rAt (rOfAns (ω.prfMsg msg)) i) ctrs)) := sorry

theorem trialFromSecrets_eq_none_iff {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecrets base ω msg i = none ↔
      ∀ gd, decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd →
        ∃ l : Fin D_LAYERS, plantedWots ω l (htPosToFin gd.htPos) = none := sorry

/-! ### Loop-level facts -/

theorem signLoopFromSecrets_of_first {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) {j : Nat} {sig : CompactSig} (hj : trialFromSecrets base ω msg j = some sig) :
    ∀ fuel i0, i0 ≤ j → j < i0 + fuel →
      (∀ k, i0 ≤ k → k < j → trialFromSecrets base ω msg k = none) →
      signLoopFromSecrets base ω msg fuel i0 = some sig := sorry

theorem signLoopFromSecrets_some {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    ∀ fuel i0 (sig : CompactSig), signLoopFromSecrets base ω msg fuel i0 = some sig →
      ∃ j, i0 ≤ j ∧ j < i0 + fuel ∧ (∀ k, i0 ≤ k → k < j → trialFromSecrets base ω msg k = none) ∧
        trialFromSecrets base ω msg j = some sig := sorry

/-! ### `fullOverlay` evaluation -/

private theorem firstSome_carryShift (l carry : Nat) (hc : carry < htCarryT l) :
    ∀ (k : Nat) (raw : Fin k → BitVec 256),
      firstSome (decodeHWotsTarget l carry) k (fun i => carryShift l carry (raw i)) =
        firstSome (decodeHWots0 l) k raw := sorry

theorem honestWotsSearch_fullOverlay {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS)
    (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) :
    honestWotsSearch (fullOverlay base ω) ω.v ω.f (wotsLeafOfPos l pos) = plantedWots ω l pos := sorry

theorem honestWotsSearch_fullOverlayZ {mFts : Nat} (base : Hash) (ω : FullSecretsZ mFts M_WOTS)
    (pos : Fin (2 ^ H_TOTAL)) (l : Fin D_LAYERS) :
    honestWotsSearch (fullOverlayZ base ω) ω.v ω.f (wotsLeafOfPos l pos) = plantedWots ω l pos := sorry

theorem trialRejected_iff {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS) (msg : Message) (i : Nat) :
    TrialRejected (fullOverlay base ω) ω.v ω.f (rOfAns (ω.prfMsg msg)) msg i ↔
      trialFromSecrets base ω msg i = none := sorry

/-- Changing private records can change bytes on a successful trial, but
cannot change the verdict. The only structural observation here is the top
carry selector, which is public at initialization. -/
theorem trialFromSecrets_none_congr {m n : Nat} (base : Hash) (ω η : FullSecrets m n)
    (msg : Message) (i : Nat)
    (hc : l3CarryWith ω.v ω.spine = l3CarryWith η.v η.spine)
    (hs : ω.prfMsg msg = η.prfMsg msg) (ht : ω.wotsRaw = η.wotsRaw) :
    trialFromSecretsZ base ω msg i = none ↔ trialFromSecretsZ base η msg i = none := sorry

private theorem top_found_of_good {m n : Nat} (ω : FullSecrets m n) (hg : SecHonest.PadGood ω.f) :
    ∃ w, ω.top.outcome = .found w := sorry

/-- The plain on-good comparison uses the honest signer's first trial and
its converse. Deciding whether a trial passed never tests lower exhaustion. -/
theorem eval_signIdealPlain_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message)
    (hv : ValidForest ω.v ω.f) (hg : SecHonest.PadGood ω.f) :
    evalWithAnswerFn (fullOverlay base ω) (signIdealPlain ω.sk msg) = signFromSecrets base ω msg := sorry

theorem eval_signIdealPlain_fullOverlayZ (base : Hash) (ω : FullSecretsZ M_FTS M_WOTS) (msg : Message)
    (hv : ValidForest ω.v ω.f) (hg : SecHonest.PadGood ω.f) :
    evalWithAnswerFn (fullOverlayZ base ω) (signIdealPlain ω.sk msg) = signFromSecretsZ base ω msg := sorry

/-- On the globally good event a returned memoized signature is also the
plain signature. SC's comparison still allows the cap signer to return none. -/
theorem eval_signIdeal_fullOverlay_some (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message)
    (hv : ValidForest ω.v ω.f) (hg : SecHonest.PadGood ω.f) {sig : CompactSig}
    (hsg : evalWithAnswerFn (fullOverlay base ω) (signIdeal ω.sk msg) = some sig) :
    signFromSecrets base ω msg = some sig := sorry

end ShrincsGolfCandidate.M167_2832.SecSignSecrets
