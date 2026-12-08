import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899A
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.SignSecrets

/-!
# EXT-15B · `BlindSim2899B1.lean`: §5b, part 1 — the 2,899 B detached game and its footprint

Port of Wave D's `BlindGame.lean` §5b (definitions and footprint inclusion) to the PR retry loop, for any sign
program `sgn` (`BlindSim2899Sign.lean`).

**Changes from Wave D** (each forced by the 2,899 B scheme or by the sign interface):

* **Sign step.** `signStepDet sgn ω` runs (i) the plain signer's `H_msg` line search `prSearch` (trials
  `R_i = R_0 + i`, accepted when the trial decodes *and* its four planted `H_wots` searches succeed — path rejection)
  through the World oracle, recording the visited points in `honestH`, and (ii) **the sign program `sgn` itself** on the
  planted secrets (`overlayRun`: each query `q` is answered by `fullOverlay` from the World answer at `q`). The
  signature returned and logged is `sgn`'s; the disclosure update uses the line search's accepted trial. Under a fixed
  oracle this is exactly the real game's sign answer (`signStepDetFixed_fst`), with no assumption on `sgn`.
  Wave D's design decision "WOTS cap failure is bad" is gone: a failed planted search is a path rejection and the loop
  moves on, as the scheme does.
* **`H_msg` bad event (R97 shape).** `tag3` records every first-time `H_msg` query as `(R, msg, answer)`.
  `finalBad` flags an entry whose answer decodes to a digest covered by the signed digests in the **true** sense
  `bgsDigestCoveredGT` (EXT-13 §2) and which is *not* the signature point `sigPt msg` of its message. This is
  `R97.detBad`'s `¬ isHonestSig ∧ covered` clause: an adversary query at a message's future signature point (an "early
  hit") is not bad by itself. There is no `honestH` skip in `recordBadDet` any more.
* **`H_wots` is merged.** Planted answers and the unsigned-leaf event use the child pair `(lt, rt) = honestMsgPair`.
* `Disclosed2899` (EXT-8) replaces Wave D's `Disclosed`.

**Carry1** (derived from the accepted 2,881-byte leader's file of the same path, with the layer-carry steps of the
earlier accepted family's `BlindSim2899B1.lean`; both from the organizer's Apache 2.0 repository): the signed-leaf
`H_wots` answers are the forward shifts `carryShift w.l (topDigitV ω.v w)` of the planted raw answers over the
reference (digit-`0`) search prefix (`allowedAns`, as `fullOverlay`); a Case-2 `H_wots` answer `y` is recorded in
`tag4Ans` by its inverse shift, so `finalBad`'s reference test `decodeHWots0` on the record is the TARGET test
`decodeTargetC w.l (topDigitV ω.v w)` on `y` (`decodeTargetC_eq_decodeHWots0_symm`); the signature strips the top node
(`topStripSig`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Carry1 (carryShift decodeTargetC htDigitRadix)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 1. Signed-leaf map and signed consistency (Wave D, unchanged) -/

/-- Update the WOTS signed-leaf map on all `4` layers along global position `pos`. -/
def updateSw4 (sw : WotsLeaf → Option (Nat × WotsDigits)) (pos : Fin (2 ^ H_TOTAL))
    (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) : WotsLeaf → Option (Nat × WotsDigits) :=
  fun w => if w = wotsLeafOfPos w.l pos then some (ctrs w.l, cws w.l) else sw w

theorem updateSw4_apply_layer (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) (l : Fin D_LAYERS) :
    updateSw4 sw pos ctrs cws (wotsLeafOfPos l pos) = some (ctrs l, cws l) := by
  unfold updateSw4
  have hl : (wotsLeafOfPos l pos).l = l := rfl
  simp [hl]

theorem updateSw4_apply_of_ne (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) {w : WotsLeaf}
    (hne : ∀ l : Fin D_LAYERS, w ≠ wotsLeafOfPos l pos) :
    updateSw4 sw pos ctrs cws w = sw w := by
  unfold updateSw4
  rw [if_neg (hne w.l)]

theorem updateSw4_mono_some {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {pos : Fin (2 ^ H_TOTAL)} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l))
    {w : WotsLeaf} {p : Nat × WotsDigits} (hw : sw w = some p) :
    updateSw4 sw pos ctrs cws w = some p := by
  by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
  · rcases hex with ⟨l, rfl⟩
    rw [updateSw4_apply_layer, hagree l p hw]
  · push Not at hex
    rw [updateSw4_apply_of_ne _ _ _ _ hex, hw]

theorem signedConsistent_empty : SignedConsistent [] (fun _ => none) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem signedConsistent_updateSw4 {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some p → p = (ctrs l, cws l))
    (hval : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l)) :
    SignedConsistent (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro gd' hmem l
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [updateSw4_apply_layer]; rfl
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hcons.ofDigest gd' hrest l)
      rw [updateSw4_mono_some hagree hp]; rfl
  · intro w hw
    by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
    · rcases hex with ⟨l, rfl⟩
      exact ⟨gd, List.mem_cons_self, rfl⟩
    · push Not at hex
      rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw
      obtain ⟨gd', hm', heq'⟩ := hcons.toDigest w hw
      exact ⟨gd', List.mem_cons_of_mem gd hm', heq'⟩
  · intro w ctr0 cw0 hw
    by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
    · rcases hex with ⟨l, rfl⟩
      have hu := updateSw4_apply_layer sw pos ctrs cws l
      rw [hu] at hw
      have hcw : cws l = cw0 := (Prod.mk.inj (Option.some.inj hw)).2
      rw [← hcw]; exact hval l
    · push Not at hex
      rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw
      exact hcons.validWots w ctr0 cw0 hw

theorem firstSome_eq_of_inSearchPrefix_some {β : Type} (dec : BitVec 256 → Option β)
    (M : Nat) (raw : Fin M → BitVec 256) (c : Nat) (b : β)
    (hpref : inSearchPrefix dec M raw c) (hdec : dec (raw ⟨c, hpref.1⟩) = some b) :
    firstSome dec M raw = some (c, b) := by
  cases hf : firstSome dec M raw with
  | none =>
    exfalso
    have hnone := (firstSome_none_spec dec M raw hf).1 c hpref.1
    rw [hdec] at hnone; cases hnone
  | some p =>
    rcases p with ⟨c0, b0⟩
    obtain ⟨hc0Lt, hdec0, hpre0, _⟩ := firstSome_some_spec dec M raw c0 b0 hf
    have hcEq : c = c0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnone := hpre0 c hlt
        rw [hdec] at hnone; cases hnone
      · have hnone := hpref.2 c0 hgt
        rw [hdec0] at hnone; cases hnone
    subst hcEq
    rw [hdec] at hdec0; injection hdec0 with hb; subst hb; rfl

/-! ### 2. Honest runs through the World oracle -/

/-- Run an `OracleComp HashSpec` computation through the World hash oracle, recording every query (Wave D). -/
noncomputable def honestRunHash {α : Type} : OracleComp HashSpec α → OracleComp World (α × List Query) :=
  OracleComp.construct
    (fun a => pure (a, []))
    (fun q _ recur =>
      (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
        recur y >>= fun p => pure (p.1, q :: p.2))

theorem honestRunHash_pure {α : Type} (a : α) : honestRunHash (pure a) = pure (a, []) := by
  simp [honestRunHash]

theorem honestRunHash_query {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    honestRunHash ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) =
      (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
        honestRunHash (k y) >>= fun p => pure (p.1, q :: p.2) := by
  simp [honestRunHash]

theorem simulateQ_fixed_honestRunHash {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (honestRunHash p) = pure (evalWithAnswerFn h p, queriedOn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [honestRunHash_pure]; rfl
  | query_bind q k ih =>
    rw [honestRunHash_query]
    simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind, ih, simulateQ_pure]
    rfl

/-- `fullOverlay` reads its base oracle only at the queried point. -/
theorem fullOverlay_const_base {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (q : Query) :
    fullOverlay (fun _ => base q) ω q = fullOverlay base ω q := rfl

/-- **Run a program on the planted secrets through the World oracle.** Each query `q` is sent to the World oracle and
    answered by `fullOverlay` from the World answer `y` at `q` (`fullOverlay (fun _ => y) ω q`). Under a fixed oracle
    `base` this is the evaluation under `fullOverlay base ω` (`simulateQ_fixed_overlayRun`), and its queries are
    queries of the program itself (`footprint_overlayRun_subset`). -/
noncomputable def overlayRun {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp HashSpec α → OracleComp World α :=
  OracleComp.construct
    (fun a => pure a)
    (fun q _ recur =>
      (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
        recur (fullOverlay (fun _ => y) ω q))

theorem overlayRun_pure {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (a : α) :
    overlayRun ω (pure a : OracleComp HashSpec α) = pure a := by
  simp [overlayRun]

theorem overlayRun_query {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) :
    overlayRun ω ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) =
      (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
        overlayRun ω (k (fullOverlay (fun _ => y) ω q)) := by
  simp [overlayRun]

theorem simulateQ_fixed_overlayRun {α : Type} {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (p : OracleComp HashSpec α) :
    simulateQ (fixed base) (overlayRun ω p) = pure (evalWithAnswerFn (fullOverlay base ω) p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [overlayRun_pure]
  | query_bind q k ih =>
    rw [overlayRun_query]
    simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind]
    rw [fullOverlay_const_base, ih]
    rfl

theorem footprint_overlayRun_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp HashSpec α) :
    footprint (overlayRun ω p) ⊆ footprint (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [overlayRun_pure]
  | query_bind q k ih =>
    rw [overlayRun_query]
    change _ ⊆ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (k v))
    intro r hr
    rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨y, hy⟩
    · exact (mem_footprint_query_inr r _ r).mpr (Or.inl rfl)
    · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨_, ih _ hy⟩)

/-! ### 3. The plain signer's line search on the planted secrets -/

/-- The planted signature of trial `j` with digest `gd`, if all four planted `H_wots` searches succeed
    (the `some gd` branch of EXT-13's `trialFromSecrets`). -/
noncomputable def plantedSig {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (j : Nat)
    (gd : GoodDigest) : Option (Bytes S_BYTES) :=
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  match plantedWots ω ⟨0, by decide⟩ pos, plantedWots ω ⟨1, by decide⟩ pos,
      plantedWots ω ⟨2, by decide⟩ pos, plantedWots ω ⟨3, by decide⟩ pos with
  | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
      some (encodeSig (topStripSig (canonicalParsedSig ω.v gd ![cw0, cw1, cw2, cw3]
        (rAt (rOfAns (ω.prfMsg msg)) j) ![c0, c1, c2, c3])))
  | _, _, _, _ => none

theorem trialFromSecrets_eq_plantedSig {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecrets base ω msg i =
      match decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
      | none => none
      | some gd => plantedSig ω msg i gd := by
  unfold trialFromSecrets plantedSig
  rfl

theorem plantedSig_isSome_iff {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (j : Nat)
    (gd : GoodDigest) :
    (plantedSig ω msg j gd).isSome = true ↔
      ∀ l : Fin D_LAYERS, (plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩).isSome = true := by
  have hl : ∀ P : Fin D_LAYERS → Prop,
      (∀ l, P l) ↔ P ⟨0, by decide⟩ ∧ P ⟨1, by decide⟩ ∧ P ⟨2, by decide⟩ ∧ P ⟨3, by decide⟩ := by
    intro P; constructor
    · intro h; exact ⟨h _, h _, h _, h _⟩
    · rintro ⟨h0, h1, h2, h3⟩ l; fin_cases l <;> assumption
  rw [hl]
  unfold plantedSig
  dsimp only
  generalize plantedWots ω ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o0
  generalize plantedWots ω ⟨1, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o1
  generalize plantedWots ω ⟨2, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o2
  generalize plantedWots ω ⟨3, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o3
  rcases o0 with _ | ⟨c0, cw0⟩ <;> rcases o1 with _ | ⟨c1, cw1⟩ <;> rcases o2 with _ | ⟨c2, cw2⟩ <;>
    rcases o3 with _ | ⟨c3, cw3⟩ <;> simp

/-- **The plain signer's `H_msg` line search on the planted secrets** (only `H_msg` queries): trial `i` queries
    `H_msg(R_i, msg)` with `R_i = R_0 + i`, `R_0 = rOfAns (ω.prfMsg msg)`; it is accepted iff the answer decodes to `gd`
    and `plantedSig ω msg i gd` exists (no path rejection). Returns the first accepted `(i, gd)`. -/
noncomputable def prSearch {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, i =>
      (liftM (OracleSpec.query (spec := HashSpec) (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) :
          OracleComp HashSpec _) >>= fun ans =>
        match decodeHMsg ans with
        | none => prSearch ω msg fuel (i + 1)
        | some gd =>
            if (plantedSig ω msg i gd).isSome then pure (some (i, gd)) else prSearch ω msg fuel (i + 1)

theorem prSearch_succ {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (fuel i : Nat) :
    prSearch ω msg (fuel + 1) i =
      (liftM (OracleSpec.query (spec := HashSpec) (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) :
          OracleComp HashSpec _) >>= fun ans =>
        match decodeHMsg ans with
        | none => prSearch ω msg fuel (i + 1)
        | some gd =>
            if (plantedSig ω msg i gd).isSome then pure (some (i, gd)) else prSearch ω msg fuel (i + 1) := rfl

/-- The line search and EXT-13's `signLoopFromSecrets` agree: the loop returns the planted signature of the search's
    accepted trial. -/
theorem signLoopFromSecrets_eq_prSearch {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    ∀ fuel i, signLoopFromSecrets base ω msg fuel i =
      (evalWithAnswerFn base (prSearch ω msg fuel i)).bind (fun p => plantedSig ω msg p.1 p.2) := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    unfold signLoopFromSecrets
    rw [prSearch_succ, trialFromSecrets_eq_plantedSig]
    change _ = (evalWithAnswerFn base (match decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
        | none => prSearch ω msg fuel (i + 1)
        | some gd => if (plantedSig ω msg i gd).isSome then pure (some (i, gd))
            else prSearch ω msg fuel (i + 1))).bind _
    cases decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
    | none => exact ih (i + 1)
    | some gd =>
      dsimp only
      cases hp : plantedSig ω msg i gd with
      | some sig => simp [hp]
      | none => simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1)

/-- Specification of an accepted line search. -/
theorem prSearch_some {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i j gd, evalWithAnswerFn base (prSearch ω msg fuel i) = some (j, gd) →
      i ≤ j ∧ j < i + fuel ∧ (∀ k, i ≤ k → k < j → trialFromSecrets base ω msg k = none) ∧
        decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) j) msg)) = some gd ∧
        (plantedSig ω msg j gd).isSome = true := by
  intro fuel
  induction fuel with
  | zero => intro i j gd h; simp [prSearch] at h
  | succ fuel ih =>
    intro i j gd h
    rw [prSearch_succ] at h
    change evalWithAnswerFn base (match decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
        | none => prSearch ω msg fuel (i + 1)
        | some gd => if (plantedSig ω msg i gd).isSome then pure (some (i, gd))
            else prSearch ω msg fuel (i + 1)) = _ at h
    cases hd : decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
    | none =>
      rw [hd] at h
      obtain ⟨h1, h2, hrej, hdj, hpj⟩ := ih (i + 1) j gd h
      refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, hdj, hpj⟩
      by_cases hk : k = i
      · subst hk; rw [trialFromSecrets_eq_plantedSig, hd]
      · exact hrej k (by omega) hk2
    | some gd0 =>
      rw [hd] at h
      dsimp only at h
      by_cases hp : (plantedSig ω msg i gd0).isSome = true
      · rw [if_pos hp] at h
        simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨le_rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), hd, hp⟩
      · rw [if_neg hp] at h
        obtain ⟨h1, h2, hrej, hdj, hpj⟩ := ih (i + 1) j gd h
        refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, hdj, hpj⟩
        by_cases hk : k = i
        · subst hk
          rw [trialFromSecrets_eq_plantedSig, hd]
          simpa using hp
        · exact hrej k (by omega) hk2

/-- Every query of the line search is an `H_msg` query. -/
theorem queriedOn_prSearch_hmsg {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i q, q ∈ queriedOn base (prSearch ω msg fuel i) →
      ∃ c, i ≤ c ∧ q = wireHMsg (rAt (rOfAns (ω.prfMsg msg)) c) msg := by
  intro fuel
  induction fuel with
  | zero => intro i q hq; simp [prSearch, queriedOn] at hq
  | succ fuel ih =>
    intro i q hq
    rw [prSearch_succ] at hq
    change q ∈ wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg :: queriedOn base (match decodeHMsg
        (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
        | none => prSearch ω msg fuel (i + 1)
        | some gd => if (plantedSig ω msg i gd).isSome then pure (some (i, gd))
            else prSearch ω msg fuel (i + 1)) at hq
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact ⟨i, le_rfl, rfl⟩
    · cases hd : decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
      | none =>
        rw [hd] at hrest
        obtain ⟨c, hc, rfl⟩ := ih (i + 1) q hrest
        exact ⟨c, by omega, rfl⟩
      | some gd =>
        rw [hd] at hrest
        dsimp only at hrest
        split_ifs at hrest
        · simp [queriedOn] at hrest
        · obtain ⟨c, hc, rfl⟩ := ih (i + 1) q hrest
          exact ⟨c, by omega, rfl⟩

/-! ### 4. Detached state, allowed answers, bad events -/

/-- State of the 2,899 B detached game. `sigPt m` is the signature point `R_j` of a signed message `m`;
    `tag3` holds every first-time `H_msg` query as `(R, msg, answer)`. -/
structure DetState where
  sd : List GoodDigest
  sw : WotsLeaf → Option (Nat × WotsDigits)
  sigPt : Message → Option RVal
  log : SigningLog bgs4Sizes
  seenCase2 : List Query
  honestH : List Query
  badNow : Bool
  tag3 : List (RVal × Message × BitVec 256)
  tag4Ans : List (WotsLeaf × BitVec 256)

def initDetState : DetState :=
  { sd := [], sw := fun _ => none, sigPt := fun _ => none, log := [],
    seenCase2 := [], honestH := [], badNow := false, tag3 := [], tag4Ans := [] }

/-- Allowed (disclosed / signed) Case-1 answer: a canonical circuit query whose parents are all disclosed, or a merged
    `H_wots` search-prefix query of a signed leaf on its honest child pair. `H_msg` is never planted. -/
noncomputable def allowedAns {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    Option (BitVec 256) := by
  classical
  exact
    match frame q with
    | some (s, xs) =>
        if xs = (parents s).map (labelNode ω.v) ∧ ∀ u ∈ parents s, Disclosed2899 st.sd st.sw u then
          some (ω.v.av s)
        else none
    | none =>
      match wotsFrame q with
      | some (w, c, lt, rt) =>
          if h : (st.sw w).isSome ∧ (lt, rt) = honestMsgPair ω.v w ∧
              inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
            some (carryShift w.l.val (topDigitV ω.v w)
              (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩))
          else none
      | none => none

/-- Parent-hit event at a circuit query `(s, xs)`: some parent of `s` is undisclosed and every undisclosed parent's
    input node equals its planted value. -/
def UndisclosedParentsMatch (v : CircuitVals) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed2899 sd sw u) ∧
  ∀ (i : Nat) (u : Label), (parents s)[i]? = some u → ¬ Disclosed2899 sd sw u → xs[i]? = some (labelNode v u)

/-- Record a Case-2 query `q` with answer `y` (first occurrence only). -/
noncomputable def recordBadDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (q : Query) (y : BitVec 256) : DetState := by
  classical
  exact
    if q ∈ st.seenCase2 then st
    else
      let st0 := { st with seenCase2 := q :: st.seenCase2 }
      match frame q with
      | some (s, xs) =>
          let parentHit : Bool := decide (UndisclosedParentsMatch ω.v st.sd st.sw s xs)
          let outputHit : Bool := decide (matchesSite ω.v s y)
          { st0 with badNow := st.badNow || parentHit || outputHit }
      | none =>
        if queryTag q = TAG_PRF then
          { st0 with badNow := st.badNow || decide (extractSkSeed q = skSeedOf ω.sk) }
        else if queryTag q = TAG_PRF_MSG then
          { st0 with badNow := st.badNow || decide (extractSkPrf q = skPrfOf ω.sk) }
        else
          match hMsgFrame q with
          | some (r, m) => { st0 with tag3 := (r, m, y) :: st.tag3 }
          | none =>
            match wotsFrame q with
            | some (w, _, lt, rt) =>
                let ndHit : Bool := decide (st.sw w = none ∧ (lt, rt) = honestMsgPair ω.v w)
                { st0 with badNow := st.badNow || ndHit, tag4Ans := (w, (carryShift w.l.val (topDigitV ω.v w)).symm y) :: st.tag4Ans }
            | none => st0

/-- Gate carry: the answer handed to the adversary for a Case-2 query. `H_msg` answers are read in the circuit's
    gate-target coordinates (`gateRelabelV`, as `fullOverlay` does); the recorded `tag3` value stays the raw one. -/
noncomputable def detAns {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (q : Query) (y : BitVec 256) : BitVec 256 :=
  match hMsgFrame q with
  | some _ => gateRelabelV ω.v y
  | none => y

theorem detAns_of_none {mFts mWots : Nat} (ω : FullSecrets mFts mWots) {q : Query} (y : BitVec 256)
    (h : hMsgFrame q = none) : detAns ω q y = y := by
  unfold detAns; rw [h]

theorem detAns_of_hMsg {mFts mWots : Nat} (ω : FullSecrets mFts mWots) {q : Query} {res : RVal × Message}
    (y : BitVec 256) (h : hMsgFrame q = some res) : detAns ω q y = gateRelabelV ω.v y := by
  unfold detAns; rw [h]

/-- The `H_msg` part of the final bad event: the answer decodes to a digest that the signed digests cover in the true
    sense (`bgsDigestCoveredGT`) and the point is not its message's signature point. -/
noncomputable def hmsgBadEntry (st : DetState) (e : RVal × Message × BitVec 256) : Bool := by
  classical
  exact
    match decodeHMsg e.2.2 with
    | some gd => decide (bgsDigestCoveredGT st.sd gd ∧ st.sigPt e.2.1 ≠ some e.1)
    | none => false

/-- Final bad predicate of the detached game: an immediate hit, a bad `H_msg` entry, or a WOTS codeword collision. -/
noncomputable def finalBad (st : DetState) : Bool :=
  st.badNow ||
  st.tag3.any (hmsgBadEntry st) ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeHWots0 p.1.l.val p.2 = some cw0)
    | none => false)

/-! ### 5. Signing -/

/-- Pure signing tail: the signature returned is the sign program's output `out`; when it is a signature, the
    disclosure update uses the line search's accepted trial `found = some (j, gd)`. -/
noncomputable def signFromFound {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) (out : Option (Bytes S_BYTES)) : Option (Bytes S_BYTES) × DetState :=
  match out with
  | none => (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some sig =>
    match found with
    | none => (some sig, { st with log := st.log ++ [⟨msg, some sig⟩], badNow := true })
    | some (j, gd) =>
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      match plantedWots ω ⟨0, by decide⟩ pos, plantedWots ω ⟨1, by decide⟩ pos,
          plantedWots ω ⟨2, by decide⟩ pos, plantedWots ω ⟨3, by decide⟩ pos with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          (some sig, { st with
            sd := gd :: st.sd
            sw := updateSw4 st.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
            sigPt := Function.update st.sigPt msg (some (rAt (rOfAns (ω.prfMsg msg)) j))
            log := st.log ++ [⟨msg, some sig⟩] })
      | _, _, _, _ => (some sig, { st with log := st.log ++ [⟨msg, some sig⟩], badNow := true })

theorem signFromFound_fst {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) (out : Option (Bytes S_BYTES)) :
    (signFromFound ω st msg found out).1 = out := by
  unfold signFromFound
  rcases out with _ | sig
  · rfl
  · rcases found with _ | ⟨j, gd⟩
    · rfl
    · dsimp only; split <;> rfl

theorem signFromFound_log {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) (out : Option (Bytes S_BYTES)) :
    (signFromFound ω st msg found out).2.log = st.log ++ [⟨msg, out⟩] := by
  unfold signFromFound
  rcases out with _ | sig
  · rfl
  · rcases found with _ | ⟨j, gd⟩
    · rfl
    · dsimp only; split <;> rfl

theorem signFromFound_badNow_mono {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (msg : Message) (found : Option (Nat × GoodDigest)) (out : Option (Bytes S_BYTES)) (h : st.badNow = true) :
    (signFromFound ω st msg found out).2.badNow = true := by
  unfold signFromFound
  rcases out with _ | sig
  · exact h
  · rcases found with _ | ⟨j, gd⟩
    · rfl
    · dsimp only; split <;> first | exact h | rfl

/-- **Detached signing step** for sign program `sgn`: the line search through the World oracle (recorded in
    `honestH`), then `sgn` itself on the planted secrets (`overlayRun`). -/
noncomputable def signStepDet {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots) (st : DetState)
    (msg : Message) : OracleComp World (Option (Bytes S_BYTES) × DetState) :=
  honestRunHash (prSearch ω msg M_FTS 0) >>= fun p =>
    overlayRun ω (sgn (ω.sk, msg)) >>= fun out =>
      pure (signFromFound ω { st with honestH := p.2 ++ st.honestH } msg p.1 out)

/-- Value of `signStepDet` under a fixed oracle `base`. -/
noncomputable def signStepDetFixed {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) (msg : Message) : Option (Bytes S_BYTES) × DetState :=
  signFromFound ω { st with honestH := queriedOn base (prSearch ω msg M_FTS 0) ++ st.honestH } msg
    (evalWithAnswerFn base (prSearch ω msg M_FTS 0)) (evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)))

theorem simulateQ_fixed_signStepDet {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) (msg : Message) :
    simulateQ (fixed base) (signStepDet sgn ω st msg) = pure (signStepDetFixed sgn ω base st msg) := by
  unfold signStepDet signStepDetFixed
  rw [simulateQ_bind, simulateQ_fixed_honestRunHash, pure_bind, simulateQ_bind, simulateQ_fixed_overlayRun,
    pure_bind, simulateQ_pure]

/-- Under a fixed oracle the detached sign answer is the real game's: `sgn` evaluated under `fullOverlay base ω`. -/
theorem signStepDetFixed_fst {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) (msg : Message) :
    (signStepDetFixed sgn ω base st msg).1 = evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) :=
  signFromFound_fst ω _ msg _ _

theorem signStepDetFixed_log {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) (msg : Message) :
    (signStepDetFixed sgn ω base st msg).2.log =
      st.log ++ [⟨msg, evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg))⟩] :=
  signFromFound_log ω _ msg _ _

/-! ### 6. Queries, interaction, the detached game -/

/-- Single hash query step. -/
noncomputable def detachedQuery {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    OracleComp World (BitVec 256 × DetState) :=
  match allowedAns ω st q with
  | some ans => pure (ans, st)
  | none => do
      let y ← (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))
      pure (detAns ω q y, recordBadDet ω st q y)

/-- Run a `HashSpec` computation (cut verification) through `detachedQuery`. -/
noncomputable def detachedRunHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp HashSpec α → DetState → OracleComp World (α × DetState) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st =>
      detachedQuery ω st q >>= fun p => recur p.1 p.2)

/-- Run `adv` in the detached game with budget `rem` and lifetime cap `srem`. -/
noncomputable def detachedInteract {α : Type} {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots) :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → DetState →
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
          else signStepDet sgn ω st msg >>= fun p => recur p.1 (rem - 1) (srem - 1) p.2)

theorem detachedInteract_pure {α : Type} {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots)
    (a : α) (rem srem : Nat) (st : DetState) :
    detachedInteract sgn ω (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [detachedInteract]

theorem detachedInteract_query {α : Type} {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots)
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (st : DetState) :
    detachedInteract sgn ω ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) q) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k) rem srem st =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract sgn ω (k x) rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQuery ω st hq >>= fun p => detachedInteract sgn ω (k p.1) (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else signStepDet sgn ω st msg >>= fun p =>
            detachedInteract sgn ω (k p.1) (rem - 1) (srem - 1) p.2 := by
  cases q with
  | inl qW => cases qW <;> simp [detachedInteract]
  | inr _ => simp [detachedInteract]

/-- **The 2,899 B detached game** for sign program `sgn`, returning `finalBad`. -/
noncomputable def detachedGame {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots) (Q : Nat)
    (adv : Adversary bgs4Sizes) : OracleComp World Bool := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteract sgn ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure (finalBad st1)
      else
        let (_, st2) ← detachedRunHash ω
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
        pure (finalBad st2)
  | _ => pure (finalBad st1)

/-! ### 7. Footprint inclusion -/

theorem footprint_bind_subset_union {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin =>
      obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
      exact ih v (fun q' hq' => hp ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩)) hv
    | inr hq =>
      rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
      · exact hp ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
      · exact ih v (fun q' hq' => hp ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩))) hv

private theorem footprint_cut_mono {α : Type} (p : OracleComp HashSpec α) :
    ∀ {r1 r2 : Nat}, r1 ≤ r2 →
      footprint (liftM (cut (fun _ => 1) p r1) : OracleComp World _) ⊆
      footprint (liftM (cut (fun _ => 1) p r2) : OracleComp World _) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro _ _ _; simp [cut_pure]
  | query_bind q k ih =>
    intro r1 r2 hle
    rw [cut_query, cut_query]
    by_cases h1 : 1 ≤ r1
    · have h2 : 1 ≤ r2 := le_trans h1 hle
      rw [if_pos h1, if_pos h2]
      intro r hr
      change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
        fun v => liftM (cut (fun _ => 1) (k v) (r1 - 1))) at hr
      change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
        fun v => liftM (cut (fun _ => 1) (k v) (r2 - 1)))
      rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨v, hv⟩
      · exact (mem_footprint_query_inr r _ r).mpr (Or.inl rfl)
      · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨v, ih v (by omega) hv⟩)
    · rw [if_neg h1]
      intro r hr; simp at hr

private theorem footprint_detachedRunHash_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp HashSpec α) :
    ∀ st, footprint (detachedRunHash ω p st) ⊆ footprint (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st; simp [detachedRunHash]
  | query_bind q k ih =>
    intro st
    change footprint (detachedQuery ω st q >>= fun p => detachedRunHash ω (k p.1) p.2) ⊆
      footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (k v))
    unfold detachedQuery
    cases allowedAns ω st q with
    | some ans =>
      simp only [pure_bind]
      exact (ih ans st).trans (fun r hr => (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨ans, hr⟩))
    | none =>
      simp only [bind_assoc, pure_bind]
      intro r hr
      rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨v, hv⟩
      · exact (mem_footprint_query_inr r _ r).mpr (Or.inl rfl)
      · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨detAns ω q v, ih (detAns ω q v) _ hv⟩)

/-- The line search only touches `H_msg` queries. -/
private theorem footprint_honestRunHash_prSearch {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i, footprint (honestRunHash (prSearch ω msg fuel i)) ⊆ hmsgDomain := by
  intro fuel
  induction fuel with
  | zero => intro i; unfold prSearch; rw [honestRunHash_pure]; simp
  | succ fuel ih =>
    intro i
    rw [prSearch_succ, honestRunHash_query]
    intro r hr
    rcases (mem_footprint_query_inr _ _ r).mp hr with rfl | ⟨y, hy⟩
    · exact wireHMsg_mem_hmsgDomain _ _
    · refine footprint_bind_subset_union _ _ hmsgDomain ?_ (fun _ => by simp) hy
      cases decodeHMsg y with
      | none => exact ih (i + 1)
      | some gd =>
        dsimp only
        split_ifs
        · rw [honestRunHash_pure]; simp
        · exact ih (i + 1)

theorem footprint_signStepDet_subset {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots)
    (st : DetState) (msg : Message) (S : Finset Query) (hH : hmsgDomain ⊆ S)
    (hS : ∀ x, footprint (liftM (sgn x) : OracleComp World _) ⊆ S) :
    footprint (signStepDet sgn ω st msg) ⊆ S := by
  unfold signStepDet
  refine footprint_bind_subset_union _ _ S ((footprint_honestRunHash_prSearch ω msg _ _).trans hH) ?_
  intro p
  exact footprint_bind_subset_union _ _ S ((footprint_overlayRun_subset ω _).trans (hS _)) (fun _ => by simp)

private theorem detachedInteract_rem_le {α : Type} {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st r, r ∈ support (detachedInteract sgn ω p rem srem st) →
      ∀ a remAfter, r.1 = some (a, remAfter) → remAfter ≤ rem := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st r hr a' remAfter h1
    simp only [detachedInteract, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; injection h1 with hp; rw [(Prod.mk.inj hp).2]
  | query_bind q k ih =>
    intro rem srem st r hr a' remAfter h1
    rw [detachedInteract_query] at hr
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only at hr
        rw [mem_support_bind_iff] at hr
        rcases hr with ⟨x, _, hkx⟩
        exact ih x rem srem st r hkx a' remAfter h1
      | inr hq =>
        dsimp only at hr
        by_cases h0 : rem = 0
        · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr
          subst hr; cases h1
        · rw [if_neg h0, mem_support_bind_iff] at hr
          rcases hr with ⟨p, _, hkp⟩
          exact le_trans (ih p.1 (rem - 1) srem p.2 r hkp a' remAfter h1) (Nat.sub_le _ _)
    | inr msg =>
      dsimp only at hr
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr
        subst hr; cases h1
      · rw [if_neg h0, mem_support_bind_iff] at hr
        rcases hr with ⟨p, _, hkp⟩
        exact le_trans (ih p.1 (rem - 1) (srem - 1) p.2 r hkp a' remAfter h1) (Nat.sub_le _ _)

private theorem footprint_detachedInteract_subset {α : Type} {mFts mWots : Nat} (sgn : SignProg)
    (ω : FullSecrets mFts mWots) (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st, footprint (detachedInteract sgn ω p rem srem st) ⊆
      interactFootprint p rem ∪ (hmsgDomain ∪ signFootprint sgn) := by
  have hH : hmsgDomain ⊆ hmsgDomain ∪ signFootprint sgn := Finset.subset_union_left
  have hS : ∀ x, footprint (liftM (sgn x) : OracleComp World _) ⊆ hmsgDomain ∪ signFootprint sgn := by
    intro x q hq
    refine Finset.mem_union_right _ ?_
    unfold signFootprint
    exact Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv _, hq⟩
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; simp [detachedInteract, interactFootprint]
  | query_bind q k ih =>
    intro rem srem st
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract sgn ω (k x) rem srem st) ⊆
          (finsetUniv (unifSpec.Range coin)).biUnion (fun x => interactFootprint (k x) rem) ∪
            (hmsgDomain ∪ signFootprint sgn)
        intro r hr
        obtain ⟨x, hx⟩ := (mem_footprint_query_inl coin _ r).mp hr
        rcases Finset.mem_union.mp (ih x rem srem st hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv x, h⟩)
        · exact Finset.mem_union_right _ h
      | inr hq =>
        change footprint (if rem = 0 then pure (none, st)
            else detachedQuery ω st hq >>= fun p => detachedInteract sgn ω (k p.1) (rem - 1) srem p.2) ⊆
          (if rem = 0 then ∅
            else insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1))))
            ∪ (hmsgDomain ∪ signFootprint sgn)
        by_cases h0 : rem = 0
        · simp [h0]
        · rw [if_neg h0, if_neg h0]
          have hlift : ∀ v r st', r ∈ footprint (detachedInteract sgn ω (k v) (rem - 1) srem st') →
              r ∈ insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1)))
                ∪ (hmsgDomain ∪ signFootprint sgn) := by
            intro v r st' hr'
            rcases Finset.mem_union.mp (ih v (rem - 1) srem st' hr') with h | h
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨v, mem_finsetUniv v, h⟩))
            · exact Finset.mem_union_right _ h
          unfold detachedQuery
          cases allowedAns ω st hq with
          | some ans =>
            simp only [pure_bind]
            intro r hr
            exact hlift ans r st hr
          | none =>
            simp only [bind_assoc, pure_bind]
            intro r hr
            rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
            · exact Finset.mem_union_left _ (Finset.mem_insert_self r _)
            · exact hlift (detAns ω hq v) r _ hv
    | inr msg =>
      change footprint (if rem = 0 ∨ srem = 0 then pure (none, st)
          else signStepDet sgn ω st msg >>= fun p => detachedInteract sgn ω (k p.1) (rem - 1) (srem - 1) p.2) ⊆
        (if rem = 0 then ∅
          else (finsetUniv (Option (Bytes S_BYTES))).biUnion (fun osig => interactFootprint (k osig) (rem - 1)))
          ∪ (hmsgDomain ∪ signFootprint sgn)
      by_cases h0 : rem = 0
      · simp [h0]
      · rw [if_neg h0]
        by_cases hs0 : srem = 0
        · simp [hs0]
        · rw [if_neg (by simp [h0, hs0])]
          apply footprint_bind_subset_union
          · exact (footprint_signStepDet_subset sgn ω st msg _ hH hS).trans Finset.subset_union_right
          · intro p r hr
            rcases Finset.mem_union.mp (ih p.1 (rem - 1) (srem - 1) p.2 hr) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, mem_finsetUniv _, h⟩)
            · exact Finset.mem_union_right _ h

private theorem footprint_bind_subset_support {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x ∈ support p, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a (by simp)
  | query_bind q f ih =>
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin =>
      obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
      exact ih v (fun q' hq' => hp ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩))
        (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv
    | inr hq =>
      rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
      · exact hp ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
      · exact ih v (fun q' hq' => hp ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩)))
          (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv

/-- **Footprint inclusion**: the detached game only queries `allDomain sgn Q adv`. -/
theorem footprint_detachedGame_subset_allDomain {mFts mWots : Nat} (sgn : SignProg) (ω : FullSecrets mFts mWots)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (detachedGame sgn ω Q adv) ⊆ allDomain sgn Q adv := by
  unfold detachedGame
  set pk := pkRootOf (ω.v.av topRootSite)
  apply footprint_bind_subset_support
  · refine (footprint_detachedInteract_subset sgn ω (adv pk) Q (min Q LIFETIME) initDetState).trans ?_
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · exact interactFootprint_subset_allDomain sgn Q adv pk h
    · rcases Finset.mem_union.mp h with h | h
      · exact hmsgDomain_subset_allDomain sgn Q adv h
      · exact signFootprint_subset_allDomain sgn Q adv h
  · intro ⟨res, st1⟩ hres
    cases res with
    | none => simp
    | some p =>
      rcases p with ⟨osig, remAfter⟩
      cases osig with
      | none => simp
      | some forgery =>
        dsimp only
        have hremLe : remAfter ≤ Q :=
          detachedInteract_rem_le sgn ω (adv pk) Q (min Q LIFETIME) initDetState
            (some (some forgery, remAfter), st1) hres _ _ rfl
        split_ifs
        · simp
        · apply footprint_bind_subset_union
          · refine (footprint_detachedRunHash_subset ω _ st1).trans ?_
            refine (footprint_cut_mono _ hremLe).trans ?_
            intro q hq
            apply verifyFootprint_subset_allDomain sgn Q adv pk
            unfold verifyFootprint
            exact Finset.mem_biUnion.mpr ⟨forgery.message, mem_finsetUniv _,
              Finset.mem_biUnion.mpr ⟨forgery.signature, mem_finsetUniv _, hq⟩⟩
          · intro _; simp

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
