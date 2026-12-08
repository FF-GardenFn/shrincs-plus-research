-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecDetachedA
import ShrincsGolfCandidate.M167_2832.SecSignSecrets
import ShrincsGolfCandidate.M167_2832.SecExtract

/-!
# `M167_2832` Detached Game, Part B: State, Steps, Footprint, and Invariants (`SecDetachedB.lean`)

Zero dependency on `Bgs4.Scheme`. Because `CapReduce.trimmed_ideal_le_plain` already eliminated the
rejection-cap memo loop, the detached game runs directly for `progWith signPlain`:
- `signStepDet` runs ONLY `honestRunHash (signSearch ω msg)` (pure `H_msg` queries!) and computes
  the signature purely from `plantedWots` — zero `overlayRun`, zero `SignCap`!
- Tracks BOTH `badNow` (for the lock-step identical-until-bad proof) AND causal `badNowSafe`
  (which stops firing once `BadHalfCasc st.sd` holds), linked by `SafeSync st : ¬ BadHalfCasc st.sd → st.badNow = st.badNowSafe`.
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
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 1. Signed-leaf map, `SignedConsistent`, and `BadHalfCasc` monotonicity -/

theorem knownList_mono_sub {H1 H2 : List BgsChoice} (hsub : ∀ b ∈ H1, b ∈ H2) :
    ∀ (r : OccOwner.Rounds) (ow : OccOwner.Owner), KnownList H1 r ow → KnownList H2 r ow := by
  intro r ow h
  induction hrl : 11 - r.val using Nat.strongRecOn generalizing r ow with
  | ind n ih =>
    by_cases h11 : r.val = 11
    · have hr11 : r = ⟨11, by decide⟩ := Fin.ext h11
      subst hr11
      obtain ⟨b, hb, hbo⟩ := (knownList_11 H1 ow).mp h
      exact (knownList_11 H2 ow).mpr ⟨b, hsub b hb, hbo⟩
    · have hlt : r.val < 11 := by have := r.isLt; unfold BGS_ROUNDS at this; omega
      let r11 : Fin 11 := ⟨r.val, hlt⟩
      have hrEq : r = ⟨r11.val, by have := r11.isLt; unfold BGS_ROUNDS; omega⟩ := Fin.ext rfl
      rw [hrEq] at h ⊢
      rcases (knownList_step H1 r11 ow).mp h with ⟨b, hb, hbo⟩ | hall
      · exact (knownList_step H2 r11 ow).mpr (Or.inl ⟨b, hsub b hb, hbo⟩)
      · refine (knownList_step H2 r11 ow).mpr (Or.inr fun c => ?_)
        exact ih (11 - (r11.val + 1)) (by dsimp [r11]; omega)
          ⟨r11.val + 1, by have := r11.isLt; unfold BGS_ROUNDS; omega⟩ (ow.shift c) (hall c) rfl

theorem halfCasc2_mono {H1 H2 : List BgsChoice} (hsub : ∀ b ∈ H1, b ∈ H2) (hh : HalfCasc2 H1) :
    HalfCasc2 H2 := by
  rcases hh with hl | hr
  · exact Or.inl fun x y => knownList_mono_sub hsub _ _ (hl x y)
  · exact Or.inr fun x y => knownList_mono_sub hsub _ _ (hr x y)

theorem badHalfCasc_mono {sd1 sd2 : List GoodDigest} (hsub : ∀ gd ∈ sd1, gd ∈ sd2)
    (h : BadHalfCasc sd1) : BadHalfCasc sd2 := by
  rcases h with ⟨pos, hh⟩
  exact ⟨pos, halfCasc2_mono (histAt_mono hsub pos.val) hh⟩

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
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l (htPosToFin gd.htPos)) = some p → p = (ctrs l, cws l))
    (hval : ∀ l : Fin D_LAYERS, wotsValidX l.val (cws l)) :
    SignedConsistent (gd :: sd) (updateSw4 sw (htPosToFin gd.htPos) ctrs cws) := by
  let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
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

/-! ### 2. Honest `H_msg` line search on planted secrets -/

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

noncomputable def plantedSig {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (j : Nat)
    (gd : GoodDigest) : Option CompactSig :=
  let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
  match plantedWots ω ⟨0, by decide⟩ pos, plantedWots ω ⟨1, by decide⟩ pos,
      plantedWots ω ⟨2, by decide⟩ pos, plantedWots ω ⟨3, by decide⟩ pos with
  | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
      some (encodeCompactSig (canonicalParsedSig ω.v gd ![cw0, cw1, cw2, cw3]
        (rAt (rOfAns (ω.prfMsg msg)) j) ![c0, c1, c2, c3] ω.spine))
  | _, _, _, _ => none

theorem trialFromSecrets_eq_plantedSig {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecrets base ω msg i =
      match decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
      | none => none
      | some gd => plantedSig ω msg i gd := rfl

theorem plantedSig_isSome_iff {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (j : Nat)
    (gd : GoodDigest) :
    (plantedSig ω msg j gd).isSome = true ↔
      ∀ l : Fin D_LAYERS, (plantedWots ω l (htPosToFin gd.htPos)).isSome = true := by
  have hl : ∀ P : Fin D_LAYERS → Prop,
      (∀ l, P l) ↔ P ⟨0, by decide⟩ ∧ P ⟨1, by decide⟩ ∧ P ⟨2, by decide⟩ ∧ P ⟨3, by decide⟩ := by
    intro P; constructor
    · intro h; exact ⟨h _, h _, h _, h _⟩
    · rintro ⟨h0, h1, h2, h3⟩ l; fin_cases l <;> assumption
  rw [hl]
  unfold plantedSig; dsimp only
  generalize plantedWots ω ⟨0, by decide⟩ (htPosToFin gd.htPos) = o0
  generalize plantedWots ω ⟨1, by decide⟩ (htPosToFin gd.htPos) = o1
  generalize plantedWots ω ⟨2, by decide⟩ (htPosToFin gd.htPos) = o2
  generalize plantedWots ω ⟨3, by decide⟩ (htPosToFin gd.htPos) = o3
  rcases o0 with _ | ⟨c0, cw0⟩ <;> rcases o1 with _ | ⟨c1, cw1⟩ <;> rcases o2 with _ | ⟨c2, cw2⟩ <;>
    rcases o3 with _ | ⟨c3, cw3⟩ <;> simp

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
            if (plantedSig ω msg i gd).isSome then pure (some (i, gd)) else prSearch ω msg fuel (i + 1)

theorem prSearch_succ {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (msg : Message) (fuel i : Nat) :
    prSearch ω msg (fuel + 1) i =
      (liftM (OracleSpec.query (spec := HashSpec) (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) :
          OracleComp HashSpec _) >>= fun ans =>
        match decodeHMsgTarget (l3CarryWith ω.v ω.spine) ans with
        | none => prSearch ω msg fuel (i + 1)
        | some gd =>
            if (plantedSig ω msg i gd).isSome then pure (some (i, gd)) else prSearch ω msg fuel (i + 1) := rfl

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
    change _ = (evalWithAnswerFn base (match decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
        | none => prSearch ω msg fuel (i + 1)
        | some gd => if (plantedSig ω msg i gd).isSome then pure (some (i, gd))
            else prSearch ω msg fuel (i + 1))).bind _
    cases decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
    | none => exact ih (i + 1)
    | some gd =>
      dsimp only
      cases hp : plantedSig ω msg i gd with
      | some sig => simp [hp]
      | none => simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1)

theorem prSearch_some {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i j gd, evalWithAnswerFn base (prSearch ω msg fuel i) = some (j, gd) →
      i ≤ j ∧ j < i + fuel ∧ (∀ k, i ≤ k → k < j → trialFromSecrets base ω msg k = none) ∧
        decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) j) msg)) = some gd ∧
        (plantedSig ω msg j gd).isSome = true := by
  intro fuel
  induction fuel with
  | zero => intro i j gd h; simp [prSearch] at h
  | succ fuel ih =>
    intro i j gd h
    rw [prSearch_succ] at h
    change evalWithAnswerFn base (match decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
        | none => prSearch ω msg fuel (i + 1)
        | some gd => if (plantedSig ω msg i gd).isSome then pure (some (i, gd))
            else prSearch ω msg fuel (i + 1)) = _ at h
    cases hd : decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
    | none =>
      rw [hd] at h
      obtain ⟨h1, h2, hrej, hdj, hpj⟩ := ih (i + 1) j gd h
      refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, hdj, hpj⟩
      by_cases hk : k = i
      · subst hk; rw [trialFromSecrets_eq_plantedSig, hd]
      · exact hrej k (by omega) hk2
    | some gd0 =>
      rw [hd] at h; dsimp only at h
      by_cases hp : (plantedSig ω msg i gd0).isSome = true
      · rw [if_pos hp] at h
        simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨le_rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), hd, hp⟩
      · rw [if_neg hp] at h
        obtain ⟨h1, h2, hrej, hdj, hpj⟩ := ih (i + 1) j gd h
        refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, hdj, hpj⟩
        by_cases hk : k = i
        · subst hk; rw [trialFromSecrets_eq_plantedSig, hd]; simpa using hp
        · exact hrej k (by omega) hk2

/-- On a failed preamble, neither a signing request nor its fixed simulation
reads a message row. Every request on a successful key uses the same carry. -/
noncomputable def signSearch {m n : Nat} (ω : FullSecrets m n) (msg : Message) :
    OracleComp HashSpec (Option (Nat × GoodDigest)) :=
  match ω.top.outcome with
  | .exhausted => pure none
  | .found _ => prSearch ω msg M_FTS 0

theorem signFromSecrets_eq_signSearch {m n : Nat} (base : Hash) (ω : FullSecrets m n) (msg : Message) :
    signFromSecrets base ω msg =
      (evalWithAnswerFn base (signSearch ω msg)).bind (fun p => plantedSig ω msg p.1 p.2) := by
  cases hw : ω.top.outcome with
  | exhausted => rw [signFromSecrets_of_exhausted base ω msg hw, signSearch, hw]; rfl
  | found a =>
    rw [signFromSecrets_of_win base ω msg hw, signSearch, hw]
    exact signLoopFromSecrets_eq_prSearch base ω msg _ _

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

theorem safeSync_init : SafeSync initDetState := fun _ => rfl

/-- The value actually programmed at a framed circuit input. Upper search
rows are keyed by their complete query. Exhaustion plants no root row. -/
noncomputable def framedRow {m n : Nat} (ω : FullSecrets m n) (q : Query) (s : Site)
    (xs : List Node) : Option (BitVec 256) := by
  classical
  exact if s = l3ParentSite ∨ s = l3Top1Site then ω.top.rows q
    else if s = topRootSite then
      match ω.top.outcome with
      | .exhausted => none
      | .found a => if q = canonicalQuery ω.v topRootSite (some (a.spine (.ofVals ω.v)))
                    then some (ω.v.av topRootSite) else none
    else if xs = (parents s).map (labelNode ω.v) then some (ω.v.av s) else none

theorem fullOverlay_framedRow {m n : Nat} (base : Hash) (ω : FullSecrets m n)
    {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs)) :
    fullOverlay base ω q = (framedRow ω q s xs).getD (base q) := by
  classical
  rw [fullOverlay_of_queryTag_lt_two base ω (by rw [queryTag_eq_zero_of_frame hf]; decide)]
  unfold circuitOverlay framedRow
  rw [hf]
  by_cases hs : s = l3ParentSite ∨ s = l3Top1Site
  · simp only [hs, if_true, TopRecord.read]
  · simp only [hs, if_false]
    by_cases root : s = topRootSite
    · simp only [root, if_true]
      cases out : ω.top.outcome with
      | exhausted => rfl
      | found a => dsimp only; split_ifs <;> rfl
    · simp only [root, if_false, ordinaryCircuitOverlay, hf]
      split_ifs <;> rfl

/-- The only target for a fresh answer is the authenticated output at the
physical site. Cached rows take the allowed branch and do not set this flag. -/
def recordMatch (r : TopRecord) (v : CircuitVals) (s : Site) (y : BitVec 256) : Prop :=
  match r.outcome with
  | .exhausted => False
  | .found a => matchesOpeningSite v a s y

abbrev bindingMatch {m n : Nat} (ω : FullSecrets m n) := recordMatch ω.top ω.v

/-- Allowed (disclosed / signed) Case-1 answer. -/
noncomputable def allowedAns {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    Option (BitVec 256) := by
  classical
  exact
    match frame q with
    | some (s, xs) =>
        if ∀ u ∈ parents s, Disclosed st.sd st.sw u then framedRow ω q s xs else none
    | none =>
      match wotsFrame q with
      | some (w, c, lt, rt) =>
          if h : (st.sw w).isSome ∧ (lt, rt) = honestMsgPair ω.v w ∧
              inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
            some (carryShift w.l.val (auth0CarryOf ω.v w)
              (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩))
          else none
      | none => none

/-- Parent-hit event at a circuit query `(s, xs)`. -/
def UndisclosedParentsMatch (v : CircuitVals) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed sd sw u) ∧
  ∀ (i : Nat) (u : Label), (parents s)[i]? = some u → ¬ Disclosed sd sw u → xs[i]? = some (labelNode v u)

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
          let hit : Bool := decide (UndisclosedParentsMatch ω.v st.sd st.sw s xs) || decide (bindingMatch ω s y)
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
                let hit : Bool := decide (st.sw w = none ∧ (lt, rt) = honestMsgPair ω.v w)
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
        let sig := encodeCompactSig (canonicalParsedSig ω.v gd ![cw0, cw1, cw2, cw3]
          (rAt (rOfAns (ω.prfMsg msg)) j) ![c0, c1, c2, c3] ω.spine)
        (some sig, { st with
          sd := gd :: st.sd
          sw := updateSw4 st.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
          sigPt := Function.update st.sigPt msg (some (rAt (rOfAns (ω.prfMsg msg)) j))
          log := st.log ++ [⟨msg, some sig⟩] })
    | _, _, _, _ => (none, { st with log := st.log ++ [⟨msg, none⟩] })

theorem signFromFound_fst {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) :
    (signFromFound ω st msg found).1 = found.bind (fun p => plantedSig ω msg p.1 p.2) := by
  unfold signFromFound plantedSig
  rcases found with _ | ⟨j, gd⟩
  · rfl
  · simp only [Option.bind_some]
    generalize plantedWots ω ⟨0, by decide⟩ (htPosToFin gd.htPos) = o0
    generalize plantedWots ω ⟨1, by decide⟩ (htPosToFin gd.htPos) = o1
    generalize plantedWots ω ⟨2, by decide⟩ (htPosToFin gd.htPos) = o2
    generalize plantedWots ω ⟨3, by decide⟩ (htPosToFin gd.htPos) = o3
    rcases o0 with _ | ⟨c0, cw0⟩ <;> rcases o1 with _ | ⟨c1, cw1⟩ <;> rcases o2 with _ | ⟨c2, cw2⟩ <;>
      rcases o3 with _ | ⟨c3, cw3⟩ <;> rfl

theorem signFromFound_log {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) :
    (signFromFound ω st msg found).2.log = st.log ++ [⟨msg, (signFromFound ω st msg found).1⟩] := by
  unfold signFromFound
  rcases found with _ | ⟨j, gd⟩
  · rfl
  · dsimp only; split <;> rfl

theorem signFromFound_badNow {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (msg : Message) (found : Option (Nat × GoodDigest)) :
    (signFromFound ω st msg found).2.badNow = st.badNow ∧
    (signFromFound ω st msg found).2.badNowSafe = st.badNowSafe := by
  unfold signFromFound
  rcases found with _ | ⟨j, gd⟩
  · exact ⟨rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl⟩

theorem signFromFound_safeSync {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (msg : Message) (found : Option (Nat × GoodDigest)) (hs : SafeSync st) :
    SafeSync (signFromFound ω st msg found).2 := by
  intro hno
  unfold signFromFound at hno ⊢
  rcases found with _ | ⟨j, gd⟩
  · exact hs hno
  · dsimp only at hno ⊢
    split at hno <;> dsimp only at hno
    · exact hs (fun hc => hno (badHalfCasc_mono (fun x hx => List.mem_cons_of_mem gd hx) hc))
    · exact hs hno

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
    simulateQ (fixed base) (signStepDet ω st msg) = pure (signStepDetFixed ω base st msg) := by
  unfold signStepDet signStepDetFixed
  rw [simulateQ_bind, simulateQ_fixed_honestRunHash, pure_bind, simulateQ_pure]

theorem signStepDetFixed_fst (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) (msg : Message)
    (ok : ValidTopRecord ω.v ω.top) :
    (signStepDetFixed ω base st msg).1 = evalWithAnswerFn (fullOverlay base ω) (signPlain (ω.sk, msg)) := by
  unfold signStepDetFixed
  rw [signFromFound_fst, ← signFromSecrets_eq_signSearch]
  exact (eval_signIdealPlain_fullOverlay base ω msg ok).symm

theorem signStepDetFixed_log (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) (msg : Message) (ok : ValidTopRecord ω.v ω.top) :
    (signStepDetFixed ω base st msg).2.log =
      st.log ++ [⟨msg, evalWithAnswerFn (fullOverlay base ω) (signPlain (ω.sk, msg))⟩] := by
  rw [← signStepDetFixed_fst ω base st msg ok]
  exact signFromFound_log ω _ msg _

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
    (search : s = l3ParentSite ∨ s = l3Top1Site) (seen : ω.top.rows q = some y) :
    detachedQuery ω st q = pure (y,st) := by
  classical
  have pub := disclosed_search_parents st.sd st.sw (search.elim Or.inl (fun e => Or.inr (Or.inl e)))
  simp only [detachedQuery, allowedAns, hf, framedRow, search, seen, if_true]
  rw [if_pos pub]
  all_goals rfl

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
    detachedInteract ω (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [detachedInteract]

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
            detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2 := by
  cases q with
  | inl qW => cases qW <;> simp [detachedInteract]
  | inr _ => simp [detachedInteract]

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
  match ω.top.outcome with
  | .exhausted => pure initDetState
  | .found _ => detachedFinalWin ω Q adv

/-- The detached game returning `finalBad`. -/
noncomputable def detachedGame {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (Q : Nat)
    (adv : Adversary M167Sizes) : OracleComp World Bool :=
  finalBad <$> detachedFinal ω Q adv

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
    · rw [if_neg h1]; intro r hr; simp at hr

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
      · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨v, ih v _ hv⟩)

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
      cases decodeHMsgTarget (l3CarryWith ω.v ω.spine) y with
      | none => exact ih (i + 1)
      | some gd =>
        dsimp only
        split_ifs
        · rw [honestRunHash_pure]; simp
        · exact ih (i + 1)

private theorem detachedInteract_rem_le {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st r, r ∈ support (detachedInteract ω p rem srem st) →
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
        dsimp only at hr; rw [mem_support_bind_iff] at hr
        rcases hr with ⟨x, _, hkx⟩
        exact ih x rem srem st r hkx a' remAfter h1
      | inr hq =>
        dsimp only at hr
        by_cases h0 : rem = 0
        · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; cases h1
        · rw [if_neg h0, mem_support_bind_iff] at hr
          rcases hr with ⟨p, _, hkp⟩
          exact le_trans (ih p.1 (rem - 1) srem p.2 r hkp a' remAfter h1) (Nat.sub_le _ _)
    | inr msg =>
      dsimp only at hr
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; cases h1
      · rw [if_neg h0, mem_support_bind_iff] at hr
        rcases hr with ⟨p, _, hkp⟩
        exact le_trans (ih p.1 (rem - 1) (srem - 1) p.2 r hkp a' remAfter h1) (Nat.sub_le _ _)

private theorem footprint_detachedInteract_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem st, footprint (detachedInteract ω p rem srem st) ⊆ interactFootprint p rem ∪ hmsgDomain := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; simp [detachedInteract, interactFootprint]
  | query_bind q k ih =>
    intro rem srem st
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract ω (k x) rem srem st) ⊆
          (finsetUniv (unifSpec.Range coin)).biUnion (fun x => interactFootprint (k x) rem) ∪ hmsgDomain
        intro r hr
        obtain ⟨x, hx⟩ := (mem_footprint_query_inl coin _ r).mp hr
        rcases Finset.mem_union.mp (ih x rem srem st hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv x, h⟩)
        · exact Finset.mem_union_right _ h
      | inr hq =>
        change footprint (if rem = 0 then pure (none, st)
            else detachedQuery ω st hq >>= fun p => detachedInteract ω (k p.1) (rem - 1) srem p.2) ⊆
          (if rem = 0 then ∅
            else insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1)))) ∪ hmsgDomain
        by_cases h0 : rem = 0
        · simp [h0]
        · rw [if_neg h0, if_neg h0]
          have hlift : ∀ v r st', r ∈ footprint (detachedInteract ω (k v) (rem - 1) srem st') →
              r ∈ insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1))) ∪ hmsgDomain := by
            intro v r st' hr'
            rcases Finset.mem_union.mp (ih v (rem - 1) srem st' hr') with h | h
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, mem_finsetUniv v, h⟩))
            · exact Finset.mem_union_right _ h
          unfold detachedQuery
          cases allowedAns ω st hq with
          | some ans => simp only [pure_bind]; intro r hr; exact hlift ans r st hr
          | none =>
            simp only [bind_assoc, pure_bind]; intro r hr
            rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
            · exact Finset.mem_union_left _ (Finset.mem_insert_self r _)
            · exact hlift v r _ hv
    | inr msg =>
      change footprint (if rem = 0 ∨ srem = 0 then pure (none, st)
          else signStepDet ω st msg >>= fun p => detachedInteract ω (k p.1) (rem - 1) (srem - 1) p.2) ⊆
        (if rem = 0 then ∅
          else (finsetUniv (Option CompactSig)).biUnion (fun osig => interactFootprint (k osig) (rem - 1))) ∪ hmsgDomain
      by_cases h0 : rem = 0
      · simp [h0]
      · rw [if_neg h0]
        by_cases hs0 : srem = 0
        · simp [hs0]
        · rw [if_neg (by simp [h0, hs0])]
          apply footprint_bind_subset_union
          · unfold signStepDet
            apply footprint_bind_subset_union
            · cases hw : ω.top.outcome with
              | exhausted => simp only [signSearch, hw, honestRunHash_pure]; simp
              | found a =>
                rw [signSearch, hw]
                exact (footprint_honestRunHash_prSearch ω msg _ _).trans Finset.subset_union_right
            · intro _; simp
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
    rw [bind_assoc]; intro r hr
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

private theorem footprint_detachedFinalWin_subset_allDomain {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (detachedFinalWin ω Q adv) ⊆ allDomain Q adv := by
  unfold detachedFinalWin
  set pk := pkRootOf (ω.v.av topRootSite)
  apply footprint_bind_subset_support
  · refine (footprint_detachedInteract_subset ω (adv pk) Q (min Q LIFETIME) initDetState).trans ?_
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · exact interactFootprint_subset_allDomain Q adv pk h
    · exact hmsgDomain_subset_allDomain Q adv h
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
          detachedInteract_rem_le ω (adv pk) Q (min Q LIFETIME) initDetState
            (some (some forgery, remAfter), st1) hres _ _ rfl
        split_ifs
        · simp
        · apply footprint_bind_subset_union
          · refine (footprint_detachedRunHash_subset ω _ st1).trans ?_
            refine (footprint_cut_mono _ hremLe).trans ?_
            intro q hq
            apply verifyFootprint_subset_allDomain Q adv pk
            unfold verifyFootprint
            exact Finset.mem_biUnion.mpr ⟨forgery.message, mem_finsetUniv _,
              Finset.mem_biUnion.mpr ⟨forgery.signature, mem_finsetUniv _, hq⟩⟩
          · intro _; simp

theorem footprint_detachedFinal_subset_allDomain {m n : Nat} (ω : FullSecrets m n) (Q : Nat)
    (adv : Adversary M167Sizes) : footprint (detachedFinal ω Q adv) ⊆ allDomain Q adv := by
  cases hw : ω.top.outcome with
  | exhausted => simp [detachedFinal, hw]
  | found a => rw [detachedFinal, hw]; exact footprint_detachedFinalWin_subset_allDomain ω Q adv

theorem footprint_detachedGame_subset_allDomain {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (Q : Nat) (adv : Adversary M167Sizes) :
    footprint (detachedGame ω Q adv) ⊆ allDomain Q adv := by
  unfold detachedGame
  rw [map_eq_pure_bind]
  exact footprint_bind_subset_union _ _ _ (footprint_detachedFinal_subset_allDomain ω Q adv) (fun _ => by simp)

/-! ### 5. Invariants & single-step lemmas -/

theorem frame_none_of_hMsgFrame' {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    frame q = none :=
  frame_eq_none_of_queryTag_ne (by rw [queryTag_of_hMsgFrame h]; decide)

theorem wotsFrame_none_of_hMsgFrame' {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) :
    wotsFrame q = none := by
  have htag := queryTag_of_hMsgFrame h
  cases hw : wotsFrame q with
  | none => rfl
  | some r => have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this

theorem allowedAns_of_hMsgFrame {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) : allowedAns ω st q = none := by
  unfold allowedAns; rw [frame_none_of_hMsgFrame' h, wotsFrame_none_of_hMsgFrame' h]

theorem allowedAns_eq_fullOverlay {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) {q : Query} {ans : BitVec 256} (hal : allowedAns ω st q = some ans) :
    fullOverlay base ω q = ans := by
  classical
  unfold allowedAns at hal
  cases h0 : frame q with
  | some p0 =>
    rcases p0 with ⟨s, xs⟩
    rw [h0] at hal; dsimp only at hal
    by_cases pub : ∀ u ∈ parents s, Disclosed st.sd st.sw u
    · rw [if_pos pub] at hal
      rw [fullOverlay_framedRow base ω h0, hal]; rfl
    · rw [if_neg pub] at hal; cases hal
  | none =>
    rw [h0] at hal
    cases h4 : wotsFrame q with
    | some p4 =>
      rcases p4 with ⟨w, c, lt, rt⟩
      rw [h4] at hal; dsimp only at hal
      split_ifs at hal with hcond
      injection hal with hans; subst hans
      rw [fullOverlay_of_wotsFrame base ω h4, dif_pos hcond.2]
    | none => rw [h4] at hal; cases hal

theorem allowedAns_congr {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    {st1 st2 : DetState} (hsd : st1.sd = st2.sd) (hsw : st1.sw = st2.sw) (q : Query) :
    allowedAns ω st1 q = allowedAns ω st2 q := by
  cases st1; cases st2; dsimp only at hsd hsw; subst hsd hsw; rfl

private theorem undisclosedParentsMatch_of_canonical {v : CircuitVals} {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} {s : Site} {xs : List Node}
    (hxs : xs = (parents s).map (labelNode v)) (hnot : ¬ ∀ u ∈ parents s, Disclosed sd sw u) :
    UndisclosedParentsMatch v sd sw s xs := by
  refine ⟨?_, fun i u hu _ => ?_⟩
  · by_contra hcon; push Not at hcon; exact hnot hcon
  · rw [hxs, List.getElem?_map, hu]; rfl

structure DetInv (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hswRaw : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    firstSome (decodeHWots0 w.l.val) (htSearchCap M_WOTS w.l.val)
      (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) = some (ctr0, cw0)
  hsig : ∀ m r, st.sigPt m = some r →
    ∃ sig', st.log.Contains m sig' ∧ signFromSecrets base ω m = some sig' ∧
      ∃ j, (∀ k < j, trialFromSecrets base ω m k = none) ∧ (trialFromSecrets base ω m j).isSome = true ∧
        r = rAt (rOfAns (ω.prfMsg m)) j

def BadInv (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) : Prop :=
  st.badNow = false → ∀ q ∈ st.seenCase2,
    fullOverlay base ω q = base q ∧
    (∀ s xs, frame q = some (s, xs) → ¬ bindingMatch ω s (base q)) ∧
    (∀ r m, hMsgFrame q = some (r, m) → (r, m, decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base q)) ∈ st.tag3) ∧
    (∀ w c lt rt, wotsFrame q = some (w, c, lt, rt) → (w, (carryShift w.l.val (auth0CarryOf ω.v w)).symm (base q)) ∈ st.tag4Ans)

theorem detInv_init (ω : FullSecrets M_FTS M_WOTS) (base : Hash) : DetInv ω base initDetState :=
  ⟨signedConsistent_empty, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem badInv_init (ω : FullSecrets M_FTS M_WOTS) (base : Hash) : BadInv ω base initDetState :=
  fun _ _ h => (by cases h)

theorem detInv_of_eq {ω : FullSecrets M_FTS M_WOTS} {base : Hash} {st st' : DetState} (hdi : DetInv ω base st)
    (hsd : st'.sd = st.sd) (hsw : st'.sw = st.sw) (hsp : st'.sigPt = st.sigPt) (hlg : st'.log = st.log) :
    DetInv ω base st' :=
  ⟨hsd ▸ hsw ▸ hdi.hcons, hsw ▸ hdi.hswRaw, hsp ▸ hlg ▸ hdi.hsig⟩

theorem badInv_of_eq {ω : FullSecrets M_FTS M_WOTS} {base : Hash} {st st' : DetState} (hbi : BadInv ω base st)
    (hs : st'.seenCase2 = st.seenCase2) (h3 : st'.tag3 = st.tag3) (h4 : st'.tag4Ans = st.tag4Ans)
    (hb : st'.badNow = false → st.badNow = false) : BadInv ω base st' := by
  intro hnb q hq
  rw [hs] at hq
  obtain ⟨a, b, c, d⟩ := hbi (hb hnb) q hq
  exact ⟨a, b, fun r m hm => h3 ▸ c r m hm, fun w c' lt rt hw => h4 ▸ d w c' lt rt hw⟩

theorem recordBadDet_safeSync {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (q : Query) (y : BitVec 256) (hs : SafeSync st) : SafeSync (recordBadDet ω st q y) := by
  classical
  intro hno
  have hsd : (recordBadDet ω st q y).sd = st.sd := by
    unfold recordBadDet
    by_cases hseen : q ∈ st.seenCase2
    · rw [if_pos hseen]
    · rw [if_neg hseen]; dsimp only
      cases frame q with
      | some _ => rfl
      | none =>
        dsimp only; split_ifs
        · rfl
        · rfl
        · cases hMsgFrame q with
          | some _ => rfl
          | none => cases wotsFrame q <;> rfl
  rw [hsd] at hno
  have hsync := hs hno
  have hdf : decide (BadHalfCasc st.sd) = false := decide_eq_false hno
  unfold recordBadDet
  by_cases hseen : q ∈ st.seenCase2
  · rw [if_pos hseen]; exact hsync
  · rw [if_neg hseen]; dsimp only
    cases frame q with
    | some _ => dsimp only; rw [hsync, hdf]; simp
    | none =>
      dsimp only; split_ifs
      · dsimp only; rw [hsync, hdf]; simp
      · dsimp only; rw [hsync, hdf]; simp
      · cases hMsgFrame q with
        | some _ => exact hsync
        | none =>
          cases wotsFrame q with
          | some _ => dsimp only; rw [hsync, hdf]; simp
          | none => exact hsync

theorem recordBadDet_step (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState)
    (hbi : BadInv ω base st) (q : Query) (hnone : allowedAns ω st q = none) :
    let st' := recordBadDet ω st q (base q)
    (st'.badNow = false → st.badNow = false ∧ fullOverlay base ω q = base q) ∧
    BadInv ω base st' ∧
    st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.sigPt = st.sigPt ∧ st'.log = st.log ∧
    st'.honestH = st.honestH := by
  classical
  dsimp only; unfold recordBadDet
  by_cases hseen : q ∈ st.seenCase2
  · rw [if_pos hseen]
    exact ⟨fun hnb => ⟨hnb, (hbi hnb q hseen).1⟩, hbi, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg hseen]; dsimp only
    have hcases : ∀ (bNew bSafe : Bool) (t3 : List (RVal × Message × Option GoodDigest)) (t4 : List (WotsLeaf × BitVec 256)),
        (∀ x ∈ st.tag3, x ∈ t3) → (∀ x ∈ st.tag4Ans, x ∈ t4) →
        ((st.badNow || bNew) = false →
          fullOverlay base ω q = base q ∧
          (∀ s xs, frame q = some (s, xs) → ¬ bindingMatch ω s (base q)) ∧
          (∀ r m, hMsgFrame q = some (r, m) → (r, m, decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base q)) ∈ t3) ∧
          (∀ w c lt rt, wotsFrame q = some (w, c, lt, rt) → (w, (carryShift w.l.val (auth0CarryOf ω.v w)).symm (base q)) ∈ t4)) →
        let st' : DetState :=
          { st with seenCase2 := q :: st.seenCase2, badNow := st.badNow || bNew,
                    badNowSafe := st.badNowSafe || bSafe, tag3 := t3, tag4Ans := t4 }
        (st'.badNow = false → st.badNow = false ∧ fullOverlay base ω q = base q) ∧
        BadInv ω base st' ∧
        st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.sigPt = st.sigPt ∧ st'.log = st.log ∧
        st'.honestH = st.honestH := by
      intro bNew bSafe t3 t4 ht3 ht4 hqProp
      refine ⟨fun hnb => ⟨(Bool.or_eq_false_iff.mp hnb).1, (hqProp hnb).1⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
      intro hnb q' hq'
      have hnb0 := (Bool.or_eq_false_iff.mp hnb).1
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact hqProp hnb
      · obtain ⟨h1, h2, h3, h4⟩ := hbi hnb0 q' hrest
        exact ⟨h1, h2, fun r m hm => ht3 _ (h3 r m hm), fun w c lt rt hw => ht4 _ (h4 w c lt rt hw)⟩
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩; dsimp only
      apply hcases _ _ st.tag3 st.tag4Ans (fun _ h => h) (fun _ h => h)
      intro hnb
      have hnb2 := (Bool.or_eq_false_iff.mp hnb).2
      have hparF := (Bool.or_eq_false_iff.mp hnb2).1
      have houtF := (Bool.or_eq_false_iff.mp hnb2).2
      have htag : queryTag q = TAG_CIRCUIT := queryTag_eq_zero_of_frame h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [fullOverlay_framedRow base ω h0]
        have empty : framedRow ω q s xs = none := by
          by_cases pub : ∀ u ∈ parents s, Disclosed st.sd st.sw u
          · have h := hnone
            simp only [allowedAns, h0] at h
            rwa [if_pos pub] at h
          · have ns : ¬ (s = l3ParentSite ∨ s = l3Top1Site) := fun e =>
              pub (disclosed_search_parents _ _ ((e.elim Or.inl (fun right => Or.inr (Or.inl right)))))
            have nr : s ≠ topRootSite := fun e => pub (disclosed_search_parents _ _ (Or.inr (Or.inr e)))
            have diff : xs ≠ (parents s).map (labelNode ω.v) := fun eq =>
              (of_decide_eq_false hparF) (undisclosedParentsMatch_of_canonical eq pub)
            simp only [framedRow, ns, nr, diff, if_false]
        rw [empty]; rfl
      · intro s' xs' h0'
        rw [h0] at h0'; injection h0' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simpa using houtF
      · intro r m hm
        have := queryTag_of_hMsgFrame hm; rw [htag] at this; simp [TAG_CIRCUIT, TAG_H_MSG] at this
      · intro w c lt rt hw
        have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_CIRCUIT, TAG_H_WOTS] at this
    | none =>
      by_cases htag1 : queryTag q = TAG_PRF
      · rw [if_pos htag1]
        apply hcases _ _ st.tag3 st.tag4Ans (fun _ h => h) (fun _ h => h)
        intro hnb
        have hskNe : extractSkSeed q ≠ skSeedOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
        refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
          (fun r m hm => by have := queryTag_of_hMsgFrame hm; rw [htag1] at this; simp [TAG_PRF, TAG_H_MSG] at this),
          (fun w c lt rt hw => by have := queryTag_of_wotsFrame hw; rw [htag1] at this; simp [TAG_PRF, TAG_H_WOTS] at this)⟩
        rw [fullOverlay_of_queryTag_lt_two base ω (by rw [htag1]; simp [TAG_PRF])]
        unfold circuitOverlay
        have hprfNone : prfFrame (skSeedOf ω.sk) q = none := by
          cases hp : prfFrame (skSeedOf ω.sk) q with
          | none => rfl
          | some r => exact absurd (extractSkSeed_of_prfFrame hp).2 hskNe
        rw [h0]; simp only [ordinaryCircuitOverlay, h0, hprfNone]
      · rw [if_neg htag1]
        by_cases htag2 : queryTag q = TAG_PRF_MSG
        · rw [if_pos htag2]
          apply hcases _ _ st.tag3 st.tag4Ans (fun _ h => h) (fun _ h => h)
          intro hnb
          have hskNe : extractSkPrf q ≠ skPrfOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
          refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
            (fun r m hm => by have := queryTag_of_hMsgFrame hm; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this),
            (fun w c lt rt hw => by have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this)⟩
          have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
            cases hp : prfMsgFrame (skPrfOf ω.sk) q with
            | none => rfl | some m => exact absurd (queryTag_of_prfMsgFrame hp).2 hskNe
          have h4 : wotsFrame q = none := by
            cases hw : wotsFrame q with
            | none => rfl | some r => have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this
          have h1 : prfFrame (skSeedOf ω.sk) q = none := by
            cases hp : prfFrame (skSeedOf ω.sk) q with
            | none => rfl | some r => have := queryTag_eq_prf_of_prfFrame hp; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_PRF] at this
          unfold fullOverlay; rw [h2, h4]; unfold circuitOverlay; rw [h0]; simp only [ordinaryCircuitOverlay, h0, h1]
        · rw [if_neg htag2]
          cases h3 : hMsgFrame q with
          | some p3 =>
            rcases p3 with ⟨r, msg⟩; dsimp only
            have hgoal := hcases false false ((r, msg, decodeHMsgTarget (l3CarryWith ω.v ω.spine) (base q)) :: st.tag3) st.tag4Ans
              (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) (by
                intro _
                have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame h3
                refine ⟨fullOverlay_of_hMsgFrame base ω h3, (fun s xs h => by rw [h0] at h; cases h),
                  (fun r' m' hm => by
                    rw [h3] at hm; injection hm with hp
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact List.mem_cons_self),
                  (fun w c' lt rt hw => by have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this)⟩)
            simpa only [Bool.or_false] using hgoal
          | none =>
            cases h4 : wotsFrame q with
            | some p4 =>
              rcases p4 with ⟨w, c, lt, rt⟩; dsimp only
              apply hcases _ _ st.tag3 ((w, (carryShift w.l.val (auth0CarryOf ω.v w)).symm (base q)) :: st.tag4Ans)
                (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
              intro hnb
              have hndNot : ¬ (st.sw w = none ∧ (lt, rt) = honestMsgPair ω.v w) := by
                simpa using (Bool.or_eq_false_iff.mp hnb).2
              refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
                (fun r' m' hm => by rw [h3] at hm; cases hm),
                (fun w' c' lt' rt' hw' => by
                  rw [h4] at hw'; injection hw' with hp; rw [(Prod.mk.inj hp).1]; exact List.mem_cons_self)⟩
              rw [fullOverlay_of_wotsFrame base ω h4]
              have hnot : ¬ ((lt, rt) = honestMsgPair ω.v w ∧ inSearchPrefix (decodeHWots0 w.l.val)
                  (htSearchCap M_WOTS w.l.val) (vecPrefix (htSearchCap M_WOTS w.l.val)
                    (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) c) := by
                rintro ⟨hpair, hpref⟩
                cases hsw : st.sw w with
                | none => exact hndNot ⟨hsw, hpair⟩
                | some p =>
                  unfold allowedAns at hnone; rw [h0, h4] at hnone; dsimp only at hnone
                  rw [dif_pos ⟨by rw [hsw]; rfl, hpair, hpref⟩] at hnone; cases hnone
              rw [dif_neg hnot]
            | none =>
              have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
                cases hp : prfMsgFrame (skPrfOf ω.sk) q with
                | none => rfl | some m => exact absurd (queryTag_of_prfMsgFrame hp).1 htag2
              have h1 : prfFrame (skSeedOf ω.sk) q = none := by
                cases hp : prfFrame (skSeedOf ω.sk) q with
                | none => rfl | some r => exact absurd (queryTag_eq_prf_of_prfFrame hp) htag1
              have hfo : fullOverlay base ω q = base q := by
                unfold fullOverlay; rw [h2, h4]; unfold circuitOverlay; rw [h0]; simp only [ordinaryCircuitOverlay, h0, h1]
              dsimp only
              refine ⟨fun hnb => ⟨hnb, hfo⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
              intro hnb q' hq'
              rcases List.mem_cons.mp hq' with rfl | hrest
              · exact ⟨hfo, (fun s xs h => by rw [h0] at h; cases h),
                  (fun r m h => by rw [h3] at h; cases h),
                  (fun w c lt rt h => by rw [h4] at h; cases h)⟩
              · exact hbi hnb q' hrest

theorem recordBadDet_badNow_mono {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256) (h : st.badNow = true) :
    (recordBadDet ω st q y).badNow = true := by
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · rw [if_pos hs]; exact h
  · rw [if_neg hs]; dsimp only
    cases frame q with
    | some _ => simp [h]
    | none =>
      dsimp only; split_ifs
      · simp [h]
      · simp [h]
      · cases hMsgFrame q with
        | some _ => exact h
        | none => cases wotsFrame q with | some _ => simp [h] | none => exact h

theorem recordBadDet_badNow_false {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256)
    (h : (recordBadDet ω st q y).badNow = false) : st.badNow = false := by
  cases hb : st.badNow
  · rfl
  · rw [recordBadDet_badNow_mono ω st q y hb] at h; cases h

theorem recordBadDet_seen {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256) :
    (∀ x ∈ st.seenCase2, x ∈ (recordBadDet ω st q y).seenCase2) ∧
    q ∈ (recordBadDet ω st q y).seenCase2 ∧
    (recordBadDet ω st q y).honestH = st.honestH := by
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · rw [if_pos hs]; exact ⟨fun x hx => hx, hs, rfl⟩
  · rw [if_neg hs]; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; split
      · exact List.mem_cons_of_mem _ hx
      · split_ifs
        · exact List.mem_cons_of_mem _ hx
        · exact List.mem_cons_of_mem _ hx
        · split
          · exact List.mem_cons_of_mem _ hx
          · split <;> exact List.mem_cons_of_mem _ hx
    · split
      · exact List.mem_cons_self
      · split_ifs
        · exact List.mem_cons_self
        · exact List.mem_cons_self
        · split
          · exact List.mem_cons_self
          · split <;> exact List.mem_cons_self
    · split
      · rfl
      · split_ifs
        · rfl
        · rfl
        · split
          · rfl
          · split <;> rfl

theorem signFromFound_fields {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × GoodDigest)) :
    let st' := (signFromFound ω st msg found).2
    st'.seenCase2 = st.seenCase2 ∧ st'.tag3 = st.tag3 ∧ st'.tag4Ans = st.tag4Ans ∧ st'.honestH = st.honestH ∧
      (st'.badNow = false → st.badNow = false) := by
  dsimp only; unfold signFromFound
  rcases found with _ | ⟨j, gd⟩
  · exact ⟨rfl, rfl, rfl, rfl, id⟩
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, id⟩

private theorem log_contains_mono {log : SigningLog M167Sizes} (x : SigningLog M167Sizes) {m : Message}
    {s' : CompactSig} (h : log.Contains m s') : (log ++ x).Contains m s' := by
  rcases h with ⟨e, he, h1, h2⟩
  exact ⟨e, List.mem_append_left x he, h1, h2⟩

theorem detInv_signStepDetFixed (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState)
    (hdi : DetInv ω base st) (hbi : BadInv ω base st) (msg : Message) :
    DetInv ω base (signStepDetFixed ω base st msg).2 ∧ BadInv ω base (signStepDetFixed ω base st msg).2 := by
  set found := evalWithAnswerFn base (signSearch ω msg) with hfound
  set st0 : DetState := { st with honestH := queriedOn base (signSearch ω msg) ++ st.honestH }
  have hdi0 : DetInv ω base st0 := ⟨hdi.hcons, hdi.hswRaw, hdi.hsig⟩
  have hbi0 : BadInv ω base st0 := hbi
  change DetInv ω base (signFromFound ω st0 msg found).2 ∧ BadInv ω base (signFromFound ω st0 msg found).2
  obtain ⟨hs1, ht31, ht41, _, hb1⟩ := signFromFound_fields ω st0 msg found
  refine ⟨?_, badInv_of_eq hbi0 hs1 ht31 ht41 hb1⟩
  rcases hfEq : found with _ | ⟨j, gd⟩
  · have hst : (signFromFound ω st0 msg none).2 = { st0 with log := st0.log ++ [⟨msg, none⟩] } := rfl
    rw [hst]
    exact ⟨hdi0.hcons, hdi0.hswRaw, fun m r hm =>
      let ⟨s', hl, hs, hj⟩ := hdi0.hsig m r hm; ⟨s', log_contains_mono _ hl, hs, hj⟩⟩
  · have won : ∃ a, ω.top.outcome = .found a ∧
          evalWithAnswerFn base (prSearch ω msg M_FTS 0) = some (j,gd) := by
      have step : evalWithAnswerFn base (signSearch ω msg) = some (j,gd) := hfound ▸ hfEq
      cases hw : ω.top.outcome with
      | exhausted => rw [signSearch, hw, evalWithAnswerFn_pure] at step; cases step
      | found a => exact ⟨a, rfl, by simpa only [signSearch, hw] using step⟩
    obtain ⟨a, hw, step⟩ := won
    obtain ⟨_, hjlt, hrej, hdj, hpj⟩ := prSearch_some base ω msg M_FTS 0 j gd step
    have hall := (plantedSig_isSome_iff ω msg j gd).mp hpj
    let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
    unfold signFromFound; dsimp only
    generalize hw0 : plantedWots ω ⟨0, by decide⟩ pos = o0
    generalize hw1 : plantedWots ω ⟨1, by decide⟩ pos = o1
    generalize hw2 : plantedWots ω ⟨2, by decide⟩ pos = o2
    generalize hw3 : plantedWots ω ⟨3, by decide⟩ pos = o3
    have a0 := hall ⟨0, by decide⟩; have a1 := hall ⟨1, by decide⟩
    have a2 := hall ⟨2, by decide⟩; have a3 := hall ⟨3, by decide⟩
    change (plantedWots ω ⟨0, by decide⟩ pos).isSome = true at a0
    change (plantedWots ω ⟨1, by decide⟩ pos).isSome = true at a1
    change (plantedWots ω ⟨2, by decide⟩ pos).isSome = true at a2
    change (plantedWots ω ⟨3, by decide⟩ pos).isSome = true at a3
    rw [hw0] at a0; rw [hw1] at a1; rw [hw2] at a2; rw [hw3] at a3
    rcases o0 with _ | ⟨c0, cw0⟩; · cases a0
    rcases o1 with _ | ⟨c1, cw1⟩; · cases a1
    rcases o2 with _ | ⟨c2, cw2⟩; · cases a2
    rcases o3 with _ | ⟨c3, cw3⟩; · cases a3
    dsimp only
    let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
    let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
    let sig := encodeCompactSig (canonicalParsedSig ω.v gd cws (rAt (rOfAns (ω.prfMsg msg)) j) ctrs ω.spine)
    have hFirst4 : ∀ l : Fin D_LAYERS, plantedWots ω l pos = some (ctrs l, cws l) := by
      intro l; fin_cases l <;> assumption
    have hagree : ∀ l : Fin D_LAYERS, ∀ p, st0.sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l) := by
      intro l p hp
      have h1 := hdi0.hswRaw _ p.1 p.2 hp
      have h2 := hFirst4 l; unfold plantedWots at h2
      change firstSome (decodeHWots0 l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) =
          some (p.1, p.2) at h1
      rw [h2] at h1; have h3 := Option.some.inj h1
      exact Prod.ext (Prod.mk.inj h3).1.symm (Prod.mk.inj h3).2.symm
    have hval : ∀ l : Fin D_LAYERS, wotsValidX l.val (cws l) := by
      intro l
      have h2 := hFirst4 l; unfold plantedWots at h2
      obtain ⟨_, hdec, _, _⟩ := firstSome_some_spec (decodeHWots0 l.val) (htSearchCap M_WOTS l.val) _ (ctrs l) (cws l) h2
      exact decodeHWots0_validX hdec
    have htrialj : trialFromSecrets base ω msg j = some sig := trialFromSecrets_of_accept hdj hFirst4
    have hsigS : signFromSecrets base ω msg = some sig := by
      rw [signFromSecrets_of_win base ω msg hw]
      exact signLoopFromSecrets_of_first base ω msg htrialj M_FTS 0 (Nat.zero_le _) (by omega) hrej
    refine ⟨signedConsistent_updateSw4 hdi0.hcons gd ctrs cws hagree hval, ?_, ?_⟩
    · intro w ctr' cw' hw'
      change updateSw4 st0.sw pos ctrs cws w = some (ctr', cw') at hw'
      by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
      · rcases hex with ⟨l, rfl⟩
        rw [updateSw4_apply_layer] at hw'
        have hp := Option.some.inj hw'
        have h1 : ctrs l = ctr' := (Prod.mk.inj hp).1
        have h2 : cws l = cw' := (Prod.mk.inj hp).2
        rw [← h1, ← h2]; exact hFirst4 l
      · push Not at hex; rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw'
        exact hdi0.hswRaw w ctr' cw' hw'
    · intro m r hm
      have hm' : Function.update st0.sigPt msg (some (rAt (rOfAns (ω.prfMsg msg)) j)) m = some r := hm
      by_cases hmm : m = msg
      · subst hmm; rw [Function.update_self] at hm'
        have hrEq := (Option.some.inj hm').symm
        refine ⟨sig, ⟨⟨m, some sig⟩, List.mem_append_right st0.log List.mem_cons_self, rfl, rfl⟩, hsigS, j,
          fun k hk => hrej k (Nat.zero_le k) hk, by rw [htrialj]; rfl, hrEq⟩
      · rw [Function.update_of_ne hmm] at hm'
        obtain ⟨s', hl, hs, hj⟩ := hdi0.hsig m r hm'
        exact ⟨s', log_contains_mono _ hl, hs, hj⟩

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
    simulateQ (fixed base) (detachedRunHash ω p st) = pure (evalDetHash ω base p st) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [detachedRunHash, evalDetHash]
  | query_bind q k ih =>
    change simulateQ (fixed base) (detachedQuery ω st q >>= fun r => detachedRunHash ω (k r.1) r.2) = _
    unfold detachedQuery
    cases hal : allowedAns ω st q with
    | some ans => simp only [pure_bind, ih ans st]; simp [evalDetHash, hal]
    | none =>
      simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, fixed]
      rw [ih (base q) (recordBadDet ω st q (base q))]; simp [evalDetHash, hal]

theorem evalDetHash_query_bind {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (st : DetState) :
    evalDetHash ω base ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      match allowedAns ω st q with
      | some ans => evalDetHash ω base (k ans) st
      | none => evalDetHash ω base (k (base q)) (recordBadDet ω st q (base q)) := by
  simp [evalDetHash]

theorem evalDetHash_mono {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, (∀ x ∈ st.seenCase2, x ∈ (evalDetHash ω base p st).2.seenCase2) ∧
      (evalDetHash ω base p st).2.honestH = st.honestH ∧
      ((evalDetHash ω base p st).2.badNow = false → st.badNow = false) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st; exact ⟨fun x hx => hx, rfl, id⟩
  | query_bind q k ih =>
    intro st; rw [evalDetHash_query_bind]
    cases allowedAns ω st q with
    | some a => exact ih a st
    | none =>
      obtain ⟨h1, h2, h3⟩ := ih (base q) (recordBadDet ω st q (base q))
      obtain ⟨hs1, _, hh1⟩ := recordBadDet_seen ω st q (base q)
      exact ⟨fun x hx => h1 x (hs1 x hx), h2.trans hh1,
        fun h => recordBadDet_badNow_false ω st q (base q) (h3 h)⟩

theorem evalDetHash_spec {α : Type} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, DetInv ω base st → BadInv ω base st →
      let r := evalDetHash ω base p st
      DetInv ω base r.2 ∧ BadInv ω base r.2 ∧
      r.2.sd = st.sd ∧ r.2.sw = st.sw ∧ r.2.sigPt = st.sigPt ∧ r.2.log = st.log ∧
      r.2.honestH = st.honestH ∧
      (r.2.badNow = false →
        r.1 = evalWithAnswerFn (fullOverlay base ω) p ∧
        ∀ q ∈ queriedOn (fullOverlay base ω) p,
          allowedAns ω st q = some (fullOverlay base ω q) ∨ q ∈ r.2.seenCase2) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro st hdi hbi
    refine ⟨hdi, hbi, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun q hq => by simp [queriedOn] at hq⟩⟩
  | query_bind q k ih =>
    intro st hdi hbi; dsimp only; rw [evalDetHash_query_bind]
    cases hal : allowedAns ω st q with
    | some ans =>
      have hfo : fullOverlay base ω q = ans := allowedAns_eq_fullOverlay ω base st hal
      obtain ⟨hdi', hbi', hsd, hsw, hsp, hlg, hhh, hgood⟩ := ih ans st hdi hbi
      refine ⟨hdi', hbi', hsd, hsw, hsp, hlg, hhh, fun hnb => ?_⟩
      obtain ⟨hval, hqs⟩ := hgood hnb
      refine ⟨by change _ = evalWithAnswerFn (fullOverlay base ω) (k (fullOverlay base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (fullOverlay base ω) (k (fullOverlay base ω q)) at hq'
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact Or.inl (by rw [hfo]; exact hal)
      · rw [hfo] at hrest; exact hqs q' hrest
    | none =>
      obtain ⟨hstep, hbi1, hsd1, hsw1, hsp1, hlg1, hhh1⟩ := recordBadDet_step ω base st hbi q hal
      set st1 := recordBadDet ω st q (base q)
      have hdi1 : DetInv ω base st1 := detInv_of_eq hdi hsd1 hsw1 hsp1 hlg1
      obtain ⟨hdi2, hbi2, hsd2, hsw2, hsp2, hlg2, hhh2, hgood2⟩ := ih (base q) st1 hdi1 hbi1
      obtain ⟨_, hqSeen1, _⟩ := recordBadDet_seen ω st q (base q)
      obtain ⟨hseenMono, _, hbadMono⟩ := evalDetHash_mono ω base (k (base q)) st1
      refine ⟨hdi2, hbi2, hsd2.trans hsd1, hsw2.trans hsw1, hsp2.trans hsp1, hlg2.trans hlg1,
        hhh2.trans hhh1, fun hnb2 => ?_⟩
      have hnb1 : st1.badNow = false := hbadMono hnb2
      have hfo : fullOverlay base ω q = base q := (hstep hnb1).2
      obtain ⟨hval, hqs⟩ := hgood2 hnb2
      refine ⟨by change _ = evalWithAnswerFn (fullOverlay base ω) (k (fullOverlay base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (fullOverlay base ω) (k (fullOverlay base ω q)) at hq'
      rcases List.mem_cons.mp hq' with hEq | hrest
      · rw [hEq]; exact Or.inr (hseenMono q hqSeen1)
      · rw [hfo] at hrest
        rcases hqs q' hrest with hal' | hs'
        · exact Or.inl ((allowedAns_congr ω hsd1 hsw1 q').symm.trans hal')
        · exact Or.inr hs'

end ShrincsGolfCandidate.M167_2832.SecDetached
