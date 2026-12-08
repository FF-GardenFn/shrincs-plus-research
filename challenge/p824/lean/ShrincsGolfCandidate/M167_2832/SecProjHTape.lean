-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.SecProjHGen

/-!
# `M167_2832` `(H)` Projection: Coin Tape & Eager-Walk Coupling Helpers (`SecProjHTape.lean`)

Zero dependency on `Bgs4.Scheme`. Combines:
1. Pre-sampled adversary coin tape (`tapeRun`, `cb`, `TS`, `detachedInteract_tape`, `detachedFinal_tape`).
2. `recordBadDet` / `signFromFound` projection lemmas, `ewalk_prSearch`, `covBgs` (`covBgs_mono`,
   `covBgs_samePos`), coupling invariant `CInv`, and `final_bad_imp`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjH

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
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecR97Eager
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (detBadH)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Core advSeen isHonestSig)
open scoped ENNReal

set_option maxHeartbeats 1000000
attribute [local irreducible] SecCircuit.topTrialsM Scheme.searchL3NonzeroM
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend
attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal M_WOTS

/-! ### 1. Adversary coin tape (`tapeRun`, `cb`, `TS`, `detachedFinal_tape`) -/

abbrev Spec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec M167Sizes
abbrev Tape : Type := ℕ × ℕ → ℕ

def coinOf (tp : Tape) (i n : ℕ) : Fin (n + 1) := ⟨tp (i, n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

noncomputable def tapeRun {α : Type} (tp : Tape) : OracleComp Spec α → ℕ → OracleComp Spec α :=
  OracleComp.construct (fun a _ => pure a) (fun q _ recur i =>
    match q, recur with
    | .inl (.inl n), recur => recur (coinOf tp i n) (i + 1)
    | .inl (.inr hq), recur =>
        (liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= fun u => recur u i
    | .inr msg, recur =>
        (liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= fun u => recur u i)

theorem tapeRun_pure {α : Type} (tp : Tape) (a : α) (i : ℕ) : tapeRun tp (pure a) i = pure a := by
  simp [tapeRun]

theorem tapeRun_coin {α : Type} (tp : Tape) (n : ℕ) (k : Spec.Range (.inl (.inl n)) → OracleComp Spec α) (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= k) i =
      tapeRun tp (k (coinOf tp i n)) (i + 1) := by
  simp [tapeRun]

theorem tapeRun_hash {α : Type} (tp : Tape) (hq : Query) (k : Spec.Range (.inl (.inr hq)) → OracleComp Spec α)
    (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= k) i =
      (liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= fun u =>
        tapeRun tp (k u) i := by
  simp [tapeRun]

theorem tapeRun_sign {α : Type} (tp : Tape) (msg : Message) (k : Spec.Range (.inr msg) → OracleComp Spec α)
    (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= k) i =
      (liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= fun u =>
        tapeRun tp (k u) i := by
  simp [tapeRun]

theorem tapeRun_congr {α : Type} (p : OracleComp Spec α) :
    ∀ (i : ℕ) (tp tp' : Tape), (∀ j n, i ≤ j → tp (j, n) = tp' (j, n)) → tapeRun tp p i = tapeRun tp' p i := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i tp tp' _; simp [tapeRun_pure]
  | query_bind q k ih =>
    intro i tp tp' h
    rcases q with (n | hq) | msg
    · rw [tapeRun_coin, tapeRun_coin]
      have hc : coinOf tp i n = coinOf tp' i n := Fin.ext (by unfold coinOf; dsimp only; rw [h i n le_rfl])
      rw [hc]
      exact ih _ (i + 1) tp tp' (fun j n' hj => h j n' (by omega))
    · rw [tapeRun_hash, tapeRun_hash]; congr 1; funext u; exact ih u i tp tp' h
    · rw [tapeRun_sign, tapeRun_sign]; congr 1; funext u; exact ih u i tp tp' h

noncomputable def cb {α : Type} : OracleComp Spec α → ℕ :=
  OracleComp.construct (fun _ => 0) (fun q _ recur =>
    match q, recur with
    | .inl (.inl n), recur => max (n + 1) (1 + Finset.univ.sup (fun x : Fin (n + 1) => recur x))
    | .inl (.inr _), recur => Finset.univ.sup (fun x : BitVec 256 => recur x)
    | .inr _, recur => Finset.univ.sup (fun x : Option (Bytes M167Sizes.signature) => recur x))

theorem cb_coin {α : Type} (n : ℕ) (k : Spec.Range (.inl (.inl n)) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= k) =
      max (n + 1) (1 + Finset.univ.sup (fun x : Fin (n + 1) => cb (k x))) := by
  simp [cb]

theorem cb_hash {α : Type} (hq : Query) (k : Spec.Range (.inl (.inr hq)) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= k) =
      Finset.univ.sup (fun x : BitVec 256 => cb (k x)) := by
  simp [cb]

theorem cb_sign {α : Type} (msg : Message) (k : Spec.Range (.inr msg) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= k) =
      Finset.univ.sup (fun x : Option (Bytes M167Sizes.signature) => cb (k x)) := by
  simp [cb]

def tapeList (K : ℕ) : List (ℕ × ℕ) := (List.range K) ×ˢ (List.range K)

theorem tapeList_nodup (K : ℕ) : (tapeList K).Nodup := (List.nodup_range).product (List.nodup_range)

theorem mem_tapeList {K i n : ℕ} (hi : i < K) (hn : n < K) : (i, n) ∈ tapeList K := by
  unfold tapeList; simp [List.mem_product, hi, hn]

noncomputable def coinLaw (k : ℕ × ℕ) : ProbComp ℕ :=
  (fun x : Fin (k.2 + 1) => x.val) <$> (query (spec := unifSpec) k.2 : ProbComp (Fin (k.2 + 1)))

noncomputable def TS (K : ℕ) : ProbComp Tape := sampleFnD (tapeList K) 0 coinLaw

noncomputable def detQF (H : Hash) (ω : Sec) (st : DetState) (q : Query) : BitVec 256 × DetState :=
  match allowedAns ω st q with
  | some ans => (ans, st)
  | none => (H q, recordBadDet ω st q (H q))

theorem simulateQ_fixed_detachedQuery (H : Hash) (ω : Sec) (st : DetState) (q : Query) :
    simulateQ (fixed H) (detachedQuery ω st q) = pure (detQF H ω st q) := by
  unfold detachedQuery detQF
  cases allowedAns ω st q with
  | some ans => simp
  | none => simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure]; rfl

theorem coinOf_update (tp : Tape) (i n : ℕ) (x : Fin (n + 1)) :
    coinOf (Function.update tp (i, n) x.val) i n = x := by
  apply Fin.ext; simp [coinOf, Nat.mod_eq_of_lt x.isLt]

theorem detachedInteract_tape (ω : Sec) (H : Hash) (K : ℕ) {α : Type} :
    ∀ (p : OracleComp Spec α) (i rem srem : ℕ) (st : DetState), i + cb p ≤ K →
      𝒮[simulateQ (fixed H) (detachedInteract ω p rem srem st)] =
        𝒮[TS K >>= fun tp => simulateQ (fixed H) (detachedInteract ω (tapeRun tp p i) rem srem st)] := by
  intro p
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i rem srem st _
    simp only [tapeRun_pure, detachedInteract_pure]
    exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
  | query_bind q k ih =>
    intro i rem srem st hK
    rcases q with (n | hq) | msg
    · rw [cb_coin] at hK
      have hn : n < K := by omega
      have hi : i < K := by omega
      have hk : ∀ x : Fin (n + 1), i + 1 + cb (k x) ≤ K := by
        intro x
        have := Finset.le_sup (f := fun x : Fin (n + 1) => cb (k x)) (Finset.mem_univ x)
        omega
      rw [detachedInteract_query]
      simp only [tapeRun_coin, simulateQ_bind, simulateQ_spec_query]
      change 𝒮[(query (spec := unifSpec) n : ProbComp _) >>= fun x =>
        simulateQ (fixed H) (detachedInteract ω (k x) rem srem st)] = _
      rw [show TS K = sampleFnD (tapeList K) 0 coinLaw from rfl]
      rw [← sampleFnD_absorb (tapeList K) (tapeList_nodup K) 0 coinLaw (i, n) (mem_tapeList hi hn)
        (fun tp => simulateQ (fixed H) (detachedInteract ω (tapeRun tp (k (coinOf tp i n)) (i + 1)) rem srem st))]
      unfold coinLaw
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
      apply evalSPMF_bind_congr'; intro x
      rw [ih x (i + 1) rem srem st (hk x), show TS K = sampleFnD (tapeList K) 0 coinLaw from rfl]
      apply evalSPMF_bind_congr'; intro tp
      rw [coinOf_update, tapeRun_congr (k x) (i + 1) (Function.update tp (i, n) x.val) tp (fun j n' hj => ?_)]
      rw [Function.update_of_ne (fun h => by have := congrArg Prod.fst h; simp at this; omega)]
    · rw [cb_hash] at hK
      have hk : ∀ u : BitVec 256, i + cb (k u) ≤ K := by
        intro u; have := Finset.le_sup (f := fun x : BitVec 256 => cb (k x)) (Finset.mem_univ u); omega
      simp only [tapeRun_hash, detachedInteract_query]
      by_cases h0 : rem = 0
      · simp only [h0, if_true]
        exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_detachedQuery, pure_bind]
        exact ih _ i (rem - 1) srem _ (hk _)
    · rw [cb_sign] at hK
      have hk : ∀ u : Option (Bytes M167Sizes.signature), i + cb (k u) ≤ K := by
        intro u
        have := Finset.le_sup (f := fun x : Option (Bytes M167Sizes.signature) => cb (k x)) (Finset.mem_univ u)
        omega
      simp only [tapeRun_sign, detachedInteract_query]
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp only [h0, if_true]
        exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        exact ih _ i (rem - 1) (srem - 1) _ (hk _)

noncomputable def advT (tp : Tape) (adv : Adversary M167Sizes) : Adversary M167Sizes :=
  fun pk => tapeRun tp (adv pk) 0

theorem detachedFinal_tape (ω : Sec) (H : Hash) (Q : ℕ) (adv : Adversary M167Sizes) (K : ℕ)
    (hK : cb (adv (pkRootOf (ω.v.av topRootSite))) ≤ K) :
    𝒮[simulateQ (fixed H) (detachedFinal ω Q adv)] =
      𝒮[TS K >>= fun tp => simulateQ (fixed H) (detachedFinal ω Q (advT tp adv))] := by
  cases hw : ω.top.outcome with
  | exhausted =>
    simp only [detachedFinal, hw, simulateQ_pure]
    exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero (TS K) (by simp) _).symm
  | found a =>
    simp only [detachedFinal, hw, detachedFinalWin, advT, simulateQ_bind]
    rw [R97ProbBase.evalSPMF_bind_left
      (detachedInteract_tape ω H K _ 0 Q (min Q LIFETIME) initDetState (by omega))]
    simp only [bind_assoc]

/-! ### 2. `recordBadDet`, `sff`, `covBgs`, `ewalk_prSearch`, and `CInv` -/

theorem recordBadDet_hmsg (ω : Sec) (st : DetState) {q : Query} {r : RVal} {m : Message}
    (hq : hMsgFrame q = some (r, m)) (y : BitVec 256) :
    recordBadDet ω st q y =
      if q ∈ st.seenCase2 then st else
        { st with seenCase2 := q :: st.seenCase2, tag3 := (r, m, decodeHMsgTarget (l3CarryWith ω.v ω.spine) y) :: st.tag3 } := by
  classical
  have htag := queryTag_of_hMsgFrame hq
  have hfr : frame q = none := frame_eq_none_of_queryTag_ne (by rw [htag]; decide)
  have h1 : queryTag q ≠ TAG_PRF := by rw [htag]; decide
  have h2 : queryTag q ≠ TAG_PRF_MSG := by rw [htag]; decide
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · simp only [hs, if_true]
  · simp only [hs, if_false, hfr, h1, h2, hq]

theorem recordBadDet_nonH (ω : Sec) (st : DetState) {q : Query} (hq : hMsgFrame q = none) (y : BitVec 256) :
    (recordBadDet ω st q y).sd = st.sd ∧ (recordBadDet ω st q y).sigPt = st.sigPt ∧
      (recordBadDet ω st q y).log = st.log ∧ (recordBadDet ω st q y).tag3 = st.tag3 ∧
      (recordBadDet ω st q y).seenCase2 = (if q ∈ st.seenCase2 then st.seenCase2 else q :: st.seenCase2) := by
  classical
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · simp [hs]
  · simp only [hs, if_false]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [hq]; dsimp only
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem recordBadDet_honestH (ω : Sec) (st : DetState) (q : Query) (y : BitVec 256) (h : List Query) :
    recordBadDet ω { st with honestH := h } q y = { recordBadDet ω st q y with honestH := h } := by
  classical
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · simp only [hs, if_true]
  · simp only [hs, if_false]
    split
    · rfl
    · split_ifs
      · rfl
      · rfl
      · split
        · rfl
        · split <;> rfl

theorem signFromFound_honestH (ω : Sec) (st : DetState) (msg : Message) (f : Option (Nat × GoodDigest))
    (h : List Query) :
    signFromFound ω { st with honestH := h } msg f =
      ((signFromFound ω st msg f).1, { (signFromFound ω st msg f).2 with honestH := h }) := by
  unfold signFromFound
  rcases f with _ | ⟨j, gd⟩
  · rfl
  · dsimp only; split <;> rfl

/-- `signFromFound` on an accepted digest, parameterized by `(pw, v, R)`. -/
noncomputable def sff (pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits))
    (v : CircuitVals) (sp : Option L3Spine) (R : RVal) (st : DetState) (msg : Message) (gd : GoodDigest) :
    Option CompactSig × DetState :=
  let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
  match pw ⟨0, by decide⟩ pos, pw ⟨1, by decide⟩ pos, pw ⟨2, by decide⟩ pos, pw ⟨3, by decide⟩ pos with
  | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
      let sig := encodeCompactSig (canonicalParsedSig v gd ![cw0, cw1, cw2, cw3] R ![c0, c1, c2, c3] sp)
      (some sig, { st with
        sd := gd :: st.sd
        sw := updateSw4 st.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
        sigPt := Function.update st.sigPt msg (some R)
        log := st.log ++ [⟨msg, some sig⟩] })
  | _, _, _, _ => (none, { st with log := st.log ++ [⟨msg, none⟩] })

theorem signFromFound_eq_sff (ω : Sec) (st : DetState) (msg : Message) (j : Nat) (gd : GoodDigest) :
    signFromFound ω st msg (some (j, gd)) = sff (plantedWots ω) ω.v ω.spine (rAt (rOfAns (ω.prfMsg msg)) j) st msg gd := rfl

theorem sff_honestH (pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits))
    (v : CircuitVals) (sp : Option L3Spine) (R : RVal) (st : DetState) (msg : Message) (gd : GoodDigest) (h : List Query) :
    sff pw v sp R { st with honestH := h } msg gd =
      ((sff pw v sp R st msg gd).1, { (sff pw v sp R st msg gd).2 with honestH := h }) := by
  unfold sff; dsimp only; split <;> rfl

theorem plantedWots_congr {ω1 ω2 : Sec} (hw : ω1.wotsRaw = ω2.wotsRaw) : plantedWots ω1 = plantedWots ω2 := by
  funext l pos; unfold plantedWots; rw [hw]

theorem accOK_pos (ω : Sec) {g1 g2 : GoodDigest} (h : g1.htPos = g2.htPos) : accOK ω g1 = accOK ω g2 := by
  unfold accOK; simp only [h]

/-- Digest coverage predicate on `List GoodDigest` for `M167_2832`. -/
def covBgs (sd : List GoodDigest) (gd : GoodDigest) : Prop :=
  bgsCoveredList (histAt sd gd.posNat) gd.bgs

theorem covBgs_mono (l1 l2 : List GoodDigest) (gd : GoodDigest)
    (hsub : ∀ y ∈ l1, y ∈ l2) (hc : covBgs l1 gd) : covBgs l2 gd :=
  bgsCoveredList_mono _ _ _ (histAt_mono hsub gd.posNat) hc

theorem covBgs_samePos {sd : List GoodDigest} {gd : GoodDigest} (hc : covBgs sd gd) :
    ∃ p ∈ sd, p.htPos = gd.htPos := by
  obtain ⟨b, hb, _, _⟩ := hc.2 ⟨0, by decide⟩
  obtain ⟨p, hp, hpos, _⟩ := mem_histAt_iff.mp hb
  exact ⟨p, hp, htPosToFin_inj (Fin.ext hpos)⟩

theorem decFam_eq (ω : Sec) (a : BitVec 256) :
    decFam ω a = match decodeHMsgTarget (l3CarryWith ω.v ω.spine) a with
      | none => none
      | some gd => if accOK ω gd = true then some gd else none := rfl

theorem eval_prSearch_succ (ω : Sec) (H : Hash) (msg : Message) (n i : Nat) :
    evalWithAnswerFn H (prSearch ω msg (n + 1) i) =
      match decFam ω (H (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
      | some gd => some (i, gd)
      | none => evalWithAnswerFn H (prSearch ω msg n (i + 1)) := by
  rw [prSearch_succ, decFam_eq]
  show evalWithAnswerFn H (match decodeHMsgTarget (l3CarryWith ω.v ω.spine) (H (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
    | none => prSearch ω msg n (i + 1)
    | some gd => if (plantedSig ω msg i gd).isSome then pure (some (i, gd)) else prSearch ω msg n (i + 1)) = _
  cases decodeHMsgTarget (l3CarryWith ω.v ω.spine) (H (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => rfl
  | some gd =>
    dsimp only
    rw [plantedSig_isSome_eq]
    cases accOK ω gd <;> simp

theorem ewalk_prSearch (ω : Sec) (H : Hash) (T : G97 × Message → Option GoodDigest)
    (hT : ∀ r m, T (ofR r, m) = decFam ω (H (wireHMsg r m))) (msg : Message) :
    ∀ (n i : Nat) (κ : G97 × Message → Option (Option GoodDigest)), (∀ z, κ (z, msg) ≠ none → T (z, msg) = none) →
      (ewalk (Pfam ω) msg (ofR (rOfAns (ω.prfMsg msg))) T n i κ).1 =
          (evalWithAnswerFn H (prSearch ω msg n i)).map (fun p => lineG (ofR (rOfAns (ω.prfMsg msg))) p.1) ∧
        ∀ j gd, evalWithAnswerFn H (prSearch ω msg n i) = some (j, gd) →
          T (lineG (ofR (rOfAns (ω.prfMsg msg))) j, msg) = some gd := by
  intro n
  induction n with
  | zero =>
    intro i κ _
    refine ⟨rfl, fun j gd h => ?_⟩
    simp [prSearch] at h
  | succ n ih =>
    intro i κ hκ
    set R0 := rOfAns (ω.prfMsg msg) with hR0
    have hline : (Pfam ω).line (ofR R0) i = lineG (ofR R0) i := rfl
    have hz : T (lineG (ofR R0) i, msg) = decFam ω (H (wireHMsg (rAt R0 i) msg)) := by
      rw [← ofR_rAt]; exact hT _ _
    rw [eval_prSearch_succ, ← hR0, ← hz]
    simp only [ewalk, hline]
    cases hc : κ (lineG (ofR R0) i, msg) with
    | some _ =>
      have hT0 : T (lineG (ofR R0) i, msg) = none := hκ _ (by rw [hc]; simp)
      rw [hT0]; exact ih (i + 1) κ hκ
    | none =>
      cases hTz : T (lineG (ofR R0) i, msg) with
      | some g =>
        refine ⟨rfl, fun j gd h => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact hTz
      | none =>
        refine ih (i + 1) _ fun z hz' => ?_
        by_cases e : (z, msg) = (lineG (ofR R0) i, msg)
        · have : z = lineG (ofR R0) i := congrArg Prod.fst e
          subst this; exact hTz
        · rw [Function.update_of_ne e] at hz'; exact hκ z hz'

/-- The coupling invariant between the detached state and the eager R97 core. -/
structure CInv (ω : Sec) (r0t : Message → G97) (T : G97 × Message → Option GoodDigest) (st : DetState)
    (c : Core G97 Message GoodDigest) : Prop where
  tinv : TInv (Pfam ω) r0t T c
  sd : ∀ y ∈ st.sd, y ∈ c.sd
  sdok : ∀ y ∈ st.sd, accOK ω y = true
  sig : ∀ m x, IsSignedAt c m x → st.sigPt m = some (toR x)
  tag : ∀ e ∈ st.tag3, ∀ gd, e.2.2 = some gd → accOK ω gd = true →
    (ofR e.1, e.2.1, gd) ∈ advSeen c ∨ IsSignedAt c e.2.1 (ofR e.1)

theorem final_bad_imp {ω : Sec} {r0t : Message → G97} {T : G97 × Message → Option GoodDigest} {st : DetState}
    {c : Core G97 Message GoodDigest} (h : CInv ω r0t T st c) (hb : finalBadH st = true) : detBadH covBgs c := by
  classical
  unfold finalBadH at hb
  obtain ⟨e, he, hbad⟩ := List.any_eq_true.mp hb
  unfold hmsgBadEntry at hbad
  cases hd : e.2.2 with
  | none => rw [hd] at hbad; cases hbad
  | some gd =>
    rw [hd] at hbad
    have hb2 := of_decide_eq_true hbad
    obtain ⟨hcov, hne⟩ := hb2
    obtain ⟨p, hp, hpos⟩ := covBgs_samePos hcov
    have hacc : accOK ω gd = true := by rw [← accOK_pos ω hpos]; exact h.sdok p hp
    have hns : ¬ IsSignedAt c e.2.1 (ofR e.1) := by
      intro hs; apply hne; rw [h.sig _ _ hs, toR_ofR]
    rcases h.tag e he gd hd hacc with hseen | hs
    · refine ⟨(ofR e.1, e.2.1, gd), hseen, fun hh => hns ?_, covBgs_mono _ _ _ h.sd hcov⟩
      obtain ⟨k, hk | hk⟩ := hh
      · exact ⟨gd, Or.inr ⟨k, hk⟩⟩
      · exact ⟨gd, Or.inl hk⟩
    · exact absurd hs hns

end ShrincsGolfCandidate.M167_2832.SecProjH
