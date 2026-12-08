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
open ShrincsGolfCandidate.M167_2832.SecHonest hiding canonicalParsedSigZ
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecDetached.RecordLast (canonicalParsedSigZ)
open ShrincsGolfCandidate.M167_2832.SecR97Eager
open ShrincsGolfCandidate.M167_2832.MaxFormClosure (detBadH)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Core advSeen isHonestSig)
open scoped ENNReal

set_option maxHeartbeats 1000000
attribute [local irreducible] Scheme.searchPadM Scheme.padNonzeroM plantedWots SecDetached.plantedSig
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

theorem tapeRun_pure {α : Type} (tp : Tape) (a : α) (i : ℕ) : tapeRun tp (pure a) i = pure a := sorry

theorem tapeRun_coin {α : Type} (tp : Tape) (n : ℕ) (k : Spec.Range (.inl (.inl n)) → OracleComp Spec α) (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= k) i =
      tapeRun tp (k (coinOf tp i n)) (i + 1) := sorry

theorem tapeRun_hash {α : Type} (tp : Tape) (hq : Query) (k : Spec.Range (.inl (.inr hq)) → OracleComp Spec α)
    (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= k) i =
      (liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= fun u =>
        tapeRun tp (k u) i := sorry

theorem tapeRun_sign {α : Type} (tp : Tape) (msg : Message) (k : Spec.Range (.inr msg) → OracleComp Spec α)
    (i : ℕ) :
    tapeRun tp ((liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= k) i =
      (liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= fun u =>
        tapeRun tp (k u) i := sorry

theorem tapeRun_congr {α : Type} (p : OracleComp Spec α) :
    ∀ (i : ℕ) (tp tp' : Tape), (∀ j n, i ≤ j → tp (j, n) = tp' (j, n)) → tapeRun tp p i = tapeRun tp' p i := sorry

noncomputable def cb {α : Type} : OracleComp Spec α → ℕ :=
  OracleComp.construct (fun _ => 0) (fun q _ recur =>
    match q, recur with
    | .inl (.inl n), recur => max (n + 1) (1 + Finset.univ.sup (fun x : Fin (n + 1) => recur x))
    | .inl (.inr _), recur => Finset.univ.sup (fun x : BitVec 256 => recur x)
    | .inr _, recur => Finset.univ.sup (fun x : Option (Bytes M167Sizes.signature) => recur x))

theorem cb_coin {α : Type} (n : ℕ) (k : Spec.Range (.inl (.inl n)) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= k) =
      max (n + 1) (1 + Finset.univ.sup (fun x : Fin (n + 1) => cb (k x))) := sorry

theorem cb_hash {α : Type} (hq : Query) (k : Spec.Range (.inl (.inr hq)) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= k) =
      Finset.univ.sup (fun x : BitVec 256 => cb (k x)) := sorry

theorem cb_sign {α : Type} (msg : Message) (k : Spec.Range (.inr msg) → OracleComp Spec α) :
    cb ((liftM (OracleSpec.query (spec := Spec) (.inr msg)) : OracleComp Spec _) >>= k) =
      Finset.univ.sup (fun x : Option (Bytes M167Sizes.signature) => cb (k x)) := sorry

def tapeList (K : ℕ) : List (ℕ × ℕ) := (List.range K) ×ˢ (List.range K)

theorem tapeList_nodup (K : ℕ) : (tapeList K).Nodup := sorry

theorem mem_tapeList {K i n : ℕ} (hi : i < K) (hn : n < K) : (i, n) ∈ tapeList K := sorry

noncomputable def coinLaw (k : ℕ × ℕ) : ProbComp ℕ :=
  (fun x : Fin (k.2 + 1) => x.val) <$> (query (spec := unifSpec) k.2 : ProbComp (Fin (k.2 + 1)))

noncomputable def TS (K : ℕ) : ProbComp Tape := sampleFnD (tapeList K) 0 coinLaw

noncomputable def detQF (H : Hash) (ω : Sec) (st : DetState) (q : Query) : BitVec 256 × DetState :=
  match allowedAnsZ ω st q with
  | some ans => (ans, st)
  | none => (H q, recordBadDet ω st q (H q))

theorem simulateQ_fixed_detachedQuery (H : Hash) (ω : Sec) (st : DetState) (q : Query) :
    simulateQ (fixed H) (detachedQuery ω st q) = pure (detQF H ω st q) := sorry

theorem coinOf_update (tp : Tape) (i n : ℕ) (x : Fin (n + 1)) :
    coinOf (Function.update tp (i, n) x.val) i n = x := sorry

theorem detachedInteract_tape (ω : Sec) (H : Hash) (K : ℕ) {α : Type} :
    ∀ (p : OracleComp Spec α) (i rem srem : ℕ) (st : DetState), i + cb p ≤ K →
      𝒮[simulateQ (fixed H) (detachedInteract ω p rem srem st)] =
        𝒮[TS K >>= fun tp => simulateQ (fixed H) (detachedInteract ω (tapeRun tp p i) rem srem st)] := sorry

noncomputable def advT (tp : Tape) (adv : Adversary M167Sizes) : Adversary M167Sizes :=
  fun pk => tapeRun tp (adv pk) 0

theorem detachedFinal_tape (ω : Sec) (H : Hash) (Q : ℕ) (adv : Adversary M167Sizes) (K : ℕ)
    (hK : cb (adv (pkRootOf (ω.v.av topRootSite))) ≤ K) :
    𝒮[simulateQ (fixed H) (detachedFinal ω Q adv)] =
      𝒮[TS K >>= fun tp => simulateQ (fixed H) (detachedFinal ω Q (advT tp adv))] := sorry

/-! ### 2. `recordBadDet`, `sff`, `covBgs`, `ewalk_prSearch`, and `CInv` -/

theorem recordBadDet_hmsg (ω : Sec) (st : DetState) {q : Query} {r : RVal} {m : Message}
    (hq : hMsgFrame q = some (r, m)) (y : BitVec 256) :
    recordBadDet ω st q y =
      if q ∈ st.seenCase2 then st else
        { st with seenCase2 := q :: st.seenCase2, tag3 := (r, m, decodeHMsgTarget (l3CarryWith ω.v ω.spine) y) :: st.tag3 } := sorry

theorem recordBadDet_nonH (ω : Sec) (st : DetState) {q : Query} (hq : hMsgFrame q = none) (y : BitVec 256) :
    (recordBadDet ω st q y).sd = st.sd ∧ (recordBadDet ω st q y).sigPt = st.sigPt ∧
      (recordBadDet ω st q y).log = st.log ∧ (recordBadDet ω st q y).tag3 = st.tag3 ∧
      (recordBadDet ω st q y).seenCase2 = (if q ∈ st.seenCase2 then st.seenCase2 else q :: st.seenCase2) := sorry

theorem recordBadDet_honestH (ω : Sec) (st : DetState) (q : Query) (y : BitVec 256) (h : List Query) :
    recordBadDet ω { st with honestH := h } q y = { recordBadDet ω st q y with honestH := h } := sorry

theorem signFromFound_honestH (ω : Sec) (st : DetState) (msg : Message) (f : Option (Nat × GoodDigest))
    (h : List Query) :
    signFromFound ω { st with honestH := h } msg f =
      ((signFromFound ω st msg f).1, { (signFromFound ω st msg f).2 with honestH := h }) := sorry

/-- `signFromFound` on an accepted digest, using its WOTS tapes and total selected-or-baseline opening. -/
noncomputable def sff (pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits))
    (v : CircuitVals) (record : (k : TreeKey) → PadRecord k) (R : RVal) (st : DetState) (msg : Message) (gd : GoodDigest) :
    Option CompactSig × DetState :=
  let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
  match pw ⟨0, by decide⟩ pos, pw ⟨1, by decide⟩ pos, pw ⟨2, by decide⟩ pos, pw ⟨3, by decide⟩ pos with
  | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
      let sig := encodeCompactSig (canonicalParsedSigZ v gd ![cw0, cw1, cw2, cw3] R ![c0, c1, c2, c3] record)
      (some sig, { st with
        sd := gd :: st.sd
        sw := updateSw4 st.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
        sigPt := Function.update st.sigPt msg (some R)
        log := st.log ++ [⟨msg, some sig⟩] })
  | _, _, _, _ => (none, { st with log := st.log ++ [⟨msg, none⟩] })

theorem signFromFound_eq_sff (ω : Sec) (st : DetState) (msg : Message) (j : Nat) (gd : GoodDigest) :
    signFromFound ω st msg (some (j, gd)) = sff (plantedWots ω) ω.v ω.record (rAt (rOfAns (ω.prfMsg msg)) j) st msg gd := sorry

theorem sff_honestH (pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits))
    (v : CircuitVals) (record : (k : TreeKey) → PadRecord k) (R : RVal) (st : DetState) (msg : Message) (gd : GoodDigest) (h : List Query) :
    sff pw v record R { st with honestH := h } msg gd =
      ((sff pw v record R st msg gd).1, { (sff pw v record R st msg gd).2 with honestH := h }) := sorry

theorem plantedWots_congr {ω1 ω2 : Sec} (hw : ω1.wotsRaw = ω2.wotsRaw) : plantedWots ω1 = plantedWots ω2 := sorry

theorem accOK_with_prfMsg (e : Sec) (pm : Message → BitVec 256) (gd : GoodDigest) :
    accOK { e with prfMsg := pm } gd = accOK e gd := sorry

theorem decFam_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    decFam { e with prfMsg := pm } = decFam e := sorry

theorem accF_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    accF { e with prfMsg := pm } = accF e := sorry

theorem Pfam_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    Pfam { e with prfMsg := pm } = Pfam e := sorry

theorem accOK_pos (ω : Sec) {g1 g2 : GoodDigest} (h : g1.htPos = g2.htPos) : accOK ω g1 = accOK ω g2 := sorry

/-- Digest coverage predicate on `List GoodDigest` for `M167_2832`. -/
def covBgs (sd : List GoodDigest) (gd : GoodDigest) : Prop :=
  bgsCoveredList (histAt sd gd.posNat) gd.bgs

theorem covBgs_mono (l1 l2 : List GoodDigest) (gd : GoodDigest)
    (hsub : ∀ y ∈ l1, y ∈ l2) (hc : covBgs l1 gd) : covBgs l2 gd := sorry

theorem covBgs_samePos {sd : List GoodDigest} {gd : GoodDigest} (hc : covBgs sd gd) :
    ∃ p ∈ sd, p.htPos = gd.htPos := sorry

theorem decFam_eq (ω : Sec) (a : BitVec 256) :
    decFam ω a = match decodeHMsgTarget (l3CarryWith ω.v ω.spine) a with
      | none => none
      | some gd => if accOK ω gd = true then some gd else none := sorry

private theorem searchProgram_zero (ω : Sec) (msg : Message) (i : Nat) :
    prSearchZ ω msg 0 i = pure none := sorry

/-- One trial as an oracle program. The bit test needs only the four tapes;
    the continuation contains no inspection of a lower record. -/
private theorem searchProgram_succ (ω : Sec) (msg : Message) (n i : Nat) :
    prSearchZ ω msg (n + 1) i =
      hQuery (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg) >>= fun a =>
        match decFam ω a with
        | some gd => pure (some (i, gd))
        | none => prSearchZ ω msg n (i + 1) := sorry

attribute [local irreducible] SecDetached.prSearch

private theorem eval_trial (H : Hash) (o : Option GoodDigest) (i : Nat)
    (next : OracleComp HashSpec (Option (Nat × GoodDigest))) :
    evalWithAnswerFn H (match o with | some gd => pure (some (i, gd)) | none => next) =
      match o with | some gd => some (i, gd) | none => evalWithAnswerFn H next := sorry

theorem eval_prSearch_succ (ω : Sec) (H : Hash) (msg : Message) (n i : Nat) :
    evalWithAnswerFn H (prSearchZ ω msg (n + 1) i) =
      match decFam ω (H (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
      | some gd => some (i, gd)
      | none => evalWithAnswerFn H (prSearchZ ω msg n (i + 1)) := sorry

/-- Ordered honest tag-3 queries. A cached miss is still queried by the signer;
    the R97 core can skip it because its answer was already fixed. -/
def lineQueriesZ (T : G97 × Message → Option GoodDigest) (r : RVal) (msg : Message) :
    Nat → Nat → List Query
  | 0, _ => []
  | n + 1, i =>
      wireHMsg (rAt r i) msg ::
        (match T (lineG (ofR r) i, msg) with
         | some _ => []
         | none => lineQueriesZ T r msg n (i + 1))

theorem prSearch_traceZ (ω : Sec) (H : Hash) (T : G97 × Message → Option GoodDigest)
    (hT : ∀ r m, T (ofR r, m) = decFam ω (H (wireHMsg r m))) (msg : Message) :
    ∀ n i, SecExtract.queriedOn H (prSearchZ ω msg n i) =
      lineQueriesZ T (rOfAns (ω.prfMsg msg)) msg n i := sorry

private theorem signFromFound_keeps_trace (ω : Sec) (st : DetState) (msg : Message)
    (f : Option (Nat × GoodDigest)) : (signFromFound ω st msg f).2.honestH = st.honestH := sorry

/-- The actual signing log retains the entire honest prefix, also on a failed search. -/
theorem signStep_traceZ (ω : Sec) (H : Hash) (T : G97 × Message → Option GoodDigest)
    (hT : ∀ r m, T (ofR r, m) = decFam ω (H (wireHMsg r m))) (st : DetState) (msg : Message) :
    (signStepDetFixed ω H st msg).2.honestH =
      (match (ω.record ⟨3, 0⟩).outcome with
       | .exhausted => []
       | .found _ => lineQueriesZ T (rOfAns (ω.prfMsg msg)) msg M_FTS 0) ++ st.honestH := sorry

theorem ewalk_prSearch (ω : Sec) (H : Hash) (T : G97 × Message → Option GoodDigest)
    (hT : ∀ r m, T (ofR r, m) = decFam ω (H (wireHMsg r m))) (msg : Message) :
    ∀ (n i : Nat) (κ : G97 × Message → Option (Option GoodDigest)), (∀ z, κ (z, msg) ≠ none → T (z, msg) = none) →
      (ewalk (Pfam ω) msg (ofR (rOfAns (ω.prfMsg msg))) T n i κ).1 =
          (evalWithAnswerFn H (prSearchZ ω msg n i)).map (fun p => lineG (ofR (rOfAns (ω.prfMsg msg))) p.1) ∧
        ∀ j gd, evalWithAnswerFn H (prSearchZ ω msg n i) = some (j, gd) →
          T (lineG (ofR (rOfAns (ω.prfMsg msg))) j, msg) = some gd := sorry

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
    {c : Core G97 Message GoodDigest} (h : CInv ω r0t T st c) (hb : finalBadH st = true) : detBadH covBgs c := sorry

theorem ewalk_prSearchZ (ω : Sec) (H : Hash) (T : G97 × Message → Option GoodDigest)
    (hT : ∀ r m, T (ofR r, m) = decFamZ ω (H (wireHMsg r m))) (msg : Message) :
    ∀ (n i : Nat) (κ : G97 × Message → Option (Option GoodDigest)), (∀ z, κ (z, msg) ≠ none → T (z, msg) = none) →
      (ewalk (PfamZ ω) msg (ofR (rOfAns (ω.prfMsg msg))) T n i κ).1 =
          (evalWithAnswerFn H (prSearchZ ω msg n i)).map (fun p => lineG (ofR (rOfAns (ω.prfMsg msg))) p.1) ∧
        ∀ j gd, evalWithAnswerFn H (prSearchZ ω msg n i) = some (j, gd) →
          T (lineG (ofR (rOfAns (ω.prfMsg msg))) j, msg) = some gd := sorry

theorem detachedFinal_tapeZ (ω : Sec) (H : Hash) (Q : ℕ) (adv : Adversary M167Sizes) (K : ℕ)
    (hK : cb (adv (pkRootOf (ω.v.av topRootSite))) ≤ K) :
    𝒮[simulateQ (fixed H) (detachedFinal ω Q adv)] =
      𝒮[TS K >>= fun tp => simulateQ (fixed H) (detachedFinal ω Q (advT tp adv))] := sorry


end ShrincsGolfCandidate.M167_2832.SecProjH
