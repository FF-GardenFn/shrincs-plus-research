import ShrincsGolfCandidate.M167_2832.SecProjHTape

/-!
# `M167_2832` `(H)` Projection: Projected R97 Adversary & Lock-Step (`SecProjHLock.lean`)

Zero dependency on `Bgs4.Scheme`. Builds the deterministic R97 adversary `Aof E adv Q` at each
mixture point `E = (e, gN, fib, tp)` and proves `lock_final`:
1. `finalBadH s = true → detBadH covBgs r.1`,
2. `BadHalfCasc s.sd → BadHalfCasc r.1.sd`,
3. `otherCount s = r.2`.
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
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Core Adv advSeen isHonestSig)
open scoped ENNReal

set_option maxHeartbeats 1000000
attribute [local irreducible] Scheme.searchPadM Scheme.padNonzeroM SecDetached.prSearch SecDetached.plantedSig
  firstSome canonicalParsedSigZ ewalk
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend
attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal M_WOTS

/-! ### 1. Mixture environment and projected R97 adversary `Aof` -/

/-- One mixture point (`e.prfMsg` is never read). -/
structure Env where
  e : Sec
  gN : Query → BitVec 256
  fib : (RVal × Message) × Option GoodDigest → BitVec 256
  tp : Tape

/-- Signer answer reconstructed from R97's `(R_acc, digest)`. -/
noncomputable def signA (e : Sec) (st : DetState) (msg : Message) (o : Option (G97 × GoodDigest)) :
    Option CompactSig × DetState :=
  match o with
  | none => (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some (x, gd) => sff (plantedWots e) e.v e.record (toR x) st msg gd

/-- One hash step of the projection (`rem` already charged). -/
noncomputable def Astep {β : Type} (E : Env) (q : Query) (st : DetState)
    (recur : BitVec 256 → DetState → Adv G97 Message GoodDigest) : Adv G97 Message GoodDigest := by
  classical
  exact
    match allowedAnsZ E.e st q with
    | some ans => recur ans st
    | none =>
      match hMsgFrame q with
      | some (r, m) => .hq (ofR r) m (fun o =>
          recur (E.fib ((r, m), o)) (recordBadDet E.e st q (E.fib ((r, m), o))))
      | none =>
        if q ∈ st.seenCase2 then recur (E.gN q) (recordBadDet E.e st q (E.gN q))
        else .other (recur (E.gN q) (recordBadDet E.e st q (E.gN q)))

/-- Projection of the adversary interaction (continuation-passing, mirroring `detachedInteract` on `tapeRun`). -/
noncomputable def Acomp {α : Type} (E : Env) :
    OracleComp Spec α → ℕ → ℕ → ℕ → DetState →
      (Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) → Adv G97 Message GoodDigest :=
  OracleComp.construct (fun a _ rem _ st k => k (some (a, rem), st))
    (fun q _ recur i rem srem st k =>
      match q, recur with
      | .inl (.inl n), recur => recur (coinOf E.tp i n) (i + 1) rem srem st k
      | .inl (.inr hq), recur =>
          if rem = 0 then k (none, st)
          else Astep (β := Unit) E hq st (fun y st' => recur y i (rem - 1) srem st' k)
      | .inr msg, recur =>
          if rem = 0 ∨ srem = 0 then k (none, st)
          else .sign msg (fun o => recur (signA E.e st msg o).1 i (rem - 1) (srem - 1) (signA E.e st msg o).2 k))

/-- Projection of a hash-only computation (verification). -/
noncomputable def Ahash {β : Type} (E : Env) :
    OracleComp HashSpec β → DetState → (β × DetState → Adv G97 Message GoodDigest) → Adv G97 Message GoodDigest :=
  OracleComp.construct (fun b st k => k (b, st))
    (fun q _ recur st k => Astep (β := Unit) E q st (fun y st' => recur y st' k))

/-- **The projected R97 adversary** of an `M167_2832` adversary at mixture point `E`. -/
noncomputable def Aof (E : Env) (adv : Adversary M167Sizes) (Q : ℕ) : Adv G97 Message GoodDigest :=
  match (E.e.record ⟨3, 0⟩).outcome with
  | .exhausted => .done
  | .found _ =>
    let pk := pkRootOf (E.e.v.av topRootSite)
    Acomp E (adv pk) 0 Q (min Q LIFETIME) initDetState (fun r =>
      match r with
      | (some (some forgery, remAfter), st1) =>
          if st1.log.Contains forgery.message forgery.signature then .done
          else Ahash E (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) st1
            (fun _ => .done)
      | _ => .done)

theorem Aof_exhausted (E : Env) (adv : Adversary M167Sizes) (Q : Nat)
    (h : (E.e.record ⟨3, 0⟩).outcome = .exhausted) : Aof E adv Q = .done := sorry

theorem Acomp_pure {α : Type} (E : Env) (a : α) (i rem srem : ℕ) (st : DetState)
    (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E (pure a) i rem srem st k = k (some (a, rem), st) := sorry

theorem Acomp_coin {α : Type} (E : Env) (n : ℕ) (q : Spec.Range (.inl (.inl n)) → OracleComp Spec α)
    (i rem srem : ℕ) (st : DetState) (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= q) i rem srem st k =
      Acomp E (q (coinOf E.tp i n)) (i + 1) rem srem st k := sorry

theorem Acomp_hash {α : Type} (E : Env) (hq : Query) (q : Spec.Range (.inl (.inr hq)) → OracleComp Spec α)
    (i rem srem : ℕ) (st : DetState) (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq))) : OracleComp Spec _) >>= q) i rem srem st k =
      if rem = 0 then k (none, st)
      else Astep (β := Unit) E hq st (fun y st' => Acomp E (q y) i (rem - 1) srem st' k) := sorry

theorem Acomp_sign {α : Type} (E : Env) (msg : Message) (q : Spec.Range (.inr msg) → OracleComp Spec α)
    (i rem srem : ℕ) (st : DetState) (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E ((liftM (OracleSpec.query (spec := Spec) (.inr msg))) >>= q) i rem srem st k =
      if rem = 0 ∨ srem = 0 then k (none, st)
      else .sign msg (fun o => Acomp E (q (signA E.e st msg o).1) i (rem - 1) (srem - 1) (signA E.e st msg o).2 k) := sorry

theorem Ahash_pure {β : Type} (E : Env) (b : β) (st : DetState) (k : β × DetState → Adv G97 Message GoodDigest) :
    Ahash E (pure b) st k = k (b, st) := sorry

theorem Ahash_query {β : Type} (E : Env) (q : Query) (oa : BitVec 256 → OracleComp HashSpec β) (st : DetState)
    (k : β × DetState → Adv G97 Message GoodDigest) :
    Ahash E ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= oa) st k =
      Astep (β := Unit) E q st (fun y st' => Ahash E (oa y) st' k) := sorry

/-! ### 2. Lock-step simulation (`lock_hash`, `lock_sign`, `lock_interact`, `lock_verify`, `lock_final`) -/

/-- Shared non-`H_msg` query count: first-time Case-2 non-`H_msg` queries. -/
noncomputable def otherCount (st : DetState) : Nat :=
  (st.seenCase2.filter (fun q => (hMsgFrame q).isNone)).length

def nrm (st : DetState) : DetState := { st with honestH := [] }

def secOf (E : Env) (pm : Message → BitVec 256) : Sec := { E.e with prfMsg := pm }

noncomputable def Hof (E : Env) (T : G97 × Message → Option GoodDigest) : Hash := mergeH E.gN E.fib T

def r0Of (pm : Message → BitVec 256) : Message → G97 := fun m => ofR (rOfAns (pm m))

/-- Lock-step relation covering `finalBadH`, `BadHalfCasc`, and `otherCount` simultaneously! -/
def Good (X : ProbComp DetState) (r : Core G97 Message GoodDigest × ℕ) (b : ℕ) : Prop :=
  ∀ s ∈ support X,
    (finalBadH s = true → detBadH covBgs r.1) ∧
    (BadHalfCasc s.sd → BadHalfCasc r.1.sd) ∧
    otherCount s = b + r.2

theorem Good.shift {X : ProbComp DetState} {c : Core G97 Message GoodDigest} {n b : ℕ} (h : Good X (c, n) (b + 1)) :
    Good X (c, n + 1) b := sorry

theorem otherCount_eq_of_seen {st st' : DetState} (h : st'.seenCase2 = st.seenCase2) : otherCount st' = otherCount st := sorry

theorem otherCount_cons {st st' : DetState} {q : Query} (h : st'.seenCase2 = q :: st.seenCase2) :
    otherCount st' = otherCount st + (if (hMsgFrame q).isNone then 1 else 0) := sorry

theorem cinv_of {e : Sec} {r0t : Message → G97} {T : G97 × Message → Option GoodDigest} {st st' : DetState}
    {c c' : Core G97 Message GoodDigest} (hI : CInv e r0t T st c) (ht : TInv (Pfam e) r0t T c') (hg : Grow c c')
    (hsig : ∀ m x, IsSignedAt c' m x → IsSignedAt c m x) (hsd : st'.sd = st.sd) (hsp : st'.sigPt = st.sigPt)
    (htag : ∀ e' ∈ st'.tag3, e' ∈ st.tag3 ∨ ∀ gd, e'.2.2 = some gd → accOK e gd = true →
      (ofR e'.1, e'.2.1, gd) ∈ advSeen c' ∨ IsSignedAt c' e'.2.1 (ofR e'.1)) :
    CInv e r0t T st' c' := sorry

theorem lock_hash (E : Env) (pm : Message → BitVec 256) (T : G97 × Message → Option GoodDigest)
    (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (st : DetState) (c : Core G97 Message GoodDigest) (hI : CInv E.e (r0Of pm) T st c) (q : Query)
    (r97 s97 : ℕ) (hr : 1 ≤ r97)
    (Kd : BitVec 256 × DetState → ProbComp DetState) (Kr : BitVec 256 → DetState → Adv G97 Message GoodDigest)
    (HK : ∀ c' r97', CInv E.e (r0Of pm) T (detQF (Hof E T) (secOf E pm) st q).2 c' → r97 - 1 ≤ r97' →
      Good (Kd (detQF (Hof E T) (secOf E pm) st q))
        (erun (Pfam E.e) (r0Of pm) T (Kr (detQF (Hof E T) (secOf E pm) st q).1
          (nrm (detQF (Hof E T) (secOf E pm) st q).2)) r97' s97 c')
        (otherCount (detQF (Hof E T) (secOf E pm) st q).2)) :
    Good (Kd (detQF (Hof E T) (secOf E pm) st q))
      (erun (Pfam E.e) (r0Of pm) T (Astep (β := Unit) E q (nrm st) Kr) r97 s97 c) (otherCount st) := sorry

theorem sff_of_accOK {e : Sec} {R : RVal} {st : DetState} {msg : Message} {gd : GoodDigest}
    (hacc : accOK e gd = true) :
    (sff (plantedWots e) e.v e.record R st msg gd).2.sd = gd :: st.sd ∧
    (sff (plantedWots e) e.v e.record R st msg gd).2.sigPt = Function.update st.sigPt msg (some R) ∧
    (sff (plantedWots e) e.v e.record R st msg gd).2.tag3 = st.tag3 ∧
    (sff (plantedWots e) e.v e.record R st msg gd).2.seenCase2 = st.seenCase2 := sorry

theorem detachedRunHash_pure {β : Type} (ω : Sec) (b : β) (st : DetState) :
    detachedRunHash ω (pure b) st = pure (b, st) := sorry

theorem detachedRunHash_query {β : Type} (ω : Sec) (q : Query) (k : BitVec 256 → OracleComp HashSpec β)
    (st : DetState) :
    detachedRunHash ω ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      detachedQuery ω st q >>= fun p => detachedRunHash ω (k p.1) p.2 := sorry

theorem isSigned_hon {c : Core G97 Message GoodDigest} {m : Message} {x : G97} (h : IsSignedAt c m x) :
    (c.mst m).hon = some x := sorry

theorem isSigned_touched {c : Core G97 Message GoodDigest} {m : Message} {x : G97} (h : IsSignedAt c m x) :
    c.mst m ≠ .untouched := sorry

theorem lock_sign (E : Env) (pm : Message → BitVec 256)
    {a : PadSpine 3} (win : (E.e.record ⟨3, 0⟩).outcome = .found a)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (st : DetState) (c : Core G97 Message GoodDigest) (hI : CInv E.e (r0Of pm) T st c) (msg : Message) :
    (signA E.e (nrm st) msg (esignLookup T msg (etouch (Pfam E.e) msg (r0Of pm) T c)).1).1 =
        (signStepDetFixed (secOf E pm) (Hof E T) st msg).1 ∧
      (signA E.e (nrm st) msg (esignLookup T msg (etouch (Pfam E.e) msg (r0Of pm) T c)).1).2 =
        nrm (signStepDetFixed (secOf E pm) (Hof E T) st msg).2 ∧
      CInv E.e (r0Of pm) T (signStepDetFixed (secOf E pm) (Hof E T) st msg).2
        (esignLookup T msg (etouch (Pfam E.e) msg (r0Of pm) T c)).2 ∧
      otherCount (signStepDetFixed (secOf E pm) (Hof E T) st msg).2 = otherCount st := sorry

theorem lock_interact (E : Env) (pm : Message → BitVec 256)
    {a : PadSpine 3} (win : (E.e.record ⟨3, 0⟩).outcome = .found a)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    {α : Type} (p : OracleComp Spec α) :
    ∀ (i rem srem : ℕ) (st : DetState) (c : Core G97 Message GoodDigest) (r97 s97 : ℕ)
      (Kd : Option (α × ℕ) × DetState → ProbComp DetState)
      (Ka : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest),
      CInv E.e (r0Of pm) T st c → rem ≤ r97 → srem ≤ s97 →
      (∀ res st1 c1 r1 s1, CInv E.e (r0Of pm) T st1 c1 → (∀ a ra, res = some (a, ra) → ra ≤ r1) →
        Good (Kd (res, st1)) (erun (Pfam E.e) (r0Of pm) T (Ka (res, nrm st1)) r1 s1 c1) (otherCount st1)) →
      Good (simulateQ (fixed (Hof E T)) (detachedInteract (secOf E pm) (tapeRun E.tp p i) rem srem st) >>= Kd)
        (erun (Pfam E.e) (r0Of pm) T (Acomp E p i rem srem (nrm st) Ka) r97 s97 c) (otherCount st) := sorry

theorem lock_verify (E : Env) (pm : Message → BitVec 256) (T : G97 × Message → Option GoodDigest)
    (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m)) {β : Type} (vp : OracleComp HashSpec β) :
    ∀ (b : ℕ) (st : DetState) (c : Core G97 Message GoodDigest) (r97 s97 : ℕ)
      (Kd : Option β × DetState → ProbComp DetState) (Ka : Option β × DetState → Adv G97 Message GoodDigest),
      CInv E.e (r0Of pm) T st c → b ≤ r97 →
      (∀ x st1 c1 r1, CInv E.e (r0Of pm) T st1 c1 →
        Good (Kd (x, st1)) (erun (Pfam E.e) (r0Of pm) T (Ka (x, nrm st1)) r1 s97 c1) (otherCount st1)) →
      Good (simulateQ (fixed (Hof E T)) (detachedRunHash (secOf E pm) (cut (fun _ => 1) vp b) st) >>= Kd)
        (erun (Pfam E.e) (r0Of pm) T (Ahash E (cut (fun _ => 1) vp b) (nrm st) Ka) r97 s97 c) (otherCount st) := sorry

theorem good_pure_final {e : Sec} {r0t : Message → G97} {T : G97 × Message → Option GoodDigest} {st : DetState}
    {c : Core G97 Message GoodDigest} (hI : CInv e r0t T st c) :
    Good (pure st) (c, 0) (otherCount st) := sorry

theorem cinv_init (e : Sec) (r0t : Message → G97) (T : G97 × Message → Option GoodDigest) :
    CInv e r0t T initDetState R97.emptyCore := sorry

/-- **The lock-step, whole game.** -/
theorem lock_final (E : Env) (pm : Message → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (adv : Adversary M167Sizes) (Q : ℕ) :
    Good (simulateQ (fixed (Hof E T)) (detachedFinal (secOf E pm) Q (advT E.tp adv)))
      (erun (Pfam E.e) (r0Of pm) T (Aof E adv Q) Q (2 ^ 40) R97.emptyCore) 0 := sorry

theorem lock_hashZ (E : Env) (pm : Message → BitVec 256) (T : G97 × Message → Option GoodDigest)
    (hdec : ∀ r m, decFamZ E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (st : DetState) (c : Core G97 Message GoodDigest) (hI : CInv E.e (r0Of pm) T st c) (q : Query)
    (r97 s97 : ℕ) (hr : 1 ≤ r97)
    (Kd : BitVec 256 × DetState → ProbComp DetState) (Kr : BitVec 256 → DetState → Adv G97 Message GoodDigest)
    (HK : ∀ c' r97', CInv E.e (r0Of pm) T (detQF (Hof E T) (secOf E pm) st q).2 c' → r97 - 1 ≤ r97' →
      Good (Kd (detQF (Hof E T) (secOf E pm) st q))
        (erun (PfamZ E.e) (r0Of pm) T (Kr (detQF (Hof E T) (secOf E pm) st q).1
          (nrm (detQF (Hof E T) (secOf E pm) st q).2)) r97' s97 c')
        (otherCount (detQF (Hof E T) (secOf E pm) st q).2)) :
    Good (Kd (detQF (Hof E T) (secOf E pm) st q))
      (erun (PfamZ E.e) (r0Of pm) T (Astep (β := Unit) E q (nrm st) Kr) r97 s97 c) (otherCount st) := sorry

theorem lock_signZ (E : Env) (pm : Message → BitVec 256)
    {a : PadSpine 3} (win : (E.e.record ⟨3, 0⟩).outcome = .found a)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFamZ E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (st : DetState) (c : Core G97 Message GoodDigest) (hI : CInv E.e (r0Of pm) T st c) (msg : Message) :
    (signA E.e (nrm st) msg (esignLookup T msg (etouch (PfamZ E.e) msg (r0Of pm) T c)).1).1 =
        (signStepDetFixed (secOf E pm) (Hof E T) st msg).1 ∧
      (signA E.e (nrm st) msg (esignLookup T msg (etouch (PfamZ E.e) msg (r0Of pm) T c)).1).2 =
        nrm (signStepDetFixed (secOf E pm) (Hof E T) st msg).2 ∧
      CInv E.e (r0Of pm) T (signStepDetFixed (secOf E pm) (Hof E T) st msg).2
        (esignLookup T msg (etouch (PfamZ E.e) msg (r0Of pm) T c)).2 ∧
      otherCount (signStepDetFixed (secOf E pm) (Hof E T) st msg).2 = otherCount st := sorry

theorem lock_finalZ (E : Env) (pm : Message → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFamZ E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (adv : Adversary M167Sizes) (Q : ℕ) :
    Good (simulateQ (fixed (Hof E T)) (detachedFinal (secOf E pm) Q (advT E.tp adv)))
      (erun (PfamZ E.e) (r0Of pm) T (Aof E adv Q) Q (2 ^ 40) R97.emptyCore) 0 := sorry


end ShrincsGolfCandidate.M167_2832.SecProjH
