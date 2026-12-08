import ShrincsGolfCandidate.F5_2871.SecFinalTransfer
import ShrincsGolfCandidate.F5_2871.Extraction
import ShrincsGolfCandidate.F5_2871.SecAdvance
import ShrincsGolfCandidate.F5_2871.Wire

/-!
# F5_2871 Planted-Table / Digest-Region Separation and Folded Salt-Walk Prefix Replay

Adapts `SecPlantedTransfer` to `F5_2871`'s 129-bit folded salt-walk (`FTS_MAX_CTR + 1 = 2^25`,
no transmitted FTS counter), parameterized over `Sizes := { signature := SIG_BYTES }`.
-/

namespace ShrincsGolfCandidate.F5_2871.SecPlantedTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction SecCodec BgsCode Digits
open SecFinalTransfer (ResidualCache)
open SecAdvance (Row)
open SecPlanting (Words)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- gate target of the signer's walk (fixed by the key and the tree answers)
variable {tgt : Nat → Nat}

private def swapCoordinates {D R : Type} (useSecond : D → Bool) :
    ((D → R) × (D → R)) ≃ ((D → R) × (D → R)) where
  toFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  invFun t := (fun q => if useSecond q then t.2 q else t.1 q,
    fun q => if useSecond q then t.1 q else t.2 q)
  left_inv t := by apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]
  right_inv t := by apply Prod.ext <;> funext q <;> cases h : useSecond q <;> simp [h]

theorem mix_uniform {D R : Type} [Fintype D] [Fintype R] [SampleableType (D → R)]
    (useSecond : D → Bool) {α : Type} (run : (D → R) → ProbComp α) :
    𝒮[(do
      let a ← $ᵗ (D → R)
      let b ← $ᵗ (D → R)
      run (fun q => if useSecond q then b q else a q))] =
      𝒮[($ᵗ (D → R)) >>= run] := by
  classical
  let swap := swapCoordinates (R := R) useSecond
  have h : 𝒮[(fun t => (swap t).1) <$> ($ᵗ ((D → R) × (D → R)))] = 𝒮[$ᵗ (D → R)] := by
    calc
      _ = 𝒮[Prod.fst <$> (swap <$> ($ᵗ ((D → R) × (D → R))))] := by rw [Functor.map_map]
      _ = _ := by
        rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ swap swap.bijective,
          ← evalSPMF_map, evalSPMF_map_fst_uniformSample_prod]
  calc
    _ = 𝒮[(do let a ← $ᵗ (D → R); let b ← $ᵗ (D → R); pure (a, b)) >>=
          fun t => run (swap t).1] := by
      simp only [evalSPMF_bind, bind_assoc, pure_bind]; rfl
    _ = 𝒮[($ᵗ ((D → R) × (D → R))) >>= fun t => run (swap t).1] := by
      have law := SecPlanting.Circuit.uniform_product (D → R) (D → R)
      simpa only [← evalSPMF_bind] using
        congrArg (fun m => m >>= fun t => 𝒮[run (swap t).1]) law.symm
    _ = _ := by
      have law := congrArg (fun m => m >>= fun t => 𝒮[run t]) h
      simpa only [← evalSPMF_bind, bind_map_left] using law

def DigestRegion (sk : SecretKey) (q : Query) : Prop :=
  tagOf q = 3 ∨ ∃ m, reqPrfMsg (Spec.skPrfOf sk) m = q

noncomputable def mixTables (sk : SecretKey) (E : Finset Query)
    (ordinary digest : SecPlanting.Words E) : SecPlanting.Words E := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

noncomputable def digestHash (sk : SecretKey) (ordinary digest : Hash) : Hash := by
  classical
  exact fun q => if DigestRegion sk q then digest q else ordinary q

theorem mixTables_uniform (sk : SecretKey) (E : Finset Query) {α : Type}
    (run : SecPlanting.Words E → ProbComp α) :
    𝒮[(do
      let a ← $ᵗ SecPlanting.Words E
      let b ← $ᵗ SecPlanting.Words E
      run (mixTables sk E a b))] = 𝒮[($ᵗ SecPlanting.Words E) >>= run] := by
  classical
  have same (a b : SecPlanting.Words E) :
      (fun q : E => if decide (DigestRegion sk q) then b q else a q) = mixTables sk E a b := by
    funext q
    by_cases h : DigestRegion sk q
    · rw [if_pos (decide_eq_true h), mixTables, if_pos h]
    · rw [if_neg (fun eq => h (of_decide_eq_true eq)), mixTables, if_neg h]
  have law := mix_uniform (fun q : E => decide (DigestRegion sk q)) run
  simp_rw [same] at law
  exact law

theorem reference_mix (sk : SecretKey) (E : Finset Query)
    (low : BlindCore.Table SecBlindGame.Address) (high : SecBlindGame.HighTable SecBlindGame.Address)
    (ordinary digest : SecPlanting.Words E) :
    SecBlindGame.reference SecBlindGame.decodeFrame low high
      (SecTransfer.extend E ∅ (mixTables sk E ordinary digest)) =
    digestHash sk (SecBlindGame.reference SecBlindGame.decodeFrame low high
      (SecTransfer.extend E ∅ ordinary)) (SecTransfer.extend E ∅ digest) := by
  classical
  funext q
  by_cases region : DigestRegion sk q
  · have tag : tagOf q ≠ 0 := by
      rcases region with h | ⟨msg, rfl⟩
      · rw [h]; decide
      · rw [tagOf_reqPrfMsg]; decide
    rw [digestHash, if_pos region, SecBlindGame.reference, SecBlindGame.decodeFrame_nonpublic tag]
    by_cases mem : q ∈ E
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
        mixTables, if_pos region]
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
  · have answer : SecTransfer.extend E ∅ (mixTables sk E ordinary digest) q =
        SecTransfer.extend E ∅ ordinary q := by
      by_cases mem : q ∈ E
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem,
          mixTables, if_neg region]
      · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
    simp only [digestHash, if_neg region, SecBlindGame.reference, answer]

theorem prfMsg_injective (key : Node) : Function.Injective (reqPrfMsg key) := by
  intro m n eq
  have words := qBlock1_words (by simpa only [reqPrfMsg] using eq)
  exact message_eq_of_words words.2.2.2.2.1 words.2.2.2.2.2.1
    words.2.2.2.2.2.2.1 words.2.2.2.2.2.2.2

/-- Signer's folded `H_MSG` request at walk step `i` under PRF reply `x`. -/
def hmsgWire (m : Message) (x : BitVec 256) (i : Nat) : Query :=
  reqHMsgFolded (foldSalt (saltOf x) i) m

theorem hmsgWire_cell (m : Message) (x : BitVec 256) (c : SecAdvance.Counter) :
    hmsgWire m x c.val = SecAdvance.cellQuery m x c := rfl

theorem hmsgWire_ne (m : Message) (x : BitVec 256) {i j : Nat} (hi : i < 2 ^ 25) (hj : j < 2 ^ 25)
    (ne : i ≠ j) : hmsgWire m x i ≠ hmsgWire m x j := by
  intro eq
  have hs := (hMsg_input_injective eq).1
  exact ne (SecAdvance.foldSalt_injective _ (hi.trans (by decide)) (hj.trans (by decide)) hs)

theorem tagOf_hmsgWire (m : Message) (x : BitVec 256) (i : Nat) : tagOf (hmsgWire m x i) = 3 :=
  tagOf_reqHMsgFolded ..

theorem findFtsCtrF_wire (h : Hash) (x : BitVec 256) (m : Message) :
    findFtsCtrF h tgt (saltOf x) m =
      findCtrAux (fun i => (hmsgAcceptT tgt) (h (hmsgWire m x i))) (2 ^ 25) 0 := rfl

noncomputable def signedHash (base : Hash) (sk : SecretKey) (s : SecAdvance.State) : Hash := by
  classical
  exact fun q =>
    if tagOf q = 3 then (s.cache q).getD (base q)
    else if address : ∃ m, reqPrfMsg (skPrfOf sk) m = q then
      ((s.signed (Classical.choose address)).map Prod.fst).getD (base q)
    else base q

theorem signedHash_outside (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (q : Query) (outside : ¬ DigestRegion sk q) : signedHash base sk s q = base q := by
  rw [signedHash, if_neg (fun tag => outside (Or.inl tag)),
    dif_neg (fun prf => outside (Or.inr prf))]

theorem not_digestRegion_of_tags (sk : SecretKey) (q : Query) (h2 : tagOf q ≠ 2) (h3 : tagOf q ≠ 3) :
    ¬ DigestRegion sk q := by
  rintro (tag | ⟨m, rfl⟩)
  · exact h3 tag
  · exact h2 (tagOf_reqPrfMsg _ _)

/-- Reprogramming the digest region keeps the gate target. -/
theorem gcTgtF_digestHash (sk : SecretKey) (ordinary digest : Hash) :
    gcTgtF (digestHash sk ordinary digest) (skSeedOf sk) = gcTgtF ordinary (skSeedOf sk) := by
  apply gcTgtF_congr_tags
  intro q h2 h3
  rw [digestHash, if_neg (not_digestRegion_of_tags sk q h2 h3)]

/-- The digest region carries no tree answer, so the signed world has the base gate target. -/
theorem gcTgtF_signedHash (base : Hash) (sk : SecretKey) (s : SecAdvance.State) :
    gcTgtF (signedHash base sk s) (skSeedOf sk) = gcTgtF base (skSeedOf sk) := by
  apply gcTgtF_congr_tags
  intro q h2 h3
  apply signedHash_outside
  rintro (tag | ⟨m, rfl⟩)
  · exact h3 tag
  · exact h2 (tagOf_reqPrfMsg _ _)

theorem signedHash_prf (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (m : Message) (r : SecAdvance.Row) (entry : s.signed m = some r) :
    signedHash base sk s (reqPrfMsg (skPrfOf sk) m) = r.1 := by
  have address : ∃ n, reqPrfMsg (skPrfOf sk) n = reqPrfMsg (skPrfOf sk) m := ⟨m, rfl⟩
  rw [signedHash, tagOf_reqPrfMsg, if_neg (by decide : (2 : Nat) ≠ 3), dif_pos address,
    prfMsg_injective _ (Classical.choose_spec address), entry]
  rfl

theorem signedHash_digest (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (q : Query) (tag : tagOf q = 3) (x : BitVec 256) (cached : s.cache q = some x) :
    signedHash base sk s q = x := by
  rw [signedHash, if_pos tag, cached, Option.getD_some]

theorem signedHash_row (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (coherent : (SecAdvance.Coherent tgt) s) (m : Message) (r : SecAdvance.Row)
    (entry : s.signed m = some r) (c : SecAdvance.Counter) (active : (SecAdvance.Active tgt) r c) :
    signedHash base sk s (SecAdvance.digestQuery m r c) = r.2 c :=
  signedHash_digest base sk s _ (SecAdvance.tagOf_cellQuery ..) _ (coherent m r entry c active)

theorem signedHash_stop (base : Hash) (sk : SecretKey) (s : SecAdvance.State)
    (coherent : (SecAdvance.Coherent tgt) s) (m : Message) (r : SecAdvance.Row)
    (entry : s.signed m = some r) :
    findFtsCtrF (signedHash base sk s) tgt (saltOf r.1) m = (SecAdvance.stop tgt) r := by
  let recorded (j : Nat) := (hmsgAcceptT tgt) (r.2 (Fin.ofNat _ j))
  let replayed (j : Nat) := (hmsgAcceptT tgt) (signedHash base sk s (hmsgWire m r.1 j))
  have replay (j : Nat) (within : j < 2 ^ 25)
      (active : ∀ k, (SecAdvance.stop tgt) r = some k → j ≤ k) : replayed j = recorded j := by
    let c : SecAdvance.Counter := ⟨j, within⟩
    have idx : Fin.ofNat (2 ^ 25) j = c := Fin.ext (Nat.mod_eq_of_lt within)
    change (hmsgAcceptT tgt) (signedHash base sk s (SecAdvance.digestQuery m r c)) =
      (hmsgAcceptT tgt) (r.2 (Fin.ofNat _ j))
    rw [signedHash_row base sk s coherent m r entry c active, idx]
  change findCtrAux replayed (2 ^ 25) 0 = (SecAdvance.stop tgt) r
  cases halt : (SecAdvance.stop tgt) r with
  | none =>
    cases trial : findCtrAux replayed (2 ^ 25) 0 with
    | none => rfl
    | some j =>
      obtain ⟨start, within, accept, _⟩ := findCtrAux_some _ _ _ _ trial
      have no := findCtrAux_none recorded (2 ^ 25) 0 halt j start within
      rw [replay j within (by simp [halt]), no] at accept
      cases accept
  | some j =>
    obtain ⟨start, within, accept, before⟩ := findCtrAux_some recorded (2 ^ 25) 0 j halt
    have active (k : Nat) (le : k ≤ j) :
        ∀ out, (SecAdvance.stop tgt) r = some out → k ≤ out := by
      intro out eq
      exact (Option.some.inj (halt.symm.trans eq)) ▸ le
    refine findCtrAux_eq_some _ _ _ j start within ?_ ?_
    · rw [replay j within (active j le_rfl), accept]
    · intro k low high
      rw [replay k (by omega) (active k (Nat.le_of_lt high)), before k low high]

variable (tgt) in
/-- The signer installs every rejected walk step and at most one accepted walk step. -/
def PrefixContains (h : Hash) (baseSalt : Salt) (m : Message) (ctr : Nat) : Prop :=
  ctr < 2 ^ 25 ∧ ∀ c, findFtsCtrF h tgt baseSalt m = some c → ctr ≤ c

theorem accepted_prefix_counter (h : Hash) (baseSalt : Salt) (m : Message) (ctr : Nat)
    (within : (PrefixContains tgt) h baseSalt m ctr)
    (accept : (hmsgAcceptT tgt) (h (reqHMsgFolded (foldSalt baseSalt ctr) m)) = true) :
    findFtsCtrF h tgt baseSalt m = some ctr := by
  cases hs : findFtsCtrF h tgt baseSalt m with
  | none =>
    have hn := findCtrAux_none _ _ _ hs ctr (Nat.zero_le _) within.1
    rw [hn] at accept
    cases accept
  | some c =>
    have hu := within.2 c hs
    have hspec := findCtrAux_some _ _ _ _ hs
    have hl : c ≤ ctr := by
      by_contra hgt
      have hlt : ctr < c := Nat.lt_of_not_ge hgt
      have bad := hspec.2.2.2 ctr (Nat.zero_le _) hlt
      rw [bad] at accept
      cases accept
    rw [Nat.le_antisymm hl hu]

/-- A fresh accepted `F5_2871` wire signature cannot reuse an `H_MSG` request installed by a
    logged signing attempt when verification extraction yields canonical fields. -/
theorem fresh_hmsg_unprogrammed [WireCodec] (h : Hash) (sk : SecretKey) (msg : Message)
    (wire : Bytes SIG_BYTES) (s : Sig) (rep : WireCodec.encodeSig s = wire)
    (log : SigningLog { signature := SIG_BYTES })
    (accept : verifyStructF h (keygenF h sk) msg s = true)
    (audit : VerificationAudit h sk msg s) (gc : GcCleared s)
    (fresh : ¬ log.Contains msg wire)
    (logged : ∀ e ∈ log, e.2 = (signStructF h sk e.1).map WireCodec.encodeSig) :
    ¬ ∃ e ∈ log, ∃ ctr,
      let x := h (reqPrfMsg (skPrfOf sk) e.1)
      (PrefixContains (gcTgtF h (skSeedOf sk))) h (saltOf x) e.1 ctr ∧
        hmsgWire e.1 x ctr = reqHMsgFolded s.salt msg := by
  intro hit
  obtain ⟨e, he, ctr, within, hq⟩ := hit
  let x := h (reqPrfMsg (skPrfOf sk) e.1)
  obtain ⟨hsalt, hm⟩ := hMsg_input_injective hq
  have acc : (hmsgAcceptT (gcTgtF h (skSeedOf sk))) (h (reqHMsgFolded (foldSalt (saltOf x) ctr) e.1)) = true := by
    have path := gc_accepted_of_audit h sk msg s accept audit gc
    rw [← hq] at path
    exact path
  have cr := accepted_prefix_counter h (saltOf x) e.1 ctr within acc
  have hs := signing_of_extracted_fields h sk msg s accept audit gc ctr
    (by rw [← hm]; exact hsalt.symm) (by rw [← hm]; exact cr)
  have entry := logged e he
  rw [hm, hs] at entry
  have hw : e.2 = some (WireCodec.encodeSig s) := entry
  exact fresh ⟨e, he, hm, hw.trans (congrArg some rep)⟩

def readPrefix (wire : Nat → Query) (passes : BitVec 256 → Bool) :
    Nat → Nat → ResidualCache → ProbComp (Option Nat × ResidualCache)
  | 0, _, cache => pure (none, cache)
  | fuel + 1, start, cache => do
    let (answer, cache') ← (HashSpec.randomOracle (wire start)).run cache
    if passes answer then pure (some start, cache')
    else readPrefix wire passes fuel (start + 1) cache'

theorem openPrefix {α : Type} (E : Finset Query) (wire : Nat → Query)
    (passes : BitVec 256 → Bool) (fuel start : Nat) (cache : ResidualCache)
    (within : ∀ i, start ≤ i → i < start + fuel → wire i ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E cache words
      run (findCtrAux (fun i => passes (h (wire i))) fuel start) h] =
    𝒮[readPrefix wire passes fuel start cache >>= fun out =>
      ($ᵗ Words E) >>= fun words => run out.1 (SecTransfer.extend E out.2 words)] := by
  induction fuel generalizing start cache with
  | zero => simp only [findCtrAux, readPrefix, pure_bind]
  | succ fuel ih =>
    simp only [findCtrAux, readPrefix, bind_assoc]
    let next (answer : BitVec 256) (h : Hash) :=
      run (if passes answer then some start else findCtrAux (fun i => passes (h (wire i))) fuel (start + 1)) h
    have head := SecTransfer.extend_sample_query E cache (wire start) (within start le_rfl (by omega)) next
    refine head.trans ?_
    apply evalSPMF_bind_congr' _
    rintro ⟨answer, cache'⟩
    by_cases ok : passes answer = true
    · simp [next, ok]
    · simp only [next, if_neg ok]
      apply ih
      intro i hlo hhi
      exact within i (by omega) (by omega)

def replayPrefix (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (answer : Nat → BitVec 256) : Nat → Nat → ResidualCache → Option Nat × ResidualCache
  | 0, _, cache => (none, cache)
  | fuel + 1, start, cache =>
    let cache' := cache.cacheQuery (wire start) (answer start)
    if passes (answer start) then (some start, cache')
    else replayPrefix wire passes answer fuel (start + 1) cache'

theorem replayPrefix_stop (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (answer : Nat → BitVec 256) (fuel start : Nat) (cache : ResidualCache) :
    (replayPrefix wire passes answer fuel start cache).1 =
      findCtrAux (passes ∘ answer) fuel start := by
  induction fuel generalizing start cache with
  | zero => rfl
  | succ fuel ih =>
    simp only [replayPrefix, findCtrAux, Function.comp_apply]
    by_cases ok : passes (answer start) = true
    · simp only [if_pos ok]
    · simp only [if_neg ok, ih]

private def ActiveIndex (fuel start : Nat) (stop : Option Nat) (i : Nat) : Prop :=
  start ≤ i ∧ i < start + fuel ∧ ∀ n, stop = some n → i ≤ n

private theorem replayPrefix_cache (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (answer : Nat → BitVec 256) (fuel start : Nat) (cache : ResidualCache)
    (distinct : ∀ i j, start ≤ i → j < start + fuel → i < j → wire i ≠ wire j) :
    let out := replayPrefix wire passes answer fuel start cache
    (∀ i, ActiveIndex fuel start out.1 i → out.2 (wire i) = some (answer i)) ∧
      ∀ q, (∀ i, ActiveIndex fuel start out.1 i → wire i ≠ q) → out.2 q = cache q := by
  induction fuel generalizing start cache with
  | zero =>
    exact ⟨fun _ h => by unfold ActiveIndex at h; omega, fun _ _ => rfl⟩
  | succ fuel ih =>
    dsimp only [replayPrefix]
    split
    · refine ⟨?_, ?_⟩
      · intro i hi
        have eq : i = start := Nat.le_antisymm (hi.2.2 start rfl) hi.1
        subst i
        exact QueryCache.cacheQuery_self _ _ _
      · intro q outside
        have ne := outside start ⟨le_rfl, by omega, fun _ he => (Option.some.inj he).le⟩
        exact QueryCache.cacheQuery_of_ne _ _ ne.symm
    · let next := cache.cacheQuery (wire start) (answer start)
      let out := replayPrefix wire passes answer fuel (start + 1) next
      have tail := ih (start + 1) next (fun i j hlo hhi hij => distinct i j (by omega) (by omega) hij)
      have head : ActiveIndex (fuel + 1) start out.1 start :=
        ⟨le_rfl, by omega, fun n h => by
          rw [show out.1 = findCtrAux (passes ∘ answer) fuel (start + 1) from
            replayPrefix_stop wire passes answer fuel (start + 1) next] at h
          exact (Nat.le_succ start).trans (findCtrAux_some _ _ _ _ h).1⟩
      have earlier (i : Nat) (hi : ActiveIndex fuel (start + 1) out.1 i) :
          ActiveIndex (fuel + 1) start out.1 i := ⟨by have := hi.1; omega, by have := hi.2.1; omega, hi.2.2⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        by_cases eq : i = start
        · subst i
          have h := tail.2 (wire start) (fun j hj => distinct start j le_rfl
            (by have := hj.2.1; omega) (by have := hj.1; omega) |>.symm)
          exact h.trans (QueryCache.cacheQuery_self _ _ _)
        · exact tail.1 i ⟨by have := hi.1; omega, by have := hi.2.1; omega, hi.2.2⟩
      · intro q outside
        exact (tail.2 q (fun i hi => outside i (earlier i hi))).trans
          (QueryCache.cacheQuery_of_ne _ _ (outside start head).symm)

attribute [local irreducible] replayPrefix SecAdvance.install SecAdvance.stop in
theorem replayHMsg_install (s : SecAdvance.State) (m : Message) (r : Row) :
    replayPrefix (hmsgWire m r.1) (hmsgAcceptT tgt)
        (fun i => r.2 (Fin.ofNat _ i)) (2 ^ 25) 0 s.cache =
      ((SecAdvance.stop tgt) r, ((SecAdvance.install tgt) s m r).cache) := by
  classical
  let wire := hmsgWire m r.1
  let answer := fun i => r.2 (Fin.ofNat _ i)
  let out := replayPrefix wire (hmsgAcceptT tgt) answer (2 ^ 25) 0 s.cache
  have stop : out.1 = (SecAdvance.stop tgt) r := by
    rw [SecAdvance.stop]
    exact replayPrefix_stop wire (hmsgAcceptT tgt) answer _ _ _
  have distinct (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j :=
    hmsgWire_ne m r.1 (by omega) (by omega) (by omega)
  have cache := replayPrefix_cache wire (hmsgAcceptT tgt) answer (2 ^ 25) 0 s.cache distinct
  change out = _
  refine Prod.ext stop (funext fun q => ?_)
  change out.2 q = ((SecAdvance.install tgt) s m r).cache q
  rw [SecAdvance.install_cache]
  by_cases hit : ∃ c, (SecAdvance.Active tgt) r c ∧ SecAdvance.digestQuery m r c = q
  · obtain ⟨c, active, rfl⟩ := hit
    rw [SecAdvance.programmedAnswer_at m r c active, Option.some_or]
    have ready : ActiveIndex (2 ^ 25) 0 out.1 c.val :=
      ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using c.isLt, fun n hn => active n (stop.symm.trans hn)⟩
    have val := cache.1 c.val ready
    change out.2 (SecAdvance.digestQuery m r c) = some (r.2 (Fin.ofNat _ c.val)) at val
    have index : (Fin.ofNat (2 ^ 25) c.val : SecAdvance.Counter) = c :=
      Fin.ext (Nat.mod_eq_of_lt c.isLt)
    simpa only [index] using val
  · rw [SecAdvance.programmedAnswer, dif_neg hit, Option.none_or]
    apply cache.2
    intro i hi eq
    have inside : i < 2 ^ 25 := by have := hi.2.1; omega
    exact hit ⟨⟨i, inside⟩, fun n h => hi.2.2 n (stop.trans h), eq⟩

theorem replayPrefix_congr (wire : Nat → Query) (passes : BitVec 256 → Bool)
    (a b : Nat → BitVec 256) (fuel start : Nat) (cache : ResidualCache)
    (eq : ∀ i, start ≤ i → i < start + fuel → a i = b i) :
    replayPrefix wire passes a fuel start cache = replayPrefix wire passes b fuel start cache := by
  induction fuel generalizing start cache with
  | zero => rfl
  | succ fuel ih =>
    rw [replayPrefix, replayPrefix, eq start le_rfl (by omega)]
    split
    · rfl
    · exact ih _ _ (fun i hlo hhi => eq i (by omega) (by omega))

theorem openDigestQuery {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (s : SecAdvance.State) (q : Query) (inside : q ∈ E) (tag : tagOf q = 3)
    (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[(do
      let draws ← $ᵗ Words E
      let h := digestHash sk ordinary (SecTransfer.extend E s.cache draws)
      run (h q) h)] =
      𝒮[(do
        let (x, next) ← SecAdvance.raw q s
        let draws ← $ᵗ Words E
        run x (digestHash sk ordinary (SecTransfer.extend E next.cache draws)))] := by
  have hit : DigestRegion sk q := Or.inl tag
  have reply (h : Hash) : digestHash sk ordinary h q = h q := by
    rw [digestHash, if_pos hit]
  simp only [reply, SecAdvance.raw, bind_map_left]
  exact SecTransfer.extend_sample_query E s.cache q inside
    (fun x h => run x (digestHash sk ordinary h))

theorem wots_digest_collision (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : BitVec 256) (t : Nat) (q : Query) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical t = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        merkleWords ans = merkleWords (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ Rates.rHi := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 => wotsAcceptAns l ans t
  let omitQuery := fun c => if wire c = q then false else passes (h (wire c))
  have without (ans : BitVec 256) (c : Nat)
      (found : findWotsCtrF (Function.update h q ans) l lf tree canonical t = some c)
      (ne : wire c ≠ q) :
      findCtrAux omitQuery (htGm l + 1) 0 = some c := by
    let updated := fun j => passes (Function.update h q ans (wire j))
    unfold findWotsCtrF at found
    change findCtrAux updated (htGm l + 1) 0 = some c at found
    obtain ⟨start, bound, good, earlier⟩ := findCtrAux_some _ _ _ _ found
    apply findCtrAux_eq_some _ _ _ _ start bound
    · simpa only [updated, Function.update_of_ne ne, omitQuery, if_neg ne] using good
    · intro j low high
      by_cases eq : wire j = q
      · simp only [omitQuery, if_pos eq]
      · simpa only [updated, Function.update_of_ne eq, omitQuery, if_neg eq] using earlier j low high
  cases target : findCtrAux omitQuery (htGm l + 1) 0 with
  | none =>
    refine (le_of_eq (probEvent_eq_zero_iff.mpr (fun ans _ hit => ?_))).trans zero_le
    obtain ⟨c, found, ne, _⟩ := hit
    have bad := without ans c found ne
    rw [target] at bad
    cases bad
  | some ctr =>
    refine (probEvent_mono (fun ans _ hit => ?_)).trans
      ((Rates.uniform_merkleWords (merkleWords (h (wire ctr)))).trans Rates.merkleMass_le_rHi)
    obtain ⟨c, found, ne, eq⟩ := hit
    have same := Option.some.inj (target.symm.trans (without ans c found ne))
    subst c
    exact eq

section
open Selective (Answer)

private theorem unchanged_cache (c : ResidualCache) (q : Query) (a : Answer) (seen : c q = some a) :
    c.cacheQuery q a = c := by
  funext t
  by_cases eq : t = q
  · subst t; exact (QueryCache.cacheQuery_self ..).trans seen.symm
  · exact QueryCache.cacheQuery_of_ne _ _ eq

theorem read_cached {ι : Type} [Fintype ι] [DecidableEq ι] [SampleableType (ι → Answer)]
    (wire : Nat → Query) (site : Nat → ι) (test : Answer → Bool)
    (fuel start : Nat) (cache : ResidualCache)
    (wi : ∀ (i j : Nat), start ≤ i → j < start + fuel → i < j → wire i ≠ wire j)
    (si : ∀ (i j : Nat), start ≤ i → j < start + fuel → i < j → site i ≠ site j) :
    𝒮[readPrefix wire test fuel start cache] =
      𝒮[(fun tape : ι → Answer => replayPrefix wire test (fun i => (cache (wire i)).getD (tape (site i)))
        fuel start cache) <$> ($ᵗ (ι → Answer))] := by
  induction fuel generalizing start cache with
  | zero =>
    simp only [readPrefix, replayPrefix, map_eq_bind_pure_comp, Function.comp_def]
    apply evalSPMF_ext; intro x
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  | succ n ih =>
    let wtail := fun (i j : Nat) (hi : start + 1 ≤ i) (hj : j < start + 1 + n) (ij : i < j) =>
      wi i j (by omega) (by omega) ij
    let stail := fun (i j : Nat) (hi : start + 1 ≤ i) (hj : j < start + 1 + n) (ij : i < j) =>
      si i j (by omega) (by omega) ij
    cases memo : cache (wire start) with
    | some a =>
      have untouched := unchanged_cache _ _ _ memo
      rw [readPrefix, randomOracle.run_eq, memo, pure_bind]
      simp only [replayPrefix, memo, Option.getD_some, untouched]
      by_cases accept : test a = true
      · simp only [accept, if_true, map_eq_bind_pure_comp, Function.comp_def]
        apply evalSPMF_ext; intro x
        rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
      · simp only [if_neg accept]; exact ih _ _ wtail stail
    | none =>
      rw [readPrefix, randomOracle.run_eq, memo]
      simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      let f := fun tape : ι → Answer => (pure (replayPrefix wire test
        (fun i => (cache (wire i)).getD (tape (site i))) (n + 1) start cache) : ProbComp _)
      have split := congrArg (fun d => d >>= fun tape => 𝒮[f tape])
        (evalSPMF_uniformSample_bind_update (R := Answer) (site start))
      have law : 𝒮[(do let a ← $ᵗ Answer; let tape ← $ᵗ (ι → Answer); f (Function.update tape (site start) a))] =
          𝒮[($ᵗ (ι → Answer)) >>= f] := by
        simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using split
      refine Eq.trans ?_ law
      apply evalSPMF_bind_congr' _; intro a
      let after := cache.cacheQuery (wire start) a
      have step (t : ι → Answer) : f (Function.update t (site start) a) =
          pure (if test a then (some start, after) else replayPrefix wire test
            (fun i => (after (wire i)).getD (t (site i))) n (start + 1) after) := by
        unfold f
        rw [replayPrefix]
        simp only [memo, Option.getD_none, Function.update_self, after]
        split
        · rfl
        · apply congrArg pure; apply replayPrefix_congr
          intro i lo hi
          rw [Function.update_of_ne (si start i le_rfl (by omega) (by omega)).symm,
            QueryCache.cacheQuery_of_ne _ _ (wi start i le_rfl (by omega) (by omega)).symm]
      simp only [step]
      by_cases accept : test a = true
      · simp only [accept, if_true]; apply evalSPMF_ext; intro x
        rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
      · simp only [if_neg accept]
        simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih (start + 1) after wtail stail

end

theorem openFreshHMsgPrefix {α : Type} (E : Finset Query) (m : Message) (x : BitVec 256)
    (cache : ResidualCache)
    (inside : ∀ i < 2 ^ 25, hmsgWire m x i ∈ E)
    (run : Option Nat → Hash → ProbComp α) :
    let wire := hmsgWire m x
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := SecTransfer.extend E cache words
      run (findCtrAux (fun i => (hmsgAcceptT tgt) (h (wire i))) (2 ^ 25) 0) h] =
      𝒮[(do
        let tape ← $ᵗ (SecAdvance.Counter → BitVec 256)
        let out := replayPrefix wire (hmsgAcceptT tgt) (fun i => (cache (wire i)).getD (tape (Fin.ofNat _ i))) (2 ^ 25) 0 cache
        let words ← $ᵗ Words E
        run out.1 (SecTransfer.extend E out.2 words))] := by
  intro wire
  rw [openPrefix E wire (hmsgAcceptT tgt) _ 0 cache (fun i _ hi => inside i (by simpa using hi))]
  have wires (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) : wire i ≠ wire j :=
    hmsgWire_ne m x (by omega) (by omega) (by omega)
  have sites (i j : Nat) (_ : 0 ≤ i) (hj : j < 0 + 2 ^ 25) (hij : i < j) :
      (Fin.ofNat (2 ^ 25) i : SecAdvance.Counter) ≠ Fin.ofNat (2 ^ 25) j := by
    intro eq
    have h := congrArg Fin.val eq
    change i % 2 ^ 25 = j % 2 ^ 25 at h
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 25), Nat.mod_eq_of_lt (by omega : j < 2 ^ 25)] at h
    omega
  have law := read_cached wire (Fin.ofNat (2 ^ 25)) (hmsgAcceptT tgt) (2 ^ 25) 0 cache wires sites
  simp only [evalSPMF_bind, law, evalSPMF_map, bind_map_left, Function.comp_def]

end ShrincsGolfCandidate.F5_2871.SecPlantedTransfer
