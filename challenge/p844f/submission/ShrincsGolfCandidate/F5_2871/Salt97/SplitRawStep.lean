import ShrincsGolfCandidate.F5_2871.Salt97.Laws

/-! SALT97 split.

Keep every helper `private` (or inside `namespace RawStep`) so the merge into `Assembly97` stays conflict-free. -/

namespace ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec SecCodec BgsCode BgsCover
open SecPlantedTransfer
open SecPlanting (Words structuredQueries)
open SecObserve97 Salt97.FlagStep Salt97.Sign97 Salt97.Program97
open SecBlindGame (Address)
open scoped ENNReal

set_option linter.constructorNameAsVariable false

variable {tgt : Nat → Nat}

/-! ### Local helpers -/

/-- On the digest region the re-synchronised memo agrees with any memo satisfying the invariant. -/
private theorem p5_digestHash_memo97 (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (memo : QueryCache HashSpec)
    (s : State97 Salt) (inv : DigestMemo97 tgt sk memo s) (words : SecPlanting.Words E) :
    digestHash sk ordinary (SecTransfer.extend E (memo97 tgt sk memo s) words) =
      digestHash sk ordinary (SecTransfer.extend E memo words) := by
  classical
  funext q
  unfold digestHash
  by_cases hr : DigestRegion sk q
  · simp only [if_pos hr]
    unfold SecTransfer.extend
    congr 1
    rcases hr with tag | ⟨m, rfl⟩
    · simp only [memo97, if_pos tag, inv.digest q tag]
    · have h2 : tagOf (reqPrfMsg (skPrfOf sk) m) ≠ 3 := by rw [tagOf_reqPrfMsg]; decide
      have hex : ∃ m', reqPrfMsg (skPrfOf sk) m' = reqPrfMsg (skPrfOf sk) m := ⟨m, rfl⟩
      simp only [memo97, if_neg h2, dif_pos hex, inv.prf m]
      rw [prfMsg_injective _ (Classical.choose_spec hex)]
  · simp only [if_neg hr]



/-- A row whose cells before `k` are rejected and whose cell `k` is accepted stops at `k`. -/
private theorem p5_stop_eq_of (r : SecAdvance.Row) (k : Nat) (hk : k < 2 ^ 25)
    (acc_k : hmsgAcceptT tgt (r.2 (Fin.ofNat _ k)) = true)
    (rej : ∀ c : Nat, c < k → hmsgAcceptT tgt (r.2 (Fin.ofNat _ c)) = false) :
    SecAdvance.stop tgt r = some k := by
  unfold SecAdvance.stop
  cases h : findCtrAux (fun ctr => hmsgAcceptT tgt (r.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 with
  | none =>
    have hn := Selective.findCtrAux_none' _ _ _ h k (Nat.zero_le _) (by omega)
    rw [acc_k] at hn
    cases hn
  | some x =>
    obtain ⟨px, -, -, hlt⟩ := Selective.findCtrAux_spec' _ _ _ _ h
    congr 1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · rw [rej x h1] at px; cases px
    · have := hlt k (Nat.zero_le _) h1
      rw [acc_k] at this; cases this

private theorem p5_cellOf_cell97 (m : Message) (x : Salt) : cellOf (cell97 m x) = some (m, x) := by
  unfold cellOf
  have h : ∃ p : Message × Salt, cell97 p.1 p.2 = cell97 m x := ⟨(m, x), rfl⟩
  rw [dif_pos h]
  obtain ⟨hs, hm⟩ := hMsg_input_injective (Classical.choose_spec h)
  exact congrArg some (Prod.ext hm hs)

private theorem p5_cellOf_eq_none (q : Query) (hq : ∀ m x, cell97 m x ≠ q) : cellOf q = none := by
  unfold cellOf
  rw [dif_neg (fun ⟨p, hp⟩ => hq p.1 p.2 hp)]

private theorem p5_walkIdx_fold (x : BitVec 256) (c : SecAdvance.Counter) :
    walkIdx x (foldSalt (saltOf x) c.val) = some c := by
  unfold walkIdx
  have h : ∃ c' : SecAdvance.Counter, foldSalt (saltOf x) c'.val = foldSalt (saltOf x) c.val := ⟨c, rfl⟩
  rw [dif_pos h]
  exact congrArg some (Fin.ext (SecAdvance.foldSalt_injective _ ((Classical.choose h).isLt.trans (by decide))
    (c.isLt.trans (by decide)) (Classical.choose_spec h)))

private theorem p5_walkIdx_spec (x : BitVec 256) (s : Salt) (c : SecAdvance.Counter) (h : walkIdx x s = some c) :
    foldSalt (saltOf x) c.val = s := by
  unfold walkIdx at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

private theorem p5_cellOf_spec (q : Query) (m : Message) (x : Salt) (h : cellOf q = some (m, x)) : cell97 m x = q := by
  unfold cellOf at h
  split at h
  · rename_i hex
    have hp := Option.some.inj h
    have hc := Classical.choose_spec hex
    rw [hp] at hc
    exact hc
  · cases h

/-- The cache view after caching one cell. -/
private theorem p5_blockView_cacheIt (s : State97 Salt) (q q' : Query) (y : BitVec 256) :
    blockView tgt (cacheIt s q y) q' = if q' = q then some y else blockView tgt s q' := by
  by_cases hq : q' = q
  · subst hq
    rw [if_pos rfl]
    simp only [blockView, cacheIt, QueryCache.cacheQuery_self, Option.some_or]
  · rw [if_neg hq]
    simp only [blockView, cacheIt]
    rw [QueryCache.cacheQuery_of_ne _ _ hq]

private theorem p5_active_iff (r : SecAdvance.Row) (c : SecAdvance.Counter) :
    (SecAdvance.Active tgt) r c ↔ ((SecAdvance.stop tgt r).all fun k => decide (c.val ≤ k)) = true := by
  unfold SecAdvance.Active
  cases SecAdvance.stop tgt r <;> simp

private theorem p5_programmedAnswer_cell (m : Message) (r : SecAdvance.Row) (c : SecAdvance.Counter) :
    (SecAdvance.programmedAnswer tgt) m r (SecAdvance.cellQuery m r.1 c) =
      if ((SecAdvance.stop tgt r).all fun k => decide (c.val ≤ k)) = true then some (r.2 c) else none := by
  classical
  by_cases hc : (SecAdvance.Active tgt) r c
  · rw [if_pos ((p5_active_iff r c).mp hc)]
    exact SecAdvance.programmedAnswer_at m r c hc
  · rw [if_neg (fun h => hc ((p5_active_iff r c).mpr h))]
    cases h : (SecAdvance.programmedAnswer tgt) m r (SecAdvance.cellQuery m r.1 c) with
    | none => rfl
    | some v =>
      exfalso
      unfold SecAdvance.programmedAnswer at h
      split at h
      · rename_i hex
        obtain ⟨hact, heq⟩ := Classical.choose_spec hex
        have := SecAdvance.digestQuery_injective m r heq
        rw [this] at hact
        exact hc hact
      · cases h

/-- `programmedAnswer` off the row's walk cells is `none`. -/
private theorem p5_programmedAnswer_off (m : Message) (r : SecAdvance.Row) (q : Query)
    (hq : ∀ c : SecAdvance.Counter, SecAdvance.cellQuery m r.1 c ≠ q) :
    (SecAdvance.programmedAnswer tgt) m r q = none := by
  classical
  cases h : (SecAdvance.programmedAnswer tgt) m r q with
  | none => rfl
  | some v =>
    obtain ⟨c, hc⟩ := SecAdvance.programmedAnswer_address h
    exact absurd hc (hq c)

private theorem p5_blockRow_fst (u : SecAdvance.Row) (a : BitVec 256) : (blockRow tgt u a).1 = u.1 := by
  unfold blockRow
  cases SecAdvance.stop tgt u <;> rfl

/-- Setting the honest cell to an accepted value keeps the honest index. -/
private theorem p5_stop_blockRow (u : SecAdvance.Row) (a : BitVec 256) (ha : hmsgAcceptT tgt a = true) :
    SecAdvance.stop tgt (blockRow tgt u a) = SecAdvance.stop tgt u := by
  unfold blockRow
  cases hk : SecAdvance.stop tgt u with
  | none => exact hk
  | some k =>
    obtain ⟨-, -, hklt, hrej⟩ := Selective.findCtrAux_spec' _ _ _ _ (show findCtrAux
      (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = some k from hk)
    have hk25 : k < 2 ^ 25 := by omega
    apply p5_stop_eq_of _ k hk25
    · simp only [Function.update_self, ha]
    · intro c hc
      have hne : (Fin.ofNat (2 ^ 25) c : SecAdvance.Counter) ≠ Fin.ofNat (2 ^ 25) k := by
        intro h
        have h2 := congrArg Fin.val h
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hc.trans hk25), Nat.mod_eq_of_lt hk25] at h2
        omega
      simp only [Function.update_of_ne hne]
      exact hrej c (Nat.zero_le _) hc


/-- **Opening a first touch matches the touched state's view** (tag-3 cells). -/
private theorem p5_openRow_blockView (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt) (m : Message)
    (u : SecAdvance.Row) (a : BitVec 256) (ha : hmsgAcceptT tgt a = true)
    (hw : s.walk m = none) (hcells : ∀ x : Salt, s.base.cache (cell97 m x) = none)
    (q : Query) (tag : tagOf q = 3) :
    openRow tgt sk (memo97 tgt sk memo s) m (blockRow tgt u a) q = blockView tgt (touchIt s m u a) q := by
  classical
  have hprf : q ≠ reqPrfMsg (skPrfOf sk) m := by
    intro h; rw [h, tagOf_reqPrfMsg] at tag; exact absurd tag (by decide)
  unfold openRow
  rw [if_neg hprf]
  simp only [memo97, if_pos tag]
  cases hq : cellOf q with
  | none =>
    have hoff : (SecAdvance.programmedAnswer tgt) m (blockRow tgt u a) q = none := by
      apply p5_programmedAnswer_off
      intro c hc
      have := p5_cellOf_cell97 m (foldSalt (saltOf (blockRow tgt u a).1) c.val)
      change cellOf (SecAdvance.cellQuery m (blockRow tgt u a).1 c) = _ at this
      rw [hc, hq] at this
      cases this
    rw [hoff, Option.none_or]
    simp only [blockView, hq, touchIt]
  | some mx =>
    obtain ⟨m', x'⟩ := mx
    by_cases hm : m' = m
    · subst hm
      have hcq : s.base.cache q = none := by rw [← p5_cellOf_spec q m' x' hq]; exact hcells x'
      simp only [blockView, hq, hcq, hw, touchIt, Function.update_self, Option.none_or]
      cases hwi : walkIdx u.1 x' with
      | none =>
        simp only [Option.or_none]
        apply p5_programmedAnswer_off
        intro c hc
        have h1 : SecAdvance.cellQuery m' u.1 c = q := by
          rw [← hc, p5_blockRow_fst]
        have h2 := p5_cellOf_cell97 m' (foldSalt (saltOf u.1) c.val)
        change cellOf (SecAdvance.cellQuery m' u.1 c) = _ at h2
        rw [h1, hq] at h2
        have hx : x' = foldSalt (saltOf u.1) c.val := (Prod.mk.inj (Option.some.inj h2)).2
        rw [hx, p5_walkIdx_fold] at hwi
        cases hwi
      | some c =>
        have hqc : q = SecAdvance.cellQuery m' (blockRow tgt u a).1 c := by
          rw [p5_blockRow_fst, ← p5_cellOf_spec q m' x' hq, ← p5_walkIdx_spec u.1 x' c hwi]; rfl
        rw [hqc, p5_programmedAnswer_cell, p5_stop_blockRow u a ha]
        simp only [Option.or_none]
    · have hoff : (SecAdvance.programmedAnswer tgt) m (blockRow tgt u a) q = none := by
        apply p5_programmedAnswer_off
        intro c hc
        have h1 := p5_cellOf_cell97 m (foldSalt (saltOf (blockRow tgt u a).1) c.val)
        change cellOf (SecAdvance.cellQuery m (blockRow tgt u a).1 c) = _ at h1
        rw [hc, hq] at h1
        exact hm (Prod.mk.inj (Option.some.inj h1)).1
      rw [hoff, Option.none_or]
      simp only [blockView, hq, touchIt, Function.update_of_ne hm]


/-! ## Hash helpers (H1-H3, GLR-tested) -/

/-- (H3) The ideal hash only reads the memo on the digest region. -/
private theorem p5_digestHash_congr (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (M1 M2 : QueryCache HashSpec)
    (h : ∀ q, DigestRegion sk q → M1 q = M2 q) (words : SecPlanting.Words E) :
    digestHash sk ordinary (SecTransfer.extend E M1 words) = digestHash sk ordinary (SecTransfer.extend E M2 words) := by
  classical
  funext q
  unfold digestHash
  by_cases hr : DigestRegion sk q
  · simp only [if_pos hr]
    unfold SecTransfer.extend
    rw [h q hr]
  · simp only [if_neg hr]

/-- (H1) A memoised tag-3 cell is answered from the memo. -/
private theorem p5_answer_memo {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (M : QueryCache HashSpec)
    (q : Query) (tag : tagOf q = 3) (y : BitVec 256) (hy : M q = some y) (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E M words)
      run (h q) h] =
    𝒮[($ᵗ SecPlanting.Words E) >>= fun words => run y (digestHash sk ordinary (SecTransfer.extend E M words))] := by
  have hq : ∀ words : SecPlanting.Words E, digestHash sk ordinary (SecTransfer.extend E M words) q = y := by
    intro words
    rw [show digestHash sk ordinary (SecTransfer.extend E M words) q = SecTransfer.extend E M words q from
      if_pos (Or.inl tag)]
    simp only [SecTransfer.extend, hy, Option.getD_some]
  simp only [hq]

/-- (H2) A fresh tag-3 cell is a fresh uniform answer, then cached. -/
private theorem p5_answer_fresh {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (M : QueryCache HashSpec)
    (q : Query) (inside : q ∈ E) (tag : tagOf q = 3) (hn : M q = none) (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E M words)
      run (h q) h] =
    𝒮[($ᵗ BitVec 256) >>= fun y => ($ᵗ SecPlanting.Words E) >>= fun words =>
      run y (digestHash sk ordinary (SecTransfer.extend E (M.cacheQuery q y) words))] := by
  have reply (h : Hash) : digestHash sk ordinary h q = h q := if_pos (Or.inl tag)
  simp only [reply]
  refine (SecTransfer.extend_sample_query E M q inside (fun x h => run x (digestHash sk ordinary h))).trans ?_
  simp only [randomOracle.run_eq, hn, bind_assoc, pure_bind]


/-! ## Maintaining `DigestMemo97` -/

private theorem p5_digestMemo97_cacheIt (sk : SecretKey) (M : QueryCache HashSpec) (s : State97 Salt)
    (inv : DigestMemo97 tgt sk M s) (q : Query) (y : BitVec 256) (tag : tagOf q = 3)
    (hq : ∀ m x, s.walk m = none → cell97 m x ≠ q) (hfresh : s.base.cache q = none)
    (hval : ∀ m u a (c : SecAdvance.Counter), s.walk m = some (u, a) →
      ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
      SecAdvance.cellQuery m u.1 c = q → y = (blockRow tgt u a).2 c) :
    DigestMemo97 tgt sk (M.cacheQuery q y) (cacheIt s q y) := by
  classical
  refine ⟨fun q' tag' => ?_, fun m => ?_, fun m hw => ?_, fun m ua k hw hs hk => ?_, fun m hw => ?_,
    fun m u a c y' hw hact hy' => ?_, fun m u a hw => inv.pending_acc m u a hw, fun m x e hfl => ?_⟩
  · rw [p5_blockView_cacheIt]
    by_cases hq' : q' = q
    · subst hq'; rw [if_pos rfl, QueryCache.cacheQuery_self]
    · rw [if_neg hq', QueryCache.cacheQuery_of_ne _ _ hq']
      exact inv.digest q' tag'
  · have hne : reqPrfMsg (skPrfOf sk) m ≠ q := by
      intro h; rw [← h, tagOf_reqPrfMsg] at tag; exact absurd tag (by decide)
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact inv.prf m
  · have hw' : s.walk m = none := hw
    obtain ⟨hs, hc⟩ := inv.untouched m hw'
    refine ⟨hs, fun x => ?_⟩
    change (s.base.cache.cacheQuery q y) (cell97 m x) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (hq m x hw')]
    exact hc x
  · change (s.base.cache.cacheQuery q y) _ ≠ none
    by_cases he : SecAdvance.cellQuery m ua.1.1 (Fin.ofNat _ k) = q
    · rw [he, QueryCache.cacheQuery_self]; exact Option.some_ne_none _
    · rw [QueryCache.cacheQuery_of_ne _ _ he]
      exact inv.signed_cached m ua k hw hs hk
  · exact inv.untouched_flags m hw
  · change (s.base.cache.cacheQuery q y) _ = some y' at hy'
    by_cases he : SecAdvance.cellQuery m u.1 c = q
    · rw [he, QueryCache.cacheQuery_self] at hy'
      cases hy'
      exact hval m u a c hw hact he
    · rw [QueryCache.cacheQuery_of_ne _ _ he] at hy'
      exact inv.cache_consistent m u a c y' hw hact hy'
  · obtain ⟨u, a, k, hw, hk, he⟩ := inv.flagged_cached m x e hfl
    refine ⟨u, a, k, hw, hk, ?_⟩
    change (s.base.cache.cacheQuery q y) _ = some e
    have hne : SecAdvance.cellQuery m u.1 (Fin.ofNat _ k) ≠ q := by
      intro h; rw [h, hfresh] at he; cases he
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact he

private theorem p5_digestMemo97_flagIt (sk : SecretKey) (M : QueryCache HashSpec) (s : State97 Salt)
    (inv : DigestMemo97 tgt sk M s) (q : Query) (m : Message) (x : Salt) (e : BitVec 256) (rest : List (BitVec 256))
    (tag : tagOf q = 3) (hq : ∀ m x, s.walk m = none → cell97 m x ≠ q) (hfresh : s.base.cache q = none)
    (u0 : SecAdvance.Row) (a0 : BitVec 256) (k0 : Nat) (hw0 : s.walk m = some (u0, a0))
    (hk0 : SecAdvance.stop tgt u0 = some k0) (hq0 : q = SecAdvance.cellQuery m u0.1 (Fin.ofNat _ k0))
    (hval : ∀ m u a (c : SecAdvance.Counter), s.walk m = some (u, a) →
      ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true →
      SecAdvance.cellQuery m u.1 c = q → e = (blockRow tgt u a).2 c) :
    DigestMemo97 tgt sk (M.cacheQuery q e) (flagIt s q m x e rest) := by
  have h := p5_digestMemo97_cacheIt sk M s inv q e tag hq hfresh hval
  refine ⟨h.digest, h.prf, h.untouched, h.signed_cached, fun m' hw' => ?_, h.cache_consistent, h.pending_acc,
    fun m' x' e' hfl => ?_⟩
  · have hm : m' ≠ m := by
      intro hmm; subst hmm
      change s.walk _ = none at hw'
      rw [hw0] at hw'; cases hw'
    change Function.update s.flags m (some (x, e)) m' = none
    rw [Function.update_of_ne hm]
    exact inv.untouched_flags m' hw'
  · by_cases hm : m' = m
    · subst hm
      change Function.update s.flags m' (some (x, e)) m' = some (x', e') at hfl
      rw [Function.update_self] at hfl
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hfl)
      refine ⟨u0, a0, k0, hw0, hk0, ?_⟩
      change (s.base.cache.cacheQuery q e) _ = some e
      rw [← hq0, QueryCache.cacheQuery_self]
    · change Function.update s.flags m (some (x, e)) m' = some (x', e') at hfl
      rw [Function.update_of_ne hm] at hfl
      exact h.flagged_cached m' x' e' hfl

private theorem p5_digestMemo97_touch (sk : SecretKey) (memo : QueryCache HashSpec) (s : State97 Salt)
    (inv : DigestMemo97 tgt sk memo s) (m : Message) (u : SecAdvance.Row) (a : BitVec 256)
    (ha : hmsgAcceptT tgt a = true) (hw : s.walk m = none) :
    DigestMemo97 tgt sk (openRow tgt sk (memo97 tgt sk memo s) m (blockRow tgt u a)) (touchIt s m u a) := by
  classical
  obtain ⟨hs, hcells⟩ := inv.untouched m hw
  refine ⟨fun q tag => p5_openRow_blockView sk memo s m u a ha hw hcells q tag, fun m' => ?_, fun m' hw' => ?_,
    fun m' ua k hw' hs' hk => ?_, fun m' hw' => ?_, fun m' u' a' c y hw' hact hy => ?_,
    fun m' u' a' hw' => ?_, fun m' x' e' hfl => ?_⟩
  · unfold openRow
    by_cases hm : m' = m
    · subst hm
      rw [if_pos rfl]
      simp [touchIt, p5_blockRow_fst]
    · have hne : reqPrfMsg (skPrfOf sk) m' ≠ reqPrfMsg (skPrfOf sk) m :=
        fun h => hm (prfMsg_injective _ h)
      rw [if_neg hne]
      have hoff : (SecAdvance.programmedAnswer tgt) m (blockRow tgt u a) (reqPrfMsg (skPrfOf sk) m') = none := by
        apply p5_programmedAnswer_off
        intro c hc
        have ht := congrArg tagOf hc
        rw [SecAdvance.tagOf_cellQuery, tagOf_reqPrfMsg] at ht
        exact absurd ht (by decide)
      have h2 : tagOf (reqPrfMsg (skPrfOf sk) m') ≠ 3 := by rw [tagOf_reqPrfMsg]; decide
      have hex : ∃ m'', reqPrfMsg (skPrfOf sk) m'' = reqPrfMsg (skPrfOf sk) m' := ⟨m', rfl⟩
      rw [hoff, Option.none_or]
      simp only [memo97, if_neg h2, dif_pos hex, touchIt, Function.update_of_ne hm]
      rw [prfMsg_injective _ (Classical.choose_spec hex)]
  · have hm : m' ≠ m := by
      intro h; subst h; simp [touchIt] at hw'
    have hw0 : s.walk m' = none := by simpa [touchIt, Function.update_of_ne hm] using hw'
    exact inv.untouched m' hw0
  · have hm : m' ≠ m := by
      intro h; subst h; exact hs' hs
    have hw0 : s.walk m' = some ua := by simpa [touchIt, Function.update_of_ne hm] using hw'
    exact inv.signed_cached m' ua k hw0 hs' hk
  · have hm : m' ≠ m := by
      intro h; subst h; simp [touchIt] at hw'
    have hw0 : s.walk m' = none := by simpa [touchIt, Function.update_of_ne hm] using hw'
    exact inv.untouched_flags m' hw0
  · by_cases hm : m' = m
    · subst hm
      exfalso
      have hc0 := hcells (foldSalt (saltOf u'.1) c.val)
      change s.base.cache (SecAdvance.cellQuery m' u'.1 c) = none at hc0
      change s.base.cache (SecAdvance.cellQuery m' u'.1 c) = some y at hy
      rw [hc0] at hy; cases hy
    · have hw0 : s.walk m' = some (u', a') := by simpa [touchIt, Function.update_of_ne hm] using hw'
      exact inv.cache_consistent m' u' a' c y hw0 hact hy
  · by_cases hm : m' = m
    · subst hm
      have : (u, a) = (u', a') := by simpa [touchIt] using hw'
      obtain ⟨-, rfl⟩ := Prod.mk.inj this
      exact ha
    · have hw0 : s.walk m' = some (u', a') := by simpa [touchIt, Function.update_of_ne hm] using hw'
      exact inv.pending_acc m' u' a' hw0
  · have hm : m' ≠ m := by
      intro h; subst h
      have := inv.untouched_flags m' hw
      change s.flags m' = some (x', e') at hfl
      rw [this] at hfl; cases hfl
    obtain ⟨u1, a1, k1, hw1, hk1, he1⟩ := inv.flagged_cached m' x' e' hfl
    exact ⟨u1, a1, k1, by simpa [touchIt, Function.update_of_ne hm] using hw1, hk1, he1⟩

/-! ## S1'c raw step -/

private theorem p5_memo97_hash (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (memo : QueryCache HashSpec)
    (M' : QueryCache HashSpec) (s' : State97 Salt) (h : DigestMemo97 tgt sk M' s') (w : SecPlanting.Words E) :
    digestHash sk ordinary (SecTransfer.extend E (memo97 tgt sk memo s') w) =
      digestHash sk ordinary (SecTransfer.extend E M' w) := by
  rw [← p5_digestHash_memo97 sk ordinary E M' s' h w]
  apply p5_digestHash_congr
  intro q' hr
  rcases hr with tag' | ⟨m', rfl⟩
  · simp only [memo97, if_pos tag']
  · have h2 : tagOf (reqPrfMsg (skPrfOf sk) m') ≠ 3 := by rw [tagOf_reqPrfMsg]; decide
    have hex : ∃ m, reqPrfMsg (skPrfOf sk) m = reqPrfMsg (skPrfOf sk) m' := ⟨m', rfl⟩
    simp only [memo97, if_neg h2, dif_pos hex]

/-- The walk-cell answer of a touched message (shared by the touched and first-touch cases). -/
private theorem p5_walk_step {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query) (memo : QueryCache HashSpec)
    (M : QueryCache HashSpec) (s1 : State97 Salt) (inv1 : DigestMemo97 tgt sk M s1) (pending : s1.early = [])
    (q : Query) (inside : q ∈ E) (tag : tagOf q = 3) (m : Message) (x : Salt) (hq : cellOf q = some (m, x))
    (u : SecAdvance.Row) (a : BitVec 256) (hw : s1.walk m = some (u, a)) (hc : s1.base.cache q = none)
    (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E M words)
      run (h q) h] =
    𝒮[cellStep97 tgt q m x (u, a) s1 >>= fun out =>
      ($ᵗ SecPlanting.Words E) >>= fun words =>
        run out.1 (digestHash sk ordinary (SecTransfer.extend E (memo97 tgt sk memo out.2) words))] := by
  classical
  have hMq : M q = blockView tgt s1 q := inv1.digest q tag
  have notUntouched : ∀ m' x', s1.walk m' = none → cell97 m' x' ≠ q := by
    intro m' x' hw' h
    rw [← h, p5_cellOf_cell97] at hq
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hq)
    rw [hw] at hw'; cases hw'
  have locate : ∀ m' u' a' (c' : SecAdvance.Counter), s1.walk m' = some (u', a') →
      SecAdvance.cellQuery m' u'.1 c' = q → m' = m ∧ u' = u ∧ a' = a ∧ walkIdx u.1 x = some c' := by
    intro m' u' a' c' hw' he
    have h1 := p5_cellOf_cell97 m' (foldSalt (saltOf u'.1) c'.val)
    change cellOf (SecAdvance.cellQuery m' u'.1 c') = _ at h1
    rw [he, hq] at h1
    obtain ⟨hm, hx⟩ := Prod.mk.inj (Option.some.inj h1)
    subst hm
    rw [hw] at hw'
    obtain ⟨hu, ha⟩ := Prod.mk.inj (Option.some.inj hw')
    subst hu; subst ha
    exact ⟨rfl, rfl, rfl, by rw [hx]; exact p5_walkIdx_fold u.1 c'⟩
  have doFresh : M q = none →
      (∀ m' u' a' (c' : SecAdvance.Counter), s1.walk m' = some (u', a') →
        ((SecAdvance.stop tgt u').all fun k => decide (c'.val ≤ k)) = true →
        SecAdvance.cellQuery m' u'.1 c' ≠ q) →
      𝒮[($ᵗ SecPlanting.Words E) >>= fun words =>
        let h := digestHash sk ordinary (SecTransfer.extend E M words)
        run (h q) h] = 𝒮[((fun y => (y, cacheIt s1 q y)) <$> ($ᵗ BitVec 256)) >>= fun out =>
          ($ᵗ SecPlanting.Words E) >>= fun words =>
            run out.1 (digestHash sk ordinary (SecTransfer.extend E (memo97 tgt sk memo out.2) words))] := by
    intro hn hna
    rw [p5_answer_fresh sk ordinary E M q inside tag hn, bind_map_left]
    apply evalSPMF_bind_congr'
    intro y
    simp only [p5_memo97_hash sk ordinary E memo (M.cacheQuery q y) (cacheIt s1 q y)
      (p5_digestMemo97_cacheIt sk M s1 inv1 q y tag notUntouched hc
        (fun m' u' a' c' hw' hact he => absurd he (hna m' u' a' c' hw' hact)))]
  have doMemo : ∀ y, M q = some y →
      (∀ m' u' a' (c' : SecAdvance.Counter), s1.walk m' = some (u', a') →
        ((SecAdvance.stop tgt u').all fun k => decide (c'.val ≤ k)) = true →
        SecAdvance.cellQuery m' u'.1 c' = q → y = (blockRow tgt u' a').2 c') →
      𝒮[($ᵗ SecPlanting.Words E) >>= fun words =>
        let h := digestHash sk ordinary (SecTransfer.extend E M words)
        run (h q) h] = 𝒮[(pure (y, cacheIt s1 q y) : ProbComp (BitVec 256 × State97 Salt)) >>= fun out =>
          ($ᵗ SecPlanting.Words E) >>= fun words =>
            run out.1 (digestHash sk ordinary (SecTransfer.extend E (memo97 tgt sk memo out.2) words))] := by
    intro y hy hv
    rw [p5_answer_memo sk ordinary E M q tag y hy, pure_bind]
    have hM : M.cacheQuery q y = M := by
      funext q'
      by_cases hq' : q' = q
      · subst hq'; rw [QueryCache.cacheQuery_self, hy]
      · rw [QueryCache.cacheQuery_of_ne _ _ hq']
    have inv2 := p5_digestMemo97_cacheIt sk M s1 inv1 q y tag notUntouched hc hv
    rw [hM] at inv2
    simp only [p5_memo97_hash sk ordinary E memo M (cacheIt s1 q y) inv2]
  unfold cellStep97
  dsimp only
  cases hwi : walkIdx u.1 x with
  | none =>
    simp only
    apply doFresh
    · rw [hMq]; simp only [blockView, hc, hq, hw, hwi, Option.none_or]
    · intro m' u' a' c' hw' _ he
      obtain ⟨-, -, -, h4⟩ := locate m' u' a' c' hw' he
      rw [hwi] at h4; cases h4
  | some c =>
    simp only
    have hcell : q = SecAdvance.cellQuery m u.1 c := by
      rw [← p5_cellOf_spec q m x hq, ← p5_walkIdx_spec u.1 x c hwi]; rfl
    have hview : M q = (if ((SecAdvance.stop tgt u).all fun k => decide (c.val ≤ k)) = true
        then some ((blockRow tgt u a).2 c) else none) := by
      rw [hMq]; simp only [blockView, hc, hq, hw, hwi, Option.none_or]
    -- every candidate for `hval` is this very cell
    have only : ∀ y, y = (blockRow tgt u a).2 c → ∀ m' u' a' (c' : SecAdvance.Counter),
        s1.walk m' = some (u', a') → ((SecAdvance.stop tgt u').all fun k => decide (c'.val ≤ k)) = true →
        SecAdvance.cellQuery m' u'.1 c' = q → y = (blockRow tgt u' a').2 c' := by
      intro y hy m' u' a' c' hw' _ he
      obtain ⟨rfl, rfl, rfl, h4⟩ := locate m' u' a' c' hw' he
      rw [hwi] at h4
      obtain rfl := Option.some.inj h4
      exact hy
    cases hk : SecAdvance.stop tgt u with
    | none =>
      simp only
      have hb : (blockRow tgt u a).2 c = u.2 c := by simp only [blockRow, hk]
      apply doMemo
      · rw [hview, hk]; simp only [Option.all_none, if_true, hb]
      · exact only _ hb.symm
    | some k =>
      simp only
      have hk25 : k < 2 ^ 25 := by
        obtain ⟨-, -, hklt, -⟩ := Selective.findCtrAux_spec' _ _ _ _ (show findCtrAux
          (fun ctr => hmsgAcceptT tgt (u.2 (Fin.ofNat _ ctr))) (2 ^ 25) 0 = some k from hk)
        omega
      by_cases h1 : c.val < k
      · rw [if_pos h1]
        have hne : c ≠ Fin.ofNat _ k := by
          intro h; rw [h] at h1
          simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25] at h1
          omega
        have hb : (blockRow tgt u a).2 c = u.2 c := by
          simp only [blockRow, hk, Function.update_of_ne hne]
        apply doMemo
        · rw [hview, hk]
          have hle : c.val ≤ k := le_of_lt h1
          simp only [Option.all_some, decide_eq_true_eq, hle, if_true, hb]
        · exact only _ hb.symm
      · rw [if_neg h1]
        by_cases h2 : c.val = k
        · rw [if_pos h2]
          have hck : c = Fin.ofNat _ k := by
            apply Fin.ext; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hk25]; omega
          cases hs : s1.base.signed m with
          | some r =>
            exfalso
            apply inv1.signed_cached m (u, a) k hw (by rw [hs]; exact Option.some_ne_none _) hk
            rw [← hck, ← hcell]; exact hc
          | none =>
            simp only
            rw [pending]
            simp only
            have hb : (blockRow tgt u a).2 c = a := by
              simp only [blockRow, hk, hck, Function.update_self]
            have hy : M q = some a := by
              rw [hview, hk]
              simp only [Option.all_some, decide_eq_true_eq, h2, le_refl, if_true, hb]
            rw [p5_answer_memo sk ordinary E M q tag a hy, pure_bind]
            have hM : M.cacheQuery q a = M := by
              funext q'
              by_cases hq' : q' = q
              · subst hq'; rw [QueryCache.cacheQuery_self, hy]
              · rw [QueryCache.cacheQuery_of_ne _ _ hq']
            have inv2 := p5_digestMemo97_flagIt sk M s1 inv1 q m x a [] tag notUntouched hc u a k hw hk
              (by rw [hcell, hck]) (only a hb.symm)
            rw [hM] at inv2
            simp only [p5_memo97_hash sk ordinary E memo M (flagIt s1 q m x a []) inv2]
        · rw [if_neg h2]
          apply doFresh
          · rw [hview, hk]
            have hgt : ¬ c.val ≤ k := by omega
            simp only [Option.all_some, decide_eq_true_eq, hgt, if_false]
          · intro m' u' a' c' hw' hact he
            obtain ⟨rfl, rfl, rfl, h4⟩ := locate m' u' a' c' hw' he
            rw [hwi] at h4
            obtain rfl := Option.some.inj h4
            rw [hk] at hact
            simp only [Option.all_some, decide_eq_true_eq] at hact
            omega

private theorem p5_evalSPMF_bind_congr_support {β γ : Type} (p : ProbComp β) (f g : β → ProbComp γ)
    (h : ∀ b ∈ support p, 𝒮[f b] = 𝒮[g b]) : 𝒮[p >>= f] = 𝒮[p >>= g] := by
  apply evalSPMF_ext
  intro c
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ support p
  · congr 1
    simp only [probOutput_def, h b hb]
  · rw [probOutput_eq_zero_of_not_mem_support hb, zero_mul, zero_mul]

private theorem p5_bind_draw_split {β : Type} (F : SecAdvance.Row → ProbComp β) :
    𝒮[SecAdvance.draw >>= F] =
      𝒮[SecAdvance.draw >>= fun u => drawAcc tgt >>= fun a => F (blockRow tgt u a)] := by
  rw [evalSPMF_bind, draw_split tgt, ← evalSPMF_bind]
  simp only [bind_assoc, bind_map_left]

private theorem p5_drawAcc_acc (a : BitVec 256) (ran : a ∈ support (drawAcc tgt)) : hmsgAcceptT tgt a = true := by
  classical
  have hne : (Finset.univ.filter fun a : BitVec 256 => hmsgAcceptT tgt a = true).Nonempty := by
    obtain ⟨g⟩ := good_nonempty (tgt := tgt)
    exact ⟨g.val, by simp [g.property]⟩
  unfold drawAcc uniformOf at ran
  rw [dif_pos hne, support_map] at ran
  obtain ⟨z, _, rfl⟩ := ran
  exact (Finset.mem_filter.mp z.2).2

/-- **S1'c, raw step** (replaces `openDigestMemo` on tag-3 cells). In the eager pending game (`s.early = []`), a raw
tag-3 query answered by the ideal hash is the raw step `raw97`, followed by the re-synchronised memo. The first
touch of an untouched message is `open_first_touch` with `draw_split`. -/
theorem raw_step97 {α : Type} (sk : SecretKey) (ordinary : Hash) (E : Finset Query)
    (all : structuredQueries ⊆ E) (memo : QueryCache HashSpec) (s : State97 Salt)
    (inv : DigestMemo97 tgt sk memo s) (pending : s.early = [])
    (q : Query) (inside : q ∈ E) (tag : tagOf q = 3) (run : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ Words E) >>= fun words =>
      let h := digestHash sk ordinary (SecTransfer.extend E memo words)
      run (h q) h] =
    𝒮[raw97 tgt q s >>= fun out => ($ᵗ Words E) >>= fun words =>
      run out.1 (digestHash sk ordinary (SecTransfer.extend E (memo97 tgt sk memo out.2) words))] := by
  classical
  have hswap : ∀ w : SecPlanting.Words E, digestHash sk ordinary (SecTransfer.extend E memo w) =
      digestHash sk ordinary (SecTransfer.extend E (memo97 tgt sk memo s) w) :=
    fun w => (p5_memo97_hash sk ordinary E memo memo s inv w).symm
  simp only [hswap]
  have invM : DigestMemo97 tgt sk (memo97 tgt sk memo s) s :=
    digestMemo97_memo97 sk memo s inv.untouched inv.signed_cached inv.untouched_flags inv.cache_consistent
      inv.pending_acc inv.flagged_cached
  generalize hMdef : memo97 tgt sk memo s = M at invM ⊢
  have hMq : M q = blockView tgt s q := invM.digest q tag
  unfold raw97
  cases hc : s.base.cache q with
  | some y =>
    have hy : M q = some y := by rw [hMq]; simp only [blockView, hc, Option.some_or]
    simp only [pure_bind]
    rw [p5_answer_memo sk ordinary E M q tag y hy]
    simp only [hMdef]
  | none =>
    simp only
    cases hq : cellOf q with
    | none =>
      simp only
      have hn : M q = none := by rw [hMq]; simp only [blockView, hc, hq, Option.none_or]
      rw [p5_answer_fresh sk ordinary E M q inside tag hn, bind_map_left]
      apply evalSPMF_bind_congr'
      intro y
      have hnq : ∀ m x, s.walk m = none → cell97 m x ≠ q := fun m x _ h => by
        rw [← h, p5_cellOf_cell97] at hq; cases hq
      have hna : ∀ m' u' a' (c' : SecAdvance.Counter), s.walk m' = some (u', a') →
          ((SecAdvance.stop tgt u').all fun k => decide (c'.val ≤ k)) = true →
          SecAdvance.cellQuery m' u'.1 c' = q → y = (blockRow tgt u' a').2 c' := by
        intro m' u' a' c' _ _ he
        have h1 := p5_cellOf_cell97 m' (foldSalt (saltOf u'.1) c'.val)
        change cellOf (SecAdvance.cellQuery m' u'.1 c') = _ at h1
        rw [he, hq] at h1
        cases h1
      simp only [p5_memo97_hash sk ordinary E memo (M.cacheQuery q y) (cacheIt s q y)
        (p5_digestMemo97_cacheIt sk M s invM q y tag hnq hc hna)]
    | some mx =>
      obtain ⟨m, x⟩ := mx
      simp only
      cases hw : s.walk m with
      | some ua =>
        obtain ⟨u, a⟩ := ua
        simp only [touch, hw, pure_bind]
        exact p5_walk_step sk ordinary E memo M s invM pending q inside tag m x hq u a hw hc run
      | none =>
        simp only [touch, hw, bind_assoc, pure_bind]
        obtain ⟨hs, hcells⟩ := invM.untouched m hw
        have hprf : M (reqPrfMsg (skPrfOf sk) m) = none := by rw [invM.prf m, hw]; rfl
        have hfresh : ∀ s' : Salt, M (reqHMsgFolded s' m) = none := by
          intro s'
          rw [invM.digest _ (tagOf_reqHMsgFolded ..)]
          have hco := p5_cellOf_cell97 m s'
          change cellOf (reqHMsgFolded s' m) = _ at hco
          simp only [blockView, hco, hw, Option.or_none]
          exact hcells s'
        rw [open_first_touch (tgt := tgt) sk ordinary E all M m hprf hfresh (fun h => run (h q) h)]
        rw [p5_bind_draw_split]
        apply evalSPMF_bind_congr'
        intro u
        apply p5_evalSPMF_bind_congr_support
        intro a ha
        have hacc := p5_drawAcc_acc a ha
        have inv1 : DigestMemo97 tgt sk (openRow tgt sk M m (blockRow tgt u a)) (touchIt s m u a) := by
          have := p5_digestMemo97_touch sk memo s inv m u a hacc hw
          rwa [hMdef] at this
        have hw1 : (touchIt s m u a).walk m = some (u, a) := by simp [touchIt]
        have hc1 : (touchIt s m u a).base.cache q = none := hc
        have hp1 : (touchIt s m u a).early = [] := pending
        try simp only [pure_bind]
        exact p5_walk_step sk ordinary E memo _ (touchIt s m u a) inv1 hp1 q inside tag m x hq u a hw1 hc1 run

end ShrincsGolfCandidate.F5_2871.SecFinish.Salt97Laws
